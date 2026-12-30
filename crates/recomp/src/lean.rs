// Writes the Lean definitions of C functions over lean/Rt.lean. Clang parses the C with the flags of the game's build and
// says what each expression means after macros and conversions; whatever the reader does not know is an error.
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write as _,
    path::Path,
    process::{Command, Stdio},
    rc::Rc,
};

use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;

use flow::{Block, Reader, loops};

mod expr;
mod flow;

type R<T = ()> = Result<T>;

const U64: Ty = Ty::Int {
    w: 64,
    signed: false,
};

#[derive(Clone, Copy)]
pub struct Options<'a> {
    pub clang: &'a Path,
    /// the directory of rt.h, and one for other headers
    pub include: &'a Path,
    pub folder: &'a Path,
    /// namespace of the definitions
    pub name: &'a str,
    /// a label to start at in place of the function's entry
    pub from: Option<&'a str>,
    /// labels where the stretch ends
    pub to: &'a [String],
}

#[derive(Clone, Deserialize, Default)]
#[serde(default, rename_all = "camelCase")]
struct Node {
    id: String,
    kind: String,
    name: String,
    #[serde(rename = "type")]
    ty: Named,
    arg_type: Named,
    value: serde_json::Value,
    opcode: String,
    cast_kind: String,
    decl_id: String,
    target_label_decl_id: String,
    referenced_decl: Option<Box<Node>>,
    previous_decl: String,
    value_category: String,
    selected: bool,
    is_arrow: bool,
    is_postfix: bool,
    #[serde(skip)]
    guarded: bool,
    inner: Vec<Node>,
}

#[derive(Clone, Deserialize, Default)]
#[serde(default, rename_all = "camelCase")]
struct Named {
    qual_type: String,
    desugared_qual_type: String,
}

#[derive(Clone, PartialEq, Debug)]
enum Ty {
    Int {
        w: u32,
        signed: bool,
    },
    Bool,
    Float(u32),
    // total width, lane width, lanes are floating point, lanes are signed
    Vec {
        t: u32,
        w: u32,
        float: bool,
        signed: bool,
    },
    Void,
    Array(Rc<Ty>, u32),
    Struct(Rc<str>),
}

impl Ty {
    // 0 for what is no number
    fn width(&self) -> u32 {
        match *self {
            Ty::Int { w, .. } | Ty::Float(w) => w,
            Ty::Vec { t, .. } => t,
            Ty::Bool => 1,
            _ => 0,
        }
    }
    // in Lean
    fn name(&self) -> String {
        match self {
            Ty::Bool => "Bool".to_owned(),
            Ty::Void => "Unit".to_owned(),
            Ty::Array(of, _) => format!("(Nat → {})", of.name()),
            Ty::Struct(name) => name.to_string(),
            number => format!("BitVec {}", number.width()),
        }
    }
    fn zero(&self) -> String {
        match self {
            Ty::Bool => "false".to_owned(),
            Ty::Array(of, _) => format!("fun _ => {}", of.zero()),
            Ty::Struct(_) => "{}".to_owned(),
            _ => "0".to_owned(),
        }
    }
    fn lane(&self) -> Result<Ty> {
        Ok(match *self {
            Ty::Vec { w, float: true, .. } => Ty::Float(w),
            Ty::Vec { w, signed, .. } => Ty::Int { w, signed },
            _ => bail!("{self:?} has no lanes"),
        })
    }
}

// a name that means nothing in Lean and in the definitions around it
fn clear(name: &str) -> String {
    let taken = "c m r s v n k go ret own at by do end from fun have in let local match open show then where with at' old' \
                 example instance private variable prefix infix notation macro syntax theorem axiom opaque abbrev \
                 structure inductive mutual namespace section universe deriving mut calc suffices nomatch \
                 L R St Step Mem Ctx Unit Nat Bool List Option Type Prop";
    if taken.split_whitespace().any(|t| t == name) {
        format!("{name}_")
    } else {
        name.to_owned()
    }
}

fn scalar(name: &str) -> Option<Ty> {
    let int = |w, signed| Some(Ty::Int { w, signed });
    match name {
        "unsigned char" | "u8" | "U8" => int(8, false),
        "signed char" | "i8" | "I8" => int(8, true),
        "unsigned short" | "u16" | "U16" => int(16, false),
        "short" | "i16" | "I16" => int(16, true),
        "unsigned int" | "u32" | "U32" => int(32, false),
        "int" | "i32" | "I32" => int(32, true),
        "unsigned long long" | "unsigned long" | "u64" | "U64" | "__uintptr_t" => int(64, false),
        "long long" | "long" | "i64" | "I64" => int(64, true),
        "unsigned __int128" | "u128" => int(128, false),
        "bool" => Some(Ty::Bool),
        "float" | "f32" | "F32" => Some(Ty::Float(32)),
        "double" | "f64" | "F64" => Some(Ty::Float(64)),
        "void" => Some(Ty::Void),
        _ => None,
    }
}

fn named(name: &str) -> Result<Ty> {
    let name = name
        .trim()
        .trim_end_matches('&')
        .trim_start_matches("const ")
        .trim_start_matches("volatile ")
        .trim();
    if let Some((of, n)) = name.strip_suffix(']').and_then(|n| n.rsplit_once('[')) {
        return Ok(Ty::Array(Rc::new(named(of)?), n.parse()?));
    }
    if let Some(t) = scalar(name) {
        return Ok(t);
    }
    let vector = |lane: &str, n: u32| -> Option<Ty> {
        Some(match scalar(lane)? {
            Ty::Int { w, signed } => Ty::Vec {
                t: w * n,
                w,
                float: false,
                signed,
            },
            Ty::Float(w) => Ty::Vec {
                t: w * n,
                w,
                float: true,
                signed: true,
            },
            _ => return None,
        })
    };
    let known = if name == "v128" || name == "V128" {
        vector("u64", 2)
    } else if let Some((lane, n)) = name.split_once(" __attribute__((ext_vector_type(") {
        vector(lane, n.trim_end_matches(')').parse()?)
    } else if let Some(rest) = name.strip_prefix("__attribute__((__vector_size__(") {
        let (n, rest) = rest.split_once(" * sizeof(").context("a vector type")?;
        let (_, lane) = rest.split_once(")))) ").context("a vector type")?;
        vector(lane, n.parse()?)
    } else {
        name.rsplit_once('x')
            .and_then(|(lane, n)| vector(lane, n.parse().ok()?))
    };
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let known = known.or_else(|| {
        (name.chars().all(word) && name != "Ctx").then(|| Ty::Struct(clear(name).into()))
    });
    known.with_context(|| format!("the type {name}"))
}

impl Node {
    fn typ(&self) -> Result<Ty> {
        let Named {
            qual_type,
            desugared_qual_type,
        } = &self.ty;
        named(if desugared_qual_type.is_empty() {
            qual_type
        } else {
            desugared_qual_type
        })
        .or_else(|_| named(qual_type))
    }
    fn pointee(&self) -> Result<Ty> {
        let name = self.ty.qual_type.trim_end_matches("const").trim_end();
        named(
            name.strip_suffix('*')
                .with_context(|| format!("the pointer type {name}"))?,
        )
    }
    // of a reference, or a pointer other than the Ctx: what it leads to
    fn leads(&self) -> Option<Result<Ty>> {
        let name = self.ty.qual_type.trim_end_matches("const").trim_end();
        let to = name.strip_suffix('*').or_else(|| name.strip_suffix('&'))?;
        (to.trim_end() != "Ctx").then(|| named(to))
    }
    fn body(&self) -> Option<&Node> {
        self.inner.iter().find(|i| i.kind == "CompoundStmt")
    }
    fn one(&self) -> Result<&Node> {
        match &self.inner[..] {
            [n] => Ok(n),
            _ => bail!("{} with {} parts", self.kind, self.inner.len()),
        }
    }
    fn two(&self) -> Result<(&Node, &Node)> {
        match &self.inner[..] {
            [a, b] => Ok((a, b)),
            _ => bail!("{} with {} parts", self.kind, self.inner.len()),
        }
    }
    // without parentheses and casts that change nothing
    fn bare(&self) -> &Node {
        match (&self.kind[..], &self.cast_kind[..], &self.inner[..]) {
            ("ParenExpr" | "ConstantExpr" | "AttributedStmt" | "ExprWithCleanups", _, [.., n]) => {
                n.bare()
            }
            (
                "ImplicitCastExpr" | "CStyleCastExpr",
                "NoOp" | "FunctionToPointerDecay" | "BuiltinFnToFnPtr",
                [n],
            ) => n.bare(),
            _ => self,
        }
    }
    // the function a call names
    fn callee(&self) -> Result<&str> {
        let mut f = self
            .inner
            .first()
            .context("a call without a function")?
            .bare();
        if f.kind == "GenericSelectionExpr" {
            f = f
                .inner
                .iter()
                .find(|n| n.selected)
                .and_then(|n| n.inner.last())
                .context("no selected case in _Generic")?
                .bare();
        }
        match &f.referenced_decl {
            Some(d) if f.kind == "DeclRefExpr" => Ok(&d.name),
            _ => bail!("a call through {}", f.kind),
        }
    }
    fn is_c(&self) -> bool {
        let n = self.bare();
        match (&n.kind[..], &n.cast_kind[..]) {
            ("ImplicitCastExpr", "LValueToRValue") => n.inner[0].is_c(),
            ("DeclRefExpr", _) => n.referenced_decl.as_ref().is_some_and(|d| {
                d.kind == "ParmVarDecl" && d.name == "c" && d.ty.qual_type.starts_with("Ctx")
            }),
            _ => false,
        }
    }
}

fn has(n: &Node, kind: &str) -> bool {
    n.kind == kind || n.inner.iter().any(|i| has(i, kind))
}

fn is_assignment(n: &Node) -> bool {
    let n = n.bare();
    n.kind == "BinaryOperator" && n.opcode == "="
}

// `table[i].field` of a constant array of structs
fn table(n: &Node) -> Option<(&str, &Node)> {
    let at = n.inner.first()?.bare();
    let (base, i) = (at.kind == "ArraySubscriptExpr").then(|| at.two().ok())??;
    let d = base.bare().inner.first()?.bare().referenced_decl.as_ref()?;
    (d.kind == "VarDecl" && d.ty.qual_type.starts_with("const ")).then_some((&d.name, i))
}

// only assignments and nothing, no calls and declarations
fn assigns(s: &Node) -> bool {
    match &s.kind[..] {
        "NullStmt" => true,
        "CompoundStmt" => s.inner.iter().all(assigns),
        "BinaryOperator" if s.opcode == "=" => !calls(&s.inner[1]),
        "BinaryOperator" => s.opcode == "," && s.inner.iter().all(|i| assigns(i.bare())),
        "CallExpr" => matches!(s.callee(), Ok("add64" | "add32")),
        _ => false,
    }
}

fn calls(n: &Node) -> bool {
    n.kind == "CallExpr" && n.callee().is_ok_and(|f| f.contains("leaf_"))
        || n.inner.iter().any(calls)
}

// whether control can reach the end
fn falls(stmts: &[Node]) -> bool {
    stmts.last().is_none_or(|s| match &s.kind[..] {
        "GotoStmt" | "ReturnStmt" | "BreakStmt" | "ContinueStmt" => false,
        "CompoundStmt" => falls(&s.inner),
        "AttributedStmt" | "LabelStmt" => falls(&s.inner[s.inner.len() - 1..]),
        "IfStmt" => {
            s.inner.len() < 3 || s.inner[1..].iter().any(|i| falls(std::slice::from_ref(i)))
        }
        "CallExpr" => !matches!(
            s.callee(),
            Ok("guest_trap" | "__builtin_trap" | "guest_missing" | "guest_unwind")
        ),
        _ => true,
    })
}

// Macros whose expansion says less than their meaning. A jump calls the address or passes it on as a transfer.
const PRELUDE: &str = r#"#include <rt.h>
extern "C" void lean_barrier(void);
extern "C" void lean_jump(Ctx *, u64);
#undef BARRIER
#define BARRIER lean_barrier()
#undef BORDER
#undef JUMP
#define JUMP(a) { return lean_jump(c, a); }
"#;

const ALONE: &str = r#"#define BORDER
#undef BORDER_MEM
#define BORDER_MEM MEM
#undef BORDER_STORE
#define BORDER_STORE(...) 0
"#;

// The address in the name of an emitted function or one of its copies
fn address(name: &str) -> Option<&str> {
    let (kind, a) = name.rsplit_once('_')?;
    let emitted = matches!(kind, "f" | "plain" | "leaf" | "inline" | "inline_leaf");
    (emitted && u64::from_str_radix(a, 16).is_ok()).then_some(a)
}

// The text with only the emitted functions at `addresses`, the others declared: a file holds a thousand.
fn cut(text: &str, addresses: &[&str]) -> String {
    let mut out = String::new();
    let mut depth = 0;
    for line in text.split_inclusive('\n') {
        let opens = line.matches('{').count() as i32 - line.matches('}').count() as i32;
        if depth > 0 {
            depth += opens;
            continue;
        }
        let head = line.strip_suffix(" {\n").filter(|h| h.ends_with(')'));
        let name = head.and_then(|h| h.split_once("(Ctx *c")?.0.rsplit([' ', '*']).next());
        match name.and_then(address) {
            Some(a) if !addresses.contains(&a) => {
                let _ = writeln!(out, "{};", head.unwrap_or_default());
                depth = opens;
            }
            _ => out.push_str(line),
        }
    }
    out
}

// The declarations of the text, in a namespace of their own, or those of rt.h whose names contain `helper`
fn parse(o: &Options, text: &str, helper: Option<&str>, subject: Subject) -> Result<Vec<Node>> {
    // the syntax tree leaves out what an __asm__ says
    for (i, _) in text.match_indices("__asm__") {
        let alias = || {
            let line = text[..i].rsplit('\n').next()?;
            line.strip_prefix("extern u32 off_")?
                .strip_suffix(' ')?
                .parse::<u32>()
                .ok()?;
            let key = text[i..]
                .lines()
                .next()?
                .strip_prefix("__asm__(\"off_")?
                .strip_suffix("\");")?;
            (!key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-'))
                .then_some(())
        };
        let rest = text[i..]
            .strip_prefix("__asm__(\"\" : \"+r\"(")
            .and_then(|r| r.split_once("));"));
        let name = |s: &str| s.chars().all(|c| c.is_alphanumeric() || c == '_');
        ensure!(
            rest.is_some_and(|(s, _)| name(s)) || alias().is_some(),
            "an __asm__ other than one that names a local"
        );
    }
    let sysroot = o.clang.ancestors().nth(2).unwrap_or(o.clang);
    let (includes, code): (Vec<_>, Vec<_>) = text
        .split_inclusive('\n')
        .partition(|l| l.starts_with("#include"));
    let includes = includes.concat().replace("#include \"rt.h\"\n", "");
    let (bits, border) = match subject {
        Subject::Wrapper { bits, .. } => (
            bits,
            "extern \"C\" void lean_border(void);\n#define BORDER lean_border()\n",
        ),
        Subject::Functions(bits) => (bits, ALONE),
        Subject::Group => (64, ALONE),
    };
    let text = format!(
        "{PRELUDE}{border}{includes}namespace lean_text {{\n{}\n}}\n",
        code.concat()
    );
    let mut clang = Command::new(o.clang)
        .arg(format!("--target=wasm{bits}-unknown-emscripten"))
        .args("-pthread -msimd128 -mtail-call -fwasm-exceptions".split(' '))
        .args("-fno-strict-aliasing -ffp-contract=off -Wno-c++11-narrowing -Wno-c99-designator -w -x c++ -fsyntax-only -Xclang -ast-dump=json -Xclang".split(' '))
        .arg(format!("-ast-dump-filter={}", helper.unwrap_or("lean_text")))
        .arg("--sysroot")
        .arg(sysroot.join("emscripten/cache/sysroot"))
        .arg("-I")
        .arg(o.include)
        .arg("-I")
        .arg(o.folder)
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .with_context(|| format!("starting {}", o.clang.display()))?;
    let mut stdin = clang.stdin.take().context("clang's input")?;
    let feed = std::thread::spawn(move || std::io::Write::write_all(&mut stdin, text.as_bytes()));
    let out = std::io::BufReader::new(clang.stdout.take().context("clang's output")?);
    let mut parser = serde_json::Deserializer::from_reader(out);
    parser.disable_recursion_limit();
    let nodes = parser
        .into_iter()
        .collect::<std::result::Result<Vec<Node>, _>>();
    feed.join()
        .map_err(|_| anyhow::anyhow!("writing to clang"))??;
    ensure!(clang.wait()?.success(), "clang rejects the text");
    Ok(nodes?)
}

// What a text declares
#[derive(Default)]
struct Text<'a> {
    functions: Vec<&'a Node>,
    // the definition, by the id of any declaration
    bodies: HashMap<&'a str, &'a Node>,
    variables: HashMap<&'a str, &'a Node>,
    globals: HashMap<&'a str, &'a Node>,
    // variables and enumerators with a value
    constants: HashMap<&'a str, &'a Node>,
    // by the name in C: the fields by theirs, with their names in Lean. A Ctx at the start is left out.
    structs: HashMap<&'a str, Vec<(&'a str, String, Ty)>>,
    // the struct that `c` is the start of, where the text says so
    object: Option<Ty>,
    // the functions read so far, and those that are being read
    helpers: RefCell<HashMap<&'a str, Rc<Helper>>>,
    busy: RefCell<Vec<String>>,
    // the types of the definitions that are given as arguments
    kinds: RefCell<HashMap<String, String>>,
    out: RefCell<String>,
}

impl<'a> Text<'a> {
    fn new(nodes: &'a [Node]) -> R<Self> {
        let mut t = Self::default();
        let mut earlier = HashMap::new();
        for n in nodes {
            let top = match &n.kind[..] {
                "NamespaceDecl" => &n.inner[..],
                _ => std::slice::from_ref(n),
            };
            t.add(top, &mut earlier, true)?;
        }
        // a definition also stands for the declarations before it
        for f in t.functions.clone() {
            let mut id = &f.previous_decl[..];
            while !id.is_empty() {
                t.bodies.insert(id, f);
                id = earlier.get(id).copied().unwrap_or_default();
            }
        }
        Ok(t)
    }

    fn add(
        &mut self,
        nodes: &'a [Node],
        earlier: &mut HashMap<&'a str, &'a str>,
        global: bool,
    ) -> R {
        for n in nodes {
            match &n.kind[..] {
                "FunctionDecl" => {
                    earlier.insert(&n.id, &n.previous_decl);
                    if n.body().is_some() {
                        self.functions.push(n);
                        self.bodies.insert(&n.id, n);
                    }
                }
                "VarDecl" | "EnumConstantDecl" => {
                    if n.kind == "VarDecl" {
                        self.variables.insert(&n.id, n);
                        if global {
                            self.globals.insert(&n.name, n);
                        }
                    }
                    let fixed = n.kind != "VarDecl" || n.ty.qual_type.starts_with("const ");
                    if let Some(v) = n.inner.iter().find(|_| fixed) {
                        self.constants.insert(&n.id, v);
                    }
                }
                "CXXRecordDecl" | "RecordDecl" if !n.name.is_empty() => {
                    let mut fields = Vec::new();
                    for f in n.inner.iter().filter(|f| f.kind == "FieldDecl") {
                        if f.ty.qual_type == "Ctx" {
                            self.object = Some(Ty::Struct(clear(&n.name).into()));
                            continue;
                        }
                        // the one way to what a pointer in a struct leads to
                        let ty = f.leads().unwrap_or_else(|| f.typ());
                        if let Ok(ty) = ty {
                            fields.push((&f.name[..], clear(&f.name), ty));
                        }
                    }
                    if !fields.is_empty() {
                        self.structs.insert(&n.name, fields);
                    }
                }
                _ => {}
            }
            if n.kind != "FunctionDecl" || n.body().is_some() {
                self.add(&n.inner, earlier, global && n.kind == "LinkageSpecDecl")?;
            }
        }
        Ok(())
    }

    fn function(&self, name: &str) -> R<&'a Node> {
        let mut all = self.functions.iter().filter(|f| f.name == name);
        let f = all.next().with_context(|| format!("{name} has no body"))?;
        ensure!(all.next().is_none(), "several functions {name}");
        Ok(f)
    }

    fn field(&self, of: &Ty, name: &str) -> R<(String, Ty)> {
        let Ty::Struct(s) = of else {
            bail!("a field of {of:?}")
        };
        self.structs
            .iter()
            .find(|(c, _)| clear(c) == **s)
            .and_then(|(_, fields)| fields.iter().find(|f| f.0 == name))
            .map(|f| (f.1.clone(), f.2.clone()))
            .with_context(|| format!("the field {s}.{name}"))
    }

    // the structs a type needs, each behind those in its fields
    fn declare(&self, ty: &Ty, done: &mut BTreeSet<String>, out: &mut String) {
        match ty {
            Ty::Array(of, _) => self.declare(of, done, out),
            Ty::Struct(name) if done.insert(name.to_string()) => {
                let known = self.structs.iter().find(|(c, _)| clear(c) == **name);
                let fields = known.map_or(&[][..], |k| k.1);
                for f in fields {
                    self.declare(&f.2, done, out);
                }
                let _ = write!(out, "\nstructure {name} where\n");
                for (_, name, ty) in fields {
                    let _ = writeln!(out, "  {name} : {} := {}", ty.name(), ty.zero());
                }
            }
            _ => {}
        }
    }
}

// A function of the text as a definition: what it is given, and what it gives back beside its value
struct Helper {
    name: String,
    // how many rounds its loops and its recursion may take
    rounds: bool,
    // functions that are being read around it: it gets them as arguments
    open: BTreeSet<String>,
    // of c, m and own
    takes: Vec<&'static str>,
    gives: Vec<String>,
    arguments: Vec<Argument>,
    // it only computes: no call, no trap, nothing C leaves undefined
    pure: bool,
    ty: Ty,
    // of a returned reference: the place, where the value is its index
    place: Option<expr::Place>,
    // a call inside itself
    again: bool,
}

#[derive(Clone)]
struct Argument {
    name: String,
    ty: Ty,
    // a pointer or reference to a place of the caller
    shared: bool,
}

// !(c == &guest_registers)
fn main_thread(n: &Node) -> Option<()> {
    let n = n.bare();
    match (&n.kind[..], &n.opcode[..]) {
        ("ImplicitCastExpr", _) => main_thread(n.inner.first()?),
        ("CallExpr", _) if n.callee().ok()? == "__builtin_expect" => main_thread(&n.inner[1]),
        ("UnaryOperator", "!") => {
            let e = n.inner[0].bare();
            let (c, g) = e.two().ok()?;
            let g = g.bare();
            let named =
                g.opcode == "&" && g.inner[0].referenced_decl.as_ref()?.name == "guest_registers";
            (e.opcode == "==" && c.is_c() && named).then_some(())
        }
        _ => None,
    }
}

impl Node {
    fn names(&self, name: &str) -> bool {
        self.referenced_decl
            .as_ref()
            .is_some_and(|d| d.name == name)
    }
    // the parameter `c`
    fn is_context(&self) -> bool {
        self.ty.qual_type.ends_with("Ctx *") || self.ty.qual_type == "Ticket *"
    }
}

impl<'a> Text<'a> {
    // the definition a call goes to, if the text has it
    fn body_of(&self, call: &Node) -> Option<&'a Node> {
        let d = call.inner.first()?.bare().referenced_decl.as_ref()?;
        self.bodies.get(&d.id[..]).copied()
    }

    fn dispatcher(&self, find: &Node, worker: bool) -> R {
        fn count(n: &Node, test: &impl Fn(&Node) -> bool) -> usize {
            usize::from(test(n)) + n.inner.iter().map(|c| count(c, test)).sum::<usize>()
        }
        for name in ["guest_targets", "near", "border_on"] {
            let global = self.globals.get(name);
            let reads = count(find, &|n| {
                n.referenced_decl
                    .as_ref()
                    .is_some_and(|d| global.is_some_and(|v| v.id == d.id))
            });
            let bound = reads == count(find, &|n| n.names(name));
            if name == "guest_targets" {
                ensure!(reads == 1 && bound, "expected the dispatch table");
                continue;
            }
            ensure!(
                bound
                    && reads == usize::from(worker)
                    && (name != "near" || global.is_some() == worker),
                "dispatch bitmap or flag {name} does not match the selected worker"
            );
        }
        let crossed = self.function("border_crossed")?;
        ensure!(
            crossed.body().is_some_and(|b| b.inner.is_empty()),
            "expected an empty border_crossed"
        );
        let calls = count(find, &|n| {
            n.kind == "CallExpr" && self.body_of(n).is_some_and(|f| f.id == crossed.id)
        });
        ensure!(
            calls == usize::from(worker),
            "preprocessed dispatch callback does not match the selected worker"
        );
        Ok(())
    }

    fn reading(&self, name: &str) -> bool {
        let busy = self.busy.borrow();
        busy.iter().any(|b| b == name)
    }

    fn names(&self, of: &Ty) -> R<Vec<String>> {
        let known = self.structs.iter().find(|(c, _)| match of {
            Ty::Struct(s) => clear(c) == **s,
            _ => false,
        });
        let (_, fields) = known.with_context(|| format!("the struct {}", of.name()))?;
        Ok(fields.iter().map(|f| f.1.clone()).collect())
    }

    // the bytes of a type, their alignment by nature, and whether they leave no gap
    fn size(&self, ty: &Ty) -> R<(u32, bool)> {
        fn whole(t: &Text, ty: &Ty) -> R<(u32, u32, bool)> {
            Ok(match ty {
                Ty::Bool => (1, 1, true),
                Ty::Array(of, n) => {
                    let (size, align, dense) = whole(t, of)?;
                    (size * n, align, dense)
                }
                Ty::Struct(name) => {
                    let known = t.structs.iter().find(|(c, _)| clear(c) == **name);
                    let (_, fields) = known.with_context(|| format!("the struct {name}"))?;
                    let (mut at, mut most, mut dense) = (0u32, 1, true);
                    for f in fields {
                        let (size, align, d) = whole(t, &f.2)?;
                        dense &= d && at.is_multiple_of(align);
                        at = at.next_multiple_of(align) + size;
                        most = most.max(align);
                    }
                    let size = at.next_multiple_of(most);
                    (size, most, dense && size == at)
                }
                number => (number.width() / 8, number.width() / 8, number.width() > 0),
            })
        }
        let (size, _, dense) = whole(self, ty)?;
        ensure!(size > 0, "the size of {}", ty.name());
        Ok((size, dense))
    }

    // The name of a function's definition: its own, and what tells it from others of that name
    fn title(&self, f: &Node) -> String {
        let given = || f.inner.iter().filter(|i| i.kind == "TemplateArgument");
        let mut name = clear(&f.name);
        for g in given() {
            let short = match named(&g.ty.qual_type) {
                Ok(Ty::Int { w, signed }) => format!("{}{w}", if signed { 'i' } else { 'u' }),
                Ok(Ty::Float(w)) => format!("f{w}"),
                Ok(Ty::Vec { t, .. }) => format!("v{t}"),
                _ => g.value.to_string(),
            };
            let _ = write!(name, "_{short}");
        }
        let mut same = self.functions.iter().filter(|g| g.name == f.name);
        match same.position(|g| g.id == f.id) {
            Some(k) if k > 0 && given().next().is_none() => format!("{name}_{}", k + 1),
            _ => name,
        }
    }

    // A function of the text as a definition, read when it is first needed
    fn helper(&'a self, f: &'a Node) -> R<Rc<Helper>> {
        if let Some(h) = self.helpers.borrow().get(&f.id[..]) {
            return Ok(h.clone());
        }
        let name = self.title(f);
        let mut arguments = Vec::new();
        for p in f
            .inner
            .iter()
            .filter(|p| p.kind == "ParmVarDecl" && !p.is_context())
        {
            let shared = p.leads().is_some() && !p.ty.qual_type.starts_with("const ")
                || p.ty.qual_type.trim_end_matches("const").ends_with('*');
            let ty = p.leads().unwrap_or_else(|| p.typ());
            arguments.push(Argument {
                name: String::new(),
                ty: ty.with_context(|| format!("the parameter {} of {name}", p.name))?,
                shared,
            });
        }
        let back = f.ty.qual_type.split('(').next().unwrap_or_default();
        let by_place = back.trim_end().ends_with('&');
        let ty = if by_place { U64 } else { named(back)? };
        if self.reading(&name) {
            // it is given itself as an argument
            let all: Vec<_> = self.state();
            return Ok(Rc::new(Helper {
                name: format!("{name}'"),
                rounds: false,
                open: BTreeSet::from([name]),
                gives: all.iter().map(|s| (*s).to_owned()).collect(),
                takes: all,
                arguments,
                pure: false,
                ty,
                place: None,
                again: true,
            }));
        }
        // the type it would have as an argument
        let step = "Step L' R'";
        let state = self.state().into_iter().map(|s| match s {
            "c" => "Ctx → ".to_owned(),
            "m" => "Mem → ".to_owned(),
            _ => format!(
                "{} → ",
                self.object.as_ref().map_or(String::new(), Ty::name)
            ),
        });
        let state: String = state.collect();
        let given: String = arguments
            .iter()
            .map(|a| format!("{} → ", a.ty.name()))
            .collect();
        let value = if ty == Ty::Void {
            String::new()
        } else {
            format!("{} → ", ty.name())
        };
        let whole = format!("{state}{given}({state}{value}{step}) → {step}");
        self.kinds.borrow_mut().insert(name.clone(), whole);
        self.busy.borrow_mut().push(name.clone());
        let h = self.define(f, name.clone(), arguments, ty, by_place);
        let h = Rc::new(h.with_context(|| format!("in {name}"))?);
        self.busy.borrow_mut().pop();
        self.helpers.borrow_mut().insert(&f.id, h.clone());
        Ok(h)
    }

    // the definitions read since the last time, with the structs they need
    fn take<'t>(&self, before: &str, locals: impl Iterator<Item = &'t Ty>) -> String {
        let new = std::mem::take(&mut *self.out.borrow_mut());
        let mut structs = String::new();
        let names: BTreeSet<_> = self.structs.keys().map(|n| clear(n)).collect();
        let known = |n: &&String| before.contains(&format!("\nstructure {n} where\n"));
        let mut done: BTreeSet<_> = names.iter().filter(known).cloned().collect();
        let word = |c: char| !c.is_alphanumeric() && c != '_';
        for name in names.iter().filter(|n| new.split(word).any(|w| w == **n)) {
            self.declare(&Ty::Struct((**name).into()), &mut done, &mut structs);
        }
        for ty in locals {
            self.declare(ty, &mut done, &mut structs);
        }
        structs + &new
    }

    fn state(&self) -> Vec<&'static str> {
        let all = ["c", "m", "own"].into_iter();
        all.filter(|s| *s != "own" || self.object.is_some())
            .collect()
    }

    fn define(
        &'a self,
        f: &'a Node,
        name: String,
        mut arguments: Vec<Argument>,
        ty: Ty,
        by_place: bool,
    ) -> R<Helper> {
        let mut r = Reader::new(self, 0);
        (r.helper, r.by_place) = (true, by_place);
        if name == "guest_find" {
            let bytes = match self.globals.get("near") {
                Some(v) => match v.typ()? {
                    Ty::Array(t, n)
                        if n > 0
                            && t.width() == 8
                            && v.ty.qual_type.starts_with("const ")
                            && has(v, "InitListExpr") =>
                    {
                        n
                    }
                    _ => bail!("the dispatch bitmap"),
                },
                None => 0,
            };
            let _ = writeln!(
                self.out.borrow_mut(),
                "\nstructure Border where\n  active : U32\n  mask : U32 → U8\n\ndef nearBytes : Nat := {bytes}"
            );
            r.open.insert("border".into());
            self.kinds
                .borrow_mut()
                .insert("border".into(), "Border".into());
            r.ever.extend(["c".to_owned(), "m".to_owned()]);
        }
        let mut scope = HashSet::new();
        if let Some(ty) = &self.object {
            r.types.insert("own".to_owned(), ty.clone());
            scope.insert("own".to_owned());
        }
        let nodes = f
            .inner
            .iter()
            .filter(|p| p.kind == "ParmVarDecl" && !p.is_context());
        for (p, a) in nodes.zip(&mut arguments) {
            r.declare(p, &mut scope)?;
            a.name = r.locals[&p.id[..]].0.clone();
            if a.shared {
                r.aliases
                    .insert(&p.id, expr::Place::Local(a.name.clone(), a.ty.clone()));
            }
        }
        r.fresh.clear();
        let stmts = &f.body().context("a body")?.inner;
        r.changes(f);
        r.collect(stmts, &None, &Default::default(), &scope)?;
        let mut entry = r.start(stmts, &arguments)?;
        let mut blocks = r.blocks()?;
        blocks.insert("entry".to_owned(), std::mem::take(&mut entry));
        flow::initialized(&blocks, "entry", &r)?;
        entry = blocks.remove("entry").context("the entry")?;

        let order = loops(&entry, &blocks);
        let recursive = r.open.remove(&name);
        let rounds = r.rounds || order.is_none() || recursive;
        let pure = r.tests == 0 && !rounds && r.open.is_empty();
        let state = self.state();
        let gives: Vec<String> = (state.iter())
            .filter(|s| recursive || r.ever.contains(**s))
            .map(|s| (*s).to_owned())
            .chain(
                arguments
                    .iter()
                    .filter(|a| a.shared && r.ever.contains(&a.name))
                    .map(|a| a.name.clone()),
            )
            .collect();
        for b in blocks.values_mut().chain([&mut entry]) {
            if b.code.contains("«ret»") {
                b.reads.extend(gives.iter().cloned());
            }
        }
        let takes: Vec<_> = (state.iter().copied())
            .filter(|s| recursive || entry.reads.contains(*s) || gives.iter().any(|g| g == s))
            .collect();

        let mut fields = BTreeMap::new();
        for n in blocks
            .values()
            .flat_map(|b| &b.reads)
            .filter(|n| *n != "c" && *n != "m")
        {
            let ty = r
                .types
                .get(n)
                .with_context(|| format!("{n} is read before it is written"))?;
            fields.insert(n.clone(), ty.clone());
        }

        // what every part of the definition is given
        let kind = |n: &str| match n {
            "c" => "Ctx".to_owned(),
            "m" => "Mem".to_owned(),
            n => r
                .types
                .get(n)
                .or(arguments.iter().find(|a| a.name == n).map(|a| &a.ty))
                .map_or(String::new(), Ty::name),
        };
        let mut result: Vec<_> = gives.iter().map(|g| kind(g)).collect();
        if ty != Ty::Void {
            result.push(ty.name());
        }
        let step = "Step L' R'";
        let back = if result.is_empty() {
            "Unit".to_owned()
        } else {
            result.join(" → ")
        };
        let back = format!("{back} → {step}");
        let given: Vec<_> = (takes.iter().map(|t| (*t).to_owned()))
            .chain(arguments.iter().map(|a| a.name.clone()))
            .collect();
        let whole = self.kinds.borrow()[&name].clone();
        ensure!(
            !recursive || arguments.iter().all(|a| !a.shared),
            "a recursive function with a pointer to a place"
        );
        let (mut with, mut pass) = (String::new(), String::new());
        if !pure {
            with.push_str(" {L' R' : Type}");
        }
        for g in r.open.iter().chain(recursive.then_some(&name)) {
            let kinds = self.kinds.borrow();
            let _ = write!(
                with,
                " ({g}' : {})",
                if *g == name { &whole } else { &kinds[g] }
            );
            let _ = write!(pass, " {g}'");
        }
        // the blocks take the rounds only to pass them on
        let (mut inner, mut passes) = (with.clone(), pass);
        if r.rounds {
            inner.push_str(" (n : Nat)");
            passes.push_str(" n");
        }
        if rounds {
            with.push_str(" (n : Nat)");
        }
        if !pure {
            let _ = write!(inner, " (ret : {back})");
            passes.push_str(" ret");
        }
        let result = match (&result[..], pure) {
            (_, false) => step.to_owned(),
            ([], _) => "Unit".to_owned(),
            (all, _) => all.join(" × "),
        };

        let ends = |code: &str| {
            let mut out = String::new();
            for line in code.split_inclusive('\n') {
                let Some((before, value)) = line.split_once("«ret»") else {
                    out.push_str(line);
                    continue;
                };
                // what closes a side of an `if` stays behind
                let value = value.trim_end();
                let (value, close) = split_close(value);
                let mut all = gives.clone();
                all.extend((!value.trim().is_empty()).then(|| value.trim().to_owned()));
                let text = match (&all[..], pure) {
                    ([], true) => "()".to_owned(),
                    ([one], true) => one.clone(),
                    (all, true) => format!("({})", all.join(", ")),
                    ([], _) => "ret ()".to_owned(),
                    (all, _) => format!("ret {}", all.join(" ")),
                };
                let _ = writeln!(out, "{before}{text}{close}");
            }
            // to another block: by its label if they go round, else by its name
            let mut rest = &out[..];
            let mut done = String::new();
            while let Some((before, after)) = rest.split_once("«go ") {
                let (label, after) = after.split_once('»').unwrap_or((after, ""));
                done.push_str(before);
                done.push_str(&if order.is_none() {
                    format!("go .{label}")
                } else {
                    format!("{name}.{label}{passes}")
                });
                rest = after;
            }
            done + rest
        };
        let mut out = String::new();
        let mut entry_go = String::new();
        if !blocks.is_empty() {
            let _ = write!(out, "\nnamespace {name}\n\nstructure R where\n");
            for (n, ty) in &fields {
                let _ = writeln!(out, "  {n} : {} := {}", ty.name(), ty.zero());
            }
            let labels: Vec<String> = order
                .clone()
                .unwrap_or_else(|| blocks.keys().cloned().collect());
            let mut go = "";
            if order.is_none() {
                go = " (go : L → St R → Step L' R')";
                out.push_str("\ninductive L where\n");
                for l in &labels {
                    let _ = writeln!(out, "  | {l}");
                }
                entry_go = format!("  let go := rounds ({name}.step{passes}) n\n");
            }
            for l in &labels {
                let code = trim(&ends(&render(&blocks[l], &fields, false)));
                let _ = write!(out, "\ndef {l}{inner}{go} (s : St R) : {result} :=\n{code}");
            }
            if order.is_none() {
                let arms: String = labels
                    .iter()
                    .map(|l| format!("  | .{l}, s => {l}{passes} go s\n"))
                    .collect();
                let _ = write!(out, "\ndef step{inner}{go} : L → St R → Step L' R'\n{arms}");
            }
            let _ = write!(out, "\nend {name}\n");
        }
        let list: String = given
            .iter()
            .map(|g| format!(" ({g} : {})", kind(g)))
            .collect();
        let last = if pure {
            String::new()
        } else {
            format!(" (ret : {back})")
        };
        let title = if recursive {
            format!("{name}.body")
        } else {
            name.clone()
        };
        let r_line = if blocks.is_empty() {
            String::new()
        } else {
            format!("  let r : {name}.R := {{}}\n")
        };
        let code = trim(&(entry_go + &ends(&(r_line + &render(&entry, &fields, true)))));
        let _ = write!(out, "\ndef {title}{with}{list}{last} : {result} :=\n{code}");
        if recursive {
            let none = "_ ".repeat(given.len() + 1);
            let others: String = r.open.iter().map(|g| format!(" {g}'")).collect();
            let with = with
                .replace(" (n : Nat)", "")
                .replace(&format!(" ({name}' : {whole})"), "");
            let _ = write!(
                out,
                "\ndef {name}{with} : Nat → {whole}\n  | 0 => fun {none}=> .more\n  | n + 1 => {name}.body{others} ({name}{others} n) n\n"
            );
        }
        self.out.borrow_mut().push_str(&out);
        Ok(Helper {
            name,
            rounds,
            open: r.open.clone(),
            takes,
            gives,
            arguments,
            pure,
            ty,
            place: r.returned.clone(),
            again: false,
        })
    }
}

// a term, and the parentheses behind it that close something else
fn split_close(s: &str) -> (&str, &str) {
    let mut depth = 0;
    let end = s.char_indices().find(|(_, c)| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth < 0
    });
    s.split_at(end.map_or(s.len(), |e| e.0))
}

// A block with its locals from the state, and with the assignments to fields that something reads
fn render(b: &Block, fields: &BTreeMap<String, Ty>, entry: bool) -> String {
    let mut out = String::new();
    if !entry {
        for (n, from) in [("c", "s.c"), ("m", "s.m"), ("r", "s.r")] {
            let _ = writeln!(out, "  let {n} := {from}");
        }
        for n in b.reads.iter().filter(|n| *n != "c" && *n != "m") {
            let _ = writeln!(out, "  let {n} := r.{n}");
        }
    }
    let mut rest = &b.code[..];
    while let Some((before, after)) = rest.split_once("{ r with") {
        let (list, after) = after.split_once(" }⟩").unwrap_or((after, ""));
        let list: Vec<_> = list
            .split(['«', '»', ' '])
            .filter_map(|n| match n.strip_prefix('~') {
                Some(n) => fields.get(n).map(|ty| format!("{n} := {}", ty.zero())),
                None => fields.contains_key(n).then(|| format!("{n} := {n}")),
            })
            .collect();
        out.push_str(before);
        out.push_str(&if list.is_empty() {
            "r⟩".to_owned()
        } else {
            format!("{{ r with {} }}⟩", list.join(", "))
        });
        rest = after;
    }
    out + rest
}

// The code without the values that no later line reads
fn trim(code: &str) -> String {
    let (mut read, mut kept) = (HashSet::new(), Vec::new());
    for line in code.lines().rev() {
        let name = line
            .strip_prefix("  let ")
            .and_then(|l| l.split(' ').next());
        let whole = line.matches('(').count() == line.matches(')').count();
        if whole && name.is_some_and(|n| !read.contains(n)) {
            continue;
        }
        read.extend(line.split(|c: char| !c.is_alphanumeric() && !"_'".contains(c)));
        kept.push(line);
    }
    kept.reverse();
    kept.join("\n") + "\n"
}

#[derive(Default)]
struct Version {
    arguments: Vec<Argument>,
    entry: Block,
    blocks: BTreeMap<String, Block>,
    types: BTreeMap<String, Ty>,
    outer: BTreeSet<String>,
    stop: BTreeSet<String>,
}

fn version<'a>(o: &Options, text: &'a Text<'a>, function: &str) -> R<Version> {
    let address = address(function).context("an emitted function")?;
    let f = text.function(function)?;
    let all = f.body().context("a body")?;
    // The main thread's copy knows its Ctx; the plain copy for all others has to say the same.
    let stmts = match &all.inner[..] {
        [d, check, set, rest @ ..]
            if d.inner.first().is_some_and(|v| v.name == "guest_registers") =>
        {
            let plain = format!("plain_{address}");
            let test = |n: &Node| main_thread(n).is_some();
            let goes = |n: &Node| {
                let r = n.bare();
                r.kind == "ReturnStmt"
                    && r.inner
                        .first()
                        .is_some_and(|c| c.callee().is_ok_and(|f| f == plain) && c.inner[1].is_c())
            };
            ensure!(
                check.kind == "IfStmt" && test(&check.inner[0]) && goes(&check.inner[1]),
                "the main thread's test"
            );
            let (c, g) = set.two()?;
            ensure!(
                set.opcode == "="
                    && c.names("c")
                    && g.opcode == "&"
                    && g.one()?.names("guest_registers"),
                "the main thread's Ctx"
            );
            let other = text.function(&plain)?.body().context("a body")?;
            let (a, b) = (
                read(o, text, address, f, rest)?,
                read(o, text, address, f, &other.inner)?,
            );
            let same = |a: &Block, b: &Block| a.code == b.code;
            ensure!(
                same(&a.entry, &b.entry)
                    && a.blocks.len() == b.blocks.len()
                    && a.blocks
                        .iter()
                        .all(|(l, x)| b.blocks.get(l).is_some_and(|y| same(x, y))),
                "{plain} is not a copy of {function}"
            );
            return Ok(a);
        }
        stmts => stmts,
    };
    read(o, text, address, f, stmts)
}

fn read<'a>(
    o: &Options,
    text: &'a Text<'a>,
    address: &str,
    f: &'a Node,
    stmts: &'a [Node],
) -> R<Version> {
    let mut r = Reader::new(text, u64::from_str_radix(address, 16)?);
    let mut scope = HashSet::new();
    let mut arguments = Vec::new();
    for p in f
        .inner
        .iter()
        .filter(|p| p.kind == "ParmVarDecl" && !p.is_context())
    {
        r.declare(p, &mut scope)?;
        let (name, ty) = r.locals[&p.id[..]].clone();
        arguments.push(Argument {
            name,
            ty,
            shared: false,
        });
    }
    r.fresh.clear();
    r.changes(f);
    r.collect(stmts, &None, &Default::default(), &scope)?;
    for d in stmts
        .iter()
        .filter(|s| s.kind == "DeclStmt")
        .flat_map(|s| &s.inner)
    {
        r.outer.extend(r.locals.get(&d.id[..]).map(|l| l.0.clone()));
    }
    r.leave(o.to)?;
    let mut entry = Block::default();
    match o.from {
        Some(from) => r.enter(from)?,
        None => entry = r.start(stmts, &arguments).context("at the entry")?,
    }
    let mut blocks = r.blocks()?;
    if o.from.is_none() {
        blocks.insert("entry".to_owned(), entry);
        flow::initialized(&blocks, "entry", &r)?;
        entry = blocks.remove("entry").context("the entry")?;
    }
    Ok(Version {
        arguments,
        entry,
        blocks,
        types: r.types,
        outer: r.outer,
        stop: r.stop,
    })
}

/// The definitions of functions of a text, or of all: an emitted one with its replacement beside it, any other by its
/// own name
pub fn lean(o: &Options, functions: &[&str], old: &str, new: Option<&str>) -> Result<String> {
    let read = |bits| translate(o, functions, old, new, Subject::Functions(bits));
    let wide = read(64)?;
    if functions.contains(&"guest_find") {
        ensure!(read(32)? == wide, "different dispatch lookup on wasm32");
    }
    Ok(wide)
}

pub fn dispatch_bitmap(text: &str) -> R<Option<&str>> {
    let mut masks = text
        .lines()
        .filter_map(|line| line.strip_prefix("static const u8 near[] = "));
    let mask = masks.next();
    ensure!(masks.next().is_none(), "duplicate dispatch bitmap");
    mask.map(|s| {
        s.strip_prefix('{')
            .and_then(|s| s.strip_suffix("};"))
            .context("invalid dispatch bitmap")
    })
    .transpose()
}

pub fn group_member(o: &Options, function: &str, text: &str) -> Result<String> {
    ensure!(
        o.from.is_none() && o.to.is_empty(),
        "expected a whole function"
    );
    ensure!(address(function).is_some(), "expected an emitted function");
    translate(o, &[function], text, None, Subject::Group)
}

#[derive(Clone, Copy)]
enum Subject<'a> {
    Functions(u8),
    Group,
    Wrapper {
        symbol: &'a str,
        entry: u64,
        bits: u8,
        dispatch: &'a str,
        worker: bool,
    },
}

fn translate(
    o: &Options,
    functions: &[&str],
    old: &str,
    new: Option<&str>,
    subject: Subject<'_>,
) -> Result<String> {
    let mut out = format!(
        "prelude\nimport Rt\nopen Rt\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\n/- As `fw lean` read it. Generated. -/\nnoncomputable section\nnamespace {}\n",
        o.name
    );
    let addresses: Vec<_> = functions.iter().filter_map(|f| address(f)).collect();
    let nodes = |which: &str, text: &str| {
        let part = match addresses[..] {
            [] => text.to_owned(),
            _ => cut(text, &addresses),
        };
        let nodes =
            parse(o, &part, None, subject).with_context(|| format!("reading the {which} text"))?;
        // The single-threaded model would erase the ordering of these accesses.
        fn ordered(n: &Node) -> bool {
            n.kind == "AtomicExpr"
                || n.ty.qual_type.split_whitespace().any(|s| s == "volatile")
                || n.inner.iter().any(ordered)
        }
        ensure!(
            !matches!(subject, Subject::Group) || !nodes.iter().any(ordered),
            "ordered access in group"
        );
        Ok::<_, anyhow::Error>(nodes)
    };
    let source = old;
    let old = nodes("old", source)?;
    let new = new.map(|t| nodes("new", t)).transpose()?;
    let new = match (new, subject) {
        (
            Some(nodes),
            Subject::Wrapper {
                symbol,
                entry,
                dispatch,
                worker,
                ..
            },
        ) => Some(wrapped(nodes, symbol, entry, dispatch, worker)?),
        (nodes, _) => nodes,
    };
    let old = Text::new(&old)?;
    let new = new.as_deref().map(Text::new).transpose()?;
    let all: Vec<_> = old.functions.iter().map(|f| &f.name[..]).collect();
    let functions = if functions.is_empty() {
        &all[..]
    } else {
        functions
    };
    for name in functions {
        if address(name).is_some() {
            let texts = [("Old", Some(&old)), ("New", new.as_ref())];
            let mut versions = Vec::new();
            for (which, text) in texts {
                let Some(text) = text else { continue };
                let v = version(o, text, name)
                    .with_context(|| format!("{name} ({})", which.to_lowercase()))?;
                let new = text.take(&out, v.types.values());
                out.push_str(&new);
                versions.push((which, v));
            }
            let within = functions.len() > 1;
            emit(
                o,
                &versions,
                within.then_some(*name),
                matches!(subject, Subject::Wrapper { .. }),
                &mut out,
            )?;
        } else if old.functions.iter().any(|f| f.name == *name) {
            let f = old.function(name)?;
            if *name == "guest_find" {
                old.dispatcher(f, dispatch_bitmap(source)?.is_some())?;
            }
            old.helper(f)?;
        } else {
            // of rt.h
            let nodes = parse(o, "", Some(name), subject)?;
            let text = Text::new(&nodes)?;
            text.helper(text.function(name)?)?;
            let new = text.take(&out, [].iter());
            out.push_str(&new);
        }
    }
    let rest = old.take(&out, [].iter());
    out.push_str(&rest);
    let _ = write!(out, "\nend {}\n", o.name);
    Ok(out)
}

fn emit(
    o: &Options,
    versions: &[(&str, Version)],
    within: Option<&str>,
    wrapper: bool,
    out: &mut String,
) -> R {
    let mut fields = BTreeMap::new();
    let mut labels = BTreeSet::new();
    let mut inner = BTreeSet::new();
    for (_, v) in versions {
        labels.extend(v.blocks.keys().chain(&v.stop).cloned());
        // behind a stretch every local counts that it assigns and that is still in scope there
        let left = |b: &Block| {
            b.exits
                .iter()
                .flat_map(|e| &e.assigned)
                .filter(|n| v.outer.contains(*n))
                .cloned()
                .collect::<Vec<_>>()
        };
        let left: BTreeSet<_> = v
            .blocks
            .values()
            .filter(|_| o.from.is_some())
            .flat_map(left)
            .collect();
        for n in v
            .blocks
            .values()
            .flat_map(|b| &b.reads)
            .chain(&left)
            .filter(|n| *n != "c" && *n != "m")
        {
            if !v.outer.contains(n) {
                inner.insert(n.clone());
            }
            let ty = v
                .types
                .get(n)
                .with_context(|| format!("{n} is read before it is written"))?;
            ensure!(
                fields.entry(n.clone()).or_insert(ty.clone()).name() == ty.name(),
                "{n} has two types"
            );
        }
    }
    if let Some(name) = within {
        let _ = write!(out, "\nnamespace {name}\n");
    }
    out.push_str("\nstructure R where\n");
    for (n, ty) in &fields {
        let _ = writeln!(out, "  {n} : {} := {}", ty.name(), ty.zero());
    }
    if o.from.is_some() {
        let gone: Vec<_> = inner
            .iter()
            .map(|n| format!("{n} := {}", fields[n].zero()))
            .collect();
        let kept = if gone.is_empty() {
            "r".to_owned()
        } else {
            format!("{{ r with {} }}", gone.join(", "))
        };
        let _ = write!(
            out,
            "\n-- outside the stretch, where the locals of its inner scopes do not exist\ndef R.out (r : R) : R := {kept}\n"
        );
    }
    out.push_str("\ninductive L where\n");
    for l in &labels {
        let _ = writeln!(out, "  | {l}");
    }
    let mut known: HashMap<(String, String), String> = HashMap::new();
    for (version, v) in versions {
        let _ = write!(out, "\nnamespace {version}\n");
        let params = |rounds, guarded| match (rounds, guarded) {
            (true, true) => " (n : Nat) (active' : Ctx → Mem → Bool)",
            (false, true) => " (active' : Ctx → Mem → Bool)",
            (true, false) => " (n : Nat)",
            (false, false) => "",
        };
        if o.from.is_none() {
            let args: String = v
                .arguments
                .iter()
                .map(|a| format!(" ({} : {})", a.name, a.ty.name()))
                .collect();
            let _ = write!(
                out,
                "\ndef entry{} (c : Ctx) (m : Mem){args} : Step L R :=\n  let r : R := {{}}\n{}",
                params(v.entry.rounds, v.entry.guarded),
                trim(&render(&v.entry, &fields, true))
            );
        }
        let mut arms = String::new();
        for l in &labels {
            let Some(b) = v.blocks.get(l) else {
                let _ = writeln!(arms, "  | .{l}, _ => .trap");
                continue;
            };
            let code = trim(&render(b, &fields, false));
            let name = known
                .entry((l.clone(), code))
                .or_insert_with_key(|(l, code)| {
                    let _ = write!(
                        out,
                        "\ndef {l}{} (s : St R) : Step L R :=\n{code}",
                        params(b.rounds, b.guarded)
                    );
                    format!("{version}.{l}")
                });
            let given = if b.rounds { " n" } else { "" };
            let active = if b.guarded { " active'" } else { "" };
            let _ = writeln!(arms, "  | .{l}, s => {name}{given}{active} s");
        }
        let rounds = v.blocks.values().any(|b| b.rounds);
        let _ = write!(
            out,
            "\ndef step{} : L → St R → Step L R\n{}\nend {version}\n",
            params(rounds, wrapper && *version == "New"),
            if arms.is_empty() {
                "  | l, _ => nomatch l\n"
            } else {
                &arms
            }
        );
    }
    if let Some(name) = within {
        let _ = write!(out, "\nend {name}\n");
    }
    Ok(())
}

// Only a final call of the copy can share the wrapper's returns and unwind edges.
fn wrapped(
    nodes: Vec<Node>,
    symbol: &str,
    address: u64,
    dispatch: &str,
    worker: bool,
) -> R<Vec<Node>> {
    use crate::lift::LOAD_BASE;

    fn bind(n: &mut Node, game: &str, targets: &mut HashMap<&str, (String, bool, bool)>) -> R {
        if n.kind == "CallExpr"
            && let [f, c] = &mut n.inner[..]
        {
            if f.cast_kind == "LValueToRValue"
                && f.one()?
                    .referenced_decl
                    .as_ref()
                    .is_some_and(|d| d.id == game)
            {
                ensure!(c.is_c(), "another context for the original");
                f.cast_kind = "NoOp".to_owned();
                return Ok(());
            }
            if f.cast_kind == "FunctionToPointerDecay"
                && let [r] = &mut f.inner[..]
                && let Some(d) = &mut r.referenced_decl
                && d.name == "call"
            {
                ensure!(c.is_c(), "another context for a copy");
                let (name, guarded, used) =
                    targets.get_mut(&d.id[..]).context("unknown copy call")?;
                d.name.clone_from(name);
                n.guarded = *guarded;
                *used = true;
                return Ok(());
            }
        }
        if n.kind == "CallExpr"
            && let [f, c, a] = &n.inner[..]
            && f.bare().names("guest_call")
        {
            ensure!(
                c.is_c() && a.cast_kind == "LValueToRValue" && a.one()?.kind == "DeclRefExpr",
                "expected an indirect guest call"
            );
        }
        if let Some(d) = &n.referenced_decl {
            ensure!(
                d.id != game && d.name != "call",
                "escaped wrapper argument or copy"
            );
            ensure!(
                self::address(&d.name).is_none(),
                "copy bypasses a helper for {}",
                d.name
            );
        }
        for child in &mut n.inner {
            bind(child, game, targets)?;
        }
        Ok(())
    }

    let text = Text::new(&nodes)?;
    let name = format!("wrap_{symbol}");
    let mut gate = text.function(&name)?.clone();
    let [ctx, game, body] = &mut gate.inner[..] else {
        bail!("wrapper signature")
    };
    ensure!(
        ctx.is_context()
            && game.name == "game"
            && game.ty.qual_type == "Fn *"
            && body.kind == "CompoundStmt",
        "wrapper parameters"
    );
    let last = body.inner.pop().context("empty wrapper")?;
    let copy = text.body_of(&last).context("no final copy")?;
    ensure!(
        last.kind == "CallExpr" && last.callee()? == "call" && last.two()?.1.is_c(),
        "expected call to copy"
    );
    let addr = |f: &Node| {
        f.inner
            .first()
            .filter(|t| t.kind == "TemplateArgument")
            .and_then(|t| t.value.as_u64())
    };
    ensure!(
        addr(copy) == address.checked_add(LOAD_BASE) && addr(copy).is_some(),
        "wrong copy"
    );
    let mut targets = HashMap::new();
    for f in text
        .functions
        .iter()
        .filter(|f| f.name == "call" && f.id != copy.id)
    {
        let Some(a) = addr(f) else { continue };
        let name = format!(
            "f_{:x}",
            a.checked_sub(LOAD_BASE)
                .context("copy target below image")?
        );
        let stmts = &f.body().context("copy helper")?.inner[..];
        let (guarded, stmt) = match stmts {
            [guard, s]
                if guard.kind == "CallExpr"
                    && guard.inner.len() == 1
                    && guard.callee()? == "lean_border" =>
            {
                (true, s.bare())
            }
            [s] => (false, s.bare()),
            _ => bail!("unexpected copy helper"),
        };
        let direct = stmt.kind == "ReturnStmt";
        ensure!(
            direct != dispatch.contains(&format!("] = {{{a:#x}, ")),
            "wrong copy dispatch for {name}"
        );
        ensure!(
            guarded == (worker && direct),
            "wrong copy border for {name}"
        );
        if direct {
            let tail = stmt.one()?;
            ensure!(
                tail.kind == "CallExpr" && tail.callee()? == name && tail.two()?.1.is_c(),
                "wrong direct copy target"
            );
        } else {
            let [_, c, arg] = &stmt.inner[..] else {
                bail!("guest call arguments")
            };
            ensure!(
                stmt.kind == "CallExpr"
                    && stmt.callee()? == "guest_call"
                    && c.is_c()
                    && arg.kind == "SubstNonTypeTemplateParmExpr"
                    && arg.two()?.1.kind == "IntegerLiteral"
                    && arg
                        .two()?
                        .1
                        .value
                        .as_str()
                        .and_then(|v| v.parse::<u64>().ok())
                        == Some(a),
                "wrong guest copy target"
            );
        }
        targets.insert(&f.id[..], (name, guarded, false));
    }
    body.inner.push(copy.body().context("copy body")?.clone());
    bind(body, &game.id, &mut targets)?;
    ensure!(
        targets.values().all(|(_, _, used)| *used),
        "unused copy helper"
    );
    gate.inner.remove(1);
    gate.name = format!("f_{address:x}");
    let mut functions = vec![gate];
    for &helper in &text.functions {
        if helper.name != name && helper.name != "call" {
            ensure!(
                !helper.inner.iter().any(Node::is_context),
                "another context helper in wrapper"
            );
            functions.push(helper.clone());
        }
    }
    Ok(functions)
}

pub fn wrapped_lean(
    o: &Options,
    symbol: &str,
    entry: u64,
    old: &str,
    new: &str,
    dispatch: &str,
) -> R<String> {
    let address = entry
        .checked_add(crate::lift::LOAD_BASE)
        .context("wrapper address")?;
    let near = dispatch_bitmap(dispatch)?;
    if let Some(near) = near {
        let slot = format!("] = {{{address:#x}, 0, w_{entry:x}}},");
        let row = dispatch
            .lines()
            .find_map(|line| line.strip_prefix('[')?.strip_suffix(&slot))
            .context("missing wrapper dispatch")?
            .parse::<usize>()?;
        let bits = near
            .split(',')
            .nth(row / 8)
            .context("missing wrapper bit")?
            .parse::<u8>()?;
        ensure!(
            bits & (1 << (row % 8)) == 0,
            "wrapper reachable with an active worker"
        );
    }
    let read = |bits| {
        translate(
            o,
            &[&format!("f_{entry:x}")],
            old,
            Some(new),
            Subject::Wrapper {
                symbol,
                entry,
                bits,
                dispatch,
                worker: near.is_some(),
            },
        )
    };
    let wide = read(64)?;
    ensure!(read(32)? == wide, "different wrapper on wasm32");
    Ok(wide)
}
