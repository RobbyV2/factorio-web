// Statements: the blocks of a function and the ways between them.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write as _,
    rc::Rc,
};

use anyhow::{Context, bail, ensure};

use super::{
    Argument, Node, R, Text, Ty, U64, assigns, clear,
    expr::{Place, Val, constant, value},
    falls, has, is_assignment,
};
use crate::lift::LOAD_BASE;

// What comes after a statement
pub(super) type Next<'a> = Option<Rc<Then<'a>>>;
pub(super) enum Then<'a> {
    Block(&'a [Node], Next<'a>, Around<'a>),
    Jump(String),
    Test(&'a Node, Next<'a>, Next<'a>),
    Step(&'a Node, Next<'a>),
    // the end of the sides of an `if`, where the block goes on
    Meet(usize),
}

// Where an exception of a call, `break` and `continue` go
#[derive(Clone, Default)]
pub(super) struct Around<'a> {
    pad: Option<String>,
    out: Next<'a>,
    again: Next<'a>,
}

struct Start<'a> {
    stmts: &'a [Node],
    next: Next<'a>,
    around: Around<'a>,
}

// A way out of a block: the locals sure to be assigned there, and those declared anew without a value.
pub(super) struct Exit {
    to: String,
    pub assigned: BTreeSet<String>,
    lost: BTreeSet<String>,
}

#[derive(Default)]
pub(super) struct Block {
    // a local's name in « » stands for its assignment to the field, if it has one
    pub code: String,
    pub reads: BTreeSet<String>,
    pub exits: Vec<Exit>,
    // it calls something that takes a number of rounds
    pub rounds: bool,
    pub guarded: bool,
}

pub(super) struct Reader<'a> {
    pub text: &'a Text<'a>,
    // a function of the text, not an emitted one
    pub helper: bool,
    // whether its loops, or those of what it calls, take a number of rounds; what it calls while that is being read
    pub rounds: bool,
    pub open: BTreeSet<String>,
    pub entry: u64,
    pub locals: HashMap<&'a str, (String, Ty)>,
    // references and pointers, as the places they lead to
    pub aliases: HashMap<&'a str, Place>,
    // what is known of a local that is set once
    pub ranges: HashMap<&'a str, (i128, i128)>,
    changed: HashSet<&'a str>,
    pub types: BTreeMap<String, Ty>,
    // locals declared without a value
    pub fresh: BTreeSet<String>,
    // locals that code behind a stretch can still name
    pub outer: BTreeSet<String>,
    labels: HashMap<&'a str, String>,
    starts: HashMap<String, Start<'a>>,
    // the locals in scope at each label, and at each statement of a helper
    visible: HashMap<String, HashSet<String>>,
    todo: Vec<String>,
    seen: BTreeSet<String>,
    pub stop: BTreeSet<String>,
    // the block being written
    at: String,
    counter: usize,
    temporaries: usize,
    pub block: Block,
    pub tests: usize,
    assigned: BTreeSet<String>,
    lost: BTreeSet<String>,
    // written by the expression being read, by the side of an if being read, and since the last fork of a helper
    pub pending: BTreeSet<String>,
    written: BTreeSet<String>,
    since: BTreeSet<String>,
    // for each `Meet`, what every way to it assigns and has written
    meets: Vec<Vec<(BTreeSet<String>, BTreeSet<String>)>>,
    // written at all
    pub ever: BTreeSet<String>,
    around: Around<'a>,
    // of a function that returns a reference
    pub returned: Option<Place>,
    pub by_place: bool,
}

struct Callee {
    code: String,
    ty: Ty,
}

impl<'a> Reader<'a> {
    pub fn line(&mut self, s: &str) {
        let _ = writeln!(self.block.code, "  {s}");
    }

    pub fn read(&mut self, name: &str) -> String {
        if !self.assigned.contains(name) {
            self.block.reads.insert(name.to_owned());
        }
        name.to_owned()
    }

    pub fn set(&mut self, name: &str, code: &str) {
        // the type keeps Lean from guessing what a later c.x0 is
        let ty = match name {
            "c" => " : Ctx".to_owned(),
            _ => match self.types.get(name) {
                Some(ty @ (Ty::Struct(_) | Ty::Array(..))) => format!(" : {}", ty.name()),
                _ => String::new(),
            },
        };
        self.line(&format!("let {name}{ty} := {code}"));
        self.wrote(name);
    }

    pub fn temporary(&mut self) -> String {
        self.temporaries += 1;
        format!("t_{}", self.temporaries)
    }

    pub fn wrote(&mut self, name: &str) {
        self.assigned.insert(name.to_owned());
        self.lost.remove(name);
        self.pending.insert(name.to_owned());
        self.written.insert(name.to_owned());
        self.since.insert(name.to_owned());
        self.ever.insert(name.to_owned());
    }

    pub fn new(text: &'a Text<'a>, entry: u64) -> Self {
        Reader {
            text,
            helper: Default::default(),
            rounds: Default::default(),
            open: Default::default(),
            entry,
            locals: Default::default(),
            aliases: Default::default(),
            ranges: Default::default(),
            changed: Default::default(),
            types: Default::default(),
            fresh: Default::default(),
            outer: Default::default(),
            labels: Default::default(),
            starts: Default::default(),
            visible: Default::default(),
            todo: Default::default(),
            seen: Default::default(),
            stop: Default::default(),
            at: Default::default(),
            counter: Default::default(),
            temporaries: Default::default(),
            block: Default::default(),
            tests: Default::default(),
            assigned: Default::default(),
            lost: Default::default(),
            pending: Default::default(),
            written: Default::default(),
            since: Default::default(),
            meets: Default::default(),
            ever: Default::default(),
            around: Default::default(),
            returned: Default::default(),
            by_place: Default::default(),
        }
    }

    // the state on the way out of a block
    fn state(&mut self, to: &str) -> String {
        self.read("c");
        self.read("m");
        let exit = Exit {
            to: to.to_owned(),
            assigned: self.assigned.clone(),
            lost: self.lost.clone(),
        };
        self.block.exits.push(exit);
        let kept = |n: &&String| self.visible.get(to).is_none_or(|v| v.contains(*n));
        let mut fields = String::new();
        for n in self
            .assigned
            .iter()
            .filter(|a| *a != "c" && *a != "m" && !a.contains('\''))
            .filter(kept)
        {
            let _ = write!(fields, " «{n}»");
        }
        // the jump ends the life of a local whose scope it leaves
        for n in self.alive().iter().filter(|n| !kept(n)) {
            let _ = write!(fields, " «~{n}»");
        }
        format!("⟨c, m, {{ r with{fields} }}⟩")
    }

    // the locals that may have a value here
    fn alive(&self) -> BTreeSet<String> {
        let names = self
            .visible
            .get(&self.at)
            .into_iter()
            .flatten()
            .chain(&self.assigned)
            .chain(&self.lost);
        names
            .filter(|n| *n != "c" && *n != "m" && !n.contains('\''))
            .cloned()
            .collect()
    }

    fn visit(&mut self, label: &str) {
        if !self.stop.contains(label) && self.seen.insert(label.to_owned()) {
            self.todo.push(label.to_owned());
        }
    }

    fn jump(&mut self, label: &str) {
        let state = self.state(label);
        self.line(&if self.helper {
            format!("«go {label}» {state}")
        } else if self.stop.contains(label) {
            format!(".exit .{label} {state}")
        } else {
            format!(".goto .{label} {state}")
        });
        self.visit(label);
    }

    fn synthetic(&mut self) -> String {
        self.counter += 1;
        let label = format!("{}_{}", self.at, self.counter);
        self.visible
            .insert(label.clone(), self.alive().into_iter().collect());
        label
    }

    // One place for what several ways lead to
    fn join(&mut self, next: Next<'a>) -> Next<'a> {
        let short = match next.as_deref() {
            None | Some(Then::Jump(_)) => true,
            Some(Then::Block([s, ..], ..)) => matches!(&s.kind[..], "LabelStmt" | "GotoStmt"),
            _ => false,
        };
        if short {
            return next;
        }
        let label = self.synthetic();
        self.starts.insert(
            label.clone(),
            Start {
                stmts: &[],
                next,
                around: self.around.clone(),
            },
        );
        Some(Rc::new(Then::Jump(label)))
    }

    // Names the locals and finds the labels, which a goto reaches from anywhere. `outer` has the names in scope.
    pub fn collect(
        &mut self,
        stmts: &'a [Node],
        next: &Next<'a>,
        around: &Around<'a>,
        outer: &HashSet<String>,
    ) -> R {
        let mut scope = outer.clone();
        for (i, s) in stmts.iter().enumerate() {
            let rest = Then::Block(&stmts[i + 1..], next.clone(), around.clone());
            let rest: Next<'a> = Some(Rc::new(rest));
            let mut s = s;
            while let "LabelStmt" | "CaseStmt" | "DefaultStmt" = &s.kind[..] {
                let inner = s.inner.last().context("a label before nothing")?;
                if s.kind == "LabelStmt" {
                    let label = self.label(&s.name);
                    self.labels.insert(&s.decl_id, label.clone());
                    self.visible.insert(label.clone(), scope.clone());
                    let start = Start {
                        stmts: std::slice::from_ref(inner),
                        next: rest.clone(),
                        around: around.clone(),
                    };
                    ensure!(
                        self.starts.insert(label, start).is_none(),
                        "two labels {}",
                        s.name
                    );
                }
                s = inner;
            }
            // a loop with a #pragma
            let s = if s.kind == "AttributedStmt" {
                s.bare()
            } else {
                s
            };
            if self.helper && matches!(&s.kind[..], "IfStmt" | "SwitchStmt") {
                self.visible.insert(s.id.clone(), scope.clone());
            }
            match &s.kind[..] {
                "DeclStmt" => {
                    for d in s
                        .inner
                        .iter()
                        .filter(|d| d.kind == "VarDecl" && d.name != "guest_registers")
                    {
                        self.declare(d, &mut scope)?;
                    }
                }
                "CompoundStmt" => self.collect(&s.inner, &rest, around, &scope)?,
                "IfStmt" | "CXXTryStmt" | "CXXCatchStmt" => {
                    for part in s.inner.iter().filter(|p| p.kind.ends_with("Stmt")) {
                        self.collect(std::slice::from_ref(part), &rest, around, &scope)?;
                    }
                }
                "SwitchStmt" => {
                    let body = s.inner.last().context("an empty switch")?;
                    let around = Around {
                        out: rest.clone(),
                        ..around.clone()
                    };
                    self.collect(std::slice::from_ref(body), &rest, &around, &scope)?;
                }
                "DoStmt" | "WhileStmt" | "ForStmt" => {
                    ensure!(!has(s, "LabelStmt"), "a label inside a loop");
                    self.collect(&s.inner, &None, around, &scope)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub fn declare(&mut self, d: &'a Node, scope: &mut HashSet<String>) -> R {
        let (base, ty) = match d.leads() {
            // the index of the place it leads to
            Some(_) if d.kind == "VarDecl" => (format!("{}_at", clear(&d.name)), U64),
            Some(ty) => (clear(&d.name), ty?),
            None => (clear(&d.name), d.typ()?),
        };
        let mut name = base.clone();
        let mut n = 1;
        while scope.contains(&name) || self.types.get(&name).is_some_and(|t| t.name() != ty.name())
        {
            n += 1;
            name = format!("{base}{n}");
        }
        scope.insert(name.clone());
        self.types.insert(name.clone(), ty.clone());
        if d.inner.iter().all(|i| i.kind.ends_with("Attr")) {
            self.fresh.insert(name.clone());
        }
        self.locals.insert(&d.id, (name, ty));
        Ok(())
    }

    // L_<address> as the offset from the function's entry, which survives a game update that moves the function
    fn label(&self, name: &str) -> String {
        match name
            .split_once('_')
            .map(|(p, a)| (p, u64::from_str_radix(a, 16)))
        {
            Some((p @ ("L" | "R"), Ok(a))) => match a.checked_sub(self.entry) {
                Some(d) => format!("{p}{d:x}"),
                None => format!("{p}_m{:x}", self.entry - a),
            },
            _ => name.to_owned(),
        }
    }

    fn call(&mut self, n: &'a Node) -> R<Option<Callee>> {
        if n.kind != "CallExpr" {
            return Ok(None);
        }
        if let Some(f) = self.mine(n) {
            // The weak definition in dispatch.c can be replaced at link time.
            if self.open.contains("border") && f.name == "border_crossed" {
                ensure!(
                    n.inner.len() == 1
                        && n.typ()? == Ty::Void
                        && f.inner.iter().any(|a| a.kind == "WeakAttr"),
                    "expected the weak dispatch callback"
                );
                return Ok(Some(Callee {
                    code: "(.host \"border_crossed\")".into(),
                    ty: Ty::Void,
                }));
            }
            return Ok(None);
        }
        let name = n.callee()?;
        let args = &n.inner[1..];
        let address =
            |p: &str| Some(u64::from_str_radix(name.strip_prefix(p)?, 16).ok()? + LOAD_BASE);
        if let Some(a) = address("leaf_").or_else(|| address("inline_leaf_")) {
            let (c, args) = args.split_first().context("a leaf without c")?;
            ensure!(c.is_c(), "a leaf with another Ctx");
            let args = self.operands(&args.iter().collect::<Vec<_>>())?;
            let of = |w| {
                args.iter()
                    .filter(|v| v.ty.width() == w)
                    .map(|v| v.code.clone())
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            ensure!(
                args.iter().all(|v| matches!(v.ty.width(), 64 | 128)),
                "a leaf's argument"
            );
            return Ok(Some(Callee {
                code: format!("(.leaf {a:#x} [{}] [{}])", of(64), of(128)),
                ty: n.typ()?,
            }));
        }
        let code = if let Some(a) = address("f_").or_else(|| address("inline_")) {
            if n.guarded {
                self.block.guarded = true;
                let pad = self.pad();
                self.line(&format!(
                    "pick (fun (k : Ctx → Mem → Step L R) => if active' c m then .call (.host \"border_crossed\") c m ({pad}) (fun c m _ => k c m) else k c m) fun c m =>"
                ));
            }
            format!("(.guest {a:#x})")
        } else if ["imp_", "hook_", "w_"].iter().any(|p| name.starts_with(p)) {
            format!("(.host \"{name}\")")
        } else if name == "guest_call" || name == "lean_jump" {
            format!("(.guest {})", self.expr(&args[1])?.a())
        } else if let Some((_, args)) = args.split_first().filter(|(c, _)| c.is_c()) {
            let mut list = Vec::new();
            for a in self.operands(&args.iter().collect::<Vec<_>>())? {
                list.push(self.int(a, U64)?.code);
            }
            return Ok(Some(Callee {
                code: format!("(.host \"{name}\" [{}])", list.join(", ")),
                ty: n.typ()?,
            }));
        } else {
            return Ok(None);
        };
        ensure!(args[0].is_c(), "a call with another Ctx");
        Ok(Some(Callee { code, ty: Ty::Void }))
    }

    fn pad(&mut self) -> String {
        match self.around.pad.clone() {
            None => "fun c m => .throw c m".to_owned(),
            Some(label) => {
                let state = self.state(&label);
                self.visit(&label);
                format!("fun c m => .goto .{label} {state}")
            }
        }
    }

    // Writes the call. What follows it goes on in the same block, with a new Ctx and memory.
    fn perform(&mut self, f: &Callee, to: &[&'a Node], local: Option<Place>) -> R {
        self.read("c");
        self.read("m");
        self.tests += 1;
        let pad = self.pad();
        let v = if to.is_empty() && local.is_none() {
            "_"
        } else {
            "(v : V128)"
        };
        self.line(&format!(
            ".call {} c m ({pad}) fun (c : Ctx) (m : Mem) {v} =>",
            f.code
        ));
        self.wrote("c");
        self.wrote("m");
        let mut v = value(f.ty.clone(), format!("v.setWidth {}", f.ty.width()));
        if let Some(p) = local {
            self.store(&p, &v)?;
        }
        for n in to.iter().rev() {
            let p = self.place(n)?;
            ensure!(n.typ()? == f.ty, "a leaf's result converted");
            self.store(&p, &v)?;
            v = self.load(&p)?;
        }
        Ok(())
    }

    // Writes everything from these statements to the ends of the block.
    fn go(&mut self, stmts: &'a [Node], next: &Next<'a>) -> R {
        let Some((s, rest)) = stmts.split_first() else {
            return self.end(next);
        };
        let after: Next<'a> = if rest.is_empty() {
            next.clone()
        } else {
            Some(Rc::new(Then::Block(
                rest,
                next.clone(),
                self.around.clone(),
            )))
        };
        let s = if s.kind == "AttributedStmt" {
            s.bare()
        } else {
            s
        };
        match &s.kind[..] {
            // the text of every __asm__ is checked before
            "NullStmt" | "GCCAsmStmt" => {}
            "LabelStmt" => {
                let label = self.labels[&s.decl_id[..]].clone();
                self.jump(&label);
                return Ok(());
            }
            "CaseStmt" | "DefaultStmt" => {
                return self.go(
                    std::slice::from_ref(s.inner.last().context("a case before nothing")?),
                    &after,
                );
            }
            "CompoundStmt" => return self.go(&s.inner, &after),
            _ if leaves(s).is_some() => {
                // `x = ({ return ..; 0; })`: nothing of the statement comes before the return
                let (alone, out) = leaves(s).context("a return")?;
                ensure!(alone, "a return inside an expression that does more");
                return self.go(out, &None);
            }
            "DeclStmt" => {
                for d in s.inner.iter().filter(|d| d.kind == "VarDecl") {
                    let (name, ty) = self
                        .locals
                        .get(&d.id[..])
                        .with_context(|| format!("the local {}", d.name))?
                        .clone();
                    let init = d.inner.iter().find(|i| !i.kind.ends_with("Attr"));
                    match (init, &ty) {
                        (Some(init), _) if d.leads().is_some() => self.alias(d, init)?,
                        (Some(init), _) => match self.call(init.bare())? {
                            Some(f) => {
                                ensure!(f.ty == ty, "a result converted");
                                self.perform(&f, &[], Some(Place::Local(name, ty)))?;
                            }
                            None => {
                                let v = self
                                    .effect(init, true)?
                                    .context("a declaration of nothing")?;
                                if !self.changed.contains(&d.id[..]) {
                                    self.ranges.insert(&d.id, v.range);
                                }
                                self.set(&name, &v.code);
                            }
                        },
                        (None, Ty::Array(..) | Ty::Struct(_)) => {
                            self.set(&name, &format!("unset \"{name}\""));
                        }
                        _ => {
                            self.assigned.remove(&name);
                            self.lost.insert(name);
                        }
                    }
                }
            }
            "GotoStmt" => {
                let label = self
                    .labels
                    .get(&s.target_label_decl_id[..])
                    .context("a goto to nowhere")?
                    .clone();
                self.jump(&label);
                return Ok(());
            }
            "BreakStmt" => {
                let out = self.around.out.clone();
                ensure!(out.is_some(), "a break outside a loop");
                return self.end(&out);
            }
            "ContinueStmt" => {
                let again = self.around.again.clone();
                ensure!(again.is_some(), "a continue outside a loop");
                return self.end(&again);
            }
            "ReturnStmt" if self.helper => {
                let v = match s.inner.first() {
                    Some(e) if self.by_place => Some(self.leads_back(e)?),
                    Some(e) => self.effect(e, true)?,
                    None => None,
                };
                self.line(&match v {
                    Some(v) if v.ty != Ty::Void => format!("«ret» {}", v.a()),
                    _ => "«ret»".to_owned(),
                });
                return Ok(());
            }
            "ReturnStmt" => {
                self.read("c");
                self.read("m");
                let code = match s.inner.first().map(Node::bare) {
                    None => ".ret c m 0".to_owned(),
                    Some(e) => match self.call(e)? {
                        Some(f) => format!(".tail {} c m", f.code),
                        None => {
                            // a method of a literal needs parentheses
                            let v = self.expr(e)?.a();
                            let v = if v.starts_with(|c: char| c.is_ascii_digit()) {
                                format!("({v})")
                            } else {
                                v
                            };
                            format!(".ret c m ({v}.setWidth 128)")
                        }
                    },
                };
                self.line(&code);
                return Ok(());
            }
            "CXXTryStmt" => {
                let (body, handler) = s.two()?;
                let block = handler.inner.last().context("an empty handler")?;
                let [g] = &block.inner[..] else {
                    bail!("a handler that does more than jump")
                };
                ensure!(g.kind == "GotoStmt", "a handler that does more than jump");
                let label = self.labels[&g.target_label_decl_id[..]].clone();
                // the empty block puts the pad back
                let next = Some(Rc::new(Then::Block(&[], after, self.around.clone())));
                self.around.pad = Some(label);
                return self.go(&body.inner, &next);
            }
            "IfStmt" => return self.branch(s, after),
            "SwitchStmt" => return self.switch(s, after),
            "DoStmt" | "WhileStmt" | "ForStmt" => return self.repeat(s, after),
            _ => {
                let b = s.bare();
                if b.kind == "CallExpr" {
                    let end = match b.callee()? {
                        "guest_trap" | "__builtin_trap" | "guest_missing" => Some(".trap"),
                        "guest_unwind" => Some(".throw c m"),
                        "lean_barrier" => return self.go(rest, next),
                        _ => None,
                    };
                    if let Some(end) = end {
                        self.tests += 1;
                        self.read("c");
                        self.read("m");
                        self.line(end);
                        return Ok(());
                    }
                }
                // x = y = f(): from the right
                let (mut to, mut call) = (Vec::new(), b);
                while let ("BinaryOperator", "=", [x, v]) =
                    (&call.kind[..], &call.opcode[..], &call.inner[..])
                {
                    to.push(x);
                    call = v.bare();
                    if call.cast_kind == "LValueToRValue" && is_assignment(&call.inner[0]) {
                        call = call.inner[0].bare();
                    }
                }
                match self.call(call)? {
                    Some(f) => self.perform(&f, &to, None)?,
                    None => {
                        self.effect(s, false)?;
                    }
                }
            }
        }
        self.go(rest, next)
    }

    fn end(&mut self, next: &Next<'a>) -> R {
        let Some(then) = next else {
            if self.helper {
                self.line("«ret»");
            } else {
                self.read("c");
                self.read("m");
                self.line(".ret c m 0");
            }
            return Ok(());
        };
        match &**then {
            Then::Block(stmts, next, around) => {
                self.around = around.clone();
                self.go(stmts, next)
            }
            Then::Meet(id) => {
                self.line(&format!("«meet {id}»"));
                let way = (self.assigned.clone(), self.since.clone());
                self.meets[*id].push(way);
                Ok(())
            }
            Then::Jump(label) => {
                self.jump(label);
                Ok(())
            }
            Then::Step(step, next) => {
                self.effect(step, false)?;
                self.end(next)
            }
            Then::Test(test, yes, no) => self.decide(test, yes.clone(), no.clone()),
        }
    }

    fn split(
        &mut self,
        test: &str,
        yes: impl FnOnce(&mut Self) -> R,
        no: impl FnOnce(&mut Self) -> R,
    ) -> R {
        match test {
            "true" => return yes(self),
            "false" => return no(self),
            _ => {}
        }
        let before = self.fork();
        self.line(&format!("if {test} then ("));
        yes(self)?;
        self.block.code.pop();
        self.block.code.push_str(")\n");
        self.line("else");
        self.back(before);
        no(self)
    }

    // what the other side of a fork starts from
    fn fork(&self) -> Fork<'a> {
        Fork(
            self.assigned.clone(),
            self.lost.clone(),
            self.since.clone(),
            self.around.clone(),
        )
    }

    fn back(&mut self, f: Fork<'a>) {
        (self.assigned, self.lost, self.since, self.around) = (f.0, f.1, f.2, f.3);
    }

    // Goes one of two ways. A second test that changes something is asked only behind the first.
    fn decide(&mut self, test: &'a Node, yes: Next<'a>, no: Next<'a>) -> R {
        let mut b = test.bare();
        while b.kind == "ImplicitCastExpr" && b.cast_kind == "IntegralToBoolean" {
            b = b.one()?.bare();
        }
        let then = |t, a, b| Some(Rc::new(Then::Test(t, a, b)));
        match &b.opcode[..] {
            "&&" if self.acts(b)? => {
                let no = self.join(no);
                self.decide(&b.inner[0], then(&b.inner[1], yes, no.clone()), no)
            }
            "||" if self.acts(b)? => {
                let yes = self.join(yes);
                self.decide(&b.inner[0], yes.clone(), then(&b.inner[1], yes, no))
            }
            "!" if self.acts(b)? => self.decide(b.one()?, no, yes),
            _ => {
                let v = match self.call(b)? {
                    Some(f) => {
                        let name = self.temporary();
                        let place = Place::Local(name, f.ty.clone());
                        self.perform(&f, &[], Some(place.clone()))?;
                        self.load(&place)?
                    }
                    None => self.expr(test)?,
                };
                self.split(&v.truth()?, |r| r.end(&yes), |r| r.end(&no))
            }
        }
    }

    // whether an expression changes anything
    fn acts(&self, n: &'a Node) -> R<bool> {
        let changes = match &n.kind[..] {
            "BinaryOperator" => n.opcode == "=",
            "UnaryOperator" => matches!(&n.opcode[..], "++" | "--"),
            "CompoundAssignOperator" | "CXXOperatorCallExpr" => true,
            "CallExpr" => match self.mine(n) {
                Some(f) => !self.text.helper(f)?.gives.is_empty(),
                None => n.inner.get(1).is_some_and(Node::is_c),
            },
            _ => false,
        };
        for i in &n.inner {
            if changes || self.acts(i)? {
                return Ok(true);
            }
        }
        Ok(changes)
    }

    // The sides of a fork and what follows them. An emitted function goes on at a label of its own, a function of the
    // text in the same block, which takes what the sides have changed.
    fn meet(
        &mut self,
        s: &'a Node,
        next: Next<'a>,
        sides: impl FnOnce(&mut Self, Next<'a>) -> R,
    ) -> R {
        let apart = ["LabelStmt", "ForStmt", "WhileStmt", "DoStmt"];
        if !self.helper || apart.iter().any(|k| has(s, k)) {
            let next = self.join(next);
            return sides(self, next);
        }
        let id = self.meets.len();
        self.meets.push(Vec::new());
        let before = self.fork();
        let code = std::mem::take(&mut self.block.code);
        self.since.clear();
        sides(self, Some(Rc::new(Then::Meet(id))))?;
        let mut inner = std::mem::replace(&mut self.block.code, code);
        let ways = std::mem::take(&mut self.meets[id]);
        self.back(before);
        if ways.is_empty() {
            self.block.code.push_str(&inner);
            return Ok(());
        }
        let scope = &self.visible[&s.id];
        let state = |n: &str| matches!(n, "c" | "m" | "own");
        let mut names: BTreeSet<String> = ways.iter().flat_map(|w| w.1.clone()).collect();
        names.retain(|n| state(n) || scope.contains(n));
        // without a value on some way: it has none behind the fork
        let whole = |n: &String| ways.iter().all(|w| w.0.contains(n));
        names.retain(|n| state(n) || whole(n) || !self.lost.contains(n));
        for n in names.iter().filter(|n| !whole(n)) {
            self.read(n);
        }
        let types: String = names
            .iter()
            .map(|n| match &n[..] {
                "c" => "Ctx → ".to_owned(),
                "m" => "Mem → ".to_owned(),
                n => format!("{} → ", self.types[n].name()),
            })
            .collect();
        let list: Vec<_> = names.iter().map(String::as_str).collect();
        let (types, with, take) = match &list[..] {
            [] => (
                "Unit → ".to_owned(),
                "()".to_owned(),
                "(_ : Unit)".to_owned(),
            ),
            _ => (types, list.join(" "), list.join(" ")),
        };
        inner = inner.replace(&format!("«meet {id}»"), &format!("k {with}"));
        self.line(&format!("pick (fun (k : {types}_) =>"));
        self.block.code.push_str(inner.trim_end());
        self.block.code.push_str(&format!(") fun {take} =>\n"));
        for n in &names {
            self.wrote(n);
        }
        self.end(&next)
    }

    // A returned reference is the index of its place. The rest of the place is the same at every return.
    fn leads_back(&mut self, e: &'a Node) -> R<Val> {
        let p = self.place(e)?;
        let (place, i) = p.point(&value(U64, "·".to_owned()));
        let same = |p: &Place| format!("{p:?}") == format!("{place:?}");
        ensure!(
            self.returned.as_ref().is_none_or(same),
            "references to different things"
        );
        self.returned = Some(place);
        self.int(i.unwrap_or(constant(U64, 0)), U64)
    }

    fn branch(&mut self, s: &'a Node, next: Next<'a>) -> R {
        let (test, yes, no) = match &s.inner[..] {
            [t, y] => (t, y, None),
            [t, y, n] => (t, y, Some(n)),
            _ => bail!("an if with {} parts", s.inner.len()),
        };
        let (yes, no) = (
            std::slice::from_ref(yes),
            no.map_or(&[][..], std::slice::from_ref),
        );
        if self.acts(test)? {
            let both = falls(yes) && falls(no);
            let ways = |r: &mut Self, next: Next<'a>| {
                let side = |s| Some(Rc::new(Then::Block(s, next.clone(), r.around.clone())));
                let (yes, no) = (side(yes), side(no));
                r.decide(test, yes, no)
            };
            return if both {
                self.meet(s, next, ways)
            } else {
                ways(self, next)
            };
        }
        let test = self.expr(test)?.truth()?;
        if test != "true" && test != "false" && yes.iter().chain(no).all(assigns) {
            let mark = (self.fork(), self.tests, self.temporaries);
            let code = self.block.code.clone();
            let (reads, written) = (self.block.reads.clone(), self.written.clone());
            self.select(&test, yes, no)?;
            if self.tests == mark.1 {
                return self.end(&next);
            }
            // a side that may end needs a way of its own
            self.back(mark.0);
            (self.tests, self.temporaries, self.block.code) = (mark.1, mark.2, code);
            (self.block.reads, self.written) = (reads, written);
        }
        let sides = |r: &mut Self, next: Next<'a>| {
            r.split(&test, |r| r.go(yes, &next), |r| r.go(no, &next))
        };
        if falls(yes) && falls(no) {
            self.meet(s, next, sides)
        } else {
            sides(self, next)
        }
    }

    // Assignments only: every local they change becomes a choice.
    fn select(&mut self, test: &str, yes: &'a [Node], no: &'a [Node]) -> R {
        let (code, before) = (std::mem::take(&mut self.block.code), self.assigned.clone());
        let mut sides = Vec::new();
        for side in [yes, no] {
            self.assigned = before.clone();
            self.written.clear();
            self.straight(side)?;
            self.written.retain(|n| !n.contains('\''));
            sides.push((
                std::mem::take(&mut self.block.code),
                std::mem::take(&mut self.written),
            ));
        }
        self.assigned = before;
        let all: BTreeSet<_> = sides.iter().flat_map(|s| s.1.clone()).collect();
        for n in all
            .iter()
            .filter(|n| sides.iter().any(|s| !s.1.contains(*n)))
        {
            self.read(n);
        }
        let list = all.iter().cloned().collect::<Vec<_>>().join(", ");
        let tuple = if all.len() == 1 {
            list
        } else {
            format!("({list})")
        };
        self.block.code = code;
        self.line(&format!("let {tuple} := if {test} then ("));
        self.block.code.push_str(&sides[0].0);
        self.line(&format!("{tuple}) else ("));
        self.block.code.push_str(&sides[1].0);
        self.line(&format!("{tuple})"));
        for n in &all {
            self.wrote(n);
        }
        Ok(())
    }

    fn straight(&mut self, stmts: &'a [Node]) -> R {
        for s in stmts {
            match &s.kind[..] {
                "NullStmt" => {}
                "CompoundStmt" => self.straight(&s.inner)?,
                _ => {
                    self.effect(s, false)?;
                }
            }
        }
        Ok(())
    }

    fn switch(&mut self, s: &'a Node, next: Next<'a>) -> R {
        let (on, body) = s.two()?;
        let on = self.expr(on)?;
        self.meet(s, next, |r, next| {
            let mut default = None;
            let before = r.fork();
            // a way out even where nothing follows
            let out = Some(Rc::new(Then::Block(&[], next.clone(), r.around.clone())));
            r.around.out = out.clone();
            for (i, mut c) in body.inner.iter().enumerate() {
                while let "CaseStmt" | "DefaultStmt" = &c.kind[..] {
                    if c.kind == "DefaultStmt" {
                        default = Some(i);
                    } else {
                        ensure!(c.inner.len() == 2, "a range of cases");
                        let v = r.expr(&c.inner[0])?.constant.context("a case")?;
                        let is = constant(on.ty.clone(), v).code;
                        r.line(&format!("if {} == {is} then (", on.a()));
                        r.go(&body.inner[i..], &next)?;
                        r.block.code.pop();
                        r.block.code.push_str(
                            ")
",
                        );
                        r.line("else");
                        r.back(before.clone());
                        r.around.out = out.clone();
                    }
                    c = c.inner.last().context("a case before nothing")?;
                }
            }
            match default {
                Some(i) => r.go(&body.inner[i..], &next),
                None => r.end(&next),
            }
        })
    }

    // A loop is a block of its own that goes back to itself.
    fn repeat(&mut self, s: &'a Node, next: Next<'a>) -> R {
        let outside = self.around.clone();
        let leave = |next| Some(Rc::new(Then::Block(&[], next, outside.clone())));
        let within = |out: &Next<'a>, again: &Next<'a>| Around {
            pad: outside.pad.clone(),
            out: out.clone(),
            again: again.clone(),
        };
        let out = if has(s, "BreakStmt") {
            self.join(next)
        } else {
            next
        };
        let head = self.synthetic();
        // the counter lives as long as the loop
        let counter = s
            .inner
            .first()
            .filter(|_| s.kind == "ForStmt")
            .into_iter()
            .flat_map(|d| &d.inner);
        let counter: Vec<_> = counter
            .filter_map(|d| self.locals.get(&d.id[..]))
            .map(|l| l.0.clone())
            .collect();
        self.visible
            .entry(head.clone())
            .or_default()
            .extend(counter);
        let again: Next<'a> = Some(Rc::new(Then::Jump(head.clone())));
        let some = |n: &'a Node| (!n.kind.is_empty()).then_some(n);
        let (first, test, step, body) = match (&s.kind[..], &s.inner[..]) {
            ("DoStmt", [body, test]) if never(test) => {
                let out = leave(out);
                self.around = within(&out, &out);
                return self.go(std::slice::from_ref(body), &out);
            }
            ("DoStmt", [body, test]) => {
                let out = leave(out);
                let test = Some(Rc::new(Then::Test(test, again, out.clone())));
                let start = Start {
                    stmts: std::slice::from_ref(body),
                    next: test.clone(),
                    around: within(&out, &test),
                };
                self.starts.insert(head.clone(), start);
                self.jump(&head);
                return Ok(());
            }
            ("WhileStmt", [test, body]) => (None, Some(test), None, body),
            ("ForStmt", [first, _, test, step, body]) => {
                (some(first), some(test), some(step), body)
            }
            (kind, parts) => bail!("{kind} with {} parts", parts.len()),
        };
        let again = match step {
            Some(step) => Some(Rc::new(Then::Step(step, again))),
            None => again,
        };
        let body: Next<'a> = Some(Rc::new(Then::Block(
            std::slice::from_ref(body),
            again.clone(),
            within(&leave(out.clone()), &again),
        )));
        let start = match test {
            Some(test) => Some(Rc::new(Then::Test(test, body, out))),
            None => body,
        };
        self.starts.insert(
            head.clone(),
            Start {
                stmts: &[],
                next: start,
                around: outside.clone(),
            },
        );
        let jump = Some(Rc::new(Then::Jump(head)));
        match first {
            Some(first) => self.go(std::slice::from_ref(first), &jump),
            None => self.end(&jump),
        }
    }

    // Reads every block that can be reached.
    pub fn blocks(&mut self) -> R<BTreeMap<String, Block>> {
        let mut blocks = BTreeMap::new();
        while let Some(label) = self.todo.pop() {
            let start = self
                .starts
                .remove(&label)
                .with_context(|| format!("no code at {label}"))?;
            let block = self
                .block(&label, start.stmts, &start.next, start.around)
                .with_context(|| format!("at {label}"))?;
            blocks.insert(label, block);
        }
        Ok(blocks)
    }

    fn block(
        &mut self,
        label: &str,
        stmts: &'a [Node],
        next: &Next<'a>,
        around: Around<'a>,
    ) -> R<Block> {
        (self.at, self.counter, self.around) = (label.to_owned(), 0, around);
        self.temporaries = 0;
        self.block = Block::default();
        self.assigned.clear();
        self.lost.clear();
        self.go(stmts, next)?;
        Ok(std::mem::take(&mut self.block))
    }

    // The function's first block, with its arguments known
    pub fn start(&mut self, stmts: &'a [Node], arguments: &[Argument]) -> R<Block> {
        self.at = "entry".to_owned();
        self.assigned = arguments.iter().map(|a| a.name.clone()).collect();
        self.go(stmts, &None)?;
        Ok(std::mem::take(&mut self.block))
    }

    // From a label, where code outside goes in
    pub fn enter(&mut self, label: &str) -> R {
        let label = self.label(label);
        ensure!(self.starts.contains_key(&label), "no label {label}");
        self.visit(&label);
        Ok(())
    }

    pub fn leave(&mut self, labels: &[String]) -> R {
        self.stop = labels.iter().map(|l| self.label(l)).collect();
        for l in &self.stop {
            ensure!(self.starts.contains_key(l), "no label {l}");
        }
        Ok(())
    }

    // the definition a call goes to: an emitted function stays a call for the world to answer
    pub fn mine(&self, call: &Node) -> Option<&'a Node> {
        let f = self.text.body_of(call)?;
        (self.helper || super::address(&f.name).is_none()).then_some(f)
    }

    // Notes the locals that are set after their declaration: those named anywhere but where they are read.
    pub fn changes(&mut self, n: &'a Node) {
        for i in &n.inner {
            let i = i.bare();
            let read = n.cast_kind == "LValueToRValue" && i.kind == "DeclRefExpr";
            if let Some(d) = i.referenced_decl.as_ref().filter(|_| !read) {
                self.changed.insert(&d.id);
            }
            self.changes(i);
        }
    }
}

#[derive(Clone)]
struct Fork<'a>(
    BTreeSet<String>,
    BTreeSet<String>,
    BTreeSet<String>,
    Around<'a>,
);

fn never(n: &Node) -> bool {
    let n = n.bare();
    match &n.kind[..] {
        "ImplicitCastExpr" => n.inner.iter().all(never),
        "IntegerLiteral" => n.value == "0",
        _ => n.kind == "CXXBoolLiteralExpr" && n.value == false,
    }
}

// `({ return ..; })` in a statement: the statements from the return on, and whether nothing else stands around it
fn leaves(n: &Node) -> Option<(bool, &[Node])> {
    if n.kind == "StmtExpr" {
        let body = &n.inner.first()?.inner;
        let first = body.first()?.kind == "ReturnStmt";
        return first.then_some((true, &body[..1]));
    }
    if n.kind.ends_with("Stmt") && n.kind != "DeclStmt" {
        return None;
    }
    let (at, (alone, out)) = n
        .inner
        .iter()
        .enumerate()
        .find_map(|(k, i)| Some((k, leaves(i)?)))?;
    let others = n.inner.iter().enumerate().filter(|(k, _)| *k != at);
    Some((alone && others.map(|o| o.1).all(quiet), out))
}

// neither loads nor changes anything
fn quiet(n: &Node) -> bool {
    !matches!(
        &n.kind[..],
        "CallExpr" | "CXXOperatorCallExpr" | "CompoundAssignOperator"
    ) && !matches!(&n.opcode[..], "=" | "++" | "--")
        && n.cast_kind != "IntegralToPointer"
        && n.inner.iter().all(quiet)
}

// Whether the blocks go round in a circle. If not, an order with each behind those it goes to.
pub(super) fn loops(entry: &Block, blocks: &BTreeMap<String, Block>) -> Option<Vec<String>> {
    fn visit(
        b: &Block,
        blocks: &BTreeMap<String, Block>,
        open: &mut Vec<String>,
        done: &mut Vec<String>,
    ) -> bool {
        b.exits.iter().all(|e| {
            if done.contains(&e.to) {
                return true;
            }
            if open.contains(&e.to) || !blocks.contains_key(&e.to) {
                return false;
            }
            open.push(e.to.clone());
            let fine = visit(&blocks[&e.to], blocks, open, done);
            open.pop();
            done.push(e.to.clone());
            fine
        })
    }
    let mut done = Vec::new();
    visit(entry, blocks, &mut Vec::new(), &mut done).then_some(done)
}

// A local without a value must be assigned on every way to where it is read.
pub(super) fn initialized(blocks: &BTreeMap<String, Block>, first: &str, r: &Reader) -> R {
    let fresh = r.fresh.clone();
    // for each block the fresh locals that may be without a value on entry
    let none = fresh.clone();
    let mut open: HashMap<&str, BTreeSet<&String>> =
        HashMap::from([(first, none.iter().collect())]);
    let mut todo = vec![first];
    while let Some(at) = todo.pop() {
        let Some(block) = blocks.get(at) else {
            continue;
        };
        let here = open[at].clone();
        if let Some(n) = here.iter().find(|n| block.reads.contains(**n)) {
            bail!("{n} may be read before it has a value, at {at}");
        }
        for e in &block.exits {
            let out: BTreeSet<_> = fresh
                .iter()
                .filter(|n| e.lost.contains(*n) || here.contains(n) && !e.assigned.contains(*n))
                .collect();
            let known = open.contains_key(&e.to[..]);
            let to = open.entry(&e.to).or_default();
            let size = to.len();
            to.extend(out);
            if !known || to.len() > size {
                todo.push(&e.to);
            }
        }
    }
    Ok(())
}
