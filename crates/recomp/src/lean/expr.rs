// What an expression is worth, and the places it names.
use std::{
    collections::{BTreeSet, HashSet},
    rc::Rc,
};

use anyhow::{Context, bail, ensure};

use super::{Helper, Node, R, Reader, Ty, U64, clear, is_assignment, named, table};

#[derive(Clone, Debug)]
pub(super) struct Val {
    pub ty: Ty,
    pub code: String,
    // the value of an integer constant, as its bits
    pub constant: Option<u128>,
    // an int that is 1 or 0 as this Bool says
    truth: Option<String>,
    // the C value of an integer lies between these
    pub range: (i128, i128),
}

impl Ty {
    fn range(&self) -> (i128, i128) {
        match *self {
            Ty::Int { w, signed: true } => (-1 << (w - 1), (1 << (w - 1)) - 1),
            Ty::Int { w, signed: false } if w < 127 => (0, (1 << w) - 1),
            _ => (0, i128::MAX),
        }
    }
    fn holds(&self, r: (i128, i128)) -> bool {
        self.range().0 <= r.0 && r.1 <= self.range().1
    }
}

pub(super) fn value(ty: Ty, code: String) -> Val {
    Val {
        range: ty.range(),
        ty,
        code,
        constant: None,
        truth: None,
    }
}

// an int that is 1 or 0
fn truth(ty: Ty, t: String) -> Val {
    Val {
        truth: Some(t.clone()),
        range: (0, 1),
        ..value(ty.clone(), format!("b2i {} {}", ty.width(), arg(&t)))
    }
}

fn zero(ty: &Ty) -> Val {
    match ty {
        Ty::Int { .. } => constant(ty.clone(), 0),
        Ty::Float(_) | Ty::Vec { .. } => value(ty.clone(), format!("0#{}", ty.width())),
        Ty::Bool => value(Ty::Bool, "false".to_owned()),
        _ => value(ty.clone(), format!("({} : {})", ty.zero(), ty.name())),
    }
}

// a pointer without its cast to bytes
fn bytes_of(n: &Node) -> &Node {
    let n = n.bare();
    match &n.cast_kind[..] {
        "BitCast" => bytes_of(&n.inner[0]),
        _ => n,
    }
}

fn mask(w: u32) -> u128 {
    if w == 128 { !0 } else { (1 << w) - 1 }
}

pub(super) fn constant(ty: Ty, v: u128) -> Val {
    let v = v & mask(ty.width());
    let code = if v < 10 {
        format!("{v}#{}", ty.width())
    } else {
        format!("{v:#x}#{}", ty.width())
    };
    let exact = if matches!(ty, Ty::Int { signed: true, .. }) {
        signed(v, ty.width())
    } else {
        v as i128
    };
    Val {
        constant: Some(v),
        range: (exact, exact),
        ..value(ty, code)
    }
}

fn signed(v: u128, w: u32) -> i128 {
    ((v << (128 - w)) as i128) >> (128 - w)
}

// `a + k` for a constant k
fn offset(a: &str, k: i128) -> String {
    match k {
        0 => a.to_owned(),
        k if k < 0 => format!("{} - {:#x}", arg(a), -k),
        k => format!("{} + {k:#x}", arg(a)),
    }
}

fn plain(op: &str) -> R<&'static str> {
    Ok(match op {
        "+" => "plus",
        "-" => "minus",
        "*" => "times",
        "/" => "over",
        _ => bail!("{op} on floating-point values"),
    })
}

// the Lean test for a comparison, whether it takes the operands in the other order, and whether it is the opposite
fn compare(op: &str, ty: &Ty) -> R<(String, bool, bool)> {
    let (swap, not) = (matches!(op, ">" | ">="), op == "!=");
    let f = match (op, ty) {
        ("==" | "!=", Ty::Float(w)) => format!("feq{w}"),
        ("<" | ">", Ty::Float(w)) => format!("flt{w}"),
        ("<=" | ">=", Ty::Float(w)) => format!("fle{w}"),
        ("==" | "!=", _) => "(· == ·)".to_owned(),
        ("<" | ">", Ty::Int { signed, .. }) => {
            if *signed { "BitVec.slt" } else { "BitVec.ult" }.to_owned()
        }
        ("<=" | ">=", Ty::Int { signed, .. }) => {
            if *signed { "BitVec.sle" } else { "BitVec.ule" }.to_owned()
        }
        _ => bail!("{op} on {ty:?}"),
    };
    Ok((f, swap, not))
}

fn lane(v: &Val, i: u32) -> R<Val> {
    let Ty::Vec { w, .. } = v.ty else {
        bail!("a lane of {:?}", v.ty)
    };
    Ok(value(v.ty.lane()?, format!("lane {w} {} {i}", v.a())))
}

// the function of rt.h that a call with vectors means
fn vector_helper(name: &str, v: &[Val]) -> R<String> {
    let all = v.iter().map(Val::a).collect::<Vec<_>>().join(" ");
    let Some(Ty::Vec {
        w, float, signed, ..
    }) = v.first().map(|v| v.ty.clone())
    else {
        bail!("the function {name}")
    };
    let (stem, _) = name
        .rsplit_once('_')
        .with_context(|| format!("the function {name}"))?;
    Ok(match stem {
        "vfadd" | "vfsub" | "vfmul" | "vfdiv" | "vfmax" | "vfmin" | "vfmaxnm" | "vfminnm"
            if float =>
        {
            format!("map2 {w} {}{w} {all}", &stem[1..])
        }
        "vfsqrt" if float => format!("map1 {w} fsqrt{w} {}", v[0].a()),
        "vrnda" if float => format!("map1 {w} rnda{w} {all}"),
        "vfma" if float => format!("map3 {w} fma{w} {all}"),
        "vshl" => format!("vshl {w} {signed} {all}"),
        _ => bail!("the function {name}"),
    })
}

// a term that can stand as an argument
fn arg(s: &str) -> String {
    let atom = !s.contains(' ') && !s.starts_with(['-', '!', '~']) || {
        let mut depth = 0;
        let closed = s.char_indices().all(|(i, c)| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth > 0 || i + 1 == s.len()
        });
        s.starts_with('(') && closed
    };
    if atom { s.to_owned() } else { format!("({s})") }
}

impl Val {
    pub fn a(&self) -> String {
        arg(&self.code)
    }
    pub fn truth(&self) -> R<String> {
        Ok(match (&self.truth, &self.ty) {
            (Some(t), _) => t.clone(),
            (_, Ty::Bool) => self.code.clone(),
            (_, Ty::Int { w, .. }) => match self.constant {
                Some(v) => (v != 0).to_string(),
                None => format!("{} != 0#{w}", self.a()),
            },
            _ => bail!("a condition of type {:?}", self.ty),
        })
    }
}

enum Pointer {
    Guest(String, u64), // an address and a constant added to it
    Slot(u32),          // c->x + n
    Vector(u32),        // c->v + n
    Object(Place),      // a local or a part of one
}

#[derive(Clone, Debug)]
pub(super) enum Place {
    Local(String, Ty),
    Lane(Box<Place>, u32),
    Slot(String, Ty), // a field of Ctx
    Pair(u32),        // two general slots as one vector
    Guest(String, u64, Ty),
    Field(Box<Place>, String, Ty),
    Item(Box<Place>, Box<Val>, Ty), // of an array, with the index
    Value(Val),                     // no place, only read
}

impl Place {
    fn ty(&self) -> R<Ty> {
        Ok(match self {
            Place::Local(_, ty)
            | Place::Slot(_, ty)
            | Place::Guest(_, _, ty)
            | Place::Field(_, _, ty)
            | Place::Item(_, _, ty) => ty.clone(),
            Place::Lane(p, _) => p.ty()?.lane()?,
            Place::Pair(_) => named("v128")?,
            Place::Value(v) => v.ty.clone(),
        })
    }

    // The place with its one index that varies set to `with`, and what that index was
    pub fn point(&self, with: &Val) -> (Place, Option<Val>) {
        match self {
            Place::Field(p, f, ty) => {
                let (p, i) = p.point(with);
                (Place::Field(Box::new(p), f.clone(), ty.clone()), i)
            }
            Place::Item(p, i, ty) => (
                Place::Item(p.clone(), Box::new(with.clone()), ty.clone()),
                Some((**i).clone()),
            ),
            p => (p.clone(), None),
        }
    }
}

// the names in a piece of Lean
fn words(code: &str) -> HashSet<&str> {
    code.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'')
        .collect()
}

// an index as a natural number
fn nat(i: &Val) -> String {
    i.constant
        .map_or_else(|| format!("{}.toNat", i.a()), |k| k.to_string())
}

// a name among `written` that the value reads
fn clash<'w>(v: &Val, written: &'w BTreeSet<String>) -> Option<&'w String> {
    let words = words(&v.code);
    written
        .iter()
        .find(|w| words.contains(&w[..]) && !w.contains('\''))
}

impl<'a> Reader<'a> {
    // Several operands: none may read what a later one writes, since C leaves their order open.
    pub fn operands(&mut self, nodes: &[&'a Node]) -> R<Vec<Val>> {
        let before = std::mem::take(&mut self.pending);
        let mut all: Vec<Val> = Vec::new();
        for n in nodes {
            let written = std::mem::take(&mut self.pending);
            all.push(self.expr(n)?);
            let last = all.len() - 1;
            for (v, w) in all[..last]
                .iter()
                .map(|v| (v, &self.pending))
                .chain([(&all[last], &written)])
            {
                if let Some(w) = clash(v, w) {
                    bail!("{w} is read and changed in one expression");
                }
            }
            self.pending.extend(written);
        }
        self.pending.extend(before);
        Ok(all)
    }

    fn pair(&mut self, a: &'a Node, b: &'a Node) -> R<(Val, Val)> {
        let mut v = self.operands(&[a, b])?;
        let b = v.pop().context("an operand")?;
        Ok((v.pop().context("an operand")?, b))
    }

    // Goes on only where the test holds: C gives the rest no meaning.
    pub fn need(&mut self, test: &str) {
        self.read("c");
        self.read("m");
        self.line(&format!("if !({test}) then undefined c m else"));
        self.tests += 1;
    }

    // a value under a name, which later writes leave alone
    pub fn keep(&mut self, v: Val) -> Val {
        if v.constant.is_some() {
            return v;
        }
        let t = self.temporary();
        self.line(&format!("let {t} := {}", v.code));
        Val { code: t, ..v }
    }

    fn pointer(&mut self, n: &'a Node) -> R<Pointer> {
        let n = n.bare();
        Ok(match (&n.kind[..], &n.cast_kind[..]) {
            ("CStyleCastExpr" | "ImplicitCastExpr", "IntegralToPointer") => {
                Pointer::Guest(self.expr(n.one()?)?.code, 0)
            }
            ("CStyleCastExpr" | "ImplicitCastExpr", "BitCast") => match &self.text.object {
                Some(ty) if n.one()?.is_c() && n.pointee()? == *ty => {
                    self.read("own");
                    Pointer::Object(Place::Local("own".to_owned(), ty.clone()))
                }
                _ => self.pointer(n.one()?)?,
            },
            ("ImplicitCastExpr", "ArrayToPointerDecay") => {
                let m = n.one()?.bare();
                if m.kind != "MemberExpr" || !m.one()?.is_c() {
                    let array = self.place(m)?;
                    let Ty::Array(of, _) = array.ty()? else {
                        bail!("an array other than those of Ctx")
                    };
                    let first = Box::new(constant(U64, 0));
                    return Ok(Pointer::Object(Place::Item(
                        Box::new(array),
                        first,
                        (*of).clone(),
                    )));
                }
                match &m.name[..] {
                    "x" => Pointer::Slot(0),
                    "v" => Pointer::Vector(0),
                    f => bail!("the array {f}"),
                }
            }
            ("UnaryOperator", _) if n.opcode == "&" => match self.place(n.one()?)? {
                Place::Guest(a, k, _) => Pointer::Guest(a, k),
                p @ (Place::Local(..) | Place::Field(..) | Place::Item(..)) => Pointer::Object(p),
                _ => bail!("the address of something other than a local"),
            },
            ("BinaryOperator", _) if n.opcode == "+" => {
                let (p, k) = n.two()?;
                let bytes = p.pointee().map_or(0, |t| t.width() / 8);
                let p = self.pointer(p)?;
                let k = self.expr(k)?;
                self.along(p, k, bytes)?
            }
            ("ImplicitCastExpr", "LValueToRValue") => {
                let to = n.one()?.bare();
                let known = to.referenced_decl.as_ref().map(|d| &d.id[..]);
                let alias = known.and_then(|id| self.aliases.get(id)).cloned();
                match (alias, &to.kind[..]) {
                    (Some(p), _) => {
                        self.again(&p);
                        match p {
                            Place::Guest(a, k, _) => Pointer::Guest(a, k),
                            p => Pointer::Object(p),
                        }
                    }
                    // the one pointer to what it leads to
                    (None, "MemberExpr") => Pointer::Object(self.place(to)?),
                    _ => bail!("the pointer {}", to.kind),
                }
            }
            _ => bail!("the pointer {} {}", n.kind, n.cast_kind),
        })
    }

    // a pointer and an index of elements of so many bytes
    fn along(&mut self, p: Pointer, k: Val, bytes: u32) -> R<Pointer> {
        let Ty::Int { w, signed: s } = k.ty else {
            bail!("an index of type {:?}", k.ty)
        };
        Ok(match p {
            Pointer::Guest(a, base) => {
                if let Some(v) = k.constant {
                    let v = (if s { signed(v, w) } else { v as i128 }) * bytes as i128;
                    return Ok(match u64::try_from(base as i128 + v) {
                        Ok(k) => Pointer::Guest(a, k),
                        Err(_) => Pointer::Guest(offset(&a, base as i128 + v), 0),
                    });
                }
                ensure!(bytes == 1, "an index into {bytes}-byte elements");
                Pointer::Guest(format!("{} + {}", arg(&a), self.int(k, U64)?.a()), base)
            }
            Pointer::Slot(i) => Pointer::Slot(i + self.fixed(&k)?),
            Pointer::Vector(i) => Pointer::Vector(i + self.fixed(&k)?),
            Pointer::Object(Place::Item(array, i, ty)) => {
                let (i, k) = (self.int(*i, U64)?, self.int(k, U64)?);
                let i = if i.constant == Some(0) {
                    k
                } else {
                    self.binary("+", i, k, U64)?
                };
                Pointer::Object(Place::Item(array, Box::new(i), ty))
            }
            Pointer::Object(_) => bail!("arithmetic on the address of a local"),
        })
    }

    fn fixed(&self, k: &Val) -> R<u32> {
        Ok(k.constant.context("an index into Ctx")? as u32)
    }

    // a place named earlier reads its index anew
    fn again(&mut self, p: &Place) {
        match p {
            Place::Local(name, _) => drop(self.read(name)),
            Place::Guest(a, _, _) => self.reads(a),
            Place::Field(p, _, _) => self.again(p),
            Place::Item(p, i, _) => {
                self.again(p);
                self.reads(&i.code);
            }
            _ => {}
        }
    }

    fn reads(&mut self, code: &str) {
        for w in words(code) {
            if self.types.contains_key(w) {
                self.read(w);
            }
        }
    }

    // the element is there
    fn bound(&mut self, p: Place) -> R<Place> {
        if let Place::Item(array, i, _) = &p
            && let Ty::Array(_, n) = array.ty()?
        {
            match i.constant {
                Some(k) => ensure!(k < n as u128, "element {k} of {n}"),
                None if i.range.0 >= 0 && i.range.1 < n as i128 => {}
                None => self.need(&format!("{} < {n}", nat(i))),
            }
        }
        Ok(p)
    }

    // What a declaration names from here on: the place of its value, with an index of its own
    pub fn alias(&mut self, d: &'a Node, init: &'a Node) -> R {
        let place = if d.ty.qual_type.ends_with('&') {
            self.place(init)?
        } else {
            match self.pointer(init)? {
                Pointer::Object(p) => p,
                Pointer::Guest(a, k) => Place::Guest(a, k, d.pointee()?),
                _ => bail!("a pointer into Ctx"),
            }
        };
        let at = format!("{}_at", clear(&d.name));
        self.types.insert(at.clone(), U64);
        let place = match place {
            Place::Guest(a, k, ty) => {
                self.set(&at, &a);
                Place::Guest(at, k, ty)
            }
            p => {
                let (place, i) = p.point(&value(U64, at.clone()));
                if let Place::Item(within, ..) = &place {
                    let inner = within.point(&constant(U64, 0)).1;
                    ensure!(
                        inner.is_none_or(|i| i.constant.is_some()),
                        "a place with two indices"
                    );
                }
                match i {
                    Some(i) => {
                        let i = self.int(i, U64)?;
                        self.set(&at, &i.code);
                        place
                    }
                    None => p,
                }
            }
        };
        self.aliases.insert(&d.id, place);
        Ok(())
    }

    pub fn place(&mut self, n: &'a Node) -> R<Place> {
        let n = n.bare();
        Ok(match &n.kind[..] {
            "DeclRefExpr" => {
                let d = n
                    .referenced_decl
                    .as_ref()
                    .context("a reference to nothing")?;
                if let Some(p) = self.aliases.get(&d.id[..]).cloned() {
                    self.again(&p);
                    return Ok(p);
                }
                if let Some(v) = self.text.constants.get(&d.id[..])
                    && !self.locals.contains_key(&d.id[..])
                {
                    let v = self.expr(v)?;
                    // an enumerator is an int until it is converted
                    return Ok(Place::Value(match n.typ() {
                        Ok(ty @ Ty::Int { .. }) => self.int(v, ty)?,
                        _ => v,
                    }));
                }
                if let Some((name, ty)) = self.locals.get(&d.id[..]) {
                    return Ok(Place::Local(name.clone(), ty.clone()));
                }
                if self.open.contains("border")
                    && self
                        .text
                        .globals
                        .get("border_on")
                        .is_some_and(|v| v.id == d.id)
                {
                    return Ok(Place::Value(value(n.typ()?, "border'.active".into())));
                }
                bail!("{} is no local", d.name)
            }
            "MemberExpr" if n.one()?.is_c() => Place::Slot(n.name.clone(), n.typ()?),
            "MemberExpr" if table(n).is_some() => Place::Value(self.expr(n)?),
            "MemberExpr" => {
                let of = if n.is_arrow {
                    let Pointer::Object(p) = self.pointer(n.one()?)? else {
                        bail!("the field {} in guest memory", n.name)
                    };
                    self.bound(p)?
                } else {
                    self.place(n.one()?)?
                };
                let (name, ty) = self.text.field(&of.ty()?, &n.name)?;
                Place::Field(Box::new(of), name, ty)
            }
            "ArraySubscriptExpr" => {
                let (base, index) = n.two()?;
                if self.open.contains("border")
                    && base.cast_kind == "ArrayToPointerDecay"
                    && let Some(d) = base.one()?.bare().referenced_decl.as_deref()
                    && d.name == "near"
                {
                    ensure!(
                        self.text.globals.get("near").is_some_and(|v| v.id == d.id),
                        "not the dispatch bitmap"
                    );
                    let i = self.expr(index)?;
                    return Ok(Place::Value(value(
                        n.typ()?,
                        format!("border'.mask {}", i.a()),
                    )));
                }
                if let Ok(Ty::Vec { t, w, .. }) = base.typ() {
                    let i = self.expr(index)?.constant;
                    let i = i.context("an index that is not constant")? as u32;
                    ensure!(i < t / w, "lane {i} of {}", base.ty.qual_type);
                    return Ok(Place::Lane(Box::new(self.place(base)?), i));
                }
                let p = self.pointer(base)?;
                let i = self.expr(index)?;
                match self.along(p, i, base.pointee().map_or(0, |t| t.width() / 8))? {
                    Pointer::Slot(i) if i < 31 => Place::Slot(format!("x{i}"), n.typ()?),
                    Pointer::Vector(i) if i < 32 => Place::Slot(format!("v{i}"), n.typ()?),
                    Pointer::Guest(a, k) => Place::Guest(a, k, n.typ()?),
                    Pointer::Object(p) => self.bound(p)?,
                    _ => bail!("an index outside Ctx"),
                }
            }
            "UnaryOperator" if n.opcode == "*" => {
                let ty = n.typ()?;
                match self.pointer(n.one()?)? {
                    Pointer::Guest(a, k) => Place::Guest(a, k, ty),
                    Pointer::Slot(i) if ty.width() == 128 && i < 30 => Place::Pair(i),
                    Pointer::Slot(i) if ty.width() == 64 && i < 31 => {
                        Place::Slot(format!("x{i}"), ty)
                    }
                    Pointer::Object(p) => self.bound(p)?,
                    _ => bail!("a load of {} through this pointer", n.ty.qual_type),
                }
            }
            "BinaryOperator" if n.opcode == "," => {
                let (x, y) = n.two()?;
                self.effect(x, false)?;
                self.place(y)?
            }
            "CallExpr" if n.ty.qual_type.ends_with('&') || n.value_category == "lvalue" => {
                let f = self.mine(n).context("a reference from outside")?;
                let (v, h) = self.own(n, f)?;
                let place = h.place.as_ref().context("a reference to nothing known")?;
                self.again(place);
                place.point(&v).0
            }
            "MaterializeTemporaryExpr" => Place::Value(self.expr(n.one()?)?),
            _ => Place::Value(self.expr(n)?),
        })
    }

    // The address of an access. What the engine tests first stands before the statement.
    fn access(&mut self, a: &str, k: u64, bytes: u32) -> String {
        self.read("m");
        let a = arg(a);
        self.line(&format!("if !inside m {a} {k} {bytes} then .trap else"));
        self.tests += 1;
        offset(&format!("at' {a}"), k as i128)
    }

    // A value that depends on a test. What either side needs first stands under the test, and the rest of the block takes
    // the value from there.
    fn choose(
        &mut self,
        test: &str,
        ty: &Ty,
        yes: impl FnOnce(&mut Self) -> R<Val>,
        no: impl FnOnce(&mut Self) -> R<Val>,
    ) -> R<(Val, Val, bool)> {
        let before = std::mem::take(&mut self.pending);
        let code = std::mem::take(&mut self.block.code);
        let x = yes(self)?;
        let first = std::mem::take(&mut self.block.code);
        let y = no(self)?;
        let second = std::mem::replace(&mut self.block.code, code);
        ensure!(self.pending.is_empty(), "a side effect under a condition");
        self.pending = before;
        if first.is_empty() && second.is_empty() {
            return Ok((x, y, false));
        }
        let (a, b) = match ty {
            Ty::Bool => (arg(&x.truth()?), arg(&y.truth()?)),
            _ => (x.a(), y.a()),
        };
        let t = self.temporary();
        self.line(&format!(
            "pick (fun (k : {} → _) => if {test} then (",
            ty.name()
        ));
        self.block.code.push_str(&first);
        self.line(&format!("k {a}) else ("));
        self.block.code.push_str(&second);
        self.line(&format!("k {b})) fun {t} =>"));
        let v = value(ty.clone(), t);
        Ok((v.clone(), v, true))
    }

    pub fn load(&mut self, p: &Place) -> R<Val> {
        Ok(match p {
            Place::Local(name, ty) => value(ty.clone(), self.read(name)),
            Place::Slot(f, ty) => {
                self.read("c");
                value(ty.clone(), format!("c.{f}"))
            }
            Place::Pair(i) => {
                self.read("c");
                value(named("v128")?, format!("of64 c.x{i} c.x{}", i + 1))
            }
            Place::Guest(a, k, ty) => {
                let a = self.access(a, *k, ty.width() / 8);
                value(ty.clone(), format!("ld{} m {}", ty.width(), arg(&a)))
            }
            Place::Field(of, f, ty) => {
                let of = self.load(of)?;
                value(ty.clone(), format!("{}.{f}", of.a()))
            }
            Place::Item(of, i, ty) => {
                let of = self.load(of)?;
                value(ty.clone(), format!("{} {}", of.a(), arg(&nat(i))))
            }
            Place::Lane(p, i) => {
                let v = self.load(p)?;
                lane(&v, *i)?
            }
            Place::Value(v) => v.clone(),
        })
    }

    pub fn store(&mut self, p: &Place, v: &Val) -> R {
        match p {
            Place::Local(name, _) => self.set(name, &v.code),
            Place::Slot(f, _) => {
                self.read("c");
                self.set("c", &format!("{{ c with {f} := {} }}", v.code));
            }
            Place::Pair(i) => {
                self.read("c");
                let half = |k| lane(v, k).map(|x| x.code);
                self.set(
                    "c",
                    &format!(
                        "{{ c with x{i} := {}, x{} := {} }}",
                        half(0)?,
                        i + 1,
                        half(1)?
                    ),
                );
            }
            Place::Guest(a, k, ty) => {
                let a = &self.access(a, *k, ty.width() / 8);
                self.set("m", &format!("st{} m {} {}", ty.width(), arg(a), v.a()));
            }
            Place::Lane(p, i) => {
                let whole = self.load(p)?;
                let code = format!("setLane {} {i} {}", whole.a(), v.a());
                self.store(p, &value(whole.ty, code))?;
            }
            Place::Field(of, f, _) => {
                let whole = self.load(of)?;
                let code = format!("{{ {} with {f} := {} }}", whole.a(), v.code);
                self.store(of, &value(whole.ty, code))?;
            }
            Place::Item(of, i, _) => {
                let whole = self.load(of)?;
                let code = format!("upd {} {} {}", whole.a(), arg(&nat(i)), v.a());
                self.store(of, &value(whole.ty, code))?;
            }
            Place::Value(v) => bail!("an assignment to {}", v.code),
        }
        Ok(())
    }

    // an integer in another integer type
    pub fn int(&self, v: Val, ty: Ty) -> R<Val> {
        let Ty::Int {
            w: have,
            signed: from_signed,
        } = v.ty
        else {
            bail!("{:?} as an integer", v.ty)
        };
        let w = ty.width();
        let range = if ty.holds(v.range) {
            v.range
        } else {
            ty.range()
        };
        let same = Val {
            ty: ty.clone(),
            range,
            ..v.clone()
        };
        Ok(match (v.constant, v.truth) {
            (Some(k), _) if from_signed => constant(ty, signed(k, have) as u128),
            (Some(k), _) => constant(ty, k),
            (_, Some(t)) => truth(ty, t),
            _ if w == have => same,
            _ if w > have && from_signed => Val {
                code: format!("{}.signExtend {w}", arg(&v.code)),
                ..same
            },
            _ => Val {
                code: format!("{}.setWidth {w}", arg(&v.code)),
                ..same
            },
        })
    }

    fn cast(&mut self, n: &'a Node) -> R<Val> {
        let inner = n.one()?;
        if n.cast_kind == "PointerToIntegral" {
            ensure!(inner.is_c(), "a pointer other than c as a number");
            self.read("c");
            return Ok(value(n.typ()?, "c.self".to_owned()));
        }
        if n.cast_kind == "LValueToRValue" {
            let p = self.place(inner)?;
            let mut v = self.load(&p)?;
            let named = inner.bare().referenced_decl.as_ref();
            if let Some(range) = named.and_then(|d| self.ranges.get(&d.id[..])) {
                v.range = *range;
            }
            return Ok(Val { ty: n.typ()?, ..v });
        }
        let ty = n.typ()?;
        let v = self.expr(inner)?;
        Ok(match (&n.cast_kind[..], v.ty.clone(), ty.clone()) {
            ("NoOp", _, _) => Val { ty, ..v },
            ("BitCast", a, b) if a.width() == b.width() => Val { ty, ..v },
            ("IntegralCast", Ty::Bool, Ty::Int { .. }) => truth(ty, v.truth()?),
            ("IntegralCast", Ty::Int { .. }, Ty::Int { .. }) => self.int(v, ty)?,
            ("IntegralToBoolean", _, _) => value(ty, v.truth()?),
            ("FloatingCast", Ty::Float(32), Ty::Float(64)) => {
                value(ty, format!("f64_f32 {}", v.a()))
            }
            ("FloatingCast", Ty::Float(64), Ty::Float(32)) => {
                value(ty, format!("f32_f64 {}", v.a()))
            }
            ("IntegralToFloating", Ty::Int { signed, .. }, Ty::Float(w)) => value(
                ty,
                format!("f{w}_{} {}", if signed { 's' } else { 'u' }, v.a()),
            ),
            ("VectorSplat", _, Ty::Vec { t, .. }) => Val {
                constant: v.constant,
                ..value(ty, format!("splat {t} {}", v.a()))
            },
            (kind, a, b) => bail!("the cast {kind} from {a:?} to {b:?}"),
        })
    }

    pub fn binary(&mut self, op: &str, x: Val, y: Val, ty: Ty) -> R<Val> {
        let (a, b) = (x.a(), y.a());
        if let Ty::Vec {
            t,
            w,
            float,
            signed,
        } = x.ty
        {
            let g = match op {
                "&" => return Ok(value(ty, format!("{a} &&& {b}"))),
                "|" => return Ok(value(ty, format!("{a} ||| {b}"))),
                "^" => return Ok(value(ty, format!("{a} ^^^ {b}"))),
                "+" | "-" | "*" | "/" if float => format!("map2 {w} {}{w}", plain(op)?),
                "+" | "-" | "*" => format!("map2 {w} (· {op} ·)"),
                "<<" | ">>" => {
                    // the count is the same constant in every lane
                    let k = y
                        .constant
                        .filter(|k| *k < w as u128)
                        .context("a shift of lanes")?;
                    let f = match (op, signed) {
                        ("<<", _) => format!("(· <<< {k})"),
                        (_, true) => format!("(·.sshiftRight {k})"),
                        _ => format!("(· >>> {k})"),
                    };
                    return Ok(value(ty, format!("map1 {w} {f} {a}")));
                }
                _ => {
                    let (f, swap, not) = compare(op, &x.ty.lane()?)?;
                    let f = if not {
                        format!("(fun x y => !{f} x y)")
                    } else {
                        f
                    };
                    let (a, b) = if swap { (b, a) } else { (a, b) };
                    ensure!(ty.width() == t, "a comparison of vectors");
                    return Ok(value(ty, format!("test2 {w} {f} {a} {b}")));
                }
            };
            return Ok(value(ty, format!("{g} {a} {b}")));
        }
        if let Ty::Float(w) = x.ty
            && let "+" | "-" | "*" | "/" = op
        {
            return Ok(value(ty, format!("{}{w} {a} {b}", plain(op)?)));
        }
        match op {
            "&&" => {
                return Ok(value(
                    Ty::Bool,
                    format!("{} && {}", arg(&x.truth()?), arg(&y.truth()?)),
                ));
            }
            "||" => {
                return Ok(value(
                    Ty::Bool,
                    format!("{} || {}", arg(&x.truth()?), arg(&y.truth()?)),
                ));
            }
            "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                if let (Some(p), Some(q), Ty::Int { w, signed: s }) =
                    (x.constant, y.constant, x.ty.clone())
                {
                    let (p, q) = if s {
                        (signed(p, w), signed(q, w))
                    } else {
                        (p as i128, q as i128)
                    };
                    let r = match op {
                        "==" => p == q,
                        "!=" => p != q,
                        "<" => p < q,
                        ">" => p > q,
                        "<=" => p <= q,
                        _ => p >= q,
                    };
                    ensure!(s || w <= 64, "a constant comparison of {w} bits");
                    return Ok(value(Ty::Bool, r.to_string()));
                }
                let (f, swap, not) = compare(op, &x.ty)?;
                let (a, b) = if swap { (b, a) } else { (a, b) };
                let code = match &f[..] {
                    "(· == ·)" if not => return Ok(value(Ty::Bool, format!("{a} != {b}"))),
                    "(· == ·)" => format!("{a} == {b}"),
                    _ => format!("{f} {a} {b}"),
                };
                return Ok(value(
                    Ty::Bool,
                    if not { format!("!({code})") } else { code },
                ));
            }
            _ => {}
        }
        let Ty::Int { w, signed: s } = x.ty else {
            bail!("{op} on {:?}", x.ty)
        };
        if let "<<" | ">>" = op {
            // a count of w or more has no meaning in C
            let k = match y.constant {
                Some(k) => {
                    ensure!(k < w as u128, "a shift of {w} bits by {k}");
                    k.to_string()
                }
                None => {
                    if y.range.0 < 0 || y.range.1 >= w as i128 {
                        self.need(&format!("{}.toNat < {w}", y.a()));
                    }
                    y.a()
                }
            };
            if let (Some(v), Some(k)) = (x.constant, y.constant) {
                return Ok(match (op, s) {
                    ("<<", false) => constant(ty, v << k),
                    ("<<", true) => {
                        let r = signed(v, w) << k;
                        ensure!(signed(r as u128, w) == r, "a signed shift overflows");
                        constant(ty, r as u128)
                    }
                    (_, true) => constant(ty, (signed(v, w) >> k) as u128),
                    _ => constant(ty, v >> k),
                });
            }
            let range = match (op, y.constant) {
                (">>", Some(k)) => (x.range.0 >> k, x.range.1 >> k),
                _ => ty.range(),
            };
            let mut v = value(
                ty,
                match (op, s, y.constant) {
                    ("<<", false, _) => format!("{a} <<< {k}"),
                    // C++20 and clang: the bits move as for an unsigned value
                    ("<<", true, _) => format!("{a} <<< {k}"),
                    (_, false, _) => format!("{a} >>> {k}"),
                    (_, true, Some(_)) => format!("{a}.sshiftRight {k}"),
                    _ => format!("{a}.sshiftRight {k}.toNat"),
                },
            );
            v.range = range;
            return Ok(v);
        }
        if let (Some(p), Some(q)) = (x.constant, y.constant) {
            let (i, j) = if s {
                (signed(p, w), signed(q, w))
            } else {
                (p as i128, q as i128)
            };
            ensure!(w <= 64, "constants of {w} bits");
            let r = match op {
                "+" => i + j,
                "-" => i - j,
                "*" => i.checked_mul(j).context("a constant overflows")?,
                "&" => i & j,
                "|" => i | j,
                "^" => i ^ j,
                "/" if j != 0 => i / j,
                "%" if j != 0 => i % j,
                _ => bail!("{op} on constants"),
            };
            ensure!(
                !s || signed(r as u128, w) == r,
                "a signed constant overflows"
            );
            return Ok(constant(ty, r as u128));
        }
        let ((a0, a1), (b0, b1)) = (x.range, y.range);
        let divisor = y.constant.map(|_| b0).filter(|k| *k > 0);
        let range = match (op, divisor) {
            ("&", _) if a0 >= 0 && b0 >= 0 => Some((0, a1.min(b1))),
            ("&", _) if a0 >= 0 => Some((0, a1)),
            ("&", _) if b0 >= 0 => Some((0, b1)),
            ("+", _) if w <= 64 => Some((a0 + b0, a1 + b1)),
            ("-", _) if w <= 64 => Some((a0 - b1, a1 - b0)),
            ("*", _) if w <= 64 => {
                let all = [(a0, b0), (a0, b1), (a1, b0), (a1, b1)];
                let all: Option<Vec<_>> = all.iter().map(|(a, b)| a.checked_mul(*b)).collect();
                all.and_then(|a| Some((*a.iter().min()?, *a.iter().max()?)))
            }
            ("/", Some(k)) => Some((a0 / k, a1 / k)),
            _ => None,
        };
        let range = range.filter(|r| ty.holds(*r));
        let lossy = matches!(op, "+" | "-" | "*") && s && range.is_none();
        if lossy {
            // overflow of a signed number has no meaning in C
            let f = match op {
                "+" => "saddOverflow",
                "-" => "ssubOverflow",
                _ => "smulOverflow",
            };
            self.need(&format!("!BitVec.{f} {a} {b}"));
        }
        let code = match op {
            "&" => format!("{a} &&& {b}"),
            "|" => format!("{a} ||| {b}"),
            "^" => format!("{a} ^^^ {b}"),
            "+" | "-" | "*" => format!("{a} {op} {b}"),
            "/" | "%" if !s && y.constant.is_some_and(|k| k != 0) => format!("{a} {op} {b}"),
            "/" if y.constant.is_some_and(|k| k != 0 && k != mask(w)) => format!("{a}.sdiv {b}"),
            "%" if y.constant.is_some_and(|k| k != 0 && k != mask(w)) => format!("{a}.srem {b}"),
            _ => bail!("{op} on {:?} in {:?} and {:?}", x.ty, x.range, y.range),
        };
        Ok(Val {
            range: range.unwrap_or(ty.range()),
            ..value(ty, code)
        })
    }

    pub fn expr(&mut self, n: &'a Node) -> R<Val> {
        let b = n.bare();
        Ok(match &b.kind[..] {
            "IntegerLiteral" => {
                let s = b.value.as_str().context("an integer literal")?;
                constant(b.typ()?, s.parse()?)
            }
            "FloatingLiteral" => {
                let s = b.value.as_str().context("a floating-point literal")?;
                match b.typ()? {
                    Ty::Float(32) => value(
                        Ty::Float(32),
                        format!("{:#x}#32", s.parse::<f32>()?.to_bits()),
                    ),
                    ty => value(ty, format!("{:#x}#64", s.parse::<f64>()?.to_bits())),
                }
            }
            "CXXBoolLiteralExpr" => value(
                Ty::Bool,
                b.value.as_bool().context("a truth value")?.to_string(),
            ),
            "ImplicitCastExpr" | "CStyleCastExpr" => self.cast(b)?,
            "BuiltinBitCastExpr" => {
                let v = self.expr(b.one()?)?;
                let ty = b.typ()?;
                ensure!(v.ty.width() == ty.width(), "a bit cast between widths");
                Val { ty, ..v }
            }
            // a constant table of the module, as an arbitrary function of the index: Rt.<table>_<field>
            "MemberExpr" if let Some((table, i)) = table(b) => {
                let i = self.expr(i)?;
                value(b.typ()?, format!("{table}_{} {}", b.name, i.a()))
            }
            "DeclRefExpr" | "MemberExpr" | "ArraySubscriptExpr" => {
                let p = self.place(b)?;
                self.load(&p)?
            }
            "UnaryOperator" => {
                let ty = b.typ()?;
                match &b.opcode[..] {
                    "*" => {
                        let p = self.place(b)?;
                        self.load(&p)?
                    }
                    "!" => value(
                        Ty::Bool,
                        format!("!{}", arg(&self.expr(b.one()?)?.truth()?)),
                    ),
                    "+" => self.expr(b.one()?)?,
                    "++" | "--" => self.step(b, true)?.context("a step of nothing")?,
                    op @ ("-" | "~") => {
                        let v = self.expr(b.one()?)?;
                        match (op, v.ty.clone(), v.constant) {
                            ("-", Ty::Int { w, .. }, Some(k))
                                if signed(k, w) != signed(1 << (w - 1), w) =>
                            {
                                constant(ty, k.wrapping_neg())
                            }
                            ("~", Ty::Int { .. }, Some(k)) => constant(ty, !k),
                            ("-", Ty::Int { signed: false, .. }, _) => {
                                value(ty, format!("-{}", v.a()))
                            }
                            ("-", Ty::Int { w, signed: true }, None) => {
                                if v.range.0 <= -1 << (w - 1) {
                                    self.need(&format!("{} != {:#x}#{w}", v.a(), 1u128 << (w - 1)));
                                }
                                value(ty, format!("-{}", v.a()))
                            }
                            ("-", Ty::Float(w), _) => value(ty, format!("fneg{w} {}", v.a())),
                            ("-", Ty::Vec { w, float: true, .. }, _) => {
                                value(ty, format!("map1 {w} fneg{w} {}", v.a()))
                            }
                            ("-", Ty::Vec { w, .. }, _) => {
                                value(ty, format!("map1 {w} (-·) {}", v.a()))
                            }
                            ("~", Ty::Int { .. } | Ty::Vec { float: false, .. }, _) => {
                                value(ty, format!("~~~{}", v.a()))
                            }
                            _ => bail!("{op} on {:?}", v.ty),
                        }
                    }
                    op => bail!("{op} inside an expression"),
                }
            }
            "BinaryOperator" if matches!(&b.opcode[..], "&&" | "||") => {
                let (x, y) = b.two()?;
                let x = self.expr(x)?;
                let and = b.opcode == "&&";
                match &x.truth()?[..] {
                    "true" if and => return self.expr(y),
                    "false" if !and => return self.expr(y),
                    t @ ("true" | "false") => return Ok(value(Ty::Bool, t.to_owned())),
                    _ => {}
                }
                let short = |_: &mut Self| Ok(value(Ty::Bool, (!and).to_string()));
                let test = x.truth()?;
                let (a, b, chosen) = if and {
                    self.choose(&test, &Ty::Bool, |r| r.expr(y), short)?
                } else {
                    self.choose(&test, &Ty::Bool, short, |r| r.expr(y))?
                };
                match (chosen, and) {
                    (true, _) => a,
                    (_, true) => self.binary("&&", x, a, Ty::Bool)?,
                    _ => self.binary("||", x, b, Ty::Bool)?,
                }
            }
            "BinaryOperator" if b.opcode != "=" && b.opcode != "," => {
                let (x, y) = b.two()?;
                let (x, y) = self.pair(x, y)?;
                self.binary(&b.opcode, x, y, b.typ()?)?
            }
            "BinaryOperator" | "CompoundAssignOperator" | "CXXOperatorCallExpr" => {
                let before = std::mem::take(&mut self.pending);
                let v = self.effect(b, true)?.context("nothing as a value")?;
                self.pending.extend(before);
                v
            }
            "ConditionalOperator" => {
                let [c, x, y] = &b.inner[..] else {
                    bail!("a conditional")
                };
                let c = self.expr(c)?.truth()?;
                match &c[..] {
                    "true" => return self.expr(x),
                    "false" => return self.expr(y),
                    _ => {}
                }
                let (x, y, chosen) = self.choose(&c, &b.typ()?, |r| r.expr(x), |r| r.expr(y))?;
                if chosen {
                    return Ok(x);
                }
                if let (Some(p), Some(q)) = (&x.truth, &y.truth) {
                    return Ok(truth(b.typ()?, format!("if {c} then {p} else {q}")));
                }
                let range = (x.range.0.min(y.range.0), x.range.1.max(y.range.1));
                Val {
                    range,
                    ..value(b.typ()?, format!("if {c} then {} else {}", x.code, y.code))
                }
            }
            "InitListExpr" | "CompoundLiteralExpr" => {
                let list = if b.kind == "InitListExpr" {
                    b
                } else {
                    b.one()?
                };
                let ty = b.typ()?;
                if let Ty::Struct(_) | Ty::Array(..) = ty {
                    return self.list(&ty, list);
                }
                let Ty::Vec { t, w, .. } = ty else {
                    bail!("a list for {}", b.ty.qual_type)
                };
                let given: Vec<_> = list
                    .inner
                    .iter()
                    .filter(|i| i.kind != "ImplicitValueInitExpr")
                    .collect();
                let items = self.operands(&given)?;
                if items.is_empty() {
                    return Ok(value(ty, format!("0#{t}")));
                }
                ensure!(
                    items.iter().all(|i| i.ty.width() == w),
                    "a list of other lanes"
                );
                let item = |i: usize| items.get(i).map_or(format!("0#{w}"), Val::a);
                value(
                    ty,
                    match (t, w) {
                        (128, 64) => format!("of64 {} {}", item(0), item(1)),
                        (128, 32) => {
                            format!("of32 {} {} {} {}", item(0), item(1), item(2), item(3))
                        }
                        _ => format!(
                            "ofList {w} {t} [{}]",
                            items
                                .iter()
                                .map(|i| i.code.clone())
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                    },
                )
            }
            "ShuffleVectorExpr" => {
                let [x, y, index @ ..] = &b.inner[..] else {
                    bail!("a shuffle")
                };
                let Ty::Vec { t, w, .. } = b.typ()? else {
                    bail!("a shuffle of {}", b.ty.qual_type)
                };
                let from = x.typ()?.width();
                let (x, y) = self.pair(x, y)?;
                let mut list = Vec::new();
                for i in index {
                    let i = self.expr(i)?.constant.context("a shuffle index")? as u32;
                    ensure!(i < 2 * from / w, "a lane that may hold anything");
                    list.push(i);
                }
                ensure!(
                    list.len() as u32 == t / w,
                    "a shuffle to {} lanes",
                    list.len()
                );
                // bytes that move in eights are one lane
                let step = (64 / w) as usize;
                let whole = |c: &[u32]| {
                    c[0].is_multiple_of(step as u32) && c.windows(2).all(|p| p[1] == p[0] + 1)
                };
                if t == 128 && list.chunks(step).all(whole) {
                    let half = |k: usize| {
                        let i = list[k * step] / step as u32;
                        let n = from / 64;
                        if i < n {
                            format!("(lane 64 {} {i})", x.a())
                        } else {
                            format!("(lane 64 {} {})", y.a(), i - n)
                        }
                    };
                    return Ok(value(b.typ()?, format!("of64 {} {}", half(0), half(1))));
                }
                value(
                    b.typ()?,
                    format!("shuffle {w} {t} {} {} {list:?}", x.a(), y.a()),
                )
            }
            "ConvertVectorExpr" => {
                let v = self.expr(b.one()?)?;
                let ty = b.typ()?;
                let (
                    Ty::Vec {
                        w, float, signed, ..
                    },
                    Ty::Vec {
                        t, w: z, float: to, ..
                    },
                ) = (v.ty.clone(), ty.clone())
                else {
                    bail!("a conversion of {}", b.ty.qual_type)
                };
                let g = match (float, to) {
                    (false, false) if z > w && signed => format!("(·.signExtend {z})"),
                    (false, false) => format!("(·.setWidth {z})"),
                    (false, true) => format!("f{z}_{}", if signed { 's' } else { 'u' }),
                    (true, true) if (w, z) == (32, 64) => "f64_f32".to_owned(),
                    (true, true) if (w, z) == (64, 32) => "f32_f64".to_owned(),
                    _ => bail!("a conversion from {:?} to {ty:?}", v.ty),
                };
                value(ty, format!("convert {w} {z} {t} {g} {}", v.a()))
            }
            "MaterializeTemporaryExpr" | "CXXConstructExpr" => self.expr(b.one()?)?,
            "SubstNonTypeTemplateParmExpr" => {
                self.expr(b.inner.last().context("a parameter without a value")?)?
            }
            "ImplicitValueInitExpr" => zero(&b.typ()?),
            "UnaryExprOrTypeTraitExpr" if b.name == "sizeof" => {
                let size = match (&b.arg_type.qual_type[..], &b.inner[..]) {
                    ("Ctx", _) => 1024, // asserted in rt.h
                    ("", [of]) => self.text.size(&of.typ()?)?.0,
                    (t, _) => self.text.size(&named(t)?)?.0,
                };
                constant(b.typ()?, size as u128)
            }
            "AtomicExpr" => self.atomic(b)?,
            "CallExpr" => match self.mine(b) {
                Some(f) => self.own(b, f)?.0,
                None => self.pure(b)?,
            },
            kind => bail!("{kind} {} in an expression", b.opcode),
        })
    }

    // `{a, b}` for a struct or an array; what is not given is 0
    fn list(&mut self, ty: &Ty, n: &'a Node) -> R<Val> {
        let given: Vec<_> = n.inner.iter().collect();
        let items = self.operands(&given)?;
        if items.is_empty() {
            return Ok(zero(ty));
        }
        Ok(match ty {
            Ty::Array(of, _) => {
                let items: Vec<_> = items.iter().map(|i| i.code.clone()).collect();
                let code = format!("fun i => [{}].getD i {}", items.join(", "), arg(&of.zero()));
                value(ty.clone(), code)
            }
            _ => {
                let names = self.text.names(ty)?;
                ensure!(names.len() == items.len(), "a list of other fields");
                let set = names.iter().zip(&items);
                let set: Vec<_> = set.map(|(n, i)| format!("{n} := {}", i.code)).collect();
                value(
                    ty.clone(),
                    format!("({{ {} }} : {})", set.join(", "), ty.name()),
                )
            }
        })
    }

    // As ordinary accesses: this is the program of one thread.
    fn atomic(&mut self, n: &'a Node) -> R<Val> {
        let [p, _, rest @ ..] = &n.inner[..] else {
            bail!("an atomic operation")
        };
        let place = Place::Guest(
            match self.pointer(p)? {
                Pointer::Guest(a, k) => offset(&a, k as i128),
                _ => bail!("an atomic operation outside guest memory"),
            },
            0,
            p.pointee()?,
        );
        let old = self.load(&place)?;
        let op = match (&n.name[..], rest) {
            ("__atomic_load_n", []) => return Ok(old),
            ("__atomic_store_n", [v]) => {
                let v = self.expr(v)?;
                self.store(&place, &v)?;
                return Ok(value(Ty::Void, "()".to_owned()));
            }
            ("__atomic_exchange_n", [_]) => "=",
            ("__atomic_fetch_add", [_]) => "+",
            ("__atomic_fetch_sub", [_]) => "-",
            ("__atomic_fetch_and", [_]) => "&",
            ("__atomic_fetch_or", [_]) => "|",
            ("__atomic_fetch_xor", [_]) => "^",
            (name, _) => bail!("the atomic operation {name}"),
        };
        let v = self.expr(&rest[0])?;
        self.set("old'", &old.code);
        let was = value(old.ty.clone(), "old'".to_owned());
        let new = if op == "=" {
            v
        } else {
            self.binary(op, was.clone(), v, old.ty)?
        };
        self.store(&place, &new)?;
        Ok(was)
    }

    // A call of a helper of rt.h or a builtin, which touches neither guest memory nor Ctx.
    fn pure(&mut self, n: &'a Node) -> R<Val> {
        let name = n.callee()?;
        let args = &n.inner[1..];
        if let ("memcpy" | "__builtin_memcpy", [to, from, n]) = (name, args) {
            return self.copy(to, from, n);
        }
        let ty = n.typ()?;
        if name == "__builtin_expect" {
            return self.expr(&args[0]);
        }
        // a definition of the same name may stand beside this one
        let rt = if self.helper { "Rt." } else { "" };
        if let ("add64" | "add32", [a, b, ci, f]) = (name, args) {
            let v = self.operands(&[a, b, ci])?;
            let Pointer::Object(f) = self.pointer(f)? else {
                bail!("the flags of {name}")
            };
            self.set(
                "sum'",
                &format!("{rt}{name} {} {} {}", v[0].a(), v[1].a(), v[2].a()),
            );
            let flags = value(f.ty()?, "sum'.2".to_owned());
            self.store(&f, &flags)?;
            return Ok(value(ty, "sum'.1".to_owned()));
        }
        if let ("__builtin_add_overflow" | "__builtin_sub_overflow", [a, b, r]) = (name, args) {
            let v = self.operands(&[a, b])?;
            let Pointer::Object(r) = self.pointer(r)? else {
                bail!("the result of {name}")
            };
            let (Ty::Int { signed, .. }, true) =
                (v[0].ty.clone(), v[0].ty == v[1].ty && r.ty()? == v[0].ty)
            else {
                bail!("{name} between types")
            };
            let (op, f) = if name.contains("add") {
                ("+", "add")
            } else {
                ("-", "sub")
            };
            let sum = format!("{} {op} {}", v[0].a(), v[1].a());
            self.store(&r, &value(v[0].ty.clone(), sum))?;
            let s = if signed { 's' } else { 'u' };
            return Ok(value(
                ty,
                format!("BitVec.{s}{f}Overflow {} {}", v[0].a(), v[1].a()),
            ));
        }
        if let ("ldn" | "stn", [a, k, es, bytes, r]) = (name, args) {
            let v = self.operands(&[a, k, es, bytes])?;
            let sizes: Option<Vec<_>> = v[1..].iter().map(|v| v.constant).collect();
            let sizes = sizes.context("a structured access of a varying size")?;
            let Pointer::Object(Place::Item(r, ..)) = self.pointer(r)? else {
                bail!("the vectors of {name}")
            };
            let vectors = self.load(&r)?;
            let with = format!("{} {} {} {}", v[0].a(), sizes[0], sizes[1], sizes[2]);
            self.read("m");
            self.line(&format!("if !insides m {with} then .trap else"));
            self.tests += 1;
            let code = format!("{name} m {with} {}", vectors.a());
            if name == "ldn" {
                self.store(&r, &value(vectors.ty, code))?;
            } else {
                self.set("m", &code);
            }
            return Ok(value(Ty::Void, "()".to_owned()));
        }
        if let ("memcmp" | "__builtin_memcmp", [a, b, n]) = (name, args) {
            return self.equal(a, b, n);
        }
        let v = self.operands(&args.iter().collect::<Vec<_>>())?;
        let w = v.first().map_or(0, |v| v.ty.width());
        let vector = matches!(ty, Ty::Vec { .. });
        let count = |k: &Val| {
            k.constant
                .map(|k| k.to_string())
                .context("a condition or count that is not constant")
        };
        let all = v.iter().map(Val::a).collect::<Vec<_>>().join(" ");
        let code = match name {
            "csub64" | "csub32" | "cadd64" | "cadd32" | "cand64" | "cand32" | "cfcmp64"
            | "cfcmp32" => {
                let k = count(&v[2]).unwrap_or_else(|_| format!("{}.toNat", v[2].a()));
                let t = format!("{rt}{name} {} {} {k}", v[0].a(), v[1].a());
                return Ok(truth(ty, t));
            }
            "cc" => {
                let k = count(&v[1]).unwrap_or_else(|_| format!("{}.toNat", v[1].a()));
                return Ok(truth(ty, format!("{rt}cc {} {k}", v[0].a())));
            }
            "cond" => {
                let mut t = v[..4]
                    .iter()
                    .map(|v| Ok(arg(&v.truth()?)))
                    .collect::<R<Vec<_>>>()?;
                t.push(
                    v[4].constant
                        .map_or_else(|| format!("{}.toNat", v[4].a()), |k| k.to_string()),
                );
                return Ok(truth(ty, format!("Rt.cond {}", t.join(" "))));
            }
            "snan64" | "snan32" => return Ok(truth(ty, format!("{rt}{name} {all}"))),
            // whether it is a number
            "solid64" | "solid32" | "fused64" | "fused32" => {
                return Ok(truth(ty, format!("feq{w} {all} {all}")));
            }
            "fcvt64" => format!("f64_f32 {all}"),
            "fcvt32" => format!("f32_f64 {all}"),
            "raw_fadd64" | "raw_fadd32" => format!("plus{w} {all}"),
            "raw_fsub64" | "raw_fsub32" => format!("minus{w} {all}"),
            "raw_fmul64" | "raw_fmul32" => format!("times{w} {all}"),
            "raw_fdiv64" | "raw_fdiv32" => format!("over{w} {all}"),
            "__builtin_wasm_trunc_saturate_s_i32x4_f32x4" => {
                format!("map1 32 Rt.trunc_s_i32_f32 {all}")
            }
            "__builtin_wasm_trunc_sat_s_zero_f64x2_i32x4" => {
                format!(
                    "of32 (Rt.trunc_s_i32_f64 (lane 64 {all} 0)) (Rt.trunc_s_i32_f64 (lane 64 {all} 1)) 0#32 0#32"
                )
            }
            "crc32" => format!(
                "crc32 {} {} {} {}",
                v[0].a(),
                v[1].a(),
                count(&v[2])?,
                v[3].a()
            ),
            "packed_flags" | "nz64" | "nz32" | "udiv64" | "udiv32" | "sdiv64" | "sdiv32"
            | "mulhu" | "mulhs" | "clz64" | "clz32" | "rev16" | "fcmp64" | "fcmp32" | "fadd64"
            | "fsub64" | "fmul64" | "fdiv64" | "fsqrt64" | "fmax64" | "fmin64" | "fmaxnm64"
            | "fminnm64" | "rnda64" | "fma64" | "fadd32" | "fsub32" | "fmul32" | "fdiv32"
            | "fsqrt32" | "fmax32" | "fmin32" | "fmaxnm32" | "fminnm32" | "rnda32" | "fma32"
            | "nannm64" | "nannm32" | "trunc_s_i32_f64" | "trunc_u_i32_f64" | "trunc_s_i64_f64"
            | "trunc_u_i64_f64" | "trunc_s_i32_f32" | "trunc_u_i32_f32" | "trunc_s_i64_f32"
            | "trunc_u_i64_f32" => format!("{rt}{name} {all}"),
            "__builtin_fabs" | "__builtin_fabsf" => format!("fabs{w} {all}"),
            "__builtin_sqrt" | "__builtin_sqrtf" => format!("root{w} {all}"),
            "__builtin_ceil" | "__builtin_ceilf" => format!("fceil{w} {all}"),
            "__builtin_floor" | "__builtin_floorf" => format!("ffloor{w} {all}"),
            "__builtin_trunc" | "__builtin_truncf" => format!("ftrunc{w} {all}"),
            "__builtin_rint"
            | "__builtin_rintf"
            | "__builtin_roundeven"
            | "__builtin_roundevenf"
            | "__builtin_nearbyint"
            | "__builtin_nearbyintf" => format!("frint{w} {all}"),
            "__builtin_elementwise_abs"
            | "__builtin_elementwise_ceil"
            | "__builtin_elementwise_floor"
            | "__builtin_elementwise_trunc"
            | "__builtin_elementwise_roundeven"
            | "__builtin_elementwise_sqrt" => {
                let f = match name.rsplit_once('_').map(|n| n.1) {
                    Some("roundeven") => "frint",
                    Some("abs") => "fabs",
                    Some("ceil") => "fceil",
                    Some("floor") => "ffloor",
                    Some("trunc") => "ftrunc",
                    _ => bail!("{name}, which leaves the NaN open"),
                };
                match v[0].ty.clone() {
                    Ty::Vec { w, float: true, .. } => format!("map1 {w} {f}{w} {all}"),
                    Ty::Float(w) => format!("{f}{w} {all}"),
                    Ty::Vec { w, .. } if f == "fabs" => format!("map1 {w} (·.abs) {all}"),
                    _ => bail!("{name} of {:?}", v[0].ty),
                }
            }
            "__builtin_elementwise_min" | "__builtin_elementwise_max" => {
                let f = |signed| {
                    format!(
                        "{}{}",
                        if signed { "s" } else { "u" },
                        &name[name.len() - 3..]
                    )
                };
                match v[0].ty.clone() {
                    Ty::Int { signed, .. } => format!("{} {all}", f(signed)),
                    Ty::Vec {
                        w,
                        float: false,
                        signed,
                        ..
                    } => format!("map2 {w} {} {all}", f(signed)),
                    ty => bail!("{name} of {ty:?}"),
                }
            }
            "__builtin_bitreverse64" | "__builtin_bitreverse32" | "__builtin_bitreverse8" => {
                format!("bitrev {all}")
            }
            "__builtin_bswap64" | "__builtin_bswap32" | "__builtin_bswap16" => {
                format!("bswap {all}")
            }
            "__builtin_popcountll" | "__builtin_popcount" => format!("popcount {all}"),
            "__builtin_reduce_add" => {
                let Ty::Vec {
                    w, t, float: false, ..
                } = v[0].ty
                else {
                    bail!("a sum of {:?}", v[0].ty)
                };
                format!(
                    "(List.range {}).foldl (fun r i => r + lane {w} {all} i) 0#{w}",
                    t / w
                )
            }
            "__builtin_reduce_or" => {
                let Ty::Vec {
                    w, t, float: false, ..
                } = v[0].ty
                else {
                    bail!("the lanes of {:?}", v[0].ty)
                };
                format!(
                    "(List.range {}).foldl (fun r i => r ||| lane {w} {all} i) 0#{w}",
                    t / w
                )
            }
            "__builtin_wasm_any_true_v128" => return Ok(truth(ty, format!("{all} != 0#128"))),
            "__builtin_wasm_narrow_s_i16x8_i32x4" => format!("narrow_s 32 16 {all}"),
            "__builtin_wasm_dot_s_i32x4_i16x8" => format!("dot_s 16 32 {all}"),
            "__builtin_wasm_memory_size" => {
                self.read("m");
                "m.size".to_owned()
            }
            _ if vector => vector_helper(name, &v)?,
            _ => bail!("the function {name}"),
        };
        Ok(value(ty, code))
    }

    // A copy of elements from one object to another
    fn copy(&mut self, to: &'a Node, from: &'a Node, n: &'a Node) -> R<Val> {
        let bytes = self.expr(n)?;
        let (d, s) = (self.pointer(bytes_of(to))?, self.pointer(bytes_of(from))?);
        let size = match (&d, &s) {
            (Pointer::Object(p), _) | (_, Pointer::Object(p)) => self.text.size(&p.ty()?)?.0,
            _ => bail!("a copy that no object of the C takes part in"),
        };
        let bytes = bytes.constant.context("a copy of a varying size")? as u32;
        ensure!(bytes.is_multiple_of(size), "a copy of a part of an element");
        for i in 0..bytes / size {
            let v = self.element(&s, i, size)?;
            let v = self.load(&v)?;
            let to = self.element(&d, i, size)?;
            self.store(&to, &v)?;
        }
        Ok(value(Ty::Void, "()".to_owned()))
    }

    fn element(&mut self, p: &Pointer, i: u32, size: u32) -> R<Place> {
        Ok(match p {
            Pointer::Slot(k) if size == 8 && k + i < 31 => Place::Slot(format!("x{}", k + i), U64),
            Pointer::Object(p) if i == 0 => self.bound(p.clone())?,
            Pointer::Object(p) => {
                let p = Pointer::Object(p.clone());
                let Pointer::Object(p) = self.along(p, constant(U64, i as u128), size)? else {
                    bail!("an element")
                };
                self.bound(p)?
            }
            _ => bail!("a copy between memories"),
        })
    }

    // Whether two objects hold the same bytes. Their fields leave no gap, so it is a comparison of each.
    fn equal(&mut self, a: &'a Node, b: &'a Node, n: &'a Node) -> R<Val> {
        let bytes = self.expr(n)?.constant;
        let (Pointer::Object(a), Pointer::Object(b)) =
            (self.pointer(bytes_of(a))?, self.pointer(bytes_of(b))?)
        else {
            bail!("a comparison outside the objects of the C")
        };
        let ty = a.ty()?;
        let (size, dense) = self.text.size(&ty)?;
        ensure!(
            ty == b.ty()? && dense && bytes == Some(size as u128),
            "a comparison of something other than two whole objects"
        );
        let (a, b) = (self.bound(a)?, self.bound(b)?);
        let (a, b) = (self.load(&a)?.a(), self.load(&b)?.a());
        let fields = self.text.names(&ty)?;
        let same: Vec<_> = fields
            .iter()
            .map(|f| format!("{a}.{f} == {b}.{f}"))
            .collect();
        // not 0 where they differ; which of the two is larger is left out
        let differ = format!("!({})", same.join(" && "));
        Ok(Val {
            truth: Some(differ),
            ..value(Ty::Bool, "()".to_owned())
        })
    }

    // A call of a function of the text is a call of its definition.
    pub fn own(&mut self, n: &'a Node, f: &'a Node) -> R<(Val, Rc<Helper>)> {
        let h = self.text.helper(f)?;
        let (mut given, mut shared) = (Vec::new(), Vec::new());
        let nodes: Vec<_> = n.inner[1..]
            .iter()
            .zip(f.inner.iter().filter(|p| p.kind == "ParmVarDecl"))
            .filter(|(_, p)| !p.is_context())
            .map(|(n, _)| n)
            .collect();
        ensure!(
            nodes.len() == h.arguments.len(),
            "{} with other arguments",
            h.name
        );
        for (n, a) in nodes.iter().zip(&h.arguments).filter(|(_, a)| a.shared) {
            let p = if n.value_category == "lvalue" {
                self.place(n)?
            } else {
                match self.pointer(n)? {
                    Pointer::Object(p) => self.bound(p)?,
                    Pointer::Guest(p, k) => Place::Guest(p, k, a.ty.clone()),
                    _ => bail!("a part of Ctx for {}", a.name),
                }
            };
            shared.push(p);
        }
        let plain: Vec<_> = nodes
            .iter()
            .zip(&h.arguments)
            .filter(|(_, a)| !a.shared)
            .map(|(n, _)| *n)
            .collect();
        let mut plain = self.operands(&plain)?.into_iter();
        let mut places = shared.iter();
        for a in &h.arguments {
            given.push(if a.shared {
                let p = places.next().context("a place")?;
                self.load(p)?.a()
            } else {
                plain.next().context("a value")?.a()
            });
        }

        let mut code = h.name.clone();
        for g in &h.open {
            if g == "border" || self.text.reading(g) {
                self.open.insert(g.clone());
                if !h.again {
                    code.push_str(&format!(" {g}'"));
                }
            } else {
                self.rounds = true;
                code.push_str(&format!(" ({g} n)"));
            }
        }
        if h.rounds {
            self.rounds = true;
            code.push_str(" n");
        }
        self.block.rounds |= self.rounds;
        for t in &h.takes {
            self.read(t);
            code.push_str(&format!(" {t}"));
        }
        for g in given {
            code.push_str(&format!(" {g}"));
        }
        let mut back = Vec::new();
        for g in &h.gives {
            back.push(if matches!(&g[..], "c" | "m" | "own") {
                g.clone()
            } else {
                self.temporary()
            });
        }
        let v = match h.ty {
            Ty::Void => value(Ty::Void, "()".to_owned()),
            _ if h.pure && back.is_empty() => {
                return Ok((value(h.ty.clone(), code), h));
            }
            _ => {
                let t = self.temporary();
                back.push(t.clone());
                value(h.ty.clone(), t)
            }
        };
        if h.pure {
            let names = back.join(", ");
            let names = if back.len() == 1 {
                names
            } else {
                format!("({names})")
            };
            self.line(&format!("let {names} := {code}"));
        } else {
            let names = if back.is_empty() {
                "(_ : Unit)".to_owned()
            } else {
                back.join(" ")
            };
            self.line(&format!("{code} fun {names} =>"));
            self.tests += 1;
        }
        let mut places = h.arguments.iter().filter(|a| a.shared).zip(&shared);
        for (g, name) in h.gives.iter().zip(&back) {
            if g == name {
                self.wrote(g);
            } else {
                let place = places.by_ref().find(|(a, _)| a.name == *g);
                let (a, p) = place.context("a place to give back to")?;
                self.store(p, &value(a.ty.clone(), name.clone()))?;
            }
        }
        Ok((v, h))
    }

    // `x++` and the like
    fn step(&mut self, n: &'a Node, wanted: bool) -> R<Option<Val>> {
        let to = n.one()?;
        if self.shift(to, constant(U64, 1), &n.opcode[..1])? {
            ensure!(!wanted, "the value of {}", n.opcode);
            return Ok(None);
        }
        let p = self.place(to)?;
        let mut old = self.load(&p)?;
        ensure!(
            matches!(old.ty, Ty::Int { .. }),
            "{} on {:?}",
            n.opcode,
            old.ty
        );
        if wanted {
            old = self.keep(old);
        }
        let one = constant(old.ty.clone(), 1);
        let mut new = self.binary(&n.opcode[..1], old.clone(), one, old.ty.clone())?;
        if wanted && !n.is_postfix {
            new = self.keep(new);
        }
        self.store(&p, &new)?;
        Ok(wanted.then_some(if n.is_postfix { old } else { new }))
    }

    // Moves a pointer along its array. False if `n` names no pointer.
    fn shift(&mut self, n: &'a Node, by: Val, op: &str) -> R<bool> {
        let n = n.bare();
        let d = n
            .referenced_decl
            .as_ref()
            .filter(|_| n.kind == "DeclRefExpr");
        let Some(p) = d
            .filter(|d| d.ty.qual_type.trim_end_matches("const").ends_with('*'))
            .and_then(|d| self.aliases.get(&d.id[..]))
            .cloned()
        else {
            return Ok(false);
        };
        let Place::Item(_, i, _) = &p else {
            bail!("arithmetic on a pointer to something other than an array")
        };
        self.again(&p);
        let by = self.int(by, U64)?;
        let to = self.binary(op, (**i).clone(), by, U64)?;
        self.set(&i.code, &to.code);
        Ok(true)
    }

    // An expression for its effects, with its value if something takes it.
    pub fn effect(&mut self, n: &'a Node, wanted: bool) -> R<Option<Val>> {
        let b = n.bare();
        match (&b.kind[..], &b.opcode[..]) {
            ("BinaryOperator", ",") => {
                let (x, y) = b.two()?;
                self.effect(x, false)?;
                self.effect(y, wanted)
            }
            ("BinaryOperator", "=") | ("CXXOperatorCallExpr", _) => {
                let (x, y) = match &b.inner[..] {
                    [x, y] => (x, y),
                    [f, x, y] if f.bare().names("operator=") => (x, y),
                    _ => bail!("an operator other than ="),
                };
                let v = match self.effect(y, true)? {
                    Some(v) => v,
                    None => bail!("an assignment of nothing"),
                };
                // the value comes before the effects of the place
                let first = std::mem::take(&mut self.pending);
                let code = self.block.code.len();
                let p = self.place(x)?;
                let mut v = v;
                if clash(&v, &self.pending).is_some() {
                    let late = self.block.code.split_off(code);
                    v = self.keep(v);
                    self.block.code.push_str(&late);
                }
                self.pending.extend(first);
                self.store(&p, &v)?;
                // a plain load of what was stored
                Ok(if wanted { Some(self.load(&p)?) } else { None })
            }
            ("CompoundAssignOperator", op) => {
                let (x, y) = b.two()?;
                let op = op.trim_end_matches('=');
                let y = self.expr(y)?;
                if self.shift(x, y.clone(), op)? {
                    ensure!(!wanted, "the value of {op}=");
                    return Ok(None);
                }
                self.pending.clear();
                let p = self.place(x)?;
                let old = self.load(&p)?;
                ensure!(
                    old.ty == y.ty || op == "<<" || op == ">>",
                    "{op}= between types"
                );
                let v = self.binary(op, old.clone(), y, old.ty)?;
                self.store(&p, &v)?;
                ensure!(!wanted, "the value of {op}=");
                Ok(None)
            }
            ("UnaryOperator", "++" | "--") => self.step(b, wanted),
            ("ImplicitCastExpr" | "CStyleCastExpr", _) if b.cast_kind == "ToVoid" => {
                self.effect(b.one()?, false)
            }
            ("ImplicitCastExpr", _)
                if b.cast_kind == "LValueToRValue" && is_assignment(b.one()?) =>
            {
                let v = self
                    .effect(b.one()?, true)?
                    .context("an assignment of nothing")?;
                Ok(Some(Val { ty: b.typ()?, ..v }))
            }
            // assignments are places in C++
            ("DeclRefExpr" | "MemberExpr" | "ArraySubscriptExpr", _) if !wanted => Ok(None),
            _ => {
                self.pending.clear();
                let v = self.expr(n)?;
                Ok(Some(v))
            }
        }
    }
}
