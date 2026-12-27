// What a hand-written block with loops does to registers: which locals and Ctx slots it reads, and for each way out what
// it has assigned and stored on every path (`must`) or some path (`may`) there.
use std::{collections::BTreeMap, mem::take, ops::Range};

use anyhow::{Context, Result, bail, ensure};

use crate::arm::{NZCV, vector};
use crate::text::{
    Binary, Id, Num, Punct, Reader, TYPES, Token, address, hex, operator, register, slot_of,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Exit<'a> {
    On,
    To(u64),
    Label(&'a str),
}

#[derive(Clone, Copy, Default, PartialEq)]
pub struct Path {
    pub touched: bool,
    pub must: u128,
    pub may: u128,
    // slots with the value of the local, slots with another value, and slots written on every path
    pub store: u128,
    pub spoil: u128,
    pub written: u128,
}

impl Path {
    fn join(self, o: Path) -> Path {
        Path {
            touched: self.touched,
            must: self.must & o.must,
            may: self.may | o.may,
            store: self.store & o.store,
            spoil: self.spoil | o.spoil | self.store ^ o.store,
            written: self.written & o.written,
        }
    }

    fn assign(&mut self, m: u128) {
        self.touched = true;
        self.must |= m;
        self.may |= m;
        self.spoil |= self.store & m;
        self.store &= !m;
    }
}

// How a place may be reached: with nothing changed, and otherwise.
type Paths = Vec<Path>;

fn join(mut a: Paths, b: Paths) -> Paths {
    for p in b {
        match a.iter_mut().find(|q| q.touched == p.touched) {
            Some(q) => *q = q.join(p),
            None => a.push(p),
        }
    }
    a.sort_by_key(|p| p.touched);
    a
}

struct Block<'r, 'a> {
    t: &'r [Token<'a>],
    i: usize,
    names: u128,
    slots: u128,
    temps: Vec<&'a str>,
    known: &'r dyn Fn(&str) -> bool,
    exits: BTreeMap<Exit<'a>, Paths>,
    labels: BTreeMap<&'a str, Paths>,
    breaks: Vec<Paths>,
}

pub fn loops(t: &[Token]) -> bool {
    t.iter().any(|t| matches!(t, Id("for" | "while" | "do")))
}

// The locals a block names, the slots it reads, and its ways out.
pub type Effects<'a> = (u128, u128, Vec<(Exit<'a>, Path)>);

pub fn read<'a, B: Binary>(r: &Reader<'a, B>, whole: Range<usize>) -> Result<Effects<'a>> {
    let t = &r.t[whole];
    let mut b = Block {
        t,
        i: 0,
        names: 0,
        slots: 0,
        temps: Vec::new(),
        known: &|n| r.known(n),
        exits: BTreeMap::new(),
        labels: t
            .windows(3)
            .filter_map(|w| match w {
                [Punct(b';' | b'{' | b'}'), Id(l), Punct(b':')] => Some((*l, Paths::new())),
                _ => None,
            })
            .collect(),
        breaks: Vec::new(),
    };
    let end = b.statement(vec![Path::default()])?;
    ensure!(b.i == t.len(), "a block goes on");
    b.leave(Exit::On, end);
    let exits = b.exits.into_iter();
    let exits = exits.flat_map(|(e, ps)| ps.into_iter().map(move |p| (e, p)));
    Ok((b.names, b.slots, exits.collect()))
}

impl<'a> Block<'_, 'a> {
    fn leave(&mut self, to: Exit<'a>, p: Paths) {
        let at = self.exits.entry(to).or_default();
        *at = join(take(at), p);
    }

    fn eat(&mut self, t: Token) -> bool {
        let yes = self.t.get(self.i) == Some(&t);
        self.i += usize::from(yes);
        yes
    }

    fn need(&mut self, t: Token) -> Result<()> {
        ensure!(
            self.eat(t),
            "expected {t:?}, found {:?}",
            self.t.get(self.i)
        );
        Ok(())
    }

    // the tokens up to `end` outside brackets, and past it
    fn until(&mut self, end: u8) -> Result<Range<usize>> {
        let (start, mut depth) = (self.i, 0);
        while let Some(&t) = self.t.get(self.i) {
            self.i += 1;
            match t {
                Punct(c) if c == end && depth == 0 => return Ok(start..self.i - 1),
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                _ => {}
            }
        }
        bail!("no {:?}", end as char)
    }

    // The test in brackets that follows.
    fn test(&mut self, p: Paths) -> Result<Paths> {
        self.need(Punct(b'('))?;
        let test = self.until(b')')?;
        self.expression(p, test)
    }

    // Runs a loop's body until the paths at its head no longer change: those at the head, after the body and at breaks.
    fn repeat(
        &mut self,
        mut head: Paths,
        mut body: impl FnMut(&mut Self, Paths) -> Result<Paths>,
    ) -> Result<[Paths; 3]> {
        let start = self.i;
        for _ in 0..4 {
            let before = (self.exits.clone(), self.labels.clone());
            self.i = start;
            self.breaks.push(Paths::new());
            let end = body(self, head.clone())?;
            let left = self.breaks.pop().context("a loop")?;
            let next = join(head.clone(), end.clone());
            if head == next {
                return Ok([head, end, left]);
            }
            (self.exits, self.labels) = before;
            head = next;
        }
        bail!("a loop whose effects do not settle")
    }

    fn statement(&mut self, p: Paths) -> Result<Paths> {
        let first = *self.t.get(self.i).context("end of a block")?;
        self.i += 1;
        Ok(match (first, self.t.get(self.i)) {
            (Punct(b';'), _) => p,
            (Punct(b'{'), _) => {
                let mut p = p;
                while !self.eat(Punct(b'}')) {
                    p = self.statement(p)?;
                }
                p
            }
            (Id("if"), _) => {
                let p = self.test(p)?;
                let then = self.statement(p.clone())?;
                let other = match self.eat(Id("else")) {
                    true => self.statement(p)?,
                    false => p,
                };
                join(then, other)
            }
            (Id("while"), _) => {
                let [head, _, left] = self.repeat(p, |b, p| {
                    let p = b.test(p)?;
                    b.statement(p)
                })?;
                join(head, left)
            }
            (Id("for"), _) => {
                self.need(Punct(b'('))?;
                let p = self.statement(p)?;
                let forever = self.t.get(self.i) == Some(&Punct(b';'));
                let [head, _, left] = self.repeat(p, |b, p| {
                    let test = b.until(b';')?;
                    let p = b.expression(p, test)?;
                    let step = b.until(b')')?;
                    let p = b.statement(p)?;
                    b.expression(p, step)
                })?;
                if forever { left } else { join(head, left) }
            }
            (Id("do"), _) => {
                let start = self.i;
                self.i += 1;
                self.until(b'}')?;
                let once = self.t[self.i..].starts_with(&[Id("while"), Punct(b'('), Num("0")]);
                self.i = start;
                let body = |b: &mut Self, p| {
                    let p = b.statement(p)?;
                    b.need(Id("while"))?;
                    let p = b.test(p)?;
                    b.need(Punct(b';'))?;
                    Ok(p)
                };
                if once {
                    self.breaks.push(Paths::new());
                    let end = body(self, p)?;
                    join(end, self.breaks.pop().context("a loop")?)
                } else {
                    let [_, end, left] = self.repeat(p, body)?;
                    join(end, left)
                }
            }
            (Id("break"), _) => {
                self.need(Punct(b';'))?;
                let last = self.breaks.last_mut().context("break")?;
                *last = join(take(last), p);
                Paths::new()
            }
            (Id("goto"), Some(&Id(l))) => {
                self.i += 1;
                self.need(Punct(b';'))?;
                match (self.labels.get_mut(l), hex(l, "L_")) {
                    (Some(at), _) => *at = join(take(at), p),
                    (_, Some(a)) => self.leave(Exit::To(a), p),
                    _ => self.leave(Exit::Label(l), p),
                }
                Paths::new()
            }
            (Id(l), Some(Punct(b':'))) => {
                self.i += 1;
                join(p, self.labels[l].clone())
            }
            (Id("const"), _) => self.statement(p)?,
            (Id(ty), Some(Id(_))) if TYPES.contains(&ty) => {
                let list = self.until(b';')?;
                let mut p = p;
                for d in split(self.t, list) {
                    let Id(n) = self.t[d.start] else {
                        bail!("declaration")
                    };
                    ensure!(register(n).is_none(), "declares {n}");
                    self.temps.push(n);
                    p = self.expression(p, (d.start + 2).min(d.end)..d.end)?;
                }
                p
            }
            _ => {
                self.i -= 1;
                let all = self.until(b';')?;
                let mut p = p;
                for part in split(self.t, all) {
                    p = self.assignment(p, part)?;
                }
                p
            }
        })
    }

    // target = target = expression, or an expression with effects
    fn assignment(&mut self, p: Paths, r: Range<usize>) -> Result<Paths> {
        let t = self.t;
        let (mut start, mut depth, mut to) = (r.start, 0, Vec::new());
        for k in r.clone() {
            match t[k] {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                Punct(b'=')
                    if depth == 0
                        && t.get(k + 1) != Some(&Punct(b'='))
                        && !matches!(t[k - 1], Punct(b'!' | b'<' | b'>' | b'=')) =>
                {
                    // `a += b` also reads a
                    let own = matches!(
                        t[k - 1],
                        Punct(b'+' | b'-' | b'*' | b'|' | b'&' | b'^' | b'/')
                    );
                    to.push((start..k - usize::from(own), own));
                    start = k + 1;
                }
                _ => {}
            }
        }
        let mut p = self.expression(p, start..r.end)?;
        for (to, own) in to.into_iter().rev() {
            let target = &t[to.clone()];
            let (mut local, slot) = (0, slot_of(target).unwrap_or(0));
            match target {
                [Id("fa_" | "fb_" | "nzcv")] => local = NZCV,
                [Id(n)] => match register(n) {
                    Some(m) => local = m,
                    None => ensure!(self.temps.contains(n), "assignment to {n}"),
                },
                [Id("MEM"), ..] => {}
                _ => ensure!(slot != 0, "assignment to {target:?}"),
            }
            // memory, whose address the target reads
            let memory = target.len() > 1 && slot == 0;
            if own || memory {
                p = self.expression(p, to)?;
            }
            for q in &mut p {
                if local != 0 {
                    q.assign(local);
                }
                q.touched |= memory || slot != 0;
                (q.spoil, q.store) = (q.spoil | slot, q.store & !slot);
                q.written |= slot;
            }
            p = join(Paths::new(), p);
        }
        Ok(p)
    }

    fn expression(&mut self, ps: Paths, r: Range<usize>) -> Result<Paths> {
        let each = ps.into_iter().map(|p| self.effects(p, r.clone()));
        Ok(join(Paths::new(), each.collect::<Result<_>>()?))
    }

    fn effects(&mut self, mut p: Path, r: Range<usize>) -> Result<Path> {
        let t = &self.t[r];
        let mut k = 0;
        while k < t.len() {
            match t[k..] {
                [a, b, ..] if operator(a, b) => {
                    k += 2;
                    continue;
                }
                [Punct(b'='), ..] => bail!("an assignment in an expression"),
                [Id(n), Punct(a @ (b'+' | b'-')), Punct(b), ..]
                    if a == b && register(n).is_some() =>
                {
                    bail!("{n} changed after it is read")
                }
                [Id(m @ ("PX" | "PV")), Punct(b'('), Num(n), Punct(b')'), ..] => {
                    let n: u16 = n.parse()?;
                    ensure!(n < 31 || m == "PV" && n < 32, "register {n}");
                    let m = if m == "PX" { 1 << n } else { vector(n) };
                    self.names |= m & !p.must;
                    (p.store, p.spoil, p.touched) = (p.store | m, p.spoil & !m, true);
                    p.written |= m;
                    k += 4;
                    continue;
                }
                [Id("c"), Punct(b'-'), Punct(b'>'), ..] => {
                    let end = k + if t.get(k + 4) == Some(&Punct(b'[')) {
                        7
                    } else {
                        4
                    };
                    let m = t.get(k..end).and_then(slot_of).context("Ctx access")?;
                    // its own value, or the slot's, which the reader has the local hold
                    let own = p.written & m == m;
                    ensure!(
                        own || (p.store | p.spoil) & m == 0,
                        "reads a slot it may have written"
                    );
                    if !own {
                        self.slots |= m;
                        self.names |= m;
                    }
                    k = end;
                    continue;
                }
                [Punct(b'&'), Id("nzcv"), ..] => {
                    p.assign(NZCV);
                    k += 1;
                }
                [Punct(b'&'), Id(n), ..] if !self.temps.contains(&n) && address(t, k) => {
                    bail!("the address of {n}")
                }
                [Punct(b'+'), Punct(b'+'), Id(n), ..] | [Punct(b'-'), Punct(b'-'), Id(n), ..] => {
                    if let Some(m) = register(n) {
                        self.names |= m & !p.must;
                        p.assign(m);
                        k += 2;
                    }
                }
                [Id("fa_" | "fb_" | "nzcv"), ..] => {
                    ensure!(p.must & NZCV != 0, "reads flags from before a block");
                }
                [Id(n), ..] => match register(n) {
                    // ((f64x2)vN)[0] is the low half
                    Some(m)
                        if k > 1
                            && t[k - 2] == Id("f64x2")
                            && t[k + 1..].starts_with(&[Punct(b')'), Punct(b'['), Num("0")]) =>
                    {
                        self.names |= m & !p.must & u128::from(u64::MAX);
                    }
                    Some(m) => self.names |= m & !p.must,
                    None => ensure!(
                        self.temps.contains(&n)
                            || matches!(n, "c" | "Ctx" | "BARRIER" | "BORDER")
                            || (self.known)(n),
                        "unknown name {n}"
                    ),
                },
                _ => {}
            }
            k += 1;
        }
        Ok(p)
    }
}

// the parts of r between commas outside brackets
fn split(t: &[Token], r: Range<usize>) -> Vec<Range<usize>> {
    let (mut out, mut start, mut depth) = (Vec::new(), r.start, 0);
    for k in r.clone() {
        match t[k] {
            Punct(b'(' | b'{' | b'[') => depth += 1,
            Punct(b')' | b'}' | b']') => depth -= 1,
            Punct(b',') if depth == 0 => {
                out.push(start..k);
                start = k + 1;
            }
            _ => {}
        }
    }
    out.push(start..r.end);
    out
}
