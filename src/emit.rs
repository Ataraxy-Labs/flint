// Type checking and C emission, one function at a time. Each function's C text depends only on its own body and
// the program's signatures (the header), which is what makes function-level caching sound.

use crate::syntax::*;
use std::collections::HashMap;

pub struct Sig {
    pub self_kind: Option<SelfKind>,
    pub owner: Option<String>,
    pub params: Vec<Ty>,
    pub ret: Ty,
}

pub struct Globals {
    pub structs: HashMap<String, Vec<(String, Ty)>>,
    pub sigs: HashMap<String, Sig>,
}

pub fn globals(p: &Program) -> Result<Globals, String> {
    let mut structs = HashMap::new();
    for s in &p.structs {
        if structs.insert(s.name.clone(), s.fields.clone()).is_some() {
            return Err(format!("struct {} defined twice", s.name));
        }
    }
    let mut sigs = HashMap::new();
    for f in &p.funcs {
        let sig = Sig { self_kind: f.self_kind, owner: f.owner.clone(), params: f.params.iter().map(|p| p.1.clone()).collect(), ret: f.ret.clone() };
        if sigs.insert(f.name.clone(), sig).is_some() {
            return Err(format!("function {} defined twice", f.name));
        }
    }
    if !sigs.contains_key("main") {
        return Err("no fn main".into());
    }
    Ok(Globals { structs, sigs })
}

pub fn cty(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => format!("__FLEX{}__", &n[1..]),
        Ty::Int(n) => match *n {
            "i8" => "int8_t",
            "i16" => "int16_t",
            "i32" => "int32_t",
            "i64" | "isize" => "int64_t",
            "u8" => "uint8_t",
            "u16" => "uint16_t",
            "u32" => "uint32_t",
            _ => "uint64_t",
        }
        .into(),
        Ty::Float(n) => if *n == "f32" { "float" } else { "double" }.into(),
        Ty::Bool => "bool".into(),
        Ty::Unit | Ty::Never => "void".into(),
        Ty::Named(n) => format!("S_{}", n),
        Ty::Ref(t, _) => format!("{}*", cty(t)),
    }
}

pub fn fname(n: &str) -> String {
    format!("f_{}", n.replace("::", "__"))
}

fn signed(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('i'))
}

pub fn header(p: &Program, g: &Globals) -> Result<String, String> {
    let mut h = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include <string.h>\n#include <math.h>\n\
static inline void flint_f64(double v){ if (v == (double)(long long)v && fabs(v) < 1e16) { printf(\"%lld\", (long long)v); return; }\n\
 char b[64]; for (int p = 1; p <= 17; p++) { snprintf(b, sizeof b, \"%.*g\", p, v); if (strtod(b, 0) == v) break; } fputs(b, stdout); }\n",
    );
    // struct definitions in dependency order (a struct holding another by value needs it defined first)
    let mut done: Vec<String> = Vec::new();
    fn visit(n: &str, g: &Globals, done: &mut Vec<String>, stack: &mut Vec<String>, out: &mut String) -> Result<(), String> {
        if done.iter().any(|d| d == n) {
            return Ok(());
        }
        if stack.iter().any(|s| s == n) {
            return Err(format!("struct {} contains itself", n));
        }
        let fields = g.structs.get(n).ok_or_else(|| format!("unknown type {}", n))?;
        stack.push(n.into());
        for (_, t) in fields {
            if let Ty::Named(m) = t {
                visit(m, g, done, stack, out)?;
            }
        }
        stack.pop();
        out.push_str(&format!("typedef struct S_{} {{", n));
        if fields.is_empty() {
            out.push_str(" char _unit;");
        }
        for (f, t) in fields {
            out.push_str(&format!(" {} m_{};", cty(t), f));
        }
        out.push_str(&format!(" }} S_{};\n", n));
        done.push(n.into());
        Ok(())
    }
    let mut out = String::new();
    // forward typedefs so pointers to later structs work
    for s in &p.structs {
        h.push_str(&format!("struct S_{};\n", s.name));
    }
    for s in &p.structs {
        visit(&s.name, g, &mut done, &mut Vec::new(), &mut out)?;
    }
    h.push_str(&out);
    // prototypes are not here: each chunk declares only the functions it calls (see main.rs)
    Ok(h)
}

fn self_ty(f: &Func) -> Option<Ty> {
    let o = Ty::Named(f.owner.clone()?);
    Some(match f.self_kind? {
        SelfKind::Value => o,
        SelfKind::Ref => Ty::Ref(Box::new(o), false),
        SelfKind::RefMut => Ty::Ref(Box::new(o), true),
    })
}

pub fn proto(f: &Func) -> String {
    let mut ps = Vec::new();
    if let Some(t) = self_ty(f) {
        ps.push(format!("{} v_self", cty(&t)));
    }
    for (i, (_, t)) in f.params.iter().enumerate() {
        ps.push(format!("{} a{}", cty(t), i));
    }
    if ps.is_empty() {
        ps.push("void".into());
    }
    format!("{} {}({})", cty(&f.ret), fname(&f.name), ps.join(", "))
}

struct Fx<'a> {
    g: &'a Globals,
    scopes: Vec<Vec<(String, Ty, String)>>,
    n: usize,
    ret: Ty,
    // integer literals whose type is not known yet: "?N" -> what it was unified with
    flex: std::cell::RefCell<HashMap<&'static str, Ty>>,
}

fn is_flex(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('?'))
}

type R<T> = Result<T, String>;

pub fn emit_fn(f: &Func, g: &Globals) -> R<String> {
    let mut x = Fx { g, scopes: vec![vec![]], n: 0, ret: f.ret.clone(), flex: Default::default() };
    let mut body = String::new();
    if let Some(t) = self_ty(f) {
        x.scopes[0].push(("self".into(), t, "v_self".into()));
    }
    for (i, (n, t)) in f.params.iter().enumerate() {
        // copy params into locals so `mut` params can be assigned
        let c = x.fresh(n);
        body.push_str(&format!("  {} {} = a{};\n", cty(t), c, i));
        x.scopes[0].push((n.clone(), t.clone(), c));
    }
    for s in &f.body.stmts {
        body.push_str(&format!("  {}\n", x.stmt(s)?));
    }
    if let Some(t) = &f.body.tail {
        let (c, ty) = x.expr(t, Some(&f.ret.clone()))?;
        if f.ret != Ty::Unit && ty != Ty::Never && ty != Ty::Unit {
            x.unify(&f.ret, &ty, "return value")?;
            body.push_str(&format!("  return {};\n", c));
        } else {
            body.push_str(&format!("  {};\n", c));
        }
    }
    let mut text = format!("{} {{\n{}}}\n", proto(f), body);
    // settle every integer literal type: what it was unified with, or i32 like rustc
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(p) = rest.find("__FLEX") {
        out.push_str(&rest[..p]);
        let after = &rest[p + 6..];
        let end = after.find("__").unwrap();
        let id: &'static str = Box::leak(format!("?{}", &after[..end]).into_boxed_str());
        let t = x.resolve(&Ty::Int(id));
        out.push_str(&cty(&if is_flex(&t) { Ty::Int("i32") } else { t }));
        rest = &after[end + 2..];
    }
    out.push_str(rest);
    let text = out;
    Ok(text)
}

fn is_lvalue(e: &Expr) -> bool {
    matches!(e, Expr::Var(_) | Expr::Field(..) | Expr::Deref(_))
}

fn breaks(b: &Block) -> bool {
    fn e(x: &Expr) -> bool {
        match x {
            Expr::Break => true,
            Expr::While(..) | Expr::Loop(_) => false,
            Expr::If(c, t, el) => e(c) || breaks(t) || el.as_deref().map_or(false, e),
            Expr::Block(b) => breaks(b),
            Expr::Bin(_, a, b2) | Expr::Assign(_, a, b2) => e(a) || e(b2),
            _ => false,
        }
    }
    b.stmts.iter().any(|s| match s {
        Stmt::Let(_, _, x) | Stmt::Expr(x) => e(x),
    }) || b.tail.as_deref().map_or(false, e)
}

impl<'a> Fx<'a> {
    fn fresh(&mut self, n: &str) -> String {
        self.n += 1;
        format!("v_{}_{}", n, self.n)
    }
    fn lookup(&self, n: &str) -> R<(Ty, String)> {
        for s in self.scopes.iter().rev() {
            for (k, t, c) in s.iter().rev() {
                if k == n {
                    return Ok((t.clone(), c.clone()));
                }
            }
        }
        Err(format!("unknown variable `{}`", n))
    }
    fn resolve(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        loop {
            match &t {
                Ty::Int(n) if n.starts_with('?') => match self.flex.borrow().get(n) {
                    Some(u) => t = u.clone(),
                    None => return t,
                },
                Ty::Ref(i, m) => return Ty::Ref(Box::new(self.resolve(i)), *m),
                _ => return t,
            }
        }
    }
    fn unify(&self, want: &Ty, got: &Ty, what: &str) -> R<()> {
        let (want, got) = (&self.resolve(want), &self.resolve(got));
        if let (Ty::Int(w), true) = (want, is_flex(got)) {
            if want != got { if let Ty::Int(g) = got { self.flex.borrow_mut().insert(g, Ty::Int(w)); } }
            return Ok(());
        }
        if let (true, Ty::Int(g)) = (is_flex(want), got) {
            if let Ty::Int(w) = want { self.flex.borrow_mut().insert(w, Ty::Int(g)); }
            return Ok(());
        }
        if let (Ty::Ref(a, ma), Ty::Ref(b, mb)) = (want, got) {
            if *ma && !*mb {
                return Err(format!("type mismatch in {}: expected &mut, found &", what));
            }
            return self.unify(a, b, what);
        }
        if want == got || *got == Ty::Never {
            return Ok(());
        }
        // &mut T is usable where &T is wanted
        if let (Ty::Ref(a, false), Ty::Ref(b, true)) = (want, got) {
            if a == b {
                return Ok(());
            }
        }
        Err(format!("type mismatch in {}: expected {:?}, found {:?}", what, want, got))
    }

    fn stmt(&mut self, s: &Stmt) -> R<String> {
        match s {
            Stmt::Let(n, t, e) => {
                let (c, ty) = self.expr(e, t.as_ref())?;
                let ty = match t {
                    Some(t) => {
                        self.unify(t, &ty, &format!("let {}", n))?;
                        t.clone()
                    }
                    None => ty,
                };
                if ty == Ty::Unit || ty == Ty::Never {
                    return Ok(format!("{};", c));
                }
                let cn = self.fresh(n);
                let line = format!("{} {} = {};", cty(&ty), cn, c);
                self.scopes.last_mut().unwrap().push((n.clone(), ty, cn));
                Ok(line)
            }
            Stmt::Expr(e) => Ok(format!("{};", self.expr(e, None)?.0)),
        }
    }

    fn block(&mut self, b: &Block, expect: Option<&Ty>) -> R<(String, Ty)> {
        self.scopes.push(vec![]);
        let mut s = String::from("({ ");
        let mut diverges = false;
        for st in &b.stmts {
            if let Stmt::Expr(Expr::Return(_) | Expr::Break | Expr::Continue) = st {
                diverges = true;
            }
            s.push_str(&self.stmt(st)?);
            s.push(' ');
        }
        let ty = match &b.tail {
            Some(t) => {
                let (c, ty) = self.expr(t, expect)?;
                s.push_str(&c);
                s.push_str("; ");
                ty
            }
            None if diverges => Ty::Never,
            None => Ty::Unit,
        };
        s.push_str("})");
        self.scopes.pop();
        Ok((s, ty))
    }

    fn flex_lit(&self, s: &str) -> (String, Ty) {
        // can't borrow mut here; mint ids from a separate counter in the map size
        let id = format!("?L{}", self.flex.borrow().len() + 1000 * (s.len() + 1) + self.lit_seq());
        let t = Ty::Int(Box::leak(id.into_boxed_str()));
        (format!("(({}){}LL)", cty(&t), s), t)
    }
    fn lit_seq(&self) -> usize {
        thread_local!(static SEQ: std::cell::Cell<usize> = std::cell::Cell::new(0));
        SEQ.with(|c| { c.set(c.get() + 1); c.get() })
    }
    fn int_lit(&self, s: &str, expect: Option<&Ty>) -> (String, Ty) {
        const SUF: &[&str] = &["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize"];
        let (digits, ty) = match SUF.iter().find(|x| s.ends_with(**x) && !s.starts_with("0x")) {
            Some(x) => (&s[..s.len() - x.len()], Ty::Int(x)),
            None => (
                s,
                match expect {
                    Some(t @ Ty::Int(_)) => t.clone(),
                    Some(Ty::Float(f)) => return (format!("((double){}.0)", s), Ty::Float(f)),
                    _ => return self.flex_lit(s),
                },
            ),
        };
        let suffix = if signed(&ty) { "LL" } else { "ULL" };
        (format!("(({}){}{})", cty(&ty), digits, suffix), ty)
    }

    fn expr(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        Ok(match e {
            Expr::Int(s) => self.int_lit(s, expect),
            Expr::Float(s) => {
                let f32_ = s.ends_with("f32") || matches!(expect, Some(Ty::Float("f32")));
                let d = s.trim_end_matches("f64").trim_end_matches("f32");
                let d = if d.contains('.') || d.contains('e') { d.to_string() } else { format!("{}.0", d) };
                if f32_ {
                    (format!("{}f", d), Ty::Float("f32"))
                } else {
                    (d, Ty::Float("f64"))
                }
            }
            Expr::Bool(b) => ((if *b { "true" } else { "false" }).into(), Ty::Bool),
            Expr::Var(n) => {
                let (t, c) = self.lookup(n)?;
                (c, t)
            }
            Expr::Bin(op, l, r) => {
                let cmp = matches!(*op, "==" | "!=" | "<" | ">" | "<=" | ">=");
                let logic = matches!(*op, "&&" | "||");
                let shift = matches!(*op, "<<" | ">>");
                let lexp = if cmp || logic { if logic { Some(Ty::Bool) } else { None } } else { expect.cloned() };
                // a bare literal on the left takes its type from the right
                let (lc, lt, rc, rt) = if matches!(**l, Expr::Int(_) | Expr::Float(_)) && !logic {
                    let (rc, rt) = self.expr(r, lexp.as_ref())?;
                    let (lc, lt) = self.expr(l, Some(&rt))?;
                    (lc, lt, rc, rt)
                } else {
                    let (lc, lt) = self.expr(l, lexp.as_ref())?;
                    let rexp = if shift { None } else { Some(lt.clone()) };
                    let (rc, rt) = self.expr(r, rexp.as_ref())?;
                    (lc, lt, rc, rt)
                };
                if logic {
                    self.unify(&Ty::Bool, &lt, op)?;
                    self.unify(&Ty::Bool, &rt, op)?;
                    (format!("({} {} {})", lc, op, rc), Ty::Bool)
                } else if cmp {
                    let (lt2, rt2) = (lt.deref_all(), rt.deref_all());
                    self.unify(lt2, rt2, op)?;
                    let d = |c: String, t: &Ty| -> String {
                        let mut c = c;
                        let mut t = t;
                        while let Ty::Ref(i, _) = t {
                            c = format!("(*{})", c);
                            t = i;
                        }
                        c
                    };
                    (format!("({} {} {})", d(lc, &lt), op, d(rc, &rt)), Ty::Bool)
                } else {
                    if !shift {
                        self.unify(&lt, &rt, op)?;
                    }
                    if !lt.is_num() && !(lt == Ty::Bool && matches!(*op, "&" | "|" | "^")) {
                        return Err(format!("operator {} needs numbers, found {:?}", op, lt));
                    }
                    if lt.is_int() {
                        (format!("(({})({} {} {}))", cty(&lt), lc, op, rc), lt)
                    } else {
                        (format!("({} {} {})", lc, op, rc), lt)
                    }
                }
            }
            Expr::Un(op, x) => {
                let (c, t) = self.expr(x, expect)?;
                match (*op, &t) {
                    ("-", t2) if t2.is_num() => (format!("(({})(-{}))", cty(&t), c), t),
                    ("!", Ty::Bool) => (format!("(!{})", c), t),
                    ("!", t2) if t2.is_int() => (format!("(({})(~{}))", cty(&t), c), t),
                    _ => return Err(format!("bad operand for unary {}: {:?}", op, t)),
                }
            }
            Expr::Call(name, args) => {
                let sig = self.g.sigs.get(name).ok_or_else(|| format!("unknown function `{}`", name))?;
                let (params, ret, sk) = (sig.params.clone(), sig.ret.clone(), sig.self_kind);
                let mut cs = Vec::new();
                let mut rest = &args[..];
                if sk.is_some() {
                    let owner = sig.owner.clone().unwrap();
                    let recv = args.first().ok_or_else(|| format!("{} needs a receiver", name))?;
                    cs.push(self.receiver(recv, sk.unwrap(), &owner)?);
                    rest = &args[1..];
                }
                if rest.len() != params.len() {
                    return Err(format!("{} takes {} arguments, given {}", name, params.len(), rest.len()));
                }
                for (a, p) in rest.iter().zip(&params) {
                    let (c, t) = self.expr(a, Some(p))?;
                    self.unify(p, &t, &format!("argument to {}", name))?;
                    cs.push(c);
                }
                (format!("{}({})", fname(name), cs.join(", ")), ret)
            }
            Expr::MCall(recv, m, args) => {
                let (_, rt) = self.peek_ty(recv)?;
                let owner = match rt.deref_all() {
                    Ty::Named(n) => n.clone(),
                    t => return Err(format!("no method {} on {:?}", m, t)),
                };
                let name = format!("{}::{}", owner, m);
                let mut all = vec![(**recv).clone()];
                all.extend(args.iter().cloned());
                if self.g.sigs.get(&name).map_or(true, |s| s.self_kind.is_none()) {
                    return Err(format!("no method `{}` on {}", m, owner));
                }
                self.expr(&Expr::Call(name, all), expect)?
            }
            Expr::Field(x, f) => {
                let (mut c, mut t) = self.expr(x, None)?;
                while let Ty::Ref(i, _) = t {
                    c = format!("(*{})", c);
                    t = *i;
                }
                let sn = match &t {
                    Ty::Named(n) => n.clone(),
                    _ => return Err(format!("no field {} on {:?}", f, t)),
                };
                let ft = self.g.structs[&sn].iter().find(|(n, _)| n == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, sn))?;
                (format!("{}.m_{}", c, f), ft)
            }
            Expr::StructLit(n, fs) => {
                let fields = self.g.structs.get(n).ok_or_else(|| format!("unknown struct {}", n))?.clone();
                let mut parts = Vec::new();
                for (f, v) in fs {
                    let ft = fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, n))?;
                    let (c, t) = self.expr(v, Some(&ft))?;
                    self.unify(&ft, &t, &format!("field {}.{}", n, f))?;
                    parts.push(format!(".m_{} = {}", f, c));
                }
                if fs.len() != fields.len() {
                    return Err(format!("struct {} literal needs all {} fields", n, fields.len()));
                }
                if parts.is_empty() {
                    parts.push("._unit = 0".into());
                }
                (format!("((S_{}){{ {} }})", n, parts.join(", ")), Ty::Named(n.clone()))
            }
            Expr::Assign(op, l, r) => {
                let (lc, lt) = self.expr(l, None)?;
                let (rc, rt) = self.expr(r, Some(&lt))?;
                if *op == "=" {
                    self.unify(&lt, &rt, "assignment")?;
                    (format!("({} = {})", lc, rc), Ty::Unit)
                } else {
                    let bop = &op[..op.len() - 1];
                    if !matches!(bop, "<<" | ">>") {
                        self.unify(&lt, &rt, op)?;
                    }
                    (format!("({} = ({})({} {} {}))", lc, cty(&lt), lc, bop, rc), Ty::Unit)
                }
            }
            Expr::If(c, t, el) => {
                let (cc, ct) = self.expr(c, Some(&Ty::Bool))?;
                self.unify(&Ty::Bool, &ct, "if condition")?;
                let (tc, tt) = self.block(t, expect)?;
                let (ec, et) = match el {
                    Some(x) => {
                        let hint = if tt == Ty::Never { expect.cloned() } else { Some(tt.clone()) };
                        self.expr(x, hint.as_ref())?
                    }
                    None => ("({ })".into(), Ty::Unit),
                };
                let ty = if tt == Ty::Never { et.clone() } else { tt.clone() };
                if tt != Ty::Never && et != Ty::Never {
                    self.unify(&tt, &et, "if/else branches")?;
                }
                if ty == Ty::Unit || ty == Ty::Never {
                    (format!("({{ if ({}) {{ {}; }} else {{ {}; }} }})", cc, tc, ec), ty)
                } else {
                    let v = self.fresh("if");
                    let set = |c: &str, t: &Ty| if *t == Ty::Never { format!("{};", c) } else { format!("{} = {};", v, c) };
                    (format!("({{ {} {}; if ({}) {{ {} }} else {{ {} }} {}; }})", cty(&ty), v, cc, set(&tc, &tt), set(&ec, &et), v), ty)
                }
            }
            Expr::While(c, b) => {
                let (cc, ct) = self.expr(c, Some(&Ty::Bool))?;
                self.unify(&Ty::Bool, &ct, "while condition")?;
                let (bc, _) = self.block(b, None)?;
                (format!("({{ while ({}) {{ {}; }} }})", cc, bc), Ty::Unit)
            }
            Expr::Loop(b) => {
                let (bc, _) = self.block(b, None)?;
                (format!("({{ for (;;) {{ {}; }} }})", bc), if breaks(b) { Ty::Unit } else { Ty::Never })
            }
            Expr::Block(b) => self.block(b, expect)?,
            Expr::Break => ("({ break; })".into(), Ty::Never),
            Expr::Continue => ("({ continue; })".into(), Ty::Never),
            Expr::Return(x) => match x {
                Some(x) => {
                    let ret = self.ret.clone();
                    let (c, t) = self.expr(x, Some(&ret))?;
                    self.unify(&ret, &t, "return")?;
                    if ret == Ty::Unit {
                        (format!("({{ {}; return; }})", c), Ty::Never)
                    } else {
                        (format!("({{ return {}; }})", c), Ty::Never)
                    }
                }
                None => ("({ return; })".into(), Ty::Never),
            },
            Expr::Ref(m, x) => {
                let inner = match expect {
                    Some(Ty::Ref(i, _)) => Some((**i).clone()),
                    _ => None,
                };
                let (c, t) = self.expr(x, inner.as_ref())?;
                let code = if is_lvalue(x) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) };
                (code, Ty::Ref(Box::new(t), *m))
            }
            Expr::Deref(x) => {
                let (c, t) = self.expr(x, None)?;
                match t {
                    Ty::Ref(i, _) => (format!("(*{})", c), *i),
                    t => return Err(format!("cannot dereference {:?}", t)),
                }
            }
            Expr::Cast(x, t) => {
                let (c, from) = self.expr(x, None)?;
                if !(from.is_num() || from == Ty::Bool) || !t.is_num() {
                    return Err(format!("cannot cast {:?} as {:?}", from, t));
                }
                (format!("(({})({}))", cty(t), c), t.clone())
            }
            Expr::Print(nl, fmt, args) => {
                let mut out = Vec::new();
                let mut lit = String::new();
                let flush = |lit: &mut String, out: &mut Vec<String>| {
                    if !lit.is_empty() {
                        let esc = lit.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n").replace('\t', "\\t").replace('%', "%%");
                        out.push(format!("printf(\"{}\");", esc));
                        lit.clear();
                    }
                };
                let ch: Vec<char> = fmt.chars().collect();
                let mut i = 0;
                let mut ai = 0;
                while i < ch.len() {
                    if ch[i] == '{' && i + 1 < ch.len() && ch[i + 1] == '{' {
                        lit.push('{');
                        i += 2;
                    } else if ch[i] == '}' && i + 1 < ch.len() && ch[i + 1] == '}' {
                        lit.push('}');
                        i += 2;
                    } else if ch[i] == '{' {
                        let close = ch[i..].iter().position(|c| *c == '}').ok_or("unclosed {} in format string")? + i;
                        flush(&mut lit, &mut out);
                        let a = args.get(ai).ok_or("missing format argument")?;
                        ai += 1;
                        let (c, t) = self.expr(a, None)?;
                        let mut c = c;
                        let mut t = self.resolve(&t);
                        if is_flex(&t) { t = Ty::Int("i64"); }
                        while let Ty::Ref(inner, _) = t {
                            c = format!("(*{})", c);
                            t = *inner;
                        }
                        out.push(match &t {
                            Ty::Int(_) if signed(&t) => format!("printf(\"%lld\", (long long){});", c),
                            Ty::Int(_) => format!("printf(\"%llu\", (unsigned long long){});", c),
                            Ty::Float(_) => format!("flint_f64((double){});", c),
                            Ty::Bool => format!("fputs({} ? \"true\" : \"false\", stdout);", c),
                            t => return Err(format!("cannot print {:?}", t)),
                        });
                        i = close + 1;
                    } else {
                        lit.push(ch[i]);
                        i += 1;
                    }
                }
                if *nl {
                    lit.push('\n');
                }
                flush(&mut lit, &mut out);
                (format!("({{ {} }})", out.join(" ")), Ty::Unit)
            }
        })
    }

    // the type of an expression without keeping its code (used to pick a method's owner)
    fn peek_ty(&mut self, e: &Expr) -> R<(String, Ty)> {
        let n = self.n;
        let r = self.expr(e, None);
        self.n = n;
        r
    }

    fn receiver(&mut self, recv: &Expr, sk: SelfKind, owner: &str) -> R<String> {
        let (mut c, mut t) = self.expr(recv, None)?;
        let want = Ty::Named(owner.to_string());
        // peel references down to one level (or zero for by-value self)
        while let Ty::Ref(i, _) = &t {
            if matches!(**i, Ty::Ref(..)) || sk == SelfKind::Value {
                c = format!("(*{})", c);
                t = (**i).clone();
            } else {
                break;
            }
        }
        match (&t, sk) {
            (Ty::Named(_), SelfKind::Value) => {
                self.unify(&want, &t, "method receiver")?;
                Ok(c)
            }
            (Ty::Named(_), _) => {
                self.unify(&want, &t, "method receiver")?;
                Ok(if is_lvalue(recv) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) })
            }
            (Ty::Ref(i, _), _) => {
                self.unify(&want, i, "method receiver")?;
                Ok(c)
            }
            _ => Err(format!("bad receiver {:?} for {}", t, owner)),
        }
    }
}
