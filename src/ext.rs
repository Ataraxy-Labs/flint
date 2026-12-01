// Calls and generic instantiation, methods on built-in types, Vec/String/slices, closures (expanded inline), and
// iterator chains, which are fused at compile time into one loop: `v.iter().map(f).filter(p).sum()` becomes a
// single `for` with no iterator objects at runtime.

use crate::emit::*;
use crate::syntax::*;
use std::collections::HashMap;

// async blocks already given a global closure number this build, by block, place and captures (see make_future)
static FUTURE_DEFS: std::sync::Mutex<Option<HashMap<String, usize>>> = std::sync::Mutex::new(None);

pub fn loop_breaks(b: &Block) -> bool {
    fn e(x: &Expr, depth: usize) -> bool {
        match x {
            Expr::Break(None, _) => depth == 0,
            Expr::Break(Some(_), _) => true,
            Expr::While(_, c, b) => e(c, depth) || blk(b, depth + 1),
            Expr::Loop(_, b) => blk(b, depth + 1),
            Expr::For(_, _, it, b) => e(it, depth) || blk(b, depth + 1),
            Expr::WhileLet(_, _, c, b) => e(c, depth) || blk(b, depth + 1),
            Expr::If(c, t, el) => e(c, depth) || blk(t, depth) || el.as_deref().map_or(false, |x| e(x, depth)),
            Expr::IfLet(_, c, t, el) => e(c, depth) || blk(t, depth) || el.as_deref().map_or(false, |x| e(x, depth)),
            Expr::Match(s, arms) => e(s, depth) || arms.iter().any(|a| e(&a.2, depth)),
            Expr::Block(b) => blk(b, depth),
            Expr::Bin(_, a, b2) | Expr::Assign(_, a, b2) => e(a, depth) || e(b2, depth),
            _ => false,
        }
    }
    fn blk(b: &Block, depth: usize) -> bool {
        b.stmts.iter().any(|s| match s {
            Stmt::Let(_, _, Some(x)) | Stmt::Expr(x) | Stmt::LetElse(_, _, x, _) => e(x, depth),
            _ => false,
        }) || b.tail.as_deref().map_or(false, |x| e(x, depth))
    }
    blk(b, 0)
}

pub fn std_const(n: &str) -> Option<(String, Ty)> {
    let (tn, k) = n.rsplit_once("::")?;
    let tn = tn.trim_start_matches("std::").trim_start_matches("core::");
    let tn = if tn == "consts" { "f64::consts" } else { tn };
    const INTS: &[&str] = &["i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize", "i128", "u128"];
    if let Some(tn) = INTS.iter().find(|x| **x == tn) {
        let t = Ty::Int(tn);
        let bits = int_bits(&t);
        let c = cty(&t);
        let v = match (k, signed(&t)) {
            ("MAX", true) => format!("(({0})(~(({0})1 << {1})))", c, bits - 1),
            ("MIN", true) => format!("(({0})(({0})1 << {1}))", c, bits - 1),
            ("MAX", false) => format!("(~({})0)", c),
            ("MIN", false) => format!("(({})0)", c),
            ("BITS", _) => return Some((format!("((uint32_t){})", bits), Ty::Int("u32"))),
            _ => return None,
        };
        return Some((v, t));
    }
    if tn == "ErrorKind" || tn == "io::ErrorKind" {
        // io::ErrorKind as a small integer
        const KINDS: &[&str] = &["NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset", "ConnectionAborted", "NotConnected", "AddrInUse", "AddrNotAvailable", "BrokenPipe", "AlreadyExists", "WouldBlock", "InvalidInput", "InvalidData", "TimedOut", "WriteZero", "Interrupted", "Unsupported", "UnexpectedEof", "OutOfMemory", "Other"];
        return KINDS.iter().position(|x| *x == k).map(|i| (format!("((int32_t){})", i + 1), Ty::Int("i32")));
    }
    if tn.ends_with("Ordering") && matches!(k, "Relaxed" | "Release" | "Acquire" | "AcqRel" | "SeqCst") {
        let i = ["Relaxed", "Release", "Acquire", "AcqRel", "SeqCst"].iter().position(|x| *x == k).unwrap();
        return Some((format!("((uint8_t){})", i), Ty::Int("u8")));
    }
    if tn == "BacktraceStatus" || tn == "backtrace::BacktraceStatus" {
        return ["Unsupported", "Disabled", "Captured"].iter().position(|x| *x == k).map(|i| (format!("((int32_t){})", i), Ty::Int("i32")));
    }
    if tn == "ExitCode" || tn == "process::ExitCode" {
        return match k {
            "SUCCESS" => Some(("((uint8_t)0)".into(), Ty::Int("u8"))),
            "FAILURE" => Some(("((uint8_t)1)".into(), Ty::Int("u8"))),
            _ => None,
        };
    }
    let f = if tn.starts_with("f32") { "f32" } else { "f64" };
    let w = f == "f32";
    let iv = match (tn, k) {
        ("f64" | "f32", "MANTISSA_DIGITS") => Some(if w { 24 } else { 53 }),
        ("f64" | "f32", "DIGITS") => Some(if w { 6 } else { 15 }),
        ("f64" | "f32", "MAX_DIGITS10") => Some(if w { 9 } else { 17 }),
        ("f64" | "f32", "RADIX") => Some(2),
        ("f64" | "f32", "MAX_EXP") => Some(if w { 128 } else { 1024 }),
        ("f64" | "f32", "MIN_EXP") => Some(if w { -125 } else { -1021 }),
        ("f64" | "f32", "MAX_10_EXP") => Some(if w { 38 } else { 308 }),
        ("f64" | "f32", "MIN_10_EXP") => Some(if w { -37 } else { -307 }),
        _ => None,
    };
    if let Some(iv) = iv {
        let t = if k.contains("EXP") { Ty::Int("i32") } else { Ty::Int("u32") };
        return Some((format!("(({}){})", cty(&t), iv), t));
    }
    if w {
        let v = match k {
            "MAX" => Some("3.40282347e+38f"),
            "MIN" => Some("-3.40282347e+38f"),
            "EPSILON" => Some("1.1920929e-7f"),
            "MIN_POSITIVE" => Some("1.17549435e-38f"),
            _ => None,
        };
        if let (Some(v), true) = (v, tn == "f32") {
            return Some((v.into(), Ty::Float("f32")));
        }
    }
    let v = match (tn, k) {
        ("f32", "MAX") => "3.40282347e+38f",
        ("f32", "MIN") => "-3.40282347e+38f",
        ("f32", "EPSILON") => "1.1920929e-7f",
        ("f32", "MIN_POSITIVE") => "1.17549435e-38f",
        ("f64", "MIN_POSITIVE") => "2.2250738585072014e-308",
        ("f64::consts" | "f32::consts", "FRAC_PI_2") => "1.5707963267948966",
        ("f64::consts" | "f32::consts", "FRAC_PI_3") => "1.0471975511965979",
        ("f64::consts" | "f32::consts", "FRAC_PI_4") => "0.7853981633974483",
        ("f64::consts" | "f32::consts", "FRAC_PI_6") => "0.5235987755982989",
        ("f64::consts" | "f32::consts", "FRAC_PI_8") => "0.39269908169872414",
        ("f64::consts" | "f32::consts", "FRAC_1_PI") => "0.3183098861837907",
        ("f64::consts" | "f32::consts", "FRAC_2_PI") => "0.6366197723675814",
        ("f64::consts" | "f32::consts", "FRAC_2_SQRT_PI") => "1.1283791670955126",
        ("f64::consts" | "f32::consts", "FRAC_1_SQRT_2") => "0.7071067811865476",
        ("f64::consts" | "f32::consts", "LN_2") => "0.6931471805599453",
        ("f64::consts" | "f32::consts", "LN_10") => "2.302585092994046",
        ("f64::consts" | "f32::consts", "LOG2_E") => "1.4426950408889634",
        ("f64::consts" | "f32::consts", "LOG10_E") => "0.4342944819032518",
        ("f64::consts" | "f32::consts", "LOG2_10") => "3.321928094887362",
        ("f64::consts" | "f32::consts", "LOG10_2") => "0.3010299956639812",
        ("f64" | "f32", "MAX") => "1.7976931348623157e308",
        ("f64" | "f32", "MIN") => "-1.7976931348623157e308",
        ("f64" | "f32", "INFINITY") => "(1.0/0.0)",
        ("f64" | "f32", "NEG_INFINITY") => "(-1.0/0.0)",
        ("f64" | "f32", "EPSILON") => "2.220446049250313e-16",
        ("f64" | "f32", "NAN") => "(0.0/0.0)",
        ("f64::consts" | "f32::consts", "PI") => "3.141592653589793",
        ("f64::consts" | "f32::consts", "E") => "2.718281828459045",
        ("f64::consts" | "f32::consts", "TAU") => "6.283185307179586",
        ("f64::consts" | "f32::consts", "SQRT_2") => "1.4142135623730951",
        _ => return None,
    };
    Some((v.into(), Ty::Float(f)))
}

const SOURCES: &[&str] = &["match_indices", "components", "rsplit", "splitn", "rsplitn", "split_terminator", "matches", "keys", "values", "values_mut", "intersection", "union", "difference", "symmetric_difference", "drain", "iter", "iter_mut", "into_iter", "chars", "bytes", "char_indices", "lines", "split", "split_whitespace", "split_ascii_whitespace", "windows", "chunks", "escape_unicode", "escape_default", "escape_debug"];
const ADAPTERS: &[&str] = &["map", "filter", "filter_map", "enumerate", "rev", "skip", "take", "step_by", "zip", "cloned", "copied", "take_while", "skip_while", "inspect", "flat_map", "flatten"];
const TERMINALS: &[&str] = &["try_fold", "next", "collect", "sum", "product", "count", "min", "max", "min_by_key", "max_by_key", "min_by", "max_by", "any", "all", "fold", "for_each", "last", "nth", "position", "find", "find_map"];

thread_local! {
    static MATERIALIZING: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn is_chain(e: &Expr) -> bool {
    match e {
        Expr::Range(..) => true,
        Expr::Call(n, _, a) if a.is_empty() && matches!(n.as_str(), "env::args" | "std::env::args" | "args" | "env::args_os" | "std::env::args_os" | "args_os") => true,
        Expr::Call(n, _, _) if matches!(n.trim_start_matches("std::"), "iter::once" | "iter::empty" | "iter::repeat" | "once" | "repeat" | "empty" | "iter::successors") => true,
        Expr::MCall(_, m, _, _) if SOURCES.contains(&m.as_str()) => true,
        Expr::MCall(r, m, _, _) if ADAPTERS.contains(&m.as_str()) => is_chain(r),
        _ => false,
    }
}

// what a pipeline source produces, before adapters
struct Source {
    setup: String,      // statements before the loop
    head: String,       // `for (...)`
    init: String,       // first statements of each iteration (binds `elem`)
    elem: String,
    elem_ty: Ty,
}

pub enum Callable {
    Closure(usize),
    Global(usize, String), // a closure passed in from the caller, with its environment pointer
    Value(String, Ty),     // a fn pointer or closure value
    Path(String),
}

// `(*PTR)` whose PTR is computed by a call: PTR, to be evaluated once
fn once_ptr(c: &str) -> Option<&str> {
    let inner = c.strip_prefix("(*")?.strip_suffix(')')?;
    if !inner.contains("f_") {
        return None;
    }
    let mut depth = 0i32;
    for ch in inner.chars() {
        match ch {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    if depth == 0 { Some(inner) } else { None }
}

impl<'a> Fx<'a> {
    // the declared type of a plain variable expression (keeps Rc), else unknown
    pub fn expr_type_raw(&self, e: &Expr) -> Ty {
        match e {
            Expr::Var(n) => self.lookup(n).map(|(t, _)| t).unwrap_or(Ty::Unit),
            _ => Ty::Unit,
        }
    }

    // the type before Rc is resolved away (follows inference variables only)
    pub fn raw(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        loop {
            match &t {
                Ty::Var(id) => match self.tvars.borrow().get(id) {
                    Some(u) => t = u.clone(),
                    None => return t,
                },
                _ => return t,
            }
        }
    }

    // the type an expression would have, without keeping any code it generates
    pub fn peek_ty(&mut self, e: &Expr) -> Option<Ty> {
        let saved = (self.n, self.used.len(), self.reqs.len(), self.closures.len(), self.helper_protos.len(), self.helper_bodies.len(), self.pending_unlocks.len(), self.moved.clone(), self.pending_maps.len());
        // helpers generated while peeking are dropped below, so they must not count as done
        let done_before = self.helper_done.clone();
        let r = self.expr(e, None).ok().map(|(_, t)| self.resolve(&t));
        self.helper_done = done_before;
        self.n = saved.0;
        self.used.truncate(saved.1);
        self.reqs.truncate(saved.2);
        self.closures.truncate(saved.3);
        self.helper_protos.truncate(saved.4);
        self.helper_bodies.truncate(saved.5);
        self.pending_unlocks.truncate(saved.6);
        self.moved = saved.7;
        self.pending_maps.truncate(saved.8);
        r
    }

    // among overloads of `name` (several impls of a generic trait), the one whose first parameter fits `arg`
    pub fn pick_overload(&self, name: &str, arg: Option<&Ty>) -> String {
        let Some(list) = self.g.overloads.get(name) else { return name.to_string() };
        let Some(a) = arg else { return name.to_string() };
        let (_, a) = self.deref_code("", a);
        for cand in list {
            if let Some(p) = self.g.funcs[cand].params.first() {
                let pt = subst(&p.1, &self.sub);
                if self.fits(&pt, &a) && !matches!(self.resolve(&pt), Ty::Param(_)) {
                    return cand.clone();
                }
            }
        }
        for cand in list {
            if let Some(p) = self.g.funcs[cand].params.first() {
                let (_, pt) = self.deref_code("", &p.1);
                if self.fits(&pt, &a) {
                    return cand.clone();
                }
            }
        }
        name.to_string()
    }

    pub fn request(&mut self, name: &str, args: &[Ty]) -> String {
        if args.is_empty() {
            return fname(name);
        }
        // associated types that are decidable now are named by what they are (the instance list resolves them too)
        let args: Vec<Ty> = args.iter().map(|t| self.norm_ty(t)).collect();
        let args = &args[..];
        self.reqs.push((name.to_string(), args.to_vec()));
        inst_name(name, args)
    }

    // the function implementing method `m` for type `t`, with its type arguments (impl generics bound from `t`,
    // the method's own generics as fresh variables)
    // several impls define this method for the same type name (impl Foo for Option<i32> / Option<u32>):
    // keep the one whose impl target fits the receiver
    pub fn overload_by_self(&mut self, name: &str, gargs: Vec<Ty>, recv: &Ty) -> (String, Vec<Ty>) {
        let Some(list) = self.g.overloads.get(name).cloned() else { return (name.to_string(), gargs) };
        let fit: Vec<String> = list
            .iter()
            .filter(|c| {
                let Some(st) = self.g.funcs[*c].self_ty.clone() else { return false };
                let mut map = HashMap::new();
                match_ty(&st, recv, &mut map);
                let st = subst(&st, &map);
                !has_var(&st) && self.fits(&st, recv)
            })
            .cloned()
            .collect();
        if fit.len() != 1 || fit[0] == name {
            return (name.to_string(), gargs);
        }
        let f = &self.g.funcs[&fit[0]];
        let mut map = HashMap::new();
        if let Some(st) = &f.self_ty {
            match_ty(st, recv, &mut map);
        }
        let g2: Vec<Ty> = f.generics.clone().iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
        (fit[0].clone(), g2)
    }

    pub fn resolve_method(&mut self, t: &Ty, m: &str) -> R<Option<(String, Vec<Ty>)>> {
        // an integer literal of undecided type: pick the integer type that has this method (i32 when several do)
        let mut inner = self.resolve(t);
        while let Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) = inner.clone() {
            inner = self.resolve(&i);
        }
        if let Ty::Int(n) = &inner {
            if n.starts_with('?') && !self.g.funcs.contains_key(&format!("i32::{}", m)) {
                const INTS: &[&str] = &["i32", "isize", "usize", "i64", "u64", "u32", "u8", "i8", "u16", "i16"];
                if let Some(k) = INTS.iter().find(|k| self.g.funcs.contains_key(&format!("{}::{}", k, m))) {
                    self.unify(&Ty::Int(k), &inner, "method receiver")?;
                }
            }
        }
        let raw_t = self.resolve(t);
        let t = self.deep(t);
        let key = crate::syntax::type_key(&t);
        // an impl on one instance of a built-in shape (`impl AsRef<BStr> for [u8]`) is not a method of the others
        // (`&[u32]`): the built-in method serves those
        let own_fits = |me: &mut Self, nm: &str| -> bool {
            if std::env::var_os("FLINT_NO_OWNFITS").is_some() { return true; }
            // only where the built-in slice method of that name can serve instead
            if !matches!(m, "as_ref" | "as_mut" | "as_ptr" | "as_mut_ptr" | "len" | "is_empty" | "iter" | "get" | "first" | "last" | "to_vec" | "contains" | "starts_with" | "ends_with" | "split_at" | "chunks" | "borrow" | "borrow_mut" | "to_owned") {
                return true;
            }
            let Some(st) = me.g.funcs.get(nm).and_then(|f| f.self_ty.clone()) else { return true };
            let st = match st { Ty::Ref(i, _) => *i, s => s };
            let mut inner_t = t.clone();
            while let Ty::Ref(i, _) = inner_t.clone() { inner_t = *i; }
            if crate::syntax::has_param(&st) {
                return true;
            }
            // only the element type decides (autoderef takes a Vec or an array to the slice impl)
            let elem = |x: &Ty| match x { Ty::Slice(e) | Ty::Vec(e) | Ty::Array(e, _) => Some((**e).clone()), _ => None };
            match (elem(&st), elem(&me.resolve(&inner_t))) {
                // only a definite difference (u8 against u32) rules the impl out; an element still being inferred
                // (an integer literal's) may be the impl's
                (Some(a), Some(b)) => {
                    let (a, b) = (me.deep(&a), me.deep(&b));
                    has_var(&b) || matches!(b, Ty::Int(k) if k.starts_with('?')) || me.fits(&a, &b)
                }
                _ => true,
            }
        };
        let name = if self.g.funcs.contains_key(&format!("{}::{}", key, m)) && own_fits(self, &format!("{}::{}", key, m)) {
            format!("{}::{}", key, m)
        } else if matches!(&t, Ty::Boxed(i) if !matches!(**i, Ty::Dyn(_))) && self.g.funcs.contains_key(&format!("Box___any::{}", m)) {
            // `impl<A> Tr for Box<A>`
            format!("Box___any::{}", m)
        } else if !matches!(t, Ty::Var(_)) && self.g.funcs.contains_key(&format!("__any::{}", m)) && {
            // a built-in receiver (`&str`.replace) takes a blanket impl's method only when it meets the blanket's
            // user-trait bounds; otherwise the built-in method serves
            let mut inner_t = t.clone();
            while let Ty::Ref(i, _) = inner_t.clone() { inner_t = *i; }
            let builtin = matches!(inner_t, Ty::Str | Ty::String | Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Vec(_) | Ty::Slice(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..));
            let str_builtin = matches!(inner_t, Ty::Str | Ty::String) && matches!(m, "replace" | "replacen" | "split" | "trim" | "contains" | "starts_with" | "ends_with" | "find" | "len" | "is_empty" | "to_string" | "to_owned" | "chars" | "bytes" | "lines" | "parse" | "as_bytes" | "to_lowercase" | "to_uppercase" | "repeat");
            !builtin || !str_builtin || {
                let bn = format!("__any::{}", m);
                let k = crate::syntax::type_key(&inner_t);
                let bs: Vec<String> = self.g.bounds.get(&bn).map(|v| v.iter().filter(|(_, tr)| self.g.traits.contains(tr)).map(|(_, tr)| tr.clone()).collect()).unwrap_or_default();
                !bs.is_empty() && bs.iter().all(|tr| self.implements(&k, tr, 0))
            }
        } {
            format!("__any::{}", m)
        } else {
            return Ok(None);
        };
        // an inherent method and a trait method on a reference type (`impl Tr for &&Foo`): autoderef reaches the
        // receiver's own type first
        let name = {
            let depth = |t: &Ty| {
                let mut d = 0;
                let mut t = t.clone();
                while let Ty::Ref(i, _) = t {
                    d += 1;
                    t = *i;
                }
                d
            };
            let tr = format!("{}__trait", name);
            match (self.g.funcs.get(&tr).and_then(|f| f.self_ty.clone()), self.g.funcs[&name].self_ty.clone()) {
                (Some(ts), Some(is)) if depth(&ts) > 0 && depth(&ts) == depth(&self.deep(&raw_t)) && depth(&is) != depth(&ts) => tr,
                _ => name,
            }
        };
        // an impl whose where-clause the receiver does not meet (`impl<T> Down for W<T> where T: Foo` on W<i32>)
        // does not apply: a blanket impl's method does
        let blanket = format!("__any::{}", m);
        let name = if !name.starts_with("__any::") && self.g.funcs.contains_key(&blanket) && {
            let f = &self.g.funcs[&name];
            let mut pm: HashMap<String, Ty> = HashMap::new();
            if let Some(st) = &f.self_ty {
                let st = match st { Ty::Ref(i, _) => (**i).clone(), s => s.clone() };
                match_ty(&st, &t, &mut pm);
            }
            self.g.bounds.get(&name).map_or(false, |bs| bs.iter().any(|(p, tr)| {
                self.g.traits.contains(tr) && pm.get(p).map_or(false, |pt| {
                    let pt = self.deep(pt);
                    !has_var(&pt) && !matches!(pt, Ty::Int(k) if k.starts_with('?')) && !matches!(pt, Ty::Param(_)) && !self.implements(&crate::syntax::type_key(&pt), tr, 0)
                })
            }))
        } { blanket } else { name };
        let f = &self.g.funcs[&name];
        let mut map: HashMap<String, Ty> = HashMap::new();
        if let Some(st) = &f.self_ty {
            let st = match st {
                Ty::Ref(i, _) => (**i).clone(),
                s => s.clone(),
            };
            // bind from the undecided type, so integer literals can still take a type from trait bounds
            let raw_t = match raw_t {
                Ty::Ref(i, _) if !matches!(st, Ty::Ref(..)) => self.resolve(&i),
                r => r,
            };
            match_ty(&st, &raw_t, &mut map);
            if map.is_empty() {
                match_ty(&st, &t, &mut map);
            }
        }
        let args: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
        Ok(Some((name, args)))
    }

    // an integer literal passed for a generic parameter bounded by user traits takes the integer type implementing them
    pub fn default_by_bounds(&mut self, name: &str, gargs: &[Ty]) -> R<()> {
        let g = self.g;
        let (Some(f), Some(bs)) = (g.funcs.get(name), g.bounds.get(name)) else { return Ok(()) };
        for (gn, a) in f.generics.iter().zip(gargs) {
            let mut inner = self.resolve(a);
            while let Ty::Vec(i) | Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Weak(i) | Ty::Opt(i) | Ty::Array(i, _) = inner.clone() {
                inner = self.resolve(&i);
            }
            if !matches!(&inner, Ty::Int(n) if n.starts_with('?')) {
                // a compound type with literals still open (`(1, 2)` for `T: Trait`): the one impl that fits decides
                let d = format!("{:?}", self.deep_open(a));
                if d.contains("(\"?") {
                    for tr in bs.iter().filter(|(p, t)| p == gn && g.traits.contains(t)).map(|(_, t)| t.clone()).collect::<Vec<_>>() {
                        self.settle_by_trait(a, &tr, 0);
                    }
                }
                continue;
            }
            let trs: Vec<&String> = bs.iter().filter(|(p, t)| p == gn && g.traits.contains(t)).map(|(_, t)| t).collect();
            if trs.is_empty() {
                continue;
            }
            const INTS: &[&str] = &["i32", "isize", "usize", "i64", "u64", "u32", "u8", "i8", "u16", "i16"];
            if let Some(k) = INTS.iter().find(|k| trs.iter().all(|t| self.implements(k, t, 0))) {
                self.unify(&Ty::Int(k), &inner, "trait bound")?;
            }
        }
        Ok(())
    }

    // a type with literals still open that must implement `tr`: the one impl that fits decides it, and that
    // impl's own bounds decide its parameters in turn (`F<F<{integer}>>: Ser` with `impl<A: Ser> Ser for F<A>`)
    fn settle_by_trait(&mut self, a: &Ty, tr: &str, depth: usize) {
        let g = self.g;
        if depth > 6 {
            return;
        }
        let at = self.resolve(a);
        if let Ty::Int(n) = &at {
            if n.starts_with('?') {
                const INTS: &[&str] = &["i32", "isize", "usize", "i64", "u64", "u32", "u8", "i8", "u16", "i16"];
                if let Some(k) = INTS.iter().find(|k| self.implements(k, tr, 0)) {
                    let _ = self.unify(&Ty::Int(k), a, "trait bound");
                }
            }
            return;
        }
        if !format!("{:?}", self.deep_open(a)).contains("(\"?") {
            return;
        }
        let mut fit = Vec::new();
        for (k, (itr, target, ig, _)) in g.trait_impls.iter().enumerate() {
            if itr != tr || matches!(target, Ty::Param(_)) {
                continue;
            }
            let fresh: HashMap<String, Ty> = ig.iter().map(|x| (x.clone(), self.new_var())).collect();
            let t = subst(target, &fresh);
            if self.fits(&t, a) {
                fit.push((t, fresh, k));
            }
        }
        if fit.len() == 1 {
            let (t, fresh, k) = fit.remove(0);
            let _ = self.unify(&t, a, "trait bound");
            for (p, btr) in g.trait_impl_bounds.get(k).cloned().unwrap_or_default() {
                if let Some(pt) = fresh.get(&p) {
                    if g.traits.contains(&btr) {
                        self.settle_by_trait(pt, &btr, depth + 1);
                    }
                }
            }
        }
    }

    // does a type implement Clone? (user types: derived or implemented; containers: when their contents do)
    fn is_clone_ty(&self, t: &Ty) -> bool {
        match t {
            Ty::Named(n) | Ty::App(n, _) if self.g.structs.contains_key(n) || self.g.enums.contains_key(n) => {
                if !(crate::syntax::CLONE_DERIVES.lock().unwrap().contains(n) || self.g.impls.contains(&(n.clone(), "Clone".to_string())) || self.g.structs.get(n).map_or(false, |d| d.copy) || self.g.enums.get(n).map_or(false, |d| d.copy)) {
                    // only types the program declares are judged; std ones flint models as structs are Clone
                    return matches!(n.as_str(), "Range" | "RangeInclusive" | "RangeFrom" | "RangeTo" | "RangeToInclusive" | "PhantomData" | "BoxError" | "Ordering" | "FlIter");
                }
                true
            }
            Ty::Opt(i) | Ty::Vec(i) | Ty::Boxed(i) | Ty::Array(i, _) => self.is_clone_ty(i),
            Ty::Res(a, b) => self.is_clone_ty(a) && self.is_clone_ty(b),
            Ty::Tuple(ts) => ts.iter().all(|x| self.is_clone_ty(x)),
            _ => true,
        }
    }

    // `P: Tr<A..>` with P or A still open: the one impl of Tr that fits decides them
    fn infer_by_bound_args(&mut self, name: &str, map: &HashMap<String, Ty>) {
        let Some(bas) = crate::syntax::BOUND_ARGS.lock().unwrap().get(name).cloned() else { return };
        for (pn, tr, args) in bas {
            let Some(pt) = map.get(&pn) else { continue };
            let want: Vec<Ty> = args.iter().map(|a| self.norm_ty(&subst(a, map))).collect();
            let open = |t: &Ty| {
                let d = format!("{:?}", t);
                d.contains("Var(") || d.contains("(\"?")
            };
            if !open(&self.deep_open(pt)) && !want.iter().any(|a| open(&self.deep_open(a))) {
                continue;
            }
            let mut fit: Vec<(Ty, Vec<Ty>)> = Vec::new();
            for (itr, target, ig, itargs) in &self.g.trait_impls {
                if itr != &tr || itargs.len() != want.len() {
                    continue;
                }
                let fresh: HashMap<String, Ty> = ig.iter().map(|g| (g.clone(), self.new_var())).collect();
                let t = subst(target, &fresh);
                let a: Vec<Ty> = itargs.iter().map(|x| subst(x, &fresh)).collect();
                if self.fits(&t, pt) && a.iter().zip(&want).all(|(x, y)| self.fits(x, y)) {
                    fit.push((t, a));
                }
            }
            if fit.len() == 1 {
                let (t, a) = fit.remove(0);
                let _ = self.unify(&t, pt, "trait bound");
                for (x, y) in a.iter().zip(&want) {
                    let _ = self.unify(x, y, "trait bound");
                }
            }
        }
    }

    // does the type named `key` implement trait `tr`: directly, or through a blanket impl whose bounds it meets?
    pub fn implements(&self, key: &str, tr: &str, depth: usize) -> bool {
        if self.g.impls.contains(&(key.to_string(), tr.to_string())) {
            return true;
        }
        // a blanket impl covers the type when it meets the blanket's bounds; `impl<T> Tr for T` (no user-trait
        // bounds) covers every type (crossbeam's `impl<T> Pointable for T`)
        depth < 4 && self.g.blanket.iter().any(|(t, bs)| t == tr && bs.iter().all(|b| !self.g.traits.contains(b) || self.implements(key, b, depth + 1)))
    }

    // may a blanket impl (`impl<T: Bound> Tr for T`) supply method `m` for the user type `key`?
    // only when the type has no method of that name and implements every user trait the impl's parameter is bounded by
    fn blanket_ok(&self, key: &str, m: &str) -> bool {
        if key == "FlIter" {
            return true;
        }
        let name = format!("__any::{}", m);
        let Some(f) = self.g.funcs.get(&name) else { return false };
        let Some(Ty::Param(p)) = f.self_ty.as_ref().map(|t| match t { Ty::Ref(i, _) => (**i).clone(), t => t.clone() }) else { return false };
        let bs: Vec<&String> = self.g.bounds.get(&name).map(|v| v.iter().filter(|(q, t)| *q == p && self.g.traits.contains(t)).map(|(_, t)| t).collect()).unwrap_or_default();
        !bs.is_empty() && bs.iter().all(|t| self.g.impls.contains(&(key.to_string(), (*t).clone())))
    }

    // call a user function (or method, with `recv` already evaluated) with these type arguments
    fn call_fn(&mut self, name: &str, gargs: Vec<Ty>, recv: Option<(String, Ty, bool)>, args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let g = self.g;
        let f = g.funcs.get(name).ok_or_else(|| format!("unknown function `{}`", name))?;
        let map: HashMap<String, Ty> = f.generics.iter().cloned().zip(gargs.iter().cloned()).collect();
        let params: Vec<Ty> = f.params.iter().map(|(_, t)| self.norm_ty(&subst(t, &map))).collect();
        let ret = self.norm_ty(&subst(&f.ret, &map));
        if let Some(e) = expect {
            if has_var(&ret) || ret.clone() == self.resolve(e) {
                let _ = self.unify(&ret, e, "result");
            }
        }
        let mut cs = Vec::new();
        // a temporary receiver borrowed by the method with a destructor: it dies right after the call
        let mut temp_drop: Option<(String, String)> = None;
        match (recv, f.self_kind) {
            (Some((rc, rt, lv)), Some(sk)) => {
                let owner = subst(f.self_ty.as_ref().unwrap(), &map);
                let drt = self.deep(&rt);
                if !lv && sk != SelfKind::Value && !has_var(&drt) && !matches!(drt, Ty::Ref(..)) && crate::emit::needs_drop_glue(self.g, &drt, 0) {
                    let tmp = self.fresh("rtmp");
                    let glue = self.drop_glue(&tmp, &drt)?;
                    if let Some(v) = self.defer_temps.as_mut() {
                        // a block's tail expression: the temporary lives until after the block's locals drop
                        v.push((format!("{} {}; uint8_t {}_f = 0;", cty(&drt), tmp, tmp), format!("if ({}_f) {{ {}}} ", tmp, glue)));
                        temp_drop = Some((format!("{0} = {1}; {0}_f = 1; ", tmp, rc), String::new()));
                    } else {
                        temp_drop = Some((format!("{} {} = {}; ", cty(&drt), tmp, rc), glue));
                    }
                    cs.push(self.adapt_receiver(tmp, rt, true, sk, &owner).map_err(|e| if e.contains("method receiver") { format!("{} (calling {})", e, name) } else { e })?);
                } else {
                    let rcode = self.adapt_receiver(rc, rt, lv, sk, &owner).map_err(|e| if e.contains("method receiver") { format!("{} (calling {})", e, name) } else { e })?;
                    // a unit `self` by value is a byte in C
                    let rcode = if sk == SelfKind::Value { self.slot(rcode, &owner) } else { rcode };
                    cs.push(rcode);
                }
            }
            (Some(_), None) => return Err(format!("{} is an associated function, call it as {}(..)", name, name)),
            (None, Some(_)) => return Err(format!("{} is a method", name)),
            (None, None) => {}
        }
        if args.len() != params.len() {
            return Err(format!("{} takes {} arguments, given {}", name, params.len(), args.len()));
        }
        for (k, (a, p)) in args.iter().zip(&params).enumerate() {
            // a closure for a parameter bounded by `F: Fn(A) -> R`: type its body against the bound first
            let bound = match &f.params[k].1 {
                Ty::Param(pn) => f.fn_bounds.iter().find(|b| &b.0 == pn).map(|b| self.norm_ty(&subst(&b.1, &map))),
                _ => None,
            };
            // the arguments so far may already decide this one through a `P: Tr<A>` bound (`test(1i16, Default::default())`)
            if k > 0 && matches!(self.resolve(p), Ty::Var(_)) {
                self.infer_by_bound_args(name, &map);
            }
            // `F: FnOnce(..)`: the callee calls it through FnOnce::call_once (a closure written right here is
            // inferred to be an FnOnce closure itself, so that is its plain call)
            let once = !matches!(a, Expr::Closure(..)) && match &f.params[k].1 {
                Ty::Param(pn) => self.g.bounds.get(name).map_or(false, |bs| bs.iter().any(|(q, t)| q == pn && t == "FnOnce")),
                _ => false,
            };
            let typed = bound.clone().and_then(|bt| self.closure_against_bound(a, &bt, once));
            let a = typed.as_ref().unwrap_or(a);
            // a float literal for a parameter bounded by user traits takes the float type implementing them
            if let (Expr::Float(lit), Ty::Param(pn), Ty::Var(_)) = (a, &f.params[k].1, self.resolve(p)) {
                if !lit.ends_with("f32") && !lit.ends_with("f64") {
                    let trs: Vec<String> = self.g.bounds.get(name).map(|bs| bs.iter().filter(|(q, t)| q == pn && self.g.traits.contains(t)).map(|(_, t)| t.clone()).collect()).unwrap_or_default();
                    let has = |k: &str| !trs.is_empty() && trs.iter().all(|t| self.g.impls.contains(&(k.to_string(), t.clone())));
                    if has("f32") && !has("f64") {
                        self.unify(&Ty::Float("f32"), p, "trait bound")?;
                    }
                }
            }
            let (c, ct) = self.expr_coerce(a, p)?;
            if let (Some(Ty::FnPtr(_, br, _) | Ty::FnBox(_, br, _)), Ty::Closure(id)) = (bound.as_ref().map(|b| self.resolve(b)), self.resolve(&ct)) {
                if id >= GLOBAL_CLOSURE {
                    if once {
                        self.g.closure_defs.borrow_mut()[id - GLOBAL_CLOSURE].once = true;
                    }
                    let rt = self.deep(&br);
                    if !has_var(&rt) {
                        self.g.closure_defs.borrow_mut()[id - GLOBAL_CLOSURE].ret = Some(rt);
                    } else {
                        self.pending_clo_rets.push((id - GLOBAL_CLOSURE, *br));
                    }
                }
            }
            // an iterator for an `Iterator<Item = X>`-bounded parameter: the bound settles its item type
            if let Some(Ty::App(bn, ba)) = bound.as_ref().map(|b| self.resolve(b)) {
                if bn == "FlIter" {
                    if let Ty::App(an, aa) = self.resolve(&ct) {
                        if an == "FlIter" {
                            let _ = self.unify(&ba[0], &aa[0], "iterator item");
                        }
                    }
                }
            }
            // a function value for an Fn-bounded parameter: the bound settles its signature
            if let (Some(Ty::FnPtr(bp, br, _) | Ty::FnBox(bp, br, _)), Ty::FnPtr(..)) = (bound.as_ref().map(|b| self.resolve(b)), self.resolve(&ct)) {
                let _ = self.unify(&Ty::FnPtr(bp, br, 0), &ct, "function argument");
            }
            self.consume(a, &ct);
            cs.push(self.slot(c, p));
        }
        // `P: Trait<Name = T>`: once P is known, T is P's associated type
        for (pn, an, bt) in &f.assoc_bounds {
            let Some(pt) = map.get(pn) else { continue };
            if let Some(at) = self.assoc_of(pt, an) {
                let want = self.norm_ty(&subst(bt, &map));
                let _ = self.unify(&want, &at, "associated type bound");
            } else if has_var(&self.deep(pt)) {
                // P is only partly known: the bound relates its unknowns through the impls' own associated types,
                // and the impls P's parts rely on carry bounds of their own
                let want = self.norm_ty(&subst(bt, &map));
                let _ = self.unify(&want, &Ty::Assoc(Box::new(pt.clone()), an.clone()), "associated type bound");
                let parts: Vec<Ty> = f.generics.iter().filter_map(|g| map.get(g).cloned()).collect();
                for v in parts {
                    self.nested_assoc_bounds(&v, 0);
                }
            }
        }
        // return-position `impl Trait`: the type the callee's body returns
        let rpit: Vec<usize> = f.generics.iter().enumerate().filter(|(i, gn)| gn.starts_with("__impl") && matches!(gargs.get(*i).map(|t| self.resolve(t)), Some(Ty::Var(_))) && !f.params.iter().any(|(_, pt)| mentions_param(pt, gn))).map(|(i, _)| i).collect();
        if !rpit.is_empty() {
            let probe_args: Vec<Ty> = gargs.iter().enumerate().map(|(i, t)| if rpit.contains(&i) { Ty::Var(u32::MAX) } else { self.deep(t) }).collect();
            if !probe_args.iter().enumerate().any(|(i, t)| !rpit.contains(&i) && has_var(t)) {
                if let Some(rt) = crate::emit::rpit_type(f, self.g, &probe_args) {
                    // the body's type is the whole return type: match it against the declared shape
                    let mut found: HashMap<String, Ty> = HashMap::new();
                    let pat = subst(&f.ret, &f.generics.iter().enumerate().map(|(i, gn)| (gn.clone(), if rpit.contains(&i) { Ty::Param(gn.clone()) } else { probe_args[i].clone() })).collect());
                    match_ty(&pat, &rt, &mut found);
                    for &i in &rpit {
                        if let Some(t) = found.get(&f.generics[i]) {
                            let _ = self.unify(&gargs[i], t, "impl Trait result");
                        }
                    }
                }
            }
        }
        self.infer_by_bound_args(name, &map);
        self.default_by_bounds(name, &gargs)?;
        let cname = self.request(name, &gargs);
        let ret = self.norm_ty(&ret);
        let ret = self.concrete_dyns(&ret, &map);
        if let Some((pre, glue)) = temp_drop {
            let call = format!("{}({})", cname, cs.join(", "));
            return Ok((if matches!(self.resolve(&ret), Ty::Unit | Ty::Never) {
                format!("({{ {}{}; {}}})", pre, call, glue)
            } else {
                format!("({{ {}{} __mr = {}; {}__mr; }})", pre, cty(&ret), call, glue)
            }, ret));
        }
        Ok((format!("{}({})", cname, cs.join(", ")), ret))
    }

    // the `P: Trait<Name = T>` bounds of the trait impl for `t`, applied to its type arguments, and so on inwards
    fn nested_assoc_bounds(&mut self, t: &Ty, depth: usize) {
        let t = self.deep(t);
        if depth > 32 || !matches!(t, Ty::App(..)) || !has_var(&t) {
            return;
        }
        let key = type_key(&t);
        let g = self.g;
        let Some(f) = g.funcs.values().filter(|f| f.owner.as_deref() == Some(key.as_str()) && f.trait_name.is_some() && !f.assoc_bounds.is_empty() && f.self_ty.is_some()).min_by(|a, b| a.name.cmp(&b.name)) else { return };
        let mut map: HashMap<String, Ty> = HashMap::new();
        match_ty(f.self_ty.as_ref().unwrap(), &t, &mut map);
        for (pn, an, bt) in &f.assoc_bounds {
            let Some(pt) = map.get(pn) else { continue };
            let want = subst(bt, &map);
            let _ = self.unify(&want, &Ty::Assoc(Box::new(pt.clone()), an.clone()), "associated type bound");
        }
        let parts: Vec<Ty> = map.values().cloned().collect();
        for v in parts {
            self.nested_assoc_bounds(&v, depth + 1);
        }
    }

    // a C place: a local, a static, or something reached through a deref or index, not a unit struct's
    // value written by its name (`A`), which is a temporary
    pub fn is_place(&self, e: &Expr) -> bool {
        if !is_lvalue(e) {
            return false;
        }
        let mut root = e;
        while let Expr::Field(b, _) = root {
            root = b;
        }
        match root {
            // (a static named by its module path too: `syntax::EDITION`)
            Expr::Var(n) => self.lookup(n).is_some() || self.g.statics.contains_key(n) || self.g.statics.contains_key(&self.norm(n)) || (n.contains("::") && self.lookup(n.split("::").next().unwrap_or("")).is_none() && self.g.statics.contains_key(n.rsplit("::").next().unwrap_or(""))),
            _ => true,
        }
    }

    fn adapt_receiver(&mut self, mut c: String, t: Ty, lv: bool, sk: SelfKind, owner: &Ty) -> R<String> {
        if std::mem::take(&mut self.recv_exact) {
            let want = match sk {
                SelfKind::Value => owner.clone(),
                SelfKind::Ref => Ty::Ref(Box::new(owner.clone()), false),
                SelfKind::RefMut => Ty::Ref(Box::new(owner.clone()), true),
            };
            self.unify(&want, &t, "method receiver")?;
            return Ok(c);
        }
        // a receiver declared through shared pointers around a box, given exactly that: passed as it is (or its address)
        if let (Ty::Rc(_), Ty::Rc(_)) = (self.raw(owner), self.raw(&t)) {
            if crate::syntax::type_key(&self.deep(owner)).starts_with("Box_") && self.fits(owner, &t) {
                self.unify(owner, &t, "method receiver")?;
                let rt = self.raw(&t);
                self.use_ty(&rt);
                return Ok(if sk == SelfKind::Value { c } else if lv && !addr_expr(&c) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&rt), c) });
            }
        }
        let mut t = self.resolve(&t);
        // `&self` of an impl for a reference type (`impl Tr for &u32`) called on that reference: its address
        if let (Ty::Ref(oi, _), SelfKind::Ref | SelfKind::RefMut, Ty::Ref(ti, _)) = (self.resolve(owner), sk, &t) {
            if !matches!(self.resolve(&oi), Ty::Ref(..) | Ty::Dyn(_)) && !matches!(self.resolve(ti), Ty::Ref(..)) && self.fits(&oi, ti) {
                self.unify(&oi, ti, "method receiver")?;
                return Ok(if lv && !addr_expr(&c) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) });
            }
        }
        // an impl for [T] called on an array or Vec: pass a slice of it
        if let (Ty::Slice(oe), SelfKind::Ref | SelfKind::RefMut) = (self.resolve(owner), sk) {
            let (dc, dt) = self.deref_code(&c, &t);
            let st = Ty::Ref(Box::new(Ty::Slice(oe.clone())), sk == SelfKind::RefMut);
            match self.resolve(&dt) {
                Ty::Array(e, n) => {
                    self.unify(&oe, &e, "method receiver")?;
                    self.use_ty(&st);
                    return Ok(format!("(({}){{ ({}).a, {} }})", cty(&st), dc, n));
                }
                Ty::Vec(e) => {
                    self.unify(&oe, &e, "method receiver")?;
                    self.use_ty(&st);
                    return Ok(format!("({{ __typeof__({0}) __sv = {0}; ({1}){{ __sv.p, __sv.len }}; }})", dc, cty(&st)));
                }
                _ => {}
            }
        }
        let box_owner = matches!(self.resolve(owner), Ty::Boxed(_));
        if sk == SelfKind::Value {
            // impls for reference types (`impl Tr for &[T]` / `for &S`) take the reference itself as self
            if let Ty::Ref(oi, _) = self.resolve(owner) {
                let mut c2 = c.clone();
                let mut t2 = t.clone();
                loop {
                    if let Ty::Ref(..) = t2 {
                        if self.fits(owner, &t2) {
                            self.unify(owner, &t2, "method receiver")?;
                            return Ok(c2);
                        }
                    }
                    if self.fits(&oi, &t2) && !matches!(self.resolve(&oi), Ty::Ref(..)) {
                        self.unify(&oi, &t2, "method receiver")?;
                        return Ok(if lv && c2 == c && !addr_expr(&c2) { format!("(&{})", c2) } else if c2 != c { c2.strip_prefix("(*").and_then(|x| x.strip_suffix(')')).map(|x| x.to_string()).unwrap_or_else(|| format!("(&{})", c2)) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t2), c2) });
                    }
                    match t2.clone() {
                        Ty::Ref(i, _) if !matches!(self.resolve(&i), Ty::Slice(_)) => {
                            c2 = format!("(*{})", c2);
                            t2 = self.resolve(&i);
                        }
                        // a Box or Rc auto-derefs to what it holds (`impl Tr for &isize` called on a Box<isize> or Rc<isize>)
                        Ty::Boxed(i) | Ty::Rc(i) if !matches!(self.resolve(&i), Ty::Slice(_) | Ty::Dyn(_)) => {
                            c2 = format!("(*{})", c2);
                            t2 = self.resolve(&i);
                        }
                        Ty::Vec(e) => {
                            // Vec<T> auto-refs to &[T]
                            let st = Ty::Ref(Box::new(Ty::Slice(e.clone())), false);
                            if self.fits(owner, &st) {
                                self.unify(owner, &st, "method receiver")?;
                                let vt = Ty::Vec(e);
                                self.use_ty(&st);
                                self.use_ty(&vt);
                                return Ok(format!("({{ {}* __v = &{}; ({}){{ __v->p, __v->len }}; }})", cty(&vt), c2, cty(&st)));
                            }
                            break;
                        }
                        _ => break,
                    }
                }
            }
        }
        loop {
            if box_owner && matches!(t, Ty::Boxed(_)) {
                break;
            }
            match t.clone() {
                Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) if matches!(self.resolve(&i), Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_)) || sk == SelfKind::Value => {
                    // an unsized struct's pointer is its value representation
                    if !crate::emit::unsized_app(&self.deep(&i)) {
                        c = format!("(*{})", c);
                    }
                    t = self.resolve(&i);
                }
                Ty::Boxed(i) | Ty::Rc(i) => t = Ty::Ref(i, true),
                _ => break,
            }
        }
        match (&t, sk) {
            (Ty::Ref(i, _), SelfKind::Ref | SelfKind::RefMut) => {
                self.unify(owner, i, "method receiver")?;
                Ok(c)
            }
            (_, SelfKind::Value) => {
                self.unify(owner, &t, "method receiver")?;
                Ok(c)
            }
            _ => {
                self.unify(owner, &t, "method receiver")?;
                if matches!(self.resolve(&t), Ty::Unit | Ty::Never) {
                    return Ok(format!("({{ {}; (void*)&fl_unit; }})", c));
                }
                Ok(if lv && !addr_expr(&c) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) })
            }
        }
    }

    // a call that trait dispatch resolved to a type's function (`NumCast::from(1)` in T = isize -> isize::from)
    pub fn call_via_trait(&mut self, name: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        VIA_TRAIT.with(|c| c.set(true));
        self.call(name, targs, args, expect)
    }

    pub fn call(&mut self, name: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let via_trait = VIA_TRAIT.with(|c| c.replace(false));
        if self.lookup(name).is_none() {
            if let Some(base) = unhygiene(name) {
                return self.call(base, targs, args, expect);
            }
        }
        if !targs.is_empty() && self.lookup(name).is_none() {
            // Some::<T>(x) / E::V::<T>(x): the type arguments fix the enum type
            if let Some(h) = self.turbofish_hint(name, targs) {
                let (c, t) = self.call(name, &[], args, Some(&h))?;
                self.unify(&h, &t, "value")?;
                return Ok((c, t));
            }
        }
        let targs: Vec<Ty> = targs.iter().map(|t| self.src_ty(t)).collect();
        let normed = if self.lookup(name).is_some() { name.to_string() } else { self.norm(name) };
        let name = normed.as_str();
        // a function pointer or closure value in a variable
        if let Some((vt, code)) = self.lookup(name) {
            let (code, vt) = self.deref_code(&code, &vt);
            if let Ty::FnPtr(..) | Ty::FnBox(..) = self.resolve(&vt) {
                return self.call_value(&code, &vt, args);
            }
        }
        // ... or in a static
        if self.lookup(name).is_none() && !self.g.funcs.contains_key(name) {
            if let Some(st) = self.g.statics.get(name).cloned() {
                if let Ty::FnPtr(..) | Ty::FnBox(..) = st {
                    return self.call_value(&format!("g_{}", name.replace("::", "__")), &st, args);
                }
            }
        }
        // a closure behind references (&F, &mut F): call through them
        let looked = self.lookup(name).map(|(t, c)| {
            if matches!(self.resolve(&t), Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_)) {
                let (c2, t2) = self.deref_code(&c, &t);
                if matches!(self.resolve(&t2), Ty::Closure(_)) {
                    return (self.resolve(&t2), c2);
                }
            }
            (t, c)
        });
        // a function pointer in a const (`Self::ID(x)`)
        if self.lookup(name).is_none() && !self.g.funcs.contains_key(name) {
            let is_fn_const = self.g.inline_consts.get(name).map(|c| matches!(c.0, Ty::FnPtr(..) | Ty::FnBox(..))).unwrap_or(false) || matches!(self.g.consts.get(name), Some(Ty::FnPtr(..) | Ty::FnBox(..)));
            if is_fn_const {
                let (c, t) = self.var(name, None)?;
                let t = self.resolve(&t);
                self.use_ty(&t);
                let tmp = self.fresh("cf");
                let (r, rt) = self.call_value(&tmp, &t, args)?;
                return Ok((format!("({{ {} {} = {}; {}; }})", cty(&self.resolve(&t)), tmp, c, r), rt));
            }
        }
        // a function pointer or boxed closure in a static
        if self.lookup(name).is_none() {
            if let Some(st) = self.g.statics.get(name).cloned() {
                if let Ty::FnPtr(..) | Ty::FnBox(..) = self.resolve(&st) {
                    return self.call_value(&format!("g_{}", name.replace("::", "__")), &st, args);
                }
            }
        }
        // a closure handed to us by a caller (we are a generic instance for it)
        if let Some((Ty::Closure(id), env)) = looked.clone() {
            if id >= GLOBAL_CLOSURE {
                let mut vals = Vec::new();
                for a in args {
                    let v = self.expr(a, None)?;
                    self.consume(a, &v.1);
                    vals.push(v);
                }
                self.closure_args_owned = true;
                return self.apply_global(id - GLOBAL_CLOSURE, &env, vals);
            }
        }
        // a closure in a local variable
        if let Some((Ty::Closure(id), _)) = looked {
            let mut vals = Vec::new();
            for a in args {
                let v = self.expr(a, None)?;
                self.consume(a, &v.1);
                vals.push(v);
            }
            self.closure_args_owned = true;
            return self.apply_closure(id, vals);
        }
        let ctor = match name {
            "Some" | "Option::Some" => Some(0),
            "Ok" | "Result::Ok" => Some(1),
            "Err" | "Result::Err" => Some(2),
            _ => None,
        };
        if let Some(kind) = ctor {
            if args.len() != 1 {
                return Err(format!("{} takes one argument", name));
            }
            let exp = expect.map(|t| self.resolve(t));
            return Ok(match kind {
                0 => {
                    let hint = match &exp {
                        Some(Ty::Opt(i)) => Some((**i).clone()),
                        _ => None,
                    };
                    let (c, t) = match &hint {
                        Some(h) => self.expr_coerce(&args[0], h)?,
                        None => self.expr(&args[0], None)?,
                    };
                    // `Some(&x)` where an Option<*const T> is wanted: the reference coerces to the raw pointer
                    let t = match (&hint, self.resolve(&t)) {
                        (Some(h), Ty::Ref(..)) if matches!(self.resolve(h), Ty::Ptr(..)) => h.clone(),
                        _ => t,
                    };
                    let ot = Ty::Opt(Box::new(t.clone()));
                    self.use_ty(&ot);
                    let v = self.slot(c, &t);
                    (opt_some(&cty(&ot), &v), ot)
                }
                _ => {
                    let (ok, err) = match exp {
                        Some(Ty::Res(ok, err)) => (*ok, *err),
                        _ => (self.new_var(), self.new_var()),
                    };
                    let (want, field, tag) = if kind == 1 { (ok.clone(), "ok", 0) } else { (err.clone(), "err", 1) };
                    let (c, t) = self.expr_coerce(&args[0], &want)?;
                    let rt = Ty::Res(Box::new(ok), Box::new(err));
                    self.use_ty(&rt);
                    let v = self.slot(c, &t);
                    (format!("(({}){{ .tag = {}, .u.{} = {} }})", cty(&rt), tag, field, v), rt)
                }
            });
        }
        if let Some((ety, k, fs)) = self.variant(name, expect) {
            if fs.len() != args.len() {
                return Err(format!("{} takes {} values, given {}", name, fs.len(), args.len()));
            }
            let vn = name.rsplit("::").next().unwrap();
            let mut parts = vec![crate::emit::enum_tag_init(self.g, &self.deep(&ety), &crate::emit::enum_tag(self.g, &self.deep(&ety), k), vn)];
            for ((f, ft), a) in fs.iter().zip(args) {
                let (c, _) = self.expr_coerce(a, ft)?;
                let c = self.slot(c, ft);
                parts.push(format!(".u.v_{}.m_{} = {}", vn, f, c));
            }
            self.use_ty(&ety);
            return Ok((format!("(({}){{ {} }})", cty(&ety), parts.join(", ")), ety));
        }
        if let Some(d) = self.g.structs.get(name) {
            if d.tuple {
                let ty = if d.generics.is_empty() {
                    Ty::Named(name.into())
                } else {
                    match expect.map(|t| self.resolve(t)) {
                        Some(t @ Ty::App(..)) if matches!(&t, Ty::App(m, _) if m == name) => t,
                        _ => Ty::App(name.into(), d.generics.iter().map(|_| self.new_var()).collect()),
                    }
                };
                let fs = struct_fields(self.g, &ty).unwrap().0;
                if fs.len() != args.len() {
                    return Err(format!("{} takes {} values, given {}", name, fs.len(), args.len()));
                }
                let mut parts = Vec::new();
                for ((f, ft), a) in fs.iter().zip(args) {
                    let (c, _) = self.expr_coerce(a, ft)?;
                    let c = self.slot(c, ft);
                    parts.push(format!(".m_{} = {}", f, c));
                }
                self.use_ty(&ty);
                return Ok((format!("(({}){{ {} }})", cty(&ty), parts.join(", ")), ty));
            }
        }
        if let Some(f) = self.g.externs.get(name).cloned() {
            // extern "C": call the C function directly
            let mut cs = Vec::new();
            let fixed: Vec<Ty> = f.params.iter().map(|p| p.1.clone()).filter(|t| *t != Ty::Never).collect();
            for (k, a) in args.iter().enumerate() {
                match fixed.get(k) {
                    Some(pt) => cs.push(self.expr_coerce(a, pt)?.0),
                    None => {
                        let (c, t) = self.expr(a, None)?;
                        let (c, t) = self.deref_code(&c, &t);
                        cs.push(if self.resolve(&t) == Ty::String { format!("({}).p", c) } else if self.resolve(&t) == Ty::Str { format!("fl_str_nul({})", c) } else { c });
                    }
                }
            }
            // a const generic immediate (`_mm_srli_si128::<4>(a)`) is the C intrinsic's last argument
            for t in &targs {
                if let Ty::Named(k) = t {
                    if let Some(v) = k.strip_prefix('#') {
                        cs.push(v.to_string());
                    }
                }
            }
            return Ok((format!("{}({})", f.name, cs.join(", ")), f.ret.clone()));
        }
        // `std::arch::x86_64::_mm_set1_epi8(..)`: the intrinsic the prelude declares
        if let Some(last) = name.rsplit("::").next().filter(|l| name.contains("arch::") && self.g.externs.contains_key(*l)) {
            return self.call(last, &targs, args, expect);
        }
        // is_x86_feature_detected!("avx2"): the CPU is asked at run time
        if let Some(feat) = name.split("__is_feature_detected::").nth(1).filter(|_| args.is_empty()) {
            let f = match feat {
                "sse4_1" => "sse4.1",
                "sse4_2" => "sse4.2",
                "pclmulqdq" => "pclmul",
                "bmi1" => "bmi",
                o => o,
            };
            return Ok((format!("((bool)__builtin_cpu_supports(\"{}\"))", f), Ty::Bool));
        }
        STD_FROM_OK.with(|c| c.set(!via_trait));
        let r = self.std_call(name, &targs, args, expect);
        STD_FROM_OK.with(|c| c.set(true));
        if let Some(r) = r? {
            return Ok(r);
        }
        // `T::f` where T is a generic parameter of this instance, or `Self::f`
        let mut name = name.to_string();
        let mut owner_args: Option<Vec<Ty>> = None;
        if let Some((tn, m)) = name.clone().rsplit_once("::") {
            // `V::Mask::f`: an associated type of a generic parameter, settled to the impl's type for this instance
            let assoc_owner = tn.split_once("::").and_then(|(p, a)| {
                let pt = self.sub.get(p).cloned()?;
                let pt = self.deep(&pt);
                if a.contains("::") { return None; }
                self.assoc_of(&pt, a).map(|t| self.deep(&t))
            });
            if let Some(t) = assoc_owner {
                let key = crate::syntax::type_key(&t);
                if let Ty::App(_, a) = &t {
                    owner_args = Some(a.clone());
                }
                name = format!("{}::{}", key, m);
            } else if let Some(t) = self.sub.get(tn).cloned() {
                match self.resolve(&t) {
                    Ty::Named(n) => name = format!("{}::{}", n, m),
                    Ty::App(n, a) => {
                        name = format!("{}::{}", n, m);
                        owner_args = Some(a);
                    }
                    other => name = format!("{}::{}", crate::syntax::type_key(&self.deep(&other)), m),
                }
                // `C::finalize(..)` with `C: IsElement<T>`: the bound trait's method, even when the type also has an
                // inherent one of the same name (crossbeam's Local::finalize)
                let tr_name = format!("{}__trait", name);
                if self.g.funcs.get(&name).map_or(false, |f| f.trait_name.is_none()) {
                    if let Some(tf) = self.g.funcs.get(&tr_name) {
                        let bound = self.g.bounds.get(&self.cur_fn).map_or(false, |bs| bs.iter().any(|(p, b)| p == tn && Some(b) == tf.trait_name.as_ref()));
                        if bound {
                            name = tr_name;
                        }
                    }
                }
            }
            // a trait method called through the trait: Shape::area(&c)
            if !self.g.funcs.contains_key(&name) && self.g.traits.contains(tn) && !args.is_empty() && !self.g.trait_sigs.get(tn).map_or(false, |sigs| sigs.iter().any(|f| f.name.rsplit("::").next() == Some(m) && f.self_kind.is_none())) {
                return self.method(&args[0], m, &[], &args[1..], expect);
            }
        }
        // `Self::splat(x)` / `S::<B>::splat(x)` where impl S<A> and impl S<B> both define splat: the impl is the
        // one for the owner's arguments (given, or this method's own impl when called from inside it)
        if let (Some(list), Some((owner, _))) = (self.g.overloads.get(&name).cloned(), name.rsplit_once("::")) {
            let inherent = list.iter().all(|c| self.g.funcs[c].trait_name.is_none() && self.g.funcs[c].self_ty.is_some());
            // `SmallIndex::try_from(index)` with TryFrom<u16> / <u32> / <usize> impls: the argument's type picks one
            if !inherent && !args.is_empty() && list.iter().all(|c| self.g.funcs[c].trait_name.is_some() && self.g.funcs[c].self_kind.is_none()) {
                if let Some(at) = self.peek_ty(&args[0]) {
                    let at = self.resolve(&at);
                    if !matches!(at, Ty::Var(_)) {
                        let picked = self.pick_overload(&name, Some(&at));
                        if picked != name {
                            return self.call(&picked, &targs, args, expect);
                        }
                    }
                }
            }
            if inherent {
                let mine = self.g.funcs.get(&self.cur_fn).and_then(|f| f.self_ty.clone()).map(|t| self.deep(&subst(&t, &self.sub)));
                // a turbofish that cannot be the method's own (none of the impls' methods take generics) is the type's
                let n_owner = self.g.structs.get(owner).map(|d| d.generics.len()).or_else(|| self.g.enums.get(owner).map(|d| d.generics.len())).unwrap_or(0);
                let fish = (!targs.is_empty() && targs.len() == n_owner && list.iter().all(|c| self.g.funcs[c].generics.is_empty())).then(|| Ty::App(owner.to_string(), targs.to_vec()));
                let want = owner_args.clone().map(|a| Ty::App(owner.to_string(), a)).or(fish).or_else(|| mine.filter(|t| crate::syntax::type_key(t) == owner));
                if let Some(w) = want {
                    let hit = list.iter().find(|c| {
                        let st = self.g.funcs[*c].self_ty.clone().unwrap();
                        let mut map = HashMap::new();
                        match_ty(&st, &w, &mut map);
                        let st = subst(&st, &map);
                        !has_var(&st) && self.fits(&st, &w)
                    });
                    if let Some(h) = hit {
                        name = h.clone();
                    }
                }
            }
        }
        if !self.g.funcs.contains_key(&name) && name.ends_with("::from") && args.len() == 1 && !self.g.traits.contains(name.trim_end_matches("::from")) {
            let owner = name.trim_end_matches("::from").to_string();
            let (c, t) = self.expr(&args[0], None)?;
            let to = if let Some(d) = self.g.structs.get(&owner).map(|d| d.generics.len()).or_else(|| self.g.enums.get(&owner).map(|d| d.generics.len())) {
                if d == 0 {
                    Ty::Named(owner.clone())
                } else if let Some(a) = owner_args.clone() {
                    Ty::App(owner.clone(), a)
                } else if let Some(e) = expect.map(|e| self.resolve(e)).filter(|e| matches!(e, Ty::App(n, _) if *n == owner)) {
                    e
                } else {
                    // `Wrapper::from(x)`: the impl that takes x's type decides the arguments
                    Ty::App(owner.clone(), (0..d).map(|_| self.new_var()).collect())
                }
            } else {
                return Err(format!("unknown function `{}`", name));
            };
            let conv = self.convert_into(&c, &t, &to)?.ok_or_else(|| format!("no From<{}> for {}", show(&self.deep(&t)), owner))?;
            return Ok((conv, to));
        }
        if std::env::var_os("FLINT_CALL_TRACE").is_some() {
            eprintln!("call {} known={} ov={:?}", name, self.g.funcs.contains_key(&name), self.g.overloads.get(&name));
        }
        if !self.g.funcs.contains_key(&name) {
            if let Some(r) = self.call_fallback(&name, &targs, args, expect)? {
                return Ok(r);
            }
            // a const or static holding a function value: `PLUS_ONE(2)`
            let nn = self.norm(&name);
            if self.g.consts.contains_key(&nn) || self.g.statics.contains_key(&nn) {
                return self.expr(&Expr::CallE(Box::new(Expr::Var(nn)), args.to_vec()), expect);
            }
        }
        let g = self.g;
        let f = g.funcs.get(&name).ok_or_else(|| format!("unknown function `{}`", name))?;
        // type arguments: impl generics from the owner (expected type, or Self's own), the rest fresh
        let mut map: HashMap<String, Ty> = HashMap::new();
        if let Some(Ty::App(on, ps)) = &f.self_ty {
            let from: Option<Vec<Ty>> = owner_args.or_else(|| match expect.map(|t| self.resolve(t)) {
                Some(Ty::App(n, a)) if f.self_kind.is_none() && &n == on => Some(a),
                _ => None,
            });
            let from = from.or_else(|| {
                // inside an impl of the same type, `Self::new()` keeps our own arguments
                let mine: Vec<Ty> = ps.iter().filter_map(|p| if let Ty::Param(pn) = p { self.sub.get(pn).cloned() } else { None }).collect();
                if mine.len() == ps.len() {
                    Some(mine)
                } else {
                    None
                }
            });
            if let Some(a) = from {
                for (p, t) in ps.iter().zip(a) {
                    if let Ty::Param(pn) = p {
                        map.insert(pn.clone(), t);
                    }
                }
            }
        }
        let gargs: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
        if !targs.is_empty() {
            let own = crate::emit::targ_offset(f, targs.len());
            for (k, t) in targs.iter().enumerate() {
                if let Some(v) = gargs.get(own + k) {
                    self.unify(v, t, "type argument")?;
                }
            }
        }
        if f.self_kind.is_some() {
            // UFCS: Type::method(recv, ..)
            let recv = args.first().ok_or_else(|| format!("{} needs a receiver", name))?;
            let (rc, rt) = self.expr(recv, None)?;
            return self.call_fn(&name, gargs, Some((rc, rt, is_lvalue(recv))), &args[1..], expect);
        }
        self.call_fn(&name, gargs, None, args, expect)
    }

    // the type a path segment names: a generic parameter of this instance, a user type, or a primitive
    pub fn path_type(&mut self, seg: &str, targs: &[Ty], expect: Option<&Ty>) -> Option<Ty> {
        if let Some(t) = self.sub.get(seg).cloned() {
            return Some(self.resolve(&t));
        }
        let gn = self.g.structs.get(seg).map(|d| d.generics.len()).or_else(|| self.g.enums.get(seg).map(|d| d.generics.len()));
        if let Some(k) = gn {
            if k == 0 {
                return Some(Ty::Named(seg.to_string()));
            }
            if let Some(Ty::App(n, a)) = expect.map(|t| self.resolve(t)) {
                if n == seg {
                    return Some(Ty::App(n, a));
                }
            }
            let a: Vec<Ty> = (0..k).map(|i| targs.get(i).cloned().unwrap_or_else(|| self.new_var())).collect();
            return Some(Ty::App(seg.to_string(), a));
        }
        Some(match seg {
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "i128" | "u128" => Ty::Int(Box::leak(seg.to_string().into_boxed_str())),
            "f32" => Ty::Float("f32"),
            "f64" => Ty::Float("f64"),
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "str" => Ty::Str,
            "String" => Ty::String,
            "unit" => Ty::Unit,
            _ => return None,
        })
    }

    // `Type::f(..)`, `Trait::f(..)`, `module::Type::f(..)` that no user function is filed under
    fn call_fallback(&mut self, name: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let Some((owner, m)) = name.rsplit_once("::") else { return Ok(None) };
        // `<dyn Tr>::m(x, ..)`: the trait's method called on x
        if owner.starts_with("dyn_") && !args.is_empty() && !self.g.funcs.contains_key(name) {
            return self.method(&args[0], m, targs, &args[1..], expect).map(Some);
        }
        // `T::f()` for a type only a blanket impl (`impl<T: Bar> Foo for T`) gives f
        let blanket = format!("__any::{}", m);
        if owner != "__other" && self.g.funcs.contains_key(&blanket) {
            if let Some(ot) = self.path_type(owner, &[], None) {
                let f = &self.g.funcs[&blanket];
                if let Some(Ty::Param(sp)) = f.self_ty.clone() {
                    let gargs: Vec<Ty> = f.generics.iter().map(|g| if *g == sp { ot.clone() } else { self.new_var() }).collect();
                    let own = crate::emit::targ_offset(f, targs.len());
                    for (k, t) in targs.iter().enumerate() {
                        if let Some(v) = gargs.get(own + k) {
                            self.unify(v, t, "type argument")?;
                        }
                    }
                    if f.self_kind.is_none() {
                        return self.call_fn(&blanket, gargs, None, args, expect).map(Some);
                    }
                }
            }
        }
        // `<_>::f()`: the type comes from the expected result
        if owner == "__other" {
            if let Some(want) = expect.map(|t| self.resolve(t)).filter(|t| !matches!(t, Ty::Var(_))) {
                let key = crate::syntax::type_key(&self.deep(&want));
                let full = format!("{}::{}", key, m);
                if self.g.funcs.contains_key(&full) {
                    return self.call_via_trait(&full, targs, args, expect).map(Some);
                }
                if m == "default" && args.is_empty() {
                    if let Ty::Rc(_) = self.raw(expect.unwrap()) {
                        // Rc<T>::default(): a fresh shared T
                        let rt = self.raw(expect.unwrap());
                        return Ok(Some((self.default_code(&rt)?, rt)));
                    }
                    let code = self.default_code(&want)?;
                    return Ok(Some((code, want)));
                }
            }
        }
        let seg = owner.rsplit("::").next().unwrap_or(owner);
        // a module-qualified path to a user function: a::b::f / a::Type::f
        if owner.contains("::") {
            let short = format!("{}::{}", seg, m);
            if self.g.funcs.contains_key(&short) || self.g.structs.contains_key(seg) || self.g.enums.contains_key(seg) || self.g.traits.contains(seg) {
                return self.call_via_trait(&short, targs, args, expect).map(Some);
            }
        }
        if let Some(t) = self.path_type(seg, targs, expect) {
            let key = crate::syntax::type_key(&self.deep(&t));
            let full = format!("{}::{}", key, m);
            if self.g.funcs.contains_key(&full) {
                if let Some(f) = self.g.funcs.get(&full) {
                    if f.self_kind.is_some() && !args.is_empty() {
                        return self.method(&args[0], m, targs, &args[1..], expect).map(Some);
                    }
                }
                if seg != key {
                    return self.call_via_trait(&full, targs, args, expect).map(Some);
                }
            }
            if m == "default" && args.is_empty() {
                let code = self.default_code(&t)?;
                return Ok(Some((code, t)));
            }
            if !args.is_empty() {
                // a builtin method called by path on a value of that type: i32::abs(x), str::len(s)
                if let Some(at) = self.peek_ty(&args[0]) {
                    let (_, at) = self.deref_code("", &at);
                    let ak = crate::syntax::type_key(&self.deep(&at));
                    if ak == key || (ak == "str" && key == "String") {
                        return self.method(&args[0], m, targs, &args[1..], expect).map(Some);
                    }
                }
            }
            return Ok(None);
        }
        // a trait method called through the trait (user or std trait): Add::add(a, b), ToString::to_string(&x)
        const STD_TRAITS: &[&str] = &["Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not", "BitAnd", "BitOr", "BitXor", "Shl", "Shr", "AddAssign", "SubAssign", "MulAssign", "PartialEq", "PartialOrd", "Ord", "Eq", "Clone", "ToString", "Iterator", "IntoIterator", "DoubleEndedIterator", "Default", "Hash", "Debug", "Display", "Deref", "DerefMut", "AsRef", "AsMut", "Borrow", "BorrowMut", "Fn", "FnMut", "FnOnce", "Drop", "From", "Into", "TryFrom", "TryInto", "Extend", "FromIterator", "ToOwned", "Index", "IndexMut"];
        // a static trait function (no self) called through the trait: Self comes from the expected type
        let static_fn = self.g.trait_sigs.get(seg).map_or(false, |sigs| sigs.iter().any(|f| f.name.rsplit("::").next() == Some(m) && f.self_kind.is_none()));
        if static_fn {
            if let Some(want) = expect.map(|t| self.resolve(t)) {
                if !matches!(want, Ty::Var(_)) {
                    let key = crate::syntax::type_key(&self.deep(&want));
                    let full = format!("{}::{}", key, m);
                    if self.g.funcs.contains_key(&full) {
                        return self.call_via_trait(&full, targs, args, expect).map(Some);
                    }
                    // Self inside the result (`fn from(i: i32) -> Option<Self>`): read it off the expected type
                    let sig = self.g.trait_sigs[seg].iter().find(|f| f.name.rsplit("::").next() == Some(m) && f.self_kind.is_none()).cloned();
                    if let Some(sig) = sig {
                        let mut found: HashMap<String, Ty> = HashMap::new();
                        match_ty(&sig.ret, &self.deep(&want), &mut found);
                        if let Some(st) = found.get("Self").filter(|t| !matches!(t, Ty::Var(_))) {
                            let full = format!("{}::{}", crate::syntax::type_key(st), m);
                            if self.g.funcs.contains_key(&full) {
                                return self.call_via_trait(&full, targs, args, expect).map(Some);
                            }
                        }
                    }
                }
            }
            // only one type implements it: that one
            let impls: Vec<String> = self.g.funcs.iter().filter(|(k, f)| f.trait_name.as_deref() == Some(seg) && k.rsplit("::").next() == Some(m) && !k.starts_with("__any::")).map(|(k, _)| k.clone()).collect();
            if impls.len() == 1 && expect.map_or(true, |e| matches!(self.resolve(e), Ty::Var(_))) {
                return self.call_via_trait(&impls[0], targs, args, expect).map(Some);
            }
            // Self from an argument declared as Self / &Self
            let sig = self.g.trait_sigs[seg].iter().find(|f| f.name.rsplit("::").next() == Some(m) && f.self_kind.is_none()).cloned();
            if let Some(sig) = sig {
                for (k, (_, pt)) in sig.params.iter().enumerate() {
                    let is_self = match pt {
                        Ty::Param(p) => p == "Self",
                        Ty::Ref(i, _) => matches!(&**i, Ty::Param(p) if p == "Self"),
                        _ => false,
                    };
                    if !is_self || k >= args.len() {
                        continue;
                    }
                    if let Some(at) = self.peek_ty(&args[k]) {
                        let (_, at) = self.deref_code("", &at);
                        let key = crate::syntax::type_key(&self.deep(&at));
                        let full = format!("{}::{}", key, m);
                        if self.g.funcs.contains_key(&full) {
                            return self.call_via_trait(&full, targs, args, expect).map(Some);
                        }
                    }
                }
                // `let f2 = Float::two_pi();`: Self is whatever a later use makes the result (the call is
                // chosen once the function's types are settled)
                if args.is_empty() && targs.is_empty() && matches!(&sig.ret, Ty::Param(p) if p == "Self") && impls.len() > 1 {
                    let t = expect.cloned().unwrap_or_else(|| self.new_var());
                    self.n += 1;
                    let ph = format!("__FLSTATIC{}__", self.n);
                    self.pending_statics.push((ph.clone(), t.clone(), m.to_string()));
                    return Ok(Some((ph, t)));
                }
            }
        }
        if self.g.traits.contains(seg) || STD_TRAITS.contains(&seg) {
            if !args.is_empty() && !static_fn {
                if matches!(seg, "From" | "Into") && args.len() == 1 {
                    if let Some(want) = expect.map(|t| self.resolve(t)) {
                        if !matches!(want, Ty::Var(_)) {
                            let (c, t) = self.expr(&args[0], None)?;
                            if let Some(conv) = self.convert_into(&c, &t, &want)? {
                                return Ok(Some((conv, want)));
                            }
                        }
                    }
                    if seg == "Into" {
                        return self.method(&args[0], "into", targs, &[], expect).map(Some);
                    }
                    return Ok(None);
                }
                return self.method(&args[0], m, targs, &args[1..], expect).map(Some);
            }
            // a static trait function, Self decided by the expected type: Default::default(), Float::two_pi()
            if let Some(want) = expect.map(|t| self.resolve(t)) {
                if !matches!(want, Ty::Var(_)) {
                    let key = crate::syntax::type_key(&self.deep(&want));
                    let full = format!("{}::{}", key, m);
                    if self.g.funcs.contains_key(&full) {
                        return self.call_via_trait(&full, targs, args, expect).map(Some);
                    }
                }
            }
        }
        Ok(None)
    }

    fn std_call(&mut self, name: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let n = name.trim_start_matches("self::").trim_start_matches("crate::").trim_start_matches("::").trim_start_matches("std::").trim_start_matches("core::").trim_start_matches("alloc::").trim_start_matches("collections::").trim_start_matches("rc::").trim_start_matches("cell::");
        if n == "__into_ret" && args.len() == 1 {
            // the body of a `-> impl Into<X>` function: already an X (literals typed by X), else converted
            let want = expect.cloned().unwrap_or_else(|| self.new_var());
            let (c, t) = self.expr(&args[0], Some(&want))?;
            if self.fits(&want, &t) {
                self.unify(&want, &t, "impl Into result")?;
                return Ok(Some((c, t)));
            }
            let tmp = self.fresh("ir");
            self.scopes.last_mut().unwrap().push((tmp.clone(), t.clone(), tmp.clone()));
            let (cc, ct) = self.method(&Expr::Var(tmp.clone()), "into", &[], &[], Some(&want))?;
            return Ok(Some((format!("({{ {} {} = {}; {}; }})", cty(&self.resolve(&t)), tmp, c, cc), ct)));
        }
        if n == "__qtrait" && targs.len() >= 2 && !args.is_empty() {
            let owner = self.deep(&self.src_ty(&targs[0]));
            let Ty::App(tn, ta) = &targs[1] else { return Err("bad qualified path".into()) };
            let ta: Vec<Ty> = ta.iter().map(|t| self.src_ty(t)).collect();
            let Expr::Var(m) = &args[0] else { return Err("bad qualified path".into()) };
            let full = format!("{}::{}", type_key(&owner), m);
            let Some(f) = self.g.funcs.get(&full).cloned().filter(|f| f.self_kind.is_none()) else {
                // a method (UFCS with a receiver) or not a function of that type: the ordinary path call
                return self.call(&full, &targs[2..], &args[1..], expect).map(Some);
            };
            let mut map: HashMap<String, Ty> = HashMap::new();
            let mut impl_gen: Vec<String> = Vec::new();
            for (itr, target, ig, itargs) in &self.g.trait_impls {
                if itr != tn || itargs.len() != ta.len() || !self.fits(&subst(target, &ig.iter().map(|g| (g.clone(), self.new_var())).collect()), &owner) {
                    continue;
                }
                match_ty(target, &owner, &mut map);
                for (p, a) in itargs.iter().zip(&ta) {
                    match_ty(p, a, &mut map);
                }
                impl_gen = ig.clone();
                break;
            }
            let own_start = impl_gen.len();
            let mut gargs: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
            for (k, t) in targs[2..].iter().enumerate() {
                if let Some(v) = gargs.get_mut(own_start + k) {
                    let t = self.src_ty(t);
                    self.unify(v, &t, "type argument")?;
                    *v = t;
                }
            }
            return self.call_fn(&full, gargs, None, &args[1..], expect).map(Some);
        }
        if n == "__qpath" && !targs.is_empty() && !args.is_empty() {
            let owner = self.deep(&self.src_ty(&targs[0]));
            let Expr::Var(m) = &args[0] else { return Err("bad qualified path".into()) };
            if matches!(owner, Ty::Assoc(..) | Ty::Var(_) | Ty::Param(_)) {
                return Err(format!("cannot resolve {}::{} yet", show(&owner), m));
            }
            let full = format!("{}::{}", type_key(&owner), m);
            if m == "default" && args.len() == 1 && matches!(targs[0], Ty::Rc(_) | Ty::Boxed(_)) {
                let rt = self.src_ty(&targs[0]);
                return Ok(Some((self.default_code(&rt)?, rt)));
            }
            if m == "default" && args.len() == 1 && !self.g.funcs.contains_key(&full) {
                let mut rt = self.src_ty(&targs[0]);
                if let Some(e) = expect {
                    match (self.resolve(&rt), self.resolve(e)) {
                        (Ty::Array(a, _), Ty::Slice(b)) => { let _ = self.unify(&a, &b, "default"); }
                        _ => { let _ = self.unify(&rt, e, "default"); }
                    }
                    rt = self.deep(&rt);
                } else {
                    rt = owner;
                }
                let code = self.default_code(&rt)?;
                return Ok(Some((code, rt)));
            }
            return self.call(&full, &targs[1..], &args[1..], expect).map(Some);
        }
        if n == "__assoc_const" && targs.len() == 1 && args.len() == 1 {
            // <S<A>>::CONST
            let owner = self.src_ty(&targs[0]);
            let Expr::Var(cn) = &args[0] else { return Err("bad associated const".into()) };
            let full = format!("{}::{}", type_key(&self.deep(&owner)), cn.rsplit("::").next().unwrap_or(cn));
            if let Some(r) = self.inline_const(&full, Some(owner)) {
                return r.map(Some);
            }
            return self.var(&full, expect).map(Some);
        }
        // <[T]>::into_vec(boxed array): the items in a Vec
        if n == "slice::into_vec" && args.len() == 1 {
            let (c, t) = self.expr(&args[0], None)?;
            let want = Ty::Vec(Box::new(self.new_var()));
            if let Some(code) = self.array_to_vec(&c, &t, &want)? {
                let w = self.resolve(&want);
                return Ok(Some((code, w)));
            }
            if let Ty::Vec(_) = self.resolve(&t) {
                return Ok(Some((c, t)));
            }
        }
        // iterator sources used as values (stored, passed, returned): lazy iterator objects
        if matches!(n, "iter::from_fn" | "iter::repeat_with" | "iter::successors" | "iter::repeat" | "from_fn" | "repeat_with" | "successors") {
            let e = Expr::Call(format!("iter::{}", n.trim_start_matches("iter::")), targs.to_vec(), args.to_vec());
            if let Some(r) = self.lazy_iter(&e)? {
                return Ok(Some(r));
            }
        }
        // module::Type::f -> Type::f (std::vec::Vec::new, std::panic::Location::caller)
        let n = match n.split_once("::") {
            Some((md, rest)) if md.chars().all(|c| c.is_ascii_lowercase() || c == '_') && rest.contains("::") && rest.chars().next().map_or(false, |c| c.is_ascii_uppercase()) => rest,
            _ => n,
        };
        let exp = expect.map(|t| self.resolve(t));
        Ok(Some(match (n, args.len()) {
            ("process::exit", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                (format!("({{ fflush(stdout); exit({}); }})", c), Ty::Never)
            }
            ("cmp::max" | "cmp::min" | "max" | "min", 2) if !self.g.funcs.contains_key(name) => {
                let m = if n.ends_with("max") { "max" } else { "min" };
                return self.method(&args[0], m, &[], &args[1..], expect).map(Some);
            }
            // `From::from(x)` with the target type known from the context
            ("From::from", 1) if !self.g.funcs.contains_key(name) && exp.as_ref().map_or(false, |t| !matches!(self.resolve(t), Ty::Var(_))) => {
                let want = exp.clone().unwrap();
                let (c, t) = self.expr(&args[0], None)?;
                if self.fits(&want, &t) {
                    self.unify(&want, &t, "From")?;
                    return Ok(Some((c, want)));
                }
                if let Some(cc) = self.convert_into(&c, &t, &want)? {
                    return Ok(Some((cc, want)));
                }
                return Err(format!("no From<{}> for {}", show(&self.deep(&t)), show(&self.deep(&want))));
            }
            ("String::new", 0) => ("fl_str_new()".into(), Ty::String),
            ("String::with_capacity", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (format!("({{ (void)({}); fl_str_new(); }})", c), Ty::String)
            }
            ("String::from" | "String::from_str", 1) => {
                let (c, t) = self.expr(&args[0], Some(&Ty::Str))?;
                let (c, t) = self.deref_code(&c, &t);
                match self.resolve(&t) {
                    Ty::Char => (format!("({{ fl_string __s = fl_str_new(); fl_str_push(&__s, {}); __s; }})", c), Ty::String),
                    Ty::String => (self.clone_code(&c, &Ty::String)?, Ty::String),
                    _ => {
                        let s = self.as_flstr(&c, &t)?;
                        (format!("({{ fl_str __t = {}; fl_str_from(__t.p, __t.len); }})", s), Ty::String)
                    }
                }
            }
            ("BinaryHeap::new" | "BinaryHeap::with_capacity" | "BinaryHeap::from", _) => {
                let el = match (&exp, targs.first()) {
                    (_, Some(t)) => t.clone(),
                    (Some(Ty::App(h, a)), _) if h == "BinaryHeap" => a[0].clone(),
                    _ => self.new_var(),
                };
                let vt = Ty::Vec(Box::new(el.clone()));
                let ht = Ty::App("BinaryHeap".into(), vec![el.clone()]);
                self.use_ty(&vt);
                self.use_ty(&ht);
                if n.ends_with("from") && args.len() == 1 {
                    let (c, _) = self.call("VecDeque::from", &[], args, Some(&vt))?;
                    let el = self.resolve(&el);
                    let (sc, _) = self.seq_method("__hv", &vt, true, "sort", &[], None)?;
                    let _ = el;
                    (format!("({{ {0} __hv = {1}; {2}; ({3}){{ .m_v = __hv }}; }})", cty(&vt), c, sc, cty(&ht)), ht)
                } else {
                    let (vc, _) = self.call("Vec::with_capacity", &[], args, Some(&vt))?;
                    (format!("(({}){{ .m_v = {} }})", cty(&ht), vc), ht)
                }
            }
            ("VecDeque::from" | "LinkedList::from" | "Vec::from" | "VecDeque::from_iter" | "LinkedList::from_iter", 1) => {
                let (c, t) = self.expr(&args[0], exp.as_ref().filter(|t| matches!(t, Ty::Vec(_))))?;
                match self.resolve(&t) {
                    Ty::Vec(_) => (c, t),
                    Ty::Str | Ty::String if n == "Vec::from" => return Err("Vec::from a string is not supported yet".into()),
                    _ => {
                        let r = if n.ends_with("from_iter") { self.method(&args[0], "collect", &[], &[], Some(&Ty::Vec(Box::new(self.new_var()))))? } else { self.method(&args[0], "to_vec", &[], &[], expect)? };
                        r
                    }
                }
            }
            ("Vec::new" | "Vec::with_capacity" | "VecDeque::new" | "VecDeque::with_capacity" | "LinkedList::new", _) => {
                let mut cap = None;
                for a in args {
                    cap = Some(self.expr_coerce(a, &Ty::Int("usize"))?.0);
                }
                let el = match (&exp, targs.first()) {
                    (_, Some(t)) => t.clone(),
                    (Some(Ty::Vec(e)), _) => (**e).clone(),
                    _ => self.new_var(),
                };
                let t = Ty::Vec(Box::new(el));
                self.use_ty(&t);
                match cap {
                    Some(n) => (format!("({{ {0} __v = {{ 0 }}; uint64_t __n = {1}; if (__n) __v.p = fl_grow(__v.p, &__v.cap, __n, sizeof *__v.p); __v; }})", cty(&t), n), t),
                    None => (format!("(({}){{ 0 }})", cty(&t)), t),
                }
            }
            ("HashMap::new" | "HashMap::with_capacity" | "BTreeMap::new" | "HashSet::new" | "HashSet::with_capacity" | "BTreeSet::new" | "collections::HashMap::new" | "collections::HashSet::new", _) => {
                for a in args {
                    let _ = self.expr(a, Some(&Ty::Int("usize")))?;
                }
                let sorted = n.contains("BTree");
                let t = match (&exp, n.contains("Set")) {
                    (Some(t @ Ty::Map(..)), false) | (Some(t @ Ty::Set(..)), true) => t.clone(),
                    (_, false) => Ty::Map(Box::new(self.new_var()), Box::new(self.new_var()), sorted),
                    (_, true) => Ty::Set(Box::new(self.new_var()), sorted),
                };
                self.use_ty(&t);
                (format!("(({}){{ 0 }})", cty(&t)), t)
            }
            ("thread::spawn" | "spawn", 1) => return self.spawn(&args[0]).map(Some),
            ("thread::scope", 1) => {
                // the closure runs with `s` naming this scope; every thread spawned through it is joined at the end
                let Expr::Closure(ps, body) = &args[0] else { return Err("thread::scope needs a closure".into()) };
                let sc = self.fresh("tsc");
                let st = Ty::Named("FlScope".into());
                let mut scope_vars = vec![];
                if let Some((Pat::Bind(sn), _)) = ps.first() {
                    scope_vars.push((sn.clone(), Ty::Ref(Box::new(st.clone()), false), format!("(&{})", sc)));
                }
                self.scopes.push(scope_vars);
                let r = self.expr(body, expect);
                self.scopes.pop();
                let (bc, bt) = r?;
                let join = format!("for (uint64_t __j = 0; __j < {0}.len; __j++) pthread_join({0}.th[__j], 0); free({0}.th);", sc);
                if matches!(self.resolve(&bt), Ty::Unit | Ty::Never) {
                    (format!("({{ fl_scope {} = {{ 0 }}; {}; {} }})", sc, bc, join), Ty::Unit)
                } else {
                    (format!("({{ fl_scope {} = {{ 0 }}; {} __sr = {}; {} __sr; }})", sc, cty(&bt), bc, join), bt)
                }
            }
            ("thread::sleep", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                (format!("({{ uint64_t __us = {}; struct timespec __ts = {{ (time_t)(__us / 1000000), (long)(__us % 1000000) * 1000 }}; nanosleep(&__ts, 0); }})", c), Ty::Unit)
            }
            ("time::Duration::from_secs" | "Duration::from_secs", 1) => (format!("((uint64_t)({}) * 1000000ULL)", self.expr_coerce(&args[0], &Ty::Int("u64"))?.0), Ty::Int("u64")),
            ("time::Duration::new" | "Duration::new", 2) => {
                let (a, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                let (b, _) = self.expr_coerce(&args[1], &Ty::Int("u32"))?;
                (format!("((uint64_t)({}) * 1000000ULL + (uint64_t)({}) / 1000ULL)", a, b), Ty::Int("u64"))
            }
            ("time::Duration::from_millis" | "Duration::from_millis", 1) => (format!("((uint64_t)({}) * 1000ULL)", self.expr_coerce(&args[0], &Ty::Int("u64"))?.0), Ty::Int("u64")),
            ("time::Duration::from_micros" | "Duration::from_micros", 1) => (self.expr_coerce(&args[0], &Ty::Int("u64"))?.0, Ty::Int("u64")),
            ("sync::mpsc::channel" | "mpsc::channel" | "channel", 0) => {
                let el = self.new_var();
                let q = Ty::Rc(Box::new(Ty::Vec(Box::new(el))));
                let t = Ty::Tuple(vec![q.clone(), q.clone()]);
                self.use_ty(&t);
                self.use_ty(&Ty::Vec(Box::new(self.resolve(&match &q { Ty::Rc(v) => (**v).clone(), _ => unreachable!() }))));
                (format!("({{ void* __q = fl_rc_uncounted_alloc(64, 16); ({}){{ .m_0 = __q, .m_1 = __q }}; }})", cty(&t)), t)
            }
            ("drop" | "mem::drop", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                self.consume(&args[0], &t);
                let call = self.drop_glue("__dv", &t)?;
                (format!("({{ {} __dv = {}; {}}})", self.cty_late(&t), c, call), Ty::Unit)
            }
            ("block_on" | "executor::block_on" | "futures::executor::block_on", 1) => return Ok(Some(self.expr(&args[0], expect)?)),
            ("ptr::null" | "ptr::null_mut", 0) => {
                let t = match &exp {
                    Some(t @ Ty::Ptr(..)) => t.clone(),
                    Some(Ty::Ref(i, m)) => Ty::Ptr(i.clone(), *m),
                    _ if targs.len() == 1 => Ty::Ptr(Box::new(self.src_ty(&targs[0])), n.ends_with("mut")),
                    _ => Ty::Ptr(Box::new(self.new_var()), n.ends_with("mut")),
                };
                if let (Some(ta), Ty::Ptr(i, _)) = (targs.first(), &t) {
                    let ta = self.src_ty(ta);
                    self.unify(i, &ta, "ptr::null")?;
                }
                self.use_ty(&t);
                (format!("(({})0)", cty(&self.deep(&t))), t)
            }
            ("ptr::write" | "ptr::write_volatile" | "ptr::write_unaligned" | "write_volatile", 2) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("ptr::write needs a pointer, found {}", show(&other))),
                };
                let (v, _) = self.expr_coerce(&args[1], &inner)?;
                self.consume(&args[1], &inner);
                if self.deep(&inner) == Ty::Unit || matches!(self.deep(&inner), Ty::Named(ref n) if self.g.structs.get(n).map_or(false, |d| d.fields.is_empty() && !d.tuple)) {
                    // a zero-sized write touches no memory
                    (format!("({{ (void)({}); (void)({}); }})", a, v), Ty::Unit)
                } else {
                    (format!("({{ *({}) = {}; }})", a, v), Ty::Unit)
                }
            }
            ("ptr::read" | "ptr::read_volatile" | "ptr::read_unaligned" | "read_volatile", 1) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("ptr::read needs a pointer, found {}", show(&other))),
                };
                (format!("(*({}))", a), inner)
            }
            ("ptr::copy_nonoverlapping" | "ptr::copy" | "intrinsics::copy_nonoverlapping" | "intrinsics::copy", 3) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("{} needs pointers, found {}", n, show(&other))),
                };
                let dt = Ty::Ptr(Box::new(inner.clone()), true);
                let (b, _) = self.expr_coerce(&args[1], &dt)?;
                let (k, _) = self.expr_coerce(&args[2], &Ty::Int("usize"))?;
                let f = if n.ends_with("nonoverlapping") { "memcpy" } else { "memmove" };
                let sz = if matches!(self.deep(&inner), Ty::Unit) { "0".to_string() } else { format!("sizeof({})", cty(&self.deep(&inner))) };
                (format!("({{ uint64_t __n = (uint64_t)({}) * {}; if (__n) {}((void*)({}), (const void*)({}), __n); }})", k, sz, f, b, a), Ty::Unit)
            }
            ("ptr::write_bytes" | "intrinsics::write_bytes", 3) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("ptr::write_bytes needs a pointer, found {}", show(&other))),
                };
                let (v, _) = self.expr_coerce(&args[1], &Ty::Int("u8"))?;
                let (k, _) = self.expr_coerce(&args[2], &Ty::Int("usize"))?;
                let sz = if matches!(self.deep(&inner), Ty::Unit) { "0".to_string() } else { format!("sizeof({})", cty(&self.deep(&inner))) };
                (format!("({{ uint64_t __n = (uint64_t)({}) * {}; if (__n) memset((void*)({}), {}, __n); }})", k, sz, a, v), Ty::Unit)
            }
            ("sync::atomic::compiler_fence" | "atomic::compiler_fence", 1) => {
                // the ordering argument is a constant; any fence keeps the compiler from moving memory accesses
                ("({ __asm__ __volatile__(\"\" ::: \"memory\"); })".to_string(), Ty::Unit)
            }
            ("ptr::swap", 2) => {
                let (a, at) = self.expr(&args[0], None)?;
                let (b, _) = self.expr_coerce(&args[1], &at)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("ptr::swap needs pointers, found {}", show(&other))),
                };
                (format!("({{ {0}* __pa = {1}; {0}* __pb = {2}; {0} __pt = *__pa; *__pa = *__pb; *__pb = __pt; }})", cty(&inner), a, b), Ty::Unit)
            }
            ("Cow::Borrowed" | "borrow::Cow::Borrowed" | "Cow::from" | "borrow::Cow::from", 1) => {
                // Cow is represented by its owned form
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = self.deref_code(&c, &t);
                match self.resolve(&t) {
                    Ty::Str => (format!("({{ fl_str __t = {}; fl_str_from(__t.p, __t.len); }})", c), Ty::String),
                    t => (self.clone_code(&c, &t)?, t),
                }
            }
            ("Cow::Owned" | "borrow::Cow::Owned", 1) => self.expr(&args[0], expect)?,
            ("Path::new" | "path::Path::new" | "OsStr::new", 1) => {
                let (c, t) = self.expr(&args[0], Some(&Ty::Str))?;
                let (c, t) = self.deref_code(&c, &t);
                (self.as_flstr(&c, &t)?, Ty::Str)
            }
            ("PathBuf::from" | "OsString::from", 1) => return self.call("String::from", &[], args, expect).map(Some),
            ("PathBuf::new" | "OsString::new", 0) => ("fl_str_new()".into(), Ty::String),
            ("mem::discriminant" | "discriminant", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = self.deref_code(&c, &t);
                let has_tag = match self.deep(&t) {
                    Ty::Named(n) | Ty::App(n, _) => self.g.enums.contains_key(&n),
                    Ty::Opt(_) | Ty::Res(..) => true,
                    _ => false,
                };
                let tmp = self.fresh("dc");
                let v = if let Ty::Opt(_) = self.deep(&t) { format!("(uint64_t){}", opt_is(&cty(&self.deep(&t)), &tmp)) } else if has_tag { format!("(uint64_t){}.tag", tmp) } else { "(uint64_t)0".into() };
                (format!("({{ {} {} = {}; {}; }})", cty(&self.deep(&t)), tmp, c, v), Ty::Int("u64"))
            }
            ("intrinsics::discriminant_value", 1) if !self.g.funcs.contains_key(name) => {
                // what #[derive(PartialEq, PartialOrd, Hash, ..)] compares enums by: the discriminant, as an isize
                let (c, _) = self.std_call("mem::discriminant", &[], args, None)?.ok_or("discriminant_value")?;
                (format!("((int64_t){})", c), Ty::Int("isize"))
            }
            ("mem::needs_drop" | "needs_drop", 0) if !self.g.funcs.contains_key(name) => {
                let t = targs.first().cloned().ok_or("needs_drop needs a type: needs_drop::<T>()")?;
                let b = self.needs_drop_ty(&t, 0);
                (if b { "true" } else { "false" }.into(), Ty::Bool)
            }
            ("env::args" | "env::args_os" | "std::env::args_os" | "args_os", 0) if n == "env::args" || !self.g.funcs.contains_key(n) => {
                let t = Ty::Vec(Box::new(Ty::String));
                self.use_ty(&t);
                (format!("({{ {0} __a = {{ 0 }}; for (int __k = 0; __k < fl_argc; __k++) {{ __a.p = fl_grow(__a.p, &__a.cap, __a.len + 1, sizeof *__a.p); __a.p[__a.len++] = fl_str_from(fl_argv[__k], strlen(fl_argv[__k])); }} __a; }})", cty(&t)), t)
            }
            ("any::type_name" | "type_name", 0) if !self.g.funcs.contains_key(name) => {
                let t = targs.first().cloned().ok_or("type_name needs a type: type_name::<T>()")?;
                let t = self.deep(&t);
                (crate::emit::fl_str_lit(&crate::emit::rust_type_name(self.g, &t)), Ty::Str)
            }
            ("any::type_name_of_val" | "type_name_of_val", 1) if !self.g.funcs.contains_key(name) => {
                let (_, t) = self.expr(&args[0], None)?;
                let t = match self.deep(&t) {
                    Ty::Ref(i, _) => *i,
                    t => t,
                };
                let tn = if let Ty::Closure(id) = t {
                    if id >= GLOBAL_CLOSURE {
                        let n = self.g.closure_defs.borrow()[id - GLOBAL_CLOSURE].name.clone();
                        if n.is_empty() { format!("{}::{{{{closure}}}}", self.fn_type_path()) } else { n }
                    } else {
                        self.closure_name(id)
                    }
                } else {
                    crate::emit::rust_type_name(self.g, &t)
                };
                (crate::emit::fl_str_lit(&tn), Ty::Str)
            }
            ("TypeId::of" | "any::TypeId::of", 0) => {
                let t = targs.first().cloned().ok_or("TypeId::of needs a type")?;
                let s = format!("{:?}", self.deep(&t));
                let mut h: u64 = 0xcbf29ce484222325;
                for b in s.bytes() {
                    h = (h ^ b as u64).wrapping_mul(0x100000001b3);
                }
                (format!("((uint64_t){}ULL)", h), Ty::Int("u64"))
            }
            ("panic::catch_unwind" | "catch_unwind", 1) if !self.g.funcs.contains_key(name) => {
                // a landing pad: a panic inside the call longjmps back here and yields Err
                let arg0 = match &args[0] {
                    Expr::Call(cn, _, ca) if ca.len() == 1 && (cn == "AssertUnwindSafe" || cn.ends_with("::AssertUnwindSafe")) => &ca[0],
                    e => e,
                };
                let f = self.callable(arg0)?;
                let (c, t) = self.invoke(&f, vec![])?;
                let rt = Ty::Res(Box::new(t.clone()), Box::new(Ty::Unit));
                self.use_ty(&rt);
                let v = if matches!(self.resolve(&t), Ty::Unit | Ty::Never) { format!("({}, 0)", c) } else { c };
                (format!("({{ {0} __cu; int __cd = fl_catch_depth++; if (setjmp(fl_catch_bufs[__cd]) == 0) {{ __cu = ({0}){{ .tag = 0, .u.ok = {1} }}; fl_catch_depth = __cd; }} else {{ fl_catch_depth = __cd; __cu = ({0}){{ .tag = 1 }}; }} __cu; }})", cty(&rt), v), rt)
            }
            ("panic::AssertUnwindSafe" | "AssertUnwindSafe", 1) if !self.g.structs.contains_key("AssertUnwindSafe") => self.expr(&args[0], expect)?,
            ("Duration::new" | "time::Duration::new", 2) => {
                let (a, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                let (b, _) = self.expr_coerce(&args[1], &Ty::Int("u32"))?;
                (format!("((uint64_t)({}) * 1000000ULL + (uint64_t)({}) / 1000ULL)", a, b), Ty::Int("u64"))
            }
            ("DefaultHasher::new" | "SipHasher::new" | "SipHasher13::new" | "DefaultHasher::default" | "hash_map::DefaultHasher::new" | "hash::DefaultHasher::new" | "hash::SipHasher::new", 0) => ("((S_FlHasher){ .m_state = 0xcbf29ce484222325ULL })".into(), Ty::Named("FlHasher".into())),
            ("NonNull::dangling" | "ptr::NonNull::dangling", 0) => {
                let el = match (targs.first(), &exp) {
                    (Some(t), _) => t.clone(),
                    (None, Some(Ty::Ref(i, _) | Ty::Ptr(i, _))) => (**i).clone(),
                    _ => self.new_var(),
                };
                let t = Ty::Ptr(Box::new(el.clone()), true);
                self.use_ty(&t);
                match self.resolve(&el) {
                    Ty::Slice(_) => (format!("(({}){{ (void*)8, 0 }})", cty(&t)), t),
                    _ => (format!("(({})(uintptr_t)(_Alignof({})))", cty(&t), fty(&self.resolve(&el))), t),
                }
            }
            ("NonNull::from" | "NonNull::new_unchecked" | "ptr::NonNull::from", 1) => {
                let (c, t) = match &exp {
                    Some(Ty::Ptr(i, _)) => self.expr_coerce(&args[0], &Ty::Ref(i.clone(), true))?,
                    _ => self.expr(&args[0], exp.as_ref())?,
                };
                match self.resolve(&t) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => (c, Ty::Ptr(i, true)),
                    other => return Err(format!("NonNull::from needs a reference, found {}", show(&other))),
                }
            }
            ("NonNull::new" | "ptr::NonNull::new", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                let t = match self.resolve(&t) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => Ty::Ptr(i, true),
                    other => return Err(format!("NonNull::new needs a pointer, found {}", show(&other))),
                };
                let ot = Ty::Opt(Box::new(t.clone()));
                self.use_ty(&ot);
                (format!("({{ {0} __p = {1}; {2}; }})", cty(&t), c, opt_of(&cty(&ot), "__p != 0", "__p")), ot)
            }
            ("iter::empty" | "iter::once" | "empty" | "once", _) if !self.g.funcs.contains_key(name) && (n.ends_with("empty") == args.is_empty()) => {
                // an iterator value: materialised
                let e = Expr::Call(format!("std::{}", if n.starts_with("iter::") { n.to_string() } else { format!("iter::{}", n) }), targs.to_vec(), args.to_vec());
                let mut r = self.materialize(&e)?;
                if let (Some(Ty::App(an, aa)), Ty::App(_, ra)) = (&exp, &r.1) {
                    if an == "FlIter" {
                        self.unify(&aa[0], &ra[0], "iterator item")?;
                        r.1 = self.resolve(&r.1);
                    }
                }
                r
            }
            ("Error::new" | "io::Error::new", 2) if !self.g.funcs.contains_key(name) && !self.g.structs.contains_key("Error") => {
                let (k, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let (m, _) = self.expr(&args[1], None)?;
                let t = Ty::Named("IoError".into());
                // a custom error keeps its kind as a negative code, apart from the OS's errno values
                (format!("({{ (void)({}); ((S_IoError){{ .m_code = -({}) }}); }})", m, k), t)
            }
            (_, 1) if n.starts_with("NonZero") && matches!(n.rsplit("::").next(), Some("new" | "new_unchecked")) && !self.g.funcs.contains_key(name) => {
                let tn = n.split("::").next().unwrap().trim_start_matches("NonZero").to_lowercase();
                let want = if tn.is_empty() { match &exp { Some(Ty::Opt(i)) => self.resolve(i), Some(t) => t.clone(), None => self.new_var() } } else { Ty::Int(Box::leak(tn.into_boxed_str())) };
                let (c, t) = self.expr_coerce(&args[0], &want)?;
                if n.ends_with("new_unchecked") {
                    (c, t)
                } else {
                    let ot = Ty::Opt(Box::new(t.clone()));
                    self.use_ty(&ot);
                    (format!("({{ {0} __nz = {1}; {2}; }})", cty(&self.resolve(&t)), c, opt_of(&cty(&ot), "__nz != 0", "__nz")), ot)
                }
            }
            ("Weak::new" | "rc::Weak::new" | "sync::Weak::new", 0) if !self.g.funcs.contains_key(name) => {
                let el = match (targs.first(), self.resolve(expect.unwrap_or(&Ty::Unit))) {
                    (Some(t), _) => self.src_ty(t),
                    (None, Ty::Weak(i)) => *i,
                    _ => self.new_var(),
                };
                let t = Ty::Weak(Box::new(el));
                self.use_ty(&t);
                (format!("(({})0)", cty(&self.resolve(&t))), t)
            }
            ("Rc::downgrade" | "Arc::downgrade" | "rc::Rc::downgrade" | "sync::Arc::downgrade", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                let inner = match &t {
                    Ty::Rc(i) => (**i).clone(),
                    _ => return Err(format!("Rc::downgrade needs &Rc<T>, found {}", show(&self.deep(&t)))),
                };
                let wt = Ty::Weak(Box::new(inner));
                self.use_ty(&wt);
                let ptr = self.rc_box_ptr("__dw", &wt);
                (format!("({{ __auto_type __dw = {}; fl_weak_inc({}); __dw; }})", c, ptr), wt)
            }
            ("Rc::strong_count" | "Arc::strong_count" | "rc::Rc::strong_count" | "sync::Arc::strong_count"
             | "Rc::weak_count" | "Arc::weak_count" | "rc::Rc::weak_count" | "sync::Arc::weak_count"
             | "Weak::strong_count" | "rc::Weak::strong_count" | "sync::Weak::strong_count"
             | "Weak::weak_count" | "rc::Weak::weak_count" | "sync::Weak::weak_count", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                let f = if n.ends_with("strong_count") {
                    "fl_rc_strong"
                } else if matches!(t, Ty::Weak(_)) || n.contains("Weak::") {
                    "fl_weak_weak"
                } else {
                    "fl_rc_weak"
                };
                let ptr = self.rc_box_ptr("__rcq", &t);
                (format!("({{ __auto_type __rcq = {}; {}({}); }})", c, f, ptr), Ty::Int("usize"))
            }
            ("Rc::try_unwrap" | "Arc::try_unwrap" | "rc::Rc::try_unwrap" | "sync::Arc::try_unwrap", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                self.consume(&args[0], &t);
                let rt = self.resolve(&t);
                let Ty::Rc(inner) = rt.clone() else {
                    return Err(format!("Rc::try_unwrap needs an Rc, found {}", show(&self.deep(&t))));
                };
                let res = Ty::Res(inner.clone(), Box::new(rt.clone()));
                self.use_ty(&res);
                let ptr = self.rc_box_ptr("__ru", &rt);
                let okv = if matches!(self.resolve(&inner), Ty::Unit) { "(char)0" } else { "(*__ru)" };
                (format!("({{ __auto_type __ru = {}; fl_rc_try_unwrap({}) ? ({}){{ .tag = 0, .u.ok = {} }} : ({}){{ .tag = 1, .u.err = __ru }}; }})", c, ptr, cty(&res), okv, cty(&res)), res)
            }
            ("Rc::get_mut" | "Arc::get_mut" | "rc::Rc::get_mut" | "sync::Arc::get_mut", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, rt) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                let Ty::Rc(inner) = rt.clone() else {
                    return Err(format!("Rc::get_mut needs &mut Rc<T>, found {}", show(&self.deep(&t))));
                };
                let ot = Ty::Opt(Box::new(Ty::Ref(inner, true)));
                self.use_ty(&ot);
                let ptr = self.rc_box_ptr("__rg", &rt);
                (format!("({{ __auto_type __rg = {}; {}; }})", c, opt_of(&cty(&ot), &format!("fl_rc_is_unique({})", ptr), "__rg")), ot)
            }
            ("Rc::make_mut" | "Arc::make_mut" | "rc::Rc::make_mut" | "sync::Arc::make_mut", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let Ty::Ref(ri, _) = self.resolve(&t) else {
                    return Err(format!("Rc::make_mut needs &mut Rc<T>, found {}", show(&self.deep(&t))));
                };
                let rt = self.resolve(&ri);
                let Ty::Rc(inner) = rt.clone() else {
                    return Err(format!("Rc::make_mut needs &mut Rc<T>, found {}", show(&self.deep(&t))));
                };
                let di = self.deep(&inner);
                let cl = self.clone_code("(**__rm)", &di)?;
                let dg = self.drop_glue("(*__old)", &di)?;
                let res_ty = Ty::Ref(inner, true);
                (format!("({{ {0}* __rm = {1}; if (!fl_rc_is_unique(*__rm)) {{ {0} __old = *__rm; {0} __nb = fl_rc_alloc(sizeof({2}) ? sizeof({2}) : 1, _Alignof({2})); *__nb = {3}; *__rm = __nb; if (fl_rc_dec(__old)) {{ {4}}} }} *__rm; }})", cty(&rt), c, fty(&di), cl, dg), res_ty)
            }
            ("Rc::as_ptr" | "Arc::as_ptr" | "Weak::as_ptr" | "rc::Rc::as_ptr" | "sync::Arc::as_ptr" | "rc::Weak::as_ptr" | "sync::Weak::as_ptr", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, rt) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                let inner = match rt {
                    Ty::Rc(i) | Ty::Weak(i) => i,
                    other => return Err(format!("as_ptr needs &Rc<T> or &Weak<T>, found {}", show(&self.deep(&other)))),
                };
                (c, Ty::Ptr(inner, false))
            }
            ("Weak::clone" | "rc::Weak::clone" | "sync::Weak::clone", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, rt) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                (self.weak_clone_code(&c, &rt), rt)
            }
            ("Weak::upgrade" | "rc::Weak::upgrade" | "sync::Weak::upgrade", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, rt) = match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), self.resolve(&i)),
                    t => (c, t),
                };
                let Ty::Weak(inner) = rt.clone() else {
                    return Err(format!("Weak::upgrade needs &Weak<T>, found {}", show(&self.deep(&t))));
                };
                let rct = Ty::Rc(inner);
                let ot = Ty::Opt(Box::new(rct.clone()));
                self.use_ty(&ot);
                let ptr = self.rc_box_ptr("__wu", &rt);
                (format!("({{ __auto_type __wu = {}; {}; }})", c, opt_of(&cty(&ot), &format!("fl_weak_upgrade({})", ptr), "__wu")), ot)
            }
            ("Weak::ptr_eq" | "rc::Weak::ptr_eq" | "sync::Weak::ptr_eq", 2) if !self.g.funcs.contains_key(name) => {
                let (a, at) = self.expr(&args[0], None)?;
                let (b, bt) = self.expr(&args[1], None)?;
                let (a, at) = match self.resolve(&at) { Ty::Ref(i, _) => (format!("(*{})", a), self.resolve(&i)), t => (a, t) };
                let (b, bt) = match self.resolve(&bt) { Ty::Ref(i, _) => (format!("(*{})", b), self.resolve(&i)), t => (b, t) };
                let pa = self.rc_box_ptr("__pa", &at);
                let pb = self.rc_box_ptr("__pb", &bt);
                (format!("({{ __auto_type __pa = {}; __auto_type __pb = {}; (void*)({}) == (void*)({}); }})", a, b, pa, pb), Ty::Bool)
            }
            ("ExitCode::from" | "process::ExitCode::from", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u8"))?;
                (c, Ty::Int("u8"))
            }
            ("thread::yield_now", 0) => ("sched_yield()".into(), Ty::Unit),
            // a busy-wait hint: nothing to do in portable C beyond a compiler barrier
            ("hint::spin_loop" | "std::hint::spin_loop" | "core::hint::spin_loop" | "sync::atomic::spin_loop_hint" | "std::sync::atomic::spin_loop_hint", 0) => ("__asm__ __volatile__(\"\" ::: \"memory\")".into(), Ty::Unit),
            // `hint::assert_unchecked(cond)`: the caller promises cond; nothing to run
            ("hint::assert_unchecked" | "std::hint::assert_unchecked" | "core::hint::assert_unchecked" | "assert_unchecked", 1) if !self.g.funcs.contains_key(n) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Bool)?;
                (format!("((void)({}))", c), Ty::Unit)
            }
            ("hint::unreachable_unchecked" | "intrinsics::unreachable" | "std::intrinsics::unreachable" | "core::intrinsics::unreachable" | "std::hint::unreachable_unchecked" | "core::hint::unreachable_unchecked", 0) => ("__builtin_unreachable()".into(), Ty::Never),
            ("ptr::eq", 2) => {
                let (a, _) = self.expr(&args[0], None)?;
                let (b, _) = self.expr(&args[1], None)?;
                (format!("((void*)({}) == (void*)({}))", a, b), Ty::Bool)
            }
            ("Box::into_raw" | "Box::leak", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                match self.resolve(&t) {
                    Ty::Boxed(i) if n.ends_with("into_raw") => (c, Ty::Ptr(i, true)),
                    Ty::Boxed(i) => (c, Ty::Ref(i, true)),
                    // Box<str> and Box<[T]> share String's and Vec's layout: leaking hands out the buffer
                    Ty::String if n.ends_with("leak") => (format!("({{ fl_string __l = {}; (fl_str){{ __l.p, __l.len }}; }})", c), Ty::Str),
                    Ty::Vec(e) if n.ends_with("leak") => {
                        let st = Ty::Ref(Box::new(Ty::Slice(e.clone())), true);
                        self.use_ty(&st);
                        (format!("({{ {} __l = {}; ({}){{ __l.p, __l.len }}; }})", cty(&Ty::Vec(e)), c, cty(&st)), st)
                    }
                    other => return Err(format!("Box::into_raw needs a Box, found {}", show(&other))),
                }
            }
            ("slice::from_raw_parts" | "slice::from_raw_parts_mut" | "from_raw_parts" | "from_raw_parts_mut" | "ptr::slice_from_raw_parts" | "ptr::slice_from_raw_parts_mut" | "slice_from_raw_parts" | "slice_from_raw_parts_mut", 2) if !self.g.funcs.contains_key(name) => {
                // a slice from its parts: the data pointer and the length
                let (c, t) = self.expr(&args[0], None)?;
                let (k, _) = self.expr_coerce(&args[1], &Ty::Int("usize"))?;
                let el = match self.resolve(&t) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => *i,
                    other => return Err(format!("from_raw_parts needs a pointer, found {}", show(&other))),
                };
                let m = n.ends_with("_mut");
                let st = if n.contains("slice_from_raw_parts") { Ty::Ptr(Box::new(Ty::Slice(Box::new(el.clone()))), m) } else { Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), m) };
                self.use_ty(&st);
                (format!("(({}){{ ({}*)({}), {} }})", cty(&st), self.cty_late(&el), c, k), st)
            }
            ("Box::from_raw", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                match self.resolve(&t) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) => (c, Ty::Boxed(i)),
                    other => return Err(format!("Box::from_raw needs a pointer, found {}", show(&other))),
                }
            }
            ("ffi::CString::new" | "CString::new", 1) => {
                let s = self.flstr_arg(Some(&args[0]))?;
                let rt = Ty::Res(Box::new(Ty::Str), Box::new(Ty::Unit));
                self.use_ty(&rt);
                (format!("({{ fl_str __cs = {}; ({}){{ .tag = 0, .u.ok = (fl_str){{ fl_str_nul(__cs), __cs.len }} }}; }})", s, cty(&rt)), rt)
            }
            ("ffi::CStr::from_ptr" | "CStr::from_ptr", 1) => {
                let (c, _) = self.expr(&args[0], None)?;
                (format!("fl_str_cstr((const char*)({}))", c), Ty::Str)
            }
            // io::Error from the OS: the errno value it carries
            ("thread::Builder::new" | "std::thread::Builder::new" | "Builder::new", 0) if !self.g.funcs.contains_key("Builder::new") => {
                let t = Ty::Named("FlThreadBuilder".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_stack = 0 }})", cty(&t)), t)
            }
            ("process::abort" | "std::process::abort", 0) if !self.g.funcs.contains_key(n) => ("({ fflush(stdout); abort(); })".into(), Ty::Never),
            // the CPU's own description of itself (x86): cpuid leaf (and sub-leaf), xgetbv
            ("__cpuid" | "arch::x86_64::__cpuid" | "x86_64::__cpuid", 1) | ("__cpuid_count" | "x86_64::__cpuid_count", 2) if !self.g.funcs.contains_key(n) => {
                let (l, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                let sub = if args.len() == 2 { self.expr_coerce(&args[1], &Ty::Int("u32"))?.0 } else { "0".into() };
                let t = Ty::Named("CpuidResult".into());
                self.use_ty(&t);
                (format!("({{ uint32_t __a, __b, __c, __d; __asm__ volatile(\"cpuid\" : \"=a\"(__a), \"=b\"(__b), \"=c\"(__c), \"=d\"(__d) : \"a\"({}), \"c\"({})); ({}){{ .m_eax = __a, .m_ebx = __b, .m_ecx = __c, .m_edx = __d }}; }})", l, sub, cty(&t)), t)
            }
            ("_xgetbv" | "x86_64::_xgetbv", 1) if !self.g.funcs.contains_key(n) => {
                let (x, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                (format!("({{ uint32_t __lo, __hi; __asm__ volatile(\"xgetbv\" : \"=a\"(__lo), \"=d\"(__hi) : \"c\"({})); ((uint64_t)__hi << 32) | __lo; }})", x), Ty::Int("u64"))
            }
            // flint's panics exit or jump to catch_unwind without running drops, so no drop ever sees a panic
            ("thread::panicking" | "std::thread::panicking" | "panicking", 0) if !self.g.funcs.contains_key(n) => ("((bool)0)".into(), Ty::Bool),
            // thread::current().id(): the calling thread's pthread id
            ("__fl_thread_id", 0) => ("((uint64_t)(uintptr_t)pthread_self())".into(), Ty::Int("u64")),
            ("Backtrace::capture" | "Backtrace::force_capture" | "Backtrace::disabled" | "backtrace::Backtrace::capture" | "backtrace::Backtrace::force_capture" | "backtrace::Backtrace::disabled", 0) if !self.g.funcs.contains_key(n) => {
                let t = Ty::Named("FlBacktrace".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_st = 1 }})", cty(&t)), t)
            }
            ("Condvar::new" | "sync::Condvar::new" | "Condvar::default", 0) if !self.g.funcs.contains_key(n) => {
                let t = Ty::Named("FlCondvar".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_seq = 0 }})", cty(&t)), t)
            }
            ("File::from_raw_fd" | "fs::File::from_raw_fd", 1) if !self.g.funcs.contains_key(n) => {
                let (fd, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let t = Ty::Named("File".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_f = (uint64_t)(uintptr_t)fdopen({}, \"r+\") }})", cty(&t), fd), t)
            }
            ("path::is_separator" | "is_separator", 1) if !self.g.funcs.contains_key(n) => {
                let (ch, _) = self.expr_coerce(&args[0], &Ty::Char)?;
                (format!("((bool)(({}) == '/'))", ch), Ty::Bool)
            }
            // env::split_paths(v): the parts between ':' (an iterator object of paths)
            ("env::split_paths" | "split_paths", 1) if !self.g.funcs.contains_key(n) => {
                let p = self.flstr_arg(Some(&args[0]))?;
                let vt = Ty::Vec(Box::new(Ty::String));
                let it = Ty::App("FlIter".into(), vec![Ty::String]);
                self.use_ty(&vt);
                self.use_ty(&it);
                (format!("({{ fl_str __sp = {}; {} __v = {{ 0 }}; uint64_t __st = 0; for (uint64_t __k = 0; __k <= __sp.len; __k++) if (__k == __sp.len || __sp.p[__k] == ':') {{ __v.p = fl_grow(__v.p, &__v.cap, __v.len + 1, sizeof *__v.p); __v.p[__v.len++] = fl_str_from(__sp.p + __st, __k - __st); __st = __k + 1; }} ({}){{ .m_v = __v, .m_lo = 0, .m_hi = __v.len }}; }})", p, cty(&vt), cty(&it)), it)
            }
            ("io::Error::other" | "Error::other" | "std::io::Error::other", 1) if !self.g.funcs.contains_key(n) => {
                let (m, _) = self.expr(&args[0], None)?;
                let t = Ty::Named("IoError".into());
                self.use_ty(&t);
                (format!("({{ (void)({}); (({}){{ .m_code = -20 }}); }})", m, cty(&t)), t)
            }
            ("io::Error::last_os_error" | "Error::last_os_error" | "std::io::Error::last_os_error", 0) if !self.g.funcs.contains_key(n) => {
                let t = Ty::Named("IoError".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_code = errno }})", cty(&t)), t)
            }
            ("io::Error::from_raw_os_error" | "Error::from_raw_os_error" | "std::io::Error::from_raw_os_error", 1) if !self.g.funcs.contains_key(n) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let t = Ty::Named("IoError".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_code = {} }})", cty(&t), c), t)
            }
            // ptr::drop_in_place(p): run the value's drop glue where it lies
            ("ptr::drop_in_place" | "std::ptr::drop_in_place" | "core::ptr::drop_in_place" | "drop_in_place", 1) if !self.g.funcs.contains_key(n) => {
                let (c, t) = self.expr(&args[0], None)?;
                let inner = match self.deep(&t) { Ty::Ptr(i, _) | Ty::Ref(i, _) => *i, o => return Err(format!("drop_in_place needs a pointer, found {}", show(&o))) };
                let tmp = self.fresh("dp");
                let glue = self.drop_glue(&format!("(*{})", tmp), &inner)?;
                (format!("({{ {}* {} = {}; {} }})", cty(&inner), tmp, c, glue), Ty::Unit)
            }
            // the process prelude's system calls (named apart from methods called read / write / kill)
            ("__fl_sys_read", 3) | ("__fl_sys_write", 3) => {
                let (fd, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let (p, _) = self.expr(&args[1], None)?;
                let (k, _) = self.expr_coerce(&args[2], &Ty::Int("usize"))?;
                let f = if n == "__fl_sys_read" { "read" } else { "write" };
                (format!("((int64_t){}({}, (void*)({}), (size_t)({})))", f, fd, p, k), Ty::Int("isize"))
            }
            ("__fl_sys_close", 1) => {
                let (fd, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                (format!("((void)close({}))", fd), Ty::Unit)
            }
            ("__fl_sys_kill", 2) => {
                let (pid, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let (sig, _) = self.expr_coerce(&args[1], &Ty::Int("i32"))?;
                (format!("((void)kill({}, {}))", pid, sig), Ty::Unit)
            }
            ("__fl_sys_waitpid", 2) => {
                let (pid, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let (st, _) = self.expr(&args[1], None)?;
                (format!("((int32_t)waitpid({}, (int*)({}), 0))", pid, st), Ty::Int("i32"))
            }
            // the process prelude's way to make an ExitStatus from a wait status code
            ("__fl_exit_status", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("i32"))?;
                let t = Ty::Named("FlExitStatus".into());
                self.use_ty(&t);
                (format!("(({}){{ .m_code = {} }})", cty(&t), c), t)
            }
            ("io::stdin" | "stdin", 0) => ("((S_Stdin){ 0 })".into(), Ty::Named("Stdin".into())),
            ("io::stdout" | "stdout", 0) => ("((S_Stdout){ 0 })".into(), Ty::Named("Stdout".into())),
            ("io::stderr" | "stderr", 0) => ("((S_Stderr){ 0 })".into(), Ty::Named("Stderr".into())),
            ("io::sink" | "std::io::sink", 0) if !self.g.funcs.contains_key(n) => ("((S_FlIoSink){ 0 })".into(), Ty::Named("FlIoSink".into())),
            ("env::vars" | "env::vars_os" | "vars" | "vars_os", 0) if !self.g.funcs.contains_key(name) => {
                // the environment, as an iterator object of (name, value)
                let tt = Ty::Tuple(vec![Ty::String, Ty::String]);
                let vt = Ty::Vec(Box::new(tt.clone()));
                let it = Ty::App("FlIter".into(), vec![tt.clone()]);
                self.use_ty(&tt);
                self.use_ty(&vt);
                self.use_ty(&it);
                (format!("({{ extern char** environ; {0} __v = {{ 0 }}; for (char** __e = environ; *__e; __e++) {{ const char* __q = strchr(*__e, '='); if (!__q) continue; __v.p = fl_grow(__v.p, &__v.cap, __v.len + 1, sizeof *__v.p); __v.p[__v.len++] = ({1}){{ .m_0 = fl_str_from(*__e, __q - *__e), .m_1 = fl_str_from(__q + 1, strlen(__q + 1)) }}; }} ({2}){{ .m_v = __v, .m_lo = 0, .m_hi = __v.len }}; }})", cty(&vt), cty(&tt), cty(&it)), it)
            }
            ("env::var", 1) => {
                let k = self.str_arg(Some(&args[0]))?;
                let rt = Ty::Res(Box::new(Ty::String), Box::new(Ty::Named("VarError".into())));
                self.use_ty(&rt);
                (format!("({{ const char* __v = getenv({}); __v ? ({1}){{ .tag = 0, .u.ok = fl_str_from(__v, strlen(__v)) }} : ({1}){{ .tag = 1 }}; }})", k, cty(&rt)), rt)
            }
            ("env::var_os" | "var_os", 1) if !self.g.funcs.contains_key(name) => {
                // OsString is a String in flint
                let k = self.str_arg(Some(&args[0]))?;
                let rt = Ty::Opt(Box::new(Ty::String));
                self.use_ty(&rt);
                (format!("({{ const char* __v = getenv({}); __v ? {} : {}; }})", k, opt_some(&cty(&rt), "fl_str_from(__v, strlen(__v))"), opt_none(&cty(&rt))), rt)
            }
            ("File::open" | "fs::File::open", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let rt = Ty::Res(Box::new(Ty::Named("File".into())), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ FILE* __fp = fopen({}, \"r\"); __fp ? ({1}){{ .tag = 0, .u.ok = {{ .m_f = (uint64_t)(uintptr_t)__fp }} }} : ({1}){{ .tag = 1, .u.err = {{ errno }} }}; }})", path, cty(&rt)), rt)
            }
            ("File::create" | "fs::File::create", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let rt = Ty::Res(Box::new(Ty::Named("File".into())), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ FILE* __fp = fopen({}, \"w\"); __fp ? ({1}){{ .tag = 0, .u.ok = {{ .m_f = (uint64_t)(uintptr_t)__fp }} }} : ({1}){{ .tag = 1, .u.err = {{ errno }} }}; }})", path, cty(&rt)), rt)
            }
            // io::BufWriter / LineWriter: flint writes through C's own buffered FILE*, so the wrapper is its writer
            ("BufWriter::new" | "io::BufWriter::new" | "LineWriter::new" | "io::LineWriter::new", 1) => self.expr(&args[0], None)?,
            ("BufWriter::with_capacity" | "io::BufWriter::with_capacity", 2) => self.expr(&args[1], None)?,
            ("fs::read_to_string", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let rt = Ty::Res(Box::new(Ty::String), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ fl_string __s; int __e = fl_read_file({}, &__s); __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __s }}; }})", path, cty(&rt)), rt)
            }
            ("time::Instant::now" | "Instant::now" | "time::SystemTime::now" | "SystemTime::now", 0) => {
                let t = Ty::Named(if n.contains("Instant") { "FlInstant" } else { "FlSystemTime" }.into());
                self.use_ty(&t);
                (format!("(({}){{ .m_us = fl_now_us({}) }})", cty(&t), if n.contains("Instant") { 1 } else { 0 }), t)
            }
            ("fs::create_dir_all" | "fs::create_dir" | "fs::rename" | "fs::remove_file" | "fs::remove_dir", _) => {
                let a = self.str_arg(Some(&args[0]))?;
                let call = match n {
                    "fs::rename" => format!("fl_rename({}, {})", a, self.str_arg(args.get(1))?),
                    "fs::remove_file" => format!("fl_remove_file({})", a),
                    "fs::remove_dir" => format!("(rmdir({}) ? errno : 0)", a),
                    "fs::create_dir" => format!("(mkdir({}, 0777) ? errno : 0)", a),
                    _ => format!("fl_mkdir_p({})", a),
                };
                let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ int __e = {}; __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0 }}; }})", call, cty(&rt)), rt)
            }
            ("fs::canonicalize" | "env::current_exe" | "env::current_dir", _) => {
                let call = match n {
                    "fs::canonicalize" => format!("fl_realpath({}, &__s)", self.str_arg(Some(&args[0]))?),
                    "env::current_dir" => "fl_realpath(\".\", &__s)".to_string(),
                    _ => "fl_current_exe(&__s)".to_string(),
                };
                let rt = Ty::Res(Box::new(Ty::String), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ fl_string __s; int __e = {}; __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __s }}; }})", call, cty(&rt)), rt)
            }
            ("fs::read", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let vt = Ty::Vec(Box::new(Ty::Int("u8")));
                let rt = Ty::Res(Box::new(vt.clone()), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&vt);
                self.use_ty(&rt);
                (format!("({{ fl_string __s; int __e = fl_read_file({}, &__s); {2} __v = {{ 0 }}; if (!__e) {{ __v.p = (uint8_t*)__s.p; __v.len = __s.len; __v.cap = __s.cap; }} __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __v }}; }})", path, cty(&rt), cty(&vt)), rt)
            }
            ("fs::symlink_metadata", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let mt = Ty::Named("FlMetadata".into());
                let rt = Ty::Res(Box::new(mt.clone()), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&mt);
                self.use_ty(&rt);
                (format!("({{ {2} __m = {{ 0 }}; int __e = fl_metadata2({}, 0, &__m.m_len, &__m.m_mtime, &__m.m_kind); __m.m_dev = fl_last_dev; __m.m_ino = fl_last_ino; __m.m_mode = fl_last_mode; __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __m }}; }})", path, cty(&rt), cty(&mt)), rt)
            }
            // fs::read_dir and the fs prelude's directory intrinsics
            ("fs::read_dir", 1) if self.g.funcs.contains_key("__fl_read_dir") => {
                let path = self.flstr_arg(Some(&args[0]))?;
                self.scopes.push(vec![("__fl_rdp".into(), Ty::Str, "__rdp".into())]);
                let r = self.call("__fl_read_dir", &[], &[Expr::Var("__fl_rdp".into())], None);
                self.scopes.pop();
                let (c, t) = r?;
                (format!("({{ fl_str __rdp = {}; {}; }})", path, c), t)
            }
            ("__fl_dir_open", 1) => {
                let p = self.flstr_arg(Some(&args[0]))?;
                (format!("fl_dir_open({})", p), Ty::Int("u64"))
            }
            ("__fl_dir_next", 3) => {
                let (h, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                let (nm, _) = self.expr(&args[1], None)?;
                let (k, _) = self.expr(&args[2], None)?;
                (format!("fl_dir_next({}, {}, {})", h, nm, k), Ty::Bool)
            }
            ("__fl_dir_close", 1) => {
                let (h, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                (format!("fl_dir_close({})", h), Ty::Unit)
            }
            ("fs::metadata", 1) => {
                let path = self.str_arg(Some(&args[0]))?;
                let mt = Ty::Named("FlMetadata".into());
                let rt = Ty::Res(Box::new(mt.clone()), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&mt);
                self.use_ty(&rt);
                (format!("({{ {2} __m = {{ 0 }}; int __e = fl_metadata({}, &__m.m_len, &__m.m_mtime, &__m.m_kind); __m.m_dev = fl_last_dev; __m.m_ino = fl_last_ino; __m.m_mode = fl_last_mode; __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __m }}; }})", path, cty(&rt), cty(&mt)), rt)
            }
            ("env::set_var" | "env::remove_var", _) => {
                let k = self.str_arg(Some(&args[0]))?;
                if n == "env::set_var" {
                    let v = self.str_arg(args.get(1))?;
                    (format!("((void)setenv({}, {}, 1))", k, v), Ty::Unit)
                } else {
                    (format!("((void)unsetenv({}))", k), Ty::Unit)
                }
            }
            ("process::id", 0) => ("((uint32_t)getpid())".into(), Ty::Int("u32")),
            ("thread::available_parallelism", 0) => {
                let rt = Ty::Res(Box::new(Ty::Int("usize")), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ long __n = sysconf(_SC_NPROCESSORS_ONLN); ({0}){{ .tag = 0, .u.ok = (uint64_t)(__n > 0 ? __n : 1) }}; }})", cty(&rt)), rt)
            }
            ("process::Command::new" | "Command::new", 1) if !self.g.funcs.contains_key(name) => {
                let p = self.flstr_arg(Some(&args[0]))?;
                let t = Ty::Named("FlCommand".into());
                self.use_ty(&t);
                self.use_ty(&Ty::Vec(Box::new(Ty::String)));
                (format!("({{ fl_str __p = {}; ({}){{ .m_prog = fl_str_from(__p.p, __p.len) }}; }})", p, cty(&t)), t)
            }
            // the unchecked forms: the bytes are trusted to be UTF-8, so the result is the bytes viewed as text
            ("str::from_utf8_unchecked" | "from_utf8_unchecked" | "str::from_utf8_unchecked_mut" | "from_utf8_unchecked_mut" | "String::from_utf8_unchecked" | "string::String::from_utf8_unchecked", 1) if !self.g.funcs.contains_key(n) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = self.deref_code(&c, &t);
                let (ptr, len) = match self.resolve(&t) {
                    Ty::Vec(_) | Ty::Ref(..) => (format!("(const char*)__b.p"), "__b.len".to_string()),
                    Ty::Array(_, k) => (format!("(const char*)__b.a"), k.to_string()),
                    other => return Err(format!("{} needs bytes, found {}", n, show(&other))),
                };
                if n.starts_with("String") {
                    (format!("({{ __typeof__({0}) __b = {0}; fl_str_from({1}, {2}); }})", c, ptr, len), Ty::String)
                } else {
                    (format!("({{ __typeof__({0}) __b = {0}; (fl_str){{ {1}, {2} }}; }})", c, ptr, len), Ty::Str)
                }
            }
            ("str::from_utf8" | "String::from_utf8" | "String::from_utf8_lossy" | "string::String::from_utf8" | "string::String::from_utf8_lossy", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                let (c, t) = self.deref_code(&c, &t);
                let (ptr, len) = match self.resolve(&t) {
                    Ty::Vec(_) | Ty::Ref(..) => (format!("(const char*)__b.p"), "__b.len".to_string()),
                    Ty::Array(_, k) => (format!("(const char*)__b.a"), k.to_string()),
                    other => return Err(format!("{} needs bytes, found {}", n, show(&other))),
                };
                let bind = format!("__typeof__({}) __b = {};", c, c);
                if n.ends_with("lossy") {
                    (format!("({{ {} fl_str_from({}, {}); }})", bind, ptr, len), Ty::String)
                } else {
                    let ok = if n.starts_with("str") { Ty::Str } else { Ty::String };
                    let rt = Ty::Res(Box::new(ok.clone()), Box::new(Ty::Named("Utf8Error".into())));
                    self.use_ty(&rt);
                    let val = if ok == Ty::Str { format!("((fl_str){{ {}, {} }})", ptr, len) } else { format!("fl_str_from({}, {})", ptr, len) };
                    (format!("({{ {} int __ok = fl_utf8_valid({}, {}); ({}){{ .tag = !__ok, .u.ok = __ok ? {} : ({}){{ 0 }} }}; }})", bind, ptr, len, cty(&rt), val, cty(&ok)), rt)
                }
            }
            ("fs::write", 2) => {
                let path = self.str_arg(Some(&args[0]))?;
                let (d, dt) = self.expr(&args[1], None)?;
                let d = self.as_flstr(&d, &dt)?;
                let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                (format!("({{ fl_str __d = {}; int __e = fl_write_file({}, __d.p, __d.len); __e ? ({2}){{ .tag = 1, .u.err = {{ __e }} }} : ({2}){{ .tag = 0 }}; }})", d, path, cty(&rt)), rt)
            }
            ("Rc::new" | "Arc::new" | "sync::Arc::new" | "rc::Rc::new", 1) => {
                // through RefCell::new / Cell::new (the cell is its contents)
                let mut inner_arg = &args[0];
                while let Expr::Call(f, _, a) = inner_arg {
                    if a.len() == 1 && matches!(f.as_str(), "RefCell::new" | "cell::RefCell::new") {
                        inner_arg = &a[0];
                    } else {
                        break;
                    }
                }
                let hint = match &exp {
                    // Rc<[T]> from an array: the array's elements are T, the caller unsizes it
                    Some(Ty::Rc(i) | Ty::Ref(i, _)) if matches!(self.resolve(i), Ty::Slice(_)) => match (self.resolve(i), inner_arg) {
                        (Ty::Slice(e), Expr::Array(xs)) => Some(Ty::Array(e, xs.len())),
                        _ => None,
                    },
                    Some(Ty::Rc(i) | Ty::Ref(i, _)) if !matches!(self.resolve(i), Ty::Dyn(_)) && !crate::emit::unsized_app(&self.deep(i)) => Some((**i).clone()),
                    _ => None,
                };
                let (c, t) = match &hint {
                    Some(h) => self.expr_coerce(&args[0], h)?,
                    None => self.expr(&args[0], None)?,
                };
                self.consume(&args[0], &t);
                self.use_ty(&t);
                (format!("({{ {0}* __b = fl_rc_alloc(sizeof({0}) ? sizeof({0}) : 1, _Alignof({0})); *__b = {1}; __b; }})", fty(&t), self.slot(c, &t)), Ty::Rc(Box::new(t)))
            }
            ("Rc::clone" | "Arc::clone", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                // a new owner of the same box: the count goes up
                if let Ty::Ref(i, _) = self.resolve(&t) {
                    if let Ty::Rc(_) = self.resolve(&i) {
                        let rt = self.resolve(&i);
                        return Ok(Some((self.rc_clone_code(&format!("(*{})", c), &rt), rt)));
                    }
                }
                if let Ty::Rc(_) = self.resolve(&t) {
                    let rt = self.resolve(&t);
                    return Ok(Some((self.rc_clone_code(&c, &rt), rt)));
                }
                match self.resolve(&t) {
                    Ty::Ref(i, _) if matches!(self.resolve(&i), Ty::Ref(..)) => (format!("(*{})", c), self.resolve(&i)),
                    other => (c, other),
                }
            }
            ("Rc::ptr_eq" | "Arc::ptr_eq", 2) => {
                let (a, at) = self.expr(&args[0], None)?;
                let (b, bt) = self.expr(&args[1], None)?;
                let (a, at) = match self.resolve(&at) { Ty::Ref(i, _) => (format!("(*{})", a), self.resolve(&i)), t => (a, t) };
                let (b, bt) = match self.resolve(&bt) { Ty::Ref(i, _) => (format!("(*{})", b), self.resolve(&i)), t => (b, t) };
                let pa = self.rc_box_ptr("__pa", &at);
                let pb = self.rc_box_ptr("__pb", &bt);
                (format!("({{ __auto_type __pa = {}; __auto_type __pb = {}; (void*)({}) == (void*)({}); }})", a, b, pa, pb), Ty::Bool)
            }
            ("Mutex::new" | "RwLock::new" | "sync::Mutex::new" | "sync::RwLock::new", 1) => {
                let hint = match &exp {
                    Some(Ty::App(n, a)) if n == "Mutex" => Some(a[0].clone()),
                    _ => None,
                };
                let (c, t) = match &hint {
                    Some(h) => self.expr_coerce(&args[0], h)?,
                    None => self.expr(&args[0], None)?,
                };
                self.consume(&args[0], &t);
                let mt = Ty::App("Mutex".into(), vec![t]);
                self.use_ty(&mt);
                (format!("(({}){{ .m_lk = 0, .m_val = {} }})", cty(&mt), c), mt)
            }
            (_, 2) if n.ends_with("::from_str_radix") && matches!(n.trim_end_matches("::from_str_radix"), "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize") => {
                let tn = n.trim_end_matches("::from_str_radix");
                let it = Ty::Int(Box::leak(tn.to_string().into_boxed_str()));
                let sarg = self.flstr_arg(Some(&args[0]))?;
                let (radix, _) = self.expr_coerce(&args[1], &Ty::Int("u32"))?;
                let bits = int_bits(&it);
                let (maxpos, maxneg) = if signed(&it) {
                    (format!("(((unsigned __int128)1 << {}) - 1)", bits - 1), format!("((unsigned __int128)1 << {})", bits - 1))
                } else {
                    (if bits == 128 { "(~(unsigned __int128)0)".to_string() } else { format!("(((unsigned __int128)1 << {}) - 1)", bits) }, "0".to_string())
                };
                let rt = Ty::Res(Box::new(it.clone()), Box::new(Ty::Named("ParseIntError".into())));
                self.use_ty(&rt);
                let itc = cty(&it);
                (format!("({{ fl_parsed_r __p = fl_parse_radix({}, {}, {}, {}); ({}){{ .tag = !__p.ok, .u.ok = __p.neg ? ({})(0 - __p.v) : ({})__p.v }}; }})", sarg, radix, maxpos, maxneg, cty(&rt), itc, itc), rt)
            }
            ("LazyLock::new" | "LazyCell::new" | "sync::LazyLock::new" | "cell::LazyCell::new", 1) => {
                // the value its initializer produces (a static's initializer is deferred to first use by static_defs)
                let want = exp.clone().unwrap_or_else(|| self.new_var());
                return match &args[0] {
                    Expr::Closure(ps, body) if ps.is_empty() => Ok(Some(self.expr_coerce(body, &want)?)),
                    Expr::Var(path) if self.lookup(path).is_none() => Ok(Some(self.expr_coerce(&Expr::Call(path.clone(), vec![], vec![]), &want)?)),
                    other => {
                        let f = self.callable(other)?;
                        let (c, t) = self.invoke(&f, vec![])?;
                        self.unify(&want, &t, "LazyLock initializer")?;
                        Ok(Some((c, t)))
                    }
                };
            }
            ("LazyLock::force" | "LazyCell::force" | "sync::LazyLock::force" | "cell::LazyCell::force", 1) => return Ok(Some(self.expr(&args[0], exp.as_ref())?)),
            ("OnceLock::new" | "OnceCell::new" | "sync::OnceLock::new" | "cell::OnceCell::new", 0) => {
                let el = match &exp {
                    Some(Ty::App(n, a)) if n == "OnceLock" => a[0].clone(),
                    _ => self.new_var(),
                };
                let t = Ty::App("OnceLock".into(), vec![el.clone()]);
                self.use_ty(&t);
                let ot = Ty::Opt(Box::new(el));
                self.use_ty(&ot);
                (format!("(({}){{ .m_v = {} }})", cty(&t), opt_none(&cty(&ot))), t)
            }
            ("AtomicPtr::new" | "sync::atomic::AtomicPtr::new", 1) => {
                let t = match &exp {
                    Some(t @ Ty::Ptr(..)) => t.clone(),
                    _ => Ty::Ptr(Box::new(self.new_var()), true),
                };
                return Ok(Some(self.expr_coerce(&args[0], &t)?));
            }
            ("AtomicBool::new" | "AtomicUsize::new" | "AtomicIsize::new" | "AtomicU64::new" | "AtomicI64::new" | "AtomicU32::new" | "AtomicI32::new" | "AtomicU16::new" | "AtomicI16::new" | "AtomicU8::new" | "AtomicI8::new" | "atomic::AtomicBool::new" | "atomic::AtomicUsize::new" | "atomic::AtomicIsize::new" | "atomic::AtomicU64::new" | "atomic::AtomicI64::new" | "atomic::AtomicU32::new" | "atomic::AtomicI32::new" | "atomic::AtomicU16::new" | "atomic::AtomicI16::new" | "atomic::AtomicU8::new" | "atomic::AtomicI8::new" | "sync::atomic::AtomicBool::new" | "sync::atomic::AtomicUsize::new" | "sync::atomic::AtomicIsize::new" | "sync::atomic::AtomicU64::new" | "sync::atomic::AtomicI64::new" | "sync::atomic::AtomicU32::new" | "sync::atomic::AtomicI32::new" | "sync::atomic::AtomicU16::new" | "sync::atomic::AtomicI16::new" | "sync::atomic::AtomicU8::new" | "sync::atomic::AtomicI8::new" | "std::sync::atomic::AtomicBool::new" | "std::sync::atomic::AtomicUsize::new" | "std::sync::atomic::AtomicIsize::new" | "std::sync::atomic::AtomicU64::new" | "std::sync::atomic::AtomicI64::new" | "std::sync::atomic::AtomicU32::new" | "std::sync::atomic::AtomicI32::new" | "std::sync::atomic::AtomicU16::new" | "std::sync::atomic::AtomicI16::new" | "std::sync::atomic::AtomicU8::new" | "std::sync::atomic::AtomicI8::new" | "core::sync::atomic::AtomicBool::new" | "core::sync::atomic::AtomicUsize::new" | "core::sync::atomic::AtomicIsize::new" | "core::sync::atomic::AtomicU64::new" | "core::sync::atomic::AtomicI64::new" | "core::sync::atomic::AtomicU32::new" | "core::sync::atomic::AtomicI32::new" | "core::sync::atomic::AtomicU16::new" | "core::sync::atomic::AtomicI16::new" | "core::sync::atomic::AtomicU8::new" | "core::sync::atomic::AtomicI8::new", 1) => {
                let t = match n.rsplit("::").nth(1).unwrap_or("") {
                    "AtomicBool" => Ty::Bool,
                    "AtomicU16" => Ty::Int("u16"),
                    "AtomicI16" => Ty::Int("i16"),
                    "AtomicU8" => Ty::Int("u8"),
                    "AtomicI8" => Ty::Int("i8"),
                    "AtomicIsize" => Ty::Int("isize"),
                    "AtomicU64" => Ty::Int("u64"),
                    "AtomicI64" => Ty::Int("i64"),
                    "AtomicU32" => Ty::Int("u32"),
                    "AtomicI32" => Ty::Int("i32"),
                    _ => Ty::Int("usize"),
                };
                return Ok(Some(self.expr_coerce(&args[0], &t)?));
            }
            ("RefCell::new" | "cell::RefCell::new", 1) => {
                let (c, t) = match &exp {
                    Some(e) => self.expr_coerce(&args[0], &e.clone())?,
                    None => self.expr(&args[0], None)?,
                };
                self.consume(&args[0], &t);
                return Ok(Some((c, t)));
            }
            ("Cell::from_mut" | "cell::Cell::from_mut", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                let rt = self.deep(&t);
                let inner = match &rt {
                    Ty::Ref(i, _) => (**i).clone(),
                    _ => return Err("Cell::from_mut needs a &mut reference".into()),
                };
                let ct = Ty::Ref(Box::new(Ty::App("Cell".into(), vec![inner.clone()])), false);
                self.use_ty(&ct);
                if matches!(inner, Ty::Slice(_)) {
                    let tmp = self.fresh("cm");
                    (format!("({{ {} {} = {}; ({}){{ (void*){}.p, {}.len }}; }})", cty(&rt), tmp, c, cty(&ct), tmp, tmp), ct)
                } else {
                    (format!("(({})({}))", cty(&ct), c), ct)
                }
            }
            ("FromIterator::from_iter" | "iter::FromIterator::from_iter" | "Vec::from_iter", 1) if !self.g.funcs.contains_key(name) => {
                return self.method(&args[0], "collect", &[], &[], expect).map(Some);
            }
            ("Box::pin", 1) => {
                let (c, t) = self.expr(&args[0], None)?;
                let t = self.deep(&t);
                let bt = Ty::Boxed(Box::new(t.clone()));
                let pt = Ty::App("Pin".into(), vec![bt.clone()]);
                self.use_ty(&t);
                self.use_ty(&pt);
                let bx = if matches!(t, Ty::Unit) {
                    format!("({{ (void)({}); (void*)&fl_unit; }})", c)
                } else {
                    format!("({{ {0}* __b = malloc(sizeof *__b); *__b = {1}; __b; }})", cty(&t), c)
                };
                (format!("(({}){{ .m_pointer = {} }})", cty(&pt), bx), pt)
            }
            ("Box::new", 1) if matches!(&exp, Some(Ty::FnBox(..))) => {
                let w = exp.clone().unwrap();
                return Ok(Some(self.expr_coerce(&args[0], &w)?));
            }
            ("Box::new", 1) if matches!(&exp, Some(Ty::Vec(_))) => {
                // Box<[T]> (represented as Vec<T>) from an array
                let w = exp.clone().unwrap();
                let (c, t) = self.expr(&args[0], None)?;
                if let Some(c2) = self.array_to_vec(&c, &t, &w)? {
                    return Ok(Some((c2, w)));
                }
                self.unify(&w, &t, "value")?;
                (c, t)
            }
            ("Box::new", 1) => {
                let hint = match &exp {
                    Some(Ty::Boxed(i)) if !matches!(**i, Ty::Dyn(_)) && !crate::emit::unsized_app(&self.deep(i)) => Some((**i).clone()),
                    _ => None,
                };
                let hint = hint.or_else(|| targs.first().map(|t| self.src_ty(t)));
                let (c, t) = match &hint {
                    Some(h) => self.expr_coerce(&args[0], h)?,
                    None => self.expr(&args[0], None)?,
                };
                self.consume(&args[0], &t);
                let bt = Ty::Boxed(Box::new(t.clone()));
                self.use_ty(&t);
                (format!("({{ {0}* __b = fl_alloc(sizeof({0}), _Alignof({0})); *__b = {1}; __b; }})", fty(&t), self.slot(c, &t)), bt)
            }
            ("mem::size_of" | "size_of" | "mem::align_of" | "align_of", 0) if !self.g.funcs.contains_key(name) => {
                let t = targs.first().cloned().ok_or("size_of needs a type: size_of::<T>()")?;
                let t = self.deep(&t);
                self.use_ty(&t);
                let k = if n.ends_with("align_of") { "_Alignof" } else { "sizeof" };
                if let Some((sz, al, _)) = rust_layout(&t, self.g) {
                    return Ok(Some((format!("((uint64_t){})", if k == "sizeof" { sz } else { al }), Ty::Int("usize"))));
                }
                (if matches!(t, Ty::Unit | Ty::Never) { "((uint64_t)0)".to_string() } else { format!("((uint64_t){}({}))", k, cty(&t)) }, Ty::Int("usize"))
            }
            ("mem::size_of_val" | "size_of_val" | "mem::align_of_val", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = if let Some(ta) = targs.first() {
                    let want = Ty::Ref(Box::new(self.src_ty(ta)), false);
                    self.expr_coerce(&args[0], &want)?
                } else {
                    self.expr(&args[0], None)?
                };
                if let Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) = self.resolve(&t) {
                    if let Ty::Dyn(tr) = self.resolve(&i) {
                        // the vtable keeps the concrete size and alignment after its drop entry
                        let k = self.dyn_drop_index(&tr) + if n.ends_with("align_of_val") { 2 } else { 1 };
                        return Ok(Some((format!("((uint64_t)(uintptr_t)({}).vt[{}])", c, k), Ty::Int("usize"))));
                    }
                }
                // an unsized struct: its sized prefix, then the tail the fat pointer describes
                if let Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Ptr(i, _) = self.resolve(&t) {
                    let it = self.deep(&i);
                    if crate::emit::unsized_app(&it) {
                        self.use_ty(&Ty::Ref(Box::new(it.clone()), false));
                        let (sz, al) = self.unsized_size_align(&c, &it)?;
                        return Ok(Some((if n.ends_with("align_of_val") { al } else { sz }, Ty::Int("usize"))));
                    }
                }
                let t = match self.resolve(&t) {
                    Ty::Ref(i, _) => *i,
                    t => t,
                };
                let t = self.deep(&t);
                let t = self.closure_as_captures(&t);
                if let Some((sz, al, _)) = rust_layout(&t, self.g) {
                    return Ok(Some((format!("((uint64_t){})", if n.ends_with("align_of_val") { al } else { sz }), Ty::Int("usize"))));
                }
                (if matches!(t, Ty::Unit) { "((uint64_t)0)".into() } else { format!("((uint64_t)sizeof({}))", cty(&t)) }, Ty::Int("usize"))
            }
            ("mem::transmute" | "transmute", 1) => {
                let (c, from) = self.expr(&args[0], None)?;
                let to = targs.get(1).cloned().or_else(|| exp.clone()).ok_or("transmute needs a target type")?;
                let to = self.resolve(&to);
                self.use_ty(&to);
                (format!("({{ union {{ {} a; {} b; }} __u; __u.a = {}; __u.b; }})", fty(&self.resolve(&from)), fty(&to), self.slot(c, &from)), to)
            }
            ("mem::zeroed" | "zeroed" | "mem::uninitialized", 0) => {
                // no type to go by (`unsafe { mem::zeroed() }` as a statement): it is () there
                // nothing to go by yet: a later use decides (`let mut res = zeroed(); .. &mut res as *mut [T; N]`), else ()
                let t = targs.first().cloned().or_else(|| exp.clone()).unwrap_or_else(|| self.new_var());
                if matches!(self.resolve(&t), Ty::Unit) {
                    return Ok(Some(("((void)0)".to_string(), Ty::Unit)));
                }
                let t = self.resolve(&t);
                self.use_ty(&t);
                (format!("({{ {0} __z; memset(&__z, 0, sizeof __z); __z; }})", fty(&t)), t)
            }
            ("mem::forget" | "forget", 1) if !self.g.funcs.contains_key(name) => {
                let (c, t) = self.expr(&args[0], None)?;
                self.consume(&args[0], &t);
                (format!("({{ (void)({}); }})", c), Ty::Unit)
            }
            ("UnsafeCell::new" | "cell::UnsafeCell::new" | "hint::black_box" | "black_box" | "convert::identity" | "identity", 1) if !self.g.funcs.contains_key(name) => return Ok(Some(match &exp {
                Some(e) => self.expr_coerce(&args[0], &e.clone())?,
                None => self.expr(&args[0], None)?,
            })),
            ("__offset_of", 1) => {
                let t = self.src_ty(&targs[0]);
                self.use_ty(&t);
                let Expr::Str(path) = &args[0] else { return Err("offset_of! needs a field path".into()) };
                // the offset rustc gives the field (its own field order), where that layout is modelled
                let mut cur = self.deep(&t);
                let mut total = Some(0u64);
                for f in path.split('.') {
                    let idx = match &cur {
                        Ty::Tuple(_) => f.parse::<usize>().ok(),
                        _ => crate::emit::struct_fields(self.g, &cur).and_then(|(fs, _)| fs.iter().position(|x| x.0 == f)),
                    };
                    let next = match (&cur, idx) {
                        (Ty::Tuple(ts), Some(i)) => ts.get(i).cloned(),
                        (_, Some(i)) => crate::emit::struct_fields(self.g, &cur).and_then(|(fs, _)| fs.get(i).map(|x| x.1.clone())),
                        _ => None,
                    };
                    match (crate::emit::rust_offsets(&cur, self.g), idx, next) {
                        (Some(offs), Some(i), Some(nt)) if i < offs.len() => {
                            total = total.map(|x| x + offs[i]);
                            cur = self.deep(&nt);
                        }
                        _ => {
                            total = None;
                            break;
                        }
                    }
                }
                if let Some(off) = total {
                    return Ok(Some((format!("((uint64_t){}ULL)", off), Ty::Int("usize"))));
                }
                let fields: Vec<String> = path.split('.').map(|f| format!("m_{}", f)).collect();
                // an unsized struct's storage holds its sized prefix
                let ct = if crate::emit::unsized_app(&self.deep(&t)) { format!("struct {}", crate::emit::unsized_store(&self.deep(&t))) } else { cty(&t) };
                (format!("((uint64_t)__builtin_offsetof({}, {}))", ct, fields.join(".")), Ty::Int("usize"))
            }
            ("__repeat_array", 2) if matches!(&args[1], Expr::Var(v) if v == "_") => {
                // `[x; _]`: the length comes from the array type the context settles; the code reads it off the
                // type (sizeof) once that is known
                let hint = match exp.clone().map(|t| self.resolve(&t)) {
                    Some(Ty::Array(e, _) | Ty::ArrayN(e, _)) => Some(*e),
                    _ => None,
                };
                let (xc, xt) = match &hint {
                    Some(h) => self.expr_coerce(&args[0], h)?,
                    None => self.expr(&args[0], None)?,
                };
                if let Some(Ty::Array(_, n)) = exp.clone().map(|t| self.resolve(&t)) {
                    let t = Ty::Array(Box::new(xt.clone()), n);
                    self.use_ty(&t);
                    let cl = self.clone_code("__x", &xt)?;
                    return Ok(Some((format!("({{ {0} __r; {1} __x = {2}; for (uint64_t __k = 0; __k < {3}; __k++) __r.a[__k] = {4}; __r; }})", cty(&t), fty(&xt), self.slot(xc.clone(), &xt), n, cl), t)));
                }
                let v = self.new_var();
                let shape = Ty::ArrayN(Box::new(xt.clone()), Box::new(self.new_var()));
                self.unify(&v, &shape, "array repeat")?;
                if let Some(e) = exp.clone() {
                    self.unify(&e, &v, "array repeat")?;
                }
                self.used.push(v.clone());
                let cl = self.clone_code("__x", &xt)?;
                (format!("({{ {0} __r; {1} __x = {2}; for (uint64_t __k = 0; __k < sizeof __r.a / sizeof __r.a[0]; __k++) __r.a[__k] = {3}; __r; }})", cty(&v), fty(&xt), self.slot(xc.clone(), &xt), cl), v)
            }
            ("__repeat_array", 2) => {
                let (xc, xt) = self.expr(&args[0], None)?;
                let (nc, _) = self.expr_coerce(&args[1], &Ty::Int("usize"))?;
                let n = match self.resolve(&self.sub.get(match &args[1] { Expr::Var(v) => v.as_str(), _ => "" }).cloned().unwrap_or(Ty::Unit)) {
                    Ty::Named(k) if k.starts_with('#') => k[1..].parse::<usize>().ok(),
                    _ => match &args[1] { Expr::Int(t) => t.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().ok(), _ => None },
                };
                let n = n.or_else(|| self.const_int(&args[1]).filter(|k| *k >= 0).map(|k| k as usize));
                let n = match n {
                    Some(n) => n,
                    None => match exp.clone() {
                        Some(Ty::Array(_, n)) => n,
                        _ => return Err("an array repeat length must be known at compile time".into()),
                    },
                };
                let t = Ty::Array(Box::new(xt.clone()), n);
                self.use_ty(&t);
                let cl = self.clone_code("__x", &xt)?;
                (format!("({{ {0} __r; {1} __x = {2}; (void)({3}); for (uint64_t __k = 0; __k < {4}; __k++) __r.a[__k] = {5}; __r; }})", cty(&t), fty(&xt), self.slot(xc.clone(), &xt), nc, n, cl), t)
            }
            ("swap", 2) if !self.g.funcs.contains_key(name) => return self.std_call("mem::swap", targs, args, expect),
            ("replace", 2) if !self.g.funcs.contains_key(name) => return self.std_call("mem::replace", targs, args, expect),
            ("take", 1) if !self.g.funcs.contains_key(name) => return self.std_call("mem::take", targs, args, expect),
            ("mem::swap", 2) => {
                let (a, at) = self.expr(&args[0], None)?;
                let (b, bt) = self.expr(&args[1], Some(&at))?;
                self.unify(&at, &bt, "mem::swap")?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, true) => *i,
                    _ => return Err("mem::swap needs two &mut".into()),
                };
                (format!("({{ {0}* __a = {1}; {0}* __b = {2}; {0} __t = *__a; *__a = *__b; *__b = __t; }})", cty(&inner), a, b), Ty::Unit)
            }
            ("mem::replace", 2) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, true) => *i,
                    _ => return Err("mem::replace needs a &mut".into()),
                };
                let (b, _) = self.expr_coerce(&args[1], &inner)?;
                (format!("({{ {0}* __a = {1}; {0} __o = *__a; *__a = {2}; __o; }})", cty(&inner), a, b), inner)
            }
            ("mem::take", 1) => {
                let (a, at) = self.expr(&args[0], None)?;
                let inner = match self.resolve(&at) {
                    Ty::Ref(i, true) => *i,
                    _ => return Err("mem::take needs a &mut".into()),
                };
                let d = self.default_code(&inner)?;
                (format!("({{ {0}* __a = {1}; {0} __o = *__a; *__a = {2}; __o; }})", cty(&inner), a, d), inner)
            }
            ("Default::default", 0) => {
                match exp.clone().filter(|t| !matches!(self.resolve(t), Ty::Var(_))) {
                    Some(t) => (self.default_code(&t)?, t),
                    None => {
                        // the type comes from a later use (`[("a", Default::default()), (&s, &s)]`)
                        let t = exp.clone().unwrap_or_else(|| self.new_var());
                        self.n += 1;
                        let ph = format!("__FLDEFAULT{}__", self.n);
                        self.pending_defaults.push((ph.clone(), t.clone()));
                        (ph, t)
                    }
                }
            }
            ("char::from", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u8"))?;
                (format!("((uint32_t)({}))", c), Ty::Char)
            }
            ("char::from_u32", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                let t = Ty::Opt(Box::new(Ty::Char));
                self.use_ty(&t);
                (format!("({{ uint32_t __c = {}; {}; }})", c, opt_of(&cty(&t), "__c < 0x110000 && (__c < 0xD800 || __c > 0xDFFF)", "__c")), t)
            }
            ("char::from_u32_unchecked", 1) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                (format!("((uint32_t)({}))", c), Ty::Char)
            }
            ("str::from_utf8_unchecked", 1) | ("str::from_utf8_unchecked_mut", 1) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                self.use_ty(&st);
                let (c, _) = self.expr_coerce(&args[0], &st)?;
                (format!("({{ {} __b = {}; (fl_str){{ (const char*)__b.p, __b.len }}; }})", cty(&st), c), Ty::Str)
            }
            ("char::from_digit", 2) => {
                let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                let (r, _) = self.expr_coerce(&args[1], &Ty::Int("u32"))?;
                let t = Ty::Opt(Box::new(Ty::Char));
                self.use_ty(&t);
                (format!("({{ uint32_t __d = {}, __r = {}; {}; }})", c, r, opt_of(&cty(&t), "__d < __r", "__d < 10 ? '0' + __d : 'a' + __d - 10")), t)
            }
            (_, 1) if matches!(n.rsplit_once("::").map(|p| p.1), Some("from_be_bytes" | "from_le_bytes" | "from_ne_bytes")) && matches!(n.split("::").next(), Some("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "i128" | "u128")) => {
                let tn = n.split("::").next().unwrap();
                let t = Ty::Int(Box::leak(tn.to_string().into_boxed_str()));
                let nb = (int_bits(&t) / 8) as usize;
                let at = Ty::Array(Box::new(Ty::Int("u8")), nb);
                let (a, _) = self.expr_coerce(&args[0], &at)?;
                let idx = if n.ends_with("from_be_bytes") { format!("{} - 1 - __k", nb) } else { "__k".to_string() };
                (format!("({{ {0} __a = {1}; fl_u128 __v = 0; for (int __k = 0; __k < {2}; __k++) __v |= (fl_u128)__a.a[{3}] << (8 * __k); ({4})__v; }})", cty(&at), a, nb, idx, cty(&t)), t)
            }
            ("f64::from_bits" | "f32::from_bits", 1) => {
                if n.starts_with("f32") {
                    let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u32"))?;
                    (format!("({{ uint32_t __u = {}; float __f; memcpy(&__f, &__u, 4); __f; }})", c), Ty::Float("f32"))
                } else {
                    let (c, _) = self.expr_coerce(&args[0], &Ty::Int("u64"))?;
                    (format!("({{ uint64_t __u = {}; double __f; memcpy(&__f, &__u, 8); __f; }})", c), Ty::Float("f64"))
                }
            }
            (_, 1) if (n.ends_with("::try_from") || n == "TryFrom::try_from") && (n == "TryFrom::try_from" || matches!(n.split("::").next(), Some("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize"))) => {
                let to = if n == "TryFrom::try_from" {
                    match &exp {
                        Some(Ty::Res(o, _)) if self.resolve(o).is_int() => self.resolve(o),
                        _ => return Ok(None),
                    }
                } else {
                    Ty::Int(Box::leak(n.split("::").next().unwrap().to_string().into_boxed_str()))
                };
                return self.int_try_from(&args[0], &to).map(Some);
            }
            // `usize::from(x)` for a primitive x is std's From even when a crate's own trait also defines
            // `usize::from` (num-traits' NumCast::from -> Option<usize>): no crate can impl From<u8> for usize, and
            // the other trait is only reachable where it is imported, which flattened code no longer shows
            (_, 1) if n.ends_with("::from") && matches!(n.split("::").next(), Some("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "i128" | "u128" | "f64" | "f32"))
                && (!self.g.funcs.contains_key(n) || STD_FROM_OK.with(|c| c.get()) && matches!(self.peek_ty(&args[0]).map(|t| { let t = self.deref_code("", &t).1; self.resolve(&t) }), Some(Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char))) => {
                let tn = n.split("::").next().unwrap();
                let t = if tn.starts_with('f') { Ty::Float(if tn == "f32" { "f32" } else { "f64" }) } else { Ty::Int(Box::leak(tn.to_string().into_boxed_str())) };
                let (c, _) = self.expr(&args[0], None)?;
                (format!("(({})({}))", cty(&t), c), t)
            }
            _ => {
                if let Some(tn) = n.strip_suffix("::default") {
                    if args.is_empty() && !self.g.funcs.contains_key(name) {
                        let t = match tn {
                            "array" | "slice" => {
                                let raw = targs.first().cloned().or_else(|| exp.clone()).unwrap_or_else(|| self.new_var());
                                self.src_ty(&raw)
                            }
                            "String" => Ty::String,
                            "Vec" => targs.first().cloned().map(|t| self.src_ty(&t)).or_else(|| exp.clone()).unwrap_or_else(|| Ty::Vec(Box::new(self.new_var()))),
                            "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => Ty::Int(Box::leak(tn.to_string().into_boxed_str())),
                            "f32" | "f64" => Ty::Float(if tn == "f32" { "f32" } else { "f64" }),
                            "bool" => Ty::Bool,
                            "char" => Ty::Char,
                            "str" => Ty::Str,
                            _ => return Ok(None),
                        };
                        if has_var(&self.deep(&t)) {
                            self.n += 1;
                            let ph = format!("__FLDEFAULT{}__", self.n);
                            self.pending_defaults.push((ph.clone(), t.clone()));
                            return Ok(Some((ph, t)));
                        }
                        return Ok(Some((self.default_code(&t)?, t)));
                    }
                }
                return Ok(None);
            }
        }))
    }

    pub fn needs_drop_ty(&self, t: &Ty, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        match self.deep(t) {
            Ty::String | Ty::Vec(_) | Ty::Boxed(_) | Ty::Map(..) | Ty::Set(..) | Ty::Rc(_) | Ty::Weak(_) | Ty::FnBox(..) => true,
            Ty::Opt(i) | Ty::Array(i, _) => self.needs_drop_ty(&i, depth + 1),
            Ty::Tuple(ts) => ts.iter().any(|x| self.needs_drop_ty(x, depth + 1)),
            Ty::Res(a, b) => self.needs_drop_ty(&a, depth + 1) || self.needs_drop_ty(&b, depth + 1),
            Ty::Named(n) | Ty::App(n, _) => {
                if self.g.impls.contains(&(n.clone(), "Drop".into())) {
                    return true;
                }
                if let Some(d) = self.g.structs.get(&n) {
                    if d.union {
                        return false;
                    }
                    let t2 = self.deep(t);
                    return struct_fields(self.g, &t2).map_or(false, |(fs, _)| fs.iter().any(|(_, ft)| self.needs_drop_ty(ft, depth + 1)));
                }
                if let Some(e) = self.g.enums.get(&n) {
                    return e.variants.iter().any(|v| v.1.iter().any(|(_, ft)| !matches!(ft, Ty::Param(_)) && self.needs_drop_ty(ft, depth + 1)));
                }
                false
            }
            _ => false,
        }
    }

    // checked integer conversion: Result<to, TryFromIntError>
    pub fn int_try_from(&mut self, a: &Expr, to: &Ty) -> R<(String, Ty)> {
        let (c, ft) = self.expr(a, None)?;
        self.int_try_code(&c, &ft, to)
    }

    pub fn int_try_code(&mut self, c: &str, ft: &Ty, to: &Ty) -> R<(String, Ty)> {
        let (c, ft) = self.deref_code(c, ft);
        let ft = self.deep(&ft);
        let rt = Ty::Res(Box::new(to.clone()), Box::new(Ty::Named("TryFromIntError".into())));
        self.use_ty(&rt);
        let bits = crate::emit::int_bits(to);
        let (lo, hi) = if crate::emit::signed(to) {
            (format!("(-(__int128)1 << {})", bits - 1), format!("(((__int128)1 << {}) - 1)", bits - 1))
        } else {
            ("(__int128)0".to_string(), format!("(((__int128)1 << {}) - 1)", bits))
        };
        let v = if crate::emit::signed(&ft) { "(__int128)(int64_t)__x" } else { "(__int128)(uint64_t)__x" };
        Ok((format!("({{ {0} __x = {1}; __int128 __w = {2}; (__w >= {3} && __w <= {4}) ? ({5}){{ .tag = 0, .u.ok = ({6})__x }} : ({5}){{ .tag = 1 }}; }})", cty(&ft), c, v, lo, hi, cty(&rt), cty(to)), rt))
    }

    pub fn default_code(&mut self, t: &Ty) -> R<String> {
        // Rc<T> / Arc<T> / Box<T>: a fresh allocation holding T's default
        if let Ty::Rc(inner) = self.resolve(t) {
            let d = self.default_code(&inner)?;
            let it = self.resolve(&inner);
            self.use_ty(&it);
            return Ok(format!("({{ {0}* __rc = fl_rc_alloc(sizeof({0}) ? sizeof({0}) : 1, _Alignof({0})); *__rc = {1}; __rc; }})", fty(&it), d));
        }
        if let Ty::Weak(_) = self.resolve(t) {
            let wt = self.resolve(t);
            self.use_ty(&wt);
            return Ok(format!("(({})0)", cty(&wt)));
        }
        if let Ty::Boxed(inner) = self.raw(t) {
            if !matches!(self.resolve(&inner), Ty::Dyn(_) | Ty::Slice(_) | Ty::Str) {
                let d = self.default_code(&inner)?;
                let it = self.resolve(&inner);
                self.use_ty(&it);
                return Ok(format!("({{ {0}* __b = fl_alloc(sizeof({0}), _Alignof({0})); *__b = {1}; __b; }})", fty(&it), d));
            }
        }
        let t = self.resolve(t);
        self.use_ty(&t);
        Ok(match &t {
            Ty::Int(_) | Ty::Char => format!("(({})0)", cty(&t)),
            Ty::Float(_) => "0.0".into(),
            Ty::Bool => "false".into(),
            Ty::String => "fl_str_new()".into(),
            Ty::Str => "((fl_str){ \"\", 0ULL })".into(),
            Ty::Ref(i, _) if matches!(self.resolve(i), Ty::Slice(_)) => {
                let Ty::Slice(e) = self.resolve(i) else { unreachable!() };
                let al = rust_layout(&self.deep(&e), self.g).map(|l| l.1.to_string()).unwrap_or_else(|| format!("_Alignof({})", fty(&e)));
                format!("(({}){{ .p = ({}*)(uintptr_t)({}), .len = 0 }})", cty(&t), fty(&e), al)
            }
            Ty::Map(..) | Ty::Set(..) => format!("(({}){{ 0 }})", cty(&t)),
            Ty::Vec(_) | Ty::Opt(_) | Ty::Array(..) | Ty::Tuple(_) => {
                if let Ty::Tuple(ts) = &t {
                    let mut parts = Vec::new();
                    for (k, x) in ts.iter().enumerate() {
                        parts.push(format!(".m_{} = {}", k, self.default_code(x)?));
                    }
                    format!("(({}){{ {} }})", cty(&t), parts.join(", "))
                } else if let Ty::Array(e, n) = &t {
                    let d = self.default_code(e)?;
                    format!("({{ {0} __a; for (uint64_t __k = 0; __k < {1}; __k++) __a.a[__k] = {2}; __a; }})", cty(&t), n, d)
                } else {
                    format!("(({}){{ 0 }})", cty(&t))
                }
            }
            Ty::Boxed(i) => {
                let it = self.resolve(i);
                self.use_ty(&it);
                let d = self.default_code(&it)?;
                format!("({{ {0}* __b = malloc(sizeof *__b); *__b = {1}; __b; }})", cty(&it), d)
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some((fname_, args)) = self.resolve_method(&t, "default")? {
                    let cname = self.request(&fname_, &args);
                    return Ok(format!("{}()", cname));
                }
                let (fs, _) = struct_fields(self.g, &t).ok_or_else(|| format!("{} has no Default", show(&t)))?;
                let mut parts = Vec::new();
                for (f, ft) in &fs {
                    parts.push(format!(".m_{} = {}", f, self.default_code(ft)?));
                }
                if parts.is_empty() {
                    parts.push("._unit = 0".into());
                }
                format!("(({}){{ {} }})", cty(&t), parts.join(", "))
            }
            _ => return Err(format!("{} has no Default", show(&self.deep(&t)))),
        })
    }

    pub fn callable_pub(&mut self, e: &Expr) -> R<Callable> {
        self.callable(e)
    }
    pub fn invoke_pub(&mut self, c: &Callable, args: Vec<(String, Ty)>) -> R<(String, Ty)> {
        self.invoke(c, args)
    }
    pub fn call_fn_pub(&mut self, name: &str, gargs: Vec<Ty>, recv: Option<(String, Ty, bool)>, args: &[Expr]) -> R<(String, Ty)> {
        self.call_fn(name, gargs, recv, args, None)
    }

    // ---- closures, expanded inline at the call site
    fn callable(&mut self, e: &Expr) -> R<Callable> {
        match e {
            Expr::Closure(ps, body) => {
                self.closures.push((ps.clone(), (**body).clone()));
                self.name_new_closure(self.closures.len() - 1);
                Ok(Callable::Closure(self.closures.len() - 1))
            }
            Expr::Var(n) => match self.lookup(n) {
                Some((t @ (Ty::FnPtr(..) | Ty::FnBox(..)), code)) => Ok(Callable::Value(code, t)),
                Some((Ty::Closure(id), env)) if id >= GLOBAL_CLOSURE => Ok(Callable::Global(id - GLOBAL_CLOSURE, env)),
                Some((Ty::Closure(id), _)) => Ok(Callable::Closure(id)),
                Some(_) => Err(format!("`{}` is not callable", n)),
                None => Ok(Callable::Path(n.clone())),
            },
            _ => Err("expected a closure or function name".into()),
        }
    }

    // call `c` on already-evaluated arguments
    fn invoke(&mut self, c: &Callable, args: Vec<(String, Ty)>) -> R<(String, Ty)> {
        match c {
            Callable::Closure(id) => self.apply_closure(*id, args),
            Callable::Global(gid, env) => self.apply_global(*gid, env, args),
            Callable::Value(code, t) => {
                self.scopes.push(vec![]);
                let mut names = Vec::new();
                let mut pre = String::new();
                for (k, (c, at)) in args.iter().enumerate() {
                    let cn = self.fresh("va");
                    pre.push_str(&format!("{} {} = {}; ", cty(at), cn, c));
                    let nm = format!("__varg{}_{}", k, self.n);
                    self.scopes.last_mut().unwrap().push((nm.clone(), at.clone(), cn));
                    names.push(Expr::Var(nm));
                }
                let r = self.call_value(code, t, &names);
                self.scopes.pop();
                let (c, t) = r?;
                Ok((format!("({{ {}{}; }})", pre, c), t))
            }
            Callable::Path(p) => {
                // bind arguments to temporaries the expression can name
                self.scopes.push(vec![]);
                let mut pre = String::new();
                let mut names = Vec::new();
                for (k, (code, t)) in args.iter().enumerate() {
                    let cn = self.fresh("ca");
                    pre.push_str(&format!("{} {} = {}; ", cty(t), cn, code));
                    let nm = format!("__arg{}_{}", k, self.n);
                    self.scopes.last_mut().unwrap().push((nm.clone(), t.clone(), cn));
                    names.push(Expr::Var(nm));
                }
                // (a module path to a free function, `emit::show`, is a call too)
                let as_call = self.g.funcs.contains_key(p.as_str()) || self.g.funcs.get(self.norm(p).as_str()).map_or(false, |f| f.self_kind.is_none() && f.self_ty.is_none()) || names.is_empty() || matches!(p.as_str(), "Some" | "Ok" | "Err" | "String::from" | "Box::new") || matches!(p.rsplit("::").next(), Some("from" | "new" | "from_str" | "from_iter" | "from_utf8" | "from_utf8_lossy" | "with_capacity")) && p.contains("::") || self.g.structs.get(p.as_str()).map_or(false, |d| d.tuple) || self.variant(p, None).is_some();
                let r = if as_call {
                    self.call(p, &[], &names, None)
                } else if let Some((_, m)) = p.rsplit_once("::") {
                    // char::is_alphabetic, i32::abs, str::trim ...
                    let first = names.first().cloned().ok_or("method path needs a receiver")?;
                    self.method(&first, m, &[], &names[1..], None)
                } else {
                    self.call(p, &[], &names, None)
                };
                self.scopes.pop();
                let (c, t) = r?;
                Ok((format!("({{ {}{}; }})", pre, c), t))
            }
        }
    }

    // call a fn pointer / closure value
    pub fn call_value(&mut self, code: &str, t: &Ty, args: &[Expr]) -> R<(String, Ty)> {
        let t = self.resolve(t);
        let (ps, r, boxed) = match &t {
            Ty::FnPtr(ps, r, _) => (ps.clone(), (**r).clone(), false),
            Ty::FnBox(ps, r, _) => (ps.clone(), (**r).clone(), true),
            other => return Err(format!("cannot call a value of type {}", show(&self.deep(other)))),
        };
        if ps.len() != args.len() {
            return Err(format!("this function takes {} arguments, given {}", ps.len(), args.len()));
        }
        let mut cs = Vec::new();
        for (a, p) in args.iter().zip(&ps) {
            cs.push(self.expr_coerce(a, p)?.0);
        }
        if boxed {
            cs.insert(0, "__fc.env".into());
            Ok((format!("({{ {} __fc = {}; __fc.f({}); }})", cty(&t), code, cs.join(", ")), r))
        } else {
            Ok((format!("({})({})", code, cs.join(", ")), r))
        }
    }

    // a closure becoming a value: a C function, plus (for Box<dyn Fn> / impl Fn) a heap copy of what it captures
    pub fn closure_value(&mut self, id: usize, want: &Ty) -> R<String> {
        self.scopes.push(self.closure_scope(id).unwrap_or_default());
        let r = self.closure_value_in(id, want);
        self.scopes.pop();
        r
    }

    fn closure_value_in(&mut self, id: usize, want: &Ty) -> R<String> {
        let (ps, body) = self.closures[id].clone();
        let (pts, rt, boxed) = match want {
            Ty::FnPtr(a, r, _) => (a.clone(), (**r).clone(), false),
            Ty::FnBox(a, r, _) => (a.clone(), (**r).clone(), true),
            _ => unreachable!(),
        };
        if ps.len() != pts.len() {
            return Err(format!("closure takes {} arguments where {} are expected", ps.len(), pts.len()));
        }
        let mut names = Vec::new();
        free_vars(&body, &mut names);
        let bound: Vec<String> = ps.iter().flat_map(|(p, _)| pat_names(p)).collect();
        let mut caps: Vec<(String, Ty, String)> = Vec::new();
        for n in names {
            if bound.contains(&n) || caps.iter().any(|c| c.0 == n) {
                continue;
            }
            if let Some((t, code)) = self.lookup(&n) {
                let t = self.resolve(&t); // keep literal types open: the body may still decide them
                let (t, code) = if let Ty::Closure(cid) = t {
                    if cid < GLOBAL_CLOSURE {
                        let (ec, et) = self.export_closure(cid)?;
                        (et, ec)
                    } else {
                        (t, code)
                    }
                } else {
                    (t, code)
                };
                if t == Ty::Unit {
                    continue;
                }
                caps.push((n, t, code));
            }
        }
        if !boxed && !caps.is_empty() {
            return Err(format!("a closure that captures `{}` cannot become a fn pointer", caps[0].0));
        }
        let k = {
            let mut defs = self.g.closure_defs.borrow_mut();
            defs.push(ClosureDef { params: vec![], body: Expr::Bool(false), caps: vec![], ret: None, name: String::new(), future: false, once: false });
            defs.len() - 1
        };
        let env_t = format!("struct fl_cenv_{}", k);
        // a non-move closure that mutates a captured variable borrows it: capture a pointer to the variable
        let mv = crate::emit::is_move_body(&body);
        let by_ref: Vec<bool> = caps.iter().map(|(n, _, c)| !mv && crate::emit::mutates(&body, n).is_some() && !c.starts_with('(')).collect();
        let mut fields = String::new();
        for ((n, t, _), r) in caps.iter().zip(&by_ref) {
            self.use_ty(t);
            fields.push_str(&format!(" {}{} m_{};", fty(t), if *r { "*" } else { "" }, n));
        }
        let scope: Vec<(String, Ty, String)> = caps.iter().zip(&by_ref).map(|((n, t, _), r)| (n.clone(), t.clone(), if *r { format!("(*((({}*)__envp)->m_{}))", env_t, n) } else { format!("((({}*)__envp)->m_{})", env_t, n) })).collect();
        let mut pre = String::new();
        let mut cparams: Vec<String> = if boxed { vec!["void* __envp".into()] } else { vec![] };
        self.scopes.push(scope);
        for (i, ((p, ann), pt)) in ps.iter().zip(&pts).enumerate() {
            if let Some(a) = ann {
                let a = self.src_ty(a);
                self.unify(&a, pt, "closure parameter")?;
            }
            cparams.push(format!("{} __ca{}", cty(pt), i));
            let (_, binds) = self.pat_test(p, &format!("__ca{}", i), pt, false, true)?;
            for (n, bt, bc) in binds {
                let cn = self.fresh(&n);
                pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &bc)));
                self.scopes.last_mut().unwrap().push((n, bt, cn));
            }
        }
        let saved_loops = std::mem::take(&mut self.loops);
        let saved_ret = std::mem::replace(&mut self.ret, rt.clone());
        let saved_rl = self.ret_label.take();
        let saved_rb = std::mem::replace(&mut self.ret_base, self.scopes.len());
        let r = self.expr_coerce(&body, &rt);
        self.ret_label = saved_rl;
        self.ret_base = saved_rb;
        self.ret = saved_ret;
        self.loops = saved_loops;
        self.scopes.pop();
        let (bc, _) = r?;
        if cparams.is_empty() {
            cparams.push("void".into());
        }
        let fname_ = format!("fl_cl_{}", k);
        let ret_c = cty(&rt);
        let set = if matches!(self.resolve(&rt), Ty::Unit | Ty::Never) { format!("{}; ", bc) } else { format!("return {}; ", bc) };
        self.helper_protos.push(format!("{} {{{} char _u; }};\nstatic {} {}({});\n", env_t, fields, ret_c, fname_, cparams.join(", ")));
        self.helper_bodies.push(format!("static {} {}({}) {{ {}{}}}\n", ret_c, fname_, cparams.join(", "), pre, set));
        if !boxed {
            return Ok(fname_);
        }
        let mut inits: Vec<String> = caps.iter().zip(&by_ref).map(|((n, _, c), r)| if *r { format!(".m_{} = &{}", n, c) } else { format!(".m_{} = {}", n, c) }).collect();
        if inits.is_empty() {
            inits.push("._u = 0".into());
        }
        Ok(format!("(({}){{ .env = ({{ {env}* __e; if (_Alignof({env}) > 16) {{ void* __al = 0; posix_memalign(&__al, _Alignof({env}), sizeof *__e); __e = __al; }} else __e = malloc(sizeof *__e); *__e = ({env}){{ {} }}; (void*)__e; }}), .f = {} }})", cty(want), inits.join(", "), fname_, env = env_t))
    }

    // a closure a generic function received (environment pointer `env`) used where a closure value is wanted:
    // a thunk expands its body; the environment (pointers to the captured variables) moves to the heap
    pub fn global_closure_box(&mut self, gid: usize, env: &str, want: &Ty) -> R<String> {
        let Ty::FnBox(pts, rt, _) = want else { unreachable!() };
        let (pts, rt) = (pts.clone(), (**rt).clone());
        let k = {
            let mut defs = self.g.closure_defs.borrow_mut();
            defs.push(ClosureDef { params: vec![], body: Expr::Bool(false), caps: vec![], ret: None, name: String::new(), future: false, once: false });
            defs.len() - 1
        };
        let env_t = format!("T_env_{}", gid);
        let mut cparams = vec!["void* __envp".to_string()];
        let mut args = Vec::new();
        for (i, pt) in pts.iter().enumerate() {
            cparams.push(format!("{} __ca{}", cty(pt), i));
            args.push((format!("__ca{}", i), pt.clone()));
        }
        let saved_loops = std::mem::take(&mut self.loops);
        let saved_ret = std::mem::replace(&mut self.ret, rt.clone());
        let saved_rl = self.ret_label.take();
        let saved_rb = std::mem::replace(&mut self.ret_base, self.scopes.len());
        let r = self.apply_global(gid, &format!("(({}*)__envp)", env_t), args);
        self.ret_label = saved_rl;
        self.ret_base = saved_rb;
        self.ret = saved_ret;
        self.loops = saved_loops;
        let (bc, bt) = r?;
        if !matches!(self.resolve(&rt), Ty::Unit | Ty::Never) {
            self.unify(&rt, &bt, "closure result")?;
        }
        let fname_ = format!("fl_gcb_{}", k);
        let ret_c = cty(&rt);
        let set = if matches!(self.resolve(&rt), Ty::Unit | Ty::Never) { format!("{}; ", bc) } else { format!("return {}; ", bc) };
        self.helper_protos.push(format!("static {} {}({});\n", ret_c, fname_, cparams.join(", ")));
        self.helper_bodies.push(format!("static {} {}({}) {{ {}}}\n", ret_c, fname_, cparams.join(", "), set));
        Ok(format!("(({}){{ .env = ({{ {env}* __e = malloc(sizeof *__e); *__e = *({}); (void*)__e; }}), .f = {} }})", cty(want), env, fname_, env = env_t))
    }

    // a fn pointer used where a closure value is wanted: wrap it with a thunk that ignores the environment
    pub fn fnptr_box(&mut self, code: &str, fp: &Ty, want: &Ty) -> R<String> {
        let Ty::FnPtr(ps, r, _) = fp else { unreachable!() };
        let name = format!("fl_fpt_{}", mangle(fp));
        if self.helper_done.insert(name.clone()) {
            let params: Vec<String> = ps.iter().enumerate().map(|(i, t)| format!("{} a{}", cty(t), i)).collect();
            let args: Vec<String> = (0..ps.len()).map(|i| format!("a{}", i)).collect();
            let mut all = vec!["void* __e".to_string()];
            all.extend(params);
            let call = format!("(({})__e)({})", cty(fp), args.join(", "));
            let body = if matches!(**r, Ty::Unit) { format!("{};", call) } else { format!("return {};", call) };
            self.helper_bodies.push(format!("#ifndef HT_{0}\n#define HT_{0}\nstatic {1} {0}({2}) {{ {3} }}\n#endif\n", name, cty(r), all.join(", "), body));
        }
        Ok(format!("(({}){{ .env = (void*)({}), .f = {} }})", cty(want), code, name))
    }

    // the type path of the function being lowered: `krate::main`, `krate::S::f`
    pub fn fn_type_path(&self) -> String {
        let cr = crate::emit::CRATE_NAME.get().map(|s| s.as_str()).unwrap_or("main");
        let fn_path = crate::syntax::ITEM_TYPE_PATH.lock().unwrap().get(&self.cur_fn).cloned().unwrap_or_else(|| self.cur_fn.clone());
        format!("{}::{}", cr, fn_path)
    }

    // a closure (or async block) is named after what encloses it: one `{{closure}}` per level of nesting
    pub fn name_new_closure(&mut self, id: usize) {
        let parent = self.clo_stack.last().map(|c| c.0.clone()).unwrap_or_else(|| self.fn_type_path());
        self.closure_names.insert(id, format!("{}::{{{{closure}}}}", parent));
    }

    pub fn closure_name(&self, id: usize) -> String {
        self.closure_names.get(&id).cloned().unwrap_or_else(|| format!("{}::{{{{closure}}}}", self.fn_type_path()))
    }

    // a variable and the index of the scope that holds it
    fn lookup_depth(&self, n: &str) -> Option<(usize, Ty, String)> {
        for (d, s) in self.scopes.iter().enumerate().rev() {
            for (k, t, c) in s.iter().rev() {
                if k == n {
                    return Some((d, t.clone(), c.clone()));
                }
            }
        }
        self.lookup(n).map(|(t, c)| (0, t, c))
    }

    // `async { .. }`: a future, a value holding what the block captures; awaiting or polling it runs the body.
    // It captures the variables of the enclosing function by reference (by value if `move`), and the parameters and
    // locals of a closure body being expanded by value (they end before the future runs). `cl`: the body of an async
    // closure, which called through FnOnce makes its by-move future (`{{call_once}}`)
    pub fn make_future(&mut self, ps: &[(Pat, Option<Ty>)], body: &Expr, cl: bool) -> R<(String, Ty)> {
        let (parent, once) = match self.clo_stack.last() {
            Some((n, o, _)) => (n.clone(), *o),
            None => (self.fn_type_path(), false),
        };
        let mut name = format!("{}::{{{{closure}}}}", parent);
        if cl && once {
            name.push_str("::{{call_once}}");
        }
        let mv = crate::emit::is_move_body(body);
        let base = self.clo_stack.first().map_or(usize::MAX, |c| c.2);
        let mut names = Vec::new();
        free_vars(body, &mut names);
        let bound: Vec<String> = ps.iter().flat_map(|(p, _)| pat_names(p)).collect();
        let mut caps: Vec<(String, Ty)> = Vec::new();
        let mut flags = Vec::new();
        let mut inits = Vec::new();
        for n in names {
            if bound.contains(&n) || caps.iter().any(|(c, _)| *c == n) {
                continue;
            }
            let Some((depth, t, code)) = self.lookup_depth(&n) else { continue };
            let t = self.deep(&t);
            if t == Ty::Unit {
                continue;
            }
            let (t, code, owned) = match t {
                Ty::Closure(cid) if cid < GLOBAL_CLOSURE => {
                    let (ec, et) = self.export_closure(cid)?;
                    (et, ec, true)
                }
                t => (t, code, false),
            };
            let by_val = mv || owned || depth >= base;
            if by_val {
                self.use_ty(&t);
                inits.push(format!(".m_{} = ({{ {1}* __p = malloc(sizeof *__p); *__p = {2}; __p; }})", n, fty(&t), code));
                if !owned {
                    self.consume(&Expr::Var(n.clone()), &t);
                }
            } else {
                inits.push(format!(".m_{} = &{}", n, code));
            }
            flags.push(by_val);
            caps.push((n, t));
        }
        // the same block in the same place is the same type wherever it is lowered (a generic callee returning it
        // and its caller agree on it)
        // (the generic parameters the body names: a generic function's instances make different futures, while a
        // callee expanding a caller's closure does not change what the caller's block is)
        let text = format!("{:?}", body);
        let names_param = |k: &str| text.match_indices(k).any(|(i, _)| {
            let ok = |c: Option<char>| !c.map_or(false, |c| c.is_alphanumeric() || c == '_');
            ok(text[..i].chars().last()) && ok(text[i + k.len()..].chars().next())
        });
        let mut sub: Vec<(String, Ty)> = self.sub.iter().filter(|(k, _)| names_param(k)).map(|(k, v)| (k.clone(), self.deep(v))).collect();
        sub.sort_by(|a, b| a.0.cmp(&b.0));
        let key = format!("{}|{:?}|{:?}|{:?}|{:?}|{:?}", name, ps, body, caps, flags, sub);
        let gid = {
            let mut defs = self.g.closure_defs.borrow_mut();
            let mut seen = FUTURE_DEFS.lock().unwrap();
            let seen = seen.get_or_insert_with(HashMap::new);
            match seen.get(&key) {
                Some(&k) if k < defs.len() && defs[k].future && defs[k].name == name => k,
                _ => {
                    defs.push(ClosureDef { params: ps.to_vec(), body: body.clone(), caps, ret: None, name, future: true, once: false });
                    seen.insert(key, defs.len() - 1);
                    defs.len() - 1
                }
            }
        };
        let t = Ty::Closure(GLOBAL_CLOSURE + gid);
        self.use_ty(&t);
        if self.g.closure_defs.borrow()[gid].ret.is_none() {
            // its Output (`F::Output` of a generic executor): the type of the body, from a dry run of an await
            let n = format!("__fut{}", gid);
            self.scopes.push(vec![(n.clone(), t.clone(), "__fdry".into())]);
            let rt = self.peek_ty(&Expr::Macro("__await".into(), vec![Expr::Var(n)]));
            self.scopes.pop();
            if let Some(rt) = rt.map(|rt| self.deep(&rt)).filter(|rt| !has_var(rt)) {
                self.g.closure_defs.borrow_mut()[gid].ret = Some(rt);
            }
        }
        if inits.is_empty() {
            inits.push("._u = 0".into());
        }
        Ok((format!("({{ T_env_{0}* __fe = malloc(sizeof *__fe); *__fe = (T_env_{0}){{ {1} }}; __fe; }})", gid, inits.join(", ")), t))
    }

    // `x.await`: a future made by an async block runs its body here; any other value is already complete
    pub fn await_value(&mut self, e: &Expr) -> R<(String, Ty)> {
        let (c, t) = self.expr(e, None)?;
        if let Ty::Closure(id) = self.resolve(&t) {
            if id >= GLOBAL_CLOSURE && self.g.closure_defs.borrow()[id - GLOBAL_CLOSURE].future {
                self.consume(e, &t);
                let tmp = self.fresh("fut");
                let (r, rt) = self.apply_global(id - GLOBAL_CLOSURE, &tmp, vec![])?;
                return Ok((format!("({{ T_env_{}* {} = {}; {}; }})", id - GLOBAL_CLOSURE, tmp, c, r), rt));
            }
        }
        Ok((c, t))
    }

    // turn a local closure into one a generic callee can expand: capture the variables it uses by pointer
    pub fn export_closure(&mut self, id: usize) -> R<(String, Ty)> {
        let cs = self.closure_scope(id);
        let mv = cs.is_none() && crate::emit::is_move_body(&self.closures[id].1);
        self.scopes.push(cs.unwrap_or_default());
        let r = self.export_closure_in(id, mv);
        self.scopes.pop();
        r
    }

    fn export_closure_in(&mut self, id: usize, mv: bool) -> R<(String, Ty)> {
        let (ps, body) = self.closures[id].clone();
        let name = self.closure_name(id);
        let mut names = Vec::new();
        free_vars(&body, &mut names);
        let bound: Vec<String> = ps.iter().flat_map(|(p, _)| pat_names(p)).collect();
        let mut caps = Vec::new();
        let mut inits = Vec::new();
        for n in names {
            if bound.contains(&n) || caps.iter().any(|(c, _): &(String, Ty)| *c == n) {
                continue;
            }
            if let Some((t, code)) = self.lookup(&n) {
                let t = self.deep(&t);
                if t == Ty::Unit {
                    continue;
                }
                let (t, code, owned_tmp) = if let Ty::Closure(cid) = t {
                    if cid < GLOBAL_CLOSURE {
                        let (ec, et) = self.export_closure(cid)?;
                        (et, ec, true)
                    } else {
                        (t, code, false)
                    }
                } else {
                    (t, code, false)
                };
                if mv || owned_tmp {
                    // a `move` closure handed straight to a function works on its own copy
                    inits.push(format!(".m_{} = &(({}[1]){{ {} }})[0]", n, cty(&t), code));
                    if !owned_tmp {
                        let var = Expr::Var(n.clone());
                        self.consume(&var, &t);
                    }
                } else {
                    inits.push(format!(".m_{} = &{}", n, code));
                }
                caps.push((n, t));
            }
        }
        let gid = {
            let mut defs = self.g.closure_defs.borrow_mut();
            defs.push(ClosureDef { params: ps, body, caps, ret: None, name, future: false, once: false });
            defs.len() - 1
        };
        let t = Ty::Closure(GLOBAL_CLOSURE + gid);
        self.use_ty(&t);
        if inits.is_empty() {
            inits.push("._u = 0".into());
        }
        Ok((format!("(&((T_env_{}[1]){{ {{ {} }} }})[0])", gid, inits.join(", ")), t))
    }

    pub fn apply_global(&mut self, gid: usize, env: &str, args: Vec<(String, Ty)>) -> R<(String, Ty)> {
        let def = self.g.closure_defs.borrow()[gid].clone();
        // captured variables, reached through the environment pointer
        self.scopes.push(def.caps.iter().map(|(n, t)| (n.clone(), t.clone(), format!("(*{}->m_{})", env, n))).collect());
        self.closures.push((def.params.clone(), def.body.clone()));
        let id = self.closures.len() - 1;
        self.closure_names.insert(id, def.name.clone());
        self.async_once = def.once;
        let r = self.apply_closure(id, args);
        self.scopes.pop();
        r
    }

    // thread::spawn: the closure becomes a C function on a real thread; captured values move into its environment
    fn spawn(&mut self, f: &Expr) -> R<(String, Ty)> {
        self.spawn_with(f, None)
    }

    // thread::spawn, or Builder::new()[.stack_size(n)].spawn(f) with that stack size
    fn spawn_with(&mut self, f: &Expr, stack: Option<String>) -> R<(String, Ty)> {
        self.spawn_in(f, None, stack)
    }

    // a thread running closure f; inside thread::scope (`scope` = the scope's C variable) the closure borrows what it
    // captures (the scope joins the thread before those variables go away) and the thread is recorded for joining
    fn spawn_in(&mut self, f: &Expr, scope: Option<&str>, stack: Option<String>) -> R<(String, Ty)> {
        let (ps, body) = match f {
            Expr::Closure(ps, b) => (ps.clone(), (**b).clone()),
            Expr::Var(n) => match self.lookup(n) {
                Some((Ty::Closure(id), _)) if id < GLOBAL_CLOSURE => self.closures[id].clone(),
                _ => return Err("thread::spawn needs a closure".into()),
            },
            _ => return Err("thread::spawn needs a closure".into()),
        };
        if !ps.is_empty() {
            return Err("a thread closure takes no arguments".into());
        }
        let by_ref = scope.is_some() && !is_move_body(&body);
        let mut names = Vec::new();
        free_vars(&body, &mut names);
        let mut caps: Vec<(String, Ty, String)> = Vec::new();
        for n in names {
            if caps.iter().any(|c| c.0 == n) {
                continue;
            }
            if let Some((t, code)) = self.lookup(&n) {
                let t = self.deep(&t);
                if let Ty::Closure(_) = t {
                    return Err("a thread closure cannot call another closure yet".into());
                }
                if t == Ty::Unit {
                    continue;
                }
                caps.push((n, t, code));
            }
        }
        // a dummy closure entry keeps units that spawn threads out of the lowering cache (names are per build)
        let k = {
            let mut defs = self.g.closure_defs.borrow_mut();
            defs.push(ClosureDef { params: vec![], body: Expr::Bool(false), caps: vec![], ret: None, name: String::new(), future: false, once: false });
            defs.len() - 1
        };
        let env_t = format!("struct fl_tenv_{}", k);
        let mut fields = String::new();
        for (n, t, _) in &caps {
            self.use_ty(t);
            fields.push_str(&format!(" {}{} m_{};", fty(t), if by_ref { "*" } else { "" }, n));
        }
        // the body, reading captures from the environment block
        self.scopes.push(caps.iter().map(|(n, t, _)| (n.clone(), t.clone(), if by_ref { format!("(*__tb->env.m_{})", n) } else { format!("(__tb->env.m_{})", n) })).collect());
        let saved_loops = std::mem::take(&mut self.loops);
        let saved_ret = std::mem::replace(&mut self.ret, Ty::Unit);
        let r = self.expr(&body, None);
        self.ret = saved_ret;
        self.loops = saved_loops;
        let scope_d = self.scopes.len();
        let unl = self.take_unlocks(scope_d);
        self.scopes.pop();
        let (bc, bt) = r?;
        let bt = self.deep(&bt);
        let jh = Ty::App("JoinHandle".into(), vec![bt.clone()]);
        self.use_ty(&jh);
        let blk = format!("struct fl_tblk_{}", k);
        self.helper_protos.push(format!("{} {{{} char _u; }};
{} {{ {} h; {} env; }};
", env_t, fields, blk, cty(&jh), env_t));
        let set = if matches!(bt, Ty::Unit | Ty::Never) { format!("{};", bc) } else { format!("__tb->h.m_res = {};", bc) };
        self.helper_bodies.push(format!("static void* fl_thread_{k}(void* __p) {{ {blk}* __tb = __p; {set} {unl}__atomic_fetch_sub(&fl_threads_running, 1, __ATOMIC_SEQ_CST); return 0; }}
"));
        let mut inits: Vec<String> = caps.iter().map(|(n, _, c)| if by_ref { format!(".m_{} = &({})", n, c) } else { format!(".m_{} = {}", n, c) }).collect();
        if inits.is_empty() {
            inits.push("._u = 0".into());
        }
        if !by_ref {
            for (n, t, _) in &caps {
                self.consume(&Expr::Var(n.clone()), t);
            }
        }
        let record = match scope {
            Some(sc) => format!("{0}->th = fl_grow({0}->th, &{0}->cap, {0}->len + 1, sizeof(pthread_t)); {0}->th[{0}->len++] = __th; ", sc),
            None => String::new(),
        };
        let rt = Ty::Ref(Box::new(jh.clone()), true);
        let attr = match &stack {
            Some(n) => format!("pthread_attr_t __at; pthread_attr_init(&__at); pthread_attr_setstacksize(&__at, (size_t)({})); ", n),
            None => String::new(),
        };
        let attr_arg = if stack.is_some() { "&__at" } else { "0" };
        Ok((format!("({{ {blk}* __b = calloc(1, sizeof *__b); __b->env = ({env_t}){{ {} }}; pthread_t __th; __atomic_fetch_add(&fl_threads_running, 1, __ATOMIC_SEQ_CST); {attr}pthread_create(&__th, {attr_arg}, fl_thread_{k}, __b); __b->h.m_th = (uint64_t)__th; {record}&__b->h; }})", inits.join(", ")), rt))
    }

    // type a closure's body with the parameter types of a `Fn(A..) -> R` bound (a dry run: the code is dropped),
    // unify its result with R and write the now-known parameter types into the closure as annotations
    pub fn closure_against_bound(&mut self, a: &Expr, bt: &Ty, once: bool) -> Option<Expr> {
        let Ty::FnBox(pts, rt, _) = self.resolve(bt) else { return None };
        let (ps, body, var_id) = match a {
            Expr::Closure(ps, b) => (ps.clone(), (**b).clone(), None),
            Expr::Var(n) => match self.lookup(n) {
                Some((Ty::Closure(id), _)) if id < GLOBAL_CLOSURE => {
                    let (ps, b) = self.closures[id].clone();
                    (ps, b, Some(id))
                }
                _ => return None,
            },
            _ => return None,
        };
        if ps.len() != pts.len() {
            return None;
        }
        self.closures.push((ps.clone(), body.clone()));
        let id = self.closures.len() - 1;
        match var_id {
            Some(v) => {
                let nm = self.closure_name(v);
                self.closure_names.insert(id, nm);
            }
            None => self.name_new_closure(id),
        }
        self.async_once = once;
        let saved_moved = self.moved.clone();
        let saved_unlocks = self.pending_unlocks.len();
        let args: Vec<(String, Ty)> = pts.iter().map(|t| ("0".to_string(), t.clone())).collect();
        let r = self.apply_closure(id, args);
        self.moved = saved_moved;
        self.pending_unlocks.truncate(saved_unlocks);
        if let Ok((_, t)) = r {
            if self.resolve(&t) != Ty::Never {
                let _ = self.unify(&rt, &t, "closure result");
            }
        }
        let ps2: Vec<(Pat, Option<Ty>)> = ps
            .iter()
            .zip(&pts)
            .map(|((p, ann), pt)| {
                let d = self.deep(pt);
                (p.clone(), if ann.as_ref().map_or(true, has_var) && !has_var(&d) && !is_flex(&d) { Some(d) } else { ann.clone() })
            })
            .collect();
        match var_id {
            Some(id) => {
                self.closures[id].0 = ps2;
                None
            }
            None => Some(Expr::Closure(ps2, Box::new(body))),
        }
    }

    // the address of an Rc / Weak box, from its pointer (thin, or the data half of a fat one)
    pub fn rc_box_ptr(&self, c: &str, t: &Ty) -> String {
        let i = match self.resolve(t) {
            Ty::Rc(i) | Ty::Weak(i) => i,
            _ => return c.to_string(),
        };
        let di = self.deep(&i);
        match &di {
            Ty::Dyn(_) => format!("({}).d", c),
            Ty::Slice(_) => format!("({}).p", c),
            _ if crate::emit::unsized_app(&di) => format!("({}).p", c),
            _ => c.to_string(),
        }
    }

    // Rc::clone: the same pointer, one more strong owner
    pub fn rc_clone_code(&mut self, c: &str, t: &Ty) -> String {
        let v = self.fresh("rcc");
        format!("({{ __auto_type {0} = {1}; fl_rc_inc({2}); {0}; }})", v, c, self.rc_box_ptr(&v, t))
    }

    // Weak::clone: the same pointer, one more weak handle
    pub fn weak_clone_code(&mut self, c: &str, t: &Ty) -> String {
        let v = self.fresh("wkc");
        format!("({{ __auto_type {0} = {1}; fl_weak_inc({2}); {0}; }})", v, c, self.rc_box_ptr(&v, t))
    }

    // an Rc owner goes away: one strong count less, and the contents are dropped when it was the last
    pub fn rc_drop_code(&mut self, c: &str, t: &Ty) -> R<String> {
        let Ty::Rc(i) = self.resolve(t) else { return Ok(String::new()) };
        let di = self.deep(&i);
        let rd = self.fresh("rd");
        let ptr = self.rc_box_ptr(&rd, t);
        let inner = match &di {
            Ty::Dyn(tr) => {
                let k = self.dyn_drop_index(tr);
                format!("void (*__df)(void*) = (void (*)(void*)){0}.vt[{1}]; if (__df) __df({0}.d); ", rd, k)
            }
            Ty::Slice(e) => {
                let k = self.fresh("dk");
                let dg = self.drop_glue(&format!("{}.p[{}]", rd, k), e)?;
                if dg.is_empty() { String::new() } else { format!("for (uint64_t {k} = 0; {k} < {rd}.len; {k}++) {{ {dg}}} ") }
            }
            Ty::Str => String::new(),
            _ if crate::emit::unsized_app(&di) => self.unsized_drop(&rd, &di)?,
            _ if has_var(&di) => String::new(),
            _ => self.drop_glue(&format!("(*{})", rd), &di)?,
        };
        Ok(format!("{{ __auto_type {} = {}; if (fl_rc_dec({})) {{ {}}} }} ", rd, c, ptr, inner))
    }

    // whether `e` makes a new Rc owner: Rc::new / Arc::new, or a clone of an Rc
    pub fn rc_producer(e: &Expr) -> bool {
        match e {
            Expr::Call(n, _, a) => a.len() == 1 && matches!(n.trim_start_matches("std::").trim_start_matches("rc::").trim_start_matches("sync::"), "Rc::new" | "Arc::new" | "Rc::clone" | "Arc::clone"),
            Expr::MCall(_, m, _, a) => m == "clone" && a.is_empty(),
            _ => false,
        }
    }

    // size and alignment (as C expressions) of the unsized struct value behind the fat pointer `c`
    pub fn unsized_size_align(&mut self, c: &str, t: &Ty) -> R<(String, String)> {
        // the chain of structs down to the unsized tail, and the field path to it
        let mut stores = Vec::new();
        let mut packs = Vec::new();
        let mut path = Vec::new();
        let mut cur = t.clone();
        let leaf = loop {
            let fs = struct_fields(self.g, &cur).map(|f| f.0).unwrap_or_default();
            let Some((f, ft)) = fs.last().cloned() else { return Err(format!("{} has no unsized tail", show(&cur))) };
            stores.push(crate::emit::unsized_store(&cur));
            packs.push(crate::emit::unsized_pack(&cur));
            path.push(format!("m_{}", f));
            match ft {
                Ty::App(..) => cur = ft,
                other => break other,
            }
        };
        match leaf {
            Ty::Slice(e) => {
                let al = format!("((uint64_t)_Alignof(struct {}))", stores[0]);
                let sz = format!("({{ uint64_t __a = _Alignof(struct {0}); uint64_t __s = __builtin_offsetof(struct {0}, {1}) + ({2}).len * sizeof({3}); (__s + __a - 1) / __a * __a; }})", stores[0], path.join("."), c, fty(&self.deep(&e)));
                Ok((sz, al))
            }
            Ty::Dyn(tr) => {
                let k = self.dyn_drop_index(&tr);
                // alignment: the largest of every prefix's and the concrete tail's
                let mut al = "__sv.al".to_string();
                let mut offs = Vec::new();
                for (st, pk) in stores.iter().zip(&packs).rev() {
                    // this level's tail starts after its prefix, rounded up to everything below it (capped by `packed`)
                    if let Some(k) = pk {
                        al = format!("FL_MINU({}, {}ULL)", al, k);
                    }
                    offs.push(format!("((__builtin_offsetof(struct {0}, _end) + {1} - 1) / {1} * {1})", st, al));
                    al = format!("FL_MAXU({}, (uint64_t)_Alignof(struct {}))", al, st);
                    if let Some(k) = pk {
                        al = format!("FL_MINU({}, {}ULL)", al, k);
                    }
                }
                let pre = format!("__auto_type __sv = {}; uint64_t __a = {};", c, al);
                let sz = format!("({{ {} uint64_t __s = {} + (uint64_t)(uintptr_t)__sv.vt[{}]; (__s + __a - 1) / __a * __a; }})", pre, offs.join(" + "), k + 1);
                Ok((sz, format!("({{ {} __a; }})", pre)))
            }
            other => Err(format!("size of unsized {} is not supported", show(&other))),
        }
    }

    // methods of raw pointers: arithmetic, null checks, reads and writes, casts
    fn raw_ptr_method(&mut self, rc: &str, inner: &Ty, pm: bool, m: &str, targs: &[Ty], args: &[Expr]) -> R<Option<(String, Ty)>> {
        let pt = Ty::Ptr(Box::new(inner.clone()), pm);
        let byte = m.starts_with("byte_") || m.starts_with("wrapping_byte_");
        let base = m.trim_start_matches("wrapping_byte_").trim_start_matches("byte_").trim_start_matches("wrapping_");
        Ok(Some(match (m, args.len()) {
            // a raw slice pointer carries its length; a fat pointer is null when its data address is
            ("len", 0) if matches!(self.resolve(inner), Ty::Slice(_)) => (format!("((uint64_t)({}).len)", rc), Ty::Int("usize")),
            ("is_empty", 0) if matches!(self.resolve(inner), Ty::Slice(_)) => (format!("(({}).len == 0)", rc), Ty::Bool),
            ("is_null", 0) if matches!(self.resolve(inner), Ty::Slice(_)) => (format!("((void*)({}).p == 0)", rc), Ty::Bool),
            ("is_null", 0) if matches!(self.resolve(inner), Ty::Dyn(_)) => (format!("((void*)({}).d == 0)", rc), Ty::Bool),
            ("is_null", 0) => (format!("((void*)({}) == 0)", rc), Ty::Bool),
            ("read" | "read_volatile" | "read_unaligned", 0) => {
                if rust_zst(self, inner) {
                    let di = self.deep(inner);
                    if matches!(di, Ty::Unit | Ty::Never) {
                        (format!("((void)({}))", rc), inner.clone())
                    } else {
                        (format!("({{ (void)({}); ({}){{ 0 }}; }})", rc, cty(&di)), inner.clone())
                    }
                } else {
                    (format!("(*({}))", rc), inner.clone())
                }
            }
            ("write" | "write_volatile" | "write_unaligned", 1) => {
                let (v, _) = self.expr_coerce(&args[0], inner)?;
                self.consume(&args[0], inner);
                if rust_zst(self, inner) {
                    (format!("({{ (void)({}); (void)({}); }})", rc, v), Ty::Unit)
                } else {
                    (format!("((void)(*({}) = {}))", rc, v), Ty::Unit)
                }
            }
            ("replace", 1) => {
                let (v, _) = self.expr_coerce(&args[0], inner)?;
                (format!("({{ {0}* __rp = {1}; {0} __old = *__rp; *__rp = {2}; __old; }})", cty(inner), rc, v), inner.clone())
            }
            ("swap", 1) => {
                let (o, _) = self.expr_coerce(&args[0], &pt)?;
                (format!("({{ {0}* __pa = {1}; {0}* __pb = {2}; {0} __pt = *__pa; *__pa = *__pb; *__pb = __pt; }})", cty(inner), rc, o), Ty::Unit)
            }
            ("cast", 0) => {
                let to = targs.first().cloned().map(|t| self.src_ty(&t)).unwrap_or_else(|| self.new_var());
                let t = Ty::Ptr(Box::new(to), pm);
                self.use_ty(&t);
                // a fat pointer casts by its data address
                let di = self.deep(inner);
                let data = match &di {
                    Ty::Dyn(_) => format!("({}).d", rc),
                    Ty::Slice(_) => format!("({}).p", rc),
                    _ if crate::emit::unsized_app(&di) => format!("({}).p", rc),
                    _ => rc.to_string(),
                };
                (format!("(({})({}))", self.cty_late(&t), data), t)
            }
            ("cast_mut", 0) => (rc.to_string(), Ty::Ptr(Box::new(inner.clone()), true)),
            ("cast_const", 0) => (rc.to_string(), Ty::Ptr(Box::new(inner.clone()), false)),
            ("addr" | "expose_provenance" | "expose_addr", 0) => (format!("((uint64_t)(uintptr_t)({}))", rc), Ty::Int("usize")),
            ("as_ref", 0) | ("as_mut", 0) => {
                let ot = Ty::Opt(Box::new(Ty::Ref(Box::new(inner.clone()), m == "as_mut")));
                self.use_ty(&ot);
                (format!("({{ __auto_type __p = {}; {}; }})", rc, opt_of(&cty(&self.deep(&ot)), "__p != 0", "__p")), ot)
            }
            ("as_ptr", 0) => (rc.to_string(), Ty::Ptr(Box::new(inner.clone()), true)),
            ("is_aligned", 0) => (format!("(((uintptr_t)({}) % _Alignof({})) == 0)", rc, cty(&self.deep(inner))), Ty::Bool),
            // dst.copy_from(src, n) / src.copy_to(dst, n) and the _nonoverlapping forms: n elements, byte for byte
            ("copy_from" | "copy_from_nonoverlapping" | "copy_to" | "copy_to_nonoverlapping", 2) => {
                let (o, _) = self.expr_coerce(&args[0], &Ty::Ptr(Box::new(inner.clone()), m.starts_with("copy_to")))?;
                let (n, _) = self.expr_coerce(&args[1], &Ty::Int("usize"))?;
                let (dst, src) = if m.starts_with("copy_from") { (rc.to_string(), o) } else { (o, rc.to_string()) };
                let f = if m.ends_with("nonoverlapping") { "memcpy" } else { "memmove" };
                let sz = rust_layout(&self.deep(inner), self.g).map(|l| l.0.to_string()).unwrap_or_else(|| format!("sizeof({})", cty(&self.deep(inner))));
                (format!("((void){}((void*)({}), (const void*)({}), (size_t)({}) * {}))", f, dst, src, n, sz), Ty::Unit)
            }
            ("write_bytes", 2) => {
                let (v, _) = self.expr_coerce(&args[0], &Ty::Int("u8"))?;
                let (n, _) = self.expr_coerce(&args[1], &Ty::Int("usize"))?;
                let sz = rust_layout(&self.deep(inner), self.g).map(|l| l.0.to_string()).unwrap_or_else(|| format!("sizeof({})", cty(&self.deep(inner))));
                (format!("((void)memset((void*)({}), (int)({}), (size_t)({}) * {}))", rc, v, n, sz), Ty::Unit)
            }
            ("offset_from" | "offset_from_unsigned" | "sub_ptr" | "byte_offset_from" | "byte_offset_from_unsigned", 1) => {
                let (o, _) = self.expr(&args[0], None)?;
                if m.starts_with("byte_") {
                    return Ok(Some((format!("((int64_t)((uintptr_t)({}) - (uintptr_t)({})))", rc, o), Ty::Int(if m.ends_with("unsigned") { "usize" } else { "isize" }))));
                }
                if m != "offset_from" && !rust_zst(self, inner) {
                    return Ok(Some((format!("({{ __auto_type __pa = {}; ((uint64_t)((uintptr_t)__pa - (uintptr_t)({})) / sizeof(*__pa)); }})", rc, o), Ty::Int("usize"))));
                }
                // the distance in elements, from the two addresses (no C pointer arithmetic: the pointers may be anywhere)
                if rust_zst(self, inner) {
                    (format!("((void)({}), (void)({}), (int64_t)0)", rc, o), Ty::Int("isize"))
                } else {
                    (format!("({{ __auto_type __pa = {}; ((int64_t)((uintptr_t)__pa - (uintptr_t)({})) / (int64_t)sizeof(*__pa)); }})", rc, o), Ty::Int("isize"))
                }
            }
            (_, 1) if matches!(base, "add" | "offset" | "sub") => {
                let (k, _) = self.expr(&args[0], Some(&Ty::Int(if base == "offset" { "isize" } else { "usize" })))?;
                let op = if base == "sub" { "-" } else { "+" };
                if byte {
                    (format!("(({})((uintptr_t)({}) {} (uintptr_t)({})))", cty(&self.deep(&pt)), rc, op, k), pt)
                } else if rust_zst(self, inner) {
                    // a pointer to a zero-sized type does not move
                    (format!("({{ __auto_type __pa = {}; (void)({}); __pa; }})", rc, k), pt)
                } else {
                    // on the address, so wrapping_* and out-of-bounds offsets are defined
                    (format!("({{ __auto_type __pa = {}; (__typeof__(__pa))((uintptr_t)__pa {} (uintptr_t)({}) * sizeof(*__pa)); }})", rc, op, k), pt)
                }
            }
            _ => return Ok(None),
        }))
    }

    // for layout questions: a local closure is the tuple of what it captures (by reference, or by value if `move`)
    pub fn closure_as_captures(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Opt(i) => Ty::Opt(Box::new(self.closure_as_captures(&i))),
            Ty::Closure(id) if id < GLOBAL_CLOSURE && id < self.closures.len() => {
                let (ps, body) = self.closures[id].clone();
                let mv = crate::emit::is_move_body(&body);
                let mut names = Vec::new();
                free_vars(&body, &mut names);
                let bound: Vec<String> = ps.iter().flat_map(|(p, _)| pat_names(p)).collect();
                let mut seen = Vec::new();
                let mut caps = Vec::new();
                for n in names {
                    if bound.contains(&n) || seen.contains(&n) {
                        continue;
                    }
                    if let Some((ct, _)) = self.lookup(&n) {
                        let ct = self.deep(&ct);
                        if matches!(ct, Ty::Closure(_)) {
                            continue;
                        }
                        seen.push(n);
                        caps.push(if mv { ct } else { Ty::Ref(Box::new(ct), false) });
                    }
                }
                Ty::Tuple(caps)
            }
            t => t,
        }
    }

    pub fn apply_closure(&mut self, id: usize, args: Vec<(String, Ty)>) -> R<(String, Ty)> {
        let want = self.clo_expect.take();
        let Some((ps, body)) = self.closures.get(id).cloned() else {
            return Err("this use of a closure value (through a trait object or generic impl) is not supported yet".into());
        };
        if ps.len() != args.len() {
            return Err(format!("closure takes {} arguments, given {}", ps.len(), args.len()));
        }
        // called directly (`f(a, b)`): the arguments were moved in, so the parameters end with the body
        let owned = std::mem::take(&mut self.closure_args_owned);
        let once = std::mem::take(&mut self.async_once);
        let nm = self.closure_name(id);
        self.clo_stack.push((nm, once, self.scopes.len()));
        let r = self.apply_closure_in(id, ps, body, args, owned, want);
        self.clo_stack.pop();
        r
    }

    fn apply_closure_in(&mut self, id: usize, ps: Vec<(Pat, Option<Ty>)>, body: Expr, args: Vec<(String, Ty)>, owned: bool, want: Option<Ty>) -> R<(String, Ty)> {
        self.scopes.push(self.closure_scope(id).unwrap_or_default());
        if owned {
            self.scopes.push(vec![]);
        }
        let mut pre = String::new();
        for ((p, ann), (code, t)) in ps.iter().zip(args) {
            let (code, t) = match ann {
                Some(a) => {
                    let a = self.src_ty(a);
                    // a call site coerces its arguments like a function call does (&String -> &str, &Box<T> -> &T)
                    match (self.fits(&a, &t), self.coerce(&code, &t, &a)) {
                        (false, Some(c2)) => (c2, a),
                        _ => {
                            self.unify(&a, &t, "closure argument")?;
                            (code, t)
                        }
                    }
                }
                None => (code, t),
            };
            let tmp = self.fresh("cp");
            pre.push_str(&format!("{} {} = {}; ", cty(&t), tmp, code));
            let (_, binds) = self.pat_test(p, &tmp, &t, false, true)?;
            if owned && !matches!(p, Pat::Bind(_)) {
                pre.push_str(&self.pat_remainder("__carg", &tmp, &t, &binds)?);
            }
            for (n, bt, bc) in binds {
                let cn = self.fresh(&n);
                pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &bc)));
                self.scopes.last_mut().unwrap().push((n, bt, cn));
            }
        }
        let mut has_ret = false;
        crate::emit::walk(&body, &mut |x| has_ret |= matches!(x, Expr::Return(_)));
        let r = if has_ret {
            // `return` leaves only the closure: the body becomes a labeled block
            self.n += 1;
            let l = format!("__cret{}", self.n);
            let saved = self.ret_label.replace(l.clone());
            let b = match &body { Expr::Block(b) => b.clone(), e => Block { stmts: vec![], tail: Some(Box::new(e.clone())) } };
            let r = self.labeled_block(&l, &b, None);
            self.ret_label = saved;
            r
        } else {
            self.expr(&body, want.as_ref())
        };
        let mut drops = String::new();
        if owned {
            if let Ok((_, t)) = &r {
                if self.resolve(t) != Ty::Never {
                    // `|x| x` hands the parameter back
                    let t = t.clone();
                    self.consume(&body, &t);
                    let scope = self.scopes.last().cloned().unwrap_or_default();
                    drops = self.drop_calls(&scope)?;
                }
            }
            self.scopes.pop();
        }
        self.scopes.pop();
        let (c, t) = r?;
        if drops.is_empty() {
            return Ok((format!("({{ {}{}; }})", pre, c), t));
        }
        if matches!(self.resolve(&t), Ty::Unit) {
            return Ok((format!("({{ {}{}; {}}})", pre, c, drops), t));
        }
        Ok((format!("({{ {}{} __cr = {}; {}__cr; }})", pre, self.cty_late(&t), c, drops), t))
    }

    // ---- indexing and slicing
    pub fn index(&mut self, a: &Expr, i: &Expr) -> R<(String, Ty)> {
        if let Expr::Range(..) = i {
            // `v[a..b].method()`: Rust auto-references the unsized slice; model it as &[T]
            return self.slice(a, i, false);
        }
        let wm = self.want_mut;
        let (c, t) = self.expr(a, None)?;
        let (c, t) = self.deref_code(&c, &t);
        if let Ty::Named(n) | Ty::App(n, _) = self.resolve(&t) {
            // no Index impl but a Deref one: index the target (v[i] is (*v)[i])
            if self.g.impls.contains(&(n.clone(), "Deref".into())) && !self.g.impls.contains(&(n.clone(), "Index".into())) {
                self.want_mut = wm;
                let r = self.index(&Expr::Deref(Box::new(a.clone())), i);
                self.want_mut = false;
                return r;
            }
        }
        let lv = is_lvalue(a) || c.starts_with("(*");
        if let Ty::Map(..) = self.resolve(&t) {
            if !lv {
                return Err("indexing a temporary map is not supported yet".into());
            }
            return self.map_index(&c, &t, i);
        }
        if let Ty::Named(_) | Ty::App(..) = self.resolve(&t) {
            // impl Index / IndexMut
            let rt = self.resolve(&t);
            let m = if self.resolve_method(&rt, "index_mut")?.is_some() { "index_mut" } else { "index" };
            if let Some((name, gargs)) = self.resolve_method(&rt, m)? {
                let (ic, it) = self.expr(i, None)?;
                let (rc, rty) = self.call_with_codes(&name, gargs, (c.clone(), rt.clone(), lv), vec![(ic, it)])?;
                let inner = match self.resolve(&rty) {
                    // an unsized Output (str, dyn Tr, [T]): the place is used through its fat pointer
                    Ty::Str => return Ok((rc, Ty::Str)),
                    Ty::Ref(x, _) if matches!(self.resolve(&x), Ty::Dyn(_) | Ty::Slice(_)) => return Ok((rc, *x)),
                    Ty::Ref(x, _) => *x,
                    _ => return Err("index() must return a reference".into()),
                };
                return Ok((format!("(*{})", rc), inner));
            }
        }
        let (ic, _) = self.expr_coerce(i, &Ty::Int("usize"))?;
        let (c, pre) = if lv {
            (c, String::new())
        } else {
            let tmp = self.fresh("ix");
            let pre = format!("{} {} = {}; ", cty(&t), tmp, c);
            (tmp, pre)
        };
        let (code, el) = match self.resolve(&t) {
            Ty::Map(..) => return Err("internal: map index".into()),
            Ty::Array(el, n) => (format!("{}.a[fl_idx({}, {})]", c, ic, n), *el),
            // a base reached through a call (`*x.deref()`) is evaluated once
            Ty::Vec(el) if once_ptr(&c).is_some() => (format!("(*({{ __auto_type __ib = {}; &__ib->p[fl_idx({}, __ib->len)]; }}))", once_ptr(&c).unwrap(), ic), *el),
            Ty::Vec(el) => (format!("{0}.p[fl_idx({1}, {0}.len)]", c, ic), *el),
            Ty::Ref(s, _) if matches!(*s, Ty::Slice(_)) => {
                let Ty::Slice(el) = *s else { unreachable!() };
                (format!("{0}.p[fl_idx({1}, {0}.len)]", c, ic), *el)
            }
            Ty::Slice(el) => (format!("{0}.p[fl_idx({1}, {0}.len)]", c, ic), *el),
            Ty::Str | Ty::String => return Err("strings cannot be indexed by position (use .chars().nth(i) or .as_bytes()[i])".into()),
            Ty::Var(_) => return Err("type annotations needed before indexing".into()),
            t => return Err(format!("cannot index into {}", show(&self.deep(&t)))),
        };
        // an element of a slice or Vec reached through a temporary base is still a place in the buffer: the value is
        // read through a pointer to it, so `&tmp_slice()[i]` can take its address
        if !pre.is_empty() && matches!(self.resolve(&t), Ty::Slice(_) | Ty::Ref(..)) {
            return Ok((format!("(*({{ {}&{}; }}))", pre, code), el));
        }
        if pre.is_empty() {
            Ok((code, el))
        } else {
            Ok((format!("({{ {}{}; }})", pre, code), el))
        }
    }

    // does the method `m` on a value of type `target` need it mutably (so a user Deref goes through deref_mut)?
    pub fn method_mutates(&mut self, target: &Ty, m: &str) -> bool {
        let t = self.resolve(target);
        if let Ok(Some((name, _))) = self.resolve_method(&t, m) {
            return self.g.funcs.get(&name).map_or(false, |f| f.self_kind == Some(SelfKind::RefMut));
        }
        if matches!(t, Ty::Named(_) | Ty::App(..)) {
            return false;
        }
        matches!(m, "push" | "pop" | "insert" | "remove" | "clear" | "extend" | "extend_from_slice" | "append" | "truncate" | "sort" | "sort_by" | "sort_by_key" | "sort_unstable" | "sort_unstable_by" | "sort_unstable_by_key" | "dedup" | "dedup_by_key" | "reverse" | "swap" | "push_str" | "retain" | "drain" | "iter_mut" | "as_mut" | "as_mut_slice" | "as_mut_ptr" | "as_mut_str" | "get_mut" | "entry" | "resize" | "fill" | "last_mut" | "first_mut" | "split_at_mut" | "chunks_mut" | "swap_remove" | "reserve" | "shrink_to_fit" | "take" | "replace" | "get_or_insert" | "get_or_insert_with" | "push_back" | "push_front" | "pop_back" | "pop_front" | "make_ascii_uppercase" | "make_ascii_lowercase" | "values_mut" | "rotate_left" | "rotate_right" | "copy_from_slice" | "clone_from_slice" | "split_off" | "insert_str" | "remove_entry" | "or_insert" | "set_len")
    }

    pub fn slice(&mut self, base: &Expr, r: &Expr, m: bool) -> R<(String, Ty)> {
        let Expr::Range(lo, hi, incl) = r else { unreachable!() };
        let (c, t) = self.expr(base, None)?;
        let (c, t) = self.deref_code(&c, &t);
        let open = |e: &Expr| matches!(e, Expr::Var(v) if v == "..");
        let lo_c = if open(lo) { "0".to_string() } else { self.expr_coerce(lo, &Ty::Int("usize"))?.0 };
        let hi_c = if open(hi) { None } else { Some(self.expr_coerce(hi, &Ty::Int("usize"))?.0) };
        let tmp = self.fresh("sl");
        let t = self.resolve(&t);
        let (ptr, len, el) = match &t {
            Ty::Array(el, n) => (format!("{}.a", tmp), n.to_string(), (**el).clone()),
            Ty::Vec(el) => (format!("{}.p", tmp), format!("{}.len", tmp), (**el).clone()),
            Ty::Ref(s, _) if matches!(**s, Ty::Slice(_)) => {
                let Ty::Slice(el) = &**s else { unreachable!() };
                (format!("{}.p", tmp), format!("{}.len", tmp), (**el).clone())
            }
            Ty::Str | Ty::String => {
                let s = if t == Ty::String { format!("(fl_str){{ {0}.p, {0}.len }}", tmp) } else { tmp.clone() };
                let hi = hi_c.map(|h| if *incl { format!("({} + 1)", h) } else { h }).unwrap_or(format!("{}.len", tmp));
                return Ok((format!("({{ {} {} = {}; fl_substr({}, {}, {}); }})", cty(&t), tmp, c, s, lo_c, hi), Ty::Str));
            }
            _ => return Err(format!("cannot slice {}", show(&self.deep(&t)))),
        };
        let hi = hi_c.map(|h| if *incl { format!("({} + 1)", h) } else { h }).unwrap_or(len.clone());
        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el))), m);
        self.use_ty(&st);
        // the base must stay addressable: take its address when it is a place
        // a const is a value (`#define c_X (..)`), not a place
        let place = (is_lvalue(base) && !c.starts_with("c_")) || c.starts_with("(*");
        let rv_array = matches!(t, Ty::Array(..)) && !place;
        if rv_array {
            // a temporary array: the slice outlives this expression, so the array lives on the heap
            let bind = format!("{0}* {1}__p = malloc(sizeof({0})); *{1}__p = {2};", cty(&t), tmp, c);
            let ptr = format!("{}__p->a", tmp);
            return Ok((format!("({{ {} uint64_t __a = {}, __b = {}; fl_range_check(__a, __b, {}); ({}){{ {} + __a, __b - __a }}; }})", bind, lo_c, hi, len, cty(&st), ptr), st));
        }
        let bind = if place { format!("{0}* {1}__p = &{2}; {0} {1} = *{1}__p;", cty(&t), tmp, c) } else { format!("{} {} = {};", cty(&t), tmp, c) };
        let ptr = if place { ptr.replacen(&tmp, &format!("{}__p->", tmp), 1).replace("->.", "->") } else { ptr };
        Ok((format!("({{ {} uint64_t __a = {}, __b = {}; fl_range_check(__a, __b, {}); ({}){{ {} + __a, __b - __a }}; }})", bind, lo_c, hi, len, cty(&st), ptr), st))
    }

    pub fn vec_lit(&mut self, xs: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let hint = match expect.map(|t| self.resolve(t)) {
            Some(Ty::Vec(e)) => Some(*e),
            _ => None,
        };
        let el = hint.unwrap_or_else(|| self.new_var());
        let mut parts = Vec::new();
        for x in xs {
            let (c, _) = self.expr_coerce(x, &el)?;
            parts.push(self.slot(c, &el));
        }
        let t = Ty::Vec(Box::new(el.clone()));
        self.use_ty(&t);
        let v = self.fresh("vl");
        let mut s = format!("({{ {0} {1}; {1}.len = {1}.cap = {2}; {1}.p = malloc(({2} ? {2} : 1) * sizeof *{1}.p); ", cty(&t), v, xs.len());
        for (k, p) in parts.iter().enumerate() {
            s.push_str(&format!("{}.p[{}] = {}; ", v, k, p));
        }
        s.push_str(&format!("{}; }})", v));
        Ok((s, t))
    }

    pub fn vec_rep(&mut self, x: &Expr, n: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        let hint = match expect.map(|t| self.resolve(t)) {
            Some(Ty::Vec(e)) => Some(*e),
            _ => None,
        };
        let (xc, xt) = match &hint {
            Some(h) => self.expr_coerce(x, h)?,
            None => self.expr(x, None)?,
        };
        let (nc, _) = self.expr_coerce(n, &Ty::Int("usize"))?;
        let t = Ty::Vec(Box::new(xt.clone()));
        self.use_ty(&t);
        let v = self.fresh("vr");
        let cl = self.clone_code(&format!("{}__x", v), &xt)?;
        Ok((format!("({{ {0} {1}; {2} {1}__x = {3}; uint64_t __n = {4}; {1}.len = {1}.cap = __n; {1}.p = malloc((__n ? __n : 1) * sizeof *{1}.p); for (uint64_t __k = 0; __k < __n; __k++) {1}.p[__k] = __k + 1 < __n ? {5} : {1}__x; {1}; }})", cty(&t), v, fty(&xt), xc, nc, cl), t))
    }

    // ---- methods
    pub fn method(&mut self, recv: &Expr, m: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        // `thread::current().id()`: the calling thread's id
        if m == "id" && args.is_empty() && matches!(recv, Expr::Call(n, _, a) if a.is_empty() && matches!(n.as_str(), "thread::current" | "std::thread::current" | "current")) {
            return self.call("__fl_thread_id", &[], &[], expect);
        }
        // unchecked forms whose precondition the caller guarantees: the checked form gives the same value
        if m == "unwrap_unchecked" && args.is_empty() && !self.own_method(recv, m) {
            return self.method(recv, "unwrap", targs, args, expect);
        }
        // thread::Builder::new()[.name(..)][.stack_size(n)].spawn(f): io::Result<JoinHandle>
        if m == "spawn" && args.len() == 1 {
            let mut stack = None;
            let mut r = recv;
            let mut ok = false;
            loop {
                match r {
                    Expr::MCall(inner, bm, _, ba) if (bm == "stack_size" || bm == "name") && ba.len() == 1 => {
                        if bm == "stack_size" && stack.is_none() {
                            stack = Some(ba[0].clone());
                        }
                        r = inner;
                    }
                    Expr::Call(n, _, ca) if ca.is_empty() && (n == "Builder::new" || n.ends_with("thread::Builder::new")) => {
                        ok = true;
                        break;
                    }
                    _ => break,
                }
            }
            // a builder held in a value (`self.builder.spawn(f)`): its stack size, or the default
            if !ok && matches!(self.peek_ty(recv).map(|t| { let t = self.deref_code("", &t).1; self.deep(&t) }), Some(Ty::Named(ref n)) if n == "FlThreadBuilder") {
                let (bc, bt) = self.expr(recv, None)?;
                let (bc, _) = self.deref_code(&bc, &bt);
                let f = args[0].clone();
                let (c, t) = self.spawn_with(&f, Some(format!("({{ uint64_t __st = ({}).m_stack; __st ? __st : (uint64_t)8388608; }})", bc)))?;
                let rt = Ty::Res(Box::new(t), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                return Ok((format!("(({}){{ .tag = 0, .u.ok = {} }})", cty(&rt), c), rt));
            }
            if ok {
                let stack_code = match stack {
                    Some(e) => Some(self.expr_coerce(&e, &Ty::Int("usize"))?.0),
                    None => None,
                };
                // a function given by name runs as a closure calling it
                let f = match &args[0] {
                    Expr::Var(n) if self.lookup(n).is_none() => Expr::Closure(vec![], Box::new(Expr::Call(n.clone(), vec![], vec![]))),
                    e => e.clone(),
                };
                let (c, t) = self.spawn_with(&f, stack_code)?;
                let rt = Ty::Res(Box::new(t), Box::new(Ty::Named("IoError".into())));
                self.use_ty(&rt);
                return Ok((format!("(({}){{ .tag = 0, .u.ok = {} }})", cty(&rt), c), rt));
            }
        }
        // slice::get_unchecked(_mut)(i or range): the element / subslice without the bounds check (in-bounds is the
        // caller's promise, so the checked index computes the same value)
        if matches!(m, "get_unchecked" | "get_unchecked_mut") && args.len() == 1 {
            let mut rt = self.peek_ty(recv).map(|t| self.deep(&t));
            while let Some(Ty::Ref(i, _)) = rt {
                rt = Some(*i);
            }
            if matches!(rt, Some(Ty::Array(..) | Ty::Slice(_) | Ty::Vec(_) | Ty::Str | Ty::String)) {
                let ix = Expr::Index(Box::new(Expr::Deref(Box::new(Expr::Ref(m.ends_with("_mut"), Box::new(recv.clone()))))), Box::new(args[0].clone()));
                return self.expr(&Expr::Ref(m.ends_with("_mut"), Box::new(ix)), expect);
            }
        }
        // a temporary Option / Result with a destructor that is only looked at (`f().is_ok()`, `f().as_ref()`):
        // it lives until the enclosing statement ends
        if self.defer_temps.is_some() && matches!(m, "is_ok" | "is_err" | "is_some" | "is_none" | "as_ref" | "as_mut" | "as_deref" | "as_deref_mut") && args.is_empty() && matches!(recv, Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..)) {
            let rt = self.peek_ty(recv).map(|t| self.deep(&t));
            if let Some(d) = rt {
                if matches!(d, Ty::Opt(_) | Ty::Res(..)) && !has_var(&d) && crate::emit::needs_drop_glue(self.g, &d, 0) {
                    let (rc, rt) = self.expr(recv, None)?;
                    let tmp = self.fresh("btmp");
                    let glue = self.drop_glue(&tmp, &d)?;
                    self.defer_temps.as_mut().unwrap().push((format!("{} {}; uint8_t {}_f = 0;", cty(&d), tmp, tmp), format!("if ({}_f) {{ {}}} ", tmp, glue)));
                    let name = format!("__recv_{}", tmp);
                    self.scopes.last_mut().unwrap().push((name.clone(), rt, tmp.clone()));
                    let r = self.method(&Expr::Var(name.clone()), m, targs, args, expect);
                    for sc in self.scopes.iter_mut() {
                        sc.retain(|x| x.0 != name);
                    }
                    let (c, t) = r?;
                    return Ok((format!("({{ {0} = {1}; {0}_f = 1; {2}; }})", tmp, rc, c), t));
                }
            }
        }
        let r = match self.method_inner(recv, m, targs, args, expect) {
            // `o.as_deref()` is `o.as_ref().map(|x| x.deref())` (and the same mutably)
            Err(e) if matches!(m, "as_deref" | "as_deref_mut") && args.is_empty() && e.starts_with("no method") => {
                let (r, d) = if m == "as_deref" { ("as_ref", "deref") } else { ("as_mut", "deref_mut") };
                let inner = Expr::MCall(Box::new(recv.clone()), r.into(), vec![], vec![]);
                let f = Expr::Closure(vec![(Pat::Bind("__d".into()), None)], Box::new(Expr::MCall(Box::new(Expr::Var("__d".into())), d.into(), vec![], vec![])));
                self.method_inner(&inner, "map", &[], &[f], expect).map_err(|_| e)?
            }
            r => r?,
        };
        // a variable passed by value to a method is moved into it
        for a in args {
            if let Expr::Var(n) = a {
                if let Some((t, _)) = self.lookup(n) {
                    if !matches!(self.resolve(&t), Ty::Closure(_)) {
                        self.consume(a, &t);
                    }
                }
            }
        }
        Ok(r)
    }

    fn method_inner(&mut self, recv: &Expr, m: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let targs: Vec<Ty> = targs.iter().map(|t| self.src_ty(t)).collect();
        // a mutating slice method on `v[a..b]`: the receiver is that slice of the place, borrowed mutably
        if let Expr::Index(_, ix) = recv {
            if matches!(**ix, Expr::Range(..)) && matches!(m, "sort" | "sort_unstable" | "sort_by" | "sort_by_key" | "sort_unstable_by" | "sort_unstable_by_key" | "sort_by_cached_key" | "reverse" | "swap" | "fill" | "copy_from_slice" | "clone_from_slice" | "rotate_left" | "rotate_right" | "iter_mut" | "fill_with") {
                return self.method(&Expr::Ref(true, Box::new(recv.clone())), m, &targs, args, expect);
            }
        }
        // `opt.map(f).unwrap_or_default()` where a T is wanted: f is expected to produce a T
        if let (true, Expr::MCall(inner, im, _, _), Some(want)) = (matches!(m, "unwrap" | "expect" | "unwrap_or_default" | "unwrap_or" | "unwrap_or_else"), recv, expect) {
            if im == "map" && !matches!(self.resolve(want), Ty::Var(_)) && matches!(self.peek_ty(inner).map(|t| self.resolve(&t)), Some(Ty::Opt(_))) {
                let ot = Ty::Opt(Box::new(want.clone()));
                let (c, t) = self.expr(recv, Some(&ot))?;
                let tmp = self.fresh("om");
                let nm = format!("__om{}", self.n);
                self.scopes.push(vec![(nm.clone(), t.clone(), tmp.clone())]);
                let r = self.method(&Expr::Var(nm), m, &targs, args, expect);
                self.scopes.pop();
                let (rc, rt2) = r?;
                return Ok((format!("({{ {} {} = {}; {}; }})", cty(&self.resolve(&t)), tmp, c, rc), rt2));
            }
        }
        // `x.try_into().unwrap()` where an array is wanted: the conversion is told its target
        if let (true, Expr::MCall(_, tm, _, ta), Some(want)) = (matches!(m, "unwrap" | "expect"), recv, expect) {
            if tm == "try_into" && ta.is_empty() && (matches!(self.resolve(want), Ty::Array(..)) || matches!(self.resolve(want), Ty::Ref(ref i, _) if matches!(self.resolve(i), Ty::Array(..)))) {
                let rt = Ty::Res(Box::new(want.clone()), Box::new(self.new_var()));
                let (c, t) = self.expr(recv, Some(&rt))?;
                let tmp = self.fresh("ti");
                let nm = format!("__ti{}", self.n);
                self.scopes.push(vec![(nm.clone(), t.clone(), tmp.clone())]);
                let r = self.method(&Expr::Var(nm), m, &targs, args, expect);
                self.scopes.pop();
                let (rc, rt2) = r?;
                return Ok((format!("({{ {} {} = {}; {}; }})", cty(&self.resolve(&t)), tmp, c, rc), rt2));
            }
        }
        if TERMINALS.contains(&m) && (is_chain(recv) || (m != "next" && self.user_iter(recv))) {
            return self.pipeline(recv, Terminal::Method(m.to_string(), args.to_vec(), targs), expect);
        }
        if (SOURCES.contains(&m) || ADAPTERS.contains(&m)) && !matches!(m, "split" | "lines") {
            // an iterator stored or returned instead of consumed
            if m != "iter" || !args.is_empty() {
                // fall through for user methods with these names
            }
        }
        if matches!(m, "push" | "pop" | "peek" | "len" | "is_empty" | "clear" | "capacity" | "into_vec" | "into_sorted_vec" | "drain" | "reserve") {
            if let Some(r) = self.heap_method(recv, m, args, expect)? {
                return Ok(r);
            }
        }
        // an iterator chain used as a value (stored, passed, returned): materialise it
        if (ADAPTERS.contains(&m) || matches!(m, "cycle" | "chain" | "map_while" | "fuse" | "peekable" | "scan")) && (is_chain(recv) || self.needs_lazy(recv)) && !self.own_method(recv, m) {
            return self.materialize(&Expr::MCall(Box::new(recv.clone()), m.to_string(), targs.clone(), args.to_vec()));
        }
        // `f.write_str(s)` on a Formatter writes s as it is: `write!(f, "{}", s)`
        // Debug builders kept in variables: created from a formatter, then field / entry / finish on the variable
        if matches!(m, "debug_struct" | "debug_tuple" | "debug_list" | "debug_set") && args.len() <= 1 && !self.own_method(recv, m) {
            if let Some(r) = self.dbg_builder_new(recv, m, args)? {
                return Ok(r);
            }
        }
        // only a builder held in a place (`dbg.field(..)`, `dbg.field(..).field(..)`): a chain from
        // `f.debug_struct(..)` is the chained form handled at finish, and peeking it at every link is exponential
        let mut root = recv;
        while let Expr::MCall(r, mm, _, _) = root {
            if !matches!(mm.as_str(), "field" | "entry") {
                break;
            }
            root = r;
        }
        let held = matches!(root, Expr::Var(_) | Expr::Field(..) | Expr::Deref(_));
        if held && matches!(m, "field" | "entry" | "finish" | "finish_non_exhaustive") && !self.own_method(recv, m) {
            let is_b = |x: &Self, t: &Ty| matches!(x.deep(t), Ty::Named(ref n) if n == "FlDbgB") || matches!(x.deep(t), Ty::Ref(ref i, _) if matches!(**i, Ty::Named(ref n) if n == "FlDbgB"));
            if let Some(t) = self.peek_ty(recv) {
                if is_b(self, &t) {
                    return self.dbg_builder_step(recv, m, args);
                }
            }
        }
        // Formatter flags flint does not carry per call: `{:#}` alternate (pretty only for {:#?}), no width / precision
        if matches!(m, "alternate" | "width" | "precision" | "sign_plus" | "sign_minus" | "sign_aware_zero_pad") && args.is_empty() && !self.own_method(recv, m) {
            if let Some(t) = self.peek_ty(recv) {
                let is_f = match self.deep(&t) { Ty::Formatter => true, Ty::Ref(i, _) => matches!(*i, Ty::Formatter), _ => false };
                if is_f {
                    let _ = self.expr(recv, None)?;
                    return Ok(match m {
                        "alternate" => ("((bool)fl_pretty)".into(), Ty::Bool),
                        "width" | "precision" => {
                            let ot = Ty::Opt(Box::new(Ty::Int("usize")));
                            self.use_ty(&ot);
                            (opt_none(&cty(&ot)), ot)
                        }
                        _ => ("((bool)0)".into(), Ty::Bool),
                    });
                }
            }
        }
        // `f.write_char(c)`: the char as it is
        if m == "write_char" && args.len() == 1 && !self.own_method(recv, m) {
            let (_, rt) = self.expr(recv, None)?;
            let fmt_recv = match self.deep(&rt) {
                Ty::Formatter => true,
                Ty::Ref(i, _) => matches!(*i, Ty::Formatter) || matches!(&*i, Ty::Ref(j, _) if matches!(**j, Ty::Formatter)),
                _ => false,
            };
            if fmt_recv {
                return self.expr(&Expr::Write(Box::new(recv.clone()), false, "{}".into(), args.to_vec()), expect);
            }
        }
        if (m == "write_str" || m == "pad") && args.len() == 1 && !self.own_method(recv, m) {
            let (_, rt) = self.expr(recv, None)?;
            let fmt_recv = match self.deep(&rt) {
                Ty::Formatter => true,
                Ty::Ref(i, _) => matches!(*i, Ty::Formatter) || matches!(&*i, Ty::Ref(j, _) if matches!(**j, Ty::Formatter)),
                _ => false,
            };
            if fmt_recv {
                return self.expr(&Expr::Write(Box::new(recv.clone()), false, "{}".into(), args.to_vec()), expect);
            }
        }
        // f.debug_struct("Name").field("a", &a).finish() and friends
        if (m == "finish" || m == "finish_non_exhaustive") && args.is_empty() {
            DEBUG_NON_EXHAUSTIVE.with(|c| c.set(m == "finish_non_exhaustive"));
            if let Some(r) = self.debug_builder(recv)? {
                return Ok(r);
            }
        }
        // map.entry(k).or_insert(v) / .and_modify(f).or_insert(v)
        if matches!(m, "or_insert" | "or_insert_with" | "or_default") {
            if let Expr::MCall(r2, em, _, ea) = recv {
                if em == "entry" && ea.len() == 1 {
                    return self.entry_call(r2, &ea[0], None, m, args);
                }
                if em == "and_modify" && ea.len() == 1 {
                    if let Expr::MCall(r3, em2, _, ea2) = &**r2 {
                        if em2 == "entry" && ea2.len() == 1 {
                            return self.entry_call(r3, &ea2[0], Some(&ea[0]), m, args);
                        }
                    }
                }
            }
        }
        // `s.parse()` with the target type coming from `.unwrap()`'s context
        let parse_hint = if matches!(m, "unwrap" | "expect" | "unwrap_or") { expect.cloned() } else { None };
        let (rc, rt) = match (recv, &parse_hint) {
            (Expr::MCall(r2, pm, pt, pa), Some(h)) if pm == "parse" && pt.is_empty() && pa.is_empty() => self.parse_call(r2, Some(h.clone()))?,
            // `Trait::f(..).unwrap()` with a known result: the call may need it to pick Self (`NumCast::from(1).unwrap()`)
            (Expr::Call(cn, _, _), Some(h)) if m != "unwrap_or" && cn.contains("::") && !matches!(self.resolve(h), Ty::Var(_)) && self.g.trait_sigs.contains_key(cn.rsplit_once("::").unwrap().0.rsplit("::").next().unwrap_or("")) => self.expr(recv, Some(&Ty::Opt(Box::new(h.clone()))))?,
            _ => {
                // `(*x).m()` where x has a user Deref and m needs the target mutably: the place comes from deref_mut
                if let Expr::Deref(inner) = recv {
                    let user = matches!(self.peek_ty(inner).map(|t| t.deref_all().clone()), Some(Ty::Named(n) | Ty::App(n, _)) if self.g.impls.contains(&(n.clone(), "DerefMut".into())));
                    if user {
                        if let Some(tt) = self.peek_ty(recv) {
                            if self.method_mutates(&tt, m) {
                                self.want_mut = true;
                            }
                        }
                    }
                }
                let r = self.expr(recv, None);
                self.want_mut = false;
                r?
            }
        };
        // an unsized [T] value (a slice tail of an unsized struct) is its fat pointer: methods see a &[T]
        // `r.clone()` on a reference to a type that is not Clone copies the reference (`&T: Clone`)
        if m == "clone" && args.is_empty() {
            if let Ty::Ref(inner, false) = self.resolve(&rt) {
                if !self.is_clone_ty(&self.deep(&inner)) {
                    return Ok((rc, self.resolve(&rt)));
                }
                // the context wants the reference itself (`T::clone` in generic code with T = &X): copy it
                if let Some(Ty::Ref(w, false)) = expect.map(|e| self.resolve(e)) {
                    if !matches!(self.resolve(&w), Ty::Var(_)) && self.deep(&w) == self.deep(&inner) {
                        return Ok((rc, self.resolve(&rt)));
                    }
                }
            }
        }
        // `(*boxed_dyn).m()`: the trait object is the fat pointer that was dereferenced
        let rc = match (self.resolve(&rt), rc.strip_prefix("(*").and_then(|x| x.strip_suffix(')'))) {
            (Ty::Dyn(_), Some(inner)) if inner.chars().try_fold(0i32, |d, c| match c { '(' => Some(d + 1), ')' if d == 0 => None, ')' => Some(d - 1), _ => Some(d) }) == Some(0) => inner.to_string(),
            _ => rc,
        };
        let rt = match self.resolve(&rt) {
            Ty::Slice(e) => Ty::Ref(Box::new(Ty::Slice(e)), true),
            Ty::Dyn(tr) => Ty::Ref(Box::new(Ty::Dyn(tr)), true), // a trait-object tail value: its fl_dyn
            _ => rt,
        };
        // raw-pointer arithmetic and access (references and raw pointers share a representation)
        // a raw pointer's as_ptr / as_mut_ptr (NonNull): the pointer itself
        if let Ty::Ptr(inner, pm) = self.resolve(&rt) {
            if let Some(r) = self.raw_ptr_method(&rc, &inner, pm, m, &targs, args)? {
                return Ok(r);
            }
        }
        if matches!(m, "as_ptr") && args.is_empty() {
            if let Ty::Ref(inner, _) = self.resolve(&rt) {
                if matches!(self.resolve(&inner), Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Named(_) | Ty::Unit | Ty::Tuple(_)) && !matches!(recv, Expr::Ref(..)) && self.resolve_method(&self.resolve(&inner), m)?.is_none() {
                    return Ok((rc, Ty::Ref(inner, true)));
                }
            }
        }
        if matches!(m, "add" | "offset" | "sub" | "wrapping_add" | "wrapping_sub" | "wrapping_offset" | "is_null" | "read" | "write" | "cast" | "offset_from") && !matches!(recv, Expr::Ref(..)) {
            if let Ty::Ref(inner, _) = self.resolve(&rt) {
                let inner_r = self.resolve(&inner);
                let real_writer = matches!(&inner_r, Ty::Dyn(_) | Ty::Vec(_)) || matches!(&inner_r, Ty::Named(n) if std_stream(n).is_some()) || matches!(&inner_r, Ty::App(n, _) if n == "Mutex");
                if !real_writer && (self.resolve_method(&inner_r, m)?.is_none() || m == "is_null" || m == "read") {
                    return Ok(match (m, args.len()) {
                        ("is_null", 0) => (format!("((void*)({}) == 0)", rc), Ty::Bool),
                        ("read", 0) => (format!("(*({}))", rc), (*inner).clone()),
                        ("write", 1) => {
                            let (v, _) = self.expr_coerce(&args[0], &inner)?;
                            (format!("(*({}) = {})", rc, v), Ty::Unit)
                        }
                        ("cast", 0) => {
                            let to = targs.first().cloned().unwrap_or_else(|| self.new_var());
                            let t = Ty::Ref(Box::new(to), true);
                            (format!("(({})({}))", cty(&t), rc), t)
                        }
                        ("offset_from", 1) => {
                            let (o, _) = self.expr(&args[0], None)?;
                            (format!("((int64_t)(({}) - ({})))", rc, o), Ty::Int("isize"))
                        }
                        (_, 1) => {
                            let (k, _) = self.expr(&args[0], Some(&Ty::Int("isize")))?;
                            let op = if m == "sub" || m == "wrapping_sub" { "-" } else { "+" };
                            (format!("(({}) {} ({}))", rc, op, k), rt.clone())
                        }
                        _ => return Err(format!("raw pointer .{}() is not supported", m)),
                    });
                }
            }
        }
        // Weak<T> methods (through any &Weak<T> references)
        {
            let (mut wc, mut wt) = (rc.clone(), self.resolve(&rt));
            while let Ty::Ref(i, _) = wt.clone() {
                if !matches!(self.resolve(&i), Ty::Ref(..) | Ty::Weak(_)) {
                    break;
                }
                wc = format!("(*{})", wc);
                wt = self.resolve(&i);
            }
            if let Ty::Weak(i) = wt.clone() {
                match (m, args.len()) {
                    ("clone", 0) => return Ok((self.weak_clone_code(&wc, &wt), wt)),
                    ("upgrade", 0) => {
                        let rct = Ty::Rc(i);
                        let ot = Ty::Opt(Box::new(rct.clone()));
                        self.use_ty(&ot);
                        let ptr = self.rc_box_ptr("__wu", &wt);
                        return Ok((format!("({{ __auto_type __wu = {}; {}; }})", wc, opt_of(&cty(&ot), &format!("fl_weak_upgrade({})", ptr), "__wu")), ot));
                    }
                    ("strong_count", 0) => {
                        let ptr = self.rc_box_ptr("__wq", &wt);
                        return Ok((format!("({{ __auto_type __wq = {}; fl_rc_strong({}); }})", wc, ptr), Ty::Int("usize")));
                    }
                    ("weak_count", 0) => {
                        let ptr = self.rc_box_ptr("__wq", &wt);
                        return Ok((format!("({{ __auto_type __wq = {}; fl_weak_weak({}); }})", wc, ptr), Ty::Int("usize")));
                    }
                    ("as_ptr", 0) => return Ok((wc, Ty::Ptr(i, false))),
                    ("ptr_eq", 1) => {
                        let (b, bt) = self.expr(&args[0], None)?;
                        let (b, bt) = match self.resolve(&bt) { Ty::Ref(j, _) => (format!("(*{})", b), self.resolve(&j)), t => (b, t) };
                        let pa = self.rc_box_ptr("__pa", &wt);
                        let pb = self.rc_box_ptr("__pb", &bt);
                        return Ok((format!("({{ __auto_type __pa = {}; __auto_type __pb = {}; (void*)({}) == (void*)({}); }})", wc, b, pa, pb), Ty::Bool));
                    }
                    _ => {}
                }
            }
        }
        // Rc::clone: copy the pointer and bump the strong count
        if m == "clone" && args.is_empty() && matches!(self.resolve(&rt), Ty::Rc(_)) {
            let t = self.resolve(&rt);
            return Ok((self.rc_clone_code(&rc, &t), t));
        }
        // a method whose receiver is declared through shared pointers around a box (`self: &Arc<Rc<Box<Self>>>`):
        // the layer of the receiver with those same pointers is what it takes
        {
            let shape = |fx: &Self, t: &Ty| {
                let (mut sh, mut t) = (String::new(), fx.raw(t));
                loop {
                    t = match t {
                        Ty::Rc(i) => { sh.push('r'); fx.raw(&i) }
                        Ty::Boxed(i) => { sh.push('b'); fx.raw(&i) }
                        _ => return sh,
                    };
                }
            };
            let (mut c0, mut t0) = (rc.clone(), self.raw(&rt));
            loop {
                let sh = shape(self, &t0);
                if sh.starts_with('r') && sh.contains('b') {
                    let name = format!("{}::{}", crate::syntax::type_key(&self.deep(&t0)), m);
                    if let Some(f) = self.g.funcs.get(&name) {
                        if let Some(st) = f.self_ty.clone().filter(|st| shape(self, st) == sh) {
                            let mut map: HashMap<String, Ty> = HashMap::new();
                            match_ty(&st, &self.deep(&t0), &mut map);
                            let gargs: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
                            let lv = self.is_place(recv) || c0.starts_with("(*");
                            return self.call_fn(&name, gargs, Some((c0, t0, lv)), args, expect);
                        }
                    }
                }
                match t0.clone() {
                    Ty::Ref(i, _) | Ty::Rc(i) if sh.contains('b') || matches!(t0, Ty::Ref(..)) => {
                        c0 = format!("(*{})", c0);
                        t0 = self.raw(&i);
                    }
                    _ => break,
                }
            }
        }
        // a method implemented on Box<T> itself (before auto-deref to T), at any depth of boxes
        {
            let (mut bc0, mut bt0) = (rc.clone(), self.resolve(&rt));
            while let Ty::Ref(i, _) = bt0.clone() {
                if !matches!(self.resolve(&i), Ty::Boxed(_)) {
                    break;
                }
                bc0 = format!("(*{})", bc0);
                bt0 = self.resolve(&i);
            }
            while let Ty::Boxed(inner) = bt0.clone() {
                // an integer literal at the bottom of the boxes: the integer type a method at this depth is for
                let ik = self.resolve(&inner);
                let mut depth = 1;
                let mut bottom = ik.clone();
                while let Ty::Boxed(i2) = bottom.clone() {
                    depth += 1;
                    bottom = self.resolve(&i2);
                }
                if let Ty::Int(n) = &bottom {
                    if n.starts_with('?') {
                        const INTS: &[&str] = &["i32", "isize", "usize", "i64", "u64", "u32", "u8", "i8", "u16", "i16"];
                        if let Some(k) = INTS.iter().find(|k| (1..=depth).any(|d| self.g.funcs.contains_key(&format!("{}{}::{}", "Box_".repeat(d), k, m)))) {
                            self.unify(&Ty::Int(k), &bottom, "method receiver")?;
                        }
                    }
                }
                let key = crate::syntax::type_key(&self.deep(&bt0));
                // `impl<A> Tr for Box<A>` needs a sized A: a boxed trait object goes on to its own methods
                let any_ok = !matches!(self.resolve(&inner), Ty::Dyn(_));
                let cand = [format!("{}::{}", key, m), if any_ok { "Box___any::".to_string() + m } else { String::new() }];
                if let Some(name) = cand.iter().find(|c| self.g.funcs.contains_key(*c)).cloned() {
                    let f = &self.g.funcs[&name];
                    let mut map: HashMap<String, Ty> = HashMap::new();
                    if let Some(st) = &f.self_ty {
                        match_ty(st, &bt0, &mut map);
                    }
                    let gargs: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
                    let lv = self.is_place(recv) || bc0.starts_with("(*");
                    return self.call_fn(&name, gargs, Some((bc0, bt0, lv)), args, expect);
                }
                bc0 = format!("(*{})", bc0);
                bt0 = ik;
            }
        }
        if m == "clone" && args.is_empty() {
            // (&Rc<T>).clone() / (&&Rc<T>).clone(): copy the pointer behind the references
            let (mut c0, mut t0) = (rc.clone(), self.raw(&rt));
            while let Ty::Ref(i, _) = t0.clone() {
                c0 = format!("(*{})", c0);
                t0 = self.raw(&i);
            }
            if let Ty::Rc(_) = t0 {
                return Ok((self.rc_clone_code(&c0, &t0), t0));
            }
        }
        if m == "clone" && args.is_empty() {
            // Box<T>::clone: a fresh box holding a clone of the contents
            let (mut c0, mut t0) = (rc.clone(), self.resolve(&rt));
            while let Ty::Ref(i, _) = t0.clone() {
                c0 = format!("(*{})", c0);
                t0 = self.resolve(&i);
            }
            if let Ty::Boxed(i) = &t0 {
                if !matches!(self.resolve(i), Ty::Dyn(_)) {
                    let inner = self.resolve(i);
                    let cl = self.clone_code("(*__bs)", &inner)?;
                    self.use_ty(&inner);
                    return Ok((format!("({{ {0}* __bs = {1}; {0}* __b = malloc(sizeof({0}) ? sizeof({0}) : 1); *__b = {2}; __b; }})", fty(&inner), c0, cl), t0));
                }
            }
        }
        let (bc, bt) = self.deref_code(&rc, &rt);
        // `(*x)` code is a place only when x is: a dereferenced call result (`borrow().m()`) is a temporary to drop
        let lv = self.is_place(recv) || (bc.starts_with("(*") && !matches!(recv, Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..)));
        let bt = self.resolve(&bt);
        if let Ty::Boxed(d) | Ty::Ref(d, _) | Ty::Rc(d) = &bt {
            if let Ty::Dyn(tr) = &**d {
                if matches!(tr.as_str(), "ToString" | "Display") && m == "to_string" && args.is_empty() && !self.g.trait_sigs.contains_key(tr.as_str()) {
                    // the object's printer, into a buffer
                    return Ok((format!("({{ fl_dyn __d = {}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); ((void (*)(const void*, FILE*))__d.vt[0])(__d.d, __ms); fclose(__ms); (fl_string){{ __mb, __ml, __ml + 1 }}; }})", bc), Ty::String));
                }
                if tr == "Write" && !self.g.trait_sigs.contains_key("Write") && matches!(m, "write" | "write_all" | "flush") {
                    let w = format!("((size_t (*)(void*, const uint8_t*, size_t))__dw.vt[0])");
                    let ok = if m == "write" { Ty::Int("usize") } else { Ty::Unit };
                    let rt = Ty::Res(Box::new(ok), Box::new(Ty::Named("IoError".into())));
                    self.use_ty(&rt);
                    if m == "flush" {
                        return Ok((format!("({{ fflush(stdout); ({}){{ .tag = 0 }}; }})", cty(&rt)), rt));
                    }
                    let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                    self.use_ty(&st);
                    let (b, _) = self.expr_coerce(args.first().ok_or("write needs a buffer")?, &st)?;
                    let val = if m == "write" { ".u.ok = __wn" } else { ".tag = 0" };
                    return Ok((format!("({{ fl_dyn __dw = {}; {} __wb = {}; size_t __wn = {}(__dw.d, __wb.p, __wb.len); (void)__wn; ({}){{ {} }}; }})", bc, cty(&st), b, w, cty(&rt), val), rt));
                }
                // `dyn Error` downcasts: the object's own type id (the prelude's hidden trait method) against T's
                if crate::syntax::dyn_base(tr) == "Error" && matches!(m, "is" | "downcast_ref" | "downcast_mut") && targs.len() == 1 && self.g.trait_sigs.get(crate::syntax::dyn_base(tr).as_str()).map_or(false, |v| v.iter().any(|f| f.name.ends_with("__fl_type_id"))) {
                    let want = self.src_ty(&targs[0]);
                    let (tid_dyn, tt) = self.dyn_call("__ad", tr, "__fl_type_id", &[])?;
                    let (tid_t, _) = self.call("TypeId::of", &[want.clone()], &[], None)?;
                    let eq = self.eq_code("__t1", "__t2", &tt)?;
                    let test = format!("({{ {0} __t1 = {1}; {0} __t2 = {2}; {3}; }})", cty(&tt), tid_dyn, tid_t, eq);
                    self.use_ty(&want);
                    return Ok(if m == "is" {
                        (format!("({{ fl_dyn __ad = {}; {}; }})", bc, test), Ty::Bool)
                    } else {
                        let rt = Ty::Opt(Box::new(Ty::Ref(Box::new(want.clone()), m == "downcast_mut")));
                        self.use_ty(&rt);
                        (format!("({{ fl_dyn __ad = {0}; {1} ? {2} : {3}; }})", bc, test, opt_some(&cty(&rt), &format!("({}*)__ad.d", cty(&want))), opt_none(&cty(&rt))), rt)
                    });
                }
                if tr == "Any" && !self.g.trait_sigs.contains_key("Any") && matches!(m, "is" | "downcast_ref" | "downcast_mut" | "downcast") && targs.len() == 1 {
                    // the vtable's one entry tags the concrete type
                    let want = self.src_ty(&targs[0]);
                    let tag = format!("fl_vt_Any_{}", crate::emit::mangle_any(&self.deep(&want)));
                    self.vtable("Any", &want)?;
                    let test = format!("(__ad.vt == {})", tag);
                    self.use_ty(&want);
                    return Ok(match m {
                        "is" => (format!("({{ fl_dyn __ad = {}; {}; }})", bc, test), Ty::Bool),
                        "downcast" => {
                            let rt = Ty::Res(Box::new(Ty::Boxed(Box::new(want.clone()))), Box::new(bt.clone()));
                            self.use_ty(&rt);
                            (format!("({{ fl_dyn __ad = {0}; {1} ? ({2}){{ .tag = 0, .u.ok = ({3}*)__ad.d }} : ({2}){{ .tag = 1, .u.err = __ad }}; }})", bc, test, cty(&rt), cty(&want)), rt)
                        }
                        _ => {
                            let rt = Ty::Opt(Box::new(Ty::Ref(Box::new(want.clone()), m == "downcast_mut")));
                            self.use_ty(&rt);
                            (format!("({{ fl_dyn __ad = {0}; {1} ? {2} : {3}; }})", bc, test, opt_some(&cty(&rt), &format!("({}*)__ad.d", cty(&want))), opt_none(&cty(&rt))), rt)
                        }
                    });
                }
                // an inherent method of the trait object type (`impl dyn Trait { fn m(&self) }`)
                let inherent = format!("dyn_{}::{}", crate::syntax::dyn_base(tr), m);
                if self.g.funcs.contains_key(&inherent) && !self.g.trait_sigs.get(tr.as_str()).map_or(false, |v| v.iter().any(|f| f.name.rsplit("::").next() == Some(m))) {
                    return self.call_fn(&inherent, vec![], Some((bc.clone(), bt.clone(), lv)), args, expect);
                }
                // RefCell<dyn Tr> is its contents: borrowing it is the trait object
                if matches!(m, "borrow" | "borrow_mut") && args.is_empty() && !self.g.trait_sigs.get(tr.as_str()).map_or(false, |v| v.iter().any(|f| f.name.rsplit("::").next() == Some(m))) {
                    return Ok((bc.clone(), Ty::Ref(d.clone(), m == "borrow_mut")));
                }
                return self.dyn_call(&bc, tr, m, args);
            }
        }
        if let Ty::App(an, aa) = &bt {
            if an == "OnceLock" && matches!((m, args.len()), ("get" | "get_mut" | "into_inner" | "take", 0) | ("set" | "get_or_init", 1)) {
                let el = aa[0].clone();
                let ot = Ty::Opt(Box::new(el.clone()));
                self.use_ty(&ot);
                let otc = cty(&ot);
                // the cell's Option, as a place
                let place = if lv { format!("{}* __ol = &{};", cty(&bt), bc) } else { format!("{0} __olv = {1}; {0}* __ol = &__olv;", cty(&bt), bc) };
                let cur = "__ol->m_v";
                return Ok(match m {
                    "get" | "get_mut" => {
                        let rt = Ty::Opt(Box::new(Ty::Ref(Box::new(el.clone()), m == "get_mut")));
                        self.use_ty(&rt);
                        let rtc = cty(&rt);
                        (format!("({{ {} {} ? {} : {}; }})", place, opt_is(&otc, cur), opt_some(&rtc, &format!("&{}", opt_val(&otc, cur))), opt_none(&rtc)), rt)
                    }
                    "into_inner" | "take" => (format!("({{ {} {} __ov = {}; {} = {}; __ov; }})", place, otc, cur, cur, opt_none(&otc)), ot),
                    "set" => {
                        let (v, _) = self.expr_coerce(&args[0], &el)?;
                        let rt = Ty::Res(Box::new(Ty::Unit), Box::new(el.clone()));
                        self.use_ty(&rt);
                        let rtc = cty(&rt);
                        (format!("({{ {} {} __sv = {}; {} __r; if ({}) {{ __r.tag = 1; __r.u.err = __sv; }} else {{ {} = {}; __r.tag = 0; }} __r; }})", place, cty(&el), v, rtc, opt_is(&otc, cur), cur, opt_some(&otc, "__sv")), rt)
                    }
                    _ => {
                        let f = self.callable(&args[0])?;
                        let (v, vt) = self.invoke(&f, vec![])?;
                        self.unify(&el, &vt, "get_or_init")?;
                        (format!("({{ {} if (!{}) {{ {} __iv = {}; if (!{}) {} = {}; }} &{}; }})", place, opt_is(&otc, cur), cty(&el), v, opt_is(&otc, cur), cur, opt_some(&otc, "__iv"), opt_val(&otc, cur)), Ty::Ref(Box::new(el), false))
                    }
                });
            }
            if an == "Mutex" && matches!(m, "lock" | "write" | "read" | "try_lock" | "try_write" | "try_read" | "into_inner" | "get_mut") {
                let el = aa[0].clone();
                if m == "into_inner" {
                    let rt = Ty::Res(Box::new(el.clone()), Box::new(Ty::Unit));
                    self.use_ty(&rt);
                    return Ok((format!("(({}){{ .tag = 0, .u.ok = ({}).m_val }})", cty(&rt), bc), rt));
                }
                let rt = Ty::Res(Box::new(Ty::Ref(Box::new(el.clone()), true)), Box::new(Ty::Unit));
                self.use_ty(&rt);
                if m == "get_mut" {
                    return Ok((format!("(({}){{ .tag = 0, .u.ok = &({}).m_val }})", cty(&rt), bc), rt));
                }
                if m == "read" || m == "try_read" {
                    let try_only = m == "try_read";
                    let flag = self.fresh("rlk");
                    let acquired = if try_only {
                        if let Some(dt) = self.defer_temps.as_mut() {
                            dt.push((format!("int {} = 0;", flag), format!("if ({}) __atomic_fetch_sub(&({}).m_lk, 1, __ATOMIC_RELEASE);", flag, bc)));
                        }
                        format!("({{ {}* __mx = &{}; uint32_t __c = __atomic_load_n(&__mx->m_lk, __ATOMIC_RELAXED); int __ok = !(__c & 0x80000000U) && __atomic_compare_exchange_n(&__mx->m_lk, &__c, __c + 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED); {} = __ok; __ok ? ({}){{ .tag = 0, .u.ok = &__mx->m_val }} : ({}){{ .tag = 1 }}; }})", cty(&bt), bc, flag, cty(&rt), cty(&rt))
                    } else {
                        self.pending_unlocks.push(format!("__atomic_fetch_sub(&({}).m_lk, 1, __ATOMIC_RELEASE);", bc));
                        format!("({{ {}* __mx = &{}; uint32_t __c; do {{ while ((__c = __atomic_load_n(&__mx->m_lk, __ATOMIC_RELAXED)) & 0x80000000U) sched_yield(); }} while (!__atomic_compare_exchange_n(&__mx->m_lk, &__c, __c + 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)); ({}){{ .tag = 0, .u.ok = &__mx->m_val }}; }})", cty(&bt), bc, cty(&rt))
                    };
                    return Ok((acquired, rt));
                }
                if m == "try_lock" || m == "try_write" {
                    let flag = self.fresh("tlk");
                    if let Some(dt) = self.defer_temps.as_mut() {
                        dt.push((format!("int {} = 0;", flag), format!("if ({}) __atomic_store_n(&({}).m_lk, 0, __ATOMIC_RELEASE);", flag, bc)));
                    }
                    return Ok((format!("({{ {}* __mx = &{}; uint32_t __ex = 0; int __ok = __atomic_compare_exchange_n(&__mx->m_lk, &__ex, 0x80000000U, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED); {} = __ok; __ok ? ({}){{ .tag = 0, .u.ok = &__mx->m_val }} : ({}){{ .tag = 1 }}; }})", cty(&bt), bc, flag, cty(&rt), cty(&rt)), rt));
                }
                // spin until we own the lock; the guard is released at the end of the statement or scope
                self.pending_unlocks.push(format!("__atomic_store_n(&({}).m_lk, 0, __ATOMIC_RELEASE);", bc));
                return Ok((format!("({{ {}* __mx = &{}; uint32_t __ex = 0; while (!__atomic_compare_exchange_n(&__mx->m_lk, &__ex, 0x80000000U, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {{ __ex = 0; sched_yield(); }} ({}){{ .tag = 0, .u.ok = &__mx->m_val }}; }})", cty(&bt), bc, cty(&rt)), rt));
            }
            if an == "JoinHandle" && m == "join" {
                let el = aa[0].clone();
                let rt = Ty::Res(Box::new(el.clone()), Box::new(Ty::Unit));
                self.use_ty(&rt);
                let v = if matches!(self.resolve(&el), Ty::Unit) { String::new() } else { ", .u.ok = __h->m_res".into() };
                return Ok((format!("({{ {}* __h = &{}; pthread_join((pthread_t)__h->m_th, 0); ({}){{ .tag = 0{} }}; }})", cty(&bt), bc, cty(&rt), v), rt));
            }
        }
        if (bt.is_int() || bt == Ty::Bool || matches!(bt, Ty::Ptr(..))) && matches!(m, "compare_exchange" | "compare_exchange_weak") && args.len() == 4 && (lv || bc.starts_with("(*")) {
            // atomics: compare_exchange(current, new, success, failure) -> Result<previous, actual>
            let (cur, _) = self.expr_coerce(&args[0], &bt)?;
            let (new, _) = self.expr_coerce(&args[1], &bt)?;
            let rt = Ty::Res(Box::new(bt.clone()), Box::new(bt.clone()));
            self.use_ty(&rt);
            let weak = if m == "compare_exchange_weak" { 1 } else { 0 };
            return Ok((format!("({{ {0} __e = {1}; int __ok = __atomic_compare_exchange_n(&{2}, &__e, {3}, {4}, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); ({5}){{ .tag = !__ok, .u.ok = __e }}; }})", cty(&bt), cur, bc, new, weak, cty(&rt)), rt));
        }
        if (bt.is_int() || bt == Ty::Bool || matches!(bt, Ty::Ptr(..)) && matches!(m, "load" | "store" | "swap")) && matches!(m, "fetch_add" | "fetch_sub" | "fetch_or" | "fetch_and" | "fetch_xor" | "fetch_max" | "fetch_min" | "load" | "store" | "swap") && !args.is_empty() || (m == "load" && args.len() == 1) {
            // atomics: the Ordering argument is accepted and treated as SeqCst
            if !(lv || bc.starts_with("(*")) {
                return Err(format!("atomic .{}() needs a place", m));
            }
            let code = match m {
                "load" => format!("__atomic_load_n(&{}, __ATOMIC_SEQ_CST)", bc),
                _ => {
                    let (v, _) = self.expr_coerce(&args[0], &bt)?;
                    match m {
                        "store" => return Ok((format!("__atomic_store_n(&{}, {}, __ATOMIC_SEQ_CST)", bc, v), Ty::Unit)),
                        "swap" => format!("__atomic_exchange_n(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                        "fetch_add" => format!("__atomic_fetch_add(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                        "fetch_sub" => format!("__atomic_fetch_sub(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                        "fetch_or" => format!("__atomic_fetch_or(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                        "fetch_xor" => format!("__atomic_fetch_xor(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                        "fetch_max" | "fetch_min" => format!("({{ {0}* __p = &{1}; {0} __v = {2}, __o = __atomic_load_n(__p, __ATOMIC_SEQ_CST); while (!(__o {3} __v ? 1 : __atomic_compare_exchange_n(__p, &__o, __v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))) {{}} __o; }})", cty(&bt), bc, v, if m == "fetch_max" { ">=" } else { "<=" }),
                        _ => format!("__atomic_fetch_and(&{}, {}, __ATOMIC_SEQ_CST)", bc, v),
                    }
                }
            };
            return Ok((code, bt.clone()));
        }
        if let Ty::Map(..) | Ty::Set(..) = bt {
            if !matches!(m, "iter" | "keys" | "values" | "borrow" | "borrow_mut") {
                return self.map_method(&bc, &bt, lv || bc.starts_with("(*"), m, args, expect);
            }
        }
        if let Ty::App(an, aa) = &bt {
            if an == "FlIter" {
                if let Some(r) = self.fliter_method(recv, &bc, &bt, aa[0].clone(), lv || bc.starts_with("(*"), m, &targs, args, expect)? {
                    return Ok(r);
                }
            }
            if an == "Cell" && aa.len() == 1 {
                let inner = self.resolve(&aa[0]);
                match (m, args.len(), &inner) {
                    ("as_slice_of_cells", 0, Ty::Slice(e)) => {
                        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::App("Cell".into(), vec![(**e).clone()])))), false);
                        self.use_ty(&st);
                        let tmp = self.fresh("cs");
                        return Ok((format!("({{ {} {} = {}; ({}){{ (void*){}.p, {}.len }}; }})", cty(&bt), tmp, bc, cty(&st), tmp, tmp), st));
                    }
                    ("as_array_of_cells", 0, Ty::Array(e, n)) => {
                        let at = Ty::Ref(Box::new(Ty::Array(Box::new(Ty::App("Cell".into(), vec![(**e).clone()])), *n)), false);
                        self.use_ty(&at);
                        return Ok((format!("(({})(&({})))", cty(&at), bc), at));
                    }
                    _ => {}
                }
            }
            if an == "Pin" && aa.len() == 1 {
                let inner_ptr = self.resolve(&aa[0]);
                let target = match &inner_ptr {
                    Ty::Ref(i, _) | Ty::Boxed(i) => Some((**i).clone()),
                    _ => None,
                };
                if let Some(t) = target {
                    match (m, args.len()) {
                        ("as_mut", 0) => {
                            let pt = Ty::App("Pin".into(), vec![Ty::Ref(Box::new(t), true)]);
                            self.use_ty(&pt);
                            return Ok((format!("(({}){{ .m_pointer = ({}).m_pointer }})", cty(&pt), bc), pt));
                        }
                        ("as_ref", 0) => {
                            let pt = Ty::App("Pin".into(), vec![Ty::Ref(Box::new(t), false)]);
                            self.use_ty(&pt);
                            return Ok((format!("(({}){{ .m_pointer = ({}).m_pointer }})", cty(&pt), bc), pt));
                        }
                        ("poll", 1) => {
                            let (cxc, _) = self.expr(&args[0], None)?;
                            let t = self.deep(&t);
                            // an async block's future: polling runs it to completion
                            if let Ty::Closure(id) = t {
                                if id >= GLOBAL_CLOSURE && self.g.closure_defs.borrow()[id - GLOBAL_CLOSURE].future {
                                    let tmp = self.fresh("fut");
                                    let (r, rt) = self.apply_global(id - GLOBAL_CLOSURE, &tmp, vec![])?;
                                    let poll_t = Ty::App("Poll".into(), vec![rt.clone()]);
                                    self.use_ty(&poll_t);
                                    let v = if matches!(self.resolve(&rt), Ty::Unit | Ty::Never) { format!("{}; ({}){{ .tag = 0 }}", r, cty(&poll_t)) } else { format!("({}){{ .tag = 0, .u.v_Ready.m_0 = {} }}", cty(&poll_t), r) };
                                    return Ok((format!("({{ (void)({}); T_env_{}* {} = *({}).m_pointer; {}; }})", cxc, id - GLOBAL_CLOSURE, tmp, bc, v), poll_t));
                                }
                            }
                            if self.resolve_method(&t, "poll")?.is_none() {
                                let poll_t = Ty::App("Poll".into(), vec![t.clone()]);
                                self.use_ty(&t);
                                self.use_ty(&poll_t);
                                let val_init = if matches!(t, Ty::Unit) {
                                    "0".to_string()
                                } else {
                                    format!("(*({}).m_pointer)", bc)
                                };
                                return Ok((format!("({{ (void)({}); ({}){{ .tag = 0, .u.v_Ready.m_0 = {} }}; }})", cxc, cty(&poll_t), val_init), poll_t));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if let Ty::Named(tn) | Ty::App(tn, _) = &bt {
            // a private method of another module is not seen: autoderef goes on to the Deref target
            let hidden = m != "deref" && !self.accessible(&format!("{}::{}", tn, m)) && self.g.impls.contains(&(tn.clone(), "Deref".into()));
            if let Some((name0, _)) = if hidden { None } else { self.resolve_method(&bt, m)? } {
                // `impl Tr for &&Foo` next to an inherent Foo method: the receiver's own reference depth decides
                let name0 = {
                    let depth = |t: &Ty| {
                        let mut d = 0;
                        let mut t = t.clone();
                        while let Ty::Ref(i, _) = t {
                            d += 1;
                            t = *i;
                        }
                        d
                    };
                    let tr = format!("{}__trait", name0);
                    let rd = depth(&self.deep(&rt));
                    match (self.g.funcs.get(&tr).and_then(|f| f.self_ty.clone()), self.g.funcs.get(&name0).and_then(|f| f.self_ty.clone())) {
                        (Some(ts), Some(is)) if depth(&ts) > 0 && depth(&ts) == rd && depth(&is) != rd => tr,
                        _ => name0,
                    }
                };
                // impls of the method for the type and for references to it (`impl M for X`, `for &X`, `for &&X`):
                // probed as Rust does, from the receiver as written inwards, each step by value and then by reference
                if let Some(list) = self.g.overloads.get(&name0).cloned() {
                    let depth = |t: &Ty| {
                        let mut d = 0;
                        let mut t = t.clone();
                        while let Ty::Ref(i, _) = t {
                            d += 1;
                            t = *i;
                        }
                        d
                    };
                    let depths: std::collections::HashSet<usize> = list.iter().filter_map(|c| self.g.funcs[c].self_ty.as_ref().map(|t| depth(t))).collect();
                    if depths.len() > 1 {
                        let (mut c0, mut t0) = (rc.clone(), self.deep(&rt));
                        loop {
                            for autoref in [false, true] {
                                for cand in &list {
                                    let f = &self.g.funcs[cand];
                                    let (Some(st), Some(sk)) = (f.self_ty.clone(), f.self_kind) else { continue };
                                    let fm: HashMap<String, Ty> = f.generics.iter().map(|g| (g.clone(), self.new_var())).collect();
                                    let st = subst(&st, &fm);
                                    let same = |fx: &Self, a: &Ty, b: &Ty| depth(a) == depth(b) && fx.fits(a, b);
                                    let hit = match (sk, autoref) {
                                        (SelfKind::Value, false) => same(self, &st, &t0),
                                        (_, false) => matches!(&t0, Ty::Ref(i, _) if same(self, &st, i)),
                                        (SelfKind::Value, true) => matches!(&st, Ty::Ref(si, _) if same(self, si, &t0)),
                                        (_, true) => same(self, &st, &t0),
                                    };
                                    if !hit {
                                        continue;
                                    }
                                    let gargs: Vec<Ty> = f.generics.iter().map(|g| fm[g].clone()).collect();
                                    let (code, ty) = if autoref {
                                        let at = Ty::Ref(Box::new(t0.clone()), sk == SelfKind::RefMut);
                                        self.use_ty(&t0);
                                        let lv0 = (lv && c0 == rc) || c0.starts_with("(*");
                                        (if lv0 && !addr_expr(&c0) { format!("(&{})", c0) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t0), c0) }, at)
                                    } else {
                                        (c0.clone(), t0.clone())
                                    };
                                    self.recv_exact = true;
                                    let r = self.call_fn(cand, gargs, Some((code, ty, true)), args, expect);
                                    self.recv_exact = false;
                                    return r;
                                }
                            }
                            match t0.clone() {
                                Ty::Ref(i, _) => {
                                    c0 = format!("(*{})", c0);
                                    t0 = *i;
                                }
                                _ => break,
                            }
                        }
                    }
                }
                // inherent methods of the same name on different instances (impl Foo<usize> / impl Foo<isize>):
                // the receiver's own type picks
                let by_self = if self.g.overloads.get(&name0).map_or(false, |l| l.iter().all(|c| self.g.funcs[c].trait_name.is_none())) { self.overload_by_self(&name0, vec![], &bt).0 } else { name0.clone() };
                let name = if by_self != name0 || self.g.overloads.get(&name0).map_or(false, |l| l.iter().all(|c| self.g.funcs[c].trait_name.is_none())) {
                    by_self
                } else if self.g.overloads.contains_key(&name0) {
                    if args.is_empty() {
                        // no arguments to go by: choose by the type the caller expects back
                        let list = self.g.overloads[&name0].clone();
                        let want = expect.map(|e| self.resolve(e));
                        list.iter().find(|c| want.as_ref().map_or(false, |w| self.fits(w, &self.g.funcs[*c].ret) && !matches!(w, Ty::Var(_)))).cloned().unwrap_or(name0)
                    } else {
                        let at = args.first().and_then(|a| self.peek_ty(a));
                        self.pick_overload(&name0, at.as_ref())
                    }
                } else {
                    name0
                };
                let gargs = {
                    let f = &self.g.funcs[&name];
                    let mut map: HashMap<String, Ty> = HashMap::new();
                    if let Some(st) = &f.self_ty {
                        match_ty(st, &bt, &mut map);
                    }
                    f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect::<Vec<_>>()
                };
                if !targs.is_empty() {
                    let f = &self.g.funcs[&name];
                    let own = crate::emit::targ_offset(f, targs.len());
                    for (k, t) in targs.iter().enumerate() {
                        if let Some(v) = gargs.get(own + k) {
                            self.unify(v, t, "type argument")?;
                        }
                    }
                }
                return self.call_fn(&name, gargs, Some((rc, rt, lv)), args, expect);
            }
        }
        if let Ty::Var(_) = bt {
            return Err(format!("type annotations needed before calling .{}()", m));
        }
        if !matches!(bt, Ty::Named(_) | Ty::App(..)) {
            if let Some((name, gargs)) = self.resolve_method(&bt, m)? {
                // an inherent std method (slice.iter(), v.len()) wins over a user trait method of the same name
                let inherent = matches!(bt, Ty::Vec(_) | Ty::Array(..) | Ty::Slice(_) | Ty::Str | Ty::String | Ty::Opt(_)) || matches!(&bt, Ty::Ref(i, _) if matches!(**i, Ty::Slice(_)));
                // iterator adapters and consumers (map, filter, sum, ..) are Option's own methods, not a Vec's or a slice's
                let seq_like = !matches!(bt, Ty::Opt(_));
                let shadowed = inherent && self.g.funcs[&name].trait_name.is_some() && (SOURCES.contains(&m) || (!seq_like && (ADAPTERS.contains(&m) || (TERMINALS.contains(&m) && m != "next"))) || (matches!(m, "len" | "is_empty" | "first" | "last" | "get" | "contains" | "iter" | "into_iter") && seq_like));
                if !shadowed {
                    // impls for several element types (`impl Foo for Vec<u32>`, `for Vec<i32>`) on a receiver whose
                    // element type a later line decides: the call is settled with the function's types
                    let cands: Vec<String> = self.g.overloads.get(&name).cloned().unwrap_or_default();
                    if cands.len() > 1 && has_var(&self.deep(&bt)) && targs.is_empty() {
                        let fits: Vec<String> = cands.iter().filter(|c| {
                            let Some(st) = self.g.funcs[*c].self_ty.clone() else { return false };
                            let fresh: HashMap<String, Ty> = self.g.funcs[*c].generics.iter().map(|g| (g.clone(), self.new_var())).collect();
                            self.fits(&subst(&st, &fresh), &bt)
                        }).cloned().collect();
                        if fits.len() > 1 {
                            let first = fits[0].clone();
                            let fresh: Vec<Ty> = self.g.funcs[&first].generics.iter().map(|_| self.new_var()).collect();
                            let cname = crate::emit::inst_name(&first, &fresh.iter().map(|t| self.deep(t)).collect::<Vec<_>>());
                            // typed against the first impl without fixing the receiver: its own copy of the self type
                            let fm: HashMap<String, Ty> = self.g.funcs[&first].generics.iter().cloned().zip(fresh.iter().cloned()).collect();
                            let st = subst(self.g.funcs[&first].self_ty.as_ref().unwrap(), &fm);
                            let rt2 = match self.resolve(&rt) { Ty::Ref(_, mm) if !matches!(st, Ty::Ref(..)) => Ty::Ref(Box::new(st), mm), _ => st };
                            let mark = self.reqs.len();
                            let (code, t) = self.call_fn(&first, fresh, Some((rc, rt2, lv)), args, expect)?;
                            // only the impl chosen at the end is instantiated
                            let mut k = mark;
                            while k < self.reqs.len() {
                                if self.reqs[k].0 == first {
                                    self.reqs.remove(k);
                                } else {
                                    k += 1;
                                }
                            }
                            self.n += 1;
                            let ph = format!("__FLOVL{}__", self.n);
                            self.pending_overloads.push((ph.clone(), fits, bt.clone()));
                            return Ok((code.replacen(&cname, &ph, 1), t));
                        }
                    }
                    let (name, gargs) = self.overload_by_self(&name, gargs, &bt);
                    // impls of one generic trait for the same type (`impl CompareTo<i64> for i64` and
                    // `CompareTo<u64>`): the arguments pick the impl
                    if cands.len() > 1 && !args.is_empty() && targs.is_empty() {
                        let ats: Vec<Option<Ty>> = args.iter().map(|a| self.peek_ty(a).map(|t| self.deep(&t))).collect();
                        let pick: Vec<String> = cands.iter().filter(|c| {
                            let f = &self.g.funcs[*c];
                            let st_ok = f.self_ty.as_ref().map_or(false, |st| {
                                let fresh: HashMap<String, Ty> = f.generics.iter().map(|g| (g.clone(), self.new_var())).collect();
                                self.fits(&subst(st, &fresh), &bt)
                            });
                            st_ok && f.params.len() == args.len() && f.params.iter().zip(&ats).all(|((_, pt), at)| at.as_ref().map_or(true, |at| !has_var(pt) && self.fits(pt, at) || has_var(pt)))
                        }).cloned().collect();
                        if pick.len() == 1 && pick[0] != name {
                            let f = self.g.funcs[&pick[0]].clone();
                            let mut map = HashMap::new();
                            if let Some(st) = &f.self_ty {
                                match_ty(st, &bt, &mut map);
                            }
                            let g2: Vec<Ty> = f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect();
                            return self.call_fn(&pick[0], g2, Some((rc, rt, lv)), args, expect);
                        }
                    }
                    self.apply_targs(&name, &gargs, &targs)?;
                    return self.call_fn(&name, gargs, Some((rc, rt, lv)), args, expect);
                }
            }
        }
        if let Ty::Vec(e) | Ty::Array(e, _) = &bt {
            // a user trait implemented for slices (`impl Tr for &[T]` / `for [T]`), reached through Vec / array auto-ref
            let st = Ty::Slice(e.clone());
            if self.g.funcs.contains_key(&format!("slice::{}", m)) {
                if let Some((name, gargs)) = self.resolve_method(&st, m)? {
                    self.apply_targs(&name, &gargs, &targs)?;
                    return self.call_fn(&name, gargs, Some((rc, rt, lv)), args, expect);
                }
            }
        }
        // a user type that derefs to another: look the method up on the target
        if let Ty::Named(n) | Ty::App(n, _) = &bt {
            if m != "deref" && self.g.impls.contains(&(n.clone(), "Deref".into())) && self.resolve_method(&bt, "deref")?.is_some() {
                let d = Expr::MCall(Box::new(recv.clone()), "deref".into(), vec![], vec![]);
                let target = self.peek_ty(&d).map(|t| self.deref_code("", &t).1);
                if target.as_ref().map_or(false, |t| self.resolve(t) != bt) {
                    // a method that needs the target mutably reaches it through DerefMut
                    let tt = target.unwrap();
                    if m != "deref_mut" && self.method_mutates(&tt, m) && self.resolve_method(&bt, "deref_mut")?.is_some() {
                        let dm = Expr::MCall(Box::new(recv.clone()), "deref_mut".into(), vec![], vec![]);
                        return self.method(&dm, m, &targs, args, expect);
                    }
                    return self.method(&d, m, &targs, args, expect);
                }
            }
        }
        let blv = lv || bc.starts_with("(*");
        let r = self.builtin_method(&bc, &bt, blv, m, &targs, args, expect, recv);
        // the integer helpers widen through 64 bits: 128-bit integers widen through 128
        let r = match (r, &bt) {
            (Ok((code, rt)), Ty::Int(k)) if k.ends_with("128") => Ok((code.replace("(uint64_t)", "(unsigned __int128)").replace("~0ULL", "~(unsigned __int128)0").replace("0ULL - ", "(unsigned __int128)0 - "), rt)),
            (r, _) => r,
        };
        match r {
            Err(e) if SOURCES.contains(&m) => self.materialize(&Expr::MCall(Box::new(recv.clone()), m.to_string(), targs.clone(), args.to_vec())).map_err(|_| e),
            r => r,
        }
    }

    // turbofish arguments on a method name its own generics (the last ones)
    fn apply_targs(&mut self, name: &str, gargs: &[Ty], targs: &[Ty]) -> R<()> {
        if targs.is_empty() {
            return Ok(());
        }
        let own = crate::emit::targ_offset(&self.g.funcs[name], targs.len());
        for (k, t) in targs.iter().enumerate() {
            if let Some(v) = gargs.get(own + k) {
                self.unify(v, t, "type argument")?;
            }
        }
        Ok(())
    }

    // is `e` an iterator object (a stored / passed iterator)?
    pub fn iter_obj(&mut self, e: &Expr) -> bool {
        if is_chain(e) {
            return false;
        }
        match self.peek_ty(e) {
            Some(t) => {
                let (_, t) = self.deref_code("", &t);
                matches!(self.resolve(&t), Ty::App(ref n, _) if n == "FlIter")
            }
            None => false,
        }
    }

    // collect an iterator chain into an iterator object
    pub fn materialize(&mut self, e: &Expr) -> R<(String, Ty)> {
        if let Some(r) = self.lazy_iter(e)? {
            return Ok(r);
        }
        // a pipeline whose source is this same iterator (an adapter the loop form lacks) would ask for it again
        let key = format!("{:?}", e);
        if MATERIALIZING.with(|m| m.borrow().contains(&key)) {
            return Err(format!("this iterator chain is not supported yet ({})", key.chars().take(80).collect::<String>()));
        }
        MATERIALIZING.with(|m| m.borrow_mut().push(key));
        let r = self.materialize_in(e);
        MATERIALIZING.with(|m| m.borrow_mut().pop());
        r
    }

    fn materialize_in(&mut self, e: &Expr) -> R<(String, Ty)> {
        let want = Ty::Vec(Box::new(self.new_var()));
        let (vc, vt) = self.pipeline(e, Terminal::Method("collect".into(), vec![], vec![want]), None)?;
        let el = match self.resolve(&vt) {
            Ty::Vec(el) => *el,
            other => return Err(format!("cannot store an iterator of {}", show(&other))),
        };
        let it = Ty::App("FlIter".into(), vec![el.clone()]);
        self.use_ty(&el);
        self.use_ty(&vt);
        self.use_ty(&it);
        Ok((format!("({{ {0} __mv = {1}; ({2}){{ .m_v = __mv, .m_lo = 0, .m_hi = __mv.len }}; }})", cty(&vt), vc, cty(&it)), it))
    }

    // per item type: `next` for an iterator object (lazy or buffered), and `fill` (drain a lazy one into its buffer)
    pub fn iter_helpers(&mut self, el: &Ty) -> R<(String, String)> {
        let it = Ty::App("FlIter".into(), vec![el.clone()]);
        let ot = Ty::Opt(Box::new(el.clone()));
        let vt = Ty::Vec(Box::new(el.clone()));
        self.use_ty(&it);
        self.use_ty(&ot);
        self.use_ty(&vt);
        let key = mangle(el);
        let (nx, fill) = (format!("fl_itnext_{}", key), format!("fl_itfill_{}", key));
        if self.helper_done.insert(nx.clone()) {
            let (itc, otc, vtc) = (cty(&it), cty(&ot), cty(&vt));
            self.helper_protos.push(format!("#ifndef HIP_{nx}\n#define HIP_{nx}\nstatic {otc} {nx}({itc}* it);\nstatic void {fill}({itc}* it);\n#endif\n"));
            self.helper_bodies.push(format!(
                "#ifndef HI_{nx}\n#define HI_{nx}\nstatic {otc} {nx}({itc}* it) {{ if (it->m_nx) return (({otc} (*)(void*))(uintptr_t)it->m_nx)((void*)(uintptr_t)it->m_st); if (it->m_lo < it->m_hi) return OJ_{otc}((it->m_v.p[it->m_lo++])); return ON_{otc}; }}\n\
static void {fill}({itc}* it) {{ if (!it->m_nx) return; {vtc} v = {{ 0 }}; for (;;) {{ {otc} o = (({otc} (*)(void*))(uintptr_t)it->m_nx)((void*)(uintptr_t)it->m_st); if (!OS_{otc}(o)) break; v.p = fl_grow(v.p, &v.cap, v.len + 1, sizeof *v.p); v.p[v.len++] = OV_{otc}(o); }} it->m_v = v; it->m_lo = 0; it->m_hi = v.len; it->m_nx = 0; }}\n#endif\n"
            ));
        }
        Ok((nx, fill))
    }

    // an iterator object over any iterable expression: lazy when possible, else its items buffered
    fn iter_value(&mut self, e: &Expr) -> R<(String, Ty)> {
        if let Some((c, t)) = self.lazy_iter(e)? {
            if let Ty::App(_, a) = self.resolve(&t) {
                return Ok((c, a[0].clone()));
            }
        }
        if self.iter_obj(e) {
            let (c, t) = self.expr(e, None)?;
            let (c, t) = self.deref_code(&c, &t);
            if let Ty::App(_, a) = self.resolve(&t) {
                return Ok((c, a[0].clone()));
            }
        }
        if self.user_iter(e) && !is_chain(e) {
            // a user Iterator: a node that calls its next()
            let (c, t) = self.expr(e, None)?;
            let (c, t) = self.deref_code(&c, &t);
            let t = self.resolve(&t);
            let (name, gargs) = self.resolve_method(&t, "next")?.ok_or("iterator without next()")?;
            self.scopes.push(vec![("__uiter".into(), t.clone(), "s->v".into())]);
            let r = self.call_fn_pub(&name, gargs, Some(("s->v".into(), t.clone(), true)), &[]);
            self.scopes.pop();
            let (call, ot) = r?;
            let el = match self.resolve(&ot) {
                Ty::Opt(x) => (*x).clone(),
                _ => return Err("next() must return an Option".into()),
            };
            self.use_ty(&t);
            let (code, _) = self.lazy_node("user", &el, vec![(cty(&t), "v".into(), c)], format!("return {};", call));
            return Ok((code, el));
        }
        let src = if is_chain(e) { e.clone() } else { Expr::MCall(Box::new(e.clone()), "into_iter".into(), vec![], vec![]) };
        let (c, t) = self.materialize(&src)?;
        match self.resolve(&t) {
            Ty::App(_, a) => Ok((c, a[0].clone())),
            _ => Err("internal: iterator object".into()),
        }
    }

    // a closure argument of an adapter as a closure value of type fn(params) -> ret
    fn adapter_fn(&mut self, f: &Expr, params: Vec<Ty>, ret: Ty) -> R<(String, Ty)> {
        let ft = Ty::FnBox(params, Box::new(ret), 0);
        let (c, t) = self.expr_coerce(f, &ft)?;
        self.unify(&ft, &t, "iterator adapter")?;
        let ft = self.resolve(&ft);
        self.use_ty(&ft);
        Ok((c, ft))
    }

    // build one lazy node: a heap state struct (fields given as C declarations + initial values) and its next()
    fn lazy_node(&mut self, kind: &str, el: &Ty, fields: Vec<(String, String, String)>, body: String) -> (String, Ty) {
        let it = Ty::App("FlIter".into(), vec![el.clone()]);
        let ot = Ty::Opt(Box::new(el.clone()));
        self.use_ty(&it);
        self.use_ty(&ot);
        self.n += 1;
        // helper names are per function (n counts within one function), and functions share chunks: the function
        // is part of the name, or two functions' nodes would collide in one C file
        let fh = { let mut h: u64 = 0xcbf2_9ce4_8422_2325; for b in self.cur_fn.bytes() { h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3); } h };
        let id = format!("{}_{:x}_{}", kind, fh & 0xffff_ffff, self.n);
        let st = format!("struct fl_lz_{}", id);
        let decls: String = fields.iter().map(|(t, n, _)| format!(" {} {};", t, n)).collect();
        let inits: Vec<String> = fields.iter().map(|(_, n, v)| format!(".{} = {}", n, v)).collect();
        self.helper_protos.push(format!("{} {{{} char _u; }};\n", st, decls));
        self.helper_bodies.push(format!("static {otc} fl_lzn_{id}(void* __p) {{ {st}* s = __p; {body} }}\n", otc = cty(&ot), id = id, st = st, body = body));
        let code = format!("({{ {st}* __s = malloc(sizeof *__s); *__s = ({st}){{ {} }}; ({itc}){{ .m_st = (uint64_t)(uintptr_t)__s, .m_nx = (uint64_t)(uintptr_t)fl_lzn_{id} }}; }})", if inits.is_empty() { "._u = 0".to_string() } else { inits.join(", ") }, st = st, itc = cty(&it), id = id);
        (code, it)
    }

    // a stored / returned iterator chain built from lazy nodes, so items are computed on demand (in order, and
    // infinite sources work). None when the chain has nothing that needs laziness (it is buffered instead).
    pub fn lazy_iter(&mut self, e: &Expr) -> R<Option<(String, Ty)>> {
        let some = |e: &Ty| Ty::Opt(Box::new(e.clone()));
        match e {
            // an unbounded range `a..`
            Expr::Range(lo, hi, _) if matches!(&**hi, Expr::Var(v) if v == "..") => {
                let (c, t) = self.expr(lo, None)?;
                let t = self.resolve(&t); // an integer literal's type stays open: later uses decide it
                if !matches!(t, Ty::Int(_) | Ty::Char) {
                    return Ok(None);
                }
                let otc = cty(&some(&t));
                let (code, it) = self.lazy_node("from", &t, vec![(cty(&t), "cur".into(), c)], format!("return OJ_{otc}((s->cur++));"));
                Ok(Some((code, it)))
            }
            Expr::Call(n, _, a) => {
                let n = n.trim_start_matches("std::").trim_start_matches("iter::");
                match (n, a.len()) {
                    ("repeat", 1) => {
                        let (c, t) = self.expr(&a[0], None)?;
                        let t = self.deep(&t);
                        let otc = cty(&some(&t));
                        let cl = self.clone_code("s->v", &t)?;
                        let (code, it) = self.lazy_node("rep", &t, vec![(fty(&t), "v".into(), c)], format!("return OJ_{otc}(({cl}));"));
                        Ok(Some((code, it)))
                    }
                    ("repeat_with", 1) => {
                        let r = self.new_var();
                        let (fc, ft) = self.adapter_fn(&a[0], vec![], r.clone())?;
                        let t = self.deep(&r);
                        let otc = cty(&some(&t));
                        let (code, it) = self.lazy_node("repw", &t, vec![(cty(&ft), "f".into(), fc)], format!("return OJ_{otc}(({}));", sval(&self.resolve(&t), "s->f.f(s->f.env)")));
                        Ok(Some((code, it)))
                    }
                    ("from_fn", 1) => {
                        let el = self.new_var();
                        let (fc, ft) = self.adapter_fn(&a[0], vec![], some(&el))?;
                        let t = self.deep(&el);
                        let (code, it) = self.lazy_node("ffn", &t, vec![(cty(&ft), "f".into(), fc)], "return s->f.f(s->f.env);".into());
                        Ok(Some((code, it)))
                    }
                    ("successors", 2) => {
                        let el = self.new_var();
                        let (c0, _) = self.expr_coerce(&a[0], &some(&el))?;
                        let (fc, ft) = self.adapter_fn(&a[1], vec![Ty::Ref(Box::new(el.clone()), false)], some(&el))?;
                        let t = self.deep(&el);
                        let otc = cty(&some(&t));
                        let (code, it) = self.lazy_node("succ", &t, vec![(otc.clone(), "nx".into(), c0), (cty(&ft), "f".into(), fc)], format!("{otc} r = s->nx; if (OS_{otc}(r)) s->nx = s->f.f(s->f.env, &OV_{otc}(r)); return r;"));
                        Ok(Some((code, it)))
                    }
                    _ => Ok(None),
                }
            }
            Expr::MCall(r, m, _, a) => {
                let m = m.as_str();
                let lazy_adapter = matches!((m, a.len()), ("map" | "filter" | "filter_map" | "inspect" | "take_while" | "skip_while" | "map_while", 1) | ("scan", 2) | ("take" | "skip" | "step_by" | "chain" | "zip", 1) | ("enumerate" | "fuse" | "cycle" | "peekable", 0));
                if !lazy_adapter {
                    return Ok(None);
                }
                // only worth it when something below needs laziness: a closure, an infinite source, an iterator object
                // peekable/fuse over an eager chain: the buffered iterator object already peeks and stays exhausted
                if matches!(m, "peekable" | "fuse") && a.is_empty() && is_chain(r) && !self.needs_lazy(r) {
                    return Ok(Some(self.materialize(r)?));
                }
                // (a chain always is: a loop pipeline has no two-source form)
                if !matches!(m, "map" | "filter" | "filter_map" | "inspect" | "take_while" | "skip_while" | "map_while" | "cycle" | "scan" | "chain") && !self.needs_lazy(r) {
                    return Ok(None);
                }
                // the wanted item type (`Box<dyn Iterator<Item = usize>>`), before any literal's type is fixed
                let hint = self.iter_hint.take();
                if let (Some(h), true) = (&hint, matches!(m, "filter" | "inspect" | "take_while" | "skip_while" | "take" | "skip" | "step_by" | "fuse" | "cycle" | "chain" | "peekable")) {
                    self.iter_hint = Some(h.clone());
                }
                let (ic, el) = self.iter_value(r)?;
                self.iter_hint = None;
                let (nx, fill) = self.iter_helpers(&el)?;
                let itc = cty(&Ty::App("FlIter".into(), vec![el.clone()]));
                let otc = cty(&some(&el));
                let inner = (itc.clone(), "in".to_string(), ic);
                let next = format!("{nx}(&s->in)");
                let node = match (m, a.len()) {
                    ("map", 1) => {
                        let rv = self.new_var();
                        if let Some(h) = &hint {
                            let _ = self.unify(&rv, h, "iterator item");
                        }
                        let (fc, ft) = self.adapter_fn(&a[0], vec![el.clone()], rv.clone())?;
                        let b = self.deep(&rv);
                        let obc = cty(&some(&b));
                        self.lazy_node("map", &b, vec![inner, (cty(&ft), "f".into(), fc)], format!("{otc} o = {next}; if (!OS_{otc}(o)) return ON_{obc}; return OJ_{obc}(({}));", sval(&self.resolve(&b), &format!("s->f.f(s->f.env, OV_{otc}(o))"))))
                    }
                    ("filter", 1) => {
                        let (fc, ft) = self.adapter_fn(&a[0], vec![Ty::Ref(Box::new(el.clone()), false)], Ty::Bool)?;
                        self.lazy_node("filter", &el, vec![inner, (cty(&ft), "f".into(), fc)], format!("for (;;) {{ {otc} o = {next}; if (!OS_{otc}(o) || s->f.f(s->f.env, &OV_{otc}(o))) return o; }}"))
                    }
                    ("inspect", 1) => {
                        let (fc, ft) = self.adapter_fn(&a[0], vec![Ty::Ref(Box::new(el.clone()), false)], Ty::Unit)?;
                        self.lazy_node("insp", &el, vec![inner, (cty(&ft), "f".into(), fc)], format!("{otc} o = {next}; if (OS_{otc}(o)) s->f.f(s->f.env, &OV_{otc}(o)); return o;"))
                    }
                    ("filter_map" | "map_while", 1) => {
                        let rv = self.new_var();
                        let (fc, ft) = self.adapter_fn(&a[0], vec![el.clone()], some(&rv))?;
                        let b = self.deep(&rv);
                        let obc = cty(&some(&b));
                        let body = if m == "filter_map" {
                            format!("for (;;) {{ {otc} o = {next}; if (!OS_{otc}(o)) return ON_{obc}; {obc} r = s->f.f(s->f.env, OV_{otc}(o)); if (OS_{obc}(r)) return r; }}")
                        } else {
                            format!("if (s->done) return ON_{obc}; {otc} o = {next}; if (!OS_{otc}(o)) return ON_{obc}; {obc} r = s->f.f(s->f.env, OV_{otc}(o)); if (!OS_{obc}(r)) s->done = 1; return r;")
                        };
                        self.lazy_node(m, &b, vec![inner, (cty(&ft), "f".into(), fc), ("int".into(), "done".into(), "0".into())], body)
                    }
                    ("take_while" | "skip_while", 1) => {
                        let (fc, ft) = self.adapter_fn(&a[0], vec![Ty::Ref(Box::new(el.clone()), false)], Ty::Bool)?;
                        let body = if m == "take_while" {
                            format!("if (s->done) return ON_{otc}; {otc} o = {next}; if (OS_{otc}(o) && !s->f.f(s->f.env, &OV_{otc}(o))) {{ s->done = 1; return ON_{otc}; }} return o;")
                        } else {
                            format!("if (!s->done) for (;;) {{ {otc} o = {next}; if (!OS_{otc}(o)) return o; if (!s->f.f(s->f.env, &OV_{otc}(o))) {{ s->done = 1; return o; }} }} return {next};")
                        };
                        self.lazy_node(m, &el, vec![inner, (cty(&ft), "f".into(), fc), ("int".into(), "done".into(), "0".into())], body)
                    }
                    ("take" | "skip" | "step_by", 1) => {
                        let (nc, _) = self.expr_coerce(&a[0], &Ty::Int("usize"))?;
                        let body = match m {
                            "take" => format!("if (!s->n) return ON_{otc}; s->n--; return {next};"),
                            "skip" => format!("while (s->n) {{ s->n--; {otc} o = {next}; if (!OS_{otc}(o)) return o; }} return {next};"),
                            _ => format!("if (s->started) for (uint64_t k = 1; k < s->n; k++) {{ {otc} o = {next}; if (!OS_{otc}(o)) return o; }} s->started = 1; return {next};"),
                        };
                        self.lazy_node(m, &el, vec![inner, ("uint64_t".into(), "n".into(), nc), ("int".into(), "started".into(), "0".into())], body)
                    }
                    ("enumerate", 0) => {
                        let tt = Ty::Tuple(vec![Ty::Int("usize"), el.clone()]);
                        self.use_ty(&tt);
                        let otc2 = cty(&some(&tt));
                        let ttc = cty(&tt);
                        self.lazy_node("enum", &tt, vec![inner, ("uint64_t".into(), "i".into(), "0".into())], format!("{otc} o = {next}; if (!OS_{otc}(o)) return ON_{otc2}; return OJ_{otc2}((({ttc}){{ .m_0 = s->i++, .m_1 = OV_{otc}(o) }}));"))
                    }
                    ("fuse" | "peekable", 0) => return Ok(Some((format!("({})", inner.2), Ty::App("FlIter".into(), vec![el.clone()])))),
                    ("scan", 2) => {
                        let (sc, st) = self.expr(&a[0], None)?;
                        let st = self.deep(&st);
                        self.use_ty(&st);
                        let rv = self.new_var();
                        let (fc, ft) = self.adapter_fn(&a[1], vec![Ty::Ref(Box::new(st.clone()), true), el.clone()], some(&rv))?;
                        let b = self.deep(&rv);
                        let obc = cty(&some(&b));
                        self.lazy_node(
                            "scan",
                            &b,
                            vec![inner, (cty(&st), "st".into(), sc), (cty(&ft), "f".into(), fc), ("int".into(), "done".into(), "0".into())],
                            format!("if (s->done) return ON_{obc}; {otc} o = {next}; if (!OS_{otc}(o)) return ON_{obc}; {obc} r = s->f.f(s->f.env, &s->st, OV_{otc}(o)); if (!OS_{obc}(r)) s->done = 1; return r;"),
                        )
                    }
                    ("cycle", 0) => {
                        // the items once, then replayed from the buffer
                        self.lazy_node("cyc", &el, vec![inner], format!("{fill}(&s->in); if (!s->in.m_v.len) return ON_{otc}; if (s->in.m_lo >= s->in.m_hi) s->in.m_lo = 0; return {next};"))
                    }
                    ("chain", 1) => {
                        let (bc, bel) = self.iter_value(&a[0])?;
                        self.unify(&el, &bel, "chain")?;
                        self.lazy_node("chain", &el, vec![inner, (itc.clone(), "b".into(), bc)], format!("{otc} o = {next}; if (OS_{otc}(o)) return o; return {nx}(&s->b);"))
                    }
                    ("zip", 1) => {
                        let (bc, bel) = self.iter_value(&a[0])?;
                        let (bnx, _) = self.iter_helpers(&bel)?;
                        let bitc = cty(&Ty::App("FlIter".into(), vec![bel.clone()]));
                        let tt = Ty::Tuple(vec![el.clone(), bel.clone()]);
                        self.use_ty(&tt);
                        let (otc2, ttc, obc) = (cty(&some(&tt)), cty(&tt), cty(&some(&bel)));
                        self.lazy_node("zip", &tt, vec![inner, (bitc, "b".into(), bc)], format!("{otc} o = {next}; if (!OS_{otc}(o)) return ON_{otc2}; {obc} p = {bnx}(&s->b); if (!OS_{obc}(p)) return ON_{otc2}; return OJ_{otc2}((({ttc}){{ .m_0 = OV_{otc}(o), .m_1 = OV_{obc}(p) }}));"))
                    }
                    _ => return Ok(None),
                };
                Ok(Some(node))
            }
            _ => Ok(None),
        }
    }

    // does the receiver's type define a method of this name itself (user iterators keep their own `map`)?
    fn own_method(&mut self, recv: &Expr, m: &str) -> bool {
        let Some(t) = self.peek_ty(recv) else { return false };
        let (_, t) = self.deref_code("", &t);
        let t = self.resolve(&t);
        matches!(t, Ty::Named(_) | Ty::App(..)) && self.g.funcs.contains_key(&format!("{}::{}", crate::syntax::type_key(&t), m))
    }

    // does this chain contain something only a lazy iterator handles (a closure adapter, an infinite source,
    // an existing iterator object)?
    fn needs_lazy(&mut self, e: &Expr) -> bool {
        match e {
            // a terminal ends the chain: `it.next().map(f)` is Option::map
            Expr::MCall(_, m, _, _) if matches!(m.as_str(), "next" | "next_back" | "nth" | "last" | "peek" | "find" | "position" | "max" | "min" | "count" | "sum" | "fold" | "collect") => false,
            Expr::Range(_, hi, _) => matches!(&**hi, Expr::Var(v) if v == ".."),
            Expr::Call(n, _, _) if matches!(n.trim_start_matches("std::").trim_start_matches("iter::"), "repeat" | "repeat_with" | "from_fn" | "successors") => true,
            // (a closure adapter only on an iterator: Option::map / Option::filter are not lazy)
            Expr::MCall(r, m, _, _) => (matches!(m.as_str(), "map" | "filter" | "filter_map" | "inspect" | "take_while" | "skip_while" | "map_while" | "cycle" | "scan") && (is_chain(r) || self.iter_obj(r) || self.user_iter(r) || self.needs_lazy(r))) || self.needs_lazy(r) || (!is_chain(e) && self.iter_obj(e)),
            _ => self.iter_obj(e) || self.user_iter(e),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn fliter_method(&mut self, recv: &Expr, bc: &str, bt: &Ty, el: Ty, place: bool, m: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let bind = if place { format!("{}* __it = &{};", cty(bt), bc) } else { format!("{0} __itv = {1}; {0}* __it = &__itv;", cty(bt), bc) };
        let fill = if matches!(m, "next_back" | "len" | "size_hint" | "peek") { format!("{}(__it); ", self.iter_helpers(&el)?.1) } else { String::new() };
        let bind = format!("{} {}", bind, fill);
        Ok(Some(match (m, args.len()) {
            ("next", 0) => {
                let ot = Ty::Opt(Box::new(el.clone()));
                self.use_ty(&ot);
                let (nx, _) = self.iter_helpers(&el)?;
                (format!("({{ {} {}(__it); }})", bind, nx), ot)
            }
            ("next" | "next_back", 0) => {
                let ot = Ty::Opt(Box::new(el.clone()));
                self.use_ty(&ot);
                let take = if m == "next" { "__it->m_v.p[__it->m_lo++]" } else { "__it->m_v.p[--__it->m_hi]" };
                let v = if matches!(self.resolve(&el), Ty::Unit) { format!("({}, 0)", take) } else { take.to_string() };
                (format!("({{ {} __it->m_lo < __it->m_hi ? OJ_{}(({})) : ON_{}; }})", bind, cty(&ot), v, cty(&ot)), ot)
            }
            ("len", 0) => (format!("({{ {} __it->m_hi - __it->m_lo; }})", bind), Ty::Int("usize")),
            ("size_hint", 0) => {
                let t = Ty::Tuple(vec![Ty::Int("usize"), Ty::Opt(Box::new(Ty::Int("usize")))]);
                self.use_ty(&t);
                self.use_ty(&Ty::Opt(Box::new(Ty::Int("usize"))));
                (format!("({{ {} uint64_t __n = __it->m_hi - __it->m_lo; ({}){{ .m_0 = __n, .m_1 = {} }}; }})", bind, cty(&t), opt_some(&cty(&Ty::Opt(Box::new(Ty::Int("usize")))), "__n")), t)
            }
            ("by_ref", 0) if place => (format!("(&{})", bc), Ty::Ref(Box::new(bt.clone()), true)),
            ("peek", 0) => {
                let ot = Ty::Opt(Box::new(Ty::Ref(Box::new(el.clone()), false)));
                self.use_ty(&ot);
                let oct = cty(&ot);
                (format!("({{ {} __it->m_lo < __it->m_hi ? {} : {}; }})", bind, opt_some(&oct, "&__it->m_v.p[__it->m_lo]"), opt_none(&oct)), ot)
            }
            ("peekable", 0) => (bc.to_string(), bt.clone()),
            ("rposition", 1) => {
                // the last position whose item satisfies f: enumerate, from the back, the first hit
                let tmp = self.fresh("fr");
                let nm = format!("__fr{}", self.n);
                let (fv, iv, xv) = (format!("__rpf{}", self.n), format!("__rpi{}", self.n), format!("__rpx{}", self.n));
                let mc = |r: Expr, m: &str, a: Vec<Expr>| Expr::MCall(Box::new(r), m.to_string(), vec![], a);
                let found = mc(mc(mc(Expr::Var(nm.clone()), "enumerate", vec![]), "rev", vec![]), "find", vec![Expr::Closure(vec![(Pat::Ref(Box::new(Pat::Tuple(vec![Pat::Wild, Pat::Bind(xv.clone())]))), None)], Box::new(Expr::Call(fv.clone(), vec![], vec![Expr::Var(xv.clone())])))]);
                let hit = format!("__rph{}", self.n);
                let e = Expr::Block(Block { stmts: vec![Stmt::Let(Pat::Bind(fv), None, Some(args[0].clone())), Stmt::Let(Pat::Bind(hit.clone()), None, Some(found))], tail: Some(Box::new(mc(Expr::Var(hit), "map", vec![Expr::Closure(vec![(Pat::Tuple(vec![Pat::Bind(iv.clone()), Pat::Wild]), None)], Box::new(Expr::Var(iv)))]))) });
                self.scopes.push(vec![(nm, bt.clone(), tmp.clone())]);
                let r = self.expr(&e, expect);
                self.scopes.pop();
                let (c, t) = r?;
                (format!("({{ {} {} = {}; {}; }})", cty(bt), tmp, bc, c), t)
            }
            _ if TERMINALS.contains(&m) && !matches!(recv, Expr::Var(_)) && !is_lvalue(recv) => {
                // the receiver is already evaluated (bc): run the pipeline over that value, not the expression again
                let tmp = self.fresh("fr");
                let nm = format!("__fr{}", self.n);
                self.scopes.push(vec![(nm.clone(), bt.clone(), tmp.clone())]);
                let r = self.pipeline(&Expr::Var(nm), Terminal::Method(m.to_string(), args.to_vec(), targs.to_vec()), expect);
                self.scopes.pop();
                let (c, t) = r?;
                (format!("({{ {} {} = {}; {}; }})", cty(bt), tmp, bc, c), t)
            }
            _ if TERMINALS.contains(&m) => self.pipeline(recv, Terminal::Method(m.to_string(), args.to_vec(), targs.to_vec()), expect)?,
            _ if ADAPTERS.contains(&m) || matches!(m, "cycle" | "chain" | "map_while" | "fuse" | "peekable" | "scan") || m == "into_iter" || m == "iter" => {
                if (m == "into_iter" || m == "iter") && args.is_empty() {
                    return Ok(Some((bc.to_string(), bt.clone())));
                }
                self.materialize(&Expr::MCall(Box::new(recv.clone()), m.to_string(), targs.to_vec(), args.to_vec()))?
            }
            _ => return Ok(None),
        }))
    }

    // a BinaryHeap receiver: its sorted Vec (max last)
    fn heap_vec(&mut self, e: &Expr) -> Option<Expr> {
        let t = self.peek_ty(e)?;
        let (_, t) = self.deref_code("", &t);
        match self.resolve(&t) {
            Ty::App(n, _) if n == "BinaryHeap" => Some(Expr::Field(Box::new(e.clone()), "v".into())),
            _ => None,
        }
    }

    fn heap_method(&mut self, recv: &Expr, m: &str, args: &[Expr], expect: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let Some(v) = self.heap_vec(recv) else { return Ok(None) };
        Ok(Some(match (m, args.len()) {
            ("push", 1) => {
                let (pc, _) = self.method(&v, "push", &[], args, None)?;
                let (vc, vt) = self.expr(&Expr::Ref(true, Box::new(v.clone())), None)?;
                let el = match self.resolve(&vt) {
                    Ty::Ref(i, _) => match self.resolve(&i) {
                        Ty::Vec(e) => self.resolve(&e),
                        _ => return Err("BinaryHeap without a Vec".into()),
                    },
                    _ => return Err("BinaryHeap push needs a place".into()),
                };
                let cmp = self.cmp_code("__h->p[__k - 1]", "__h->p[__k]", &el)?;
                (format!("({{ {}; {}* __h = {}; for (uint64_t __k = __h->len - 1; __k > 0 && ({}) > 0; __k--) {{ {} __t = __h->p[__k]; __h->p[__k] = __h->p[__k - 1]; __h->p[__k - 1] = __t; }} }})", pc, cty(&Ty::Vec(Box::new(el.clone()))), vc, cmp, fty(&el)), Ty::Unit)
            }
            ("peek", 0) => self.method(&v, "last", &[], &[], expect)?,
            ("into_vec" | "into_sorted_vec", 0) => self.expr(&v, expect)?,
            ("pop" | "len" | "is_empty" | "clear" | "capacity" | "iter" | "drain" | "into_iter" | "reserve", _) => self.method(&v, m, &[], args, expect)?,
            _ => return Ok(None),
        }))
    }

    fn debug_builder(&mut self, recv: &Expr) -> R<Option<(String, Ty)>> {
        let non_exhaustive = DEBUG_NON_EXHAUSTIVE.with(|c| c.replace(false));
        let mut steps: Vec<(&str, &[Expr])> = Vec::new();
        let mut e = recv;
        let (fexpr, kind, kargs) = loop {
            match e {
                Expr::MCall(r, m, _, a) if matches!(m.as_str(), "field" | "entries" | "entry") => {
                    steps.push((m.as_str(), a.as_slice()));
                    e = r;
                }
                Expr::MCall(r, m, _, a) if matches!(m.as_str(), "debug_struct" | "debug_tuple" | "debug_list" | "debug_set") => break (r, m.as_str(), a.as_slice()),
                _ => return Ok(None),
            }
        };
        steps.reverse();
        let (fc, ft) = self.expr(fexpr, None)?;
        let ft = self.resolve(&ft);
        if !matches!(&ft, Ty::Ref(i, _) if matches!(**i, Ty::Formatter)) && ft != Ty::Formatter {
            return Ok(None);
        }
        let lit = |s: &str| format!("fputs(\"{}\", __df);", crate::emit::esc_c(s));
        let name = match kargs.first() {
            Some(Expr::Str(s)) => s.clone(),
            _ => String::new(),
        };
        let (open, close, sep) = match kind {
            "debug_struct" => (format!("{} {{ ", name), " }".to_string(), ", "),
            "debug_tuple" => (format!("{}(", name), ")".to_string(), ", "),
            "debug_list" => ("[".to_string(), "]".to_string(), ", "),
            _ => ("{".to_string(), "}".to_string(), ", "),
        };
        let mut parts = Vec::new();
        let mut n = 0;
        for (m, a) in &steps {
            match (*m, a.len()) {
                ("field", 2) | ("entry", 1) | ("field", 1) => {
                    parts.push(lit(if n == 0 { &open } else { sep }));
                    if a.len() == 2 {
                        if let Expr::Str(k) = &a[0] {
                            parts.push(lit(&format!("{}: ", k)));
                        }
                    }
                    let v = a.last().unwrap();
                    let (vc, vt) = self.expr(v, None)?;
                    let (vc, vt) = self.deref_code(&vc, &vt);
                    let tmp = self.fresh("dv");
                    let d = self.debug_code(&tmp, &vt, "__df")?;
                    if matches!(self.deep(&vt), Ty::Unit) {
                        parts.push(format!("{{ (void)({}); {} }}", vc, d));
                    } else {
                        parts.push(format!("{{ {} {} = {}; {} }}", cty(&self.deep(&vt)), tmp, vc, d));
                    }
                    n += 1;
                }
                ("entries", 1) => {
                    // print the collected items without their brackets
                    let coll = Expr::MCall(Box::new(a[0].clone()), "collect".into(), vec![Ty::Vec(Box::new(Ty::Var(u32::MAX)))], vec![]);
                    let (vc, vt) = self.expr(&coll, None)?;
                    let vt = self.deep(&vt);
                    let Ty::Vec(el) = &vt else { return Ok(None) };
                    let tmp = self.fresh("de");
                    let d = self.debug_code(&format!("{}.p[__k]", tmp), el, "__df")?;
                    let first = if n == 0 { open.clone() } else { sep.to_string() };
                    parts.push(format!("{{ {} {} = {}; for (uint64_t __k = 0; __k < {}.len; __k++) {{ if (__k == 0) {{ fputs(\"{}\", __df); }} else {{ fputs(\"{}\", __df); }} {} }} if ({}.len == 0 && {}) {{ fputs(\"{}\", __df); }} }}", cty(&vt), tmp, vc, tmp, crate::emit::esc_c(&first), sep, d, tmp, if n == 0 { "1" } else { "0" }, crate::emit::esc_c(&open)));
                    n += 1;
                }
                _ => return Ok(None),
            }
        }
        if non_exhaustive {
            // finish_non_exhaustive: `S { .. }` / `S { a: 1, .. }`
            parts.push(lit(if n == 0 { &open } else { sep }));
            parts.push(lit(".."));
            parts.push(lit(&close));
        } else if n == 0 {
            parts.push(lit(match kind {
                "debug_struct" | "debug_tuple" => &name,
                "debug_list" => "[]",
                _ => "{}",
            }));
        } else {
            parts.push(lit(&close));
        }
        let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("FmtError".into())));
        self.use_ty(&rt);
        Ok(Some((format!("({{ FILE* __df = {}; {} ({}){{ .tag = 0 }}; }})", fc, parts.join(" "), cty(&rt)), rt)))
    }

    fn parse_call(&mut self, s: &Expr, target: Option<Ty>) -> R<(String, Ty)> {
        let (c, t) = self.expr(s, None)?;
        let cs = self.as_flstr(&c, &t)?;
        let target = target.map(|t| self.resolve(&t)).unwrap_or_else(|| self.new_var());
        if let Ty::Var(_) = target {
            // the target is decided later (e.g. by what `.collect()` produces): pick the parser by name once known
            let rt = Ty::Res(Box::new(target.clone()), Box::new(Ty::Named("ParseIntError".into())));
            self.use_ty(&rt);
            let m = mangle(&target);
            return Ok((format!("({{ fl_str __ps = {}; fl_parsed __p = FL_PARSE_{}(__ps); ({}){{ .tag = !__p.ok, .u.ok = ({})FL_PVAL_{}(__p) }}; }})", cs, m, cty(&rt), cty(&target), m), rt));
        }
        let (code, err) = match &target {
            Ty::Int(n) if !n.starts_with('?') && matches!(*n, "i128" | "u128") => {
                let t = Ty::Int(n);
                (format!("({{ fl_str __ps = {}; fl_parsed __p = FL_PARSE_{1}(__ps); ({{RES}}){{ .tag = !__p.ok, .u.ok = FL_PVAL_{1}(__p) }}; }})", cs, cty(&t)), "ParseIntError")
            }
            Ty::Int(n) if !n.starts_with('?') => {
                let t = Ty::Int(n);
                let call = if signed(&t) {
                    let bits = int_bits(&t);
                    format!("fl_parse_int(__ps, -(long long)(1ULL << {0}) , (long long)((1ULL << {0}) - 1))", bits - 1)
                } else {
                    let bits = int_bits(&t);
                    format!("fl_parse_uint(__ps, {})", if bits == 64 { "~0ULL".to_string() } else { format!("((1ULL << {}) - 1)", bits) })
                };
                let field = if signed(&t) { "i" } else { "u" };
                (format!("({{ fl_str __ps = {}; fl_parsed __p = {}; ({{RES}}){{ .tag = !__p.ok, .u.ok = ({})__p.{} }}; }})", cs, call, cty(&t), field), "ParseIntError")
            }
            Ty::Float(fk) => (format!("({{ fl_str __ps = {}; fl_parsed __p = fl_parse_float{}(__ps); ({{RES}}){{ .tag = !__p.ok, .u.ok = ({})__p.f }}; }})", cs, if *fk == "f32" { "32" } else { "" }, cty(&target)), "ParseFloatError"),
            Ty::Int(_) => {
                self.unify(&Ty::Int("i32"), &target, "parse")?;
                return self.parse_call(s, Some(Ty::Int("i32")));
            }
            Ty::Char => (format!("({{ fl_str __ps = {}; const char* __q = __ps.p; uint32_t __c = __ps.len ? fl_utf8_next(&__q) : 0; ({{RES}}){{ .tag = !(__ps.len && __q == __ps.p + __ps.len), .u.ok = __c }}; }})", cs), "ParseIntError"),
            Ty::Bool => (format!("({{ fl_str __ps = {}; int __tr = fl_str_eq(__ps, (fl_str){{ \"true\", 4 }}); ({{RES}}){{ .tag = !(__tr || fl_str_eq(__ps, (fl_str){{ \"false\", 5 }})), .u.ok = __tr }}; }})", cs), "ParseIntError"),
            Ty::String => (format!("({{ fl_str __ps = {}; ({{RES}}){{ .tag = 0, .u.ok = fl_str_from(__ps.p, __ps.len) }}; }})", cs), "ParseIntError"),
            t => return Err(format!("cannot parse into {}", show(t))),
        };
        let rt = Ty::Res(Box::new(target), Box::new(Ty::Named(err.into())));
        self.use_ty(&rt);
        Ok((code.replace("{RES}", &cty(&rt)), rt))
    }

    fn hash_into_user(&mut self, val: &str, t: &Ty, hasher: &str, wfn: &str, sl_cty: &str) -> R<String> {
        let t = self.deep(t);
        // the glue reads into the value (through references too): its types must be defined in this unit
        let mut inner = t.clone();
        while let Ty::Ref(i, _) = inner {
            inner = *i;
        }
        self.use_ty(&inner);
        let emit_bytes = |ptr: &str, len: &str| format!("{}({}, ({}){{ (uint8_t*)({}), {} }}); ", wfn, hasher, sl_cty, ptr, len);
        Ok(match &t {
            Ty::Unit | Ty::Never => String::new(),
            Ty::Int(_) => {
                let v = self.fresh("hb");
                format!("{} {} = {}; {}", cty(&t), v, val, emit_bytes(&format!("&{}", v), &format!("sizeof({})", v)))
            }
            Ty::Bool => {
                let v = self.fresh("hb");
                format!("uint8_t {} = (uint8_t)({}); {}", v, val, emit_bytes(&format!("&{}", v), "1"))
            }
            Ty::Char => {
                let v = self.fresh("hb");
                format!("uint32_t {} = {}; {}", v, val, emit_bytes(&format!("&{}", v), "4"))
            }
            Ty::Str => {
                let s = self.fresh("hs");
                let z = self.fresh("hz");
                format!("fl_str {0} = {1}; {2} uint8_t {3} = 0xff; {4}", s, val, emit_bytes(&format!("{}.p", s), &format!("{}.len", s)), z, emit_bytes(&format!("&{}", z), "1"))
            }
            Ty::String => {
                let z = self.fresh("hz");
                format!("{} uint8_t {} = 0xff; {}", emit_bytes(&format!("({}).p", val), &format!("({}).len", val)), z, emit_bytes(&format!("&{}", z), "1"))
            }
            Ty::Ref(i, _) | Ty::Boxed(i) => match self.resolve(i) {
                Ty::Slice(el) => {
                    let k = self.fresh("hk");
                    let n = self.fresh("hn");
                    let inner = self.hash_into_user(&format!("({}).p[{}]", val, k), &el, hasher, wfn, sl_cty)?;
                    format!("uint64_t {n} = ({val}).len; {wb} for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ {inner} }} ", wb = emit_bytes(&format!("&{}", n), "sizeof(uint64_t)"))
                }
                it => self.hash_into_user(&format!("(*({}))", val), &it, hasher, wfn, sl_cty)?,
            },
            Ty::Tuple(ts) => {
                let mut out = String::new();
                for (k, ft) in ts.iter().enumerate() {
                    out.push_str(&self.hash_into_user(&format!("({}).m_{}", val, k), ft, hasher, wfn, sl_cty)?);
                }
                out
            }
            Ty::Array(el, n) => {
                let k = self.fresh("hk");
                let inner = self.hash_into_user(&format!("({}).a[{}]", val, k), el, hasher, wfn, sl_cty)?;
                format!("for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ {inner} }} ")
            }
            Ty::Vec(el) => {
                let k = self.fresh("hk");
                let n = self.fresh("hn");
                let inner = self.hash_into_user(&format!("({}).p[{}]", val, k), el, hasher, wfn, sl_cty)?;
                format!("uint64_t {n} = ({val}).len; {wb} for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ {inner} }} ", wb = emit_bytes(&format!("&{}", n), "sizeof(uint64_t)"))
            }
            Ty::Opt(i) => {
                let tg = self.fresh("ht");
                let oct = cty(&t);
                let inner = self.hash_into_user(&opt_val(&oct, val), i, hasher, wfn, sl_cty)?;
                format!("uint8_t {tg} = (uint8_t)({is}); {wb} if ({is}) {{ {inner} }} ", is = opt_is(&oct, val), wb = emit_bytes(&format!("&{}", tg), "1"))
            }
            Ty::Res(o, e) => {
                let tg = self.fresh("ht");
                let okc = self.hash_into_user(&format!("({}).u.ok", val), o, hasher, wfn, sl_cty)?;
                let erc = self.hash_into_user(&format!("({}).u.err", val), e, hasher, wfn, sl_cty)?;
                format!("uint8_t {tg} = (uint8_t)({val}).tag; {wb} if (({val}).tag) {{ {erc} }} else {{ {okc} }} ", wb = emit_bytes(&format!("&{}", tg), "1"))
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some((fs, _)) = struct_fields(self.g, &t) {
                    let mut out = String::new();
                    for (f, ft) in &fs {
                        out.push_str(&self.hash_into_user(&format!("({}).m_{}", val, f), ft, hasher, wfn, sl_cty)?);
                    }
                    out
                } else if let Some(vs) = enum_variants(self.g, &t) {
                    let mut out = String::new();
                    if vs.len() > 1 {
                        let reprs = crate::syntax::reprs_of(&crate::syntax::type_key(&t));
                        let (dcty, dsz) = if reprs.iter().any(|r| r == "u8" || r == "i8") {
                            ("uint8_t", "1")
                        } else if reprs.iter().any(|r| r == "u16" || r == "i16") {
                            ("uint16_t", "2")
                        } else if reprs.iter().any(|r| r == "u32" || r == "i32") {
                            ("uint32_t", "4")
                        } else {
                            ("int64_t", "8")
                        };
                        let dv = self.fresh("hd");
                        out.push_str(&format!("{} {} = ({})({}).tag; {}", dcty, dv, dcty, val, emit_bytes(&format!("&{}", dv), dsz)));
                    }
                    if vs.len() == 1 {
                        let (vn, fs, _) = &vs[0];
                        for (f, ft) in fs {
                            out.push_str(&self.hash_into_user(&format!("({}).u.v_{}.m_{}", val, vn, f), ft, hasher, wfn, sl_cty)?);
                        }
                    } else {
                        for (k, (vn, fs, _)) in vs.iter().enumerate() {
                            if fs.is_empty() {
                                continue;
                            }
                            let mut body = String::new();
                            for (f, ft) in fs {
                                body.push_str(&self.hash_into_user(&format!("({}).u.v_{}.m_{}", val, vn, f), ft, hasher, wfn, sl_cty)?);
                            }
                            out.push_str(&format!("if (({}).tag == {}) {{ {} }} ", val, crate::emit::enum_tag(self.g, &t, k), body));
                        }
                    }
                    out
                } else {
                    String::new()
                }
            }
            _ => String::new(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn builtin_method(&mut self, c: &str, t: &Ty, lv: bool, m: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>, recv: &Expr) -> R<(String, Ty)> {
        let nargs = args.len();
        if let Some(r) = self.os_method(c, t, lv, m, args)? {
            return Ok(r);
        }
        // operator trait methods on numbers: a.add(b), Add::add(&a, b), x.neg()
        if t.is_num() || *t == Ty::Bool {
            let bin = match m {
                "add" => Some("+"),
                "sub" => Some("-"),
                "mul" => Some("*"),
                "div" => Some("/"),
                "rem" => Some("%"),
                "bitand" => Some("&"),
                "bitor" => Some("|"),
                "bitxor" => Some("^"),
                "shl" => Some("<<"),
                "shr" => Some(">>"),
                _ => None,
            };
            let strip = |f: &mut Self, e: &Expr| -> Expr {
                match f.peek_ty(e).map(|t| f.resolve(&t)) {
                    Some(Ty::Ref(..)) => Expr::Deref(Box::new(e.clone())),
                    _ => e.clone(),
                }
            };
            if let (Some(op), 1) = (bin, nargs) {
                let (a, b) = (strip(self, recv), strip(self, &args[0]));
                return self.expr(&Expr::Bin(op, Box::new(a), Box::new(b)), expect);
            }
            if nargs == 0 && (m == "neg" || m == "not") {
                let a = strip(self, recv);
                return self.expr(&Expr::Un(if m == "neg" { "-" } else { "!" }, Box::new(a)), expect);
            }
        }
        let mut t = t.clone();
        // methods that hand back the same value (clone, Cell::get, into a Box / Option) keep a literal's type open
        let keeps_literal = (nargs == 1 && matches!(m, "set" | "replace")) || nargs == 0 && (matches!(m, "clone" | "to_owned" | "get" | "take")
            || (m == "into" && matches!(expect.map(|e| self.resolve(e)), Some(Ty::Boxed(i) | Ty::Opt(i)) if matches!(self.resolve(&i), Ty::Var(_)) || is_flex(&self.resolve(&i)))));
        if is_flex(&t) && t.is_int() && !keeps_literal {
            let want = match expect.map(|e| self.resolve(e)) {
                Some(e @ Ty::Int(_)) if !is_flex(&e) => e,
                Some(Ty::Boxed(i) | Ty::Opt(i)) if m == "into" && matches!(self.resolve(&i), Ty::Int(_)) && !is_flex(&self.resolve(&i)) => self.resolve(&i),
                // `lit.max(x)`: an argument of the receiver's own type fixes the literal's type
                _ if nargs == 1 && matches!(m, "min" | "max" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "saturating_add" | "saturating_sub" | "saturating_mul" | "abs_diff" | "overflowing_add" | "overflowing_sub" | "rem_euclid" | "div_euclid" | "cmp" | "partial_cmp") => {
                    match self.peek_ty(&args[0]).map(|x| self.deref_code("", &x).1).map(|x| self.resolve(&x)) {
                        Some(a @ Ty::Int(_)) if !is_flex(&a) => a,
                        _ => Ty::Int("i32"),
                    }
                }
                _ => Ty::Int("i32"),
            };
            self.unify(&want, &t, m)?;
            t = want;
        }
        let ct = cty(&t);
        let arg = |x: &mut Self, k: usize, want: &Ty| -> R<String> {
            let a = args.get(k).ok_or_else(|| format!(".{}() needs more arguments", m))?;
            Ok(x.expr_coerce(a, want)?.0)
        };
        // std hashers
        if matches!(&t, Ty::Named(n) if n == "FlHasher") {
            match (m, nargs) {
                ("finish", 0) => return Ok((format!("({}).m_state", c), Ty::Int("u64"))),
                (w, 1) if w.starts_with("write") => {
                    let (a, at) = self.expr(&args[0], None)?;
                    let (a, at) = self.deref_code(&a, &at);
                    let tmp = self.fresh("hw");
                    let h = self.hash_code(&tmp, &at)?;
                    return Ok((format!("({{ {} {} = {}; ({}).m_state = (({}).m_state ^ {}) * 0x100000001b3ULL; }})", cty(&self.deep(&at)), tmp, a, c, c, h), Ty::Unit));
                }
                _ => {}
            }
        }
        // `x.hash(&mut hasher)` with one of std's hashers or a user Hasher impl
        if m == "hash" && nargs == 1 {
            if let Some(ht) = self.peek_ty(&args[0]) {
                let (_, ht) = self.deref_code("", &ht);
                let ht = self.resolve(&ht);
                if matches!(&ht, Ty::Named(ref n) if n == "FlHasher") {
                    let (hc, _) = self.expr(&args[0], None)?;
                    let tmp = self.fresh("hv");
                    let h = self.hash_code(&tmp, &t)?;
                    return Ok((format!("({{ {} {} = {}; S_FlHasher* __hh = {}; __hh->m_state = (__hh->m_state ^ {}) * 0x100000001b3ULL; }})", cty(&self.deep(&t)), tmp, c, hc, h), Ty::Unit));
                }
                if let Some((wfn, wg)) = self.resolve_method(&ht, "write")? {
                    let (hc, _) = self.expr(&args[0], None)?;
                    let wname = self.request(&wfn, &wg);
                    let sl_ty = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                    self.use_ty(&sl_ty);
                    let tmp = self.fresh("hv");
                    let htmp = self.fresh("hh");
                    let dt = self.deep(&t);
                    self.use_ty(&dt);
                    let body = self.hash_into_user(&tmp, &dt, &htmp, &wname, &cty(&sl_ty))?;
                    return Ok((format!("({{ {}; {}* {} = {}; {} }})", vdecl(&dt, &tmp, c), cty(&ht), htmp, hc, body), Ty::Unit));
                }
            }
        }
        // methods every type has
        match (m, nargs) {
            ("clone" | "to_owned", 0) if t != Ty::Str => return Ok((self.clone_code(c, &t)?, t.clone())),
            // Cow methods (Cow is its owned form)
            ("into_owned", 0) if matches!(t, Ty::String | Ty::Vec(_)) => return Ok((c.to_string(), t.clone())),
            ("to_mut", 0) if lv && matches!(t, Ty::String | Ty::Vec(_)) => return Ok((format!("(&{})", c), Ty::Ref(Box::new(t.clone()), true))),
            ("try_into", 0) if t.is_int() && matches!(expect.map(|e| self.resolve(e)), Some(Ty::Res(o, _)) if self.resolve(&o).is_int()) => {
                let Some(Ty::Res(o, _)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                let to = self.resolve(&o);
                return self.int_try_from(recv, &to);
            }
            // `let r: Result<u8, _> = x.try_into()`: checked, Err when x does not fit
            ("try_into", 0) if matches!(self.resolve(&t), Ty::Int(_)) && matches!(expect.map(|e| self.resolve(e)), Some(Ty::Res(ref o, _)) if matches!(self.resolve(o), Ty::Int(_))) => {
                let Some(Ty::Res(o, _)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                let to = self.resolve(&o);
                return self.int_try_code(c, &t, &to);
            }
            ("into" | "try_into", 0) if t.is_num() && expect.map_or(false, |e| self.resolve(e).is_num()) => {
                let to = self.resolve(expect.unwrap());
                return Ok((format!("(({})({}))", cty(&to), c), to));
            }
            // T: Into<T>: a value already of the wanted type
            ("into", 0) if expect.map_or(false, |e| !matches!(self.resolve(e), Ty::Var(_)) && self.deep(e) == self.deep(&t)) => return Ok((c.to_string(), t.clone())),
            ("into", 0) if expect.map_or(false, |e| matches!(self.resolve(e), Ty::Named(_)) || matches!(self.resolve(e), Ty::App(ref n, _) if self.g.structs.contains_key(n) || self.g.enums.contains_key(n))) => {
                let to = self.resolve(expect.unwrap());
                if let Some(conv) = self.convert_into(c, &t, &to)? {
                    return Ok((conv, to));
                }
            }
            ("into", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Boxed(i)) if !matches!(*i, Ty::Dyn(_))) => {
                // T -> Box<T>
                let Some(Ty::Boxed(inner)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                if self.unify(&inner, &t, "into").is_ok() {
                    let t = self.resolve(&t);
                    self.use_ty(&t);
                    return Ok((format!("({{ {0}* __b = malloc(sizeof({0}) ? sizeof({0}) : 1); *__b = {1}; __b; }})", fty(&t), c), Ty::Boxed(Box::new(t))));
                }
            }
            ("into", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Opt(_))) => {
                // T -> Option<T>
                let Some(ot @ Ty::Opt(_)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                let Ty::Opt(inner) = &ot else { unreachable!() };
                if self.unify(inner, &t, "into").is_ok() {
                    self.use_ty(&ot);
                    let v = if self.resolve(&t) == Ty::Unit { "0".to_string() } else { c.to_string() };
                    return Ok((format!("(OJ_{}(({})))", cty(&ot), v), ot));
                }
            }
            // nothing decides the target (`f().into()` where f returns `impl Into<X>`, already converted to X): T: Into<T>
            ("into", 0) if t != Ty::Str && expect.map_or(true, |e| matches!(self.resolve(e), Ty::Var(_))) => {
                if let Some(e) = expect {
                    self.unify(e, &t, "into")?;
                }
                return Ok((c.to_string(), t.clone()));
            }
            // `"msg".into()` / `e.into()` where a Box<dyn Error> is wanted
            ("into", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Boxed(ref i)) if matches!(self.resolve(i), Ty::Dyn(ref tr) if crate::syntax::dyn_base(tr) == "Error")) && {
                let want = self.resolve(expect.unwrap());
                self.convert_into(c, &t, &want)?.is_some()
            } => {
                let want = self.resolve(expect.unwrap());
                let conv = self.convert_into(c, &t, &want)?.unwrap();
                return Ok((conv, want));
            }
            ("to_owned" | "to_string" | "into", 0) if t == Ty::Str => return Ok((format!("({{ fl_str __t = {}; fl_str_from(__t.p, __t.len); }})", c), Ty::String)),
            ("to_string", 0) => {
                let tmp = self.fresh("ts");
                let sp_code = self.display_code(&tmp, &t, &plain_spec(), "__ms")?;
                return Ok((format!("({{ {} {} = {}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); (fl_string){{ __mb, __ml, __ml + 1 }}; }})", cty(&t), tmp, c, sp_code), Ty::String));
            }
            ("cmp" | "partial_cmp" | "total_cmp", 1) => {
                let (o, ot) = self.expr(&args[0], None)?;
                let (o, ot) = self.deref_code(&o, &ot);
                self.unify(&t, &ot, m)?;
                let (a, b) = (self.fresh("ca"), self.fresh("cb"));
                let cmp = self.cmp_code(&a, &b, &t)?;
                let ord = format!("({{ {0} {1} = {2}; {0} {3} = {4}; (S_Ordering){{ .tag = (uint32_t)(({5}) + 1) }}; }})", fty(&t), a, sval(&t, &c), b, sval(&t, &o), cmp);
                if m == "partial_cmp" {
                    let ot = Ty::Opt(Box::new(Ty::Named("Ordering".into())));
                    self.use_ty(&ot);
                    return Ok((format!("({{ {0} {1} = {2}; {0} {3} = {4}; int __pc = ({5}); (OO_{6}((__pc != 99), ((S_Ordering){{ .tag = (uint32_t)(__pc + 1) }}))); }})", cty(&t), a, c, b, o, cmp, cty(&ot)), ot));
                }
                return Ok((ord, Ty::Named("Ordering".into())));
            }
            ("borrow" | "borrow_mut" | "get_mut", 0) if lv => {
                return Ok((format!("(&{})", c), Ty::Ref(Box::new(t.clone()), m != "borrow")));
            }
            ("lock" | "write" | "read", 0) if lv && !matches!(&t, Ty::Named(n) if std_stream(n).is_some()) => {
                let rt = Ty::Res(Box::new(Ty::Ref(Box::new(t.clone()), true)), Box::new(Ty::Unit));
                self.use_ty(&rt);
                return Ok((format!("(({}){{ .tag = 0, .u.ok = &{} }})", cty(&rt), c), rt));
            }
            ("get", 0) if !matches!(t, Ty::Opt(_)) => return Ok((self.clone_code(c, &t)?, t.clone())),
            ("set", 1) if lv => {
                let (v, _) = self.expr_coerce(&args[0], &t)?;
                return Ok((format!("({} = {})", c, v), Ty::Unit));
            }
            // Cell/RefCell::replace (the whole value), unless the receiver is an Option given a bare item:
            // that is Option::replace
            ("replace", 1) if lv && !matches!(t, Ty::Str | Ty::String) && !(matches!(t, Ty::Opt(_)) && !matches!(self.peek_ty(&args[0]).map(|x| self.resolve(&x)), Some(Ty::Opt(_)) | None)) => {
                let (v, _) = self.expr_coerce(&args[0], &t)?;
                return Ok((format!("({{ {0}* __p = &{1}; {0} __o = *__p; *__p = {2}; __o; }})", cty(&t), c, v), t.clone()));
            }
            ("into_inner", 0) => return Ok((c.to_string(), t.clone())),
            ("eq" | "ne", 1) => {
                let (o, ot) = self.expr(&args[0], None)?;
                let (o, ot) = self.deref_code(&o, &ot);
                self.unify(&t, &ot, m)?;
                let (a, b) = (self.fresh("ea"), self.fresh("eb"));
                let eq = self.eq_code(&a, &b, &t)?;
                return Ok((format!("({{ {0} {1} = {2}; {0} {3} = {4}; {6}({5}); }})", fty(&t), a, sval(&t, &c), b, sval(&t, &o), eq, if m == "ne" { "!" } else { "" }), Ty::Bool));
            }
            _ => {}
        }
        Ok(match (&t, m, nargs) {
            // ---- integers
            (Ty::Int(_), "abs", 0) => (format!("({{ {0} __a = {1}; ({0})(__a < 0 ? -(uint64_t)__a : (uint64_t)__a); }})", ct, c), t.clone()),
            (Ty::Int(_), "abs_diff", 1) => {
                let o = arg(self, 0, &t)?;
                let ut = Ty::Int(match int_bits(&t) { 8 => "u8", 16 => "u16", 32 => "u32", _ => "u64" });
                (format!("({{ {0} __x = {1}, __y = {2}; ({3})(__x > __y ? (uint64_t)__x - (uint64_t)__y : (uint64_t)__y - (uint64_t)__x); }})", ct, c, o, cty(&ut)), ut)
            }
            (Ty::Int(_), "pow", 1) => {
                let e = arg(self, 0, &Ty::Int("u32"))?;
                (format!("({{ {0} __b = {1}; uint32_t __e = {2}; {0} __r = 1; while (__e) {{ if (__e & 1) __r = ({0})((uint64_t)__r * (uint64_t)__b); __b = ({0})((uint64_t)__b * (uint64_t)__b); __e >>= 1; }} __r; }})", ct, c, e), t.clone())
            }
            (Ty::Int(_) | Ty::Float(_) | Ty::Char, "min" | "max", 1) => {
                let o = arg(self, 0, &t)?;
                if let Ty::Float(_) = t {
                    (format!("f{}({}, {})", m, c, o), t.clone())
                } else {
                    let op = if m == "min" { "<" } else { ">" };
                    (format!("({{ {0} __x = {1}, __y = {2}; __y {3} __x ? __y : __x; }})", ct, c, o, op), t.clone())
                }
            }
            (Ty::Int(_) | Ty::Float(_), "clamp", 2) => {
                let lo = arg(self, 0, &t)?;
                let hi = arg(self, 1, &t)?;
                (format!("({{ {0} __x = {1}, __l = {2}, __h = {3}; __x < __l ? __l : __x > __h ? __h : __x; }})", ct, c, lo, hi), t.clone())
            }
            (Ty::Int(_), "wrapping_add" | "wrapping_sub" | "wrapping_mul", 1) => {
                let o = arg(self, 0, &t)?;
                let op = match m {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    _ => "*",
                };
                (format!("(({})((fl_u128)({}) {} (fl_u128)({})))", ct, c, op, o), t.clone())
            }
            (Ty::Int(_), "checked_add" | "checked_sub" | "checked_mul" | "checked_div", 1) => {
                let o = arg(self, 0, &t)?;
                let rt = Ty::Opt(Box::new(t.clone()));
                self.use_ty(&rt);
                if m == "checked_div" {
                    let min_ok = if signed(&t) { format!(" && !(__x == ({0})(({0})1 << {1}) && __y == -1)", ct, int_bits(&t) - 1) } else { String::new() };
                    (format!("({{ {0} __x = {1}, __y = {2}; bool __ok = __y != 0{4}; OO_{3}((__ok), (__ok ? __x / __y : 0)); }})", ct, c, o, cty(&rt), min_ok), rt)
                } else {
                    let b = match m {
                        "checked_add" => "__builtin_add_overflow",
                        "checked_sub" => "__builtin_sub_overflow",
                        _ => "__builtin_mul_overflow",
                    };
                    (format!("({{ {0} __r; bool __o = {1}({2}, {3}, &__r); OO_{4}((!__o), (__r)); }})", ct, b, c, o, cty(&rt)), rt)
                }
            }
            (Ty::Int(_), "saturating_add" | "saturating_sub" | "saturating_mul", 1) => {
                let o = arg(self, 0, &t)?;
                let b = match m {
                    "saturating_add" => "__builtin_add_overflow",
                    "saturating_sub" => "__builtin_sub_overflow",
                    _ => "__builtin_mul_overflow",
                };
                let (lo, hi) = if signed(&t) {
                    let bits = int_bits(&t);
                    (format!("(({})(({0})1 << {}))", ct, bits - 1), format!("(({0})~(({0})1 << {1}))", ct, bits - 1))
                } else {
                    ("0".to_string(), format!("(~({})0)", ct))
                };
                let high_when = match m {
                    "saturating_add" => "(__y > 0)",
                    "saturating_sub" => "(__y < 0)",
                    _ => "((__x < 0) == (__y < 0))",
                };
                (format!("({{ {0} __x = {1}, __y = {2}, __r; {3}(__x, __y, &__r) ? ({4} ? {5} : {6}) : __r; }})", ct, c, o, b, high_when, hi, lo), t.clone())
            }
            (Ty::Int(_), "overflowing_add" | "overflowing_sub" | "overflowing_mul", 1) => {
                let o = arg(self, 0, &t)?;
                let b = match m {
                    "overflowing_add" => "__builtin_add_overflow",
                    "overflowing_sub" => "__builtin_sub_overflow",
                    _ => "__builtin_mul_overflow",
                };
                let tt = Ty::Tuple(vec![t.clone(), Ty::Bool]);
                self.use_ty(&tt);
                (format!("({{ {0} __r; bool __o = {1}({2}, {3}, &__r); ({4}){{ .m_0 = __r, .m_1 = __o }}; }})", ct, b, c, o, cty(&tt)), tt)
            }
            (Ty::Int(_), "checked_rem" | "checked_div_euclid" | "checked_rem_euclid", 1) => {
                let o = arg(self, 0, &t)?;
                let rt = Ty::Opt(Box::new(t.clone()));
                self.use_ty(&rt);
                let min_ok = if signed(&t) { format!(" && !(__x == ({0})(({0})1 << {1}) && __y == -1)", ct, int_bits(&t) - 1) } else { String::new() };
                let op = if m == "checked_rem" { "__x % __y".to_string() } else if m == "checked_div_euclid" { "({ __typeof__(__x) __q = __x / __y; if (__x % __y < 0) __q = __y > 0 ? __q - 1 : __q + 1; __q; })".to_string() } else { "({ __typeof__(__x) __r = __x % __y; if (__r < 0) __r = __y < 0 ? __r - __y : __r + __y; __r; })".to_string() };
                (format!("({{ {0} __x = {1}, __y = {2}; bool __ok = __y != 0{5}; OO_{3}((__ok), (__ok ? {4} : 0)); }})", ct, c, o, cty(&rt), op, min_ok), rt)
            }
            (Ty::Int(_), "checked_neg", 0) => {
                let rt = Ty::Opt(Box::new(t.clone()));
                self.use_ty(&rt);
                (format!("({{ {0} __r; bool __o = __builtin_sub_overflow(({0})0, {1}, &__r); OO_{2}((!__o), (__r)); }})", ct, c, cty(&rt)), rt)
            }
            (Ty::Int(_), "checked_shl" | "checked_shr" | "wrapping_shl" | "wrapping_shr", 1) => {
                let o = arg(self, 0, &Ty::Int("u32"))?;
                let bits = int_bits(&t);
                let op = if m.ends_with("shl") { "<<" } else { ">>" };
                let shifted = if op == "<<" { format!("(({0})((uint64_t)__x << (__n % {1})))", ct, bits) } else { format!("(({0})(__x >> (__n % {1})))", ct, bits) };
                if m.starts_with("checked") {
                    let rt = Ty::Opt(Box::new(t.clone()));
                    self.use_ty(&rt);
                    (format!("({{ {0} __x = {1}; uint32_t __n = {2}; OO_{3}((__n < {4}), ({5})); }})", ct, c, o, cty(&rt), bits, shifted), rt)
                } else {
                    (format!("({{ {0} __x = {1}; uint32_t __n = {2}; {3}; }})", ct, c, o, shifted), t.clone())
                }
            }
            (Ty::Int(_), "overflowing_shl" | "overflowing_shr", 1) => {
                let o = arg(self, 0, &Ty::Int("u32"))?;
                let bits = int_bits(&t);
                let tt = Ty::Tuple(vec![t.clone(), Ty::Bool]);
                self.use_ty(&tt);
                let shifted = if m.ends_with("shl") { format!("(({0})((fl_u128)__x << (__n % {1})))", ct, bits) } else { format!("(({0})(__x >> (__n % {1})))", ct, bits) };
                (format!("({{ {0} __x = {1}; uint32_t __n = {2}; ({3}){{ .m_0 = {4}, .m_1 = __n >= {5} }}; }})", ct, c, o, cty(&tt), shifted, bits), tt)
            }
            (Ty::Int(_), "checked_abs" | "wrapping_abs" | "overflowing_abs" | "saturating_abs" | "overflowing_neg" | "saturating_neg" | "unsigned_abs", 0) => {
                let bits = int_bits(&t);
                let min = if signed(&t) { format!("(({0})(({0})1 << {1}))", ct, bits - 1) } else { "0".to_string() };
                let max = if signed(&t) { format!("(({0})~(({0})1 << {1}))", ct, bits - 1) } else { format!("(~({})0)", ct) };
                let neg = m.ends_with("neg");
                let val = if neg { format!("(({0})(({0}u)0 - ({0}u)__x))", ct) } else { format!("(__x < 0 ? ({0})(({0}u)0 - ({0}u)__x) : __x)", ct) };
                let ut = match &t { Ty::Int(n) => Ty::Int(Box::leak(n.replace('i', "u").into_boxed_str())), _ => t.clone() };
                let val = val.replace(&format!("{}u", ct), &cty(&ut));
                let over = if neg { if signed(&t) { format!("__x == {}", min) } else { "__x != 0".to_string() } } else { format!("__x == {}", min) };
                match m {
                    "checked_abs" => {
                        let rt = Ty::Opt(Box::new(t.clone()));
                        self.use_ty(&rt);
                        (format!("({{ {0} __x = {1}; OO_{2}((!({3})), ({4})); }})", ct, c, cty(&rt), over, val), rt)
                    }
                    "overflowing_abs" | "overflowing_neg" => {
                        let tt = Ty::Tuple(vec![t.clone(), Ty::Bool]);
                        self.use_ty(&tt);
                        (format!("({{ {0} __x = {1}; ({2}){{ .m_0 = {4}, .m_1 = {3} }}; }})", ct, c, cty(&tt), over, val), tt)
                    }
                    "saturating_abs" => (format!("({{ {0} __x = {1}; ({2}) ? {3} : {4}; }})", ct, c, over, max, val), t.clone()),
                    "saturating_neg" => (format!("({{ {0} __x = {1}; ({2}) ? {3} : {4}; }})", ct, c, over, if signed(&t) { max.clone() } else { "0".into() }, val), t.clone()),
                    "unsigned_abs" => (format!("({{ {0} __x = {1}; ({2})(__x < 0 ? ({2})0 - ({2})__x : ({2})__x); }})", ct, c, cty(&ut)), ut),
                    _ => (format!("({{ {0} __x = {1}; {2}; }})", ct, c, val), t.clone()),
                }
            }
            (Ty::Int(_), "to_be_bytes" | "to_le_bytes" | "to_ne_bytes", 0) => {
                let n = (int_bits(&t) / 8) as usize;
                let at = Ty::Array(Box::new(Ty::Int("u8")), n);
                self.use_ty(&at);
                let idx = if m == "to_be_bytes" { format!("{} - 1 - __k", n) } else { "__k".to_string() };
                (format!("({{ fl_u128 __v = (fl_u128)({1}); {0} __a; for (int __k = 0; __k < {2}; __k++) __a.a[{3}] = (uint8_t)(__v >> (8 * __k)); __a; }})", cty(&at), c, n, idx), at)
            }
            (Ty::Int(_), "wrapping_div_euclid" | "wrapping_rem_euclid" | "overflowing_div" | "overflowing_rem" | "overflowing_div_euclid" | "overflowing_rem_euclid", 1) => {
                let o = arg(self, 0, &t)?;
                let div = m.contains("div");
                let euclid = m.ends_with("euclid");
                let min = if signed(&t) { format!("(({0})(({0})1 << {1}))", ct, int_bits(&t) - 1) } else { "0".to_string() };
                let over = if signed(&t) { format!("(__x == {} && __y == -1)", min) } else { "0".to_string() };
                let op = match (div, euclid) {
                    (true, false) => "__x / __y".to_string(),
                    (false, false) => "__x % __y".to_string(),
                    (true, true) => format!("({{ {0} __q = __x / __y; if (__x % __y < 0) __q = __y > 0 ? __q - 1 : __q + 1; __q; }})", ct),
                    (false, true) => format!("({{ {0} __r = __x % __y; if (__r < 0) __r = __y < 0 ? __r - __y : __r + __y; __r; }})", ct),
                };
                let ov_val = if div { min.clone() } else { "0".to_string() };
                let body = format!("{0} __x = {1}, __y = {2}; if (__y == 0) fl_panic(\"attempt to divide by zero\"); bool __o = {3}; {0} __r = __o ? {4} : {5};", ct, c, o, over, ov_val, op);
                if m.starts_with("wrapping") {
                    (format!("({{ {} __r; }})", body), t.clone())
                } else {
                    let tt = Ty::Tuple(vec![t.clone(), Ty::Bool]);
                    self.use_ty(&tt);
                    (format!("({{ {} ({}){{ .m_0 = __r, .m_1 = __o }}; }})", body, cty(&tt)), tt)
                }
            }
            (Ty::Int(_), "wrapping_neg", 0) => (format!("(({0})(0ULL - (uint64_t)({1})))", ct, c), t.clone()),
            (Ty::Int(_), "wrapping_div" | "wrapping_rem", 1) => {
                let o = arg(self, 0, &t)?;
                let op = if m == "wrapping_div" { "/" } else { "%" };
                let min_case = if signed(&t) { format!("(__x == ({0})(({0})1 << {1}) && __y == -1) ? {2} : ", ct, int_bits(&t) - 1, if op == "/" { "__x" } else { "0" }) } else { String::new() };
                (format!("({{ {0} __x = {1}, __y = {2}; if (__y == 0) fl_panic(\"attempt to divide by zero\"); ({0})({3}(__x {4} __y)); }})", ct, c, o, min_case, op), t.clone())
            }
            (Ty::Int(_), "wrapping_pow" | "saturating_pow" | "checked_pow" | "overflowing_pow", 1) => {
                let e = arg(self, 0, &Ty::Int("u32"))?;
                let core = format!("{0} __b = {1}, __r = 1; uint32_t __e = {2}; bool __o = 0; while (__e--) {{ __o |= __builtin_mul_overflow(__r, __b, &__r); }}", ct, c, e);
                match m {
                    "wrapping_pow" => (format!("({{ {} __r; }})", core), t.clone()),
                    "checked_pow" => {
                        let rt = Ty::Opt(Box::new(t.clone()));
                        self.use_ty(&rt);
                        (format!("({{ {} OO_{}((!__o), (__r)); }})", core, cty(&rt)), rt)
                    }
                    "overflowing_pow" => {
                        let tt = Ty::Tuple(vec![t.clone(), Ty::Bool]);
                        self.use_ty(&tt);
                        (format!("({{ {} ({}){{ .m_0 = __r, .m_1 = __o }}; }})", core, cty(&tt)), tt)
                    }
                    _ => {
                        let (lo, hi) = if signed(&t) {
                            let bits = int_bits(&t);
                            (format!("(({})(({0})1 << {}))", ct, bits - 1), format!("(({0})~(({0})1 << {1}))", ct, bits - 1))
                        } else {
                            ("0".to_string(), format!("(~({})0)", ct))
                        };
                        (format!("({{ {0} __o ? ((__b < 0 && ({1} & 1)) ? {2} : {3}) : __r; }})", core, e, lo, hi), t.clone())
                    }
                }
            }
            (Ty::Int(_), "rotate_left" | "rotate_right", 1) => {
                let o = arg(self, 0, &Ty::Int("u32"))?;
                let bits = int_bits(&t);
                let mask = if bits == 64 { "~0ULL".to_string() } else { format!("((1ULL << {}) - 1)", bits) };
                let (a, b) = if m == "rotate_left" { ("<<", ">>") } else { (">>", "<<") };
                (format!("({{ uint64_t __v = (uint64_t)({1}) & {3}; uint32_t __r = ({2}) % {4}; ({0})(__r ? ((__v {5} __r) | (__v {6} ({4} - __r))) & {3} : __v); }})", ct, c, o, mask, bits, a, b), t.clone())
            }
            (Ty::Int(_), "reverse_bits", 0) => {
                let bits = int_bits(&t);
                (format!("({{ uint64_t __v = (uint64_t)({1}), __r = 0; for (int __k = 0; __k < {2}; __k++) {{ __r = (__r << 1) | (__v & 1); __v >>= 1; }} ({0})__r; }})", ct, c, bits), t.clone())
            }
            (Ty::Int(_), "swap_bytes" | "to_be" | "from_be" | "to_le" | "from_le", 0) => {
                if m.ends_with("le") {
                    (c.to_string(), t.clone())
                } else {
                    let f = match int_bits(&t) { 8 => "", 16 => "__builtin_bswap16", 32 => "__builtin_bswap32", _ => "__builtin_bswap64" };
                    (format!("(({})({}({})))", ct, f, c), t.clone())
                }
            }
            (Ty::Int(_), "count_zeros", 0) => (format!("((uint32_t)({1} - __builtin_popcountll((uint64_t)({0}) & (~0ULL >> (64 - {1})))))", c, int_bits(&t)), Ty::Int("u32")),
            (Ty::Int(_), "leading_ones" | "trailing_ones", 0) => {
                let inner = Expr::Un("!", Box::new(recv.clone()));
                let mm = if m == "leading_ones" { "leading_zeros" } else { "trailing_zeros" };
                return self.method(&inner, mm, &[], &[], None);
            }
            (Ty::Int(_), "next_power_of_two", 0) => (format!("({{ {0} __v = {1}, __p = 1; while (__p < __v) __p <<= 1; __p; }})", ct, c), t.clone()),
            // isqrt: the floor square root, exact (a float estimate corrected with division, so no overflow)
            (Ty::Int(_), "isqrt", 0) => {
                let ct = cty(&t);
                (format!("({{ {0} __x = {1}; {0} __r = ({0})sqrtl((long double)__x); while (__r > 0 && __r > __x / __r) __r--; while ((__r + 1) <= __x / (__r + 1)) __r++; __r; }})", ct, c), t.clone())
            }
            (Ty::Int(_), "ilog10" | "ilog", _) if (m == "ilog10" && args.is_empty()) || (m == "ilog" && args.len() == 1) => {
                let base = if m == "ilog" { arg(self, 0, &t)? } else { "10".to_string() };
                (format!("({{ {0} __v = {1}, __b = {2}; if (__v <= 0 || __b < 2) fl_panic(\"argument of integer logarithm must be positive\"); uint32_t __r = 0; while (__v >= __b) {{ __v /= __b; __r++; }} __r; }})", ct, c, base), Ty::Int("u32"))
            }
            (Ty::Int(_), "ilog2", 0) => (format!("((uint32_t)(63 - __builtin_clzll((uint64_t)({}))))", c), Ty::Int("u32")),
            (Ty::Int(_), "rem_euclid", 1) => {
                let o = arg(self, 0, &t)?;
                (format!("({{ {0} __m = {2}; if (__m == 0) fl_panic(\"attempt to calculate the remainder with a divisor of zero\"); {0} __r = {1} % __m; if (__r < 0) __r = __m < 0 ? __r - __m : __r + __m; __r; }})", ct, c, o), t.clone())
            }
            (Ty::Int(_), "div_euclid", 1) => {
                let o = arg(self, 0, &t)?;
                (format!("({{ {0} __a = {1}, __m = {2}; if (__m == 0) fl_panic(\"attempt to divide by zero\"); {0} __q = __a / __m; if (__a % __m < 0) __q = __m > 0 ? __q - 1 : __q + 1; __q; }})", ct, c, o), t.clone())
            }
            (Ty::Int(_), "signum", 0) => (format!("({{ {0} __s = {1}; ({0})((__s > 0) - (__s < 0)); }})", ct, c), t.clone()),
            (Ty::Int(_), "count_ones", 0) => (format!("((uint32_t)__builtin_popcountll((uint64_t)({}) & (~0ULL >> (64 - {}))))", c, int_bits(&t)), Ty::Int("u32")),
            (Ty::Int(_), "trailing_zeros", 0) => (format!("({{ uint64_t __v = (uint64_t)({}) & (~0ULL >> (64 - {1})); (uint32_t)(__v ? __builtin_ctzll(__v) : {1}); }})", c, int_bits(&t)), Ty::Int("u32")),
            (Ty::Int(_), "leading_zeros", 0) => (format!("({{ uint64_t __v = (uint64_t)({}) & (~0ULL >> (64 - {1})); (uint32_t)(__v ? __builtin_clzll(__v) - (64 - {1}) : {1}); }})", c, int_bits(&t)), Ty::Int("u32")),
            (Ty::Int(_), "is_power_of_two", 0) => (format!("({{ uint64_t __v = (uint64_t)({}); __v && !(__v & (__v - 1)); }})", c), Ty::Bool),
            (Ty::Int(_), "is_positive", 0) => (format!("({} > 0)", c), Ty::Bool),
            (Ty::Int(_), "is_negative", 0) => (format!("({} < 0)", c), Ty::Bool),
            // ---- floats
            // `x.to_int_unchecked::<u8>()`: the caller guarantees x fits, so it is the plain conversion
            (Ty::Float(_), "to_int_unchecked", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Int(_))) => {
                let to = self.resolve(expect.unwrap());
                (format!("(({})({}))", cty(&to), c), to)
            }
            (Ty::Float(_), "sqrt" | "abs" | "floor" | "ceil" | "round" | "trunc" | "sin" | "cos" | "tan" | "exp" | "ln" | "log10" | "log2" | "cbrt" | "asin" | "acos" | "atan", 0) => {
                let f = match m {
                    "abs" => "fabs",
                    "ln" => "log",
                    o => o,
                };
                (format!("{}({})", f, c), t.clone())
            }
            (Ty::Float(_), "powi", 1) => {
                let e = arg(self, 0, &Ty::Int("i32"))?;
                (format!("pow({}, (double)({}))", c, e), t.clone())
            }
            (Ty::Float(_), "powf" | "atan2" | "hypot" | "log", 1) => {
                let e = arg(self, 0, &t)?;
                if m == "log" {
                    (format!("(log({}) / log({}))", c, e), t.clone())
                } else {
                    (format!("{}({}, {})", if m == "powf" { "pow" } else { m }, c, e), t.clone())
                }
            }
            (Ty::Float(_), "is_nan", 0) => (format!("isnan({})", c), Ty::Bool),
            // f32/f64::classify: the FpCategory prelude's classifier (on f64; an f32 widens exactly)
            (Ty::Float(_), "classify", 0) if self.g.funcs.contains_key("__fl_classify") => {
                let e = Expr::Call("__fl_classify".into(), vec![], vec![Expr::Cast(Box::new(recv.clone()), Ty::Float("f64"))]);
                self.expr(&e, None)?
            }
            (Ty::Float(_), "is_infinite", 0) => (format!("isinf({})", c), Ty::Bool),
            (Ty::Float(_), "is_sign_negative", 0) => (format!("(signbit({}) != 0)", c), Ty::Bool),
            (Ty::Float(_), "is_sign_positive", 0) => (format!("(signbit({}) == 0)", c), Ty::Bool),
            (Ty::Float(_), "is_normal", 0) => (format!("isnormal({})", c), Ty::Bool),
            (Ty::Float(f), "to_bits", 0) => {
                if *f == "f32" {
                    (format!("({{ float __f = {}; uint32_t __u; memcpy(&__u, &__f, 4); __u; }})", c), Ty::Int("u32"))
                } else {
                    (format!("({{ double __f = {}; uint64_t __u; memcpy(&__u, &__f, 8); __u; }})", c), Ty::Int("u64"))
                }
            }
            (Ty::Char, "escape_unicode" | "escape_default" | "escape_debug", 0) => {
                let k = match m { "escape_unicode" => 0, "escape_default" => 1, _ => 2 };
                (format!("fl_char_escape({}, {})", c, k), Ty::String)
            }
            (Ty::Float(_), "is_finite", 0) => (format!("isfinite({})", c), Ty::Bool),
            (Ty::Float(_), "fract", 0) => (format!("({{ double __f = {}; __f - trunc(__f); }})", c), t.clone()),
            (Ty::Float(_), "signum", 0) => (format!("({{ double __f = {}; isnan(__f) ? __f : signbit(__f) ? -1.0 : 1.0; }})", c), t.clone()),
            (Ty::Float(_), "to_degrees", 0) => (format!("(({}) * 57.29577951308232)", c), t.clone()),
            (Ty::Float(_), "to_radians", 0) => (format!("(({}) * 0.017453292519943295)", c), t.clone()),
            // ---- char
            (Ty::Char, "is_ascii_digit" | "is_numeric" | "is_digit", _) => (format!("({0} >= '0' && {0} <= '9')", c), Ty::Bool),
            (Ty::Char, "is_ascii_alphabetic" | "is_alphabetic", 0) => (format!("(({0} | 32) >= 'a' && ({0} | 32) <= 'z')", c), Ty::Bool),
            (Ty::Char, "is_ascii_alphanumeric" | "is_alphanumeric", 0) => (format!("((({0} | 32) >= 'a' && ({0} | 32) <= 'z') || ({0} >= '0' && {0} <= '9'))", c), Ty::Bool),
            (Ty::Char, "is_ascii_uppercase" | "is_uppercase", 0) => (format!("({0} >= 'A' && {0} <= 'Z')", c), Ty::Bool),
            (Ty::Char, "is_ascii_lowercase" | "is_lowercase", 0) => (format!("({0} >= 'a' && {0} <= 'z')", c), Ty::Bool),
            (Ty::Char, "is_whitespace" | "is_ascii_whitespace", 0) => (format!("({0} == ' ' || ({0} >= 9 && {0} <= 13))", c), Ty::Bool),
            (Ty::Char, "is_ascii_punctuation", 0) => (format!("(({0} >= 33 && {0} <= 47) || ({0} >= 58 && {0} <= 64) || ({0} >= 91 && {0} <= 96) || ({0} >= 123 && {0} <= 126))", c), Ty::Bool),
            (Ty::Char, "is_ascii", 0) => (format!("({} < 128)", c), Ty::Bool),
            (Ty::Char, "to_ascii_uppercase", 0) => (format!("({{ uint32_t __c = {}; (__c >= 'a' && __c <= 'z') ? __c - 32 : __c; }})", c), Ty::Char),
            (Ty::Char, "to_ascii_lowercase", 0) => (format!("({{ uint32_t __c = {}; (__c >= 'A' && __c <= 'Z') ? __c + 32 : __c; }})", c), Ty::Char),
            (Ty::Char, "to_uppercase", 0) => (format!("fl_case({}, 1)", c), Ty::Char),
            (Ty::Char, "to_lowercase", 0) => (format!("fl_case({}, 0)", c), Ty::Char),
            (Ty::Char, "encode_utf8", 1) => {
                // the UTF-8 bytes written to the front of the buffer, as a str
                let (b, _) = self.expr(&args[0], None)?;
                (format!("({{ __typeof__({1}) __eb = {1}; int __n = fl_utf8((char*)__eb->a, {0}); (fl_str){{ (const char*)__eb->a, (uint64_t)__n }}; }})", c, b), Ty::Str)
            }
            (Ty::Char, "len_utf8", 0) => (format!("({{ uint32_t __c = {}; (uint64_t)(__c < 0x80 ? 1 : __c < 0x800 ? 2 : __c < 0x10000 ? 3 : 4); }})", c), Ty::Int("usize")),
            (Ty::Char, "to_digit", 1) => {
                let r = arg(self, 0, &Ty::Int("u32"))?;
                let rt = Ty::Opt(Box::new(Ty::Int("u32")));
                self.use_ty(&rt);
                (format!("({{ uint32_t __c = {}, __r = {}, __d = __c >= '0' && __c <= '9' ? __c - '0' : (__c | 32) >= 'a' && (__c | 32) <= 'z' ? (__c | 32) - 'a' + 10 : 99; OO_{}((__d < __r), (__d)); }})", c, r, cty(&rt)), rt)
            }
            (Ty::Bool, "then_some" | "then", 1) => {
                let (v, vt) = if m == "then" {
                    let f = self.callable(&args[0])?;
                    self.invoke(&f, vec![])?
                } else {
                    self.expr(&args[0], None)?
                };
                let ot = Ty::Opt(Box::new(vt));
                self.use_ty(&ot);
                let otc = cty(&ot);
                // `then` runs its closure only when true; then_some's argument is evaluated either way
                if m == "then" {
                    (format!("(({}) ? {} : {})", c, opt_some(&otc, &v), opt_none(&otc)), ot)
                } else {
                    let Ty::Opt(vt) = &ot else { unreachable!() };
                    (format!("({{ bool __tc = {}; {} __ts = {}; __tc ? {} : {}; }})", c, cty(vt), v, opt_some(&otc, "__ts"), opt_none(&otc)), ot)
                }
            }
            // ---- ASCII tests and case maps shared by char and u8
            (Ty::Char | Ty::Int("u8"), "is_ascii_hexdigit" | "is_ascii_digit" | "is_ascii_alphabetic" | "is_ascii_alphanumeric" | "is_ascii_uppercase" | "is_ascii_lowercase" | "is_ascii_whitespace" | "is_ascii_punctuation" | "is_ascii_graphic" | "is_ascii_control" | "is_ascii", 0) => {
                let test = match m {
                    "is_ascii_hexdigit" => "((__c >= '0' && __c <= '9') || ((__c | 32) >= 'a' && (__c | 32) <= 'f'))",
                    "is_ascii_digit" => "(__c >= '0' && __c <= '9')",
                    "is_ascii_alphabetic" => "((__c | 32) >= 'a' && (__c | 32) <= 'z')",
                    "is_ascii_alphanumeric" => "(((__c | 32) >= 'a' && (__c | 32) <= 'z') || (__c >= '0' && __c <= '9'))",
                    "is_ascii_uppercase" => "(__c >= 'A' && __c <= 'Z')",
                    "is_ascii_lowercase" => "(__c >= 'a' && __c <= 'z')",
                    // Rust's ASCII whitespace: space, \t, \n, \x0C, \r (not \x0B)
                    "is_ascii_whitespace" => "(__c == ' ' || __c == 9 || __c == 10 || __c == 12 || __c == 13)",
                    "is_ascii_punctuation" => "((__c >= 33 && __c <= 47) || (__c >= 58 && __c <= 64) || (__c >= 91 && __c <= 96) || (__c >= 123 && __c <= 126))",
                    "is_ascii_graphic" => "(__c >= 33 && __c <= 126)",
                    "is_ascii_control" => "(__c < 32 || __c == 127)",
                    _ => "(__c < 128)",
                };
                (format!("({{ uint32_t __c = {}; {}; }})", c, test), Ty::Bool)
            }
            (Ty::Int("u8"), "to_ascii_uppercase" | "to_ascii_lowercase", 0) => {
                let f = if m == "to_ascii_uppercase" { "(__c >= 'a' && __c <= 'z') ? __c - 32 : __c" } else { "(__c >= 'A' && __c <= 'Z') ? __c + 32 : __c" };
                (format!("({{ uint8_t __c = {}; (uint8_t)({}); }})", c, f), t.clone())
            }
            (Ty::Char | Ty::Int("u8"), "eq_ignore_ascii_case", 1) => {
                let (o, _) = self.expr(&args[0], None)?;
                let (o, _) = self.deref_code(&o, &Ty::Ref(Box::new(t.clone()), false));
                (format!("({{ uint32_t __a = {}, __b = {}; if (__a >= 'A' && __a <= 'Z') __a += 32; if (__b >= 'A' && __b <= 'Z') __b += 32; __a == __b; }})", c, o), Ty::Bool)
            }
            // ---- strings (&str and String)
            (Ty::Str | Ty::String, _, _) => return self.str_method(c, &t, lv, m, targs, args, expect, recv),
            // ---- Vec / slices / arrays
            (Ty::Vec(_) | Ty::Array(..), _, _) | (Ty::Ref(..), _, _) => return self.seq_method(c, &t, lv, m, args, expect),
            // ---- Option
            (Ty::Opt(_), "is_some" | "is_none", 0) => (format!("({}{})", if m == "is_none" { "!" } else { "" }, opt_is(&ct, &c)), Ty::Bool),
            (Ty::Opt(i), "unwrap" | "expect", _) => {
                let msg = if m == "expect" { self.str_arg(args.first())? } else { "\"called `Option::unwrap()` on a `None` value\"".into() };
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; if (!{}) fl_panic({}); {}; }})", ct, tmp, c, opt_is(&ct, &tmp), msg, opt_val(&ct, &tmp)), (**i).clone())
            }
            (Ty::Opt(i), "unwrap_or", 1) => {
                let d = arg(self, 0, i)?;
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; {} ? {} : ({}); }})", ct, tmp, c, opt_is(&ct, &tmp), opt_val(&ct, &tmp), d), (**i).clone())
            }
            (Ty::Opt(i), "unwrap_or_default", 0) => {
                let d = self.default_code(i)?;
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; {} ? {} : ({}); }})", ct, tmp, c, opt_is(&ct, &tmp), opt_val(&ct, &tmp), d), (**i).clone())
            }
            (Ty::Opt(i), "unwrap_or_else", 1) => {
                let f = self.callable(&args[0])?;
                let (d, dt) = self.invoke(&f, vec![])?;
                self.unify(i, &dt, "unwrap_or_else")?;
                let d = self.never_as(&d, &dt, i);
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; {} ? {} : ({}); }})", ct, tmp, c, opt_is(&ct, &tmp), opt_val(&ct, &tmp), d), (**i).clone())
            }
            (Ty::Opt(i), "map" | "and_then" | "filter" | "is_some_and" | "map_or", _) => {
                let tmp = self.fresh("o");
                let fexpr = if m == "map_or" { args.get(1) } else { args.first() }.ok_or("missing closure")?;
                let f = self.callable(fexpr)?;
                let argv = if m == "filter" { (format!("(&{})", opt_val(&ct, &tmp)), Ty::Ref(i.clone(), false)) } else { (opt_val(&ct, &tmp), (**i).clone()) };
                if let (true, Some(Ty::Opt(want))) = (m == "map", expect.map(|e| self.resolve(e))) {
                    self.clo_expect = Some(*want);
                }
                let (r, rt) = self.invoke(&f, vec![argv])?;
                self.clo_expect = None;
                match m {
                    "map" => {
                        let ot = Ty::Opt(Box::new(rt.clone()));
                        self.use_ty(&ot);
                        (format!("({{ {0} {1} = {2}; {3} ? {4} : {5}; }})", ct, tmp, c, opt_is(&ct, &tmp), opt_some(&cty(&ot), &r), opt_none(&cty(&ot))), ot)
                    }
                    "and_then" => (format!("({{ {0} {1} = {2}; {5} ? {4} : {3}; }})", ct, tmp, c, opt_none(&cty(&rt)), r, opt_is(&ct, &tmp)), rt),
                    "filter" => (format!("({{ {0} {1} = {2}; ({4} && ({3})) ? {1} : {5}; }})", ct, tmp, c, r, opt_is(&ct, &tmp), opt_none(&ct)), t.clone()),
                    "is_some_and" => (format!("({{ {0} {1} = {2}; {4} && ({3}); }})", ct, tmp, c, r, opt_is(&ct, &tmp)), Ty::Bool),
                    _ => {
                        let d = arg(self, 0, &rt)?;
                        (format!("({{ {0} {1} = {2}; {5} ? ({3}) : ({4}); }})", ct, tmp, c, r, d, opt_is(&ct, &tmp)), rt)
                    }
                }
            }
            (Ty::Opt(i), "flatten", 0) if matches!(self.resolve(i), Ty::Opt(_)) => {
                let it = self.resolve(i);
                let tmp = self.fresh("o");
                (format!("({{ {0} {1} = {2}; {3} ? {4} : {5}; }})", ct, tmp, c, opt_is(&ct, &tmp), opt_val(&ct, &tmp), opt_none(&cty(&it))), it)
            }
            (Ty::Opt(i), "ok_or_else", 1) => {
                let f = self.callable(&args[0])?;
                let (e, et) = self.invoke(&f, vec![])?;
                let rt = Ty::Res(i.clone(), Box::new(et));
                self.use_ty(&rt);
                let tmp = self.fresh("o");
                (format!("({{ {0} {1} = {2}; {5} ? ({3}){{ .tag = 0, .u.ok = {6} }} : ({3}){{ .tag = 1, .u.err = {4} }}; }})", ct, tmp, c, cty(&rt), e, opt_is(&ct, &tmp), opt_val(&ct, &tmp)), rt)
            }
            (Ty::Opt(i), "map_or_else", 2) => {
                let tmp = self.fresh("o");
                let f = self.callable(&args[1])?;
                let (r, rt) = self.invoke(&f, vec![(opt_val(&ct, &tmp), (**i).clone())])?;
                let d = self.callable(&args[0])?;
                let (dc, dt) = self.invoke(&d, vec![])?;
                self.unify(&rt, &dt, "map_or_else")?;
                (format!("({{ {0} {1} = {2}; {5} ? ({3}) : ({4}); }})", ct, tmp, c, r, dc, opt_is(&ct, &tmp)), rt)
            }
            (Ty::Opt(i), "as_deref" | "as_deref_mut", 0) => {
                // Option<Box<T>> / Option<String> / Option<Vec<T>> / Option<&T>: an Option of the dereferenced reference
                let mu = m == "as_deref_mut";
                let it = self.resolve(i);
                let tmp = self.fresh("o");
                let place = if lv { format!("{0}* {1}p = &{2};", ct, tmp, c) } else { format!("{0} {1}v = {2}; {0}* {1}p = &{1}v;", ct, tmp, c) };
                let val = opt_val(&ct, &format!("(*{}p)", tmp));
                let (inner_code, inner_t) = match &it {
                    Ty::Boxed(x) => (format!("(&*{})", val), Ty::Ref(x.clone(), mu)),
                    Ty::Rc(x) => (format!("(&*{})", val), Ty::Ref(x.clone(), false)),
                    Ty::String => (format!("((fl_str){{ {0}.p, {0}.len }})", val), Ty::Str),
                    Ty::Vec(x) => {
                        let st = Ty::Ref(Box::new(Ty::Slice(x.clone())), mu);
                        self.use_ty(&st);
                        (format!("(({}){{ {1}.p, {1}.len }})", cty(&st), val), st)
                    }
                    Ty::Ref(x, _) => match self.resolve(x) {
                        Ty::String => (format!("((fl_str){{ {0}->p, {0}->len }})", val), Ty::Str),
                        Ty::Boxed(y) => (format!("(&**{})", val), Ty::Ref(y, false)),
                        _ => (val.clone(), it.clone()),
                    },
                    _ => (format!("(&{})", val), Ty::Ref(Box::new(it.clone()), mu)),
                };
                let ot = Ty::Opt(Box::new(inner_t));
                self.use_ty(&ot);
                let otc = cty(&ot);
                (format!("({{ {} {} ? {} : {}; }})", place, opt_is(&ct, &format!("(*{}p)", tmp)), opt_some(&otc, &inner_code), opt_none(&otc)), ot)
            }
            (Ty::Opt(i), "ok_or", 1) => {
                let (e, et) = self.expr(&args[0], None)?;
                let rt = Ty::Res(i.clone(), Box::new(et));
                self.use_ty(&rt);
                let tmp = self.fresh("o");
                (format!("({{ {0} {1} = {2}; {5} ? ({3}){{ .tag = 0, .u.ok = {6} }} : ({3}){{ .tag = 1, .u.err = {4} }}; }})", ct, tmp, c, cty(&rt), e, opt_is(&ct, &tmp), opt_val(&ct, &tmp)), rt)
            }
            (Ty::Opt(i), "cloned" | "copied", 0) => {
                let inner = match self.resolve(i) {
                    Ty::Ref(x, _) => *x,
                    _ => return Err(format!(".{}() needs an Option<&T>", m)),
                };
                let ot = Ty::Opt(Box::new(inner.clone()));
                self.use_ty(&ot);
                let tmp = self.fresh("o");
                let cl = self.clone_code(&format!("(*{})", opt_val(&ct, &tmp)), &inner)?;
                (format!("({{ {0} {1} = {2}; {3} ? {4} : {5}; }})", ct, tmp, c, opt_is(&ct, &tmp), opt_some(&cty(&ot), &cl), opt_none(&cty(&ot))), ot)
            }
            (Ty::Opt(i), "as_ref" | "as_mut", 0) => {
                let ot = Ty::Opt(Box::new(Ty::Ref(i.clone(), m == "as_mut")));
                self.use_ty(&ot);
                if !lv {
                    return Err(".as_ref() needs a place".into());
                }
                (format!("({{ {0}* __o = &{1}; {2} ? {3} : {4}; }})", ct, c, opt_is(&ct, "*__o"), opt_some(&cty(&ot), &format!("&{}", opt_val(&ct, "*__o"))), opt_none(&cty(&ot))), ot)
            }
            (Ty::Res(a, b), "as_ref" | "as_mut", 0) => {
                let rt = Ty::Res(Box::new(Ty::Ref(a.clone(), m == "as_mut")), Box::new(Ty::Ref(b.clone(), m == "as_mut")));
                self.use_ty(&rt);
                let bind = if lv { format!("{0}* __o = &{1};", ct, c) } else { format!("{0} __ov = {1}; {0}* __o = &__ov;", ct, c) };
                (format!("({{ {0} __o->tag ? ({1}){{ .tag = 1, .u.err = &__o->u.err }} : ({1}){{ .tag = 0, .u.ok = &__o->u.ok }}; }})", bind, cty(&rt)), rt)
            }
            (Ty::Named(_) | Ty::App(..), "as_ref" | "as_mut", 0) if lv => (format!("(&{})", c), Ty::Ref(Box::new(t.clone()), m == "as_mut")),
            (Ty::Opt(_), "take", 0) => {
                if !lv {
                    return Err(".take() needs a place".into());
                }
                (format!("({{ {0}* __o = &{1}; {0} __v = *__o; *__o = {2}; __v; }})", ct, c, opt_none(&ct)), t.clone())
            }
            (Ty::Opt(i), "replace" | "insert" | "get_or_insert", 1) => {
                if !lv {
                    return Err(format!(".{}() needs a place", m));
                }
                let v = arg(self, 0, i)?;
                let it = cty(&self.resolve(i));
                match m {
                    // the old value comes back; the new one is stored
                    "replace" => (format!("({{ {0}* __o = &{1}; {0} __old = *__o; {3} __nv = {2}; *__o = {4}; __old; }})", ct, c, v, it, opt_some(&ct, "__nv")), t.clone()),
                    "insert" => (format!("({{ {0}* __o = &{1}; {3} __nv = {2}; *__o = {4}; &{5}; }})", ct, c, v, it, opt_some(&ct, "__nv"), opt_val(&ct, "*__o")), Ty::Ref(i.clone(), true)),
                    _ => (format!("({{ {0}* __o = &{1}; {3} __nv = {2}; if (!{5}) *__o = {4}; &{6}; }})", ct, c, v, it, opt_some(&ct, "__nv"), opt_is(&ct, "*__o"), opt_val(&ct, "*__o")), Ty::Ref(i.clone(), true)),
                }
            }
            (Ty::Opt(i), "get_or_insert_with", 1) => {
                if !lv {
                    return Err(".get_or_insert_with() needs a place".into());
                }
                let f = self.callable(&args[0])?;
                let (v, vt) = self.invoke(&f, vec![])?;
                self.unify(i, &vt, "get_or_insert_with")?;
                let it = cty(&self.resolve(i));
                (format!("({{ {0}* __o = &{1}; if (!{4}) {{ {3} __nv = {2}; *__o = {5}; }} &{6}; }})", ct, c, v, it, opt_is(&ct, "*__o"), opt_some(&ct, "__nv"), opt_val(&ct, "*__o")), Ty::Ref(i.clone(), true))
            }
            (Ty::Res(o, e), "map_or" | "map_or_else" | "is_ok_and" | "is_err_and", _) => {
                let tmp = self.fresh("r");
                let fexpr = if matches!(m, "map_or" | "map_or_else") { args.get(1) } else { args.first() }.ok_or("missing closure")?;
                let f = self.callable(fexpr)?;
                let argv = if m == "is_err_and" { (format!("{}.u.err", tmp), (**e).clone()) } else { (format!("{}.u.ok", tmp), (**o).clone()) };
                let (r, rt) = self.invoke(&f, vec![argv])?;
                match m {
                    "is_ok_and" => (format!("({{ {0} {1} = {2}; !{1}.tag && ({3}); }})", ct, tmp, c, r), Ty::Bool),
                    "is_err_and" => (format!("({{ {0} {1} = {2}; {1}.tag && ({3}); }})", ct, tmp, c, r), Ty::Bool),
                    "map_or" => {
                        let d = arg(self, 0, &rt)?;
                        (format!("({{ {0} {1} = {2}; !{1}.tag ? ({3}) : ({4}); }})", ct, tmp, c, r, d), rt)
                    }
                    _ => {
                        let df = self.callable(&args[0])?;
                        let (d, dt) = self.invoke(&df, vec![(format!("{}.u.err", tmp), (**e).clone())])?;
                        self.unify(&rt, &dt, "map_or_else")?;
                        (format!("({{ {0} {1} = {2}; !{1}.tag ? ({3}) : ({4}); }})", ct, tmp, c, r, d), rt)
                    }
                }
            }
            (Ty::Res(o, e), "or_else", 1) => {
                let tmp = self.fresh("r");
                let f = self.callable(&args[0])?;
                let (r, rt) = self.invoke(&f, vec![(format!("{}.u.err", tmp), (**e).clone())])?;
                let rr = self.resolve(&rt);
                let Ty::Res(o2, _) = rr.clone() else { return Err("or_else's closure must return a Result".into()) };
                self.unify(o, &o2, "or_else")?;
                (format!("({{ {0} {1} = {2}; !{1}.tag ? ({3}){{ .tag = 0, .u.ok = {1}.u.ok }} : {4}; }})", ct, tmp, c, cty(&rr), r), rr)
            }
            (Ty::Opt(_), "or_else", 1) => {
                let f = self.callable(&args[0])?;
                let (o, ot) = self.invoke(&f, vec![])?;
                self.unify(&t, &ot, "or_else")?;
                let tmp = self.fresh("o");
                (format!("({{ {0} {1} = {2}; {4} ? {1} : ({3}); }})", ct, tmp, c, o, opt_is(&ct, &tmp)), t.clone())
            }
            (Ty::Opt(_), "or", 1) => {
                let o = arg(self, 0, &t)?;
                let tmp = self.fresh("o");
                (format!("({{ {0} {1} = {2}; {4} ? {1} : ({3}); }})", ct, tmp, c, o, opt_is(&ct, &tmp)), t.clone())
            }
            // ---- Result
            (Ty::Res(..), "join", 0) => (c.to_string(), t.clone()),
            (Ty::Res(..), "is_ok" | "is_err", 0) => (format!("({}{}.tag)", if m == "is_ok" { "!" } else { "" }, c), Ty::Bool),
            (Ty::Res(o, e), "unwrap" | "expect", _) => {
                let msg = if m == "expect" { self.str_arg(args.first())? } else { "\"called `Result::unwrap()` on an `Err` value\"".into() };
                let tmp = self.fresh("r");
                let _ = e;
                (format!("({{ {} {} = {}; if ({}.tag) fl_panic({}); {}.u.ok; }})", ct, tmp, c, tmp, msg, tmp), (**o).clone())
            }
            (Ty::Res(_, e), "unwrap_err", 0) => {
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; if (!{}.tag) fl_panic(\"called `Result::unwrap_err()` on an `Ok` value\"); {}.u.err; }})", ct, tmp, c, tmp, tmp), (**e).clone())
            }
            (Ty::Res(o, _), "unwrap_or", 1) => {
                let d = arg(self, 0, o)?;
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; !{}.tag ? {}.u.ok : ({}); }})", ct, tmp, c, tmp, tmp, d), (**o).clone())
            }
            (Ty::Res(o, _), "unwrap_or_default", 0) => {
                let d = self.default_code(o)?;
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; !{}.tag ? {}.u.ok : ({}); }})", ct, tmp, c, tmp, tmp, d), (**o).clone())
            }
            (Ty::Res(o, e), "unwrap_or_else", 1) => {
                let tmp = self.fresh("r");
                let f = self.callable(&args[0])?;
                let (d, dt) = self.invoke(&f, vec![(format!("{}.u.err", tmp), (**e).clone())])?;
                self.unify(o, &dt, "unwrap_or_else")?;
                let d = self.never_as(&d, &dt, o);
                (format!("({{ {} {} = {}; !{}.tag ? {}.u.ok : ({}); }})", ct, tmp, c, tmp, tmp, d), (**o).clone())
            }
            (Ty::Res(o, e), "ok" | "err", 0) => {
                let (it, field, tagc) = if m == "ok" { (o.clone(), "ok", "!") } else { (e.clone(), "err", "") };
                let ot = Ty::Opt(it);
                self.use_ty(&ot);
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; {}; }})", ct, tmp, c, opt_of(&cty(&ot), &format!("{}{}.tag", tagc, tmp), &format!("{}.u.{}", tmp, field))), ot)
            }
            (Ty::Res(o, e), "map" | "map_err" | "and_then", 1) => {
                let tmp = self.fresh("r");
                let f = self.callable(&args[0])?;
                let (arg_code, arg_ty) = if m == "map_err" { (format!("{}.u.err", tmp), (**e).clone()) } else { (format!("{}.u.ok", tmp), (**o).clone()) };
                let (r, rt) = self.invoke(&f, vec![(arg_code, arg_ty)])?;
                match m {
                    "map" => {
                        let nt = Ty::Res(Box::new(rt), e.clone());
                        self.use_ty(&nt);
                        (format!("({{ {0} {1} = {2}; !{1}.tag ? ({3}){{ .tag = 0, .u.ok = {4} }} : ({3}){{ .tag = 1, .u.err = {1}.u.err }}; }})", ct, tmp, c, cty(&nt), r), nt)
                    }
                    "map_err" => {
                        let nt = Ty::Res(o.clone(), Box::new(rt));
                        self.use_ty(&nt);
                        (format!("({{ {0} {1} = {2}; {1}.tag ? ({3}){{ .tag = 1, .u.err = {4} }} : ({3}){{ .tag = 0, .u.ok = {1}.u.ok }}; }})", ct, tmp, c, cty(&nt), r), nt)
                    }
                    _ => {
                        let rr = self.resolve(&rt);
                        let Ty::Res(_, e2) = rr.clone() else { return Err("and_then's closure must return a Result".into()) };
                        self.unify(e, &e2, "and_then")?;
                        (format!("({{ {0} {1} = {2}; !{1}.tag ? {4} : ({3}){{ .tag = 1, .u.err = {1}.u.err }}; }})", ct, tmp, c, cty(&rr), r), rr)
                    }
                }
            }
            (Ty::Named(n), _, _) if std_stream(n).is_some() || n == "File" => {
                // the C stream behind a std handle or its lock; a File has its own FILE*
                let fp_of = |c: &str| if n == "File" { format!("(FILE*)(uintptr_t)({}).m_f", c) } else { std_stream(n).unwrap().to_string() };
                let rt_io = |x: &mut Self, ok: Ty| -> Ty {
                    let rt = Ty::Res(Box::new(ok), Box::new(Ty::Named("IoError".into())));
                    x.use_ty(&rt);
                    rt
                };
                match (m, nargs) {
                    // io::IsTerminal
                    ("is_terminal", 0) => {
                        let fd = if n == "File" { format!("fileno((FILE*)(uintptr_t)({}).m_f)", c) } else { format!("fileno({})", std_stream(n).unwrap()) };
                        (format!("((bool)isatty({}))", fd), Ty::Bool)
                    }
                    // AsRawFd / IntoRawFd
                    ("as_raw_fd" | "into_raw_fd", 0) => {
                        let fd = if n == "File" { format!("fileno((FILE*)(uintptr_t)({}).m_f)", c) } else { format!("fileno({})", std_stream(n).unwrap()) };
                        (format!("((int32_t){})", fd), Ty::Int("i32"))
                    }
                    ("metadata", 0) if n == "File" => {
                        let mt = Ty::Named("FlMetadata".into());
                        let rt = Ty::Res(Box::new(mt.clone()), Box::new(Ty::Named("IoError".into())));
                        self.use_ty(&mt);
                        self.use_ty(&rt);
                        (format!("({{ struct stat __sb; {2} __m = {{ 0 }}; int __e = fstat(fileno((FILE*)(uintptr_t)({0}).m_f), &__sb) ? errno : 0; if (!__e) {{ __m.m_len = (uint64_t)__sb.st_size; __m.m_kind = S_ISDIR(__sb.st_mode) ? 1 : S_ISREG(__sb.st_mode) ? 2 : S_ISLNK(__sb.st_mode) ? 3 : 0; __m.m_dev = (uint64_t)__sb.st_dev; __m.m_ino = (uint64_t)__sb.st_ino; __m.m_mode = (uint32_t)__sb.st_mode; }} __e ? ({1}){{ .tag = 1, .u.err = {{ __e }} }} : ({1}){{ .tag = 0, .u.ok = __m }}; }})", c, cty(&rt), cty(&mt)), rt)
                    }
                    // a lock is the same stream (flint's writes are whole calls into stdio, which locks itself)
                    ("lock", 0) if !n.ends_with("Lock") && n != "File" => {
                        let lt = Ty::Named(format!("{}Lock", n));
                        (format!("((S_{}Lock){{ 0 }})", n), lt)
                    }
                    ("lock", 0) => (c.to_string(), t.clone()),
                    ("read_line", 1) => {
                        let (s, _) = self.expr_coerce(&args[0], &Ty::Ref(Box::new(Ty::String), true))?;
                        let rt = rt_io(self, Ty::Int("usize"));
                        (format!("(({}){{ .tag = 0, .u.ok = (uint64_t)fl_read_line({}) }})", cty(&rt), s), rt)
                    }
                    ("read_to_string", 1) => {
                        let (s, _) = self.expr_coerce(&args[0], &Ty::Ref(Box::new(Ty::String), true))?;
                        let rt = rt_io(self, Ty::Int("usize"));
                        let fp = fp_of(c);
                        (format!("({{ fl_string* __s = {}; fl_string __a = fl_read_all({}); fl_str_push_str(__s, __a.p, __a.len); ({}){{ .tag = 0, .u.ok = __a.len }}; }})", s, fp, cty(&rt)), rt)
                    }
                    ("flush", 0) => {
                        let rt = rt_io(self, Ty::Unit);
                        let fp = fp_of(c);
                        (format!("({{ fflush({}); ({}){{ .tag = 0 }}; }})", fp, cty(&rt)), rt)
                    }
                    ("write" | "write_all", 1) => {
                        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                        self.use_ty(&st);
                        let (b, _) = self.expr_coerce(&args[0], &st)?;
                        let rt = rt_io(self, if m == "write" { Ty::Int("usize") } else { Ty::Unit });
                        let val = if m == "write" { ".u.ok = __b.len" } else { ".tag = 0" };
                        // a File writes to its own FILE*, stdout / Stdout to stdout
                        let fp = fp_of(c);
                        (format!("({{ {} __b = {}; fwrite(__b.p, 1, __b.len, {}); ({}){{ {} }}; }})", cty(&st), b, fp, cty(&rt), val), rt)
                    }
                    _ => return Err(format!("no method `{}` on {}", m, n)),
                }
            }
            // ---- Ordering
            (Ty::Named(n), _, _) if n == "Ordering" => match (m, nargs) {
                ("reverse", 0) => (format!("((S_Ordering){{ .tag = 2 - ({}).tag }})", c), t.clone()),
                ("then", 1) => {
                    let o = arg(self, 0, &t)?;
                    (format!("({{ S_Ordering __a = {}; __a.tag == 1 ? ({}) : __a; }})", c, o), t.clone())
                }
                ("then_with", 1) => {
                    let f = self.callable(&args[0])?;
                    let (o, _) = self.invoke(&f, vec![])?;
                    (format!("({{ S_Ordering __a = {}; __a.tag == 1 ? ({}) : __a; }})", c, o), t.clone())
                }
                ("is_lt", 0) => (format!("(({}).tag == 0)", c), Ty::Bool),
                ("is_eq", 0) => (format!("(({}).tag == 1)", c), Ty::Bool),
                ("is_gt", 0) => (format!("(({}).tag == 2)", c), Ty::Bool),
                ("is_le", 0) => (format!("(({}).tag != 2)", c), Ty::Bool),
                ("is_ge", 0) => (format!("(({}).tag != 0)", c), Ty::Bool),
                ("is_ne", 0) => (format!("(({}).tag != 1)", c), Ty::Bool),
                _ => return Err(format!("no method `{}` on Ordering", m)),
            },
            _ => return Err(format!("no method `{}` with {} argument(s) on {} (not supported yet)", m, nargs, show(&self.deep(&t)))),
        })
    }

    // methods of std's time, fs and process values (Instant, SystemTime, Metadata, Command, ExitStatus) and of
    // Duration (a u64 count of microseconds)
    fn os_method(&mut self, c: &str, t: &Ty, lv: bool, m: &str, args: &[Expr]) -> R<Option<(String, Ty)>> {
        let t = self.resolve(t);
        let io = |x: &mut Self, ok: Ty| -> Ty {
            let rt = Ty::Res(Box::new(ok), Box::new(Ty::Named("IoError".into())));
            x.use_ty(&rt);
            rt
        };
        let named = |t: &Ty| match t { Ty::Named(n) => n.clone(), _ => String::new() };
        // Command's builders work through &mut Command too
        let (cmd_ptr, is_cmd) = match &t {
            Ty::Named(n) if n == "FlCommand" => (if lv || c.starts_with("(*") { format!("(&{})", c) } else { String::new() }, true),
            Ty::Ref(i, _) if named(&self.resolve(i)) == "FlCommand" => (c.to_string(), true),
            _ => (String::new(), false),
        };
        if is_cmd {
            let ct = cty(&Ty::Named("FlCommand".into()));
            let (bind, val_ret) = if cmd_ptr.is_empty() { (format!("{0} __cv = {1}; {0}* __c = &__cv;", ct, c), true) } else { (format!("{}* __c = {};", ct, cmd_ptr), false) };
            let push = |x: &str| format!("{{ fl_str __a = {}; __c->m_args.p = fl_grow(__c->m_args.p, &__c->m_args.cap, __c->m_args.len + 1, sizeof(fl_string)); __c->m_args.p[__c->m_args.len++] = fl_str_from(__a.p, __a.len); }}", x);
            let ret_ty = if val_ret { Ty::Named("FlCommand".into()) } else { Ty::Ref(Box::new(Ty::Named("FlCommand".into())), true) };
            let tail = if val_ret { "__cv" } else { "__c" };
            return Ok(Some(match (m, args.len()) {
                ("arg", 1) => {
                    let a = self.flstr_arg(Some(&args[0]))?;
                    (format!("({{ {} {} {}; }})", bind, push(&a), tail), ret_ty)
                }
                // env(k, v): set for the child only (kept as k, v pairs, applied around the run)
                ("env", 2) => {
                    let k = self.flstr_arg(Some(&args[0]))?;
                    let v = self.flstr_arg(Some(&args[1]))?;
                    let pushe = |x: &str| format!("{{ fl_str __a = {}; __c->m_envs.p = fl_grow(__c->m_envs.p, &__c->m_envs.cap, __c->m_envs.len + 1, sizeof(fl_string)); __c->m_envs.p[__c->m_envs.len++] = fl_str_from(__a.p, __a.len); }}", x);
                    (format!("({{ {} {} {} {}; }})", bind, pushe(&k), pushe(&v), tail), ret_ty)
                }
                ("args", 1) => {
                    // any sequence or iterator of string-likes: each one pushed
                    let src = &args[0];
                    let (sc, st) = if is_chain(src) {
                        let vt = Ty::Vec(Box::new(self.new_var()));
                        self.expr_coerce(&Expr::MCall(Box::new(src.clone()), "collect".into(), vec![vt.clone()], vec![]), &vt)?
                    } else {
                        self.expr(src, None)?
                    };
                    let (sc, st) = self.deref_code(&sc, &st);
                    let base = self.fresh("ca");
                    let (el, setup, ptr, len) = self.seq_view(&sc, &st, false, &base)?;
                    let elv = format!("{}[__j]", ptr);
                    let (ec, et) = self.deref_code(&elv, &el);
                    let es = self.as_flstr(&ec, &et)?;
                    (format!("({{ {} {} for (uint64_t __j = 0; __j < {}; __j++) {} {}; }})", bind, setup, len, push(&es), tail), ret_ty)
                }
                // stdin / stdout / stderr(Stdio): inherit (0), piped (1) or null (2), applied at spawn
                ("stdin" | "stdout" | "stderr", 1) => {
                    let (sc, _) = self.expr(&args[0], None)?;
                    let f = match m { "stdin" => "sin", "stdout" => "sout", _ => "serr" };
                    (format!("({{ {} __c->m_{} = ({}).m___mode; {}; }})", bind, f, sc, tail), ret_ty)
                }
                // spawn(): the child runs with the configured pipes; a Child (the process prelude) holds their ends
                ("spawn", 0) => {
                    let argv = format!("uint64_t __n = __c->m_args.len; char** __av = malloc((__n + 2) * sizeof(char*)); __av[0] = fl_str_nul((fl_str){{ __c->m_prog.p, __c->m_prog.len }}); for (uint64_t __j = 0; __j < __n; __j++) __av[__j + 1] = fl_str_nul((fl_str){{ __c->m_args.p[__j].p, __c->m_args.p[__j].len }}); __av[__n + 1] = 0;");
                    let envs_set = "uint64_t __ne = __c->m_envs.len / 2; char** __old = __ne ? calloc(__ne, sizeof(char*)) : 0; for (uint64_t __j = 0; __j < __ne; __j++) { char* __k = fl_str_nul((fl_str){ __c->m_envs.p[2*__j].p, __c->m_envs.p[2*__j].len }); char* __v = fl_str_nul((fl_str){ __c->m_envs.p[2*__j+1].p, __c->m_envs.p[2*__j+1].len }); const char* __g = getenv(__k); __old[__j] = __g ? strdup(__g) : 0; setenv(__k, __v, 1); free(__k); free(__v); }";
                    let envs_restore = "for (uint64_t __j = 0; __j < __ne; __j++) { char* __k = fl_str_nul((fl_str){ __c->m_envs.p[2*__j].p, __c->m_envs.p[2*__j].len }); if (__old[__j]) { setenv(__k, __old[__j], 1); free(__old[__j]); } else unsetenv(__k); free(__k); } free(__old); for (uint64_t __j = 0; __j <= __n; __j++) free(__av[__j]); free(__av);";
                    let i32t = Ty::Int("i32");
                    self.scopes.push(vec![
                        ("__fl_se".into(), i32t.clone(), "__se".into()),
                        ("__fl_pid".into(), i32t.clone(), "__spid".into()),
                        ("__fl_f0".into(), i32t.clone(), "__sfd[0]".into()),
                        ("__fl_f1".into(), i32t.clone(), "__sfd[1]".into()),
                        ("__fl_f2".into(), i32t.clone(), "__sfd[2]".into()),
                    ]);
                    let r = self.call("__fl_child_new", &[], &["__fl_se", "__fl_pid", "__fl_f0", "__fl_f1", "__fl_f2"].map(|v| Expr::Var(v.into())), None);
                    self.scopes.pop();
                    let (cc, ct) = r?;
                    (format!("({{ {} {} {} int __sfd[3] = {{ -1, -1, -1 }}; int32_t __spid = 0; int32_t __se = fl_spawn(__av, __c->m_sin, __c->m_sout, __c->m_serr, __sfd, &__spid); {} {}; }})", bind, argv, envs_set, envs_restore, cc), ct)
                }
                ("output" | "status" | "spawn_wait", 0) => {
                    let capture = m == "output";
                    let ok = if capture { Ty::Named("FlOutput".into()) } else { Ty::Named("FlExitStatus".into()) };
                    self.use_ty(&ok);
                    self.use_ty(&Ty::Vec(Box::new(Ty::Int("u8"))));
                    let rt = io(self, ok.clone());
                    let fill = if capture {
                        format!("{0} __r = {{ 0 }}; __r.m_status.m_code = __code; __r.m_stdout.p = (uint8_t*)__o.p; __r.m_stdout.len = __o.len; __r.m_stdout.cap = __o.cap; __r.m_stderr.p = (uint8_t*)__e2.p; __r.m_stderr.len = __e2.len; __r.m_stderr.cap = __e2.cap;", cty(&ok))
                    } else {
                        format!("{0} __r = {{ .m_code = __code }};", cty(&ok))
                    };
                    (format!("({{ {} uint64_t __n = __c->m_args.len; char** __av = malloc((__n + 2) * sizeof(char*)); __av[0] = fl_str_nul((fl_str){{ __c->m_prog.p, __c->m_prog.len }}); for (uint64_t __j = 0; __j < __n; __j++) __av[__j + 1] = fl_str_nul((fl_str){{ __c->m_args.p[__j].p, __c->m_args.p[__j].len }}); __av[__n + 1] = 0; fl_string __o = {{ 0 }}, __e2 = {{ 0 }}; int32_t __code = 0; uint64_t __ne = __c->m_envs.len / 2; char** __old = __ne ? calloc(__ne, sizeof(char*)) : 0; for (uint64_t __j = 0; __j < __ne; __j++) {{ char* __k = fl_str_nul((fl_str){{ __c->m_envs.p[2*__j].p, __c->m_envs.p[2*__j].len }}); char* __v = fl_str_nul((fl_str){{ __c->m_envs.p[2*__j+1].p, __c->m_envs.p[2*__j+1].len }}); const char* __g = getenv(__k); __old[__j] = __g ? strdup(__g) : 0; setenv(__k, __v, 1); free(__k); free(__v); }} int __e = fl_run(__av, {}, &__o, &__e2, &__code); for (uint64_t __j = 0; __j < __ne; __j++) {{ char* __k = fl_str_nul((fl_str){{ __c->m_envs.p[2*__j].p, __c->m_envs.p[2*__j].len }}); if (__old[__j]) {{ setenv(__k, __old[__j], 1); free(__old[__j]); }} else unsetenv(__k); free(__k); }} free(__old); for (uint64_t __j = 0; __j <= __n; __j++) free(__av[__j]); free(__av); {} __e ? ({}){{ .tag = 1, .u.err = {{ __e }} }} : ({}){{ .tag = 0, .u.ok = __r }}; }})", bind, if capture { 1 } else { 0 }, fill, cty(&rt), cty(&rt)), rt)
                }
                _ => return Ok(None),
            }));
        }
        let n = named(&t);
        let inner = match &t { Ty::Ref(i, _) => named(&self.resolve(i)), _ => String::new() };
        if (n == "FlScope" || inner == "FlScope") && m == "spawn" && args.len() == 1 {
            let sc = if n == "FlScope" { format!("(&{})", c) } else { c.to_string() };
            return Ok(Some(self.spawn_in(&args[0], Some(&sc), None)?));
        }
        Ok(Some(match (n.as_str(), m, args.len()) {
            ("FlInstant", "elapsed", 0) => (format!("(fl_now_us(1) - ({}).m_us)", c), Ty::Int("u64")),
            ("FlInstant", "duration_since" | "saturating_duration_since", 1) => {
                let (o, _) = self.expr_coerce(&args[0], &t)?;
                (format!("({{ uint64_t __a = ({}).m_us, __b = ({}).m_us; __a > __b ? __a - __b : 0; }})", c, o), Ty::Int("u64"))
            }
            ("FlSystemTime", "duration_since" | "elapsed", _) => {
                let o = if m == "elapsed" { "fl_now_us(0)".to_string() } else { format!("({}).m_us", self.expr_coerce(&args[0], &t)?.0) };
                let rt = Ty::Res(Box::new(Ty::Int("u64")), Box::new(Ty::Unit));
                self.use_ty(&rt);
                let (a, b) = if m == "elapsed" { (o, format!("({}).m_us", c)) } else { (format!("({}).m_us", c), o) };
                (format!("({{ uint64_t __a = {}, __b = {}; __a >= __b ? ({2}){{ .tag = 0, .u.ok = __a - __b }} : ({2}){{ .tag = 1 }}; }})", a, b, cty(&rt)), rt)
            }
            ("FlMetadata", "len", 0) => (format!("({}).m_len", c), Ty::Int("u64")),
            ("FlMetadata", "is_symlink", 0) => (format!("(({}).m_kind == 3)", c), Ty::Bool),
            // std::os::unix::fs::MetadataExt
            ("FlMetadata", "dev" | "ino" | "mode", 0) => (format!("({}).m_{}", c, m), if m == "mode" { Ty::Int("u32") } else { Ty::Int("u64") }),
            ("FlMetadata", "permissions", 0) => (format!("({}).m_mode", c), Ty::Int("u32")),
            ("FlMetadata", "file_type", 0) if self.g.funcs.contains_key("__fl_file_type") => {
                let tmp = self.fresh("mk");
                self.scopes.push(vec![("__fl_mk".into(), Ty::Int("u32"), tmp.clone())]);
                let r = self.call("__fl_file_type", &[], &[Expr::Var("__fl_mk".into())], None);
                self.scopes.pop();
                let (fc, ft) = r?;
                (format!("({{ uint32_t {} = ({}).m_kind; {}; }})", tmp, c, fc), ft)
            }
            ("FlMetadata", "is_dir", 0) => (format!("(({}).m_kind == 1)", c), Ty::Bool),
            ("FlMetadata", "is_file", 0) => (format!("(({}).m_kind == 2)", c), Ty::Bool),
            ("FlMetadata", "modified", 0) => {
                let st = Ty::Named("FlSystemTime".into());
                self.use_ty(&st);
                let rt = io(self, st.clone());
                (format!("(({}){{ .tag = 0, .u.ok = ({}){{ .m_us = ({}).m_mtime }} }})", cty(&rt), cty(&st), c), rt)
            }
            (_, "notify_one" | "notify_all", 0) if n == "FlCondvar" || inner == "FlCondvar" => {
                let p = if lv { format!("(&{})", c) } else { c.to_string() };
                let p = if matches!(t, Ty::Ref(..)) { c.to_string() } else { p };
                (format!("((void)__atomic_fetch_add(&({})->m_seq, 1, __ATOMIC_RELEASE))", p), Ty::Unit)
            }
            (_, "wait" | "wait_timeout", _) if (n == "FlCondvar" || inner == "FlCondvar") && !args.is_empty() => {
                let p = if matches!(t, Ty::Ref(..)) { c.to_string() } else { format!("(&{})", c) };
                let (gc, gt) = self.expr(&args[0], None)?;
                let el = match self.deep(&gt) { Ty::Ref(i, _) => *i, o => return Err(format!("Condvar::wait needs a MutexGuard, found {}", show(&o))) };
                let mt = Ty::App("Mutex".into(), vec![el.clone()]);
                self.use_ty(&mt);
                let gty = Ty::Ref(Box::new(el.clone()), true);
                // release the exclusive lock of the Mutex that holds the guarded value, wait, take it again
                let core = |cv: &str, extra: &str| format!("{0}* __cv = {1}; {2}* __gv = {3}; {4}* __mx = ({4}*)((char*)__gv - offsetof({4}, m_val)); uint32_t __s = __atomic_load_n(&__cv->m_seq, __ATOMIC_ACQUIRE); __atomic_store_n(&__mx->m_lk, 0, __ATOMIC_RELEASE); {5} while (__atomic_load_n(&__cv->m_seq, __ATOMIC_ACQUIRE) == __s{6}) {{ struct timespec __ts = {{ 0, 50000 }}; nanosleep(&__ts, 0); }} uint32_t __ex; do {{ __ex = 0; }} while (!__atomic_compare_exchange_n(&__mx->m_lk, &__ex, 0x80000000U, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED) && (sched_yield(), 1));", cty(&Ty::Named("FlCondvar".into())), cv, fty(&el), gc, cty(&mt), extra, if extra.is_empty() { "" } else { " && fl_now_us(1) < __dl" });
                if m == "wait" {
                    let rt = Ty::Res(Box::new(gty.clone()), Box::new(Ty::Unit));
                    self.use_ty(&rt);
                    (format!("({{ {} ({}){{ .tag = 0, .u.ok = __gv }}; }})", core(&p, ""), cty(&rt)), rt)
                } else {
                    let (dc, _) = self.expr_coerce(&args[1], &Ty::Int("u64"))?;
                    let wt = Ty::Named("FlWaitTimeout".into());
                    let tt = Ty::Tuple(vec![gty.clone(), wt.clone()]);
                    let rt = Ty::Res(Box::new(tt.clone()), Box::new(Ty::Unit));
                    self.use_ty(&wt);
                    self.use_ty(&tt);
                    self.use_ty(&rt);
                    (format!("({{ uint64_t __dl = fl_now_us(1) + (uint64_t)({}); {} ({}){{ .tag = 0, .u.ok = ({}){{ .m_0 = __gv, .m_1 = ({}){{ .m_to = fl_now_us(1) >= __dl }} }} }}; }})", dc, core(&p, " "), cty(&rt), cty(&tt), cty(&wt)), rt)
                }
            }
            (_, "stack_size" | "name", 1) if n == "FlThreadBuilder" || inner == "FlThreadBuilder" => {
                let t2 = Ty::Named("FlThreadBuilder".into());
                let b = if inner == "FlThreadBuilder" { format!("(*{})", c) } else { c.to_string() };
                if m == "stack_size" {
                    let (k, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                    (format!("({{ {} __tb = {}; __tb.m_stack = {}; __tb; }})", cty(&t2), b, k), t2)
                } else {
                    let _ = self.expr(&args[0], None)?;
                    (b, t2)
                }
            }
            (_, "timed_out", 0) if n == "FlWaitTimeout" || inner == "FlWaitTimeout" => (format!("(({}).m_to)", if inner == "FlWaitTimeout" { format!("*{}", c) } else { c.to_string() }), Ty::Bool),
            (_, "status", 0) if n == "FlBacktrace" || inner == "FlBacktrace" => ("((int32_t)1)".into(), Ty::Int("i32")),
            ("IoError", "raw_os_error", 0) => {
                let ot = Ty::Opt(Box::new(Ty::Int("i32")));
                self.use_ty(&ot);
                let otc = cty(&ot);
                (format!("({{ int32_t __k = ({}).m_code; __k > 0 ? {} : {}; }})", c, opt_some(&otc, "__k"), opt_none(&otc)), ot)
            }
            // the ErrorKind (as the small integers ErrorKind's variants are): stored for a custom error, from errno
            ("IoError", "kind", 0) => (format!("({{ int32_t __k = ({}).m_code; __k < 0 ? -__k : __k == ENOENT ? 1 : (__k == EACCES || __k == EPERM) ? 2 : __k == ECONNREFUSED ? 3 : __k == ECONNRESET ? 4 : __k == ECONNABORTED ? 5 : __k == ENOTCONN ? 6 : __k == EADDRINUSE ? 7 : __k == EADDRNOTAVAIL ? 8 : __k == EPIPE ? 9 : __k == EEXIST ? 10 : (__k == EAGAIN || __k == EWOULDBLOCK) ? 11 : __k == EINVAL ? 12 : __k == ETIMEDOUT ? 14 : __k == EINTR ? 16 : (__k == ENOSYS || __k == ENOTSUP) ? 17 : __k == ENOMEM ? 19 : 20; }})", c), Ty::Int("i32")),
            ("FlExitStatus", "success", 0) => (format!("(({}).m_code == 0)", c), Ty::Bool),
            ("FlExitStatus", "code", 0) => {
                let ot = Ty::Opt(Box::new(Ty::Int("i32")));
                self.use_ty(&ot);
                let otc = cty(&ot);
                (format!("({{ int32_t __k = ({}).m_code; __k >= 0 ? {} : {}; }})", c, opt_some(&otc, "__k"), opt_none(&otc)), ot)
            }
            _ => match (&t, m) {
                // Duration (microseconds)
                (Ty::Int("u64"), "as_secs_f64") => (format!("((double)({}) / 1e6)", c), Ty::Float("f64")),
                (Ty::Int("u64"), "as_secs_f32") => (format!("((float)({}) / 1e6f)", c), Ty::Float("f32")),
                (Ty::Int("u64"), "as_secs") => (format!("(({}) / 1000000ULL)", c), Ty::Int("u64")),
                (Ty::Int("u64"), "as_millis") => (format!("((fl_u128)(({}) / 1000ULL))", c), Ty::Int("u128")),
                (Ty::Int("u64"), "as_micros") => (format!("((fl_u128)({}))", c), Ty::Int("u128")),
                (Ty::Int("u64"), "as_nanos") => (format!("((fl_u128)({}) * 1000)", c), Ty::Int("u128")),
                (Ty::Int("u64"), "subsec_millis") => (format!("((uint32_t)((({}) % 1000000ULL) / 1000ULL))", c), Ty::Int("u32")),
                (Ty::Int("u64"), "subsec_micros") => (format!("((uint32_t)(({}) % 1000000ULL))", c), Ty::Int("u32")),
                (Ty::Int("u64"), "subsec_nanos") => (format!("((uint32_t)(({}) % 1000000ULL) * 1000U)", c), Ty::Int("u32")),
                _ => return Ok(None),
            },
        }))
    }

    // a string pattern argument: Ok(fl_str code) for a &str/String/char, Err(predicate) for a closure or
    // `char::is_*` path
    fn str_pattern(&mut self, e: &Expr) -> R<Result<String, Callable>> {
        let e = match e {
            Expr::Var(v) if v.starts_with("char::") && !self.g.funcs.contains_key(v) => {
                let ch = self.fresh("pc");
                Expr::Closure(vec![(Pat::Bind(ch.clone()), Some(Ty::Char))], Box::new(Expr::MCall(Box::new(Expr::Var(ch)), v[6..].to_string(), vec![], vec![])))
            }
            other => other.clone(),
        };
        if let Expr::Closure(..) = e {
            return Ok(Err(self.callable(&e)?));
        }
        let (a, at) = self.expr(&e, Some(&Ty::Str))?;
        let (a, at) = self.deref_code(&a, &at);
        match self.resolve(&at) {
            Ty::Char => Ok(Ok(format!("({{ static __thread char __cb[8]; int __cn = fl_utf8(__cb, {}); (fl_str){{ __cb, (uint64_t)__cn }}; }})", a))),
            Ty::Closure(_) | Ty::FnPtr(..) | Ty::FnBox(..) => {
                let tmp = self.fresh("pf");
                self.scopes.last_mut().unwrap().push((tmp.clone(), at.clone(), a));
                Ok(Err(self.callable(&Expr::Var(tmp))?))
            }
            _ => Ok(Ok(self.as_flstr(&a, &at)?)),
        }
    }

    // statements searching the fl_str variable `v` for a pattern: declare `{v}_i` (byte offset, -1 when absent)
    // and `{v}_l` (the match's length)
    fn pat_find(&mut self, v: &str, pat: &Result<String, Callable>, rev: bool) -> R<String> {
        Ok(match pat {
            Ok(p) => format!("fl_str {v}_p = {p}; int64_t {v}_i = {}({v}, {v}_p); uint64_t {v}_l = {v}_p.len; ", if rev { "fl_str_rfind" } else { "fl_str_find" }),
            Err(f) => {
                let ch = self.fresh("ch");
                let (test, _) = self.invoke(f, vec![(ch.clone(), Ty::Char)])?;
                format!("int64_t {v}_i = -1; uint64_t {v}_l = 0; for (const char* __q = {v}.p; __q < {v}.p + {v}.len; ) {{ const char* __st = __q; uint32_t {ch} = fl_utf8_next(&__q); if ({test}) {{ {v}_i = (int64_t)(__st - {v}.p); {v}_l = (uint64_t)(__q - __st); {} }} }} ", if rev { "" } else { "break;" })
            }
        })
    }

    fn str_pattern_lit(&mut self, e: &Expr) -> R<String> {
        match self.str_pattern(e)? {
            Ok(p) => Ok(p),
            Err(_) => Err("a closure pattern is not supported here yet".into()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn str_method(&mut self, c: &str, t: &Ty, lv: bool, m: &str, targs: &[Ty], args: &[Expr], expect: Option<&Ty>, recv: &Expr) -> R<(String, Ty)> {
        let is_string = *t == Ty::String;
        let s = if is_string { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c) } else { c.to_string() };
        let nargs = args.len();
        Ok(match (m, nargs) {
            ("len" | "count_bytes", 0) => (format!("({}).len", c), Ty::Int("usize")),
            ("is_empty", 0) => (format!("(({}).len == 0)", c), Ty::Bool),
            ("as_str" | "as_ref" | "trim_matches_none" | "to_string_lossy" | "deref" | "borrow", 0) => (s, Ty::Str),
            // `&str: Clone` copies the reference
            ("clone", 0) if !is_string => (s, Ty::Str),
            ("as_ptr", 0) => (format!("((uint8_t*)(({}).p))", c), Ty::Ptr(Box::new(Ty::Int("u8")), false)),
            // Path/OsStr::to_str gives an Option, CStr::to_str a Result (both are str here): a wanted Result decides
            ("to_str", 0) if !matches!(expect.map(|e| self.resolve(e)), Some(Ty::Res(..))) => {
                let rt = Ty::Opt(Box::new(Ty::Str));
                self.use_ty(&rt);
                (opt_some(&cty(&rt), &s), rt)
            }
            ("to_str", 0) => {
                let rt = Ty::Res(Box::new(Ty::Str), Box::new(Ty::Unit));
                self.use_ty(&rt);
                (format!("(({}){{ .tag = 0, .u.ok = {} }})", cty(&rt), s), rt)
            }
            ("starts_with" | "ends_with" | "contains" | "find" | "rfind" | "strip_prefix" | "strip_suffix", 1) => {
                let pat = self.str_pattern(&args[0])?;
                let v = self.fresh("sp");
                let mut code = format!("({{ fl_str {v} = {s}; ");
                match (&pat, m) {
                    (Ok(p), "starts_with" | "strip_prefix") => code.push_str(&format!("fl_str {v}_p = {p}; int {v}_ok = fl_str_starts_with({v}, {v}_p); uint64_t {v}_l = {v}_p.len; ")),
                    (Ok(p), "ends_with" | "strip_suffix") => code.push_str(&format!("fl_str {v}_p = {p}; int {v}_ok = fl_str_ends_with({v}, {v}_p); uint64_t {v}_l = {v}_p.len; ")),
                    (Err(f), "starts_with" | "strip_prefix") => {
                        let ch = self.fresh("ch");
                        let (test, _) = self.invoke(f, vec![(ch.clone(), Ty::Char)])?;
                        code.push_str(&format!("int {v}_ok = 0; uint64_t {v}_l = 0; if ({v}.len) {{ const char* __q = {v}.p; uint32_t {ch} = fl_utf8_next(&__q); {v}_l = (uint64_t)(__q - {v}.p); {v}_ok = ({test}); }} "));
                    }
                    (Err(f), "ends_with" | "strip_suffix") => {
                        let ch = self.fresh("ch");
                        let (test, _) = self.invoke(f, vec![(ch.clone(), Ty::Char)])?;
                        code.push_str(&format!("int {v}_ok = 0; uint64_t {v}_l = 0; if ({v}.len) {{ uint64_t __j = {v}.len - 1; while (__j > 0 && ({v}.p[__j] & 0xC0) == 0x80) __j--; const char* __q = {v}.p + __j; uint32_t {ch} = fl_utf8_next(&__q); {v}_l = {v}.len - __j; {v}_ok = ({test}); }} "));
                    }
                    _ => code.push_str(&self.pat_find(&v, &pat, m == "rfind")?),
                }
                let (tail, rt) = match m {
                    "starts_with" | "ends_with" => (format!("({v}_ok != 0)"), Ty::Bool),
                    "contains" => (format!("({v}_i >= 0)"), Ty::Bool),
                    "find" | "rfind" => {
                        let rt = Ty::Opt(Box::new(Ty::Int("usize")));
                        self.use_ty(&rt);
                        let rtc = cty(&rt);
                        (format!("({v}_i >= 0 ? {} : {})", opt_some(&rtc, &format!("(uint64_t){v}_i")), opt_none(&rtc)), rt)
                    }
                    _ => {
                        let rt = Ty::Opt(Box::new(Ty::Str));
                        self.use_ty(&rt);
                        let rtc = cty(&rt);
                        let piece = if m == "strip_prefix" { format!("((fl_str){{ {v}.p + {v}_l, {v}.len - {v}_l }})") } else { format!("((fl_str){{ {v}.p, {v}.len - {v}_l }})") };
                        (format!("({v}_ok ? {} : {})", opt_some(&rtc, &piece), opt_none(&rtc)), rt)
                    }
                };
                code.push_str(&format!("{}; }})", tail));
                (code, rt)
            }
            ("replacen", 3) => {
                let p = self.str_pattern_lit(&args[0])?;
                let b = self.flstr_arg(Some(&args[1]))?;
                let (n, _) = self.expr_coerce(&args[2], &Ty::Int("usize"))?;
                (format!("fl_str_replacen({}, {}, {}, {})", s, p, b, n), Ty::String)
            }
            ("trim", 0) => (format!("fl_trim({}, 1, 1)", s), Ty::Str),
            ("trim_start", 0) => (format!("fl_trim({}, 1, 0)", s), Ty::Str),
            ("trim_end", 0) => (format!("fl_trim({}, 0, 1)", s), Ty::Str),
            ("to_uppercase", 0) => (format!("fl_str_map({}, 1)", s), Ty::String),
            ("to_lowercase", 0) => (format!("fl_str_map({}, 0)", s), Ty::String),
            ("to_ascii_uppercase", 0) => (format!("fl_str_map_ascii({}, 1)", s), Ty::String),
            ("to_ascii_lowercase", 0) => (format!("fl_str_map_ascii({}, 0)", s), Ty::String),
            ("replace", 2) if matches!(&args[0], Expr::Closure(..)) || matches!(&args[0], Expr::Var(v) if v.starts_with("char::")) => {
                let Err(f) = self.str_pattern(&args[0])? else { unreachable!() };
                let b = self.flstr_arg(Some(&args[1]))?;
                let ch = self.fresh("ch");
                let (test, _) = self.invoke(&f, vec![(ch.clone(), Ty::Char)])?;
                (format!("({{ fl_str __s = {}; fl_str __b = {}; fl_string __r = fl_str_from(\"\", 0); for (const char* __q = __s.p; __q < __s.p + __s.len; ) {{ const char* __at = __q; uint32_t {ch} = fl_utf8_next(&__q); if ({test}) fl_str_push_str(&__r, __b.p, __b.len); else fl_str_push_str(&__r, __at, (uint64_t)(__q - __at)); }} __r; }})", s, b), Ty::String)
            }
            ("replace", 2) => {
                let a = self.str_pattern_lit(&args[0])?;
                let b = self.flstr_arg(Some(&args[1]))?;
                (format!("fl_str_replace({}, {}, {})", s, a, b), Ty::String)
            }
            ("repeat", 1) => {
                let (n, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (format!("fl_str_repeat({}, {})", s, n), Ty::String)
            }
            ("escape_unicode" | "escape_default" | "escape_debug", 0) => {
                let k = match m { "escape_unicode" => 0, "escape_default" => 1, _ => 3 };
                (format!("fl_str_escape({}, {})", s, k), Ty::String)
            }
            ("eq_ignore_ascii_case", 1) => {
                let p = self.flstr_arg(Some(&args[0]))?;
                (format!("(fl_str_eq_ascii_ci({}, {}) != 0)", s, p), Ty::Bool)
            }
            ("as_bytes", 0) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                self.use_ty(&st);
                (format!("({{ fl_str __s = {}; ({}){{ (uint8_t*)__s.p, __s.len }}; }})", s, cty(&st)), st)
            }
            ("parse", 0) => {
                let target = targs.first().cloned().or_else(|| match expect.map(|e| self.resolve(e)) {
                    Some(Ty::Res(o, _)) => Some(*o),
                    _ => None,
                });
                return self.parse_call(recv, target);
            }
            ("reserve" | "reserve_exact" | "shrink_to_fit" | "shrink_to", _) if is_string && args.len() <= 1 => {
                for a in args { let _ = self.expr(a, None)?; }
                ("((void)0)".into(), Ty::Unit)
            }
            ("into_bytes", 0) if is_string => {
                let vt = Ty::Vec(Box::new(Ty::Int("u8")));
                self.use_ty(&vt);
                (format!("({{ fl_string __s = {}; ({}){{ (uint8_t*)__s.p, __s.len, __s.cap }}; }})", c, cty(&vt)), vt)
            }
            ("split_at" | "split_at_checked", 1) => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let tt = Ty::Tuple(vec![Ty::Str, Ty::Str]);
                self.use_ty(&tt);
                let pair = format!("(({}){{ .m_0 = (fl_str){{ __s.p, __i }}, .m_1 = (fl_str){{ __s.p + __i, __s.len - __i }} }})", cty(&tt));
                if m == "split_at" {
                    (format!("({{ fl_str __s = {}; uint64_t __i = {}; if (__i > __s.len || (__i < __s.len && (__s.p[__i] & 0xC0) == 0x80)) fl_panic(\"byte index is not a char boundary\"); {}; }})", s, i, pair), tt)
                } else {
                    let ot = Ty::Opt(Box::new(tt.clone()));
                    self.use_ty(&ot);
                    (format!("({{ fl_str __s = {}; uint64_t __i = {}; (__i > __s.len || (__i < __s.len && (__s.p[__i] & 0xC0) == 0x80)) ? {} : {}; }})", s, i, opt_none(&cty(&ot)), opt_some(&cty(&ot), &pair)), ot)
                }
            }
            ("metadata" | "symlink_metadata", 0) => return self.call(if m == "metadata" { "fs::metadata" } else { "fs::symlink_metadata" }, &[], &[recv.clone()], None).map(|r| r),
            ("push_str", 1) if is_string => {
                if !lv {
                    return Err("push_str needs a mutable String place".into());
                }
                let p = self.flstr_arg(Some(&args[0]))?;
                (format!("({{ fl_str __t = {}; fl_str_push_str(&{}, __t.p, __t.len); }})", p, c), Ty::Unit)
            }
            ("push", 1) if is_string => {
                let (ch, _) = self.expr_coerce(&args[0], &Ty::Char)?;
                (format!("fl_str_push(&{}, {})", c, ch), Ty::Unit)
            }
            ("pop", 0) if is_string => {
                let rt = Ty::Opt(Box::new(Ty::Char));
                self.use_ty(&rt);
                (format!("({{ fl_string* __s = &{}; uint64_t __i = __s->len; while (__i > 0 && (__s->p[__i - 1] & 0xC0) == 0x80) __i--; if (__i > 0) __i--; const char* __q = __s->p + __i; uint32_t __c = __s->len ? fl_utf8_next(&__q) : 0; bool __some = __s->len > 0; if (__some) {{ __s->len = __i; __s->p[__i] = 0; }} OO_{}((__some), (__c)); }})", c, cty(&rt)), rt)
            }
            ("clear", 0) if is_string => (format!("({{ fl_string* __s = &{}; __s->len = 0; if (__s->cap) __s->p[0] = 0; }})", c), Ty::Unit),
            ("truncate", 1) if is_string => {
                let (n, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (format!("({{ fl_string* __s = &{}; uint64_t __n = {}; if (__n < __s->len) {{ __s->len = __n; __s->p[__n] = 0; }} }})", c, n), Ty::Unit)
            }
            ("insert", 2) if is_string => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let (ch, _) = self.expr_coerce(&args[1], &Ty::Char)?;
                (format!("({{ fl_string* __s = &{}; uint64_t __i = {}; char __b[8]; int __k = fl_utf8(__b, {}); fl_str_reserve(__s, __k); memmove(__s->p + __i + __k, __s->p + __i, __s->len - __i + 1); memcpy(__s->p + __i, __b, __k); __s->len += __k; }})", c, i, ch), Ty::Unit)
            }
            ("capacity", 0) if is_string => (format!("({}).cap", c), Ty::Int("usize")),
            ("into_boxed_str" | "into_string", 0) if is_string => (c.to_string(), Ty::String),
            ("floor_char_boundary" | "ceil_char_boundary", 1) => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let step = if m == "floor_char_boundary" { "__i--" } else { "__i++" };
                (format!("({{ fl_str __s = {}; uint64_t __i = {}; if (__i >= __s.len) __i = __s.len; else while (__i > 0 && __i < __s.len && (__s.p[__i] & 0xC0) == 0x80) {}; __i; }})", s, i, step), Ty::Int("usize"))
            }
            // ---- std::path (Path is str, PathBuf is String)
            ("to_path_buf" | "into_os_string", 0) => (format!("({{ fl_str __s = {}; fl_str_from(__s.p, __s.len); }})", s), Ty::String),
            ("display" | "as_path" | "as_os_str", 0) => (s, Ty::Str),
            ("is_absolute" | "has_root", 0) => (format!("({{ fl_str __s = {}; __s.len && __s.p[0] == '/'; }})", s), Ty::Bool),
            ("is_relative", 0) => (format!("({{ fl_str __s = {}; !(__s.len && __s.p[0] == '/'); }})", s), Ty::Bool),
            ("exists" | "is_dir" | "is_file", 0) => (format!("(fl_path_stat({}, {}) != 0)", s, match m { "exists" => 0, "is_dir" => 1, _ => 2 }), Ty::Bool),
            ("parent" | "file_name" | "file_stem" | "extension", 0) => {
                let rt = Ty::Opt(Box::new(Ty::Str));
                self.use_ty(&rt);
                let rtc = cty(&rt);
                let call = match m {
                    "parent" => "fl_path_parent(__s, &__o)".to_string(),
                    "file_name" => "fl_path_file_name(__s, &__o)".to_string(),
                    _ => format!("fl_path_stem_ext(__s, &__o, {})", if m == "extension" { 1 } else { 0 }),
                };
                (format!("({{ fl_str __s = {}; fl_str __o; {} ? {} : {}; }})", s, call, opt_some(&rtc, "__o"), opt_none(&rtc)), rt)
            }
            // Path::ancestors: the path, its parent, its parent's parent, ... (an iterator object of &Path)
            ("ancestors", 0) => {
                let vt = Ty::Vec(Box::new(Ty::Str));
                let it = Ty::App("FlIter".into(), vec![Ty::Str]);
                self.use_ty(&vt);
                self.use_ty(&it);
                (format!("({{ fl_str __s = {}; {} __v = {{ 0 }}; for (;;) {{ __v.p = fl_grow(__v.p, &__v.cap, __v.len + 1, sizeof *__v.p); __v.p[__v.len++] = __s; fl_str __o; if (!fl_path_parent(__s, &__o)) break; __s = __o; }} ({}){{ .m_v = __v, .m_lo = 0, .m_hi = __v.len }}; }})", s, cty(&vt), cty(&it)), it)
            }
            ("join", 1) => {
                let b = self.flstr_arg(Some(&args[0]))?;
                (format!("fl_path_join({}, {})", s, b), Ty::String)
            }
            ("with_extension", 1) => {
                let b = self.flstr_arg(Some(&args[0]))?;
                (format!("fl_path_with_ext({}, {})", s, b), Ty::String)
            }
            ("split_once" | "rsplit_once", 1) => {
                let p = self.str_pattern_lit(&args[0])?;
                let pt = Ty::Tuple(vec![Ty::Str, Ty::Str]);
                let rt = Ty::Opt(Box::new(pt.clone()));
                self.use_ty(&pt);
                self.use_ty(&rt);
                let f = if m == "split_once" { "fl_str_find" } else { "fl_str_rfind" };
                let (ptc, rtc) = (cty(&pt), cty(&rt));
                let some = opt_some(&rtc, &format!("(({}){{ .m_0 = (fl_str){{ __s.p, (uint64_t)__i }}, .m_1 = (fl_str){{ __s.p + __i + __p.len, __s.len - (uint64_t)__i - __p.len }} }})", ptc));
                (format!("({{ fl_str __s = {}; fl_str __p = {}; int64_t __i = {}(__s, __p); __i >= 0 ? {} : {}; }})", s, p, f, some, opt_none(&rtc)), rt)
            }
            ("trim_start_matches" | "trim_end_matches" | "trim_matches" | "trim_left_matches" | "trim_right_matches", 1) => {
                let left = matches!(m, "trim_start_matches" | "trim_matches" | "trim_left_matches");
                let right = matches!(m, "trim_end_matches" | "trim_matches" | "trim_right_matches");
                let sv = self.fresh("ts");
                let mut code = format!("({{ fl_str {} = {}; ", sv, s);
                match self.str_pattern(&args[0])? {
                    Ok(p) => {
                        code.push_str(&format!("fl_str {sv}_p = {p}; "));
                        if left {
                            code.push_str(&format!("while ({sv}_p.len && fl_str_starts_with({sv}, {sv}_p)) {{ {sv}.p += {sv}_p.len; {sv}.len -= {sv}_p.len; }} "));
                        }
                        if right {
                            code.push_str(&format!("while ({sv}_p.len && fl_str_ends_with({sv}, {sv}_p)) {sv}.len -= {sv}_p.len; "));
                        }
                    }
                    Err(f) => {
                        let ch = self.fresh("ch");
                        let (test, _) = self.invoke(&f, vec![(ch.clone(), Ty::Char)])?;
                        if left {
                            code.push_str(&format!("while ({sv}.len) {{ const char* __q = {sv}.p; uint32_t {ch} = fl_utf8_next(&__q); if (!({test})) break; {sv}.len -= (uint64_t)(__q - {sv}.p); {sv}.p = __q; }} "));
                        }
                        if right {
                            code.push_str(&format!("while ({sv}.len) {{ uint64_t __j = {sv}.len - 1; while (__j > 0 && ({sv}.p[__j] & 0xC0) == 0x80) __j--; const char* __q = {sv}.p + __j; uint32_t {ch} = fl_utf8_next(&__q); if (!({test})) break; {sv}.len = __j; }} "));
                        }
                    }
                }
                code.push_str(&format!("{}; }})", sv));
                (code, Ty::Str)
            }
            ("get", 1) => {
                // s.get(a..b): the slice when both ends are in bounds and on character boundaries
                let Expr::Range(lo, hi, incl) = &args[0] else { return Err("str::get needs a range".into()) };
                let open = |e: &Expr| matches!(e, Expr::Var(v) if v == "..");
                let lo_c = if open(lo) { "0".to_string() } else { self.expr_coerce(lo, &Ty::Int("usize"))?.0 };
                let hi_c = if open(hi) { "__s.len".to_string() } else { format!("({}){}", self.expr_coerce(hi, &Ty::Int("usize"))?.0, if *incl { " + 1" } else { "" }) };
                let rt = Ty::Opt(Box::new(Ty::Str));
                self.use_ty(&rt);
                let rtc = cty(&rt);
                let bnd = |v: &str| format!("({v} == __s.len || ({v} < __s.len && (__s.p[{v}] & 0xC0) != 0x80))");
                (format!("({{ fl_str __s = {}; uint64_t __a = {}; uint64_t __b = {}; (__a <= __b && __b <= __s.len && {} && {}) ? {} : {}; }})", s, lo_c, hi_c, bnd("__a"), bnd("__b"), opt_some(&rtc, "((fl_str){ __s.p + __a, __b - __a })"), opt_none(&rtc)), rt)
            }
            _ => return Err(format!("no method `{}` with {} argument(s) on {} (not supported yet)", m, nargs, show(t))),
        })
    }

    // Vec<T>, [T; N], &[T], &mut [T]: view as (pointer, length) and dispatch
    fn seq_method(&mut self, c: &str, t: &Ty, lv: bool, m: &str, args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let t = self.resolve(t);
        let (el, is_vec, n_const, mutable) = match &t {
            Ty::Vec(e) => ((**e).clone(), true, None, true),
            Ty::Array(e, n) => ((**e).clone(), false, Some(*n), true),
            Ty::Ref(s, mu) if matches!(**s, Ty::Slice(_)) => {
                let Ty::Slice(e) = &**s else { unreachable!() };
                ((**e).clone(), false, None, *mu)
            }
            _ => return Err(format!("no method `{}` on {}", m, show(&self.deep(&t)))),
        };
        let el = self.resolve(&el);
        let nargs = args.len();
        // VecDeque / LinkedList names for Vec operations
        if is_vec {
            let alias = match m {
                "push_back" => Some(("push", args.to_vec())),
                "push_front" => Some(("insert", std::iter::once(Expr::Int("0".into())).chain(args.iter().cloned()).collect())),
                "pop_back" => Some(("pop", vec![])),
                "front" => Some(("first", vec![])),
                "back" => Some(("last", vec![])),
                "front_mut" => Some(("first_mut", vec![])),
                "back_mut" => Some(("last_mut", vec![])),
                "make_contiguous" | "as_mut_slices" => None,
                _ => None,
            };
            if let Some((m2, a2)) = alias {
                if (m == "push_back" || m == "push_front") && nargs != 1 {
                    return Err(format!(".{}() takes one argument", m));
                }
                return self.seq_method(c, &t, lv, m2, &a2, expect);
            }
        }
        if is_vec && lv && matches!(el, Ty::Int("u8")) && matches!((m, args.len()), ("write" | "write_all", 1) | ("flush", 0)) {
            // io::Write for Vec<u8>: append the bytes
            let ok = if m == "write" { Ty::Int("usize") } else { Ty::Unit };
            let rt = Ty::Res(Box::new(ok), Box::new(Ty::Named("IoError".into())));
            self.use_ty(&rt);
            if m == "flush" {
                return Ok((format!("(({}){{ .tag = 0 }})", cty(&rt)), rt));
            }
            let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
            self.use_ty(&st);
            let (b, _) = self.expr_coerce(&args[0], &st)?;
            let val = if m == "write" { ".u.ok = __b.len" } else { ".tag = 0" };
            return Ok((format!("({{ {0}* __v = &{1}; {2} __b = {3}; __v->p = fl_grow(__v->p, &__v->cap, __v->len + __b.len, 1); memcpy(__v->p + __v->len, __b.p, __b.len); __v->len += __b.len; ({4}){{ {5} }}; }})", cty(&t), c, cty(&st), b, cty(&rt), val), rt));
        }
        if is_vec && args.is_empty() && matches!(m, "into_boxed_slice" | "into_vec") {
            return Ok((c.to_string(), t)); // Box<[T]> is represented as Vec<T>
        }
        // pointer and length expressions over a stable base
        let base = self.fresh("sq");
        let (bind, p, len) = match &t {
            Ty::Vec(_) => {
                if lv {
                    (format!("{}* {} = &{};", cty(&t), base, c), format!("{}->p", base), format!("{}->len", base))
                } else {
                    (format!("{0} {1}__v = {2}; {0}* {1} = &{1}__v;", cty(&t), base, c), format!("{}->p", base), format!("{}->len", base))
                }
            }
            Ty::Array(_, n) => {
                if lv || (c.starts_with("(*") && c.ends_with(')')) {
                    (format!("{}* {} = &{};", cty(&t), base, c), format!("{}->a", base), n.to_string())
                } else {
                    (format!("{0} {1}__v = {2}; {0}* {1} = &{1}__v;", cty(&t), base, c), format!("{}->a", base), n.to_string())
                }
            }
            _ => (format!("{} {} = {};", cty(&t), base, c), format!("{}.p", base), format!("{}.len", base)),
        };
        let wrap = |body: String| format!("({{ {} {} }})", bind, body);
        let opt = |x: &mut Self, it: Ty| -> Ty {
            let ot = Ty::Opt(Box::new(it));
            x.use_ty(&ot);
            ot
        };
        let need_mut = |what: &str| -> R<()> {
            if !mutable {
                return Err(format!(".{}() needs a mutable slice or Vec", what));
            }
            Ok(())
        };
        let _ = n_const;
        Ok(match (m, nargs) {
            ("len", 0) => (wrap(format!("(uint64_t)({});", len)), Ty::Int("usize")),
            ("is_empty", 0) => (wrap(format!("({} == 0);", len)), Ty::Bool),
            ("capacity", 0) if is_vec => (wrap(format!("{}->cap;", base)), Ty::Int("usize")),
            ("push", 1) if is_vec => {
                if !lv {
                    return Err("push needs a mutable Vec place".into());
                }
                let (x, _) = self.expr_coerce(&args[0], &el)?;
                let el = self.resolve(&el);
                let x = self.slot(x, &el);
                (format!("({{ {0} __x = {1}; {2} {3}->p = fl_grow({3}->p, &{3}->cap, {3}->len + 1, sizeof *{3}->p); {3}->p[{3}->len++] = __x; }})", fty(&el), x, bind, base), Ty::Unit)
            }
            ("send", 1) if is_vec => {
                let (x, _) = self.expr_coerce(&args[0], &el)?;
                let x = self.slot(x, &el);
                let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Unit));
                self.use_ty(&rt);
                (format!("({{ {0} __x = {1}; {2} fl_chan_acquire(); {3}->p = fl_grow({3}->p, &{3}->cap, {3}->len + 1, sizeof *{3}->p); {3}->p[{3}->len++] = __x; fl_chan_release(); ({4}){{ .tag = 0 }}; }})", fty(&el), x, bind, base, cty(&rt)), rt)
            }
            ("recv" | "try_recv", 0) if is_vec => {
                let rt = Ty::Res(Box::new(el.clone()), Box::new(Ty::Unit));
                self.use_ty(&rt);
                // recv waits for a message, or fails once no spawned thread is left to send one
                let wait = m == "recv";
                (wrap(format!("{0} __r = {{ 0 }}; for (;;) {{ int __idle = __atomic_load_n(&fl_threads_running, __ATOMIC_SEQ_CST) == 0; fl_chan_acquire(); if ({1}->len) {{ __r.u.ok = {1}->p[0]; memmove({1}->p, {1}->p + 1, ({1}->len - 1) * sizeof *{1}->p); {1}->len--; fl_chan_release(); break; }} fl_chan_release(); if (!{2} || __idle) {{ __r.tag = 1; break; }} sched_yield(); }} __r;", cty(&rt), base, wait as u8)), rt)
            }
            ("pop_front", 0) if is_vec => {
                let ot = opt(self, el.clone());
                (wrap(format!("{0}->len ? ({{ {2} __x = {0}->p[0]; memmove({0}->p, {0}->p + 1, ({0}->len - 1) * sizeof *{0}->p); {0}->len--; OJ_{1}((__x)); }}) : ON_{1};", base, cty(&ot), fty(&el))), ot)
            }
            ("pop", 0) if is_vec => {
                let ot = opt(self, el.clone());
                (wrap(format!("{0}->len ? OJ_{1}(({0}->p[--{0}->len])) : ON_{1};", base, cty(&ot))), ot)
            }
            ("first" | "last" | "first_mut" | "last_mut", 0) => {
                let ot = opt(self, Ty::Ref(Box::new(el.clone()), m.ends_with("_mut")));
                let idx = if m.starts_with("first") { "0".to_string() } else { format!("{} - 1", len) };
                (wrap(format!("{0} ? OJ_{1}((&{2}[{3}])) : ON_{1};", len, cty(&ot), p, idx)), ot)
            }
            ("get" | "get_mut", 1) if matches!(&args[0], Expr::Range(..)) => {
                // `v.get(a..b)`: the subslice when the range is in bounds
                let Expr::Range(lo, hi, incl) = &args[0] else { unreachable!() };
                let open = |x: &Expr| matches!(x, Expr::Var(v) if v == "..");
                let lc = if open(lo) { "0".to_string() } else { self.expr_coerce(lo, &Ty::Int("usize"))?.0 };
                let hc = if open(hi) { format!("({})", len) } else { format!("(({}){})", self.expr_coerce(hi, &Ty::Int("usize"))?.0, if *incl { " + 1" } else { "" }) };
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), m == "get_mut");
                self.use_ty(&st);
                let ot = opt(self, st.clone());
                (wrap(format!("uint64_t __lo = {}, __hi = {}; __lo <= __hi && __hi <= {} ? OJ_{}((({}){{ &{}[__lo], __hi - __lo }})) : ON_{};", lc, hc, len, cty(&ot), cty(&st), p, cty(&ot))), ot)
            }
            ("get" | "get_mut", 1) => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let ot = opt(self, Ty::Ref(Box::new(el.clone()), m == "get_mut"));
                (wrap(format!("uint64_t __i = {}; __i < {} ? OJ_{}((&{}[__i])) : ON_{};", i, len, cty(&ot), p, cty(&ot))), ot)
            }
            ("insert", 2) if is_vec => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let (x, _) = self.expr_coerce(&args[1], &el)?;
                let x = self.slot(x, &el);
                (wrap(format!("uint64_t __i = {1}; {2} __x = {3}; if (__i > {0}->len) fl_panic(\"insertion index is out of bounds\"); {0}->p = fl_grow({0}->p, &{0}->cap, {0}->len + 1, sizeof *{0}->p); memmove({0}->p + __i + 1, {0}->p + __i, ({0}->len - __i) * sizeof *{0}->p); {0}->p[__i] = __x; {0}->len++;", base, i, fty(&el), x)), Ty::Unit)
            }
            ("remove", 1) if is_vec => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (wrap(format!("uint64_t __i = fl_idx({1}, {0}->len); {2} __x = {0}->p[__i]; memmove({0}->p + __i, {0}->p + __i + 1, ({0}->len - __i - 1) * sizeof *{0}->p); {0}->len--; __x;", base, i, fty(&el))), el.clone())
            }
            ("swap_remove", 1) if is_vec => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (wrap(format!("uint64_t __i = fl_idx({1}, {0}->len); {2} __x = {0}->p[__i]; {0}->p[__i] = {0}->p[--{0}->len]; __x;", base, i, fty(&el))), el.clone())
            }
            ("swap", 2) => {
                need_mut("swap")?;
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let (j, _) = self.expr_coerce(&args[1], &Ty::Int("usize"))?;
                (wrap(format!("uint64_t __i = fl_idx({1}, {3}), __j = fl_idx({2}, {3}); {4} __t = {0}[__i]; {0}[__i] = {0}[__j]; {0}[__j] = __t;", p, i, j, len, fty(&el))), Ty::Unit)
            }
            ("drain" | "__drain_vec", 1) | ("splice", 2) if is_vec => {
                // the removed range comes back as a Vec (drained eagerly); splice puts the new items in its place
                let (lo, hi) = match &args[0] {
                    Expr::Range(lo, hi, incl) => {
                        let open = |e: &Expr| matches!(e, Expr::Var(v) if v == "..");
                        let lo_c = if open(lo) { "0".to_string() } else { self.expr_coerce(lo, &Ty::Int("usize"))?.0 };
                        let hi_c = if open(hi) { format!("{}->len", base) } else { format!("(({}){})", self.expr_coerce(hi, &Ty::Int("usize"))?.0, if *incl { " + 1" } else { "" }) };
                        (lo_c, hi_c)
                    }
                    other => return Err(format!(".{}() needs a range, found {:?}", m, other)),
                };
                let vt = Ty::Vec(Box::new(el.clone()));
                self.use_ty(&vt);
                let vtc = cty(&vt);
                let (ins, insn) = if m == "splice" {
                    let items = if is_chain(&args[1]) { args[1].clone() } else { Expr::MCall(Box::new(args[1].clone()), "into_iter".into(), vec![], vec![]) };
                    let src = Expr::MCall(Box::new(items), "collect".into(), vec![vt.clone()], vec![]);
                    let (ic, _) = self.expr_coerce(&src, &vt)?;
                    (format!("{} __in = {}; ", vtc, ic), "__in.len")
                } else {
                    (String::new(), "0")
                };
                (wrap(format!("uint64_t __a = {lo}, __b = {hi}; if (__a > __b || __b > {base}->len) fl_panic(\"range out of bounds\"); {ins}uint64_t __n = __b - __a; {vtc} __r = {{ 0 }}; __r.p = malloc((__n ? __n : 1) * sizeof *__r.p); __r.len = __r.cap = __n; memcpy(__r.p, {base}->p + __a, __n * sizeof *__r.p); uint64_t __k = {insn}; {base}->p = fl_grow({base}->p, &{base}->cap, {base}->len - __n + __k, sizeof *{base}->p); memmove({base}->p + __a + __k, {base}->p + __b, ({base}->len - __b) * sizeof *{base}->p); {} {base}->len = {base}->len - __n + __k; __r;", if m == "splice" { format!("memcpy({base}->p + __a, __in.p, __k * sizeof *__in.p);") } else { String::new() })), vt)
            }
            ("try_into", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Res(ref o, _)) if matches!(self.resolve(o), Ty::Array(..))) => {
                // a slice into an array of the wanted length: Err when the lengths differ
                let Some(Ty::Res(o, e)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                let at = self.resolve(&o);
                let Ty::Array(ae, n) = at.clone() else { unreachable!() };
                self.unify(&ae, &el, "try_into")?;
                let rt = Ty::Res(Box::new(at.clone()), e.clone());
                self.use_ty(&rt);
                self.use_ty(&at);
                (wrap(format!("{0} __r; if ({1} == {2}) {{ __r.tag = 0; memcpy(__r.u.ok.a, {3}, {2} * sizeof *{3}); }} else {{ memset(&__r, 0, sizeof __r); __r.tag = 1; }} __r;", cty(&rt), len, n, p)), rt)
            }
            ("chunks_exact", 1) if self.g.structs.contains_key("FlChunksExact") => {
                // the iterator object from the prelude, over this slice
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), false);
                self.use_ty(&st);
                let tmp = self.fresh("ce");
                let nm = format!("__ce{}", self.n);
                self.scopes.push(vec![(nm.clone(), st.clone(), tmp.clone())]);
                let r = self.expr(&Expr::StructLit("FlChunksExact".into(), vec![("v".into(), Expr::Var(nm)), ("n".into(), args[0].clone())]), None);
                self.scopes.pop();
                let (sc, stt) = r?;
                (wrap(format!("{} {} = ({}){{ {}, {} }}; {};", cty(&st), tmp, cty(&st), p, len, sc)), stt)
            }
            ("split_off", 1) if is_vec => {
                let (at, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let vt = Ty::Vec(Box::new(el.clone()));
                self.use_ty(&vt);
                (wrap(format!("uint64_t __a = {at}; if (__a > {base}->len) fl_panic(\"`at` split index out of bounds\"); uint64_t __n = {base}->len - __a; {} __r = {{ 0 }}; __r.p = malloc((__n ? __n : 1) * sizeof *__r.p); __r.len = __r.cap = __n; memcpy(__r.p, {base}->p + __a, __n * sizeof *__r.p); {base}->len = __a; __r;", cty(&vt))), vt)
            }
            ("clear", 0) if is_vec => (wrap(format!("{}->len = 0;", base)), Ty::Unit),
            ("truncate", 1) if is_vec => {
                let (n, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                (wrap(format!("uint64_t __n = {}; if (__n < {1}->len) {1}->len = __n;", n, base)), Ty::Unit)
            }
            ("contains", 1) => {
                let want = Ty::Ref(Box::new(el.clone()), false);
                let (x, _) = self.expr_coerce(&args[0], &want)?;
                let eq = self.eq_code(&format!("{}[__k]", p), "(*__x)", &el)?;
                (wrap(format!("{}* __x = {}; bool __f = 0; for (uint64_t __k = 0; __k < {} && !__f; __k++) __f = {}; __f;", fty(&el), x, len, eq)), Ty::Bool)
            }
            ("reverse", 0) => {
                need_mut("reverse")?;
                (wrap(format!("for (uint64_t __i = 0, __j = {1}; __i + 1 < __j; __i++, __j--) {{ {2} __t = {0}[__i]; {0}[__i] = {0}[__j - 1]; {0}[__j - 1] = __t; }}", p, len, fty(&el))), Ty::Unit)
            }
            ("fill", 1) => {
                need_mut("fill")?;
                let (x, _) = self.expr_coerce(&args[0], &el)?;
                let x = self.slot(x, &el);
                (wrap(format!("{} __x = {}; for (uint64_t __k = 0; __k < {}; __k++) {}[__k] = __x;", fty(&el), self.slot(x, &el), len, p)), Ty::Unit)
            }
            ("sort" | "sort_unstable", 0) => {
                need_mut("sort")?;
                let less = self.cmp_code("(*__a)", "(*__b)", &el)?;
                (wrap(self.merge_sort(&p, &len, &el, &format!("({}) < 0", less))), Ty::Unit)
            }
            ("sort_by" | "sort_unstable_by", 1) => {
                need_mut("sort_by")?;
                let f = self.callable(&args[0])?;
                let rt = Ty::Ref(Box::new(el.clone()), false);
                let (o, ot) = self.invoke(&f, vec![("__a".into(), rt.clone()), ("__b".into(), rt)])?;
                self.unify(&Ty::Named("Ordering".into()), &ot, "sort_by comparator")?;
                (wrap(self.merge_sort(&p, &len, &el, &format!("({}).tag == 0", o))), Ty::Unit)
            }
            ("sort_by_key" | "sort_unstable_by_key" | "sort_by_cached_key", 1) => {
                need_mut("sort_by_key")?;
                let f = self.callable(&args[0])?;
                let rt = Ty::Ref(Box::new(el.clone()), false);
                let (ka, kt) = self.invoke(&f, vec![("__a".into(), rt.clone())])?;
                let (kb, _) = self.invoke(&f, vec![("__b".into(), rt)])?;
                let kt = self.deep(&kt);
                let cmp = self.cmp_code("__ka", "__kb", &kt)?;
                let less = format!("({{ {0} __ka = {1}; {0} __kb = {2}; ({3}) < 0; }})", cty(&kt), ka, kb, cmp);
                (wrap(self.merge_sort(&p, &len, &el, &less)), Ty::Unit)
            }
            ("dedup", 0) if is_vec => {
                let eq = self.eq_code(&format!("{}->p[__r]", base), &format!("{}->p[__w - 1]", base), &el)?;
                (wrap(format!("uint64_t __w = {0}->len ? 1 : 0; for (uint64_t __r = 1; __r < {0}->len; __r++) if (!({1})) {0}->p[__w++] = {0}->p[__r]; {0}->len = __w;", base, eq)), Ty::Unit)
            }
            // dedup_by(|a, b| same): b is the kept previous element, a the candidate (dropped when same)
            ("dedup_by", 1) if is_vec => {
                let f = self.callable(&args[0])?;
                let (same, _) = self.invoke(&f, vec![(format!("(&{}->p[__r])", base), Ty::Ref(Box::new(el.clone()), true)), (format!("(&{}->p[__w - 1])", base), Ty::Ref(Box::new(el.clone()), true))])?;
                let glue = self.drop_glue(&format!("{}->p[__r]", base), &el)?;
                (wrap(format!("uint64_t __w = {0}->len ? 1 : 0; for (uint64_t __r = 1; __r < {0}->len; __r++) {{ if (!({1})) {0}->p[__w++] = {0}->p[__r]; else {{ {2} }} }} {0}->len = __w;", base, same, glue)), Ty::Unit)
            }
            ("retain", 1) if is_vec => {
                let f = self.callable(&args[0])?;
                let (keep, _) = self.invoke(&f, vec![(format!("(&{}->p[__r])", base), Ty::Ref(Box::new(el.clone()), false))])?;
                (wrap(format!("uint64_t __w = 0; for (uint64_t __r = 0; __r < {0}->len; __r++) if ({1}) {0}->p[__w++] = {0}->p[__r]; {0}->len = __w;", base, keep)), Ty::Unit)
            }
            ("extend" | "extend_from_slice" | "append", 1) if is_vec => {
                if is_chain(&args[0]) {
                    // v.extend(iter): push every element
                    let target = format!("{}", c);
                    let _ = target;
                    let (code, _) = self.pipeline(&args[0], Terminal::Extend(c.to_string(), el.clone()), None)?;
                    return Ok((code, Ty::Unit));
                }
                let (o, ot) = self.expr(&args[0], None)?;
                let (o, ot) = self.deref_code(&o, &ot);
                let (op, olen, by_ref) = match self.resolve(&ot) {
                    Ty::Vec(e2) => {
                        self.unify(&el, &e2, m)?;
                        ("__o.p".to_string(), "__o.len".to_string(), false)
                    }
                    Ty::Array(e2, n) => {
                        self.unify(&el, &e2, m)?;
                        ("__o.a".to_string(), n.to_string(), false)
                    }
                    Ty::Ref(s, _) if matches!(*s, Ty::Slice(_)) => {
                        let Ty::Slice(e2) = *s else { unreachable!() };
                        self.unify(&el, &e2, m)?;
                        ("__o.p".to_string(), "__o.len".to_string(), true)
                    }
                    Ty::Opt(_) | Ty::Map(..) | Ty::Set(..) | Ty::App(..) if m == "extend" => {
                        // any other IntoIterator (an Option, a map, an iterator object): push its items
                        let items = Expr::MCall(Box::new(args[0].clone()), "into_iter".into(), vec![], vec![]);
                        let (code, _) = self.pipeline(&items, Terminal::Extend(c.to_string(), el.clone()), None)?;
                        return Ok((code, Ty::Unit));
                    }
                    other => return Err(format!(".{}() with {} is not supported yet", m, show(&self.deep(&other)))),
                };
                let clone_el = self.clone_code(&format!("{}[__k]", op), &el)?;
                let take = if m == "extend_from_slice" || by_ref { clone_el } else { format!("{}[__k]", op) };
                let ot = self.resolve(&ot);
                self.use_ty(&ot);
                (wrap(format!("{0} __o = {1}; uint64_t __n = {2}; {3}->p = fl_grow({3}->p, &{3}->cap, {3}->len + __n, sizeof *{3}->p); for (uint64_t __k = 0; __k < __n; __k++) {3}->p[{3}->len++] = {4};", cty(&ot), o, olen, base, take)), Ty::Unit)
            }
            ("to_vec" | "to_owned", 0) | ("clone", 0) => {
                let vt = Ty::Vec(Box::new(el.clone()));
                self.use_ty(&vt);
                let cl = self.clone_code(&format!("{}[__k]", p), &el)?;
                (wrap(format!("{0} __d; __d.len = __d.cap = {1}; __d.p = malloc((__d.len ? __d.len : 1) * sizeof *__d.p); for (uint64_t __k = 0; __k < __d.len; __k++) __d.p[__k] = {2}; __d;", cty(&vt), len, cl)), vt)
            }
            ("join" | "concat", _) => {
                let sep = if m == "join" { self.flstr_arg(args.first())? } else { "((fl_str){ \"\", 0ULL })".into() };
                let item = match self.resolve(&el) {
                    Ty::String => format!("(fl_str){{ {0}[__k].p, {0}[__k].len }}", p),
                    Ty::Str => format!("{}[__k]", p),
                    other => return Err(format!(".{}() on a sequence of {} is not supported yet", m, show(&self.deep(&other)))),
                };
                (wrap(format!("fl_str __sep = {}; fl_string __r = fl_str_from(\"\", 0); for (uint64_t __k = 0; __k < {}; __k++) {{ if (__k) fl_str_push_str(&__r, __sep.p, __sep.len); fl_str __it = {}; fl_str_push_str(&__r, __it.p, __it.len); }} __r;", sep, len, item)), Ty::String)
            }
            ("binary_search_by_key" | "binary_search_by", _) if nargs == (if m == "binary_search_by" { 1 } else { 2 }) => {
                let f = self.callable(&args[nargs - 1])?;
                let (cmp, x) = if m == "binary_search_by" {
                    let (r, rt) = self.invoke(&f, vec![(format!("(&{}[__m])", p), Ty::Ref(Box::new(el.clone()), false))])?;
                    let _ = rt;
                    (format!("((int)({}).tag - 1)", r), String::new())
                } else {
                    let (r, rt) = self.invoke(&f, vec![(format!("(&{}[__m])", p), Ty::Ref(Box::new(el.clone()), false))])?;
                    let (kc, kt) = self.expr(&args[0], None)?;
                    let (kc, kt) = self.deref_code(&kc, &kt);
                    let (r, rt) = self.deref_code(&r, &rt);
                    let (kt, rt) = (self.deep(&kt), self.deep(&rt));
                    let both_str = matches!((&kt, &rt), (Ty::Str | Ty::String, Ty::Str | Ty::String));
                    let cmp = if both_str {
                        let rs = self.as_flstr(&r, &rt)?;
                        format!("fl_str_cmp({}, __kc)", rs)
                    } else {
                        self.unify(&kt, &rt, "binary_search_by_key")?;
                        let rk = self.fresh("rk");
                        let cc = self.cmp_code(&rk, "__kv", &kt)?;
                        format!("({{ {} {} = {}; {}; }})", cty(&kt), rk, r, cc)
                    };
                    let decl = if both_str { format!("fl_str __kc = {};", self.as_flstr(&kc, &kt)?) } else { format!("{} __kv = {};", cty(&kt), kc) };
                    (cmp, decl)
                };
                let rt = Ty::Res(Box::new(Ty::Int("usize")), Box::new(Ty::Int("usize")));
                self.use_ty(&rt);
                (wrap(format!("{0} uint64_t __lo = 0, __hi = {1}; int __found = 0; while (__lo < __hi) {{ uint64_t __m = __lo + (__hi - __lo) / 2; int __c = {2}; if (__c == 0) {{ __lo = __m; __found = 1; break; }} if (__c < 0) __lo = __m + 1; else __hi = __m; }} __found ? ({3}){{ .tag = 0, .u.ok = __lo }} : ({3}){{ .tag = 1, .u.err = __lo }};", x, len, cmp, cty(&rt))), rt)
            }
            // partition_point(pred): the first index where pred is false (pred holds on a prefix)
            ("partition_point", 1) => {
                let f = self.callable(&args[0])?;
                let (r, _) = self.invoke(&f, vec![(format!("(&{}[__m])", p), Ty::Ref(Box::new(el.clone()), false))])?;
                (wrap(format!("uint64_t __lo = 0, __hi = {0}; while (__lo < __hi) {{ uint64_t __m = __lo + (__hi - __lo) / 2; if ({1}) __lo = __m + 1; else __hi = __m; }} __lo;", len, r)), Ty::Int("usize"))
            }
            ("binary_search", 1) => {
                let (x, _) = self.expr_coerce(&args[0], &Ty::Ref(Box::new(el.clone()), false))?;
                let cmp = self.cmp_code(&format!("{}[__m]", p), "(*__x)", &el)?;
                let rt = Ty::Res(Box::new(Ty::Int("usize")), Box::new(Ty::Int("usize")));
                self.use_ty(&rt);
                (wrap(format!("{0}* __x = {1}; uint64_t __lo = 0, __hi = {2}; int __found = 0; while (__lo < __hi) {{ uint64_t __m = __lo + (__hi - __lo) / 2; int __c = {3}; if (__c == 0) {{ __lo = __m; __found = 1; break; }} if (__c < 0) __lo = __m + 1; else __hi = __m; }} __found ? ({4}){{ .tag = 0, .u.ok = __lo }} : ({4}){{ .tag = 1, .u.err = __lo }};", fty(&el), x, len, cmp, cty(&rt))), rt)
            }
            ("iter" | "iter_mut" | "into_iter", 0) => return Err(format!("store or return of an iterator is not supported yet; consume it with a for loop or .collect()")),
            ("as_ptr" | "as_mut_ptr", 0) => {
                let al = rust_layout(&self.deep(&el), self.g).map(|l| l.1.to_string()).unwrap_or_else(|| format!("_Alignof({})", fty(&el)));
                (wrap(format!("({0} ? {0} : ({1}*)(uintptr_t)({2}));", p, fty(&el), al)), Ty::Ptr(Box::new(el.clone()), m == "as_mut_ptr"))
            }
            ("as_slice" | "as_mut_slice" | "to_bytes_with_nul" | "deref" | "deref_mut" | "as_ref" | "as_mut" | "borrow" | "borrow_mut", 0) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), matches!(m, "as_mut_slice" | "deref_mut" | "as_mut" | "borrow_mut"));
                self.use_ty(&st);
                (wrap(format!("({}){{ {}, {} }};", cty(&st), p, len)), st)
            }
            ("copy_from_slice" | "clone_from_slice", 1) => {
                // element-wise copy from a slice of the same length
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), false);
                self.use_ty(&st);
                let (o, _) = self.expr_coerce(&args[0], &st)?;
                let cl = self.clone_code("__o.p[__k]", &el)?;
                (wrap(format!("{} __o = {}; if (__o.len != {}) fl_panic(\"source slice length does not match destination slice length\"); for (uint64_t __k = 0; __k < __o.len; __k++) {}[__k] = {};", cty(&st), o, len, p, cl)), Ty::Unit)
            }
            // `<[T; N]>::try_from(slice)` / `slice.try_into()`: the array (or a reference to it) when the length is N
            ("try_into", 0) if matches!(expect.map(|e| self.resolve(e)), Some(Ty::Res(ref o, _)) if matches!(self.resolve(o), Ty::Array(..)) || matches!(self.resolve(o), Ty::Ref(ref i, _) if matches!(self.resolve(i), Ty::Array(..)))) => {
                let Some(Ty::Res(o, er)) = expect.map(|e| self.resolve(e)) else { unreachable!() };
                let o = self.resolve(&o);
                let (arr, by_ref) = match &o { Ty::Ref(i, _) => (self.resolve(i), true), a => (a.clone(), false) };
                let Ty::Array(ae, n) = arr.clone() else { unreachable!() };
                self.unify(&ae, &el, "try_into")?;
                let rt = Ty::Res(Box::new(o.clone()), er.clone());
                self.use_ty(&rt);
                self.use_ty(&arr);
                let ok = if by_ref { format!("(({}*)({}))", cty(&arr), p) } else { format!("({{ {} __a; memcpy(__a.a, {}, sizeof __a.a); __a; }})", cty(&arr), p) };
                (wrap(format!("({}) == {} ? ({}){{ .tag = 0, .u.ok = {} }} : ({}){{ .tag = 1 }};", len, n, cty(&rt), ok, cty(&rt))), rt)
            }
            // the target array is only known later (`let b = s.try_into().map_err(..)?; f(b)` with f taking [u8; 4]):
            // the slice goes through, and becomes the array (length checked) where that type is wanted
            ("try_into", 0) if expect.map_or(true, |e| matches!(self.resolve(e), Ty::Var(_)) || matches!(self.resolve(e), Ty::Res(ref o, _) if matches!(self.resolve(o), Ty::Var(_)))) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), false);
                let ev = match expect.map(|e| self.resolve(e)) { Some(Ty::Res(_, e)) => *e, _ => self.new_var() };
                let rt = Ty::Res(Box::new(st.clone()), Box::new(ev));
                self.use_ty(&st);
                (wrap(format!("({}){{ .tag = 0, .u.ok = ({}){{ {}, {} }} }};", self.cty_late(&rt), cty(&st), p, len)), rt)
            }
            ("eq_ignore_ascii_case", 1) if matches!(self.resolve(&el), Ty::Int("u8")) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), false);
                self.use_ty(&st);
                let (o, _) = self.expr_coerce(&args[0], &st)?;
                (wrap(format!("{} __o = {}; bool __eq = __o.len == {}; for (uint64_t __k = 0; __eq && __k < __o.len; __k++) {{ uint8_t __x = {}[__k], __y = __o.p[__k]; if (__x >= 'A' && __x <= 'Z') __x += 32; if (__y >= 'A' && __y <= 'Z') __y += 32; __eq = __x == __y; }} __eq;", cty(&st), o, len, p)), Ty::Bool)
            }
            ("starts_with" | "ends_with", 1) => {
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), false);
                let (o, _) = self.expr_coerce(&args[0], &st)?;
                let eq = self.eq_code(&format!("{}[__off + __k]", p), "__o.p[__k]", &el)?;
                let off = if m == "starts_with" { "0".to_string() } else { format!("{} - __o.len", len) };
                (wrap(format!("{} __o = {}; bool __ok = __o.len <= {}; uint64_t __off = __ok ? {} : 0; for (uint64_t __k = 0; __ok && __k < __o.len; __k++) __ok = {}; __ok;", cty(&st), o, len, off, eq)), Ty::Bool)
            }
            ("split_at" | "split_at_mut" | "split_at_unchecked" | "split_at_mut_unchecked", 1) => {
                let (i, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), m.contains("mut"));
                let tt = Ty::Tuple(vec![st.clone(), st.clone()]);
                self.use_ty(&tt);
                (wrap(format!("uint64_t __i = {}; if (__i > {}) fl_panic(\"mid > len\"); ({}){{ .m_0 = ({}){{ {}, __i }}, .m_1 = ({}){{ {} + __i, {} - __i }} }};", i, len, cty(&tt), cty(&st), p, cty(&st), p, len)), tt)
            }
            _ => {
                let _ = expect;
                return Err(format!("no method `{}` with {} argument(s) on {} (not supported yet)", m, nargs, show(&self.deep(&t))));
            }
        })
    }

    // a stable bottom-up merge sort over p[0..n]; `less` reads __a and __b (pointers to elements)
    fn merge_sort(&mut self, p: &str, n: &str, el: &Ty, less: &str) -> String {
        let e = fty(el);
        format!(
            "{e}* __sp = {p}; uint64_t __sn = {n}; if (__sn > 1) {{ {e}* __tmp = malloc(__sn * sizeof *__tmp); for (uint64_t __w = 1; __w < __sn; __w *= 2) {{ for (uint64_t __lo = 0; __lo < __sn - __w; __lo += 2 * __w) {{ uint64_t __mid = __lo + __w, __hi = __mid + __w < __sn ? __mid + __w : __sn, __i = __lo, __j = __mid, __o = __lo; while (__i < __mid && __j < __hi) {{ {e}* __a = &__sp[__j]; {e}* __b = &__sp[__i]; if ({less}) __tmp[__o++] = __sp[__j++]; else __tmp[__o++] = __sp[__i++]; }} while (__i < __mid) __tmp[__o++] = __sp[__i++]; while (__j < __hi) __tmp[__o++] = __sp[__j++]; memcpy(__sp + __lo, __tmp + __lo, (__hi - __lo) * sizeof *__sp); }} }} free(__tmp); }}"
        )
    }

    // ---- for loops and iterator chains
    // is `e` (a variable or a call) a value of a user type that implements Iterator?
    pub fn user_iter(&self, e: &Expr) -> bool {
        // a program with its own `trait Iterator` has no std iterators of its own types
        if self.g.traits.contains("Iterator") {
            return false;
        }
        let t = match e {
            Expr::Var(n) => self.lookup(n).map(|(t, _)| self.resolve(&t)),
            Expr::Call(n, _, _) => {
                let n = self.norm(n);
                match self.g.funcs.get(&n) {
                    Some(f) => Some(match &f.ret { Ty::Named(x) if x == "Self" => Ty::Named(n.rsplit_once("::").map(|p| p.0).unwrap_or("").to_string()), r => r.clone() }),
                    None if self.g.structs.contains_key(&n) => Some(Ty::Named(n)), // tuple-struct constructor
                    None => None,
                }
            }
            Expr::StructLit(n, _) => Some(Ty::Named(self.norm(n))),
            Expr::MCall(r, m, _, _) if ADAPTERS.contains(&m.as_str()) => return self.user_iter(r),
            _ => None,
        };
        let t = match t {
            Some(Ty::Ref(i, _)) => (*i).clone(),
            Some(t) => t,
            None => return false,
        };
        matches!(&t, Ty::Named(n) | Ty::App(n, _) if self.g.impls.contains(&(n.clone(), "Iterator".into())))
    }

    pub fn for_loop(&mut self, label: Option<String>, p: &Pat, it: &Expr, b: &Block) -> R<(String, Ty)> {
        // `for x in &temp`: the temporary lives through the loop and drops after it
        if let Expr::Ref(m, inner) = it {
            if let Some((decl, var)) = self.hoist_temp(inner)? {
                let (code, t) = self.for_loop(label, p, &Expr::Ref(*m, Box::new(var.clone())), b)?;
                let Expr::Var(vn) = &var else { unreachable!() };
                let (vt, cn) = self.lookup(vn).unwrap();
                let glue = self.drop_glue(&cn, &vt)?;
                self.moved.insert(cn, vn.clone());
                return Ok((format!("({{ {}{}; {}}})", decl, code, glue), t));
            }
        }
        let chain = if is_chain(it) || self.user_iter(it) { it.clone() } else { Expr::MCall(Box::new(it.clone()), "into_iter".into(), vec![], vec![]) };
        let r = self.pipeline(&chain, Terminal::For(label, p.clone(), b.clone()), None)?;
        // `for x in v` moves v (its elements now belong to the loop)
        let root = match it {
            Expr::Var(_) => Some(it),
            Expr::MCall(r, m, _, a) if m == "into_iter" && a.is_empty() && matches!(**r, Expr::Var(_)) => Some(&**r),
            _ => None,
        };
        if let Some(v @ Expr::Var(n)) = root {
            if let Some((t, _)) = self.lookup(n) {
                if matches!(self.resolve(&t), Ty::Vec(_) | Ty::Array(..) | Ty::Map(..) | Ty::Set(..) | Ty::Opt(_)) {
                    self.consume(v, &t);
                }
            }
        }
        Ok(r)
    }

    fn pipeline(&mut self, chain: &Expr, term: Terminal, expect: Option<&Ty>) -> R<(String, Ty)> {
        // unwind adapters: source first
        let mut stages: Vec<(String, Vec<Expr>)> = Vec::new();
        let mut cur = chain.clone();
        loop {
            match cur {
                Expr::MCall(r, m, _, a) if ADAPTERS.contains(&m.as_str()) && (is_chain(&r) || self.user_iter(&r) || self.iter_obj(&r)) => {
                    stages.push((m, a));
                    cur = *r;
                }
                _ => break,
            }
        }
        stages.reverse();
        // `.rev()` must come before anything stateful; it reverses the source
        let mut rev = false;
        let mut rest = Vec::new();
        let mut pre_setup = String::new();
        for (k, (m, a)) in stages.into_iter().enumerate() {
            if m == "rev" {
                if rest.iter().any(|(s, _): &(String, Vec<Expr>)| matches!(s.as_str(), "enumerate" | "skip" | "take" | "step_by" | "zip" | "take_while" | "skip_while")) {
                    if rev {
                        return Err(".rev() after enumerate/skip/take/zip is not supported yet".into());
                    }
                    // the items so far (positions and pairings fixed front to back), buffered, then taken from the back
                    let prefix = rest.drain(..).fold(cur.clone(), |r, (sm, sa): (String, Vec<Expr>)| Expr::MCall(Box::new(r), sm, vec![], sa));
                    let (bc, bt) = self.materialize(&prefix)?;
                    let tmp = self.fresh("rb");
                    pre_setup.push_str(&format!("{} {} = {}; ", cty(&bt), tmp, bc));
                    self.scopes.last_mut().unwrap().push((tmp.clone(), bt, tmp.clone()));
                    cur = Expr::Var(tmp);
                    rev = true;
                    continue;
                }
                rev = !rev;
                let _ = k;
            } else {
                rest.push((m, a));
            }
        }
        let k = self.push_loop(match &term {
            Terminal::For(l, _, _) => l.clone(),
            _ => None,
        }, false);
        let (cont, brk) = (self.loops[k].cont.clone(), self.loops[k].brk.clone());
        let src = self.source(&cur, rev, &mut rest)?;
        let mut setup = format!("{}{}", pre_setup, src.setup);
        let mut body = src.init;
        let mut elem = src.elem;
        let mut ety = src.elem_ty;
        // the loop body for user code runs inside the loop context; adapters below jump to cont/brk directly
        self.scopes.push(vec![]);
        let mut closers = String::new();
        // a map feeding collect::<Vec<X>>() directly: its closure is expected to produce X
        let map_want = match &term {
            Terminal::Method(tm, ta, tt) if tm == "collect" && ta.is_empty() => match tt.first().cloned().or_else(|| expect.cloned()).map(|t| self.resolve(&t)) {
                Some(Ty::Vec(x)) | Some(Ty::Set(x, _)) if !matches!(self.resolve(&x), Ty::Var(_)) => Some(*x),
                _ => None,
            },
            _ => None,
        };
        let n_stages = rest.len();
        for (si, (m, a)) in rest.iter().enumerate() {
            match (m.as_str(), a.len()) {
                ("flat_map", 1) | ("flatten", 0) => {
                    // an inner loop over each element's items; earlier stages skip to the next outer element
                    let (c, t) = if m == "flat_map" {
                        let f = self.callable(&a[0])?;
                        self.invoke(&f, vec![(elem.clone(), ety.clone())])?
                    } else {
                        (elem.clone(), ety.clone())
                    };
                    let t = self.resolve(&t);
                    let (dc, dt) = match &t {
                        Ty::Ref(..) => self.deref_code(&c, &t),
                        _ => (c.clone(), t.clone()),
                    };
                    let by_ref = matches!(t, Ty::Ref(..));
                    let holder = self.fresh("fh");
                    let k2 = self.fresh("fk");
                    let x = self.fresh("fx");
                    let (decl, head, it) = match self.resolve(&dt) {
                        Ty::Opt(e) => (format!("{} {} = {}; ", cty(&dt), holder, dc), format!("for (int {k2} = 0; {k2} < (int){}; {k2}++)", opt_is(&cty(&dt), &holder)), if by_ref { (Ty::Ref(e.clone(), false), format!("(&{})", opt_val(&cty(&dt), &holder))) } else { ((*e).clone(), opt_val(&cty(&dt), &holder)) }),
                        Ty::Vec(e) => (format!("{} {} = {}; ", cty(&dt), holder, dc), format!("for (uint64_t {k2} = 0; {k2} < {holder}.len; {k2}++)"), if by_ref { (Ty::Ref(e.clone(), false), format!("(&{}.p[{}])", holder, k2)) } else { ((*e).clone(), format!("{}.p[{}]", holder, k2)) }),
                        Ty::Array(e, n) => (format!("{} {} = {}; ", cty(&dt), holder, dc), format!("for (uint64_t {k2} = 0; {k2} < {n}; {k2}++)"), if by_ref { (Ty::Ref(e.clone(), false), format!("(&{}.a[{}])", holder, k2)) } else { ((*e).clone(), format!("{}.a[{}]", holder, k2)) }),
                        Ty::App(n, e) if n == "Range" || n == "RangeInclusive" => {
                            let cmp = if n == "Range" { "<" } else { "<=" };
                            (format!("{} {} = {}; ", cty(&dt), holder, dc), format!("for ({0} {k2} = {holder}.m_start; {k2} {cmp} {holder}.m_end; {k2}++)", cty(&e[0])), (e[0].clone(), k2.clone()))
                        }
                        Ty::App(n, e) if n == "FlIter" => {
                            let (_, fill) = self.iter_helpers(&e[0])?;
                            (format!("{} {} = {}; {}(&{}); ", cty(&dt), holder, dc, fill, holder), format!("for (; {holder}.m_lo < {holder}.m_hi; )"), (e[0].clone(), format!("{}.m_v.p[{}.m_lo++]", holder, holder)))
                        }
                        other => return Err(format!(".{}() over {} is not supported yet", m, show(&self.deep(&other)))),
                    };
                    let outer = self.fresh("fo");
                    body = body.replace(&format!("goto {};", cont), &format!("goto {};", outer));
                    self.use_ty(&it.0);
                    body.push_str(&format!("{}{} {{ {} {} = {}; ", decl, head, cty(&it.0), x, it.1));
                    closers = format!("}} {}: ; {}", outer, closers);
                    elem = x;
                    ety = it.0;
                }
                ("map", 1) => {
                    let f = self.callable(&a[0])?;
                    if si + 1 == n_stages && matches!(f, Callable::Closure(_)) {
                        self.clo_expect = map_want.clone();
                    }
                    let (c, t) = self.invoke(&f, vec![(elem.clone(), ety.clone())])?;
                    let v = self.fresh("mp");
                    self.use_ty(&t);
                    body.push_str(&format!("{}; ", vdecl(&self.resolve(&t), &v, &c)));
                    elem = v;
                    ety = t;
                }
                ("filter", 1) => {
                    let f = self.callable(&a[0])?;
                    let (c, _) = self.invoke(&f, vec![(format!("(&{})", elem), Ty::Ref(Box::new(ety.clone()), false))])?;
                    let glue = self.drop_glue(&elem, &ety)?;
                    body.push_str(&format!("if (!({})) {{ {}goto {}; }} ", c, glue, cont));
                }
                ("filter_map", 1) => {
                    let f = self.callable(&a[0])?;
                    let (c, t) = self.invoke(&f, vec![(elem.clone(), ety.clone())])?;
                    let inner = match self.resolve(&t) {
                        Ty::Opt(i) => *i,
                        _ => return Err("filter_map's closure must return an Option".into()),
                    };
                    let (o, v) = (self.fresh("fo"), self.fresh("fm"));
                    body.push_str(&format!("{} {} = {}; if (!{}) goto {}; {} {} = {}; ", cty(&t), o, c, opt_is(&cty(&t), &o), cont, cty(&inner), v, opt_val(&cty(&t), &o)));
                    elem = v;
                    ety = inner;
                }
                ("enumerate", 0) => {
                    let ix = self.fresh("ix");
                    setup.push_str(&format!("uint64_t {} = 0; ", ix));
                    let t = Ty::Tuple(vec![Ty::Int("usize"), ety.clone()]);
                    self.use_ty(&t);
                    let v = self.fresh("en");
                    body.push_str(&format!("{} {} = ({}){{ .m_0 = {}++, .m_1 = {} }}; ", cty(&t), v, cty(&t), ix, elem));
                    elem = v;
                    ety = t;
                }
                ("skip", 1) => {
                    let (n, _) = self.expr_coerce(&a[0], &Ty::Int("usize"))?;
                    let s = self.fresh("sk");
                    setup.push_str(&format!("uint64_t {} = {}; ", s, n));
                    body.push_str(&format!("if ({0}) {{ {0}--; goto {1}; }} ", s, cont));
                }
                ("take", 1) => {
                    let (n, _) = self.expr_coerce(&a[0], &Ty::Int("usize"))?;
                    let s = self.fresh("tk");
                    setup.push_str(&format!("uint64_t {} = {}; ", s, n));
                    body.push_str(&format!("if (!{0}) goto {1}; {0}--; ", s, brk));
                }
                ("step_by", 1) => {
                    let (n, _) = self.expr_coerce(&a[0], &Ty::Int("usize"))?;
                    let s = self.fresh("st");
                    setup.push_str(&format!("uint64_t {0} = 0, {0}_n = {1}; ", s, n));
                    body.push_str(&format!("if ({0}++ % {0}_n) goto {1}; ", s, cont));
                }
                ("take_while" | "skip_while", 1) => {
                    let f = self.callable(&a[0])?;
                    let (c, _) = self.invoke(&f, vec![(format!("(&{})", elem), Ty::Ref(Box::new(ety.clone()), false))])?;
                    // an owned element the adapter discards is dropped
                    let glue = self.drop_glue(&elem, &ety)?;
                    if m == "take_while" {
                        body.push_str(&format!("if (!({})) {{ {}goto {}; }} ", c, glue, brk));
                    } else {
                        let s = self.fresh("sw");
                        setup.push_str(&format!("bool {} = 1; ", s));
                        body.push_str(&format!("if ({0} && ({1})) {{ {3}goto {2}; }} {0} = 0; ", s, c, cont, glue));
                    }
                }
                ("inspect", 1) => {
                    let f = self.callable(&a[0])?;
                    let (c, _) = self.invoke(&f, vec![(format!("(&{})", elem), Ty::Ref(Box::new(ety.clone()), false))])?;
                    body.push_str(&format!("{}; ", c));
                }
                ("cloned" | "copied", 0) => {
                    let inner = match self.resolve(&ety) {
                        Ty::Ref(i, _) => *i,
                        t => t,
                    };
                    let v = self.fresh("cp");
                    let cl = self.clone_code(&format!("(*{})", elem), &inner)?;
                    let cl = if matches!(self.resolve(&ety), Ty::Ref(..)) { cl } else { elem.clone() };
                    body.push_str(&format!("{} {} = {}; ", cty(&inner), v, cl));
                    elem = v;
                    ety = inner;
                }
                ("zip", 1) => {
                    let mut none = Vec::new();
                    let other_chain = if is_chain(&a[0]) { a[0].clone() } else { Expr::MCall(Box::new(a[0].clone()), "into_iter".into(), vec![], vec![]) };
                    let other = self.zip_source(&other_chain, &mut none)?;
                    setup.push_str(&other.0);
                    let v = self.fresh("zv");
                    body.push_str(&format!("if (!({})) goto {}; {} {} = {}; ", other.1, brk, cty(&other.3), v, other.2));
                    let t = Ty::Tuple(vec![ety.clone(), other.3.clone()]);
                    self.use_ty(&t);
                    let z = self.fresh("zp");
                    body.push_str(&format!("{} {} = ({}){{ .m_0 = {}, .m_1 = {} }}; ", cty(&t), z, cty(&t), elem, v));
                    elem = z;
                    ety = t;
                }
                (m, n) => return Err(format!("iterator adapter .{}() with {} argument(s) is not supported yet", m, n)),
            }
        }
        // the terminal
        let (pre_loop, per_elem, after, result_ty) = self.terminal(&term, &elem, &ety, &cont, &brk, expect)?;
        self.scopes.pop();
        let _ = self.pop_loop(k);
        let code = format!("({{ {}{}{} {{ {}{} {}: ; {}}} {}: ; {} }})", setup, pre_loop, src.head, body, per_elem, cont, closers, brk, after);
        Ok((code, result_ty))
    }

    // the loop source: setup, `for` head, per-iteration init binding the element
    fn source(&mut self, e: &Expr, rev: bool, _rest: &mut Vec<(String, Vec<Expr>)>) -> R<Source> {
        let i = self.fresh("i");
        if self.user_iter(e) && !is_chain(e) {
            // a user Iterator: call next() until None
            if rev {
                return Err(".rev() on a user iterator is not supported yet".into());
            }
            let (c, t) = self.expr(e, None)?;
            let (c, t) = self.deref_code(&c, &t);
            let t = self.resolve(&t);
            let (name, gargs) = self.resolve_method(&t, "next")?.ok_or("iterator without next()")?;
            let it = self.fresh("it");
            let brk = self.loops.last().map(|l| l.brk.clone()).ok_or("internal: iterator loop")?;
            self.scopes.push(vec![("__iter".into(), t.clone(), it.clone())]);
            let r = self.call_fn_pub(&name, gargs, Some((it.clone(), t.clone(), true)), &[]);
            self.scopes.pop();
            let (call, ot) = r?;
            let el = match self.resolve(&ot) {
                Ty::Opt(x) => *x,
                _ => return Err("next() must return an Option".into()),
            };
            let o = self.fresh("nx");
            self.use_ty(&ot);
            return Ok(Source { setup: format!("{} {} = {}; ", cty(&t), it, c), head: "for (;;)".into(), init: format!("{} {} = {}; if (!{}) goto {}; {} {} = {}; ", cty(&ot), o, call, opt_is(&cty(&ot), &o), brk, cty(&el), i, opt_val(&cty(&ot), &o)), elem: i, elem_ty: el });
        }
        // an iterator object: take its remaining items
        let maybe_obj = match e {
            Expr::MCall(_, m, _, _) => !SOURCES.contains(&m.as_str()) && !ADAPTERS.contains(&m.as_str()),
            Expr::Range(..) => false,
            _ => !is_chain(e),
        };
        if maybe_obj {
            if let Some(pt) = self.peek_ty(e) {
                let (_, pt) = self.deref_code("", &pt);
                if let Ty::App(n, a) = self.resolve(&pt) {
                    if n == "FlIter" {
                        let (c, t) = self.expr(e, None)?;
                        let (c, t) = self.deref_code(&c, &t);
                        let t = self.resolve(&t);
                        let el = a[0].clone();
                        let it = self.fresh("fi");
                        let local = match e { Expr::Var(n) => self.lookup(n).is_some(), _ => true };
                        let setup = if (is_lvalue(e) && local) || c.starts_with("(*") { format!("{}* {} = &{}; ", cty(&t), it, c) } else { format!("{0} {1}_v = {2}; {0}* {1} = &{1}_v; ", cty(&t), it, c) };
                        let (nx, fill) = self.iter_helpers(&el)?;
                        if rev {
                            let take = format!("{}->m_v.p[--{}->m_hi]", it, it);
                            return Ok(Source { setup: format!("{}{}({}); ", setup, fill, it), head: format!("for (; {0}->m_lo < {0}->m_hi; )", it), init: format!("{} {} = {}; ", cty(&el), i, take), elem: i, elem_ty: el });
                        }
                        // one item at a time (a lazy iterator object computes it on demand)
                        let o = self.fresh("io");
                        let ot = Ty::Opt(Box::new(el.clone()));
                        self.use_ty(&ot);
                        return Ok(Source { setup, head: "for (;;)".into(), init: format!("{} {} = {}({}); if (!{}) break; {} {} = {}; ", cty(&ot), o, nx, it, opt_is(&cty(&ot), &o), cty(&el), i, opt_val(&cty(&ot), &o)), elem: i, elem_ty: el });
                    }
                }
            }
        }
        if let Expr::MCall(r, m, _, a) = e {
            if matches!(m.as_str(), "iter" | "into_iter" | "iter_mut") && a.is_empty() && !is_chain(r) {
                if let Some(pt) = self.peek_ty(r) {
                    let (_, pt) = self.deref_code("", &pt);
                    if matches!(self.resolve(&pt), Ty::App(ref n, _) if n == "FlIter") {
                        return self.source(r, rev, _rest);
                    }
                }
            }
        }
        if let Expr::MCall(r, m, _, a) = e {
            // Vec::drain(range): the drained items, owned
            if m == "drain" && a.len() == 1 {
                if let Some(Ty::Vec(_)) = self.peek_ty(r).map(|t| self.deref_code("", &t).1).map(|t| self.resolve(&t)) {
                    let d = Expr::MCall(r.clone(), "__drain_vec".into(), vec![], a.clone());
                    return self.source(&Expr::MCall(Box::new(d), "into_iter".into(), vec![], vec![]), rev, _rest);
                }
            }
        }
        if let Expr::MCall(r, m, ta, a) = e {
            if matches!(m.as_str(), "iter" | "into_iter" | "drain" | "iter_mut") {
                if let Some(v) = self.heap_vec(r) {
                    return self.source(&Expr::MCall(Box::new(v), m.clone(), ta.clone(), a.clone()), rev, _rest);
                }
            }
        }
        match e {
            Expr::Call(n, targs, a) if matches!(n.trim_start_matches("std::"), "iter::once" | "iter::empty" | "iter::repeat" | "once" | "repeat" | "empty") => {
                let n = n.trim_start_matches("std::").trim_start_matches("iter::");
                let k = self.fresh("k");
                if n == "empty" {
                    let t = targs.first().cloned().map(|t| self.src_ty(&t)).unwrap_or_else(|| self.new_var());
                    return Ok(Source { setup: String::new(), head: "for (int __never = 0; __never; )".into(), init: format!("{} {}; ", cty(&t), i), elem: i, elem_ty: t });
                }
                let (c, t) = self.expr(&a[0], None)?;
                self.use_ty(&t);
                let v = self.fresh("rv");
                if n == "once" {
                    return Ok(Source { setup: format!("{} {} = {}; ", cty(&t), v, c), head: format!("for (int {k} = 0; {k} < 1; {k}++)"), init: format!("{} {} = {}; ", cty(&t), i, v), elem: i, elem_ty: t });
                }
                let cl = self.clone_code(&v, &t)?;
                return Ok(Source { setup: format!("{} {} = {}; ", cty(&t), v, c), head: "for (;;)".into(), init: format!("{} {} = {}; ", cty(&t), i, cl), elem: i, elem_ty: t });
            }
            Expr::Call(..) => {
                // env::args()
                let k = self.fresh("k");
                let head = if rev { format!("for (uint64_t {k} = (uint64_t)fl_argc; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < (uint64_t)fl_argc; {k}++)") };
                return Ok(Source { setup: String::new(), head, init: format!("fl_string {} = fl_str_from(fl_argv[{}], strlen(fl_argv[{}])); ", i, k, k), elem: i, elem_ty: Ty::String });
            }
            Expr::Range(lo, hi, incl) => {
                let open = |x: &Expr| matches!(x, Expr::Var(v) if v == "..");
                if open(lo) {
                    return Err("a range without a start cannot be iterated".into());
                }
                let (lc, lt) = self.expr(lo, None)?;
                if open(hi) {
                    // `lo..` : unbounded
                    let t = self.resolve(&lt);
                    let c = cty(&t);
                    return Ok(Source { setup: format!("{} {} = {}; ", c, i, lc), head: format!("for (;; {}++)", i), init: String::new(), elem: i.clone(), elem_ty: t });
                }
                let (hc, ht) = self.expr(hi, Some(&lt))?;
                self.unify(&lt, &ht, "range")?;
                let t = self.resolve(&lt);
                if !t.is_int() && t != Ty::Char {
                    return Err(format!("cannot iterate a range of {}", show(&self.deep(&t))));
                }
                let c = cty(&t);
                let (lo_v, hi_v, k) = (self.fresh("lo"), self.fresh("hi"), self.fresh("k"));
                let setup = format!("{c} {lo_v} = {lc}; {c} {hi_v} = {hc}; ");
                let (setup2, head, init) = match (rev, incl) {
                    (false, false) => (String::new(), format!("for ({c} {k} = {lo_v}; {k} < {hi_v}; {k}++)"), format!("{c} {i} = {k}; ")),
                    (false, true) => (format!("bool {k}_d = {lo_v} > {hi_v}; {c} {k} = {lo_v}; "), format!("for (; !{k}_d; )"), format!("{c} {i} = {k}; {k}_d = ({k} == {hi_v}); {k}++; ")),
                    (true, false) => (format!("{c} {k} = {hi_v}; "), format!("for (; {k} > {lo_v}; )"), format!("{c} {i} = --{k}; ")),
                    (true, true) => (format!("bool {k}_d = {lo_v} > {hi_v}; {c} {k} = {hi_v}; "), format!("for (; !{k}_d; )"), format!("{c} {i} = {k}; {k}_d = ({k} == {lo_v}); {k}--; ")),
                };
                Ok(Source { setup: setup + &setup2, head, init, elem: i, elem_ty: t })
            }
            Expr::MCall(r, m, _, a) => {
                // `x.iter()` on a user type that only derefs to a collection iterates the target
                if matches!(m.as_str(), "iter" | "iter_mut") && a.is_empty() && !matches!(&**r, Expr::MCall(_, d, _, _) if d == "deref" || d == "deref_mut") {
                    if let Some(Ty::Named(n) | Ty::App(n, _)) = self.peek_ty(r).map(|t| t.deref_all().clone()) {
                        let own = Ty::Named(n.clone());
                        if self.g.impls.contains(&(n.clone(), "Deref".into())) && !self.g.impls.contains(&(n.clone(), "Iterator".into())) && !self.g.funcs.contains_key(&format!("{}::{}", n, m)) {
                            let _ = own;
                            let d = if m == "iter_mut" && self.g.impls.contains(&(n.clone(), "DerefMut".into())) { "deref_mut" } else { "deref" };
                            let through = Expr::MCall(Box::new(Expr::MCall(r.clone(), d.into(), vec![], vec![])), m.clone(), vec![], vec![]);
                            return self.source(&through, rev, _rest);
                        }
                    }
                }
                let (bc, bt) = self.expr(r, None)?;
                let lv = is_lvalue(r);
                let mut mode = match m.as_str() {
                    "iter" => 1,
                    "iter_mut" => 2,
                    _ => 0,
                };
                let (bc, bt) = {
                    // look through references (and note them: iterating a &Vec yields &T)
                    let mut c = bc;
                    let mut t = self.resolve(&bt);
                    loop {
                        match t.clone() {
                            Ty::Ref(inner, mu) if !matches!(*inner, Ty::Slice(_)) => {
                                c = format!("(*{})", c);
                                t = self.resolve(&inner);
                                if mode == 0 {
                                    mode = if mu { 2 } else { 1 };
                                }
                            }
                            Ty::Boxed(inner) | Ty::Rc(inner) => {
                                c = format!("(*{})", c);
                                t = self.resolve(&inner);
                            }
                            // an unsized [T] value (slice tail) iterates like &[T]
                            Ty::Slice(e) => {
                                t = Ty::Ref(Box::new(Ty::Slice(e)), true);
                                break;
                            }
                            _ => break,
                        }
                    }
                    (c, t)
                };
                let lv = lv || bc.starts_with("(*");
                if let (0, Ty::Ref(s, mu)) = (mode, &bt) {
                    // iterating a slice reference yields references
                    if matches!(**s, Ty::Slice(_)) {
                        mode = if *mu { 2 } else { 1 };
                    }
                }
                let k = self.fresh("k");
                let base = self.fresh("src");
                let indexable = |x: &mut Self, ptr_setup: String, ptr: String, len: String, el: Ty, mode: i32| -> Source {
                    let (ety, ecode) = match mode {
                        0 => (el.clone(), format!("{}[{}]", ptr, k)),
                        mm => (Ty::Ref(Box::new(el.clone()), mm == 2), format!("(&{}[{}])", ptr, k)),
                    };
                    x.use_ty(&ety);
                    let head = if rev { format!("for (uint64_t {k} = {len}; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {len}; {k}++)") };
                    let v = x.fresh("el");
                    Source { setup: ptr_setup, head, init: format!("{} {} = {}; ", cty(&ety), v, ecode), elem: v, elem_ty: ety }
                };
                match (m.as_str(), &bt) {
                    ("lines", Ty::Named(n)) if n == "Stdin" || n == "StdinLock" => {
                        let rt = Ty::Res(Box::new(Ty::String), Box::new(Ty::Named("IoError".into())));
                        self.use_ty(&rt);
                        let v = self.fresh("ln");
                        let head = format!("for (uint64_t {k} = 0; {k} < {base}.len; {k}++)");
                        return Ok(Source { setup: format!("fl_string {0}__all = fl_read_all(stdin); fl_strs {0} = fl_lines((fl_str){{ {0}__all.p, {0}__all.len }}); ", base), head, init: format!("{0} {1} = ({0}){{ .tag = 0, .u.ok = fl_str_from({2}.p[{3}].p, {2}.p[{3}].len) }}; ", cty(&rt), v, base, k), elem: v, elem_ty: rt });
                    }
                    ("escape_unicode" | "escape_default" | "escape_debug", Ty::Char | Ty::Str | Ty::String) => {
                        // the escaped form as a String, then its characters
                        let sv = Expr::MCall(Box::new(Expr::MCall(r.clone(), m.clone(), vec![], vec![])), "to_string".into(), vec![], vec![]);
                        let (sc, _) = self.expr(&sv, None)?;
                        let sb = self.fresh("es");
                        Ok(indexable(self, format!("fl_string {0} = {1}; fl_cps {2} = fl_codepoints((fl_str){{ {0}.p, {0}.len }}); ", sb, sc, base), format!("{}.p", base), format!("{}.len", base), Ty::Char, 0))
                    }
                    ("split_ascii_whitespace", Ty::Str | Ty::String) => {
                        let s = if bt == Ty::String { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", bc) } else { bc.clone() };
                        Ok(indexable(self, format!("fl_strs {} = fl_split_ascii_ws({}); ", base, s), format!("{}.p", base), format!("{}.len", base), Ty::Str, 0))
                    }
                    ("rsplit" | "splitn" | "rsplitn" | "split_terminator" | "matches" | "components" | "match_indices", Ty::Str | Ty::String) => {
                        let s = if bt == Ty::String { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", bc) } else { bc.clone() };
                        if m == "match_indices" {
                            let p = self.str_pattern_lit(a.first().ok_or("needs a pattern")?)?;
                            let tt = Ty::Tuple(vec![Ty::Int("usize"), Ty::Str]);
                            self.use_ty(&tt);
                            let v = self.fresh("el");
                            let head = if rev { format!("for (uint64_t {k} = {base}.len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}.len; {k}++)") };
                            return Ok(Source { setup: format!("fl_str {base}_s = {}; fl_strs {base} = fl_str_matches({base}_s, {}); ", s, p), head, init: format!("{0} {1} = ({0}){{ .m_0 = (uint64_t)({base}.p[{k}].p - {base}_s.p), .m_1 = {base}.p[{k}] }}; ", cty(&tt), v), elem: v, elem_ty: tt });
                        }
                        if m == "components" {
                            let v = self.fresh("el");
                            self.use_ty(&Ty::Str);
                            let head = if rev { format!("for (uint64_t {k} = {base}.len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}.len; {k}++)") };
                            return Ok(Source { setup: format!("fl_strs {} = fl_path_components({}); ", base, s), head, init: format!("fl_str {} = {}.p[{}]; ", v, base, k), elem: v, elem_ty: Ty::Str });
                        }
                        let (n_arg, pat) = if m.ends_with('n') { (Some(&a[0]), a.get(1)) } else { (None, a.first()) };
                        let p = self.str_pattern_lit(pat.ok_or("needs a pattern")?)?;
                        let call = match m.as_str() {
                            "rsplit" | "split_terminator" => format!("fl_split({}, {})", s, p),
                            "matches" => format!("fl_str_matches({}, {})", s, p),
                            _ => {
                                let (nc, _) = self.expr_coerce(n_arg.unwrap(), &Ty::Int("usize"))?;
                                format!("fl_splitn({}, {}, {}, {})", s, p, nc, if m == "rsplitn" { 1 } else { 0 })
                            }
                        };
                        let call = if m == "split_terminator" { format!("({{ fl_strs __v = {}; if (__v.len && !__v.p[__v.len - 1].len) __v.len--; __v; }})", call) } else { call };
                        // rsplit yields split's pieces back to front (rsplitn's helper already orders them)
                        let rev = rev ^ (m == "rsplit");
                        let el = Ty::Str;
                        self.use_ty(&el);
                        let v = self.fresh("el");
                        let head = if rev { format!("for (uint64_t {k} = {base}.len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}.len; {k}++)") };
                        Ok(Source { setup: format!("fl_strs {} = {}; ", base, call), head, init: format!("fl_str {} = {}.p[{}]; ", v, base, k), elem: v, elem_ty: el })
                    }
                    ("chars" | "bytes" | "char_indices" | "lines" | "split_whitespace" | "split", Ty::Str | Ty::String) => {
                        let s = if bt == Ty::String { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", bc) } else { bc.clone() };
                        match m.as_str() {
                            "chars" => Ok(indexable(self, format!("fl_cps {} = fl_codepoints({}); ", base, s), format!("{}.p", base), format!("{}.len", base), Ty::Char, 0)),
                            "char_indices" => {
                                let tt = Ty::Tuple(vec![Ty::Int("usize"), Ty::Char]);
                                self.use_ty(&tt);
                                let v = self.fresh("ci");
                                let head = if rev { format!("for (uint64_t {k} = {base}.len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}.len; {k}++)") };
                                Ok(Source { setup: format!("fl_cps {} = fl_codepoints({}); ", base, s), head, init: format!("{0} {1} = ({0}){{ .m_0 = {2}.off[{3}], .m_1 = {2}.p[{3}] }}; ", cty(&tt), v, base, k), elem: v, elem_ty: tt })
                            }
                            "bytes" => Ok(indexable(self, format!("fl_str {0}__s = {1}; const uint8_t* {0} = (const uint8_t*){0}__s.p; uint64_t {0}_n = {0}__s.len; ", base, s), base.clone(), format!("{}_n", base), Ty::Int("u8"), 0)),
                            "lines" => Ok(indexable(self, format!("fl_strs {} = fl_lines({}); ", base, s), format!("{}.p", base), format!("{}.len", base), Ty::Str, 0)),
                            "split_whitespace" => Ok(indexable(self, format!("fl_strs {} = fl_split_ws({}); ", base, s), format!("{}.p", base), format!("{}.len", base), Ty::Str, 0)),
                            _ => {
                                let call = match self.str_pattern(a.first().ok_or("split needs a pattern")?)? {
                                    Ok(p) => format!("fl_split({}, {})", s, p),
                                    Err(f) => {
                                        // a predicate: cut at every char it accepts
                                        let ch = self.fresh("ch");
                                        let (test, _) = self.invoke(&f, vec![(ch.clone(), Ty::Char)])?;
                                        format!("({{ fl_str __s = {}; fl_strs __v = {{ 0 }}; const char* __st = __s.p; for (const char* __q = __s.p; __q < __s.p + __s.len; ) {{ const char* __at = __q; uint32_t {ch} = fl_utf8_next(&__q); if ({test}) {{ fl_strs_push(&__v, __st, (uint64_t)(__at - __st)); __st = __q; }} }} fl_strs_push(&__v, __st, (uint64_t)(__s.p + __s.len - __st)); __v; }})", s)
                                    }
                                };
                                Ok(indexable(self, format!("fl_strs {} = {}; ", base, call), format!("{}.p", base), format!("{}.len", base), Ty::Str, 0))
                            }
                        }
                    }
                    ("windows" | "chunks", _) => {
                        let (el, ptr_setup, ptr, len) = self.seq_view(&bc, &bt, lv, &base)?;
                        let (w, _) = self.expr_coerce(a.first().ok_or("needs a size")?, &Ty::Int("usize"))?;
                        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el))), false);
                        self.use_ty(&st);
                        let v = self.fresh("win");
                        let (head, init) = if m == "windows" {
                            (format!("for (uint64_t {k} = 0; {k} + {base}_w <= {len}; {k}++)"), format!("{} {} = ({}){{ {} + {}, {}_w }}; ", cty(&st), v, cty(&st), ptr, k, base))
                        } else {
                            (format!("for (uint64_t {k} = 0; {k} < {len}; {k} += {base}_w)"), format!("{} {} = ({}){{ {} + {}, {len} - {k} < {base}_w ? {len} - {k} : {base}_w }}; ", cty(&st), v, cty(&st), ptr, k))
                        };
                        if rev {
                            return Err(".rev() on windows/chunks is not supported yet".into());
                        }
                        Ok(Source { setup: format!("{}uint64_t {}_w = {}; if (!{}_w) fl_panic(\"size must be non-zero\"); ", ptr_setup, base, w, base), head, init, elem: v, elem_ty: st })
                    }
                    ("into_iter" | "iter", Ty::Vec(el)) if matches!(self.raw(&self.expr_type_raw(r)), Ty::Rc(_)) => {
                        // a channel receiver (Rc<Vec<T>>): each step is a recv(); stop when it fails
                        let el = (**el).clone();
                        let rt = Ty::Res(Box::new(el.clone()), Box::new(Ty::Unit));
                        self.use_ty(&rt);
                        let brk = self.loops.last().map(|l| l.brk.clone()).ok_or("internal: channel loop")?;
                        let v = self.fresh("msg");
                        let vt = Ty::Vec(Box::new(el.clone()));
                        let init = format!("{el_t} {v}; {{ {vt}* __q = &{bc}; {rt} __r = {{ 0 }}; for (;;) {{ int __idle = __atomic_load_n(&fl_threads_running, __ATOMIC_SEQ_CST) == 0; fl_chan_acquire(); if (__q->len) {{ __r.u.ok = __q->p[0]; memmove(__q->p, __q->p + 1, (__q->len - 1) * sizeof *__q->p); __q->len--; fl_chan_release(); break; }} fl_chan_release(); if (__idle) {{ __r.tag = 1; break; }} sched_yield(); }} if (__r.tag) goto {brk}; {v} = __r.u.ok; }} ", el_t = cty(&el), vt = cty(&vt), rt = cty(&rt));
                        return Ok(Source { setup: String::new(), head: "for (;;)".into(), init, elem: v, elem_ty: el });
                    }
                    ("iter" | "iter_mut" | "into_iter", Ty::Vec(_) | Ty::Array(..)) | ("iter" | "iter_mut" | "into_iter", Ty::Ref(..)) => {
                        let (el, ptr_setup, ptr, len) = self.seq_view(&bc, &bt, lv, &base)?;
                        Ok(indexable(self, ptr_setup, ptr, len, el, mode))
                    }
                    ("into_iter" | "iter", Ty::Opt(inner)) => {
                        let ety = if mode == 0 { (**inner).clone() } else { Ty::Ref(inner.clone(), mode == 2) };
                        let v = self.fresh("ov");
                        let otc = cty(&self.deep_open_with(&Ty::Opt(inner.clone()), true)); let ecode = if mode == 0 { opt_val(&otc, &base) } else { format!("(&{})", opt_val(&otc, &base)) };
                        Ok(Source { setup: format!("{}; ", vdecl(&bt, &base, &bc)), head: format!("for (int {k} = {}; {k}; {k} = 0)", opt_is(&otc, &base)), init: format!("{} {} = {}; ", cty(&ety), v, ecode), elem: v, elem_ty: ety })
                    }
                    ("iter" | "iter_mut" | "into_iter" | "keys" | "values" | "values_mut" | "drain", Ty::Map(kt, vt, _)) => {
                        let mt = bt.clone();
                        let setup = if lv { format!("{}* {} = &{}; ", cty(&mt), base, bc) } else { format!("{0} {1}__v = {2}; {0}* {1} = &{1}__v; ", cty(&mt), base, bc) };
                        let (ety, ecode) = match (m.as_str(), mode) {
                            ("keys", _) => (Ty::Ref(kt.clone(), false), format!("(&{}->k[{}])", base, k)),
                            ("values", _) => (Ty::Ref(vt.clone(), false), format!("(&{}->v[{}])", base, k)),
                            ("values_mut", _) => (Ty::Ref(vt.clone(), true), format!("(&{}->v[{}])", base, k)),
                            (_, 0) => (Ty::Tuple(vec![(**kt).clone(), (**vt).clone()]), String::new()),
                            (_, mm) => (Ty::Tuple(vec![Ty::Ref(kt.clone(), false), Ty::Ref(vt.clone(), mm == 2)]), String::new()),
                        };
                        let ecode = if ecode.is_empty() {
                            self.use_ty(&ety);
                            if mode == 0 {
                                format!("(({}){{ .m_0 = {b}->k[{k}], .m_1 = {b}->v[{k}] }})", cty(&ety), b = base)
                            } else {
                                format!("(({}){{ .m_0 = &{b}->k[{k}], .m_1 = &{b}->v[{k}] }})", cty(&ety), b = base)
                            }
                        } else {
                            ecode
                        };
                        self.use_ty(&ety);
                        let head = if rev { format!("for (uint64_t {k} = {base}->len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}->len; {k}++)") };
                        let v = self.fresh("me");
                        let tail = if m == "drain" { format!("{}->len = 0; ", base) } else { String::new() };
                        let _ = tail;
                        Ok(Source { setup, head, init: format!("{} {} = {}; ", cty(&ety), v, ecode), elem: v, elem_ty: ety })
                    }
                    ("iter" | "into_iter", Ty::Set(kt, _)) => {
                        let st = bt.clone();
                        let setup = if lv { format!("{}* {} = &{}; ", cty(&st), base, bc) } else { format!("{0} {1}__v = {2}; {0}* {1} = &{1}__v; ", cty(&st), base, bc) };
                        let (ety, ecode) = if mode == 0 { ((**kt).clone(), format!("{}->k[{}]", base, k)) } else { (Ty::Ref(kt.clone(), false), format!("(&{}->k[{}])", base, k)) };
                        self.use_ty(&ety);
                        let head = if rev { format!("for (uint64_t {k} = {base}->len; {k}-- > 0; )") } else { format!("for (uint64_t {k} = 0; {k} < {base}->len; {k}++)") };
                        let v = self.fresh("se");
                        Ok(Source { setup, head, init: format!("{} {} = {}; ", cty(&ety), v, ecode), elem: v, elem_ty: ety })
                    }
                    ("intersection" | "difference" | "union" | "symmetric_difference", Ty::Set(kt, _)) => {
                        let st = bt.clone();
                        let p = self.map_helpers(&st)?;
                        let (oc, ot) = self.expr(a.first().ok_or("needs another set")?, None)?;
                        let (oc, ot) = self.deref_code(&oc, &ot);
                        self.unify(&st, &ot, m)?;
                        let setup = format!("{0} {1}__a = {2}; {0}* {1} = &{1}__a; {0} {1}__bv = {3}; {0}* {1}_b = &{1}__bv; ", cty(&st), base, bc, oc);
                        let ety = Ty::Ref(kt.clone(), false);
                        let v = self.fresh("so");
                        let cont = self.loops.last().map(|l| l.cont.clone()).unwrap_or_default();
                        let (head, init) = match m.as_str() {
                            "intersection" => (format!("for (uint64_t {k} = 0; {k} < {base}->len; {k}++)"), format!("{} {} = &{}->k[{}]; if ({}_find({}_b, {}) < 0) goto {}; ", cty(&ety), v, base, k, p, base, v, cont)),
                            "difference" => (format!("for (uint64_t {k} = 0; {k} < {base}->len; {k}++)"), format!("{} {} = &{}->k[{}]; if ({}_find({}_b, {}) >= 0) goto {}; ", cty(&ety), v, base, k, p, base, v, cont)),
                            "union" => (format!("for (uint64_t {k} = 0; {k} < {base}->len + {base}_b->len; {k}++)"), format!("{t} {v} = {k} < {b}->len ? &{b}->k[{k}] : &{b}_b->k[{k} - {b}->len]; if ({k} >= {b}->len && {p}_find({b}, {v}) >= 0) goto {cont}; ", t = cty(&ety), v = v, k = k, b = base, p = p, cont = cont)),
                            _ => (format!("for (uint64_t {k} = 0; {k} < {base}->len + {base}_b->len; {k}++)"), format!("{t} {v} = {k} < {b}->len ? &{b}->k[{k}] : &{b}_b->k[{k} - {b}->len]; if ({k} < {b}->len ? {p}_find({b}_b, {v}) >= 0 : {p}_find({b}, {v}) >= 0) goto {cont}; ", t = cty(&ety), v = v, k = k, b = base, p = p, cont = cont)),
                        };
                        Ok(Source { setup, head, init, elem: v, elem_ty: ety })
                    }
                    ("into_iter" | "by_ref", Ty::Named(n) | Ty::App(n, _)) if a.is_empty() && self.g.impls.contains(&(n.clone(), "Iterator".into())) => {
                        // a value of a type implementing Iterator (a stored range, a user iterator): call next() until None
                        if rev {
                            return Err(".rev() on a user iterator is not supported yet".into());
                        }
                        let t = bt.clone();
                        let (name, gargs) = self.resolve_method(&t, "next")?.ok_or("iterator without next()")?;
                        let it = self.fresh("it");
                        let brk = self.loops.last().map(|l| l.brk.clone()).ok_or("internal: iterator loop")?;
                        // by_ref on a place advances that place; otherwise the loop owns a copy
                        let (setup, place) = if m == "by_ref" && lv { (format!("{}* {} = &{}; ", cty(&t), it, bc), format!("(*{})", it)) } else { (format!("{} {} = {}; ", cty(&t), it, bc), it.clone()) };
                        self.scopes.push(vec![("__iter".into(), t.clone(), place.clone())]);
                        let r = self.call_fn_pub(&name, gargs, Some((place.clone(), t.clone(), true)), &[]);
                        self.scopes.pop();
                        let (call, ot) = r?;
                        let el = match self.resolve(&ot) {
                            Ty::Opt(x) => *x,
                            _ => return Err("next() must return an Option".into()),
                        };
                        let o = self.fresh("nx");
                        let i = self.fresh("i");
                        self.use_ty(&ot);
                        Ok(Source { setup, head: "for (;;)".into(), init: format!("{} {} = {}; if (!{}) goto {}; {} {} = {}; ", cty(&ot), o, call, opt_is(&cty(&ot), &o), brk, cty(&el), i, opt_val(&cty(&ot), &o)), elem: i, elem_ty: el })
                    }
                    (_, Ty::Var(_)) => Err("type annotations needed before iterating".into()),
                    (_, t) => Err(format!("cannot iterate over {} with .{}() yet", show(&self.deep(t)), m)),
                }
            }
            _ => Err("unsupported iterator source".into()),
        }
    }

    // (element type, setup, pointer expr, length expr) for Vec / array / slice values
    fn seq_view(&mut self, c: &str, t: &Ty, lv: bool, base: &str) -> R<(Ty, String, String, String)> {
        Ok(match self.resolve(t) {
            Ty::Vec(el) => {
                let vt = Ty::Vec(el.clone());
                if lv {
                    (*el, format!("{}* {} = &{}; ", cty(&vt), base, c), format!("{}->p", base), format!("{}->len", base))
                } else {
                    (*el, format!("{} {} = {}; ", cty(&vt), base, c), format!("{}.p", base), format!("{}.len", base))
                }
            }
            Ty::Array(el, n) => {
                let at = Ty::Array(el.clone(), n);
                if lv {
                    (*el, format!("{}* {} = &{}; ", cty(&at), base, c), format!("{}->a", base), n.to_string())
                } else {
                    (*el, format!("{} {} = {}; ", cty(&at), base, c), format!("{}.a", base), n.to_string())
                }
            }
            Ty::Ref(s, mu) if matches!(*s, Ty::Slice(_)) => {
                let Ty::Slice(el) = *s else { unreachable!() };
                let st = Ty::Ref(Box::new(Ty::Slice(el.clone())), mu);
                (*el, format!("{} {} = {}; ", cty(&st), base, c), format!("{}.p", base), format!("{}.len", base))
            }
            t => return Err(format!("cannot iterate over {}", show(&self.deep(&t)))),
        })
    }

    // a second cursor for zip: (setup, has-next condition, next element expr, element type)
    fn zip_source(&mut self, e: &Expr, rest: &mut Vec<(String, Vec<Expr>)>) -> R<(String, String, String, Ty)> {
        // an iterator object (or a user / lazy iterator): step it with next()
        let obj = match e {
            Expr::MCall(r, m, _, a) if matches!(m.as_str(), "into_iter" | "iter") && a.is_empty() && (self.iter_obj(r) || self.user_iter(r)) => Some((**r).clone()),
            _ if !is_chain(e) && (self.iter_obj(e) || self.user_iter(e)) => Some(e.clone()),
            _ if self.needs_lazy(e) => Some(e.clone()),
            // a chain with adapters (`b.iter().cloned()`): its items as an iterator object
            Expr::MCall(_, m, _, _) if ADAPTERS.contains(&m.as_str()) => Some(e.clone()),
            _ => None,
        };
        if let Some(o) = obj {
            let z = self.fresh("zo");
            // a borrowed iterator object (or a place) is stepped in place: the caller sees it advance
            if self.iter_obj(&o) {
                let (c, t) = self.expr(&o, None)?;
                let (pc, el) = match self.resolve(&t) {
                    Ty::Ref(i, _) => match self.resolve(&i) {
                        Ty::App(n, a) if n == "FlIter" => (c.clone(), a[0].clone()),
                        _ => (String::new(), Ty::Unit),
                    },
                    Ty::App(n, a) if n == "FlIter" && (is_lvalue(&o) || c.starts_with("(*")) => (format!("(&{})", c), a[0].clone()),
                    _ => (String::new(), Ty::Unit),
                };
                if !pc.is_empty() {
                    let (nx, _) = self.iter_helpers(&el)?;
                    let it = Ty::App("FlIter".into(), vec![el.clone()]);
                    let ot = Ty::Opt(Box::new(el.clone()));
                    return Ok((format!("{}* {z} = {}; {} {z}_o; ", cty(&it), pc, cty(&ot)), opt_is(&cty(&ot), &format!("{z}_o = {nx}({z})")), opt_val(&cty(&ot), &format!("{z}_o")), el));
                }
            }
            let (c, el) = self.iter_value(&o)?;
            let (nx, _) = self.iter_helpers(&el)?;
            let it = Ty::App("FlIter".into(), vec![el.clone()]);
            let ot = Ty::Opt(Box::new(el.clone()));
            return Ok((format!("{} {z} = {}; {} {z}_o; ", cty(&it), c, cty(&ot)), opt_is(&cty(&ot), &format!("{z}_o = {nx}(&{z})")), opt_val(&cty(&ot), &format!("{z}_o")), el));
        }
        let src = self.source(e, false, rest)?;
        // turn the source's for-head into a manual cursor
        let z = self.fresh("z");
        if let Expr::Range(..) = e {
            // ranges: head is `for (T k = lo; k < hi; k++)` or a flag form; use a counter with the same bounds
            let ety = src.elem_ty.clone();
            let c = cty(&ety);
            let (lo, hi) = match e {
                Expr::Range(lo, hi, incl) => {
                    let (lc, _) = self.expr(lo, Some(&ety))?;
                    let (hc, _) = self.expr(hi, Some(&ety))?;
                    (lc, if *incl { format!("({} + 1)", hc) } else { hc })
                }
                _ => unreachable!(),
            };
            return Ok((format!("{c} {z} = {lo}, {z}_e = {hi}; "), format!("{z} < {z}_e"), format!("{z}++"), ety));
        }
        // indexable sources: the head is `for (uint64_t k = 0; k < LEN; k++)`; reuse the setup and walk an index
        let len = src.head.split(" < ").nth(1).and_then(|s| s.split(';').next()).ok_or("zip over this source is not supported yet")?.to_string();
        let k_name = src.head.split("uint64_t ").nth(1).and_then(|s| s.split(' ').next()).ok_or("zip over this source is not supported yet")?.to_string();
        let init = src.init.clone();
        // the element expression reads index k_name; rebind it to our cursor
        let elem_expr = init.splitn(2, " = ").nth(1).map(|s| s.trim_end().trim_end_matches(';').to_string()).ok_or("zip source")?;
        let elem_expr = elem_expr.replace(&format!("[{}]", k_name), &format!("[{}++]", z));
        Ok((format!("{}uint64_t {} = 0; ", src.setup, z), format!("{} < {}", z, len), elem_expr, src.elem_ty))
    }

    // terminal: (before loop, per element, after loop (the value), result type)
    fn terminal(&mut self, term: &Terminal, elem: &str, ety: &Ty, _cont: &str, brk: &str, expect: Option<&Ty>) -> R<(String, String, String, Ty)> {
        match term {
            Terminal::For(_, p, b) => {
                let (_, binds) = self.pat_test(p, elem, ety, false, true)?;
                let mut pre = String::new();
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &code)));
                    self.decl_depth.insert(cn.clone(), self.loop_depth);
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                let (bc, _) = self.block(b, None)?;
                // the element's destructors run at the end of each iteration (unless the body moved it)
                let mut drops = String::new();
                if matches!(p, Pat::Wild) {
                    drops = self.drop_glue(elem, ety)?;
                } else {
                    let scope = self.scopes.last().cloned().unwrap_or_default();
                    for (_, bt, cn) in scope.iter().rev() {
                        if !self.moved.contains_key(cn) {
                            drops.push_str(&self.drop_glue(cn, bt)?);
                        }
                    }
                }
                Ok((String::new(), format!("{}{}; {}", pre, bc, drops), String::new(), Ty::Unit))
            }
            Terminal::Extend(target, el) => {
                self.unify(el, ety, "extend")?;
                let vt = Ty::Vec(Box::new(el.clone()));
                let t = self.fresh("ext");
                Ok((format!("{}* {} = &{}; ", cty(&vt), t, target), format!("{0}->p = fl_grow({0}->p, &{0}->cap, {0}->len + 1, sizeof *{0}->p); {0}->p[{0}->len++] = {1};", t, elem), String::new(), Ty::Unit))
            }
            Terminal::Method(m, args, targs) => {
                let acc = self.fresh("acc");
                let deref_elem = |x: &Self| -> (String, Ty) { x.deref_code(elem, ety) };
                match (m.as_str(), args.len()) {
                    ("collect", 0) => {
                        let target = targs.first().cloned().or_else(|| expect.cloned()).map(|t| self.resolve(&t));
                        match target {
                            Some(Ty::String) => {
                                let (e, et) = deref_elem(self);
                                let push = match self.resolve(&et) {
                                    Ty::Char => format!("fl_str_push(&{}, {});", acc, e),
                                    Ty::Str => format!("{{ fl_str __t = {}; fl_str_push_str(&{}, __t.p, __t.len); }}", e, acc),
                                    Ty::String => format!("fl_str_push_str(&{0}, ({1}).p, ({1}).len);", acc, e),
                                    t => return Err(format!("cannot collect {} into a String", show(&self.deep(&t)))),
                                };
                                Ok((format!("fl_string {} = fl_str_from(\"\", 0); ", acc), push, format!("{};", acc), Ty::String))
                            }
                            Some(Ty::Vec(el)) => {
                                self.unify(&el, ety, "collect")?;
                                let vt = Ty::Vec(el.clone());
                                self.use_ty(&vt);
                                Ok((format!("{} {} = {{ 0 }}; ", cty(&vt), acc), format!("{0}.p = fl_grow({0}.p, &{0}.cap, {0}.len + 1, sizeof *{0}.p); {0}.p[{0}.len++] = {1};", acc, elem), format!("{};", acc), vt))
                            }
                            Some(mt @ Ty::Map(..)) | Some(mt @ Ty::Set(..)) => {
                                let p = self.map_helpers(&mt)?;
                                let put = match &mt {
                                    Ty::Map(k, v, _) => {
                                        self.unify(&Ty::Tuple(vec![(**k).clone(), (**v).clone()]), ety, "collect")?;
                                        format!("{{ int __x; {}_put(&{}, ({}).m_0, ({}).m_1, &__x); }}", p, acc, elem, elem)
                                    }
                                    Ty::Set(k, _) => {
                                        self.unify(k, ety, "collect")?;
                                        format!("{{ int __x; {}_put(&{}, {}, 0, &__x); }}", p, acc, elem)
                                    }
                                    _ => unreachable!(),
                                };
                                self.use_ty(&mt);
                                Ok((format!("{} {} = {{ 0 }}; ", cty(&mt), acc), put, format!("{};", acc), mt))
                            }
                            Some(Ty::Var(_)) | None => {
                                let vt = Ty::Vec(Box::new(ety.clone()));
                                if let Some(t) = target {
                                    self.unify(&t, &vt, "collect")?;
                                }
                                self.use_ty(&vt);
                                Ok((format!("{} {} = {{ 0 }}; ", cty(&vt), acc), format!("{0}.p = fl_grow({0}.p, &{0}.cap, {0}.len + 1, sizeof *{0}.p); {0}.p[{0}.len++] = {1};", acc, elem), format!("{};", acc), vt))
                            }
                            Some(ot @ (Ty::Opt(_) | Ty::Res(..))) => {
                                // collect::<Option<Vec<T>>>() / collect::<Result<Vec<T>, E>>(): stop at the first None / Err
                                let (inner, err) = match &ot {
                                    Ty::Opt(i) => ((**i).clone(), None),
                                    Ty::Res(i, e) => ((**i).clone(), Some((**e).clone())),
                                    _ => unreachable!(),
                                };
                                let el = match self.resolve(&inner) {
                                    Ty::Vec(e) => *e,
                                    Ty::Var(_) => {
                                        let e = self.new_var();
                                        self.unify(&inner, &Ty::Vec(Box::new(e.clone())), "collect")?;
                                        e
                                    }
                                    t => return Err(format!("cannot collect into {} of {} yet", show(&self.deep(&ot)), show(&self.deep(&t)))),
                                };
                                let item = match &err {
                                    None => Ty::Opt(Box::new(el.clone())),
                                    Some(e) => Ty::Res(Box::new(el.clone()), Box::new(e.clone())),
                                };
                                self.unify(&item, ety, "collect")?;
                                let vt = Ty::Vec(Box::new(el.clone()));
                                let rt = match &err {
                                    None => Ty::Opt(Box::new(vt.clone())),
                                    Some(e) => Ty::Res(Box::new(vt.clone()), Box::new(e.clone())),
                                };
                                self.use_ty(&vt);
                                self.use_ty(&rt);
                                self.use_ty(&item);
                                let push = |v: &str| format!("{0}.p = fl_grow({0}.p, &{0}.cap, {0}.len + 1, sizeof *{0}.p); {0}.p[{0}.len++] = {1};", acc, v);
                                let (pre, per, after) = match &err {
                                    None => (
                                        format!("{} {} = {{ 0 }}; bool {}_f = 0; ", cty(&vt), acc, acc),
                                        format!("if (!{0}) {{ {1}_f = 1; goto {2}; }} {3}", opt_is(&cty(&self.deep_open_with(&item, true)), elem), acc, brk, push(&opt_val(&cty(&self.deep_open_with(&item, true)), elem))),
                                        format!("({1}_f ? {0} : {2});", opt_none(&cty(&rt)), acc, opt_some(&cty(&rt), &acc)),
                                    ),
                                    Some(e) => (
                                        format!("{} {} = {{ 0 }}; bool {}_f = 0; {} {}_e; ", cty(&vt), acc, acc, fty(e), acc),
                                        format!("if (({0}).tag) {{ {1}_f = 1; {1}_e = ({0}).u.err; goto {2}; }} {3}", elem, acc, brk, push(&format!("({}).u.ok", elem))),
                                        format!("({1}_f ? ({0}){{ .tag = 1, .u.err = {1}_e }} : ({0}){{ .tag = 0, .u.ok = {1} }});", cty(&rt), acc),
                                    ),
                                };
                                Ok((pre, per, after, rt))
                            }
                            Some(t) => Err(format!("cannot collect into {} yet", show(&self.deep(&t)))),
                        }
                    }
                    ("sum" | "product", 0) => {
                        let (e, et) = deref_elem(self);
                        let t = targs.first().cloned().or_else(|| expect.cloned()).map(|t| self.resolve(&t)).filter(|t| t.is_num()).unwrap_or_else(|| self.resolve(&et));
                        self.unify(&t, &et, m)?;
                        let t = self.resolve(&t);
                        let (init, op) = if m == "sum" { ("0", "+") } else { ("1", "*") };
                        let upd = if t.is_int() && signed(&t) { format!("{0} = ({1})((uint64_t){0} {2} (uint64_t)({3}));", acc, cty(&t), op, e) } else { format!("{0} = ({1})({0} {2} ({3}));", acc, cty(&t), op, e) };
                        Ok((format!("{} {} = {}; ", cty(&t), acc, init), upd, format!("{};", acc), t))
                    }
                    ("count", 0) => Ok((format!("uint64_t {} = 0; ", acc), format!("{}++;", acc), format!("{};", acc), Ty::Int("usize"))),
                    ("next", 0) => {
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&ot), acc), format!("{0} = {1}; goto {2};", acc, opt_some(&cty(&ot), elem), brk), format!("{};", acc), ot))
                    }
                    ("last", 0) => {
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&ot), acc), format!("{0} = {1};", acc, opt_some(&cty(&ot), elem)), format!("{};", acc), ot))
                    }
                    ("nth", 1) => {
                        let (n, _) = self.expr_coerce(&args[0], &Ty::Int("usize"))?;
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        Ok((format!("{} {} = {{ 0 }}; uint64_t {}_n = {}; ", cty(&ot), acc, acc, n), format!("if (!{0}_n--) {{ {0} = {1}; goto {2}; }}", acc, opt_some(&cty(&ot), elem), brk), format!("{};", acc), ot))
                    }
                    ("min" | "max", 0) => {
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        let cmp = self.cmp_code(elem, &opt_val(&cty(&ot), &acc), ety)?;
                        let better = if m == "max" { format!("({}) >= 0", cmp) } else { format!("({}) < 0", cmp) };
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&ot), acc), format!("if (!{3} || {1}) {{ {0} = {2}; }}", acc, better, opt_some(&cty(&ot), elem), opt_is(&cty(&ot), &acc)), format!("{};", acc), ot))
                    }
                    ("min_by_key" | "max_by_key", 1) => {
                        let f = self.callable(&args[0])?;
                        let (k, kt) = self.invoke(&f, vec![(format!("(&{})", elem), Ty::Ref(Box::new(ety.clone()), false))])?;
                        let kt = self.deep(&kt);
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        self.use_ty(&kt);
                        let cmp = self.cmp_code("__k", &format!("{}_k", acc), &kt)?;
                        let better = if m == "max_by_key" { format!("({}) >= 0", cmp) } else { format!("({}) < 0", cmp) };
                        Ok((format!("{} {} = {{ 0 }}; {} {}_k; ", cty(&ot), acc, cty(&kt), acc), format!("{{ {3} __k = {4}; if (!{5} || {1}) {{ {0} = {2}; {0}_k = __k; }} }}", acc, better, opt_some(&cty(&ot), elem), cty(&kt), k, opt_is(&cty(&ot), &acc)), format!("{};", acc), ot))
                    }
                    ("min_by" | "max_by", 1) => {
                        let f = self.callable(&args[0])?;
                        let rt = Ty::Ref(Box::new(ety.clone()), false);
                        let (o, _) = self.invoke(&f, vec![(format!("(&{})", elem), rt.clone()), (format!("(&{})", opt_val(&cty(&Ty::Opt(Box::new(ety.clone()))), &acc)), rt)])?;
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        let better = if m == "max_by" { format!("({}).tag != 0", o) } else { format!("({}).tag == 0", o) };
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&ot), acc), format!("if (!{3} || {1}) {{ {0} = {2}; }}", acc, better, opt_some(&cty(&ot), elem), opt_is(&cty(&ot), &acc)), format!("{};", acc), ot))
                    }
                    ("any" | "all", 1) => {
                        let f = self.callable(&args[0])?;
                        let (c, _) = self.invoke(&f, vec![(elem.to_string(), ety.clone())])?;
                        if m == "any" {
                            Ok((format!("bool {} = 0; ", acc), format!("if ({}) {{ {} = 1; goto {}; }}", c, acc, brk), format!("{};", acc), Ty::Bool))
                        } else {
                            Ok((format!("bool {} = 1; ", acc), format!("if (!({})) {{ {} = 0; goto {}; }}", c, acc, brk), format!("{};", acc), Ty::Bool))
                        }
                    }
                    ("position", 1) => {
                        let f = self.callable(&args[0])?;
                        let (c, _) = self.invoke(&f, vec![(elem.to_string(), ety.clone())])?;
                        let ot = Ty::Opt(Box::new(Ty::Int("usize")));
                        self.use_ty(&ot);
                        Ok((format!("{} {} = {{ 0 }}; uint64_t {}_i = 0; ", cty(&ot), acc, acc), format!("if ({1}) {{ {0} = {3}; goto {2}; }} {0}_i++;", acc, c, brk, opt_some(&cty(&ot), &format!("{}_i", acc))), format!("{};", acc), ot))
                    }
                    ("find", 1) => {
                        let f = self.callable(&args[0])?;
                        let (c, _) = self.invoke(&f, vec![(format!("(&{})", elem), Ty::Ref(Box::new(ety.clone()), false))])?;
                        let ot = Ty::Opt(Box::new(ety.clone()));
                        self.use_ty(&ot);
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&ot), acc), format!("if ({1}) {{ {0} = {2}; goto {3}; }}", acc, c, opt_some(&cty(&ot), elem), brk), format!("{};", acc), ot))
                    }
                    ("find_map", 1) => {
                        let f = self.callable(&args[0])?;
                        let (c, t) = self.invoke(&f, vec![(elem.to_string(), ety.clone())])?;
                        let t = self.resolve(&t);
                        self.use_ty(&t);
                        Ok((format!("{} {} = {{ 0 }}; ", cty(&t), acc), format!("{0} = {1}; if ({3}) goto {2};", acc, c, brk, opt_is(&cty(&t), &acc)), format!("{};", acc), t))
                    }
                    ("fold", 2) => {
                        let (init, it) = self.expr(&args[0], expect)?;
                        let f = self.callable(&args[1])?;
                        let (c, t) = self.invoke(&f, vec![(acc.clone(), it.clone()), (elem.to_string(), ety.clone())])?;
                        self.unify(&it, &t, "fold")?;
                        Ok((format!("{} {} = {}; ", cty(&it), acc, init), format!("{} = {};", acc, c), format!("{};", acc), it))
                    }
                    ("for_each", 1) => {
                        let f = self.callable(&args[0])?;
                        let (c, _) = self.invoke(&f, vec![(elem.to_string(), ety.clone())])?;
                        Ok((String::new(), format!("{};", c), String::new(), Ty::Unit))
                    }
                    ("try_fold", 2) => {
                        // the closure returns Option<B> or Result<B, E>: the first None / Err ends the fold with it
                        let (init, it) = self.expr(&args[0], None)?;
                        let f = self.callable(&args[1])?;
                        let (c, t) = self.invoke(&f, vec![(format!("{}_v", acc), it.clone()), (elem.to_string(), ety.clone())])?;
                        let t = self.resolve(&t);
                        self.use_ty(&t);
                        let tc = cty(&t);
                        let (ok_of, failed, value) = match &t {
                            Ty::Opt(b) => {
                                self.unify(&it, b, "try_fold")?;
                                (opt_some(&tc, &format!("{}_v", acc)), opt_is(&tc, &format!("{}_r", acc)), opt_val(&tc, &format!("{}_r", acc)))
                            }
                            Ty::Res(b, _) => {
                                self.unify(&it, b, "try_fold")?;
                                (format!("(({}){{ .tag = 0, .u.ok = {}_v }})", tc, acc), format!("!{}_r.tag", acc), format!("{}_r.u.ok", acc))
                            }
                            other => return Err(format!("try_fold's closure must return an Option or a Result, found {}", show(other))),
                        };
                        let pre = format!("{} {acc}_v = {}; {tc} {acc} = {{ 0 }}; int {acc}_bad = 0; ", cty(&it), init);
                        let per = format!("{{ {tc} {acc}_r = {c}; if (!({failed})) {{ {acc} = {acc}_r; {acc}_bad = 1; goto {brk}; }} {acc}_v = {value}; }}");
                        Ok((pre, per, format!("({acc}_bad ? {acc} : {ok_of});"), t))
                    }
                    (m, n) => Err(format!("iterator method .{}() with {} argument(s) is not supported yet", m, n)),
                }
            }
        }
    }
}

pub enum Terminal {
    For(Option<String>, Pat, Block),
    Method(String, Vec<Expr>, Vec<Ty>),
    Extend(String, Ty),
}

pub fn plain_spec() -> Spec {
    Spec { debug: false, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false, ..Default::default() }
}

// names an expression mentions (for closure captures); over-approximates, which is harmless
pub fn free_vars(e: &Expr, out: &mut Vec<String>) {
    let mut fmt_names = |f: &str, out: &mut Vec<String>| {
        let b: Vec<char> = f.chars().collect();
        let mut i = 0;
        while i < b.len() {
            if b[i] == '{' && i + 1 < b.len() && b[i + 1] != '{' {
                let st = i + 1;
                let mut j = st;
                while j < b.len() && (b[j].is_alphanumeric() || b[j] == '_') {
                    j += 1;
                }
                if j > st && !b[st].is_ascii_digit() {
                    out.push(b[st..j].iter().collect());
                }
                i = j;
            } else {
                i += 1;
            }
        }
    };
    let blk = |b: &Block, out: &mut Vec<String>| {
        for s in &b.stmts {
            match s {
                Stmt::Let(_, _, Some(x)) | Stmt::Expr(x) => free_vars(x, out),
                Stmt::LetElse(_, _, x, eb) => {
                    free_vars(x, out);
                    free_vars(&Expr::Block(eb.clone()), out);
                }
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            free_vars(t, out);
        }
    };
    match e {
        Expr::Var(n) => out.push(n.clone()),
        Expr::Bin(_, a, b) | Expr::Assign(_, a, b) | Expr::Index(a, b) | Expr::Range(a, b, _) | Expr::VecRep(a, b) => {
            free_vars(a, out);
            free_vars(b, out);
        }
        Expr::Un(_, a) | Expr::Field(a, _) | Expr::Try(a) | Expr::Ref(_, a) | Expr::Deref(a) | Expr::Cast(a, _) | Expr::Repeat(a, _) => free_vars(a, out),
        Expr::Call(n, _, a) => {
            out.push(n.clone());
            a.iter().for_each(|x| free_vars(x, out));
        }
        Expr::CallE(f, a) => {
            free_vars(f, out);
            a.iter().for_each(|x| free_vars(x, out));
        }
        Expr::MCall(r, _, _, a) => {
            free_vars(r, out);
            a.iter().for_each(|x| free_vars(x, out));
        }
        Expr::Tuple(v) | Expr::Array(v) | Expr::VecLit(v) | Expr::Macro(_, v) => v.iter().for_each(|x| free_vars(x, out)),
        Expr::StructLit(_, fs) => fs.iter().for_each(|(_, x)| free_vars(x, out)),
        Expr::Closure(_, b) => free_vars(b, out),
        Expr::If(c, t, el) => {
            free_vars(c, out);
            blk(t, out);
            if let Some(x) = el {
                free_vars(x, out);
            }
        }
        Expr::IfLet(_, c, t, el) => {
            free_vars(c, out);
            blk(t, out);
            if let Some(x) = el {
                free_vars(x, out);
            }
        }
        Expr::While(_, c, b) | Expr::WhileLet(_, _, c, b) | Expr::For(_, _, c, b) => {
            free_vars(c, out);
            blk(b, out);
        }
        Expr::Loop(_, b) | Expr::Block(b) => blk(b, out),
        Expr::Match(sc, arms) => {
            free_vars(sc, out);
            for (_, g, b) in arms {
                if let Some(g) = g {
                    free_vars(g, out);
                }
                free_vars(b, out);
            }
        }
        Expr::Return(Some(x)) | Expr::Break(_, Some(x)) => free_vars(x, out),
        Expr::Print(_, f, a) | Expr::Format(f, a) => {
            fmt_names(f, out);
            a.iter().for_each(|x| free_vars(x, out));
        }
        Expr::Write(t, _, f, a) => {
            free_vars(t, out);
            fmt_names(f, out);
            a.iter().for_each(|x| free_vars(x, out));
        }
        _ => {}
    }
}

pub fn pat_names(p: &Pat) -> Vec<String> {
    match p {
        Pat::Bind(n) | Pat::RefBind(n, _) => vec![n.clone()],
        Pat::Rest(Some(n)) => vec![n.trim_start_matches("&mut ").trim_start_matches('&').to_string()],
        Pat::At(n, q) => std::iter::once(n.trim_start_matches("&mut ").trim_start_matches('&').to_string()).chain(pat_names(q)).collect(),
        Pat::Tuple(ps) | Pat::Or(ps) | Pat::Variant(_, ps) | Pat::Slice(ps) => ps.iter().flat_map(pat_names).collect(),
        Pat::Struct(_, fs, _) => fs.iter().flat_map(|(_, p)| pat_names(p)).collect(),
        Pat::Ref(p) => pat_names(p),
        _ => vec![],
    }
}

// bind the generic parameters of an impl target pattern (Vec<T>, Pair<A, B>, T) against an actual type
// does a type mention the generic parameter `p`?
fn mentions_param(t: &Ty, p: &str) -> bool {
    format!("{:?}", t).contains(&format!("Param({:?})", p))
}

pub fn match_ty(pat: &Ty, actual: &Ty, map: &mut HashMap<String, Ty>) {
    match (pat, actual) {
        (Ty::Param(p), a) => {
            map.entry(p.clone()).or_insert_with(|| a.clone());
        }
        (Ty::App(_, ps), Ty::App(_, a)) | (Ty::Tuple(ps), Ty::Tuple(a)) => {
            for (p, x) in ps.iter().zip(a) {
                match_ty(p, x, map);
            }
        }
        (Ty::Vec(p), Ty::Vec(a)) | (Ty::Opt(p), Ty::Opt(a)) | (Ty::Boxed(p), Ty::Boxed(a)) | (Ty::Rc(p), Ty::Rc(a)) | (Ty::Weak(p), Ty::Weak(a)) | (Ty::Slice(p), Ty::Slice(a)) | (Ty::Array(p, _), Ty::Array(a, _)) | (Ty::Ref(p, _), Ty::Ref(a, _)) | (Ty::Ptr(p, _), Ty::Ptr(a, _)) => match_ty(p, a, map),
        (Ty::Res(p, q), Ty::Res(a, b)) | (Ty::Map(p, q, _), Ty::Map(a, b, _)) => {
            match_ty(p, a, map);
            match_ty(q, b, map);
        }
        // [T; N] against a concrete array: N is its length
        (Ty::ArrayN(p, n), Ty::Array(a, k)) => {
            match_ty(p, a, map);
            match_ty(n, &Ty::Named(format!("#{}", k)), map);
        }
        (Ty::ArrayN(p, n), Ty::ArrayN(a, k)) => {
            match_ty(p, a, map);
            match_ty(n, k, map);
        }
        _ => {}
    }
}

// whether a raw pointer's pointee is known to be zero-sized (so pointer arithmetic leaves the address alone)
fn rust_zst(fx: &Fx, t: &Ty) -> bool {
    let t = fx.deep(t);
    if has_var(&t) {
        return false;
    }
    matches!(t, Ty::Unit) || matches!(rust_layout(&t, fx.g), Some((0, _, _)))
}

// C code that computes an address (`&x`, `(&x)`): a value, not a place, so its own address needs a temporary
pub fn addr_expr(c: &str) -> bool {
    let t = c.trim_start_matches('(');
    t.starts_with('&') && !t.starts_with("&&")
}

thread_local! {
    // the debug builder chain being finished ends in finish_non_exhaustive()
    static DEBUG_NON_EXHAUSTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// the C stream behind std's handles and their locks (`io::stderr().lock()` writes to stderr)
pub fn std_stream(n: &str) -> Option<&'static str> {
    match n {
        "Stdin" | "StdinLock" => Some("stdin"),
        "Stdout" | "StdoutLock" => Some("stdout"),
        "Stderr" | "StderrLock" => Some("stderr"),
        "FlIoSink" => Some("fl_devnull()"),
        _ => None,
    }
}

impl<'a> Fx<'a> {
    fn dbg_builder_new(&mut self, recv: &Expr, m: &str, args: &[Expr]) -> R<Option<(String, Ty)>> {
        let Some(ft) = self.peek_ty(recv) else { return Ok(None) };
        let fmt = match self.deep(&ft) {
            Ty::Formatter => true,
            Ty::Ref(i, _) => matches!(*i, Ty::Formatter) || matches!(&*i, Ty::Ref(j, _) if matches!(**j, Ty::Formatter)),
            _ => false,
        };
        if !fmt {
            return Ok(None);
        }
        let (fc, ft) = self.expr(recv, None)?;
        let (fc, _) = self.deref_code(&fc, &ft);
        let k = match m { "debug_struct" => 0, "debug_tuple" => 1, "debug_list" => 2, _ => 3 };
        let name = if k <= 1 { self.flstr_arg(args.first())? } else { "((fl_str){ \"\", 0 })".to_string() };
        let t = Ty::Named("FlDbgB".into());
        self.use_ty(&t);
        Ok(Some((format!("({{ FILE* __df = {}; fl_str __dn = {}; fwrite(__dn.p, 1, __dn.len, __df); ({}){{ .m_f = (uint64_t)(uintptr_t)__df, .m_n = 0, .m_k = {} }}; }})", fc, name, cty(&t), k), t)))
    }

    fn dbg_builder_step(&mut self, recv: &Expr, m: &str, args: &[Expr]) -> R<(String, Ty)> {
        let (rc, rt) = self.expr(recv, None)?;
        let bt = Ty::Named("FlDbgB".into());
        let ptr = match self.deep(&rt) {
            Ty::Ref(..) => rc.clone(),
            _ if is_lvalue(recv) => format!("(&{})", rc),
            _ => format!("({{ static __thread {} __tb; __tb = {}; &__tb; }})", cty(&bt), rc),
        };
        let pre = "FILE* __df = (FILE*)(uintptr_t)__b->m_f;";
        let open = "static const char* __op[] = { \" { \", \"(\", \"[\", \"{\" };";
        match (m, args.len()) {
            ("field" | "entry", 1 | 2) => {
                let mut parts = vec![format!("{} {} fputs(__b->m_n ? \", \" : __op[__b->m_k], __df);", pre, open)];
                if args.len() == 2 {
                    let k = self.flstr_arg(Some(&args[0]))?;
                    parts.push(format!("{{ fl_str __fk = {}; fwrite(__fk.p, 1, __fk.len, __df); fputs(\": \", __df); }}", k));
                }
                let (vc, vt) = self.expr(args.last().unwrap(), None)?;
                let (vc, vt) = self.deref_code(&vc, &vt);
                let tmp = self.fresh("dv");
                let d = self.debug_code(&tmp, &vt, "__df")?;
                if matches!(self.deep(&vt), Ty::Unit) {
                    parts.push(format!("{{ (void)({}); {} }}", vc, d));
                } else {
                    parts.push(format!("{{ {} {} = {}; {} }}", cty(&self.deep(&vt)), tmp, vc, d));
                }
                let rty = Ty::Ref(Box::new(bt.clone()), true);
                Ok((format!("({{ {}* __b = {}; {} __b->m_n++; __b; }})", cty(&bt), ptr, parts.join(" ")), rty))
            }
            ("finish" | "finish_non_exhaustive", 0) => {
                let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("FmtError".into())));
                self.use_ty(&rt);
                let ne = m == "finish_non_exhaustive";
                let close = "static const char* __cl[] = { \" }\", \")\", \"]\", \"}\" };";
                let body = if ne {
                    format!("{} {} fputs(__b->m_n ? \", ..\" : (__b->m_k == 0 ? \" {{ ..\" : \"(..\"), __df); fputs(__cl[__b->m_k], __df);", pre, close)
                } else {
                    format!("{} {} if (__b->m_n) fputs(__cl[__b->m_k], __df); else if (__b->m_k == 2) fputs(\"[]\", __df); else if (__b->m_k == 3) fputs(\"{{}}\", __df);", pre, close)
                };
                Ok((format!("({{ {}* __b = {}; {} ({}){{ .tag = 0 }}; }})", cty(&bt), ptr, body, cty(&rt)), rt))
            }
            _ => Err(format!("no method `{}` with {} argument(s) on a Debug builder", m, args.len())),
        }
    }
}

thread_local! {
    static VIA_TRAIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static STD_FROM_OK: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}
