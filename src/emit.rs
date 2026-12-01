// Type checking and C emission, one function (or one generic instance) at a time. Each unit's C text depends only
// on its own body and the declarations it uses, which is what makes function-level caching sound.

use crate::syntax::*;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub type R<T> = Result<T, String>;

pub struct StructDef {
    pub union: bool,
    pub copy: bool,
    pub generics: Vec<String>,
    pub fields: Vec<(String, Ty)>,
    pub tuple: bool,
}

pub struct EnumDef {
    pub discrs: Vec<i64>,
    pub copy: bool,
    pub generics: Vec<String>,
    pub variants: Vec<(String, Vec<(String, Ty)>, bool)>,
}

// the crate's name (the source file's stem), for std::any::type_name
pub static CRATE_NAME: std::sync::OnceLock<String> = std::sync::OnceLock::new();
// a library crate (`flint check`): no `fn main` is required
pub static LIB_MODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

// a type written the way std::any::type_name spells it
pub fn rust_type_name(g: &Globals, t: &Ty) -> String {
    fn go(g: &Globals, t: &Ty, rb: &mut std::vec::IntoIter<bool>) -> String {
        let cr = CRATE_NAME.get().map(|s| s.as_str()).unwrap_or("main");
        match t {
            Ty::Int(n) if n.starts_with('?') => "i32".into(),
            Ty::Float(n) if n.starts_with('?') => "f64".into(),
            Ty::Int(n) | Ty::Float(n) => n.to_string(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Str => if rb.next() == Some(true) { "&'_ str".into() } else { "&str".into() },
            Ty::Unit => "()".into(),
            Ty::Never => "!".into(),
            Ty::Closure(id) if *id >= GLOBAL_CLOSURE && !g.closure_defs.borrow()[*id - GLOBAL_CLOSURE].name.is_empty() => g.closure_defs.borrow()[*id - GLOBAL_CLOSURE].name.clone(),
            Ty::String => "alloc::string::String".into(),
            Ty::Vec(i) => format!("alloc::vec::Vec<{}>", go(g, i, rb)),
            Ty::Opt(i) => format!("core::option::Option<{}>", go(g, i, rb)),
            Ty::Res(a, b) => format!("core::result::Result<{}, {}>", go(g, a, rb), go(g, b, rb)),
            Ty::Boxed(i) => format!("alloc::boxed::Box<{}>", go(g, i, rb)),
            Ty::Rc(i) => format!("alloc::rc::Rc<{}>", go(g, i, rb)),
            Ty::Weak(i) => format!("alloc::rc::Weak<{}>", go(g, i, rb)),
            Ty::Ref(i, m) => {
                let lb = if rb.next() == Some(true) { "'_ " } else { "" };
                let mm = if *m { "mut " } else { "" };
                match &**i {
                    Ty::Slice(e) => format!("&{}{}[{}]", lb, mm, go(g, e, rb)),
                    _ => format!("&{}{}{}", lb, mm, go(g, i, rb)),
                }
            }
            Ty::Ptr(i, m) => format!("*{} {}", if *m { "mut" } else { "const" }, go(g, i, rb)),
            Ty::Slice(e) => format!("[{}]", go(g, e, rb)),
            Ty::Tuple(ts) if ts.len() == 1 => format!("({},)", go(g, &ts[0], rb)),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(|x| go(g, x, rb)).collect::<Vec<_>>().join(", ")),
            Ty::Array(e, n) => format!("[{}; {}]", go(g, e, rb), n),
            Ty::Dyn(d) => {
                let (base, targs) = crate::syntax::DYN_SPECS.lock().unwrap().iter().find(|s| &s.0 == d).map(|s| (s.1.clone(), s.2.clone())).unwrap_or_else(|| (d.clone(), vec![]));
                let binds = crate::syntax::DYN_BINDS.lock().unwrap().get(d).cloned().unwrap_or_default();
                let n_life = crate::syntax::LIFE_ARITY.lock().unwrap().get(&base).copied().unwrap_or(0);
                let path = crate::syntax::ITEM_TYPE_PATH.lock().unwrap().get(&base).cloned().unwrap_or_else(|| base.clone());
                let mut parts: Vec<String> = vec!["'_".into(); n_life];
                parts.extend(targs.iter().map(|x| go(g, x, rb)));
                parts.extend(binds.iter().map(|(bn, bt)| format!("{} = {}", bn, go(g, bt, rb))));
                if parts.is_empty() {
                    format!("dyn {}::{}", cr, path)
                } else {
                    format!("dyn {}::{}<{}>", cr, path, parts.join(", "))
                }
            }
            Ty::Named(n) if n == "__tn_str" => "str".into(),
            Ty::Named(n) if n.starts_with('#') => n[1..].to_string(),
            Ty::Named(n) if n == "Ordering" && !g.enums.get(n).map_or(false, |e| e.variants.len() != 3) => "core::cmp::Ordering".into(),
            Ty::Named(n) => {
                let path = crate::syntax::ITEM_TYPE_PATH.lock().unwrap().get(n).cloned().unwrap_or_else(|| n.clone());
                let n_life = crate::syntax::LIFE_ARITY.lock().unwrap().get(n).copied().unwrap_or(0);
                if n_life > 0 {
                    format!("{}::{}<{}>", cr, path, vec!["'_"; n_life].join(", "))
                } else {
                    format!("{}::{}", cr, path)
                }
            }
            Ty::App(n, a) if n == "__tn_Cow" && a.len() == 1 => format!("alloc::borrow::Cow<'_, {}>", go(g, &a[0], rb)),
            Ty::App(n, a) => {
                let path = crate::syntax::ITEM_TYPE_PATH.lock().unwrap().get(n).cloned().unwrap_or_else(|| n.clone());
                let n_life = crate::syntax::LIFE_ARITY.lock().unwrap().get(n).copied().unwrap_or(0);
                let mut parts: Vec<String> = vec!["'_".into(); n_life];
                parts.extend(a.iter().map(|x| go(g, x, rb)));
                format!("{}::{}<{}>", cr, path, parts.join(", "))
            }
            Ty::Map(k, v, so) => format!("{}<{}, {}>", if *so { "alloc::collections::btree::map::BTreeMap" } else { "std::collections::hash::map::HashMap" }, go(g, k, rb), go(g, v, rb)),
            Ty::Set(k, so) => format!("{}<{}>", if *so { "alloc::collections::btree::set::BTreeSet" } else { "std::collections::hash::set::HashSet" }, go(g, k, rb)),
            Ty::FnPtr(a, r, hr) => {
                if let Some(nm) = crate::syntax::fn_item_name(*hr) {
                    return if nm.starts_with("core::") || nm.starts_with("alloc::") || nm.starts_with("std::") { nm } else { format!("{}::{}", cr, nm) };
                }
                if *hr != 0 {
                    let flags: Vec<bool> = crate::syntax::HR_TAGS.lock().unwrap().get((*hr - 1) as usize).map(|sig| {
                        let bs = sig.as_bytes();
                        let mut out = Vec::new();
                        for (i, &b) in bs.iter().enumerate() {
                            if b == b'&' {
                                out.push(bs.get(i + 1) == Some(&b'^'));
                            }
                        }
                        out
                    }).unwrap_or_default();
                    let mut it = flags.into_iter();
                    let ps = a.iter().map(|x| go(g, x, &mut it)).collect::<Vec<_>>().join(", ");
                    let rs = if **r == Ty::Unit { String::new() } else { format!(" -> {}", go(g, r, &mut it)) };
                    return format!("fn({}){}", ps, rs);
                }
                let ps = a.iter().map(|x| go(g, x, rb)).collect::<Vec<_>>().join(", ");
                let rs = if **r == Ty::Unit { String::new() } else { format!(" -> {}", go(g, r, rb)) };
                format!("fn({}){}", ps, rs)
            }
            other => show(other),
        }
    }
    let mut empty = Vec::new().into_iter();
    go(g, t, &mut empty)
}

pub struct Globals {
    pub structs: HashMap<String, StructDef>,
    pub enums: HashMap<String, EnumDef>,
    pub funcs: HashMap<String, Func>,
    pub consts: HashMap<String, Ty>,
    pub impls: HashSet<(String, String)>, // (type name, trait)
    pub traits: HashSet<String>,
    pub trait_sigs: HashMap<String, Vec<Func>>,
    pub trait_supers: HashMap<String, Vec<String>>, // every supertrait, transitively, in vtable order (for upcasting)
    pub closure_defs: RefCell<Vec<ClosureDef>>,
    pub externs: HashMap<String, Func>,
    pub overloads: HashMap<String, Vec<String>>,
    pub statics: HashMap<String, Ty>,
    pub assoc: HashMap<(String, String), (Ty, Vec<String>, Ty)>,
    pub uses: Vec<(String, String)>,
    pub bounds: HashMap<String, Vec<(String, String)>>, // function -> (generic parameter, trait)
    pub blanket: Vec<(String, Vec<String>)>, // `impl<T: A + B> Tr for T`: (Tr, [A, B])
    pub inline_consts: HashMap<String, (Ty, Expr, Vec<String>, Ty)>,
    pub const_args: HashMap<String, Vec<(String, Ty)>>, // trait generics bound in a copied default method (const generics read as values) // assoc consts evaluated at each use: (type, value, impl generics, impl target)
    // functions that const and static initializers call (lowered like any other request)
    pub init_reqs: RefCell<Vec<(String, Vec<Ty>)>>,
    pub const_exprs: HashMap<String, Expr>, // every const's initializer (for constant evaluation at a use)
    pub trait_impls: Vec<(String, Ty, Vec<String>, Vec<Ty>)>, // (trait, target, impl generics, trait arguments)
    pub trait_impl_bounds: Vec<Vec<(String, String)>>,        // per trait_impls entry: its (generic, trait) bounds
    pub trait_generics: HashMap<String, Vec<String>>,         // each trait's own type parameters
    pub dyn_lazy: RefCell<HashMap<String, Vec<Func>>>,        // `dyn Foo<X>` specialisations made during lowering: their methods
}

// a closure passed to a generic function: its body is expanded inside the callee, reaching captured variables
// through an environment of pointers
#[derive(Clone)]
pub struct ClosureDef {
    pub params: Vec<(Pat, Option<Ty>)>,
    pub body: Expr,
    pub caps: Vec<(String, Ty)>,
    pub ret: Option<Ty>,
    pub name: String,  // its type name (`krate::main::{{closure}}`), "" if never asked
    pub future: bool,  // an async block's future: awaiting or polling it runs the body
    pub once: bool,    // handed to an `F: FnOnce` parameter (an async closure called so makes its by-move future)
}

pub const GLOBAL_CLOSURE: usize = 1 << 20;

// a match guard holding `if let` elements (see Parser::guard)
fn guard_has_let(e: &Expr) -> bool {
    match e {
        Expr::IfLet(_, _, b, None) => matches!(b.tail.as_deref(), Some(Expr::Var(v)) if v == "__let_cond"),
        Expr::Bin("&&", a, b) => guard_has_let(a) || guard_has_let(b),
        _ => false,
    }
}

fn flatten_and<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match e {
        Expr::Bin("&&", a, b) => {
            flatten_and(a, out);
            flatten_and(b, out);
        }
        e => out.push(e),
    }
}

// structs whose last field holds a generic parameter by value (`struct S<T: ?Sized> { .., tail: T }`): the index of
// that parameter. S<[E]> is then unsized: its references are fat (data pointer + slice length)
pub static UNSIZED_TAIL: std::sync::LazyLock<std::sync::Mutex<HashMap<String, usize>>> = std::sync::LazyLock::new(Default::default);

pub fn unsized_tail_of(n: &str) -> Option<usize> {
    UNSIZED_TAIL.lock().unwrap().get(n).copied()
}

// an unsized struct S<..[E]..> (through nested tails): the slice element type
pub fn unsized_elem(t: &Ty) -> Option<Ty> {
    match t {
        Ty::App(n, a) => match a.get(unsized_tail_of(n)?)? {
            Ty::Slice(e) => Some((**e).clone()),
            inner @ Ty::App(..) => unsized_elem(inner),
            _ => None,
        },
        _ => None,
    }
}

// an unsized struct S<..dyn Tr..> (through nested tails): the trait
pub fn unsized_dyn(t: &Ty) -> Option<String> {
    match t {
        Ty::App(n, a) => match a.get(unsized_tail_of(n)?)? {
            Ty::Dyn(tr) => Some(tr.clone()),
            inner @ Ty::App(..) => unsized_dyn(inner),
            _ => None,
        },
        _ => None,
    }
}

// a struct with an unsized tail (a slice or a trait object): its references are fat
pub fn unsized_app(t: &Ty) -> bool {
    unsized_elem(t).is_some() || unsized_dyn(t).is_some()
}

// a fieldless enum is stored as its discriminant, in its repr integer (or the smallest integer that fits, as rustc
// lays it out): the C type of that integer. Enums with data (and the built-in Ordering) keep a variant-index tag.
pub fn enum_int_tag(g: &Globals, n: &str) -> Option<&'static str> {
    let d = g.enums.get(n)?;
    if n == "Ordering" || d.variants.is_empty() || d.discrs.len() != d.variants.len() || !d.variants.iter().all(|v| v.1.is_empty()) {
        return None;
    }
    for r in reprs_of(n) {
        let c = match r.as_str() {
            "i8" => "int8_t", "i16" => "int16_t", "i32" => "int32_t", "i64" | "isize" => "int64_t",
            "u8" => "uint8_t", "u16" => "uint16_t", "u32" => "uint32_t", "u64" | "usize" => "uint64_t",
            _ => continue,
        };
        return Some(c);
    }
    let (lo, hi) = (*d.discrs.iter().min()?, *d.discrs.iter().max()?);
    Some(if lo >= 0 {
        if hi <= 0xff { "uint8_t" } else if hi <= 0xffff { "uint16_t" } else if hi <= 0xffff_ffff { "uint32_t" } else { "uint64_t" }
    } else if lo >= -128 && hi <= 127 {
        "int8_t"
    } else if lo >= -32768 && hi <= 32767 {
        "int16_t"
    } else if lo >= -(1i64 << 31) && hi < (1i64 << 31) {
        "int32_t"
    } else {
        "int64_t"
    })
}

// an enum with data and `#[repr(u8)]` (any integer): rustc defines its layout as a union of structs that each start
// with the tag, in that integer. The C type of the tag.
pub fn enum_repr_tag(g: &Globals, n: &str) -> Option<&'static str> {
    let d = g.enums.get(n)?;
    if n == "Ordering" || d.variants.iter().all(|v| v.1.is_empty()) || reprs_of(n).iter().any(|r| r == "C") {
        return None;
    }
    reprs_of(n).iter().find_map(|r| Some(match r.as_str() {
        "i8" => "int8_t", "i16" => "int16_t", "i32" => "int32_t", "i64" | "isize" => "int64_t",
        "u8" => "uint8_t", "u16" => "uint16_t", "u32" => "uint32_t", "u64" | "usize" => "uint64_t",
        _ => return None,
    }))
}

// the tag's C type in the tag-then-union layout: a fieldless enum's integer, the integer of `#[repr(C, u8)]`, else u32
pub fn enum_plain_tag(g: &Globals, n: &str) -> &'static str {
    if let Some(ct) = enum_int_tag(g, n) {
        return ct;
    }
    let rs = reprs_of(n);
    if n != "Ordering" && rs.iter().any(|r| r == "C") {
        for r in &rs {
            return match r.as_str() {
                "i8" => "int8_t", "i16" => "int16_t", "i32" => "int32_t", "i64" | "isize" => "int64_t",
                "u8" => "uint8_t", "u16" => "uint16_t", "u32" => "uint32_t", "u64" | "usize" => "uint64_t",
                _ => continue,
            };
        }
    }
    "uint32_t"
}

// the tag initializer of a variant with data: in such an enum the tag lives at the start of the variant's struct
pub fn enum_tag_init(g: &Globals, t: &Ty, k: &str, vn: &str) -> String {
    match t {
        Ty::Named(n) | Ty::App(n, _) if enum_repr_tag(g, n).is_some() => format!(".u.v_{}._t = {}", vn, k),
        _ => format!(".tag = {}", k),
    }
}

// what variant `k` of enum type `t` stores in its tag: the discriminant for a fieldless enum, else the index
pub fn enum_tag(g: &Globals, t: &Ty, k: usize) -> String {
    if let Ty::Named(n) | Ty::App(n, _) = t {
        if let Some(ct) = enum_int_tag(g, n) {
            let d = g.enums[n].discrs[k];
            return if ct.starts_with('u') { format!("{}ULL", d as u64) } else if d == i64::MIN { "(-9223372036854775807LL - 1)".into() } else { format!("{}LL", d) };
        }
    }
    k.to_string()
}

// #[repr(packed(n))] on an unsized struct: n
pub fn unsized_pack(t: &Ty) -> Option<u64> {
    match t {
        Ty::App(n, _) => repr_num(&reprs_of(n), "packed"),
        _ => None,
    }
}

// the C name of an unsized struct's storage (its sized prefix; a slice tail as a flexible array)
pub fn unsized_store(t: &Ty) -> String {
    match t {
        Ty::App(n, a) => format!("S_{}__{}", n, a.iter().map(mangle).collect::<Vec<_>>().join("_")),
        _ => String::new(),
    }
}

pub fn globals(p: &Program) -> R<Globals> {
    let mut structs = HashMap::new();
    for s in &p.structs {
        if structs.insert(s.name.clone(), StructDef { union: s.union, copy: s.copy, generics: s.generics.clone(), fields: s.fields.clone(), tuple: s.tuple }).is_some() {
            return Err(format!("struct {} defined twice", s.name));
        }
    }
    {
        let mut ut = UNSIZED_TAIL.lock().unwrap();
        ut.clear();
        loop {
            let mut changed = false;
            for s in &p.structs {
                // (a one-field union, like ManuallyDrop<T>, is laid out as its field)
                if ut.contains_key(&s.name) || s.union && s.fields.len() != 1 {
                    continue;
                }
                let k = match s.fields.last().map(|f| &f.1) {
                    Some(Ty::Param(pn)) => s.generics.iter().position(|g| g == pn),
                    Some(Ty::App(m, a)) => ut.get(m).and_then(|&i| match a.get(i) {
                        Some(Ty::Param(pn)) => s.generics.iter().position(|g| g == pn),
                        _ => None,
                    }),
                    _ => None,
                };
                if let Some(k) = k {
                    ut.insert(s.name.clone(), k);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    for b in ["FmtError", "ParseIntError", "ParseFloatError", "Stdin", "Stdout", "Stderr", "StdinLock", "StdoutLock", "StderrLock", "FlIoSink", "VarError", "TryFromIntError", "TypeId"] {
        if p.enums.iter().any(|e| e.name == b) {
            continue; // a user type of the same name
        }
        structs.entry(b.to_string()).or_insert(StructDef { union: false, copy: true, generics: vec![], fields: vec![], tuple: false });
    }
    structs.entry("PhantomData".to_string()).or_insert(StructDef { union: false, copy: true, generics: vec!["T".into()], fields: vec![], tuple: false });
    structs.entry("Reverse".to_string()).or_insert(StructDef { union: false, copy: true, generics: vec!["T".into()], fields: vec![("0".into(), Ty::Param("T".into()))], tuple: true });
    structs.entry("BoxError".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec![], fields: vec![("msg".into(), Ty::String), ("dbg".into(), Ty::String)], tuple: false });
    // an iterator object (stored / returned / dyn Iterator): the remaining items, materialised, with a cursor
    structs.entry("FlIter".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec!["T".into()], fields: vec![("v".into(), Ty::Vec(Box::new(Ty::Param("T".into())))), ("lo".into(), Ty::Int("u64")), ("hi".into(), Ty::Int("u64")), ("st".into(), Ty::Int("u64")), ("nx".into(), Ty::Int("u64"))], tuple: false });
    // (lazy mode: `nx` is a `T_o_T (*)(void*)` producing the next item from the heap state `st`; the buffer is unused)
    // std's hashers (DefaultHasher / SipHasher): a running 64-bit state
    structs.entry("FlHasher".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec![], fields: vec![("state".into(), Ty::Int("u64"))], tuple: false });
    structs.entry("BinaryHeap".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec!["T".into()], fields: vec![("v".into(), Ty::Vec(Box::new(Ty::Param("T".into()))))], tuple: false });
    // std::time / std::fs / std::process values
    let u64t = Ty::Int("u64");
    let vec_u8 = Ty::Vec(Box::new(Ty::Int("u8")));
    for (n, fs) in [
        ("FlInstant", vec![("us", u64t.clone())]),
        // std::sync::Condvar: a sequence number notify bumps; wait releases the guard's Mutex until it moves
        ("FlCondvar", vec![("seq", Ty::Int("u32"))]),
        // a std::thread::Builder kept in a value: the stack size to spawn with (0 = the default)
        ("FlThreadBuilder", vec![("stack", Ty::Int("u64"))]),
        // core::arch::x86_64::CpuidResult
        ("CpuidResult", vec![("eax", Ty::Int("u32")), ("ebx", Ty::Int("u32")), ("ecx", Ty::Int("u32")), ("edx", Ty::Int("u32"))]),
        // std::backtrace::Backtrace: never captured (as std behaves without RUST_BACKTRACE)
        ("FlBacktrace", vec![("st", Ty::Int("i32"))]),
        ("FlWaitTimeout", vec![("to", Ty::Bool)]),
        ("FlSystemTime", vec![("us", u64t.clone())]),
        ("FlMetadata", vec![("len", u64t.clone()), ("mtime", u64t.clone()), ("kind", Ty::Int("u32")), ("dev", u64t.clone()), ("ino", u64t.clone()), ("mode", Ty::Int("u32"))]),
        ("FlExitStatus", vec![("code", Ty::Int("i32"))]),
        ("Utf8Error", vec![("valid_up_to", Ty::Int("usize"))]),
        ("FlOutput", vec![("status", Ty::Named("FlExitStatus".into())), ("stdout", vec_u8.clone()), ("stderr", vec_u8.clone())]),
        ("FlCommand", vec![("prog", Ty::String), ("args", Ty::Vec(Box::new(Ty::String))), ("envs", Ty::Vec(Box::new(Ty::String))), ("sin", Ty::Int("i32")), ("sout", Ty::Int("i32")), ("serr", Ty::Int("i32"))]),
        // a Debug builder held in a variable (`let mut d = f.debug_struct("E"); d.field(..); d.finish()`): the
        // formatter's FILE*, fields written so far, and the kind (0 struct, 1 tuple, 2 list, 3 set)
        ("FlDbgB", vec![("f", Ty::Int("u64")), ("n", Ty::Int("u64")), ("k", Ty::Int("u64"))]),
    ] {
        let copy = matches!(n, "FlInstant" | "FlSystemTime" | "FlMetadata" | "FlExitStatus" | "Utf8Error" | "FlWaitTimeout" | "FlThreadBuilder" | "FlBacktrace" | "CpuidResult");
        structs.entry(n.to_string()).or_insert(StructDef { union: false, copy, generics: vec![], fields: fs.into_iter().map(|(a, b)| (a.to_string(), b)).collect(), tuple: false });
    }
    structs.entry("OnceLock".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec!["T".into()], fields: vec![("v".into(), Ty::Opt(Box::new(Ty::Param("T".into()))))], tuple: false });
    structs.entry("Mutex".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec!["T".into()], fields: vec![("lk".into(), Ty::Int("u32")), ("val".into(), Ty::Param("T".into()))], tuple: false });
    structs.entry("JoinHandle".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec!["T".into()], fields: vec![("th".into(), Ty::Int("u64")), ("res".into(), Ty::Param("T".into()))], tuple: false });
    structs.entry("IoError".to_string()).or_insert(StructDef { union: false, copy: true, generics: vec![], fields: vec![("code".into(), Ty::Int("i32"))], tuple: false });
    structs.entry("File".to_string()).or_insert(StructDef { union: false, copy: false, generics: vec![], fields: vec![("f".into(), Ty::Int("u64"))], tuple: false });
    let mut enums = HashMap::new();
    for e in &p.enums {
        if structs.contains_key(&e.name) || enums.insert(e.name.clone(), EnumDef { discrs: e.discrs.clone(), copy: e.copy, generics: e.generics.clone(), variants: e.variants.clone() }).is_some() {
            return Err(format!("type {} defined twice", e.name));
        }
    }
    enums.entry("Ordering".to_string()).or_insert(EnumDef {
        discrs: vec![-1, 0, 1],
        copy: true,
        generics: vec![],
        variants: ["Less", "Equal", "Greater"].iter().map(|v| (v.to_string(), vec![], false)).collect(),
    });
    let mut funcs: HashMap<String, Func> = HashMap::new();
    let mut overloads: HashMap<String, Vec<String>> = HashMap::new();
    for f in &p.funcs {
        if funcs.contains_key(&f.name) {
            // a second impl providing the same method (impl Mul<f64> for V / impl Mul<V> for V): an overload
            // (or inherent methods of the same name on different instances: impl Foo<usize> / impl Foo<isize>)
            let inherent_pair = f.trait_name.is_none() && funcs[&f.name].trait_name.is_none() && f.self_ty.is_some() && funcs[&f.name].self_ty.is_some() && f.self_ty != funcs[&f.name].self_ty;
            if (f.trait_name.is_some() && funcs[&f.name].trait_name.is_some()) || inherent_pair {
                let list = overloads.entry(f.name.clone()).or_insert_with(|| vec![f.name.clone()]);
                let alt = format!("{}__ov{}", f.name, list.len());
                list.push(alt.clone());
                let mut g2 = f.clone();
                g2.name = alt.clone();
                funcs.insert(alt, g2);
                continue;
            }
            if f.trait_name.is_some() != funcs[&f.name].trait_name.is_some() {
                // an inherent method and a trait method of the same name: calls pick the inherent one; the trait
                // method stays reachable through dyn dispatch under its own name
                let mut g2 = f.clone();
                g2.name = format!("{}__trait", f.name);
                if f.trait_name.is_none() {
                    let old = funcs.remove(&f.name).unwrap();
                    let mut o2 = old.clone();
                    o2.name = format!("{}__trait", old.name);
                    funcs.insert(o2.name.clone(), o2);
                    funcs.insert(f.name.clone(), f.clone());
                } else {
                    funcs.insert(g2.name.clone(), g2);
                }
                continue;
            }
            // the same inherent method on impls that differ only in what flint does not model (`impl Box<dyn Any>`
            // and `impl Box<dyn Any + Send>`, marker traits and lifetimes): one function, the first one
            let prev = &funcs[&f.name];
            if f.trait_name.is_none() && prev.trait_name.is_none() && f.self_ty == prev.self_ty && f.self_kind == prev.self_kind && f.ret == prev.ret && f.params.iter().map(|p| &p.1).eq(prev.params.iter().map(|p| &p.1)) {
                continue;
            }
            return Err(format!("function {} defined twice", f.name));
        }
        funcs.insert(f.name.clone(), f.clone());
    }
    // trait default methods, copied into each impl that does not override them
    let mut impls = HashSet::new();
    let mut bounds = p.bounds.clone();
    let mut const_args: HashMap<String, Vec<(String, Ty)>> = HashMap::new();
    for (ii, (tr, target, ig)) in p.impls.iter().enumerate() {
        let Some(tr) = tr else { continue };
        let targs = p.impl_targs.get(ii).cloned().unwrap_or_default();
        let owner = crate::syntax::type_key(target);
        impls.insert((owner.clone(), tr.clone()));
        if let Some(t) = p.traits.iter().find(|t| &t.name == tr) {
            for d in &t.defaults {
                let m = d.name.rsplit("::").next().unwrap();
                let boxed = crate::syntax::BOX_SELF.lock().unwrap().contains(&d.name);
                let name = if boxed { format!("Box_{}::{}", owner, m) } else { format!("{}::{}", owner, m) };
                let mut name = name;
                if funcs.contains_key(&name) {
                    // the same trait implemented again with other arguments (impl Bar<i32> for S / impl Bar<bool> for S):
                    // each impl gets its own copy of the default, as an overload
                    let list = overloads.get(&name).cloned().unwrap_or_else(|| vec![name.clone()]);
                    let other_impl = !targs.is_empty() && list.iter().all(|c| funcs.get(c).map_or(false, |g| g.trait_name.as_deref() == Some(tr.as_str()) && g.self_ty.as_ref() == Some(target) && !g.trait_args.is_empty() && g.trait_args != targs));
                    if !other_impl {
                        continue;
                    }
                    let alt = format!("{}__ov{}", name, list.len());
                    let mut list = list;
                    list.push(alt.clone());
                    overloads.insert(name.clone(), list);
                    name = alt;
                }
                let mut f = d.clone();
                f.name = name.clone();
                f.trait_args = targs.clone();
                f.owner = Some(owner.clone());
                crate::syntax::COPIED_DEFAULTS.lock().unwrap().insert(name.clone());
                // bind `Self` to the target type: the default's generics are the impl's plus its own
                let mut sub = HashMap::new();
                sub.insert("Self".to_string(), target.clone());
                for (gname, a) in t.generics.iter().zip(&targs) {
                    sub.insert(gname.clone(), a.clone());
                }
                f.params = f.params.iter().map(|(p, t)| (p.clone(), subst(t, &sub))).collect();
                f.ret = subst(&f.ret, &sub);
                f.fn_bounds = f.fn_bounds.iter().map(|(p, t)| (p.clone(), subst(t, &sub))).collect();
                f.assoc_bounds = f.assoc_bounds.iter().map(|(p, a, t)| (p.clone(), a.clone(), subst(t, &sub))).collect();
                // `self: Box<Self>`: a method of Box<Target>
                f.self_ty = Some(if boxed { Ty::Boxed(Box::new(target.clone())) } else { target.clone() });
                let mut gen = ig.clone();
                gen.extend(d.generics.iter().filter(|g| *g != "Self" && !t.generics.contains(g)).cloned());
                f.generics = gen;
                f.trait_name = Some(tr.clone());
                f.body = subst_block(&f.body, &sub);
                let binds: Vec<(String, Ty)> = t.generics.iter().cloned().zip(targs.iter().cloned()).collect();
                if !binds.is_empty() {
                    const_args.insert(name.clone(), binds);
                }
                // the impl's `where P: Tr<Name = T>` bounds hold in the copied method too (taken from a method the impl wrote)
                if let Some(sib) = funcs.values().find(|g| g.owner.as_deref() == Some(owner.as_str()) && g.trait_name.as_deref() == Some(tr.as_str()) && !g.assoc_bounds.is_empty()) {
                    let extra: Vec<(String, String, Ty)> = sib.assoc_bounds.iter().filter(|b| ig.contains(&b.0)).cloned().collect();
                    f.assoc_bounds.extend(extra);
                }
                let mut b = bounds.get(&d.name).cloned().unwrap_or_default();
                // the impl's own bounds (`impl<T: Speak> Speak for Option<T>`) hold in the copied default too
                if let Some(ib) = p.impl_bounds.get(ii) {
                    for x in ib {
                        if !b.contains(x) {
                            b.push(x.clone());
                        }
                    }
                }
                if !b.is_empty() {
                    bounds.insert(name.clone(), b);
                }
                funcs.insert(name, f);
            }
        }
    }
    if !funcs.contains_key("main") {
        // `use path::to::f as main;`
        if let Some((_, full)) = p.uses.iter().find(|(l, _)| l == "main") {
            let last = full.rsplit("::").next().unwrap_or("").to_string();
            if let Some(f) = funcs.get(&last).cloned() {
                let mut f = f;
                f.name = "main".into();
                funcs.insert("main".into(), f);
            }
        }
    }
    match funcs.get("main") {
        None if LIB_MODE.load(std::sync::atomic::Ordering::Relaxed) => {}
        None => return Err("no fn main".into()),
        Some(f) if f.ret != Ty::Unit && !matches!(f.ret, Ty::Res(..)) => return Err("fn main must return () or a Result".into()),
        Some(f) if !f.generics.is_empty() => return Err("fn main cannot be generic".into()),
        _ => {}
    }
    let mut consts: HashMap<String, Ty> = p.consts.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect();
    for (tr, target, _) in &p.impls {
        let Some(tr) = tr else { continue };
        if let Some(t) = p.traits.iter().find(|t| &t.name == tr) {
            for (cn, ct, _) in &t.const_defaults {
                consts.entry(format!("{}::{}", crate::syntax::type_key(target), cn)).or_insert(ct.clone());
            }
        }
    }
    let traits = p.traits.iter().map(|t| t.name.clone()).collect();
    let mut trait_sigs: HashMap<String, Vec<Func>> = p.traits.iter().map(|t| (t.name.clone(), t.sigs.clone())).collect();
    // a trait object's vtable also holds its supertraits' methods (after its own)
    for t in &p.traits {
        let mut own = trait_sigs[&t.name].clone();
        inherited_sigs(p, &t.name, direct_supers(p, &t.name, &HashMap::new()), &mut own);
        trait_sigs.insert(t.name.clone(), own);
    }
    // transitive supertraits that can have a vtable (user traits and the printing / marker ones), depth-first
    let mut trait_supers: HashMap<String, Vec<String>> = HashMap::new();
    for t in &p.traits {
        trait_supers.insert(t.name.clone(), all_supers(p, &t.name, direct_supers(p, &t.name, &HashMap::new())));
    }
    let mut assoc_extra: Vec<(String, String, Ty, Ty)> = Vec::new();
    // `dyn Foo<A>`: Foo's methods with its parameters replaced, implemented by every type with `impl Foo<A>`
    let mut traits: HashSet<String> = traits;
    // (a specialisation can ask for more: `dyn Foo<bool>` of `trait Foo<T>: Bar<T>` needs `dyn Bar<bool>`)
    let mut si = 0;
    loop {
        let entry = crate::syntax::DYN_SPECS.lock().unwrap().get(si).cloned();
        let Some((spec, base, args)) = entry else { break };
        let (spec, base, args) = (&spec, &base, &args);
        si += 1;
        let Some(t) = p.traits.iter().find(|t| &t.name == base) else { continue };
        let m: HashMap<String, Ty> = t.generics.iter().cloned().zip(args.iter().cloned()).collect();
        let binds = crate::syntax::DYN_BINDS.lock().unwrap().get(spec).cloned().unwrap_or_default();
        let fix = |ty: &Ty| replace_self_assoc(&subst(ty, &m), &binds);
        let own_supers = crate::syntax::SUPER_ARGS.lock().unwrap().contains_key(base);
        let sigs: Vec<Func> = if own_supers {
            // supertraits with arguments of their own: this trait's methods, then each supertrait's under those arguments
            let mut own: Vec<Func> = t.sigs.iter().cloned().map(|mut f| {
                f.params = f.params.iter().map(|(q, ty)| (q.clone(), fix(ty))).collect();
                f.ret = fix(&f.ret);
                f
            }).collect();
            inherited_sigs(p, spec, direct_supers(p, base, &m), &mut own);
            own
        } else {
            trait_sigs.get(base).cloned().unwrap_or_default().into_iter().map(|mut f| {
                f.params = f.params.iter().map(|(q, ty)| (q.clone(), fix(ty))).collect();
                f.ret = fix(&f.ret);
                f
            }).collect()
        };
        for (an, at) in &binds {
            assoc_extra.push((format!("dyn_{}", spec), an.clone(), at.clone(), Ty::Dyn(spec.clone())));
        }
        trait_sigs.insert(spec.clone(), sigs);
        let sup = if own_supers { all_supers(p, spec, direct_supers(p, base, &m)) } else { trait_supers.get(base).cloned().unwrap_or_default() };
        trait_supers.insert(spec.clone(), sup);
        traits.insert(spec.clone());
        for (ii, (tr, target, _)) in p.impls.iter().enumerate() {
            if tr.as_deref() == Some(base.as_str()) && p.impl_targs.get(ii).map_or(false, |ta| ta == args) {
                impls.insert((crate::syntax::type_key(target), spec.clone()));
            }
        }
    }
    let externs = p.externs.iter().map(|f| (f.name.clone(), f.clone())).collect();
    let mut assoc: HashMap<(String, String), (Ty, Vec<String>, Ty)> = p.assoc.iter().map(|(k, n, t, ig, tg)| ((k.clone(), n.clone()), (t.clone(), ig.clone(), tg.clone()))).collect();
    for (k, n, t, target) in assoc_extra {
        assoc.entry((k, n)).or_insert((t, vec![], target));
    }
    assoc.entry(("FlIter".into(), "Item".into())).or_insert((Ty::Param("T".into()), vec!["T".into()], Ty::App("FlIter".into(), vec![Ty::Param("T".into())])));
    assoc.entry(("FlIter".into(), "IntoIter".into())).or_insert((Ty::App("FlIter".into(), vec![Ty::Param("T".into())]), vec!["T".into()], Ty::App("FlIter".into(), vec![Ty::Param("T".into())])));
    // blanket impls: `impl<T: A + B> Tr for T`
    let blanket: Vec<(String, Vec<String>)> = p
        .impls
        .iter()
        .enumerate()
        .filter_map(|(k, (tr, target, ig))| match (tr, target) {
            (Some(tr), Ty::Param(t)) if ig.contains(t) => Some((tr.clone(), p.impl_bounds.get(k).map(|b| b.iter().filter(|(q, _)| q == t).map(|(_, b)| b.clone()).collect()).unwrap_or_default())),
            _ => None,
        })
        .collect();
    let mut g = Globals { blanket, structs, enums, funcs, consts, impls, traits, trait_sigs, closure_defs: RefCell::new(vec![]), externs, overloads, trait_supers, statics: p.statics.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect(), assoc, uses: p.uses.clone(), bounds, inline_consts: inline_consts_of(p), const_args, init_reqs: RefCell::new(vec![]), const_exprs: p.consts.iter().map(|(n, _, e)| (n.clone(), e.clone())).collect(), trait_impls: p.impls.iter().zip(&p.impl_targs).filter_map(|((tr, t, ig), ta)| tr.as_ref().map(|tr| (tr.clone(), t.clone(), ig.clone(), ta.clone()))).collect(), trait_impl_bounds: p.impls.iter().enumerate().zip(&p.impl_targs).filter(|((_, (tr, _, _)), _)| tr.is_some()).map(|((k, _), _)| p.impl_bounds.get(k).cloned().unwrap_or_default()).collect(), trait_generics: p.traits.iter().map(|t| (t.name.clone(), t.generics.clone())).collect(), dyn_lazy: RefCell::new(HashMap::new()) };
    // struct fields whose array length is a constant expression of the struct's own consts (zmij's
    // `[u64; if Self::ENABLE { .. } else { 0 }]`): evaluated now, so every use sees a plain `[T; N]`
    let fixes: Vec<(String, usize, Ty)> = {
        let probe = Fx::new(&g, Ty::Unit, HashMap::new());
        let mut v = Vec::new();
        for (sn, d) in &g.structs {
            if !d.generics.is_empty() {
                continue;
            }
            for (k, (_, ft)) in d.fields.iter().enumerate() {
                if let Ty::ArrayN(e, n) = ft {
                    if let Ty::Named(c) = &**n {
                        if c.starts_with("__cexpr") {
                            if let Some(val) = crate::syntax::const_expr_of(c).and_then(|x| probe.const_int(&x)) {
                                if val >= 0 {
                                    v.push((sn.clone(), k, Ty::Array(e.clone(), val as usize)));
                                }
                            }
                        }
                    }
                }
            }
        }
        v
    };
    for (sn, k, t) in fixes {
        if let Some(d) = g.structs.get_mut(&sn) {
            d.fields[k].1 = t;
        }
    }
    Ok(g)
}

// the specialisation of a generic trait for these arguments (`dyn Bar<i32>`), made on first use
fn dyn_spec_for(base: &str, args: &[Ty]) -> String {
    let key = format!("{:?}{:?}", args, Vec::<(String, Ty)>::new());
    let mut specs = crate::syntax::DYN_SPECS.lock().unwrap();
    let all_binds = crate::syntax::DYN_BINDS.lock().unwrap();
    let all_life = crate::syntax::DYN_LIFE.lock().unwrap();
    if let Some(s) = specs.iter().find(|s| s.1 == base && !all_life.contains_key(&s.0) && format!("{:?}{:?}", s.2, all_binds.get(&s.0).cloned().unwrap_or_default()) == key) {
        return s.0.clone();
    }
    let name = format!("{}__dyn{}", base, specs.len());
    specs.push((name.clone(), base.to_string(), args.to_vec()));
    name
}

// a trait name or a `dyn Foo<A>` specialisation's: the trait itself and what its parameters stand for
fn spec_parts(p: &Program, name: &str) -> (String, HashMap<String, Ty>) {
    match crate::syntax::dyn_args(name) {
        Some((base, args)) => {
            let gens = p.traits.iter().find(|t| t.name == base).map(|t| t.generics.clone()).unwrap_or_default();
            (base, gens.into_iter().zip(args).collect())
        }
        None => (name.to_string(), HashMap::new()),
    }
}

// a trait's direct supertraits; a generic one given concrete arguments (`: Bar<i32>`, or `: Bar<T>` once T is known
// through `m`) is named by its specialisation, so `Bar<i32>` and `Bar<bool>` are two supertraits
fn direct_supers(p: &Program, name: &str, m: &HashMap<String, Ty>) -> Vec<String> {
    let Some(t) = p.traits.iter().find(|t| t.name == name) else { return vec![] };
    let sa = crate::syntax::SUPER_ARGS.lock().unwrap().get(name).cloned();
    match sa {
        None => t.supers.clone(),
        Some(list) => list
            .iter()
            .map(|(sn, a)| {
                let gens = p.traits.iter().find(|x| &x.name == sn).map_or(0, |x| x.generics.len());
                if a.is_empty() || gens != a.len() {
                    return sn.clone();
                }
                let a2: Vec<Ty> = a.iter().map(|x| subst(x, m)).collect();
                if a2.iter().any(|x| format!("{:?}", x).contains("Param(")) { sn.clone() } else { dyn_spec_for(sn, &a2) }
            })
            .collect(),
    }
}

// the methods a trait object gets from its supertraits, in vtable order after `own`; those of a specialised
// supertrait carry its arguments and its name (two `same_as` for CompareTo<i64> + CompareTo<u64>)
fn inherited_sigs(p: &Program, self_name: &str, start: Vec<String>, own: &mut Vec<Func>) {
    let sig_key = |f: &Func| format!("{}{:?}{:?}", f.name.rsplit("::").next().unwrap(), f.params.iter().map(|x| &x.1).collect::<Vec<_>>(), f.ret);
    let mut todo = start;
    let mut seen: HashSet<String> = HashSet::new();
    while let Some(sname) = todo.pop() {
        if !seen.insert(sname.clone()) || sname == self_name {
            continue;
        }
        let (base, m) = spec_parts(p, &sname);
        if let Some(st) = p.traits.iter().find(|x| x.name == base) {
            todo.extend(direct_supers(p, &base, &m));
            if m.is_empty() {
                let have: HashSet<String> = own.iter().map(|f| f.name.rsplit("::").next().unwrap().to_string()).collect();
                let add: Vec<Func> = st.sigs.iter().filter(|f| !have.contains(f.name.rsplit("::").next().unwrap())).cloned().collect();
                own.extend(add);
            } else {
                let have: HashSet<String> = own.iter().map(|f| sig_key(f)).collect();
                let add: Vec<Func> = st.sigs.iter().map(|f| {
                    let mut f = f.clone();
                    f.params = f.params.iter().map(|(q, ty)| (q.clone(), subst(ty, &m))).collect();
                    f.ret = subst(&f.ret, &m);
                    f.trait_name = Some(sname.clone());
                    f
                }).filter(|f| !have.contains(&sig_key(f))).collect();
                own.extend(add);
            }
        }
    }
}

// every supertrait that can have a vtable (user traits and the printing / marker ones), transitively, depth-first
fn all_supers(p: &Program, self_name: &str, start: Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut todo: Vec<String> = start.into_iter().rev().collect();
    while let Some(sn) = todo.pop() {
        if sn == self_name || out.contains(&sn) {
            continue;
        }
        let (base, m) = spec_parts(p, &sn);
        let user = p.traits.iter().any(|x| x.name == base);
        if !user && !matches!(sn.as_str(), "Debug" | "Display" | "Any" | "Send" | "Sync" | "PartialEq") {
            continue;
        }
        out.push(sn.clone());
        if user {
            todo.extend(direct_supers(p, &base, &m).into_iter().rev());
        }
    }
    out
}

// substitute types written inside a body (let annotations, casts, closure params, turbofish)
fn subst_block(b: &Block, m: &HashMap<String, Ty>) -> Block {
    Block {
        stmts: b
            .stmts
            .iter()
            .map(|s| match s {
                Stmt::Let(p, t, e) => Stmt::Let(p.clone(), t.as_ref().map(|t| subst(t, m)), e.as_ref().map(|e| subst_expr(e, m))),
                Stmt::Expr(e) => Stmt::Expr(subst_expr(e, m)),
                Stmt::LetElse(p, t, e, b) => Stmt::LetElse(p.clone(), t.as_ref().map(|t| subst(t, m)), subst_expr(e, m), subst_block(b, m)),
            })
            .collect(),
        tail: b.tail.as_ref().map(|e| Box::new(subst_expr(e, m))),
    }
}

fn subst_expr(e: &Expr, m: &HashMap<String, Ty>) -> Expr {
    let s = |x: &Expr| Box::new(subst_expr(x, m));
    let sv = |v: &Vec<Expr>| v.iter().map(|x| subst_expr(x, m)).collect::<Vec<_>>();
    // `Self::X` paths inside a copied trait default refer to the implementing type
    let self_path = |n: &str| -> String {
        match (n.strip_prefix("Self::"), m.get("Self")) {
            (Some(rest), Some(t)) => format!("{}::{}", crate::syntax::type_key(t), rest),
            _ => n.to_string(),
        }
    };
    match e {
        Expr::Var(n) if n.starts_with("Self::") => Expr::Var(self_path(n)),
        Expr::Cast(x, t) => Expr::Cast(s(x), subst(t, m)),
        Expr::Call(n, ts, a) => Expr::Call(self_path(n), ts.iter().map(|t| subst(t, m)).collect(), sv(a)),
        Expr::CallE(f, a) => Expr::CallE(s(f), sv(a)),
        Expr::MCall(r, n, ts, a) => Expr::MCall(s(r), n.clone(), ts.iter().map(|t| subst(t, m)).collect(), sv(a)),
        Expr::Bin(o, a, b) => Expr::Bin(o, s(a), s(b)),
        Expr::Un(o, a) => Expr::Un(o, s(a)),
        Expr::Field(a, f) => Expr::Field(s(a), f.clone()),
        Expr::Index(a, b) => Expr::Index(s(a), s(b)),
        Expr::Assign(o, a, b) => Expr::Assign(o, s(a), s(b)),
        Expr::Block(b) => Expr::Block(subst_block(b, m)),
        Expr::If(c, t, el) => Expr::If(s(c), subst_block(t, m), el.as_ref().map(|x| s(x))),
        Expr::IfLet(p, c, t, el) => Expr::IfLet(p.clone(), s(c), subst_block(t, m), el.as_ref().map(|x| s(x))),
        Expr::While(l, c, b) => Expr::While(l.clone(), s(c), subst_block(b, m)),
        Expr::WhileLet(l, p, c, b) => Expr::WhileLet(l.clone(), p.clone(), s(c), subst_block(b, m)),
        Expr::For(l, p, c, b) => Expr::For(l.clone(), p.clone(), s(c), subst_block(b, m)),
        Expr::Loop(l, b) => Expr::Loop(l.clone(), subst_block(b, m)),
        Expr::Match(c, arms) => Expr::Match(s(c), arms.iter().map(|(p, g, b)| (p.clone(), g.as_ref().map(|x| subst_expr(x, m)), subst_expr(b, m))).collect()),
        Expr::Return(x) => Expr::Return(x.as_ref().map(|x| s(x))),
        Expr::Break(l, x) => Expr::Break(l.clone(), x.as_ref().map(|x| s(x))),
        Expr::Try(x) => Expr::Try(s(x)),
        Expr::Ref(mu, x) => Expr::Ref(*mu, s(x)),
        Expr::Deref(x) => Expr::Deref(s(x)),
        Expr::Tuple(v) => Expr::Tuple(sv(v)),
        Expr::Array(v) => Expr::Array(sv(v)),
        Expr::VecLit(v) => Expr::VecLit(sv(v)),
        Expr::StructLit(n, fs) => Expr::StructLit(n.clone(), fs.iter().map(|(f, x)| (f.clone(), subst_expr(x, m))).collect()),
        Expr::Closure(ps, b) => Expr::Closure(ps.iter().map(|(p, t)| (p.clone(), t.as_ref().map(|t| subst(t, m)))).collect(), s(b)),
        Expr::Print(k, f, a) => Expr::Print(*k, f.clone(), sv(a)),
        Expr::Format(f, a) => Expr::Format(f.clone(), sv(a)),
        Expr::Write(t, nl, f, a) => Expr::Write(s(t), *nl, f.clone(), sv(a)),
        Expr::Macro(n, a) => Expr::Macro(n.clone(), sv(a)),
        e => e.clone(),
    }
}

pub fn ity(n: &str) -> &'static str {
    match n {
        "i8" => "int8_t",
        "i16" => "int16_t",
        "i32" => "int32_t",
        "i64" | "isize" => "int64_t",
        "u8" => "uint8_t",
        "u16" => "uint16_t",
        "u32" => "uint32_t",
        "i128" => "fl_i128",
        "u128" => "fl_u128",
        _ => "uint64_t",
    }
}

// a C-identifier-safe name for a type; for integers it is the C type, so settling a literal's type later
// (a string replace of its placeholder) renames composite types consistently
pub fn mangle(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => format!("__FLEX{}__", &n[1..]),
        Ty::Int(n) => ity(n).into(),
        Ty::Float(n) if n.starts_with('?') => format!("__FLEXFM{}__", &n[1..]),
        Ty::Float(n) => n.to_string(),
        Ty::Bool => "b".into(),
        Ty::Char => "c".into(),
        Ty::Str => "s".into(),
        Ty::Unit | Ty::Never => "u".into(),
        Ty::Named(n) if n.starts_with('#') => format!("K{}", n[1..].replace('-', "m")), // a const-generic value
        Ty::Named(n) => format!("N{}", n),
        Ty::Ref(t, _) | Ty::Ptr(t, _) if matches!(&**t, Ty::Named(n) if n == "str") => "s".into(),
        Ty::Ref(t, _) => format!("r{}", mangle(t)),
        Ty::Ptr(t, _) => format!("r{}", mangle(t)), // same C type as a reference
        Ty::Tuple(ts) => format!("t{}_{}_e", ts.len(), ts.iter().map(mangle).collect::<Vec<_>>().join("_")),
        Ty::Array(t, n) => format!("a{}_{}", n, mangle(t)),
        Ty::Opt(t) => match &**t {
            Ty::Var(id) => format!("__TVO{}__", id),
            Ty::Ptr(i, _) => format!("o_p{}", mangle(i)),
            _ => format!("o_{}", mangle(t)),
        },
        Ty::Res(a, b) => format!("R_{}_{}_e", mangle(a), mangle(b)),
        Ty::Param(n) => format!("P{}", n),
        Ty::App(n, a) => format!("A{}_{}_e", n, a.iter().map(mangle).collect::<Vec<_>>().join("_")),
        Ty::Vec(t) => format!("v_{}", mangle(t)),
        Ty::String => "S".into(),
        Ty::Boxed(t) => format!("B_{}", mangle(t)),
        Ty::Slice(t) => format!("sl_{}", mangle(t)),
        Ty::Var(id) => format!("__TVM{}__", id),
        Ty::Closure(id) => format!("cl{}", id),
        Ty::Formatter => "F".into(),
        Ty::Map(k, v, so) => format!("{}_{}_{}_e", if *so { "bm" } else { "hm" }, mangle(k), mangle(v)),
        Ty::Set(k, so) => format!("{}_{}_e", if *so { "bs" } else { "hs" }, mangle(k)),
        Ty::Dyn(t) => format!("D{}", t),
        Ty::Rc(t) => format!("Rc_{}", mangle(t)),
        Ty::Weak(t) => format!("Wk_{}", mangle(t)),
        Ty::Assoc(b, n) => format!("AS{}_{}", mangle(b), n),
        Ty::ArrayN(t, n) => format!("aN{}_{}", mangle(n), mangle(t)),
        Ty::FnPtr(ps, r, _) => format!("fp{}_{}_r_{}_e", ps.len(), ps.iter().map(mangle).collect::<Vec<_>>().join("_"), mangle(r)),
        Ty::FnBox(ps, r, _) => format!("fb{}_{}_r_{}_e", ps.len(), ps.iter().map(mangle).collect::<Vec<_>>().join("_"), mangle(r)),
    }
}

// like mangle, but preserves higher-rank lifetime / fn-item tags on fn / dyn Fn types (for Any vtable tags)
pub fn mangle_any(t: &Ty) -> String {
    match t {
        Ty::Ref(t, m) => format!("{}_{}", if *m { "rm" } else { "r" }, mangle_any(t)),
        Ty::Ptr(t, m) => format!("{}_{}", if *m { "pm" } else { "pc" }, mangle_any(t)),
        Ty::Tuple(ts) => format!("t{}_{}_e", ts.len(), ts.iter().map(mangle_any).collect::<Vec<_>>().join("_")),
        Ty::Array(t, n) => format!("a{}_{}", n, mangle_any(t)),
        Ty::Opt(t) => format!("o_{}", mangle_any(t)),
        Ty::Res(a, b) => format!("R_{}_{}_e", mangle_any(a), mangle_any(b)),
        Ty::App(n, a) => format!("A{}_{}_e", n, a.iter().map(mangle_any).collect::<Vec<_>>().join("_")),
        Ty::Vec(t) => format!("v_{}", mangle_any(t)),
        Ty::Boxed(t) => format!("B_{}", mangle_any(t)),
        Ty::Slice(t) => format!("sl_{}", mangle_any(t)),
        Ty::Map(k, v, so) => format!("{}_{}_{}_e", if *so { "bm" } else { "hm" }, mangle_any(k), mangle_any(v)),
        Ty::Set(k, so) => format!("{}_{}_e", if *so { "bs" } else { "hs" }, mangle_any(k)),
        Ty::Rc(t) => format!("r{}", mangle_any(t)),
        Ty::Assoc(b, n) => format!("AS{}_{}", mangle_any(b), n),
        Ty::ArrayN(t, n) => format!("aN{}_{}", mangle_any(n), mangle_any(t)),
        Ty::FnPtr(ps, r, hr) => {
            let base = format!("fp{}_{}_r_{}_e", ps.len(), ps.iter().map(mangle_any).collect::<Vec<_>>().join("_"), mangle_any(r));
            if *hr == 0 { base } else { format!("{}_h{}", base, hr) }
        }
        Ty::FnBox(ps, r, hr) => {
            let base = format!("fb{}_{}_r_{}_e", ps.len(), ps.iter().map(mangle_any).collect::<Vec<_>>().join("_"), mangle_any(r));
            if *hr == 0 { base } else { format!("{}_h{}", base, hr) }
        }
        _ => mangle(t),
    }
}

// Option<&T> / Option<Box<T>> / Option<fn> is the bare pointer, null for None (rustc's layout, so it crosses an FFI
// boundary and transmutes as a pointer); a fat pointer or a raw pointer (which may be null in a Some) keeps the tag
pub fn opt_ptr_form(p: &Ty) -> bool {
    match p {
        Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => !matches!(&**i, Ty::Slice(_) | Ty::Dyn(_) | Ty::Formatter | Ty::Var(_)) && !matches!(&**i, Ty::Named(n) if n == "str") && !unsized_app(i),
        Ty::FnPtr(..) => true,
        _ => false,
    }
}
// a struct or tuple that holds a reference, Box or fn pointer by value lends it to an Option around it: the path
// to that field (None is the field being null, so the Option is as large as its payload, as in rustc). `&mut T`
// is left out: an Rc or Weak is one once resolved, and an empty Weak is null.
fn opt_niche_field(p: &Ty, g: &Globals, depth: usize) -> Option<String> {
    if depth > 6 {
        return None;
    }
    match p {
        Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_) | Ty::FnPtr(..) if depth > 0 && opt_ptr_form(p) => Some(String::new()),
        Ty::Tuple(ts) => ts.iter().enumerate().find_map(|(k, x)| opt_niche_field(x, g, depth + 1).map(|r| format!(".m_{}{}", k, r))),
        Ty::Named(n) | Ty::App(n, _) if g.structs.get(n).map_or(false, |d| !d.union) && !unsized_app(p) => {
            let (fs, _) = struct_fields(g, p)?;
            fs.iter().find_map(|(f, ft)| opt_niche_field(ft, g, depth + 1).map(|r| format!(".m_{}{}", f, r)))
        }
        _ => None,
    }
}
// whether `t` is, or points at, an Option that is a bare pointer: such a type cannot be declared ahead as a struct
fn has_ptr_opt(t: &Ty) -> bool {
    match t {
        Ty::Opt(p) => opt_ptr_form(p),
        Ty::Ref(i, _) | Ty::Ptr(i, _) | Ty::Rc(i) | Ty::Weak(i) | Ty::Boxed(i) | Ty::Slice(i) => has_ptr_opt(i),
        _ => false,
    }
}

// Option<T> in C. Every read and write of an Option goes through these: each is a macro its C type defines next to
// its typedef, so the form follows the type even where the type is settled after the code was written.
// `tc` is the Option's C type name (cty of the Option type).
pub fn opt_is(tc: &str, c: &str) -> String {
    format!("OS_{}(({}))", tc, c)
}
// the payload of a Some (a place when `c` is one)
pub fn opt_val(tc: &str, c: &str) -> String {
    format!("OV_{}(({}))", tc, c)
}
pub fn opt_some(tc: &str, v: &str) -> String {
    format!("OJ_{}(({}))", tc, v)
}
pub fn opt_none(tc: &str) -> String {
    format!("ON_{}", tc)
}
// Some(v) when `cond` holds, else None
pub fn opt_of(tc: &str, cond: &str, v: &str) -> String {
    format!("OO_{}(({}), ({}))", tc, cond, v)
}

pub fn cty(t: &Ty) -> String {
    match t {
        Ty::Rc(i) | Ty::Weak(i) => cty(&Ty::Ref(i.clone(), false)),
        Ty::Int(n) if n.starts_with('?') => format!("__FLEX{}__", &n[1..]),
        Ty::Int(n) => ity(n).into(),
        Ty::Float(n) if n.starts_with('?') => format!("__FLEXFC{}__", &n[1..]),
        Ty::Float(n) => if *n == "f32" { "float" } else { "double" }.into(),
        Ty::Bool => "bool".into(),
        Ty::Char => "uint32_t".into(),
        Ty::Str => "fl_str".into(),
        Ty::Unit | Ty::Never => "void".into(),
        Ty::Named(n) => format!("S_{}", n),
        Ty::Ref(i, _) | Ty::Boxed(i) if unsized_app(i) => format!("T_dst_{}", mangle(i)),
        Ty::App(..) if unsized_app(t) => format!("T_dst_{}", mangle(t)),
        Ty::Ref(i, _) => match &**i {
            Ty::Named(n) if n == "str" => "fl_str".into(),
            Ty::Slice(e) => format!("T_sl_{}", mangle(e)),
            Ty::Formatter => "FILE*".into(),
            Ty::Dyn(_) => "fl_dyn".into(),
            _ => format!("{}*", cty(i)),
        },
        Ty::Slice(e) => format!("T_sl_{}", mangle(e)),
        Ty::Ptr(i, m) => cty(&Ty::Ref(i.clone(), *m)),
        Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..) | Ty::Vec(_) | Ty::Map(..) | Ty::Set(..) => format!("T_{}", mangle(t)),
        Ty::Dyn(_) => "fl_dyn".into(),
        Ty::App(n, a) => format!("S_{}__{}", n, a.iter().map(mangle).collect::<Vec<_>>().join("_")),
        Ty::String => "fl_string".into(),
        Ty::Boxed(i) => if let Ty::Dyn(_) = **i { "fl_dyn".into() } else { format!("{}*", cty(i)) },
        Ty::Var(id) => format!("__TVC{}__", id),
        Ty::Param(n) => format!("PARAM_{}", n),
        Ty::Closure(id) if *id >= GLOBAL_CLOSURE => format!("T_env_{}*", id - GLOBAL_CLOSURE),
        Ty::FnPtr(..) | Ty::FnBox(..) => format!("T_{}", mangle(t)),
        Ty::Assoc(..) => format!("UNRESOLVED_{}", mangle(t)),
        Ty::ArrayN(..) => format!("UNRESOLVED_{}", mangle(t)),
        Ty::Closure(_) => "int".into(),
        Ty::Formatter => "FILE*".into(),
    }
}

pub fn fty(t: &Ty) -> String {
    if matches!(t, Ty::Unit | Ty::Never) {
        "char".into()
    } else if let Ty::Var(id) = t {
        format!("__TVF{}__", id)
    } else {
        cty(t)
    }
}

// `T name = init` for a pattern binding; unit and never values have no C value, so they are stored as a char
pub fn sval(t: &Ty, code: &str) -> String {
    match t {
        Ty::Unit | Ty::Never => format!("((void)({}), (char)0)", code),
        // not inferred yet: settle picks FL_UNITV or nothing once the type is known
        Ty::Var(id) => format!("__TVW{}__({})", id, code),
        _ => code.to_string(),
    }
}

pub fn vdecl(t: &Ty, name: &str, init: &str) -> String {
    if matches!(t, Ty::Unit | Ty::Never | Ty::Var(_)) {
        format!("{} {} = {}", fty(t), name, sval(t, init))
    } else {
        format!("{} {} = {}", cty(t), name, init)
    }
}

pub fn fname(n: &str) -> String {
    format!("f_{}", n.replace("::", "__"))
}

pub fn inst_name(n: &str, args: &[Ty]) -> String {
    if args.is_empty() {
        fname(n)
    } else {
        format!("{}__{}", fname(n), args.iter().map(mangle).collect::<Vec<_>>().join("_"))
    }
}

pub fn signed(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('i') || n.starts_with('?'))
}

pub fn int_bits(t: &Ty) -> u32 {
    match t {
        Ty::Int(n) => match *n {
            "i8" | "u8" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" | "isize" | "usize" => 64,
            "i128" | "u128" => 128,
            _ => 32,
        },
        _ => 64,
    }
}

// `Self::A` / `<Self as Tr>::A` replaced by the type a trait object fixes for A
fn replace_self_assoc(t: &Ty, binds: &[(String, Ty)]) -> Ty {
    if binds.is_empty() {
        return t.clone();
    }
    let r = |x: &Ty| replace_self_assoc(x, binds);
    match t {
        Ty::Assoc(b, n) if matches!(&**b, Ty::Param(p) if p == "Self") || matches!(&**b, Ty::App(tr, a) if tr == "__tr" && matches!(a.first(), Some(Ty::Param(p)) if p == "Self")) => {
            binds.iter().find(|(bn, _)| bn == n).map_or_else(|| t.clone(), |(_, bt)| bt.clone())
        }
        Ty::Ref(i, mu) => Ty::Ref(Box::new(r(i)), *mu),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(r).collect()),
        Ty::Opt(i) => Ty::Opt(Box::new(r(i))),
        Ty::Res(a, b) => Ty::Res(Box::new(r(a)), Box::new(r(b))),
        Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(r).collect()),
        Ty::Vec(i) => Ty::Vec(Box::new(r(i))),
        Ty::Boxed(i) => Ty::Boxed(Box::new(r(i))),
        Ty::Slice(i) => Ty::Slice(Box::new(r(i))),
        Ty::Array(i, n) => Ty::Array(Box::new(r(i)), *n),
        _ => t.clone(),
    }
}

pub fn subst(t: &Ty, m: &HashMap<String, Ty>) -> Ty {
    match t {
        Ty::Param(n) => m.get(n).cloned().unwrap_or_else(|| t.clone()),
        Ty::Ref(i, mu) => Ty::Ref(Box::new(subst(i, m)), *mu),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| subst(x, m)).collect()),
        Ty::Array(i, n) => Ty::Array(Box::new(subst(i, m)), *n),
        Ty::Opt(i) => Ty::Opt(Box::new(subst(i, m))),
        Ty::Res(a, b) => Ty::Res(Box::new(subst(a, m)), Box::new(subst(b, m))),
        Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(|x| subst(x, m)).collect()),
        Ty::Vec(i) => Ty::Vec(Box::new(subst(i, m))),
        Ty::Boxed(i) => Ty::Boxed(Box::new(subst(i, m))),
        Ty::Ptr(i, mu) => Ty::Ptr(Box::new(subst(i, m)), *mu),
        Ty::Slice(i) => Ty::Slice(Box::new(subst(i, m))),
        Ty::Map(k, v, so) => Ty::Map(Box::new(subst(k, m)), Box::new(subst(v, m)), *so),
        Ty::Set(k, so) => Ty::Set(Box::new(subst(k, m)), *so),
        Ty::Rc(i) => Ty::Rc(Box::new(subst(i, m))),
        Ty::Weak(i) => Ty::Weak(Box::new(subst(i, m))),
        Ty::Assoc(b, n) => Ty::Assoc(Box::new(subst(b, m)), n.clone()),
        Ty::ArrayN(t, n) => match subst(n, m) {
            Ty::Named(k) if k.starts_with('#') => Ty::Array(Box::new(subst(t, m)), k[1..].parse().unwrap_or(0)),
            n2 => Ty::ArrayN(Box::new(subst(t, m)), Box::new(n2)),
        },
        Ty::FnPtr(ps, r, hr) => Ty::FnPtr(ps.iter().map(|x| subst(x, m)).collect(), Box::new(subst(r, m)), *hr),
        Ty::FnBox(ps, r, hr) => Ty::FnBox(ps.iter().map(|x| subst(x, m)).collect(), Box::new(subst(r, m)), *hr),
        t => t.clone(),
    }
}

pub fn struct_fields(g: &Globals, t: &Ty) -> Option<(Vec<(String, Ty)>, bool)> {
    let (n, args) = match t {
        Ty::Named(n) => (n, &[][..]),
        Ty::App(n, a) => (n, &a[..]),
        _ => return None,
    };
    let d = g.structs.get(n)?;
    let m: HashMap<String, Ty> = d.generics.iter().cloned().zip(args.iter().cloned()).collect();
    Some((d.fields.iter().map(|(f, ft)| (f.clone(), norm_assoc(g, &subst(ft, &m)))).collect(), d.tuple))
}

// `x__h12` (an identifier a macro expansion introduced) -> `x`
pub fn unhygiene(n: &str) -> Option<&str> {
    let (base, k) = n.rsplit_once("__h")?;
    (!base.is_empty() && !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit())).then_some(base)
}

// `__gat<B, args..>` (a generic associated type's base with its arguments) -> (B, args)
pub fn gat_split(b: &Ty) -> (Ty, Vec<Ty>) {
    match b {
        Ty::App(n, a) if n == "__gat" && !a.is_empty() => (a[0].clone(), a[1..].to_vec()),
        _ => (b.clone(), vec![]),
    }
}

// bind an impl's generics from the queried base: `__tr<B, trait args..>` on either side carries trait arguments
pub fn assoc_match(target: &Ty, b: &Ty, map: &mut HashMap<String, Ty>) {
    let (tb, ta) = match target { Ty::App(n, a) if n == "__tr" && !a.is_empty() => (a[0].clone(), a[1..].to_vec()), t => (t.clone(), vec![]) };
    let (bb, ba) = match b { Ty::App(n, a) if n == "__tr" && !a.is_empty() => (a[0].clone(), a[1..].to_vec()), t => (t.clone(), vec![]) };
    crate::ext::match_ty(&tb, &bb, map);
    for (p, a) in ta.iter().zip(&ba) {
        crate::ext::match_ty(p, a, map);
    }
}

// the type an associated-type lookup is keyed by (without trait arguments)
pub fn assoc_base(b: &Ty) -> Ty {
    match b { Ty::App(n, a) if n == "__tr" && !a.is_empty() => a[0].clone(), t => t.clone() }
}

// bind a GAT's own parameters (marked '@' in the impl generics list) to its arguments
pub fn gat_bind(ig: &[String], args: &[Ty], map: &mut HashMap<String, Ty>) {
    for (p, a) in ig.iter().filter_map(|g| g.strip_prefix('@')).zip(args) {
        map.insert(p.to_string(), a.clone());
    }
}

// `<B as Trait>::N` inside a type whose B is concrete: the impl's `type N = ..`
pub fn norm_assoc(g: &Globals, t: &Ty) -> Ty {
    let r = |x: &Ty| norm_assoc(g, x);
    match t {
        Ty::Assoc(b, n) => {
            let b0 = r(b);
            let (b, gat_args) = gat_split(&b0);
            if !has_var(&b) && !gat_args.iter().any(has_var) {
                let base = assoc_base(&b);
                let key = crate::syntax::type_key(&base);
                if !g.assoc.contains_key(&(key.clone(), n.clone())) {
                    match (&b, n.as_str()) {
                        (Ty::Int(_), "Err") => return Ty::Named("ParseIntError".into()),
                        (Ty::Float(_), "Err") => return Ty::Named("ParseFloatError".into()),
                        (Ty::Boxed(i) | Ty::Rc(i) | Ty::Ref(i, _), "Target") => return r(i),
                        (Ty::String, "Target") => return Ty::Str,
                        (Ty::Vec(e), "Target") => return Ty::Slice(Box::new(r(e))),
                        (Ty::Int(_) | Ty::Float(_) | Ty::Bool, "Output") => return b.clone(),
                        _ => {}
                    }
                }
                if n == "Output" {
                    match &b {
                        Ty::FnPtr(_, ret, _) | Ty::FnBox(_, ret, _) => return r(ret),
                        Ty::Closure(id) if *id >= GLOBAL_CLOSURE => {
                            if let Some(rt) = g.closure_defs.borrow()[*id - GLOBAL_CLOSURE].ret.clone() {
                                return r(&rt);
                            }
                        }
                        _ => {}
                    }
                }
                let (mkey, entry) = match g.assoc.get(&(key.clone(), n.clone())) {
                    Some(e) => (key.clone(), Some(e)),
                    None if matches!(base, Ty::Boxed(_)) => match g.assoc.get(&("Box___any".to_string(), n.clone())) {
                        Some(e) => ("Box___any".to_string(), Some(e)),
                        None => ("__any".to_string(), g.assoc.get(&("__any".to_string(), n.clone()))),
                    },
                    None => ("__any".to_string(), g.assoc.get(&("__any".to_string(), n.clone()))),
                };
                if let Some((at, ig, target)) = entry {
                    let mut map: HashMap<String, Ty> = HashMap::new();
                    assoc_match(target, &b, &mut map);
                    gat_bind(ig, &gat_args, &mut map);
                    let bs = crate::syntax::IMPL_ASSOC_BOUNDS.lock().unwrap().get(&mkey).cloned();
                    if let Some(bs) = bs {
                        for (pn, an, pat) in &bs {
                            if let Some(pt) = map.get(pn).cloned() {
                                let actual = norm_assoc(g, &Ty::Assoc(Box::new(pt), an.clone()));
                                if !matches!(actual, Ty::Assoc(..)) {
                                    crate::ext::match_ty(pat, &actual, &mut map);
                                }
                            }
                        }
                    }
                    let out = subst(at, &map);
                    if &out != t {
                        return r(&out);
                    }
                }
            }
            Ty::Assoc(Box::new(b0), n.clone())
        }
        Ty::Ref(i, m) => Ty::Ref(Box::new(r(i)), *m),
        Ty::Array(i, n) => Ty::Array(Box::new(r(i)), *n),
        Ty::Opt(i) => Ty::Opt(Box::new(r(i))),
        Ty::Vec(i) => Ty::Vec(Box::new(r(i))),
        Ty::Boxed(i) => Ty::Boxed(Box::new(r(i))),
        Ty::Ptr(i, mu) => Ty::Ptr(Box::new(r(i)), *mu),
        Ty::Slice(i) => Ty::Slice(Box::new(r(i))),
        Ty::Rc(i) => Ty::Rc(Box::new(r(i))),
        Ty::Weak(i) => Ty::Weak(Box::new(r(i))),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(r).collect()),
        Ty::App(n, ts) => Ty::App(n.clone(), ts.iter().map(r).collect()),
        Ty::Res(a, b) => Ty::Res(Box::new(r(a)), Box::new(r(b))),
        Ty::Map(a, b, so) => Ty::Map(Box::new(r(a)), Box::new(r(b)), *so),
        Ty::Set(a, so) => Ty::Set(Box::new(r(a)), *so),
        Ty::FnPtr(ps, q, hr) => Ty::FnPtr(ps.iter().map(r).collect(), Box::new(r(q)), *hr),
        Ty::FnBox(ps, q, hr) => Ty::FnBox(ps.iter().map(r).collect(), Box::new(r(q)), *hr),
        _ => t.clone(),
    }
}

pub fn enum_variants(g: &Globals, t: &Ty) -> Option<Vec<(String, Vec<(String, Ty)>, bool)>> {
    let (n, args) = match t {
        Ty::Named(n) => (n, &[][..]),
        Ty::App(n, a) => (n, &a[..]),
        _ => return None,
    };
    let d = g.enums.get(n)?;
    let m: HashMap<String, Ty> = d.generics.iter().cloned().zip(args.iter().cloned()).collect();
    Some(d.variants.iter().map(|(v, fs, s)| (v.clone(), fs.iter().map(|(f, ft)| (f.clone(), norm_assoc(g, &subst(ft, &m)))).collect(), *s)).collect())
}

// the number in `packed` / `packed(n)` / `align(n)` (decimal, hex, octal or binary, with `_` separators)
pub fn repr_num(reprs: &[String], p: &str) -> Option<u64> {
    reprs
        .iter()
        .filter_map(|r| {
            if r == p {
                return Some(1);
            }
            let x = r.strip_prefix(p)?.strip_prefix('(')?.strip_suffix(')')?.trim().replace('_', "");
            let (digits, radix) = if let Some(h) = x.strip_prefix("0x") { (h.to_string(), 16) } else if let Some(o) = x.strip_prefix("0o") { (o.to_string(), 8) } else if let Some(b) = x.strip_prefix("0b") { (b.to_string(), 2) } else { (x, 10) };
            u64::from_str_radix(&digits, radix).ok()
        })
        .max()
}

// #[repr(packed(n))] / #[repr(align(n))] as C: (text before the struct, attribute after its body, text after)
pub fn repr_c(n: &str) -> (String, String, String) {
    let reprs = reprs_of(n);
    let num = |p: &str| repr_num(&reprs, p);
    let (pre, post) = match num("packed") {
        Some(k) => (format!("#pragma pack(push, {})\n", k), "#pragma pack(pop)\n".to_string()),
        None => (String::new(), String::new()),
    };
    let attr = num("align").map_or(String::new(), |a| format!(" __attribute__((aligned({})))", a));
    (pre, attr, post)
}

// Rust's layout of a type (size, align, number of invalid bit patterns usable as niches), as rustc computes it
// for size_of / align_of; None when flint cannot tell (the C sizeof is used then)
pub fn rust_layout(t: &Ty, g: &Globals) -> Option<(u64, u64, u128)> {
    fn up(x: u64, a: u64) -> u64 {
        (x + a - 1) / a * a
    }
    fn int_size(n: &str) -> u64 {
        match n {
            "i8" | "u8" => 1,
            "i16" | "u16" => 2,
            "i32" | "u32" => 4,
            "i128" | "u128" => 16,
            n if n.starts_with('?') => 4, // an integer literal not yet pinned down defaults to i32
            _ => 8,
        }
    }
    // fields laid out in order (C) or reordered by rustc; `pack` caps field alignment
    fn record(fs: &[(u64, u64, u128)], reorder: bool, pack: Option<u64>, prefix: u64) -> (u64, u64, u128) {
        let mut v: Vec<(u64, u64, u128)> = fs.iter().map(|&(s, a, n)| (s, pack.map_or(a, |p| a.min(p)), n)).collect();
        if reorder {
            if prefix > 0 {
                v.sort_by_key(|f| f.1);
            } else {
                v.sort_by_key(|f| std::cmp::Reverse(f.1));
            }
        }
        let mut off = prefix;
        let mut al = 1;
        let mut niche = 0;
        for (s, a, n) in v {
            off = up(off, a) + s;
            al = al.max(a);
            niche = niche.max(n);
        }
        (off, al, niche)
    }
    fn enum_layout(vs: &[Vec<Ty>], discrs: &[i64], reprs: &[String], g: &Globals) -> Option<(u64, u64, u128)> {
        let fl: Vec<Vec<(u64, u64, u128)>> = vs.iter().map(|v| v.iter().map(|x| rust_layout(x, g)).collect::<Option<Vec<_>>>()).collect::<Option<_>>()?;
        let int_repr = reprs.iter().find_map(|r| match r.as_str() {
            "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "u128" | "i128" | "usize" | "isize" => Some(int_size(r)),
            _ => None,
        });
        let c = reprs.iter().any(|r| r == "C");
        let nv = vs.len() as u128;
        let fieldless = fl.iter().all(|v| v.is_empty());
        if int_repr.is_some() || c {
            let tag = int_repr.unwrap_or(4);
            let niche = (1u128 << (8 * tag).min(127)).saturating_sub(nv);
            if fieldless {
                return Some((tag, tag, niche));
            }
            if c {
                // struct { tag; union { struct {fields}.. } }
                let us: Vec<(u64, u64, u128)> = fl.iter().map(|v| record(v, false, None, 0)).collect();
                let ua = us.iter().map(|x| x.1).max().unwrap_or(1);
                let usz = up(us.iter().map(|x| x.0).max().unwrap_or(0), ua);
                let a = ua.max(tag);
                return Some((up(up(tag, ua) + usz, a), a, niche));
            }
            // a union of repr(C) structs that each start with the tag
            let mut size = 0;
            let mut al = tag;
            for v in &fl {
                let (s, a, _) = record(v, false, None, tag);
                size = size.max(s);
                al = al.max(a);
            }
            return Some((up(size, al), al, niche));
        }
        if vs.is_empty() {
            return Some((0, 1, 0));
        }
        if vs.len() == 1 {
            let (s, a, n) = record(&fl[0], true, None, 0);
            return Some((up(s, a), a, n));
        }
        let lo = *discrs.iter().min().unwrap_or(&0);
        let hi = *discrs.iter().max().unwrap_or(&0);
        let tag: u64 = if lo >= 0 {
            if hi <= 0xff { 1 } else if hi <= 0xffff { 2 } else if hi <= 0xffff_ffff { 4 } else { 8 }
        } else if lo >= -0x80 && hi <= 0x7f {
            1
        } else if lo >= -0x8000 && hi <= 0x7fff {
            2
        } else if lo >= -0x8000_0000 && hi <= 0x7fff_ffff {
            4
        } else {
            8
        };
        let tag_niche = (1u128 << (8 * tag)).saturating_sub((hi as i128 - lo as i128 + 1) as u128);
        if fieldless {
            return Some((tag, tag, tag_niche));
        }
        let mut al = tag;
        let mut size = 0;
        for v in &fl {
            let (s, a, _) = record(v, true, None, tag);
            size = size.max(s);
            al = al.max(a);
        }
        let tagged = (up(size, al), al, tag_niche);
        // niche filling: one variant carries data, the others are zero-sized and fit in its invalid values
        let recs: Vec<(u64, u64, u128)> = fl.iter().map(|v| { let (s, a, n) = record(v, true, None, 0); (up(s, a), a, n) }).collect();
        let big: Vec<usize> = (0..recs.len()).filter(|&i| recs[i].0 > 0).collect();
        if big.len() == 1 {
            let (s, _, n) = recs[big[0]];
            let al = recs.iter().map(|x| x.1).max().unwrap_or(1);
            if n >= nv - 1 && up(s, al) <= tagged.0 {
                return Some((up(s, al), al, n - (nv - 1)));
            }
        }
        Some(tagged)
    }
    // a pointer to an unsized type is fat; a struct is unsized when its last field is (through any nesting)
    fn unsized_ty(i: &Ty, g: &Globals, depth: usize) -> bool {
        match i {
            Ty::Slice(_) | Ty::Str | Ty::Dyn(_) => true,
            Ty::Named(n) if n == "str" => true,
            Ty::Named(_) | Ty::App(..) if depth < 8 => unsized_app(i) || struct_fields(g, i).map_or(false, |(fs, _)| fs.last().map_or(false, |f| unsized_ty(&f.1, g, depth + 1))),
            _ => false,
        }
    }
    let ptr = |i: &Ty| -> (u64, u64, u128) {
        if unsized_ty(i, g, 0) { (16, 8, 1) } else { (8, 8, 1) }
    };
    Some(match t {
        Ty::Int(n) => (int_size(n), int_size(n), 0),
        Ty::Float(n) => if *n == "f32" { (4, 4, 0) } else { (8, 8, 0) },
        Ty::Bool => (1, 1, 254),
        Ty::Char => (4, 4, (1u128 << 32) - 0x110000),
        Ty::Unit | Ty::Never => (0, 1, 0),
        Ty::Str => (16, 8, 1),
        Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => ptr(i),
        Ty::Ptr(i, _) | Ty::Weak(i) => { let (a, b, _) = ptr(i); (a, b, 0) }
        Ty::FnPtr(_, _, tag) if *tag >= crate::syntax::FN_ITEM_BIT => (0, 1, 0),
        Ty::FnPtr(..) => (8, 8, 1),
        Ty::FnBox(..) => (16, 8, 1),
        Ty::Vec(_) | Ty::String => (24, 8, 1u128 << 63),
        Ty::Tuple(ts) => {
            let fs = ts.iter().map(|x| rust_layout(x, g)).collect::<Option<Vec<_>>>()?;
            let (s, a, n) = record(&fs, true, None, 0);
            (up(s, a), a, n)
        }
        Ty::Array(i, k) => {
            let (s, a, n) = rust_layout(i, g)?;
            (s * *k as u64, a, if *k > 0 { n } else { 0 })
        }
        Ty::Opt(i) => return enum_layout(&[vec![], vec![(**i).clone()]], &[0, 1], &[], g),
        Ty::Res(a, b) => return enum_layout(&[vec![(**a).clone()], vec![(**b).clone()]], &[0, 1], &[], g),
        Ty::Named(n) if crate::syntax::simd_bytes(n).is_some() && g.structs.contains_key(n) => {
            let b = crate::syntax::simd_bytes(n).unwrap();
            (b, b, 0)
        }
        Ty::Named(n) | Ty::App(n, _) => {
            let reprs = reprs_of(n);
            let num = |p: &str| repr_num(&reprs, p);
            let align = num("align").unwrap_or(1);
            if let Some((fs, _)) = struct_fields(g, t) {
                let fl = fs.iter().map(|x| rust_layout(&x.1, g)).collect::<Option<Vec<_>>>()?;
                let (s, a, n) = if g.structs.get(n).map_or(false, |d| d.union) {
                    // a union: its largest field, aligned to its most aligned field (capped by `packed`)
                    let a = fl.iter().map(|x| num("packed").map_or(x.1, |p| x.1.min(p))).max().unwrap_or(1);
                    (fl.iter().map(|x| x.0).max().unwrap_or(0), a, 0)
                } else {
                    record(&fl, !reprs.iter().any(|r| r == "C"), num("packed"), 0)
                };
                let a = a.max(align);
                (up(s, a), a, n)
            } else {
                let vs = enum_variants(g, t)?;
                let d = g.enums.get(n)?;
                let tys: Vec<Vec<Ty>> = vs.iter().map(|v| v.1.iter().map(|f| f.1.clone()).collect()).collect();
                let (s, a, n) = enum_layout(&tys, &d.discrs, &reprs, g)?;
                let a = a.max(align);
                (up(s, a), a, n)
            }
        }
        _ => return None,
    })
}

// where rustc puts each field of a tuple or struct (in declaration order): fields are grouped by alignment
// (arrays count by their size), larger groups first, and within a group the field with the largest niche goes to
// the front, or to the back when that brings the niche nearer an edge of the type. A tuple's last field stays
// last (it may be unsized), and `repr(C)` keeps declaration order. None for types whose layout is not modelled.
pub fn rust_offsets(t: &Ty, g: &Globals) -> Option<Vec<u64>> {
    rust_fields(t, g).map(|x| x.0)
}

// the largest niche of a type: (how many values it can hold, its offset, its size)
fn rust_niche(t: &Ty, g: &Globals) -> Option<(u128, u64, u64)> {
    let (_, _, count) = rust_layout(t, g)?;
    if count == 0 {
        return None;
    }
    match t {
        Ty::Bool => Some((count, 0, 1)),
        Ty::Char => Some((count, 0, 4)),
        Ty::Array(i, k) if *k > 0 => rust_niche(i, g),
        Ty::Tuple(_) => rust_fields(t, g)?.2,
        Ty::Named(n) | Ty::App(n, _) if g.structs.contains_key(n) => rust_fields(t, g)?.2,
        Ty::Named(_) | Ty::App(..) | Ty::Opt(_) | Ty::Res(..) => Some((count, 0, 1)),
        _ => Some((count, 0, 8)),
    }
}

// (field offsets in declaration order, size before tail padding, largest niche)
fn rust_fields(t: &Ty, g: &Globals) -> Option<(Vec<u64>, u64, Option<(u128, u64, u64)>)> {
    let (tys, last_fixed, reorder, pack): (Vec<Ty>, bool, bool, Option<u64>) = match t {
        Ty::Tuple(ts) => (ts.clone(), true, true, None),
        Ty::Named(n) | Ty::App(n, _) => {
            let (fs, _) = struct_fields(g, t)?;
            if g.structs.get(n).map_or(true, |d| d.union) {
                return None;
            }
            let reprs = reprs_of(n);
            let pack = reprs.iter().find_map(|r| if r == "packed" { Some(1) } else { r.strip_prefix("packed(").and_then(|x| x.trim_end_matches(')').parse().ok()) });
            (fs.into_iter().map(|f| f.1).collect(), UNSIZED_TAIL.lock().unwrap().contains_key(n), !reprs.iter().any(|r| r == "C"), pack)
        }
        _ => return None,
    };
    let n = tys.len();
    // an unsized tail comes last whatever it is
    let unsized_last = last_fixed && tys.last().map_or(false, |x| matches!(x, Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) || unsized_app(x));
    let mut fl = Vec::new();
    let mut niches = Vec::new();
    for (k, x) in tys.iter().enumerate() {
        if unsized_last && k + 1 == n {
            fl.push((0, 1, 0));
            niches.push(None);
        } else {
            fl.push(rust_layout(x, g)?);
            niches.push(rust_niche(x, g));
        }
    }
    let end = if last_fixed { n.saturating_sub(1) } else { n };
    let max_align = fl[..end].iter().map(|f| f.1).max().unwrap_or(1);
    let largest = niches[..end].iter().map(|x| x.map_or(0, |v| v.0)).max().unwrap_or(0);
    let place = |start: bool| -> (Vec<u64>, u64, Option<(u128, u64, u64)>) {
        let mut order: Vec<usize> = (0..n).collect();
        if reorder && n > 1 {
            let nsize = |i: usize| niches[i].map_or(0, |v| v.0);
            let group = |i: usize| -> u64 {
                let f = &fl[i];
                match pack {
                    Some(p) => f.1.min(p),
                    None => {
                        let by_size = f.1.max(f.0).trailing_zeros() as u64;
                        if largest == 0 {
                            by_size
                        } else if start {
                            by_size.min(max_align.trailing_zeros() as u64)
                        } else if nsize(i) == largest {
                            f.1.trailing_zeros() as u64
                        } else {
                            by_size
                        }
                    }
                }
            };
            order[..end].sort_by_key(|&i| {
                let inner = match niches[i] {
                    Some((_, off, len)) => if start { off as i128 } else { -((fl[i].0 - len - off) as i128) - 1 },
                    None => if start { 0 } else { -1 },
                };
                (std::cmp::Reverse(group(i)), if start { -(nsize(i).min(i128::MAX as u128) as i128) } else { nsize(i).min(i128::MAX as u128) as i128 }, inner)
            });
        }
        let mut offs = vec![0u64; n];
        let mut off = 0u64;
        let mut niche: Option<(u128, u64, u64)> = None;
        for i in order {
            let a = pack.map_or(fl[i].1, |p| fl[i].1.min(p)).max(1);
            off = (off + a - 1) / a * a;
            offs[i] = off;
            if let Some((c, o, l)) = niches[i] {
                let better = match niche {
                    None => true,
                    Some((best, _, _)) => if start { c > best } else { c >= best },
                };
                if better {
                    niche = Some((c, off + o, l));
                }
            }
            off += fl[i].0;
        }
        (offs, off, niche)
    };
    let first = place(true);
    if let (Some((_, head, len)), true, false) = (first.2, n > 1, last_fixed) {
        let al = fl.iter().map(|f| pack.map_or(f.1, |p| f.1.min(p))).max().unwrap_or(1).max(1);
        let size = (first.1 + al - 1) / al * al;
        let tail = size.saturating_sub(head + len);
        if head != 0 && tail > 0 {
            // the niche sits inside: try it at the far end, and keep that if it lands nearer an edge
            let alt = place(false);
            if let Some((_, alt_head, _)) = alt.2 {
                if alt_head > head && alt_head > tail {
                    return Some(alt);
                }
            }
        }
    }
    Some(first)
}

fn fwd_def(t: &Ty, out: &mut Vec<String>, seen: &mut HashSet<String>) {
    if let Ty::Ref(i, _) | Ty::Ptr(i, _) = t {
        if let Ty::Slice(e) = &**i {
            // a slice reference is a small struct: define it outright
            fwd_def(e, out, seen);
            let n = cty(&Ty::Ref(i.clone(), false));
            if seen.insert(n.clone()) {
                out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef struct {0} {{ {1}* p; uint64_t len; }} {0};\n#endif\n", n, fty(e)));
            }
            return;
        }
    }
    if let Ty::Ref(i, _) | Ty::Rc(i) | Ty::Weak(i) | Ty::Boxed(i) | Ty::Ptr(i, _) = t {
        return fwd_def(i, out, seen);
    }
    if matches!(t, Ty::Opt(p) if opt_ptr_form(p)) {
        return; // a pointer typedef, defined in full where it is needed
    }
    if matches!(t, Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..) | Ty::Vec(_) | Ty::App(..) | Ty::Map(..) | Ty::Set(..)) {
        let n = cty(t);
        if seen.insert(format!("fwd {}", n)) {
            out.push(format!("#ifndef F_{0}\n#define F_{0}\ntypedef struct {0} {0};\n#endif\n", n));
        }
    }
}

// C definitions for composite types, dependencies first, guarded so a chunk can carry a definition several times
// an element reached through a pointer: a forward declaration is enough, except for typedefs (fn pointers)
fn elem_def(t: &Ty, g: &Globals, out: &mut Vec<String>, seen: &mut HashSet<String>) {
    if matches!(t, Ty::FnPtr(..) | Ty::FnBox(..)) || has_ptr_opt(t) {
        composite_defs(t, g, out, seen);
    } else {
        fwd_def(t, out, seen);
    }
}

thread_local! {
    static ANON_ELEMS: RefCell<HashMap<String, Vec<Ty>>> = RefCell::new(HashMap::new());
}

// the anonymous element types (tuples, Options, ..) of the Vecs reachable by value from t, through struct fields and
// enum variants: composite_defs only declares a Vec's element, and code over the elements needs them defined
fn anon_vec_elems(t: &Ty, g: &Globals) -> Vec<Ty> {
    let key = mangle(t);
    if let Some(v) = ANON_ELEMS.with(|c| c.borrow().get(&key).cloned()) {
        return v;
    }
    let mut out: Vec<Ty> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut work = vec![t.clone()];
    while let Some(t) = work.pop() {
        if !seen.insert(mangle(&t)) {
            continue;
        }
        match &t {
            Ty::Vec(e) => {
                if matches!(**e, Ty::Tuple(_) | Ty::Opt(_) | Ty::Res(..) | Ty::Array(..) | Ty::Vec(_)) {
                    out.push((**e).clone());
                }
                work.push((**e).clone());
            }
            Ty::Tuple(ts) => work.extend(ts.iter().cloned()),
            Ty::Opt(i) | Ty::Array(i, _) | Ty::Boxed(i) => work.push((**i).clone()),
            Ty::Res(a, b) => {
                work.push((**a).clone());
                work.push((**b).clone());
            }
            // a map's keys and values live behind pointers too
            Ty::Map(a, b, _) => {
                for x in [a, b] {
                    if matches!(**x, Ty::Tuple(_) | Ty::Opt(_) | Ty::Res(..) | Ty::Array(..) | Ty::Vec(_)) {
                        out.push((**x).clone());
                    }
                    work.push((**x).clone());
                }
            }
            Ty::Set(a, _) => {
                if matches!(**a, Ty::Tuple(_) | Ty::Opt(_) | Ty::Res(..) | Ty::Array(..) | Ty::Vec(_)) {
                    out.push((**a).clone());
                }
                work.push((**a).clone());
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some((fs, _)) = struct_fields(g, &t) {
                    work.extend(fs.into_iter().map(|f| f.1));
                } else if let Some(vs) = enum_variants(g, &t) {
                    for v in vs {
                        work.extend(v.1.into_iter().map(|f| f.1));
                    }
                }
            }
            _ => {}
        }
    }
    ANON_ELEMS.with(|c| c.borrow_mut().insert(key, out.clone()));
    out
}

pub fn composite_defs(t: &Ty, g: &Globals, out: &mut Vec<String>, seen: &mut HashSet<String>) {
    if let Ty::Rc(i) | Ty::Weak(i) | Ty::Ptr(i, _) = t {
        return composite_defs(&Ty::Ref(i.clone(), true), g, out, seen);
    }
    // an unsized struct (slice tail): its storage struct (flexible array member) and the fat pointer
    if let Ty::Ref(i, _) | Ty::Boxed(i) = t {
        if unsized_app(i) {
            return composite_defs(i, g, out, seen);
        }
    }
    if unsized_dyn(t).is_some() {
        // a trait-object tail: storage holds the sized prefix (`_end` marks where it stops); the fat pointer is
        // (object start, vtable, alignment of the concrete tail) so the tail's offset can be computed
        let store = unsized_store(t);
        let fat = cty(t);
        if !seen.insert(fat.clone()) {
            return;
        }
        let fs = struct_fields(g, t).map(|f| f.0).unwrap_or_default();
        let mut body = String::new();
        // the fat pointer first: a prefix field may hold one (`next: Option<&S<dyn Tr>>`)
        out.push(format!("#ifndef P_{0}\n#define P_{0}\ntypedef struct {0} {{ char* p; const void** vt; uint64_t al; }} {0};\n#endif\n", fat));
        for (k, (f, ft)) in fs.iter().enumerate() {
            if k + 1 == fs.len() {
                if let Ty::App(..) = ft {
                    composite_defs(ft, g, out, seen); // the inner storage, for its alignment
                }
            } else {
                composite_defs(ft, g, out, seen);
                body.push_str(&format!(" {} m_{};", fty(ft), f));
            }
        }
        out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{{1} char _end[0]; }};\n#endif\n", store, body));
        return;
    }
    if let Some(e) = unsized_elem(t) {
        let Ty::App(n, a) = t else { return };
        let store = format!("S_{}__{}", n, a.iter().map(mangle).collect::<Vec<_>>().join("_"));
        let fat = cty(t);
        if !seen.insert(fat.clone()) {
            return;
        }
        let fs = struct_fields(g, t).map(|f| f.0).unwrap_or_default();
        let mut body = String::new();
        out.push(format!("#ifndef P_{0}\n#define P_{0}\ntypedef struct {0} {{ struct {1}* p; uint64_t len; }} {0};\n#endif\n", fat, store));
        for (k, (f, ft)) in fs.iter().enumerate() {
            if k + 1 == fs.len() {
                match ft {
                    Ty::Slice(_) => {
                        composite_defs(&e, g, out, seen);
                        if body.is_empty() {
                            body.push_str(" char _fam[0];"); // C wants a member before a flexible array
                        }
                        body.push_str(&format!(" {} m_{}[];", fty(&e), f));
                    }
                    inner => {
                        composite_defs(inner, g, out, seen);
                        let Ty::App(m, b) = inner else { continue };
                        body.push_str(&format!(" struct S_{}__{} m_{};", m, b.iter().map(mangle).collect::<Vec<_>>().join("_"), f));
                    }
                }
            } else {
                composite_defs(ft, g, out, seen);
                body.push_str(&format!(" {} m_{};", fty(ft), f));
            }
        }
        out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{{1} }};\n#endif\n", store, body));
        return;
    }
    match t {
        Ty::Ref(i, _) | Ty::Boxed(i) => {
            if let Ty::Slice(e) = &**i {
                elem_def(e, g, out, seen);
                let n = cty(&Ty::Ref(i.clone(), false));
                if seen.insert(n.clone()) {
                    out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef struct {0} {{ {1}* p; uint64_t len; }} {0};\n#endif\n", n, fty(e)));
                }
                return;
            }
            if let Ty::FnPtr(..) | Ty::FnBox(..) = &**i {
                // a function pointer typedef cannot be declared ahead: define it fully
                return composite_defs(i, g, out, seen);
            }
            if let Ty::Ref(j, _) = &**i {
                if let Ty::Slice(_) | Ty::FnPtr(..) | Ty::FnBox(..) = &**j {
                    return composite_defs(i, g, out, seen); // &&[T]: the slice typedef must exist
                }
            }
            if let Ty::Closure(id) = &**i {
                if *id >= GLOBAL_CLOSURE {
                    return composite_defs(i, g, out, seen);
                }
            }
            if has_ptr_opt(i) {
                return composite_defs(i, g, out, seen);
            }
            fwd_def(i, out, seen);
            return;
        }
        Ty::Slice(e) => return composite_defs(&Ty::Ref(Box::new(Ty::Slice(e.clone())), false), g, out, seen),
        Ty::FnPtr(ps, r, _) | Ty::FnBox(ps, r, _) => {
            for x in ps.iter().chain(std::iter::once(&**r)) {
                composite_defs(x, g, out, seen);
            }
            let n = cty(t);
            if seen.insert(n.clone()) {
                let ret = cty(r);
                let mut args: Vec<String> = ps.iter().map(cty).collect();
                if let Ty::FnBox(..) = t {
                    args.insert(0, "void*".into());
                    out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef struct {0} {{ void* env; {1} (*f)({2}); }} {0};\n#endif\n", n, ret, args.join(", ")));
                } else {
                    if args.is_empty() {
                        args.push("void".into());
                    }
                    out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef {1} (*{0})({2});\n#endif\n", n, ret, args.join(", ")));
                }
            }
            return;
        }
        Ty::Closure(id) if *id >= GLOBAL_CLOSURE => {
            let gid = id - GLOBAL_CLOSURE;
            let n = format!("T_env_{}", gid);
            if seen.insert(n.clone()) {
                let def = g.closure_defs.borrow()[gid].clone();
                let mut fields = String::new();
                for (cn, ct) in &def.caps {
                    elem_def(ct, g, out, seen);
                    fields.push_str(&format!(" {}* m_{};", fty(ct), cn));
                }
                out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef struct {0} {{{1} char _u; }} {0};\n#endif\n", n, fields));
            }
            return;
        }
        Ty::Map(k, v, _) => {
            elem_def(k, g, out, seen);
            elem_def(v, g, out, seen);
            fwd_def(t, out, seen);
            let n = cty(t);
            if seen.insert(n.clone()) {
                out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{ {1}* k; {2}* v; uint64_t len, cap; int64_t* ix; uint64_t icap; }};\n#endif\n", n, fty(k), fty(v)));
            }
            return;
        }
        Ty::Set(k, _) => {
            elem_def(k, g, out, seen);
            fwd_def(t, out, seen);
            let n = cty(t);
            if seen.insert(n.clone()) {
                out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{ {1}* k; char* v; uint64_t len, cap; int64_t* ix; uint64_t icap; }};\n#endif\n", n, fty(k)));
            }
            return;
        }
        Ty::Vec(e) => {
            elem_def(e, g, out, seen);
            fwd_def(t, out, seen);
            let n = cty(t);
            if seen.insert(n.clone()) {
                out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{ {1}* p; uint64_t len, cap; }};\n#endif\n", n, fty(e)));
            }
            return;
        }
        Ty::Tuple(ts) => ts.iter().for_each(|x| composite_defs(x, g, out, seen)),
        Ty::Array(i, _) | Ty::Opt(i) => composite_defs(i, g, out, seen),
        Ty::Res(a, b) => {
            composite_defs(a, g, out, seen);
            composite_defs(b, g, out, seen);
        }
        Ty::App(..) => {
            fwd_def(t, out, seen);
            if !seen.insert(cty(t)) {
                return;
            }
            let mut deps: Vec<Ty> = Vec::new();
            if let Some((fs, _)) = struct_fields(g, t) {
                deps.extend(fs.into_iter().map(|x| x.1));
            } else if let Some(vs) = enum_variants(g, t) {
                deps.extend(vs.into_iter().flat_map(|v| v.1.into_iter().map(|x| x.1)));
            }
            for d in &deps {
                composite_defs(d, g, out, seen);
            }
            let n = cty(t);
            let body = if let Some((fs, _)) = struct_fields(g, t) {
                let mut b: String = fs.iter().map(|(f, ft)| format!(" {} m_{};", fty(ft), f)).collect();
                if fs.is_empty() {
                    b.push_str(" char _unit;");
                }
                // a generic union: its fields share storage
                if matches!(t, Ty::App(n, _) if g.structs.get(n).map_or(false, |d| d.union)) && !fs.is_empty() {
                    b = format!(" union {{{} }};", b);
                }
                b
            } else {
                let vs = enum_variants(g, t).unwrap_or_default();
                let rt = match t { Ty::Named(n) | Ty::App(n, _) => enum_repr_tag(g, n), _ => None };
                let mut b = match rt {
                    Some(ct) => format!(" union {{ {} tag; union {{", ct),
                    None => format!(" {} tag; union {{", match t { Ty::Named(n) | Ty::App(n, _) => enum_plain_tag(g, n), _ => "uint32_t" }),
                };
                for (vn, fs, _) in &vs {
                    b.push_str(" struct {");
                    if let Some(ct) = rt {
                        b.push_str(&format!(" {} _t;", ct));
                    } else if fs.is_empty() {
                        b.push_str(" char _e;");
                    }
                    for (f, ft) in fs {
                        b.push_str(&format!(" {} m_{};", fty(ft), f));
                    }
                    b.push_str(&format!(" }} v_{};", vn));
                }
                b.push_str(if rt.is_some() { " } u; };" } else { " } u;" });
                // a fieldless enum is just its tag
                match t {
                    Ty::Named(n) | Ty::App(n, _) if enum_int_tag(g, n).is_some() => format!(" {} tag;", enum_int_tag(g, n).unwrap()),
                    _ => b,
                }
            };
            let base = match t { Ty::App(b, _) => b.clone(), _ => String::new() };
            let (pre, attr, post) = repr_c(&base);
            out.push(format!("#ifndef D_{0}\n#define D_{0}\n{2}struct {0} {{{1} }}{3};\n{4}#endif\n", n, body, pre, attr, post));
            return;
        }
        _ => return,
    }
    let name = cty(t);
    if !seen.insert(name.clone()) {
        return;
    }
    if let Ty::Opt(p) = t {
        if opt_ptr_form(p) {
            out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef {1} {0};\n#define OS_{0}(c) ((c) != 0)\n#define OV_{0}(c) (c)\n#define OJ_{0}(v) (({0})v)\n#define ON_{0} (({0})0)\n#define OO_{0}(t, v) (t ? ({0})v : ({0})0)\n#endif\n", name, cty(p)));
            return;
        }
        if let Some(path) = opt_niche_field(p, g, 0) {
            fwd_def(t, out, seen);
            out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{ {1} val; }};\n#define OS_{0}(c) ((c).val{2} != 0)\n#define OV_{0}(c) ((c).val)\n#define OJ_{0}(v) (({0}){{ .val = v }})\n#define ON_{0} (({0}){{ 0 }})\n#define OO_{0}(t, v) (t ? ({0}){{ .val = v }} : ({0}){{ 0 }})\n#endif\n", name, fty(p), path));
            return;
        }
    }
    let body = match t {
        Ty::Tuple(ts) => ts.iter().enumerate().map(|(i, x)| format!("{} m_{};", fty(x), i)).collect::<Vec<_>>().join(" "),
        Ty::Array(i, n) => format!("{} a[{}];", fty(i), (*n).max(1)),
        Ty::Opt(i) => format!("uint8_t tag; {} val;", fty(i)),
        Ty::Res(a, b) => format!("uint8_t tag; union {{ {} ok; {} err; }} u;", fty(a), fty(b)),
        _ => unreachable!(),
    };
    fwd_def(t, out, seen);
    let macros = if let Ty::Opt(_) = t {
        format!("#define OS_{0}(c) ((c).tag)\n#define OV_{0}(c) ((c).val)\n#define OJ_{0}(v) (({0}){{ .tag = 1, .val = v }})\n#define ON_{0} (({0}){{ .tag = 0 }})\n#define OO_{0}(t, v) (({0}){{ .tag = t, .val = v }})\n", name)
    } else {
        String::new()
    };
    out.push(format!("#ifndef D_{0}\n#define D_{0}\nstruct {0} {{ {1} }};\n{2}#endif\n", name, body, macros));
}

pub const RUNTIME: &str = include_str!("runtime.h");

pub fn header(p: &Program, g: &Globals) -> R<String> {
    let mut h = String::from(RUNTIME);
    let mut names: Vec<&String> = g.structs.keys().chain(g.enums.keys()).collect();
    names.sort();
    let concrete: Vec<&String> = names
        .iter()
        .copied()
        .filter(|n| g.structs.get(*n).map_or(true, |d| d.generics.is_empty()) && g.enums.get(*n).map_or(true, |d| d.generics.is_empty()))
        .collect();
    if concrete.iter().any(|n| crate::syntax::simd_bytes(n).is_some() && g.structs.contains_key(*n)) {
        h.push_str("#include <immintrin.h>\n");
    }
    for n in &concrete {
        if crate::syntax::simd_bytes(n).is_some() && g.structs.contains_key(*n) {
            // a core::arch vector type is the C compiler's own
            h.push_str(&format!("typedef {0} S_{0};\n", n));
            continue;
        }
        h.push_str(&format!("typedef struct S_{0} S_{0};\n", n));
    }
    let mut done: HashSet<String> = HashSet::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut out = String::new();
    // does generic `base` hold its parameter `k` by value in some field (not only behind a pointer, a Box, a Vec
    // or PhantomData)? `Atomic<T> { data: AtomicUsize, _marker: PhantomData<*mut T> }` does not
    fn holds_by_value(t: &Ty, p: &str) -> bool {
        match t {
            Ty::Param(x) => x == p,
            Ty::Tuple(ts) => ts.iter().any(|x| holds_by_value(x, p)),
            Ty::Array(i, _) | Ty::Opt(i) => holds_by_value(i, p),
            Ty::Res(a, b) => holds_by_value(a, p) || holds_by_value(b, p),
            Ty::App(n, a) if n == "PhantomData" => { let _ = a; false }
            Ty::App(_, a) => a.iter().any(|x| holds_by_value(x, p)),
            _ => false,
        }
    }
    thread_local! { static NAMED_G: std::cell::RefCell<Vec<(String, Vec<String>, Vec<Ty>)>> = Default::default(); }
    NAMED_G.with(|c| *c.borrow_mut() = g.structs.iter().filter(|(_, d)| !d.generics.is_empty()).map(|(n, d)| (n.clone(), d.generics.clone(), d.fields.iter().map(|f| f.1.clone()).collect())).collect());
    fn named_in(t: &Ty, v: &mut Vec<String>) {
        match t {
            Ty::Named(n) if n.starts_with('#') => {} // a const generic argument, not a type
            Ty::Named(n) => v.push(n.clone()),
            Ty::Tuple(ts) => ts.iter().for_each(|x| named_in(x, v)),
            Ty::Array(i, _) | Ty::Opt(i) => named_in(i, v),
            Ty::App(n, _) if n == "PhantomData" => {}
            Ty::App(n, a) => {
                // only the arguments the generic holds by value make this type contain them
                let def = NAMED_G.with(|c| c.borrow().iter().find(|d| &d.0 == n).cloned());
                for (k, x) in a.iter().enumerate() {
                    let by_value = match &def {
                        Some((_, gens, fields)) => gens.get(k).map_or(true, |p| fields.iter().any(|f| holds_by_value(f, p))),
                        None => true,
                    };
                    if by_value {
                        named_in(x, v);
                    }
                }
            }
            Ty::Res(a, b) => {
                named_in(a, v);
                named_in(b, v);
            }
            _ => {}
        }
    }
    fn visit(n: &str, g: &Globals, done: &mut HashSet<String>, seen: &mut HashSet<String>, stack: &mut Vec<String>, out: &mut String) -> R<()> {
        if done.contains(n) {
            return Ok(());
        }
        if crate::syntax::simd_bytes(n).is_some() && g.structs.contains_key(n) {
            done.insert(n.into());
            return Ok(());
        }
        if stack.iter().any(|s| s == n) {
            return Err(format!("type {} contains itself by value (use Box for recursive types)", n));
        }
        stack.push(n.into());
        let t = Ty::Named(n.into());
        let fields: Vec<Ty> = if let Some((f, _)) = struct_fields(g, &t) {
            f.into_iter().map(|x| x.1).collect()
        } else if let Some(vs) = enum_variants(g, &t) {
            vs.into_iter().flat_map(|v| v.1.into_iter().map(|x| x.1)).collect()
        } else {
            return Err(format!("unknown type {}", n));
        };
        for ft in &fields {
            let mut deps = Vec::new();
            named_in(ft, &mut deps);
            for d in deps {
                if g.structs.get(&d).map_or(false, |x| !x.generics.is_empty()) || g.enums.get(&d).map_or(false, |x| !x.generics.is_empty()) {
                    continue;
                }
                if !g.structs.contains_key(&d) && !g.enums.contains_key(&d) {
                    return Err(format!("unknown type {} in {}", d, n));
                }
                visit(&d, g, done, seen, stack, out)?;
            }
            let mut defs = Vec::new();
            composite_defs(ft, g, &mut defs, seen);
            out.push_str(&defs.concat());
        }
        stack.pop();
        let (pre, attr, post) = repr_c(n);
        out.push_str(&pre);
        if let Some((f, _)) = struct_fields(g, &t) {
            out.push_str(&format!("struct S_{} {{", n));
            if f.is_empty() {
                out.push_str(" char _unit;");
            }
            let un = g.structs.get(n).map_or(false, |d| d.union);
            if un {
                out.push_str(" union {");
            }
            for (fname, ft) in &f {
                out.push_str(&format!(" {} m_{};", fty(ft), fname));
            }
            out.push_str(if un { " }; }" } else { " }" });
            out.push_str(&format!("{};\n", attr));
        } else {
            let vs = enum_variants(g, &t).unwrap();
            if let Some(ct) = enum_int_tag(g, &n) {
                // a fieldless enum is just its tag
                out.push_str(&format!("struct S_{} {{ {} tag; }}{};\n", n, ct, attr));
                out.push_str(&post);
                done.insert(n.into());
                return Ok(());
            }
            let rt = enum_repr_tag(g, &n);
            match rt {
                Some(ct) => out.push_str(&format!("struct S_{} {{ union {{ {} tag; union {{", n, ct)),
                None => out.push_str(&format!("struct S_{} {{ {} tag; union {{", n, enum_plain_tag(g, &n))),
            }
            for (vn, fs, _) in &vs {
                out.push_str(" struct {");
                if let Some(ct) = rt {
                    out.push_str(&format!(" {} _t;", ct));
                } else if fs.is_empty() {
                    out.push_str(" char _e;");
                }
                for (f, ft) in fs {
                    out.push_str(&format!(" {} m_{};", fty(ft), f));
                }
                out.push_str(&format!(" }} v_{};", vn));
            }
            out.push_str(&format!(" }} u; {}}}{};\n", if rt.is_some() { "}; " } else { "" }, attr));
        }
        out.push_str(&post);
        done.insert(n.into());
        Ok(())
    }
    for n in &concrete {
        visit(n, g, &mut done, &mut seen, &mut Vec::new(), &mut out)?;
    }
    let mut defs = Vec::new();
    for f in g.funcs.values().filter(|f| f.generics.is_empty()) {
        // a copied default method whose signature names a projection this impl lacks (`<Token as Deref>::Target`)
        // is never callable: it has no types to declare
        if crate::syntax::COPIED_DEFAULTS.lock().unwrap().contains(&f.name) && f.params.iter().map(|x| &x.1).chain(std::iter::once(&f.ret)).any(|t| format!("{:?}", norm_assoc(g, t)).contains("Assoc(")) {
            continue;
        }
        for t in f.params.iter().map(|x| &x.1).chain(std::iter::once(&f.ret)).chain(f.self_ty.iter()) {
            let mut deps = Vec::new();
            named_in(t, &mut deps);
            for d in deps {
                if !g.structs.contains_key(&d) && !g.enums.contains_key(&d) {
                    return Err(format!("unknown type {} in fn {}", d, f.name));
                }
            }
            composite_defs(&norm_assoc(g, t), g, &mut defs, &mut seen);
        }
    }
    for (n, t, _) in p.consts.iter().chain(p.statics.iter()) {
        if g.inline_consts.contains_key(n) {
            continue;
        }
        composite_defs(t, g, &mut defs, &mut seen);
    }
    // the anonymous element types of Vecs (and maps) inside the named types, defined once those are complete
    let mut late = Vec::new();
    for n in &concrete {
        for e in anon_vec_elems(&Ty::Named((*n).clone()), g) {
            composite_defs(&e, g, &mut late, &mut seen);
        }
    }
    h.push_str(&out);
    h.push_str(&defs.concat());
    h.push_str(&late.concat());
    const LIBC: &[&str] = &["abs", "labs", "strlen", "strcmp", "strncmp", "strcpy", "strcat", "printf", "puts", "putchar", "malloc", "calloc", "realloc", "free", "exit", "atoi", "atol", "atof", "getenv", "rand", "srand", "time", "sqrt", "sin", "cos", "tan", "pow", "exp", "log", "floor", "ceil", "fabs", "memcpy", "memset", "memcmp", "fflush", "getchar", "toupper", "tolower", "isdigit", "isalpha", "sleep", "usleep", "system", "qsort"];
    for f in &p.externs {
        if LIBC.contains(&f.name.as_str()) || crate::syntax::SIMD_INTRINSICS.contains(&f.name) {
            continue;
        }
        let mut ps: Vec<String> = f.params.iter().map(|(_, t)| if *t == Ty::Never { "...".to_string() } else { cty(&norm_assoc(g, t)) }).collect();
        if ps.is_empty() {
            ps.push("void".into());
        }
        h.push_str(&format!("{} {}({});\n", cty(&norm_assoc(g, &f.ret)), f.name, ps.join(", ")));
    }
    // statics: `extern` declarations here, definitions in the entry unit (see static_defs)
    for (n, t, e) in &p.statics {
        let cn = n.replace("::", "__");
        if lazy_static_init(e) {
            // every use goes through the accessor, which runs the initializer the first time
            h.push_str(&format!("{0}* fl_lazy_{1}(void);\n#define g_{1} (*fl_lazy_{1}())\n", fty(t), cn));
        } else {
            h.push_str(&format!("extern {} g_{};\n", fty(t), cn));
        }
    }
    let mut all_consts: Vec<(String, Ty, Expr)> = p.consts.clone();
    for (tr, target, _) in &p.impls {
        let Some(tr) = tr else { continue };
        if let Some(t) = p.traits.iter().find(|t| &t.name == tr) {
            for (cn, ct, e) in &t.const_defaults {
                let full = format!("{}::{}", crate::syntax::type_key(target), cn);
                if !all_consts.iter().any(|c| c.0 == full) {
                    all_consts.push((full, ct.clone(), e.clone()));
                }
            }
        }
    }
    for (ci, (n, t, e)) in all_consts.iter().enumerate() {
        if g.inline_consts.contains_key(n) {
            continue;
        }
        let mut x = Fx::new(g, Ty::Unit, HashMap::new());
        // a const is a macro expanded inside functions: its local names and labels must not collide with theirs
        x.n = 900_000 + ci * 10_000;
        // a const holding references: what they point at (borrowed temporaries, the initializer's locals) lives forever
        x.promote = format!("{:?}", t).contains("Ref(");
        let (c, _) = x.expr_coerce(e, t).map_err(|m| format!("in const {}: {}", n, m))?;
        x.apply_cast_defaults();
        x.settle_open_types();
        let c = x.settle(c)?;
        init_support(&mut x, &mut h)?;
        let cn = n.replace("::", "__");
        let dt = x.deep(t);
        if matches!(dt, Ty::Ref(..)) && cty(&dt).ends_with('*') && !has_var(&dt) {
            // forward-declare any non-generic functions referenced by this static-inline const initializer
            for f in &p.funcs {
                if f.generics.is_empty() {
                    let fc = fname(&f.name);
                    if c.contains(&fc) {
                        let mut f2 = f.clone();
                        f2.params = f2.params.iter().map(|(q, pt)| (q.clone(), norm_assoc(g, pt))).collect();
                        f2.ret = norm_assoc(g, &f2.ret);
                        let mut pdefs = Vec::new();
                        let mut pseen = HashSet::new();
                        for pt in f2.params.iter().map(|q| &q.1).chain(std::iter::once(&f2.ret)) {
                            composite_defs(pt, g, &mut pdefs, &mut pseen);
                        }
                        h.push_str(&pdefs.concat());
                        h.push_str(&format!("{};\n", proto_of(&f2, &HashMap::new(), &fc)));
                    }
                }
            }
            // a const reference is one promoted value with one address, shared by every unit (weak symbol)
            // the promoted value moves to the heap: a compound literal in the initializer dies when it returns
            let init = if c.contains("[1]){") { format!("({{ {0} __p0 = ({1}); {0} __h = malloc(sizeof *__h ? sizeof *__h : 1); memcpy(__h, __p0, sizeof *__h); __h; }})", cty(&dt), c) } else { format!("({})", c) };
            h.push_str(&format!("__attribute__((weak)) {0} fl_cst_{1}_v; static inline {0} fl_cst_{1}(void) {{ if (!fl_cst_{1}_v) fl_cst_{1}_v = {2}; return fl_cst_{1}_v; }}\n#define c_{1} (fl_cst_{1}())\n", cty(&dt), cn, init));
            continue;
        }
        h.push_str(&format!("#define c_{} ({})\n", cn, c));
    }
    Ok(h)
}

// associated consts that depend on the impl's generics or on Self (trait defaults): evaluated per use
pub fn inline_consts_of(p: &Program) -> HashMap<String, (Ty, Expr, Vec<String>, Ty)> {
    let mut m = HashMap::new();
    for (n, ig, target) in &p.generic_consts {
        if let Some((_, t, e)) = p.consts.iter().find(|c| &c.0 == n) {
            m.insert(n.clone(), (t.clone(), e.clone(), ig.clone(), target.clone()));
        }
    }
    // a const holding a trait object: its vtable names functions, which only exist where the const is used
    fn has_dyn(t: &Ty) -> bool {
        match t {
            Ty::Dyn(_) => true,
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Opt(i) | Ty::Array(i, _) | Ty::Slice(i) => has_dyn(i),
            Ty::Tuple(v) => v.iter().any(has_dyn),
            _ => false,
        }
    }
    for (n, t, e) in &p.consts {
        if has_dyn(t) && !m.contains_key(n) {
            m.insert(n.clone(), (t.clone(), e.clone(), vec![], Ty::Unit));
        }
    }
    for (tr, target, ig) in &p.impls {
        let Some(tr) = tr else { continue };
        if let Some(t) = p.traits.iter().find(|t| &t.name == tr) {
            for (cn, ct, e) in &t.const_defaults {
                let full = format!("{}::{}", crate::syntax::type_key(target), cn);
                if !p.consts.iter().any(|c| c.0 == full) {
                    m.insert(full, (ct.clone(), e.clone(), ig.clone(), target.clone()));
                }
            }
        }
    }
    m
}

// what a const or static initializer needs besides its value: type definitions, helpers, the functions it calls
fn init_support(x: &mut Fx, out: &mut String) -> R<()> {
    let mut defs = Vec::new();
    let mut seen = HashSet::new();
    for t in std::mem::take(&mut x.used) {
        let t = x.deep(&t);
        composite_defs(&t, x.g, &mut defs, &mut seen);
    }
    out.push_str(&defs.concat());
    for (n, a) in std::mem::take(&mut x.reqs) {
        let a: Vec<Ty> = a.iter().map(|t| x.deep(t)).collect();
        if a.iter().any(has_var) {
            return Err(format!("type annotations needed: cannot infer the type arguments of {}", n));
        }
        if let Some(f) = x.g.funcs.get(&n) {
            let m = fgen_map(&n, x.g, &a);
            let cname = inst_name(&n, &a);
            out.push_str(&format!("{};\n", proto_of(f, &m, &cname)));
        }
        x.g.init_reqs.borrow_mut().push((n, a));
    }
    let helpers = x.settle(format!("{}{}", x.helper_protos.concat(), x.helper_bodies.concat()))?;
    out.push_str(&helpers);
    Ok(())
}

// `static X: LazyLock<T> = LazyLock::new(f)`
fn lazy_static_init(e: &Expr) -> bool {
    matches!(e, Expr::Call(n, _, a) if a.len() == 1 && (n.ends_with("LazyLock::new") || n.ends_with("LazyCell::new")))
}

// definitions of every `static`, initialized before main runs
pub fn static_defs(p: &Program, g: &Globals) -> R<String> {
    let mut out = String::new();
    let mut init = String::new();
    for (n, t, e) in &p.statics {
        let mut x = Fx::new(g, Ty::Unit, HashMap::new());
        x.promote = true;
        let (c, _) = match x.expr_coerce(e, t).map_err(|m| format!("in static {}: {}", n, m)) {
            Err(m) if std::env::var_os("FLINT_KEEP_GOING").is_some() => {
                eprintln!("error: {}", m);
                continue;
            }
            r => r?,
        };
        x.apply_cast_defaults();
        let c = x.settle(c)?;
        init_support(&mut x, &mut out)?;
        let cn = format!("g_{}", n.replace("::", "__"));
        if lazy_static_init(e) {
            // LazyLock: initialized on first use, once, even when several threads race to it
            let id = n.replace("::", "__");
            let c = if matches!(t, Ty::Unit) { format!("({{ {}; (char)0; }})", c) } else { c };
            out.push_str(&format!("static {0} gs_{1}; static int gi_{1};\n{0}* fl_lazy_{1}(void) {{ if (__atomic_load_n(&gi_{1}, __ATOMIC_ACQUIRE) != 2) {{ int __z = 0; if (__atomic_compare_exchange_n(&gi_{1}, &__z, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {{ gs_{1} = {2}; __atomic_store_n(&gi_{1}, 2, __ATOMIC_RELEASE); }} else while (__atomic_load_n(&gi_{1}, __ATOMIC_ACQUIRE) != 2) sched_yield(); }} return &gs_{1}; }}\n", fty(t), id, c));
            continue;
        }
        out.push_str(&format!("{} {};\n", fty(t), cn));
        let c = if matches!(t, Ty::Unit) { format!("({{ {}; (char)0; }})", c) } else { c };
        init.push_str(&format!("{} = {}; ", cn, c));
    }
    out.push_str(&format!("void fl_init_statics(void) {{ {} }}\n", init));
    Ok(out)
}

pub struct Unit {
    pub cname: String,
    pub text: String,
    pub proto: String,
    pub reqs: Vec<(String, Vec<Ty>)>,
}

fn self_param_ty(f: &Func, m: &HashMap<String, Ty>) -> Option<Ty> {
    let o = subst(f.self_ty.as_ref()?, m);
    Some(match f.self_kind? {
        SelfKind::Value => o,
        SelfKind::Ref => Ty::Ref(Box::new(o), false),
        SelfKind::RefMut => Ty::Ref(Box::new(o), true),
    })
}

pub fn proto_of(f: &Func, m: &HashMap<String, Ty>, cname: &str) -> String {
    let mut ps = Vec::new();
    if let Some(t) = self_param_ty(f, m) {
        ps.push(format!("{} v_self", fty(&t)));
    }
    for (i, (_, t)) in f.params.iter().enumerate() {
        ps.push(format!("{} a{}", fty(&subst(t, m)), i));
    }
    if ps.is_empty() {
        ps.push("void".into());
    }
    let ret = subst(&f.ret, m);
    let nr = if ret == Ty::Never { "__attribute__((noreturn)) " } else { "" };
    let tf = match crate::syntax::TARGET_FEATURES.lock().unwrap().get(&f.name) {
        Some(fs) => format!("__attribute__((target(\"{}\"))) ", c_target_features(fs)),
        None => String::new(),
    };
    format!("{}{}{} {}({})", tf, nr, cty(&ret), cname, ps.join(", "))
}

// Rust target feature names as clang's target attribute spells them
fn c_target_features(fs: &str) -> String {
    fs.split(',')
        .map(|f| match f.trim() {
            "pclmulqdq" => "pclmul",
            "bmi1" => "bmi",
            "sse4.1" | "sse4_1" => "sse4.1",
            "sse4.2" | "sse4_2" => "sse4.2",
            o => o,
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn fgen_map(name: &str, g: &Globals, args: &[Ty]) -> HashMap<String, Ty> {
    g.funcs.get(name).map(|f| f.generics.iter().cloned().zip(args.iter().cloned()).collect()).unwrap_or_default()
}

// where explicit type arguments start among a function's generics: after its owner's, before the anonymous
// parameters `impl Trait` introduced (which a turbofish never names)
pub fn targ_offset(f: &Func, n: usize) -> usize {
    let anon = f.generics.iter().rev().take_while(|g| g.starts_with("__impl")).count();
    let total = f.generics.len().saturating_sub(anon);
    if let Some(Ty::App(_, ps)) = &f.self_ty {
        let impl_n = ps.iter().filter(|p| matches!(p, Ty::Param(_))).count();
        let own_n = total.saturating_sub(impl_n);
        if impl_n > 0 && n == impl_n && n != own_n {
            return 0;
        }
    }
    total.saturating_sub(n)
}

thread_local! {
    static RPIT_PROBE: RefCell<Option<Ty>> = const { RefCell::new(None) };
    static RPIT_CACHE: RefCell<HashMap<String, Option<Ty>>> = RefCell::new(HashMap::new());
}

// the concrete type behind a function's return-position `impl Trait` parameters (given as Var(u32::MAX) in
// `args`): the function's body is type-checked once and its result read back
pub fn rpit_type(f: &Func, g: &Globals, args: &[Ty]) -> Option<Ty> {
    let key = format!("{}{:?}", f.name, args);
    if let Some(r) = RPIT_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return r;
    }
    RPIT_CACHE.with(|c| c.borrow_mut().insert(key.clone(), None)); // a recursive use finds nothing
    let outer = RPIT_PROBE.with(|p| p.borrow_mut().replace(Ty::Unit));
    let _ = emit_unit(f, g, args);
    let got = RPIT_PROBE.with(|p| std::mem::replace(&mut *p.borrow_mut(), outer));
    let r = got.filter(|t| *t != Ty::Unit || f.body.tail.is_none()).filter(|t| !has_var(t));
    RPIT_CACHE.with(|c| c.borrow_mut().insert(key, r.clone()));
    r
}

pub fn emit_unit(f: &Func, g: &Globals, args: &[Ty]) -> R<Unit> {
    if args.len() != f.generics.len() {
        return Err(format!("{} needs {} type arguments", f.name, f.generics.len()));
    }
    let mut m: HashMap<String, Ty> = f.generics.iter().cloned().zip(args.iter().cloned()).collect();
    if let Some(cs) = g.const_args.get(&f.name) {
        for (n, t) in cs {
            m.entry(n.clone()).or_insert_with(|| t.clone());
        }
    }
    let cname = inst_name(&f.name, args);
    // associated types in the signature (Self::Item, T::Output): resolve them now that the generics are known
    let probe = Fx::new(g, Ty::Unit, m.clone());
    let fixed = Func {
        params: f.params.iter().map(|(p, t)| (p.clone(), probe.concrete_dyns(&probe.deep(&subst(t, &m)), &m))).collect(),
        ret: probe.concrete_dyns(&probe.deep(&subst(&f.ret, &m)), &m),
        self_ty: f.self_ty.as_ref().map(|t| probe.deep(&subst(t, &m))),
        generics: vec![],
        ..f.clone()
    };
    drop(probe);
    let f = &fixed;
    let m: HashMap<String, Ty> = HashMap::new();
    let ret = f.ret.clone();
    let mut x = Fx::new(g, ret.clone(), f.generics.iter().cloned().zip(args.iter().cloned()).collect());
    x.cur_fn = f.name.clone();
    x.cur_mod = crate::syntax::FN_MODS.lock().unwrap().get(f.name.split("__ov").next().unwrap_or(&f.name).trim_end_matches("__trait")).cloned().unwrap_or_default();
    for (k, v) in fgen_map(&f.name, g, args) {
        x.sub.insert(k, v);
    }
    if let Some(cs) = g.const_args.get(&f.name) {
        for (n, t) in cs {
            x.sub.entry(n.clone()).or_insert_with(|| t.clone());
        }
    }
    let mut body = String::new();
    x.use_ty(&ret);
    if let Some(t) = self_param_ty(f, &m) {
        x.use_ty(&t);
        x.scopes[0].push(("self".into(), t, "v_self".into()));
    }
    for (i, (p, t)) in f.params.iter().enumerate() {
        let t = subst(t, &m);
        x.use_ty(&t);
        // a parameter bound only by `ref` / `_` keeps owning its argument: the argument drops when the function ends
        fn only_borrows(p: &Pat) -> bool {
            match p {
                Pat::RefBind(..) | Pat::Wild => true,
                Pat::Tuple(ps) | Pat::Slice(ps) | Pat::Variant(_, ps) => ps.iter().all(only_borrows),
                Pat::Struct(_, fs, _) => fs.iter().all(|f| only_borrows(&f.1)),
                _ => false,
            }
        }
        let _ = only_borrows;
        let (_, binds) = x.pat_test(p, &format!("a{}", i), &t, false, true)?;
        // what a pattern leaves in the argument (all of it for `_` and `ref`) drops when the function ends
        if !matches!(p, Pat::Bind(_)) {
            let flag = x.pat_remainder(&format!("__arg{}", i), &format!("a{}", i), &t, &binds)?;
            if !flag.is_empty() {
                body.push_str(&format!("  {}\n", flag));
            }
        }
        for (n, bt, code) in binds {
            let c = x.fresh(&n);
            body.push_str(&format!("  {};\n", vdecl(&x.resolve(&bt), &c, &code)));
            x.scopes[0].push((n, bt, c));
        }
    }
    let n_params = x.scopes[0].len();
    check_borrows(&f.body)?;
    // parameters taken by value are owned here: free them at the end if the body only borrows them
    for (p, _) in &f.params {
        if let Pat::Bind(n) = p {
            let esc = f.body.stmts.iter().any(|st| stmt_escapes(st, n)) || f.body.tail.as_deref().map_or(false, |t| escapes(t, n, true));
            if !esc {
                if let Some((_, c)) = x.lookup(n) {
                    x.freeable.insert(c);
                }
            }
        }
    }
    for (si, s) in f.body.stmts.iter().enumerate() {
        if let Stmt::Let(Pat::Bind(n), _, Some(_)) = s {
            let later_ok = !f.body.stmts[si + 1..].iter().any(|st| stmt_escapes(st, n)) && !f.body.tail.as_deref().map_or(false, |t| escapes(t, n, true));
            x.pending_free = if later_ok { Some(n.clone()) } else { None };
        }
        // `let x = it.collect();` later stored in a struct field (`S { x, .. }`): collect into the field's type
        if let Stmt::Let(Pat::Bind(n), None, Some(init @ Expr::MCall(_, cm, cta, ca))) = s {
            if cm == "collect" && cta.is_empty() && ca.is_empty() {
                let mut hint: Option<Ty> = None;
                let mut look = |e: &Expr| {
                    walk(e, &mut |y| {
                        if let (Expr::StructLit(sn, fs), None) = (y, &hint) {
                            if let Some(sd) = x.g.structs.get(sn.as_str()).filter(|d| d.generics.is_empty()) {
                                for (fname, fe) in fs {
                                    if matches!(fe, Expr::Var(v) if v == n) {
                                        hint = sd.fields.iter().find(|(k, _)| k == fname).map(|(_, t)| t.clone());
                                    }
                                }
                            }
                        }
                    })
                };
                for st in &f.body.stmts[si + 1..] {
                    if let Stmt::Expr(e) | Stmt::Let(_, _, Some(e)) = st {
                        look(e);
                    }
                }
                if let Some(t) = &f.body.tail {
                    look(t);
                }
                if let Some(t) = hint {
                    body.push_str(&format!("  {}\n", x.stmt(&Stmt::Let(Pat::Bind(n.clone()), Some(t), Some(init.clone())))?));
                    continue;
                }
            }
        }
        body.push_str(&format!("  {}\n", x.stmt(s)?));
    }
    if let Some(t) = &f.body.tail {
        if ret != Ty::Unit && ret != Ty::Never {
            // temporaries of a plain call chain in the tail drop after the function's locals (as in rustc)
            if plain_chain(t) {
                x.defer_temps = Some(vec![]);
            }
            let r = x.expr_coerce(t, &ret);
            let deferred = x.defer_temps.take().unwrap_or_default();
            let (c, ty) = r?;
            for (d, _) in &deferred {
                body.push_str(&format!("  {}\n", d));
            }
            x.consume(t, &ty);
            let cl: Vec<String> = std::mem::take(&mut x.pending_clears);
            if !cl.is_empty() {
                body.push_str(&format!("  {}\n", cl.join(" ")));
            }
            if x.resolve(&ty) == Ty::Never {
                body.push_str(&format!("  {};\n", c));
            } else {
                // locals drop first, then the tail's temporaries (and mutex guards), then the parameters
                let scope = x.scopes[0].clone();
                let np = n_params.min(scope.len());
                let mut drops = x.drop_calls(&scope[np..])?;
                let unlocks: Vec<String> = std::mem::take(&mut x.pending_unlocks);
                drops.push_str(&unlocks.join(" "));
                for (_, glue) in deferred.iter().rev() {
                    drops.push_str(glue);
                }
                drops.push_str(&x.drop_calls(&scope[..np])?);
                if drops.is_empty() {
                    body.push_str(&format!("  return {};\n", c));
                } else {
                    body.push_str(&format!("  {} __ret = {}; {}return __ret;\n", cty(&ret), c, drops));
                }
            }
        } else {
            let (c, _) = x.expr(t, Some(&ret))?;
            let cl: Vec<String> = std::mem::take(&mut x.pending_clears);
            let unlocks: Vec<String> = std::mem::take(&mut x.pending_unlocks);
            body.push_str(&format!("  {} {}; {}\n", cl.join(" "), c, unlocks.join(" ")));
            let scope = x.scopes[0].clone();
            body.push_str(&format!("  {}\n", x.drop_calls(&scope)?));
        }
    } else if ret == Ty::Unit {
        let scope = x.scopes[0].clone();
        body.push_str(&format!("  {}\n", x.drop_calls(&scope)?));
    } else if ret != Ty::Unit && ret != Ty::Never && !diverges_block(&f.body) {
        return Err(format!("missing return value of type {}", show(&ret)));
    }
    // probing for a return-position `impl Trait`: the type the body produced is all that is wanted
    if RPIT_PROBE.with(|p| p.borrow().is_some()) {
        let t = x.deep(&ret);
        RPIT_PROBE.with(|p| *p.borrow_mut() = Some(t));
        return Err("rpit probe".into());
    }
    // `as *const _` casts no later use decided: the operand's pointee
    for (t, f) in std::mem::take(&mut x.cast_defaults) {
        if let Ty::Ref(ti, _) = x.resolve(&t) {
            if matches!(x.resolve(&ti), Ty::Var(_)) {
                let _ = x.unify(&t, &f, "cast");
            }
        }
    }
    // map helpers, now that every key type is known (generating one may ask for another)
    let mut done_maps = 0;
    while done_maps < x.pending_maps.len() {
        let t = x.pending_maps[done_maps].clone();
        done_maps += 1;
        x.gen_map_helpers(&t)?;
    }
    for (a, b) in std::mem::take(&mut *x.assoc_later.borrow_mut()) {
        if let Ty::Assoc(base, _) = &a {
            if !matches!(x.resolve(base), Ty::Var(_)) {
                x.unify(&a, &b, "associated type")?;
            }
        }
    }
    // a type nothing in this body decides (an unused closure's capture, a never-pushed Vec, an unconstrained
    // generic argument): rustc fixed it from code flint does not type-check, so no value of it is ever inspected here
    {
        let n = *x.tv_n.borrow();
        let mut tv = x.tvars.borrow_mut();
        for id in 1..=n {
            tv.entry(id).or_insert(Ty::Unit);
        }
    }
    for (gid, br) in std::mem::take(&mut x.pending_clo_rets) {
        let rt = x.norm_ty(&x.deep(&br));
        if !has_var(&rt) {
            g.closure_defs.borrow_mut()[gid].ret = Some(rt);
        }
    }
    let mut body = body;
    // methods of several impls whose receiver type a later use decided: the impl that fits it
    for (ph, cands, recv) in std::mem::take(&mut x.pending_overloads) {
        let recv = x.deep(&recv);
        let mut chosen = None;
        for c in &cands {
            let Some(st) = g.funcs[c].self_ty.clone() else { continue };
            let mut map = HashMap::new();
            crate::ext::match_ty(&st, &recv, &mut map);
            let st2 = subst(&st, &map);
            // the impl's bounds must hold too (`impl<T: MyCopy> Foo for Vec<T>` is not for Vec<Box<i32>>)
            let bounds_ok = g.bounds.get(c).map_or(true, |bs| bs.iter().all(|(p, tr)| !g.traits.contains(tr) || map.get(p).map_or(true, |pt| {
                let pt = x.deep(pt);
                g.impls.contains(&(crate::syntax::type_key(&pt), tr.clone())) || g.blanket.iter().any(|(bt, _)| bt == tr)
            })));
            if !has_var(&st2) && x.fits(&st2, &recv) && bounds_ok {
                let ga: Vec<Ty> = g.funcs[c].generics.iter().map(|gn| map.get(gn).cloned().unwrap_or(Ty::Unit)).collect();
                chosen = Some((c.clone(), ga));
                break;
            }
        }
        let (c, ga) = chosen.ok_or("cannot tell which impl's method to call")?;
        let cname = x.request(&c, &ga);
        body = body.replace(&ph, &cname);
        for hb in x.helper_bodies.iter_mut() {
            *hb = hb.replace(&ph, &cname);
        }
    }
    // equality on types a later use decided (may itself defer further: loop until none are left)
    let mut rounds = 0;
    while !(x.pending_eqs.is_empty() && x.pending_dbgs.is_empty()) && rounds < 8 {
        rounds += 1;
        for (ph, c, stream, t) in std::mem::take(&mut x.pending_dbgs) {
            let t = x.deep(&t);
            let code = x.debug_code(&c, &t, &stream)?;
            body = body.replace(&ph, &code);
            for hb in x.helper_bodies.iter_mut() {
                *hb = hb.replace(&ph, &code);
            }
        }
        for (ph, a, b, t) in std::mem::take(&mut x.pending_eqs) {
            let t = x.deep(&t);
            if has_var(&t) {
                return Err("type annotations needed: a compared value's type could not be inferred".into());
            }
            let code = x.eq_code(&a, &b, &t)?;
            body = body.replace(&ph, &code);
            for hb in x.helper_bodies.iter_mut() {
                *hb = hb.replace(&ph, &code);
            }
        }
    }
    // `Trait::f()` calls whose Self a later use decided
    for (ph, t, m) in std::mem::take(&mut x.pending_statics) {
        let t = x.deep(&t);
        let full = format!("{}::{}", crate::syntax::type_key(&t), m);
        if !g.funcs.contains_key(&full) {
            return Err(format!("cannot tell which type's {} to call", m));
        }
        let cname = x.request(&full, &[]);
        body = body.replace(&ph, &format!("{}()", cname));
        for hb in x.helper_bodies.iter_mut() {
            *hb = hb.replace(&ph, &format!("{}()", cname));
        }
    }
    // `Default::default()` values whose type a later use decided
    let mut k = 0;
    while k < x.pending_defaults.len() {
        let (ph, t) = x.pending_defaults[k].clone();
        k += 1;
        let t = x.deep(&t);
        x.use_ty(&t);
        let code = x.default_code(&t)?;
        body = body.replace(&ph, &code);
        for hb in x.helper_bodies.iter_mut() {
            *hb = hb.replace(&ph, &code);
        }
    }
    let mut defs = Vec::new();
    let mut seen = HashSet::new();
    let used = std::mem::take(&mut x.used);
    for t in &used {
        let t = x.deep(t);
        composite_defs(&t, g, &mut defs, &mut seen);
    }
    // then the element types the Vecs inside those types hold (after them: they may contain them by value)
    for t in &used {
        let t = x.deep(t);
        for e in anon_vec_elems(&t, g) {
            composite_defs(&e, g, &mut defs, &mut seen);
        }
    }
    let helpers = format!("{}{}", x.helper_protos.concat(), x.helper_bodies.concat());
    let text = x.settle(format!("{}{}{} {{\n{}}}\n", defs.concat(), helpers, proto_of(f, &m, &cname), body))?;
    let mut pdefs = Vec::new();
    let mut pseen = HashSet::new();
    for t in f.params.iter().map(|p| subst(&p.1, &m)).chain(std::iter::once(ret.clone())).chain(self_param_ty(f, &m)) {
        composite_defs(&t, g, &mut pdefs, &mut pseen);
    }
    let proto = format!("{}{}", pdefs.concat(), proto_of(f, &m, &cname));
    let mut reqs = Vec::new();
    for (n, a) in std::mem::take(&mut x.reqs) {
        let a: Vec<Ty> = a.iter().map(|t| x.deep(t)).collect();
        if a.iter().any(has_var) {
            return Err(format!("type annotations needed: cannot infer the type arguments of {}", n));
        }
        reqs.push((n, a));
    }
    let text = if crate::syntax::NAKED_FNS.lock().unwrap().contains(&f.name) { naked_text(f, &cname).unwrap_or(text) } else { text };
    Ok(Unit { cname, text, proto, reqs })
}

// a naked function: its body is one naked_asm!, emitted as file-scope assembly that defines the C symbol (the C
// side only declares it, so the compiler adds no prologue). Intel syntax unless the asm asks for AT&T.
fn naked_text(f: &Func, cname: &str) -> Option<String> {
    fn find(e: &Expr) -> Option<(String, String, Vec<(String, String)>)> {
        match e {
            Expr::Macro(m, a) if m == "__asm" => {
                let (Some(Expr::Str(t)), Some(Expr::Str(k)), Some(Expr::Str(o))) = (a.first(), a.get(1), a.get(2)) else { return None };
                let mut syms = Vec::new();
                for (i, kind) in k.split('|').filter(|x| !x.is_empty()).enumerate() {
                    let mut p = kind.splitn(3, ':');
                    let (dir, _, name) = (p.next().unwrap_or(""), p.next(), p.next().unwrap_or(""));
                    if dir != "sym" { return None; }
                    if let Some(Expr::Var(v)) = a.get(3 + i) {
                        syms.push((if name.is_empty() { i.to_string() } else { name.to_string() }, fname(v)));
                    } else {
                        return None;
                    }
                }
                Some((t.clone(), o.clone(), syms))
            }
            Expr::Block(b) => b.tail.as_deref().and_then(find).or_else(|| b.stmts.iter().find_map(|s| if let Stmt::Expr(e) = s { find(e) } else { None })),
            _ => None,
        }
    }
    let (tmpl, opts, syms) = f.body.tail.as_deref().and_then(find).or_else(|| f.body.stmts.iter().find_map(|s| if let Stmt::Expr(e) = s { find(e) } else { None }))?;
    let mut body = tmpl.replace("{{", "\u{1}").replace("}}", "\u{2}");
    for (k, (n, sym)) in syms.iter().enumerate() {
        body = body.replace(&format!("{{{}}}", n), &format!("FL_SYM({})", sym)).replace(&format!("{{{}}}", k), &format!("FL_SYM({})", sym));
    }
    let body = body.replace('\u{1}', "{").replace('\u{2}', "}");
    let att = opts.split(',').any(|o| o == "att_syntax");
    let (pre, post) = if att { ("", "") } else { (".intel_syntax noprefix\\n", "\\n.att_syntax prefix") };
    // the symbol's spelling: macOS prefixes C names with `_`
    Some(format!(
        "#ifdef __APPLE__\n#define FL_SYM(x) \"_\" #x\n__asm__(\".text\\n.globl _{c}\\n.p2align 4\\n_{c}:\\n{pre}\" {b} \"{post}\\n\");\n#else\n#define FL_SYM(x) #x\n__asm__(\".text\\n.globl {c}\\n.type {c},@function\\n.p2align 4\\n{c}:\\n{pre}\" {b} \"{post}\\n.size {c}, .-{c}\\n\");\n#endif\n#undef FL_SYM\n",
        c = cname, pre = pre, post = post, b = c_str_lit_with_syms(&body)
    ))
}

// asm text as a C string literal, with FL_SYM(name) left outside the quotes so the macro supplies the symbol
fn c_str_lit_with_syms(s: &str) -> String {
    let mut out = String::from("\"");
    let mut rest = s;
    while let Some(p) = rest.find("FL_SYM(") {
        out.push_str(&esc_c(&rest[..p]));
        let close = rest[p..].find(')').map(|c| p + c + 1).unwrap_or(rest.len());
        out.push_str("\" ");
        out.push_str(&rest[p..close]);
        out.push_str(" \"");
        rest = &rest[close..];
    }
    out.push_str(&esc_c(rest));
    out.push('"');
    out
}

pub fn has_var(t: &Ty) -> bool {
    match t {
        Ty::Var(_) | Ty::Param(_) => true,
        Ty::Ref(i, _) | Ty::Ptr(i, _) | Ty::Array(i, _) | Ty::Opt(i) | Ty::Vec(i) | Ty::Boxed(i) | Ty::Slice(i) | Ty::Rc(i) | Ty::Weak(i) => has_var(i),
        Ty::FnPtr(ps, r, _) | Ty::FnBox(ps, r, _) => ps.iter().any(has_var) || has_var(r),
        Ty::Assoc(..) | Ty::ArrayN(..) => true,
        Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().any(has_var),
        Ty::Res(a, b) | Ty::Map(a, b, _) => has_var(a) || has_var(b),
        Ty::Set(a, _) => has_var(a),
        _ => false,
    }
}

fn diverges_block(b: &Block) -> bool {
    b.stmts.iter().any(|s| matches!(s, Stmt::Expr(Expr::Return(_))) || matches!(s, Stmt::Expr(Expr::Macro(m, _)) if m != "__move") || matches!(s, Stmt::Expr(Expr::Loop(None, lb)) if !crate::ext::loop_breaks(lb)) || matches!(s, Stmt::Expr(e) | Stmt::Let(_, _, Some(e)) if always_diverges(e)))
}

// may evaluating e jump out of the expression it is part of (break, continue, return, `?`)?
pub fn may_jump(e: &Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| {
        if matches!(x, Expr::Break(..) | Expr::Continue(_) | Expr::Return(_) | Expr::Try(_)) {
            found = true;
        }
    });
    found
}

// does the expression read a place through a dereference or name a variable (so evaluation order against
// another expression's moves and effects can matter)?
pub fn may_move(e: &Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| found |= matches!(x, Expr::Var(_) | Expr::Deref(_)));
    found
}

// does evaluating e always leave the function (a `return` / panic in a part that is always evaluated)?
fn always_diverges(e: &Expr) -> bool {
    match e {
        Expr::Return(_) => true,
        Expr::Macro(m, _) => matches!(m.as_str(), "panic" | "unreachable" | "todo" | "unimplemented"),
        Expr::StructLit(_, fs) => fs.iter().any(|(_, x)| always_diverges(x)),
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Call(_, _, xs) | Expr::VecLit(xs) => xs.iter().any(always_diverges),
        Expr::IfLet(_, c, _, _) | Expr::If(c, _, _) | Expr::Match(c, _) => always_diverges(c),
        Expr::Bin(op, a, b) => always_diverges(a) || (!matches!(*op, "&&" | "||") && always_diverges(b)),
        Expr::Un(_, a) | Expr::Ref(_, a) | Expr::Deref(a) | Expr::Cast(a, _) | Expr::Field(a, _) => always_diverges(a),
        Expr::MCall(r, _, _, xs) => always_diverges(r) || xs.iter().any(always_diverges),
        Expr::Block(b) => diverges_block(b) || b.tail.as_deref().map_or(false, always_diverges),
        _ => false,
    }
}

// does a pattern contain a `ref` / `ref mut` binding (which must alias the matched place, not a copy)?
pub fn pat_has_ref(p: &Pat) -> bool {
    match p {
        Pat::RefBind(..) => true,
        Pat::Tuple(ps) | Pat::Or(ps) | Pat::Variant(_, ps) | Pat::Slice(ps) => ps.iter().any(pat_has_ref),
        Pat::Struct(_, fs, _) => fs.iter().any(|(_, q)| pat_has_ref(q)),
        Pat::At(n, _) if n.starts_with('&') => true,
        Pat::Ref(q) | Pat::At(_, q) => pat_has_ref(q),
        _ => false,
    }
}

// does the pattern bind anything by `ref mut` (the matched place is then borrowed mutably)?
pub fn pat_has_ref_mut(p: &Pat) -> bool {
    match p {
        Pat::RefBind(_, m) => *m,
        Pat::Tuple(ps) | Pat::Or(ps) | Pat::Variant(_, ps) | Pat::Slice(ps) => ps.iter().any(pat_has_ref_mut),
        Pat::Struct(_, fs, _) => fs.iter().any(|(_, q)| pat_has_ref_mut(q)),
        Pat::At(n, _) if n.starts_with("&mut ") => true,
        Pat::Ref(q) | Pat::At(_, q) => pat_has_ref_mut(q),
        _ => false,
    }
}

// a place whose address can be taken in C (v[a..b] builds a fresh slice value)
pub fn is_addressable(e: &Expr) -> bool {
    match e {
        Expr::Index(_, ix) if matches!(**ix, Expr::Range(..)) => false,
        Expr::Deref(x) if matches!(**x, Expr::Str(_)) => false, // *"literal": a str place without an address
        Expr::Field(b, _) => is_addressable(b),
        _ => is_lvalue(e),
    }
}

// how a pattern-matching construct owns its scrutinee (see Fx::pat_owns)
pub enum PatOwn {
    No,
    Temp,
    Flag(String, String), // the local's C name, the name the patterns address it by
}

// is the C place `x` the place `m` or a part of it (including through Option payload `OV_...(p)`)?
pub fn place_within(x: &str, m: &str) -> bool {
    if x == m || (x.len() > m.len() && x.starts_with(m) && matches!(x.as_bytes()[m.len()], b'.' | b'[')) {
        return true;
    }
    if x.starts_with("OV_") {
        if let Some(open) = x.find('(') {
            let mut d = 0usize;
            for (i, b) in x.as_bytes()[open..].iter().enumerate() {
                match b {
                    b'(' => d += 1,
                    b')' => {
                        d -= 1;
                        if d == 0 {
                            let inner = &x[open + 1..open + i];
                            let tail = &x[open + i + 1..];
                            return (tail.is_empty() || matches!(tail.as_bytes()[0], b'.' | b'[')) && place_within(inner, m);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

fn place_retarget(x: &str, m: &str, c: &str) -> String {
    if x == m || (x.len() > m.len() && x.starts_with(m) && matches!(x.as_bytes()[m.len()], b'.' | b'[')) {
        return format!("{}{}", c, &x[m.len()..]);
    }
    if x.starts_with("OV_") {
        if let Some(open) = x.find('(') {
            let mut d = 0usize;
            for (i, b) in x.as_bytes()[open..].iter().enumerate() {
                match b {
                    b'(' => d += 1,
                    b')' => {
                        d -= 1;
                        if d == 0 {
                            let inner = &x[open + 1..open + i];
                            return format!("{}{}{}", &x[..open + 1], place_retarget(inner, m, c), &x[open + i..]);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    x.to_string()
}

// can a value of this type hold a borrow (a reference, a str or slice view, a closure, a trait object)?
pub fn may_borrow(t: &Ty) -> bool {
    match t {
        Ty::Ref(..) | Ty::Ptr(..) | Ty::Str | Ty::Slice(_) | Ty::Dyn(_) | Ty::Closure(_) | Ty::FnBox(..) | Ty::Var(_) | Ty::Param(_) | Ty::Assoc(..) => true,
        Ty::Vec(i) | Ty::Opt(i) | Ty::Array(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Weak(i) | Ty::Set(i, _) => may_borrow(i),
        Ty::Res(a, b) | Ty::Map(a, b, _) => may_borrow(a) || may_borrow(b),
        Ty::Tuple(ts) => ts.iter().any(may_borrow),
        Ty::App(_, ts) => ts.iter().any(may_borrow),
        _ => false,
    }
}

pub fn is_lvalue(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Deref(_) | Expr::Index(..) => true,
        Expr::Field(b, _) => is_lvalue(b),
        Expr::Macro(m, a) if m == "__track" => is_lvalue(&a[0]),
        _ => false,
    }
}

pub fn esc_c(s: &str) -> String {
    let mut o = String::new();
    for b in s.bytes() {
        match b {
            b'\\' => o.push_str("\\\\"),
            b'"' => o.push_str("\\\""),
            b'\n' => o.push_str("\\n"),
            b'\t' => o.push_str("\\t"),
            b'\r' => o.push_str("\\r"),
            b'?' => o.push_str("\\?"),
            32..=126 => o.push(b as char),
            _ => o.push_str(&format!("\\{:03o}", b)),
        }
    }
    // the text of a literal must not read as one of the unit's type placeholders (settle rewrites those)
    if o.contains("__FLEX") || o.contains("__TV") {
        o = o.replace("__FLEX", "__FL\\105X").replace("__TV", "__T\\126");
    }
    o
}

pub fn fl_str_lit(s: &str) -> String {
    format!("((fl_str){{ \"{}\", {}ULL }})", esc_c(s), s.len())
}

#[derive(Default)]
pub struct Spec {
    pub kind: char,                 // x X o b e E, or '\0'
    pub alt: bool,                  // '#'
    pub width_arg: Option<String>,  // width$ (a name or a position)
    pub prec_arg: Option<String>,   // .prec$
    pub width_expr: Option<String>, // C code for a runtime width / precision
    pub prec_expr: Option<String>,
    pub debug: bool,
    pub fill: char,
    pub align: char,
    pub zero: bool,
    pub width: Option<usize>,
    pub prec: Option<usize>,
    pub plus: bool,
}

fn parse_spec(s: &str) -> R<Spec> {
    let mut sp = Spec { debug: false, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false, ..Default::default() };
    let c: Vec<char> = s.chars().collect();
    let mut i = 0;
    if c.len() >= 2 && matches!(c[1], '<' | '>' | '^') {
        sp.fill = c[0];
        sp.align = c[1];
        i = 2;
    } else if !c.is_empty() && matches!(c[0], '<' | '>' | '^') {
        sp.align = c[0];
        i = 1;
    }
    if i < c.len() && c[i] == '+' {
        sp.plus = true;
        i += 1;
    }
    if i < c.len() && c[i] == '#' {
        sp.alt = true;
        i += 1;
    }
    if i < c.len() && c[i] == '0' {
        sp.zero = true;
        i += 1;
    }
    // a run of word characters: a width, a `name$`/`N$` argument, or digits followed by a type letter
    let word = |i: &mut usize| -> String {
        let st = *i;
        while *i < c.len() && (c[*i].is_alphanumeric() || c[*i] == '_') {
            *i += 1;
        }
        c[st..*i].iter().collect()
    };
    let split_kind = |w: &str| -> (String, Option<char>) {
        let digits: String = w.chars().take_while(|ch| ch.is_ascii_digit()).collect();
        let rest = &w[digits.len()..];
        if rest.len() == 1 && matches!(rest.chars().next(), Some('x' | 'X' | 'o' | 'b' | 'e' | 'E')) {
            (digits, rest.chars().next())
        } else {
            (w.to_string(), None)
        }
    };
    let save = i;
    let w = word(&mut i);
    if !w.is_empty() {
        if i < c.len() && c[i] == '$' {
            sp.width_arg = Some(w);
            i += 1;
        } else {
            let (d, k) = split_kind(&w);
            if d.is_empty() {
                i = save; // just a type letter: handled below
            } else {
                sp.width = Some(d.parse().map_err(|_| format!("bad width `{}` in format string", w))?);
                if let Some(k) = k {
                    sp.kind = k;
                }
            }
        }
    }
    if i < c.len() && c[i] == '.' {
        i += 1;
        let p = word(&mut i);
        if i < c.len() && c[i] == '$' {
            sp.prec_arg = Some(p);
            i += 1;
        } else if i < c.len() && c[i] == '*' {
            return Err("{:.*} is not supported yet".into());
        } else {
            let (d, k) = split_kind(&p);
            sp.prec = Some(d.parse().map_err(|_| "bad precision in format string")?);
            if let Some(k) = k {
                sp.kind = k;
            }
        }
    }
    if i < c.len() && c[i] == '?' {
        sp.debug = true;
        i += 1;
    } else if i < c.len() && matches!(c[i], 'x' | 'X' | 'o' | 'b' | 'e' | 'E') {
        sp.kind = c[i];
        i += 1;
    }
    if i != c.len() {
        return Err(format!("format spec `{}` is not supported yet", s));
    }
    Ok(sp)
}

pub struct LoopCtx {
    pub label: Option<String>,
    pub brk: String,
    pub cont: String,
    pub result: Option<(String, Ty)>,
    pub broke: bool,
    pub valued: bool,
    pub depth: usize, // scopes at and above this index belong to the loop body
}

pub struct Fx<'a> {
    pub g: &'a Globals,
    pub want_mut: bool, // evaluating a place that will be written or mutably borrowed (picks DerefMut / IndexMut)
    pub scopes: Vec<Vec<(String, Ty, String)>>,
    pub n: usize,
    pub ret: Ty,
    pub flex: RefCell<HashMap<String, Ty>>,
    pub flex_n: RefCell<usize>,
    pub tvars: RefCell<HashMap<u32, Ty>>,
    pub tv_n: RefCell<u32>,
    pub used: Vec<Ty>,
    pub sub: HashMap<String, Ty>,
    pub const_depth: usize,
    pub closures: Vec<(Vec<(Pat, Option<Ty>)>, Expr)>,
    pub closure_names: HashMap<usize, String>, // local closure id -> type name
    pub clo_stack: Vec<(String, bool, usize)>,  // closure bodies being expanded: (type name, called as FnOnce, scope depth)
    pub async_once: bool,                       // the next closure expansion is an FnOnce call
    pub loops: Vec<LoopCtx>,
    pub reqs: Vec<(String, Vec<Ty>)>,
    pub helper_protos: Vec<String>,
    pub helper_bodies: Vec<String>,
    pub helper_done: std::collections::HashSet<String>,
    pub expanding: Option<String>,
    pub pending_maps: Vec<Ty>,
    pub moved: HashMap<String, String>, // C name -> source name of moved-out variables
    pub loop_depth: usize,
    pub decl_depth: HashMap<String, usize>, // C name -> loop depth where declared
    pub pending_unlocks: Vec<String>,                     // mutex guards created by the current statement
    pub scope_unlocks: HashMap<usize, Vec<(String, String)>>, // scope depth -> (guard variable, unlock code)
    pub freeable: HashSet<String>, // C names of locals that are only borrowed after their declaration
    pub pending_free: Option<String>,
    pub rc_fresh: bool,                  // the expression just evaluated made a new Rc owner (Rc::new, a clone)
    pub rc_owned: HashSet<String>,       // locals that own an Rc count and are only borrowed afterwards: dropped at scope end
    pub rc_made: HashSet<String>,        // locals holding an Rc count made here and not yet given away (drop(x) gives it back)
    pub clo_expect: Option<Ty>,    // what the next inlined closure's body is expected to produce (a map feeding collect::<Vec<X>>())
    pub recv_exact: bool,          // the next method receiver is already the exact `self` argument (probing chose the impl and the adjustment)
    pub assoc_later: RefCell<Vec<(Ty, Ty)>>, // `<_ as Tr>::N` against a type before its base is known: checked again once the body is typed
    pub pending_clo_rets: Vec<(usize, Ty)>,  // global closures whose return type still had vars at the call site: settled at fn end
    pub cur_fn: String,            // the Rust name of the function currently being lowered
    pub cur_mod: String,           // the module the function being lowered was declared in ("" at the crate root)
    pub ret_label: Option<String>, // `return` inside an inlined closure body breaks out of this labeled block
    pub move_caps: HashMap<usize, Vec<(String, Ty, String)>>, // per `move` closure: (name, type, its own copy)
    pub ret_base: usize,           // scopes below this belong to an enclosing function (closure bodies)
    pub moved_fields: HashMap<String, Vec<Vec<String>>>, // per local: field paths moved out of it
    pub flags: HashSet<String>,        // locals with a runtime drop flag `df_<cname>` (dropped only while it is 1)
    pub ext_temps: Option<(usize, Vec<String>)>, // in a `let`: (its scope, declarations of the borrowed temporaries it extends to that scope's end)
    pub closure_args_owned: bool, // the next apply_closure is a direct call: its arguments are moved in
    pub cleanups: Vec<(usize, String)>, // (scope index, code): what leaving that scope early (break, continue, return) must also end
    pub partials: HashMap<String, Vec<String>>, // per flagged local: what still drops when its flag is 2 + index (a pattern moved the rest out)
    pub pending_clears: Vec<String>,   // flag clears for moves in the expression being emitted
    pub promote: bool, // const/static initializer: borrowed temporaries live forever (rvalue static promotion)
    pub defer_temps: Option<Vec<(String, String)>>, // temporaries kept until the enclosing statement (or block tail, scrutinee) ends: (declaration, drop)
    pub defer_refs: bool, // `&temporary` operands are kept the same way (not in a `let`, whose borrowed temporaries may be extended)
    pub cast_defaults: Vec<(Ty, Ty)>, // `p as *const _` left open for later uses; the operand's type if none decides
    pub pending_defaults: Vec<(String, Ty)>, // `Default::default()` before its type is known: placeholder, type
    pub pending_statics: Vec<(String, Ty, String)>, // `Trait::f()` before Self is known: placeholder, Self, f
    pub pending_overloads: Vec<(String, Vec<String>, Ty)>, // a method of several impls before the receiver is known
    pub iter_hint: Option<Ty>, // the item type an iterator object being built must have
    pub pending_eqs: Vec<(String, String, String, Ty)>, // `==` on a type not known yet: placeholder, a, b, type
    pub pending_dbgs: Vec<(String, String, String, Ty)>, // `{:?}` of a type not known yet: placeholder, value, stream, type
}

pub fn is_flex(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('?'))
}

impl<'a> Fx<'a> {
    pub fn new(g: &'a Globals, ret: Ty, sub: HashMap<String, Ty>) -> Self {
        Fx {
            g,
            want_mut: false,
            scopes: vec![vec![]],
            n: 0,
            ret,
            flex: Default::default(),
            flex_n: RefCell::new(0),
            tvars: Default::default(),
            tv_n: RefCell::new(0),
            used: vec![],
            sub,
            const_depth: 0,
            closures: vec![],
            closure_names: HashMap::new(),
            clo_stack: vec![],
            async_once: false,
            loops: vec![],
            reqs: vec![],
            helper_protos: vec![],
            helper_bodies: vec![],
            helper_done: Default::default(),
            expanding: None,
            pending_maps: vec![],
            moved: HashMap::new(),
            loop_depth: 0,
            decl_depth: HashMap::new(),
            pending_unlocks: vec![],
            scope_unlocks: HashMap::new(),
            freeable: HashSet::new(),
            promote: false,
            defer_temps: None, defer_refs: false, cast_defaults: vec![], pending_defaults: vec![], pending_statics: vec![], pending_overloads: vec![], iter_hint: None, pending_eqs: vec![], pending_dbgs: vec![],
            flags: HashSet::new(),
            moved_fields: HashMap::new(),
            pending_clears: vec![],
            partials: HashMap::new(),
            cleanups: vec![],
            closure_args_owned: false,
            ext_temps: None,
            pending_free: None, rc_fresh: false, rc_owned: HashSet::new(), rc_made: HashSet::new(),
            ret_label: None, cur_fn: String::new(), cur_mod: String::new(), assoc_later: RefCell::new(vec![]), pending_clo_rets: vec![], recv_exact: false, clo_expect: None,
            ret_base: 0,
            move_caps: HashMap::new(),
        }
    }

    // a static helper per (operation, named type), so recursive types (Box<Self>) generate finite code
    pub fn helper(&mut self, kind: &str, t: &Ty) -> R<String> {
        let key = mangle(t);
        let name = format!("fl_{}_{}", kind, key);
        if self.helper_done.insert(name.clone()) {
            // the helper looks inside the type (and inside the anonymous types its fields reach): their full
            // definitions must be in this unit
            self.use_ty(t);
            let mut fts: Vec<Ty> = struct_fields(self.g, t).map(|f| f.0.into_iter().map(|x| x.1).collect()).unwrap_or_default();
            fts.extend(enum_variants(self.g, t).unwrap_or_default().into_iter().flat_map(|v| v.1.into_iter().map(|x| x.1)));
            while let Some(ft) = fts.pop() {
                match self.resolve(&ft) {
                    Ty::Ref(i, _) | Ty::Ptr(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Weak(i) => fts.push(*i),
                    x @ (Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..)) => {
                        self.use_ty(&x);
                        match &x {
                            Ty::Tuple(ts) => fts.extend(ts.iter().cloned()),
                            Ty::Array(i, _) | Ty::Opt(i) => fts.push((**i).clone()),
                            Ty::Res(a, b) => fts.extend([(**a).clone(), (**b).clone()]),
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            let ct = cty(t);
            let proto = match kind {
                "dbg" => format!("static void {}(FILE* __st, {}* v)", name, ct),
                "eq" => format!("static bool {}({}* a, {}* b)", name, ct, ct),
                "cmp" => format!("static int {}({}* a, {}* b)", name, ct, ct),
                "hash" => format!("static uint64_t {}({}* v)", name, ct),
                "free" | "dropg" => format!("static void {}({}* v)", name, ct),
                _ => format!("static {} {}({}* v)", ct, name, ct),
            };
            self.helper_protos.push(format!("#ifndef HP_{0}\n#define HP_{0}\n{1};\n#endif\n", name, proto));
            let saved = self.expanding.replace(key);
            let body = match kind {
                "dbg" => self.debug_code("(*v)", t, "__st"),
                "eq" => self.eq_code("(*a)", "(*b)", t).map(|e| format!("return {};", e)),
                "cmp" => self.cmp_code("(*a)", "(*b)", t).map(|e| format!("return {};", e)),
                "hash" => {
                    self.expanding = None;
                    self.hash_fields("(*v)", t)
                }
                "free" => {
                    self.expanding = None;
                    self.free_fields("(*v)", t)
                }
                "dropg" => {
                    self.expanding = None;
                    self.drop_fields("v", t)
                }
                _ => self.clone_code("(*v)", t).map(|e| format!("return {};", e)),
            };
            self.expanding = saved;
            let body = body?;
            self.helper_bodies.push(format!("#ifndef HB_{0}\n#define HB_{0}\n{1} {{ {2} }}\n#endif\n", name, proto, body));
        }
        Ok(name)
    }

    // inside a helper for `t`, expand its fields once; everywhere else call the helper
    fn expand_here(&mut self, t: &Ty) -> bool {
        if self.expanding.as_deref() == Some(mangle(t).as_str()) {
            self.expanding = None;
            true
        } else {
            false
        }
    }

    // ---- ownership: values of non-Copy types move; using one afterwards is an error (like rustc E0382)
    pub fn is_copy(&self, t: &Ty) -> bool {
        match self.resolve(t) {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Unit | Ty::Never | Ty::Ref(..) | Ty::Ptr(..) | Ty::Closure(_) | Ty::Var(_) | Ty::Param(_) | Ty::Formatter | Ty::FnPtr(..) | Ty::FnBox(..) => true,
            Ty::Tuple(ts) => ts.iter().all(|x| self.is_copy(x)),
            Ty::Array(i, _) | Ty::Opt(i) => self.is_copy(&i),
            Ty::Res(a, b) => self.is_copy(&a) && self.is_copy(&b),
            Ty::Named(n) | Ty::App(n, _) if self.g.impls.contains(&(n.clone(), "Copy".to_string())) => true,
            Ty::Named(n) | Ty::App(n, _) => self.g.structs.get(&n).map(|d| d.copy).or_else(|| self.g.enums.get(&n).map(|d| d.copy)).unwrap_or(true),
            _ => false,
        }
    }

    // `e` was used by value: if it names a non-Copy variable, that variable is now moved out
    pub fn consume(&mut self, e: &Expr, t: &Ty) {
        // `b as Box<dyn Tr>` / `rc as Rc<dyn Tr>` / `w as Weak<dyn Tr>`: moves into the coerced pointer
        if let Expr::Cast(x, _) = e {
            if matches!(self.resolve(t), Ty::Boxed(_) | Ty::Rc(_) | Ty::Weak(_)) {
                return self.consume(x, t);
            }
        }
        // moving a field out of a local (`let a = s.0;`): the rest of the local still drops, that field does not
        if let Expr::Field(..) = e {
            let mut path = Vec::new();
            let mut cur = e;
            while let Expr::Field(b, f) = cur {
                path.push(f.clone());
                cur = b;
            }
            if let Expr::Var(n) = cur {
                if let Some((vt, c)) = self.lookup(n) {
                    if !self.is_copy(t) && !matches!(self.resolve(&vt), Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_)) {
                        path.reverse();
                        let v = self.moved_fields.entry(c).or_default();
                        if !v.contains(&path) {
                            v.push(path);
                        }
                    }
                }
            }
            return;
        }
        if let Expr::Var(n) = e {
            if let Some((vt, c)) = self.lookup(n) {
                // an Rc used by value has a new owner: this local no longer drops it
                self.rc_owned.remove(&c);
                self.rc_made.remove(&c);
                if self.is_copy(&vt) || self.is_copy(t) {
                    return;
                }
                if self.flags.contains(&c) {
                    // the drop flag records the move at run time (also inside loops and branches)
                    self.pending_clears.push(format!("df_{} = 0;", c));
                }
                // a move inside a loop of a variable from outside it is not tracked (it may be the last iteration)
                if self.decl_depth.get(&c).copied().unwrap_or(0) < self.loop_depth {
                    return;
                }
                if std::env::var_os("FLINT_DEBUG_STMT").is_some() {
                    MOVED_AT.with(|m| m.borrow_mut().insert(c.clone(), CUR_STMT.with(|s| s.borrow().clone())));
                }
                self.moved.insert(c, n.clone());
            }
        }
    }

    // a value going into storage (a field, an element, an argument): unit becomes a byte
    pub fn slot(&self, c: String, t: &Ty) -> String {
        match self.resolve(t) {
            Ty::Unit | Ty::Never => format!("({{ {}; (char)0; }})", c),
            Ty::Var(id) => sval(&Ty::Var(id), &c),
            _ => c,
        }
    }

    pub fn fresh(&mut self, n: &str) -> String {
        self.n += 1;
        format!("v_{}_{}", n.replace(|c: char| !c.is_ascii_alphanumeric() && c != '_', "_"), self.n)
    }

    pub fn use_ty(&mut self, t: &Ty) {
        match t {
            Ty::Var(_) | Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..) | Ty::Vec(_) | Ty::App(..) | Ty::Slice(_) | Ty::Map(..) | Ty::Set(..) => self.used.push(t.clone()),
            Ty::Closure(id) if *id >= GLOBAL_CLOSURE => self.used.push(t.clone()),
            Ty::FnPtr(..) | Ty::FnBox(..) => self.used.push(t.clone()),
            Ty::Rc(i) | Ty::Weak(i) | Ty::Ptr(i, _) if !matches!(**i, Ty::Slice(_)) => {
                let i = (**i).clone();
                self.use_ty(&i);
            }
            Ty::Rc(i) | Ty::Weak(i) => self.used.push(Ty::Ref(i.clone(), false)),
            Ty::Ptr(i, m) => self.used.push(Ty::Ref(i.clone(), *m)),
            Ty::Ref(i, _) | Ty::Boxed(i) => {
                if let Ty::Slice(_) = **i {
                    self.used.push(t.clone());
                } else {
                    let i = (**i).clone();
                    self.use_ty(&i);
                }
            }
            _ => {}
        }
    }

    pub fn src_ty(&self, t: &Ty) -> Ty {
        let t = subst(t, &self.sub);
        let t = self.freshen(&t);
        let t = self.norm_ty(&t);
        self.concrete_dyns(&t, &self.sub)
    }

    // a trait's methods in vtable order, for user traits and `dyn Foo<X>` specialisations made while lowering
    pub fn sigs_of(&self, tr: &str) -> Option<Vec<Func>> {
        self.g.trait_sigs.get(tr).cloned().or_else(|| self.g.dyn_lazy.borrow().get(tr).cloned())
    }

    pub fn supers_of(&self, tr: &str) -> Vec<String> {
        self.g.trait_supers.get(tr).or_else(|| self.g.trait_supers.get(&crate::syntax::dyn_base(tr))).cloned().unwrap_or_default()
    }

    // `dyn Foo<A>` from generic code, once A is known: the specialisation for those arguments
    pub fn concrete_dyns(&self, t: &Ty, m: &HashMap<String, Ty>) -> Ty {
        let r = |x: &Ty| self.concrete_dyns(x, m);
        match t {
            Ty::Dyn(n) => {
                let Some((base, args)) = crate::syntax::dyn_args(n) else { return t.clone() };
                if !args.iter().any(|a| format!("{:?}", a).contains("Param(")) {
                    return t.clone();
                }
                let a2: Vec<Ty> = args.iter().map(|a| self.deep(&subst(a, m))).collect();
                if a2.iter().any(|a| has_var(a) || format!("{:?}", a).contains("Param(")) {
                    return t.clone();
                }
                let key = format!("{:?}", a2);
                let mut specs = crate::syntax::DYN_SPECS.lock().unwrap();
                if let Some(s) = specs.iter().find(|s| s.1 == base && format!("{:?}", s.2) == key) {
                    return Ty::Dyn(s.0.clone());
                }
                let name = format!("{}__dynz{}", base, mangle(&Ty::Tuple(a2.clone())));
                specs.push((name.clone(), base.clone(), a2.clone()));
                drop(specs);
                let gm: HashMap<String, Ty> = self.g.trait_generics.get(&base).cloned().unwrap_or_default().into_iter().zip(a2).collect();
                let sigs: Vec<Func> = self.g.trait_sigs.get(&base).cloned().unwrap_or_default().into_iter().map(|mut f| {
                    f.params = f.params.iter().map(|(q, ty)| (q.clone(), subst(ty, &gm))).collect();
                    f.ret = subst(&f.ret, &gm);
                    f
                }).collect();
                self.g.dyn_lazy.borrow_mut().insert(name.clone(), sigs);
                Ty::Dyn(name)
            }
            Ty::Ref(i, mu) => Ty::Ref(Box::new(r(i)), *mu),
            Ty::Ptr(i, mu) => Ty::Ptr(Box::new(r(i)), *mu),
            Ty::Boxed(i) => Ty::Boxed(Box::new(r(i))),
            Ty::Rc(i) => Ty::Rc(Box::new(r(i))),
        Ty::Weak(i) => Ty::Weak(Box::new(r(i))),
            Ty::Vec(i) => Ty::Vec(Box::new(r(i))),
            Ty::Opt(i) => Ty::Opt(Box::new(r(i))),
            Ty::Res(a, b) => Ty::Res(Box::new(r(a)), Box::new(r(b))),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(r).collect()),
            Ty::App(n, ts) => Ty::App(n.clone(), ts.iter().map(r).collect()),
            _ => t.clone(),
        }
    }

    // resolve associated types and const-generic array lengths wherever they are already decidable
    pub fn norm_ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Assoc(..) | Ty::ArrayN(..) => {
                let r = self.resolve(t);
                if matches!(r, Ty::Assoc(..) | Ty::ArrayN(..)) {
                    match r {
                        Ty::Assoc(b, n) => Ty::Assoc(Box::new(self.norm_ty(&b)), n),
                        Ty::ArrayN(e, n) => match &*n {
                            // a length written as a constant expression: evaluated once the generics are known
                            Ty::Named(k) if k.starts_with("__cexpr") => match crate::syntax::const_expr_of(k).and_then(|x| self.const_int(&x)) {
                                Some(v) if v >= 0 => Ty::Array(Box::new(self.norm_ty(&e)), v as usize),
                                _ => Ty::ArrayN(Box::new(self.norm_ty(&e)), n),
                            },
                            _ => Ty::ArrayN(Box::new(self.norm_ty(&e)), n),
                        },
                        _ => unreachable!(),
                    }
                } else {
                    self.norm_ty(&r)
                }
            }
            Ty::Ref(i, m) => Ty::Ref(Box::new(self.norm_ty(i)), *m),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| self.norm_ty(x)).collect()),
            Ty::Array(i, n) => Ty::Array(Box::new(self.norm_ty(i)), *n),
            Ty::Opt(i) => Ty::Opt(Box::new(self.norm_ty(i))),
            Ty::Res(a, b) => Ty::Res(Box::new(self.norm_ty(a)), Box::new(self.norm_ty(b))),
            Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(|x| self.norm_ty(x)).collect()),
            Ty::Vec(i) => Ty::Vec(Box::new(self.norm_ty(i))),
            Ty::Boxed(i) => Ty::Boxed(Box::new(self.norm_ty(i))),
            Ty::Ptr(i, m) => Ty::Ptr(Box::new(self.norm_ty(i)), *m),
            Ty::Slice(i) => Ty::Slice(Box::new(self.norm_ty(i))),
            Ty::Rc(i) => Ty::Rc(Box::new(self.norm_ty(i))),
            Ty::Weak(i) => Ty::Weak(Box::new(self.norm_ty(i))),
            Ty::Map(a, b, so) => Ty::Map(Box::new(self.norm_ty(a)), Box::new(self.norm_ty(b)), *so),
            Ty::Set(a, so) => Ty::Set(Box::new(self.norm_ty(a)), *so),
            Ty::FnPtr(ps, r, hr) => Ty::FnPtr(ps.iter().map(|x| self.norm_ty(x)).collect(), Box::new(self.norm_ty(r)), *hr),
            Ty::FnBox(ps, r, hr) => Ty::FnBox(ps.iter().map(|x| self.norm_ty(x)).collect(), Box::new(self.norm_ty(r)), *hr),
            t => t.clone(),
        }
    }

    fn freshen(&self, t: &Ty) -> Ty {
        match t {
            Ty::Var(u32::MAX) => self.new_var(),
            Ty::Ref(i, m) => Ty::Ref(Box::new(self.freshen(i)), *m),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| self.freshen(x)).collect()),
            Ty::Array(i, n) => Ty::Array(Box::new(self.freshen(i)), *n),
            Ty::Opt(i) => Ty::Opt(Box::new(self.freshen(i))),
            Ty::Res(a, b) => Ty::Res(Box::new(self.freshen(a)), Box::new(self.freshen(b))),
            Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(|x| self.freshen(x)).collect()),
            Ty::Vec(i) => Ty::Vec(Box::new(self.freshen(i))),
            Ty::Boxed(i) => Ty::Boxed(Box::new(self.freshen(i))),
            Ty::Ptr(i, m) => Ty::Ptr(Box::new(self.freshen(i)), *m),
            Ty::Slice(i) => Ty::Slice(Box::new(self.freshen(i))),
            Ty::Map(k, v, so) => Ty::Map(Box::new(self.freshen(k)), Box::new(self.freshen(v)), *so),
            Ty::Set(k, so) => Ty::Set(Box::new(self.freshen(k)), *so),
            Ty::Rc(i) => Ty::Rc(Box::new(self.freshen(i))),
            Ty::Weak(i) => Ty::Weak(Box::new(self.freshen(i))),
            Ty::Assoc(b, n) => Ty::Assoc(Box::new(self.freshen(b)), n.clone()),
            Ty::ArrayN(t, n) => Ty::ArrayN(Box::new(self.freshen(t)), Box::new(self.freshen(n))),
            Ty::FnPtr(ps, r, hr) => Ty::FnPtr(ps.iter().map(|x| self.freshen(x)).collect(), Box::new(self.freshen(r)), *hr),
            Ty::FnBox(ps, r, hr) => Ty::FnBox(ps.iter().map(|x| self.freshen(x)).collect(), Box::new(self.freshen(r)), *hr),
            t => t.clone(),
        }
    }

    pub fn new_var(&self) -> Ty {
        let mut n = self.tv_n.borrow_mut();
        *n += 1;
        Ty::Var(*n)
    }

    // `as *const _` casts no later use decided: the operand's pointee
    pub fn apply_cast_defaults(&mut self) {
        for (t, f) in std::mem::take(&mut self.cast_defaults) {
            if let Ty::Ref(ti, _) = self.resolve(&t) {
                if matches!(self.resolve(&ti), Ty::Var(_)) {
                    let _ = self.unify(&t, &f, "cast");
                }
            }
        }
    }

    pub fn settle(&self, text: String) -> R<String> {
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        loop {
            let a = rest.find("__FLEX");
            let b = rest.find("__TV");
            let p = match (a, b) {
                (None, None) => break,
                (Some(x), None) => x,
                (None, Some(y)) => y,
                (Some(x), Some(y)) => x.min(y),
            };
            out.push_str(&rest[..p]);
            if rest[p..].starts_with("__FLEXF") {
                // a float literal's type: C name (FC) or mangled name (FM)
                let kind = &rest[p + 7..p + 8];
                let after = &rest[p + 8..];
                let end = after.find("__").unwrap();
                let id: &'static str = Box::leak(format!("?{}", &after[..end]).into_boxed_str());
                let t = self.deep(&Ty::Float(id));
                out.push_str(&if kind == "C" { cty(&t) } else { mangle(&t) });
                rest = &after[end + 2..];
            } else if rest[p..].starts_with("__FLEX") {
                let after = &rest[p + 6..];
                let end = after.find("__").unwrap();
                let id: &'static str = Box::leak(format!("?{}", &after[..end]).into_boxed_str());
                let t = self.deep(&Ty::Int(id));
                out.push_str(&cty(&t));
                rest = &after[end + 2..];
            } else {
                let kind = &rest[p + 4..p + 5];
                let after = &rest[p + 5..];
                let end = after.find("__").unwrap();
                let id: u32 = after[..end].parse().map_err(|_| "internal: bad placeholder")?;
                let t = self.deep(&Ty::Var(id));
                if has_var(&t) {
                    if std::env::var("FLINT_DEBUG").is_ok() {
                        let lo = out.len().saturating_sub(300);
                        eprintln!("unresolved type near: {} <<{}>>", &out[out.floor_char_boundary(lo)..], &after[..after.len().min(200)]);
                    }
                    return Err("type annotations needed: a value's type could not be inferred".into());
                }
                out.push_str(&match kind { "C" => cty(&t), "F" => fty(&t), "W" => if matches!(t, Ty::Unit | Ty::Never) { "FL_UNITV".into() } else { String::new() }, "O" => mangle(&Ty::Opt(Box::new(t.clone()))), _ => mangle(&t) });
                rest = &after[end + 2..];
            }
        }
        out.push_str(rest);
        if out.contains("__FLEX") || out.contains("__TV") {
            return self.settle(out);
        }
        Ok(void_vars(out))
    }

    pub fn lookup(&self, n: &str) -> Option<(Ty, String)> {
        for s in self.scopes.iter().rev() {
            for (k, t, c) in s.iter().rev() {
                if k == n {
                    return Some((t.clone(), c.clone()));
                }
            }
        }
        // a name a macro expansion wrote (marked `__hK`) that the expansion did not bind: it means the plain name
        if let Some(base) = unhygiene(n) {
            return self.lookup(base);
        }
        None
    }

    pub fn resolve(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        loop {
            match &t {
                Ty::Int(n) | Ty::Float(n) if n.starts_with('?') => match self.flex.borrow().get(*n) {
                    Some(u) => t = u.clone(),
                    None => return t,
                },
                Ty::Var(id) => match self.tvars.borrow().get(id) {
                    Some(u) => t = u.clone(),
                    None => return t,
                },
                Ty::Ref(i, _) if matches!(**i, Ty::Var(_) | Ty::Named(_)) => return if matches!(self.resolve(i), Ty::Named(n) if n == "str") { Ty::Str } else { t },
                Ty::Assoc(b, n) => match self.assoc_of(b, n) {
                    Some(u) => t = u,
                    None => return t,
                },
                Ty::ArrayN(e, n) => match self.resolve(n) {
                    Ty::Named(k) if k.starts_with('#') => return Ty::Array(e.clone(), k[1..].parse().unwrap_or(0)),
                    _ => return t,
                },
                _ => return t,
            }
        }
    }

    // <B as Trait>::N once B is known: the impl's `type N = ..`, with the impl's generics bound from B
    pub fn assoc_of(&self, b: &Ty, n: &str) -> Option<Ty> {
        if let Ty::Int(fl) = self.resolve(b) {
            if fl.starts_with('?') {
                // an integer literal whose type only a trait impl decides: the one integer type with this associated type
                let ints = ["i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize"];
                let found: Vec<&str> = ints.iter().copied().filter(|k| self.g.assoc.contains_key(&(k.to_string(), n.to_string()))).collect();
                if found.len() == 1 {
                    self.flex.borrow_mut().insert(fl.to_string(), Ty::Int(found[0]));
                }
            }
        }
        // integer literals stay open here: the associated type may be what decides them
        let b = self.deep_open(b);
        let (b, gat_args) = gat_split(&b);
        if has_var(&b) || gat_args.iter().any(has_var) {
            return None;
        }
        let key = crate::syntax::type_key(&assoc_base(&b));
        if !self.g.assoc.contains_key(&(key.clone(), n.to_string())) {
            // std's own associated types: arithmetic Output of numbers, Deref Target of boxes and references
            match (&b, n) {
                (Ty::Int(_) | Ty::Float(_) | Ty::Bool, "Output") => return Some(b.clone()),
                // `<i32 as Add<i32>>::Output`
                (Ty::App(tr, a), "Output") if tr == "__tr" && !a.is_empty() && matches!(a[0], Ty::Int(_) | Ty::Float(_) | Ty::Bool) && !self.g.assoc.contains_key(&(crate::syntax::type_key(&a[0]), n.to_string())) => return Some(a[0].clone()),
                (Ty::Boxed(i) | Ty::Rc(i) | Ty::Ref(i, _), "Target") => return Some((**i).clone()),
                (Ty::String, "Target") => return Some(Ty::Str),
                (Ty::Vec(e), "Target") => return Some(Ty::Slice(e.clone())),
                (Ty::Int(_), "Err") => return Some(Ty::Named("ParseIntError".into())),
                (Ty::Float(_), "Err") => return Some(Ty::Named("ParseFloatError".into())),
                _ => {}
            }
        }
        if n == "Item" && !self.g.assoc.contains_key(&(key.clone(), n.to_string())) {
            // std's iterator types written out by name: slice::Iter<T>, Cloned<I>, Fuse<I>, Enumerate<I>, ..
            if let Ty::App(an, a) = &b {
                if a.len() == 1 && !self.g.structs.contains_key(an.as_str()) {
                    let inner = || self.assoc_of(&a[0], "Item");
                    match an.rsplit("::").next().unwrap_or(an) {
                        "Iter" => return Some(Ty::Ref(Box::new(a[0].clone()), false)),
                        "IterMut" => return Some(Ty::Ref(Box::new(a[0].clone()), true)),
                        "IntoIter" => return Some(a[0].clone()),
                        "Cloned" | "Copied" => return inner().map(|t| match t { Ty::Ref(i, _) => *i, t => t }),
                        "Fuse" | "Rev" | "Skip" | "Take" | "StepBy" | "Cycle" | "Peekable" => return inner(),
                        "Enumerate" => return inner().map(|t| Ty::Tuple(vec![Ty::Int("usize"), t])),
                        _ => {}
                    }
                }
            }
        }
        if !self.g.assoc.contains_key(&(key.clone(), n.to_string())) && matches!(n, "IntoIter" | "Item") {
            // std collections: IntoIterator::IntoIter / Item
            let item = match &b {
                Ty::Vec(e) | Ty::Array(e, _) => Some((**e).clone()),
                Ty::Ref(i, m) => match &**i {
                    Ty::Vec(e) | Ty::Array(e, _) | Ty::Slice(e) => Some(Ty::Ref(e.clone(), *m)),
                    _ => None,
                },
                Ty::Opt(e) => Some((**e).clone()),
                _ => None,
            };
            if let Some(it) = item {
                return Some(if n == "Item" { it } else { Ty::App("FlIter".into(), vec![it]) });
            }
        }
        if n == "Output" {
            match &b {
                Ty::FnPtr(_, ret, _) | Ty::FnBox(_, ret, _) => return Some((**ret).clone()),
                Ty::Closure(id) if *id >= GLOBAL_CLOSURE => {
                    if let Some(rt) = self.g.closure_defs.borrow()[*id - GLOBAL_CLOSURE].ret.clone() {
                        return Some(rt);
                    }
                }
                _ => {}
            }
        }
        let base = assoc_base(&b);
        let (mkey, (at, ig, target)) = match self.g.assoc.get(&(key.clone(), n.to_string())) {
            Some(e) => (key.clone(), e.clone()),
            None if matches!(base, Ty::Boxed(_)) => match self.g.assoc.get(&("Box___any".to_string(), n.to_string())) {
                Some(e) => ("Box___any".to_string(), e.clone()),
                None => ("__any".to_string(), self.g.assoc.get(&("__any".to_string(), n.to_string()))?.clone()),
            },
            None => ("__any".to_string(), self.g.assoc.get(&("__any".to_string(), n.to_string()))?.clone()),
        };
        let mut map: HashMap<String, Ty> = HashMap::new();
        assoc_match(&target, &b, &mut map);
        gat_bind(&ig, &gat_args, &mut map);
        let bs = crate::syntax::IMPL_ASSOC_BOUNDS.lock().unwrap().get(&mkey).cloned();
        if let Some(bs) = bs {
            for (pn, an, pat) in &bs {
                if let Some(pt) = map.get(pn).cloned() {
                    if let Some(actual) = self.assoc_of(&pt, an) {
                        let actual = self.norm_ty(&actual);
                        if !matches!(actual, Ty::Assoc(..)) {
                            crate::ext::match_ty(pat, &actual, &mut map);
                        }
                    }
                }
            }
        }
        Some(subst(&at, &map))
    }

    // an associated type through its impl's template, with the base's unknowns left in place
    pub fn assoc_template(&self, base: &Ty, n: &str) -> Option<Ty> {
        let b = self.deep_open(base);
        let (b, gat_args) = gat_split(&b);
        if matches!(b, Ty::Var(_) | Ty::Param(_)) {
            return None;
        }
        let key = crate::syntax::type_key(&assoc_base(&b));
        let (at, ig, target) = self.g.assoc.get(&(key, n.to_string()))?.clone();
        let mut map: HashMap<String, Ty> = HashMap::new();
        assoc_match(&target, &b, &mut map);
        gat_bind(&ig, &gat_args, &mut map);
        let out = subst(&at, &map);
        if matches!(out, Ty::Param(_)) || out == Ty::Assoc(Box::new(base.clone()), n.to_string()) {
            return None;
        }
        Some(out)
    }

    // the C type of a value whose type may still be settled later (an array length or associated type decided by
    // a later statement): a placeholder the end of the function resolves
    pub fn cty_late(&self, t: &Ty) -> String {
        let n = self.norm_ty(&self.deep_open_with(t, true));
        fn open(t: &Ty) -> bool {
            match t {
                Ty::ArrayN(..) | Ty::Assoc(..) => true,
                Ty::Ref(i, _) | Ty::Array(i, _) | Ty::Opt(i) | Ty::Vec(i) | Ty::Boxed(i) | Ty::Slice(i) | Ty::Rc(i) | Ty::Weak(i) => open(i),
                Ty::Tuple(ts) | Ty::App(_, ts) => ts.iter().any(open),
                Ty::Res(a, b) => open(a) || open(b),
                _ => false,
            }
        }
        if open(&n) {
            // a projection still to be resolved: its base type is decided now (an undecided float literal is an f64)
            let n = self.norm_ty(&self.deep_open(t));
            if !open(&n) {
                return cty(&n);
            }
            let v = self.new_var();
            let _ = self.unify(&v, &n, "value");
            return cty(&v);
        }
        cty(&n)
    }

    // like deep, but an integer literal's type stays undecided
    pub fn deep_open(&self, t: &Ty) -> Ty {
        self.deep_open_with(t, false)
    }

    // `floats`: a float literal's type stays undecided too (for C type names settled later)
    pub fn deep_open_with(&self, t: &Ty, floats: bool) -> Ty {
        match self.resolve(t) {
            Ty::Ref(i, m) => Ty::Ref(Box::new(self.deep_open_with(&i, floats)), m),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| self.deep_open_with(x, floats)).collect()),
            Ty::Array(i, n) => Ty::Array(Box::new(self.deep_open_with(&i, floats)), n),
            Ty::Opt(i) => Ty::Opt(Box::new(self.deep_open_with(&i, floats))),
            Ty::Res(a, b) => Ty::Res(Box::new(self.deep_open_with(&a, floats)), Box::new(self.deep_open_with(&b, floats))),
            Ty::App(n, a) => Ty::App(n, a.iter().map(|x| self.deep_open_with(x, floats)).collect()),
            Ty::Vec(i) => Ty::Vec(Box::new(self.deep_open_with(&i, floats))),
            Ty::Boxed(i) => Ty::Boxed(Box::new(self.deep_open_with(&i, floats))),
            Ty::Rc(i) => Ty::Rc(Box::new(self.deep_open_with(&i, floats))),
            Ty::Weak(i) => Ty::Weak(Box::new(self.deep_open_with(&i, floats))),
            Ty::Slice(i) => Ty::Slice(Box::new(self.deep_open_with(&i, floats))),
            Ty::Map(k, v, so) => Ty::Map(Box::new(self.deep_open_with(&k, floats)), Box::new(self.deep_open_with(&v, floats)), so),
            Ty::Set(k, so) => Ty::Set(Box::new(self.deep_open_with(&k, floats)), so),
            Ty::FnPtr(ps, r, hr) => Ty::FnPtr(ps.iter().map(|x| self.deep_open_with(x, floats)).collect(), Box::new(self.deep_open_with(&r, floats)), hr),
            Ty::FnBox(ps, r, hr) => Ty::FnBox(ps.iter().map(|x| self.deep_open_with(x, floats)).collect(), Box::new(self.deep_open_with(&r, floats)), hr),
            Ty::Assoc(b, n) => Ty::Assoc(Box::new(self.deep_open_with(&b, floats)), n),
            Ty::ArrayN(e, n) => Ty::ArrayN(Box::new(self.deep_open_with(&e, floats)), Box::new(self.deep_open_with(&n, floats))),
            t @ Ty::Int(_) => t,
            t @ Ty::Float(_) if floats => t,
            _ => self.deep(t),
        }
    }

    pub fn deep(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Int(n) if n.starts_with('?') => Ty::Int("i32"),
            Ty::Float(n) if n.starts_with('?') => Ty::Float("f64"),
            Ty::Ref(i, m) => Ty::Ref(Box::new(self.deep(&i)), m),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| self.deep(x)).collect()),
            Ty::Array(i, n) => Ty::Array(Box::new(self.deep(&i)), n),
            Ty::Opt(i) => Ty::Opt(Box::new(self.deep(&i))),
            Ty::Res(a, b) => Ty::Res(Box::new(self.deep(&a)), Box::new(self.deep(&b))),
            Ty::App(n, a) => Ty::App(n, a.iter().map(|x| self.deep(x)).collect()),
            Ty::Assoc(b, n) => Ty::Assoc(Box::new(self.deep(&b)), n),
            Ty::ArrayN(e, n) => match self.deep(&n) {
                // a length a later use decided
                Ty::Named(k) if k.starts_with('#') => Ty::Array(Box::new(self.deep(&e)), k[1..].parse().unwrap_or(0)),
                n2 => Ty::ArrayN(Box::new(self.deep(&e)), Box::new(n2)),
            },
            Ty::Vec(i) => Ty::Vec(Box::new(self.deep(&i))),
            Ty::Boxed(i) => Ty::Boxed(Box::new(self.deep(&i))),
            Ty::Rc(i) => Ty::Rc(Box::new(self.deep(&i))),
            Ty::Weak(i) => Ty::Weak(Box::new(self.deep(&i))),
            Ty::Ptr(i, m) => Ty::Ptr(Box::new(self.deep(&i)), m),
            Ty::Slice(i) => Ty::Slice(Box::new(self.deep(&i))),
            Ty::Map(k, v, so) => Ty::Map(Box::new(self.deep(&k)), Box::new(self.deep(&v)), so),
            Ty::Set(k, so) => Ty::Set(Box::new(self.deep(&k)), so),
            Ty::FnPtr(ps, r, hr) => Ty::FnPtr(ps.iter().map(|x| self.deep(x)).collect(), Box::new(self.deep(&r)), hr),
            Ty::FnBox(ps, r, hr) => Ty::FnBox(ps.iter().map(|x| self.deep(x)).collect(), Box::new(self.deep(&r)), hr),
            t => t,
        }
    }

    // may the function being lowered name this private field ("Type.field") or method ("Type::method")?
    pub fn accessible(&self, key: &str) -> bool {
        match crate::syntax::PRIVATE.lock().unwrap().get(key) {
            None => true,
            Some(m) => self.cur_mod == *m || self.cur_mod.starts_with(&format!("{}::", m)),
        }
    }

    // `*x` where x's type has a DerefMut impl, used as a place that is mutated: `*x.deref_mut()`
    pub fn deref_mut_place(&mut self, e: &Expr) -> Option<Expr> {
        let Expr::Deref(x) = e else { return None };
        if matches!(&**x, Expr::MCall(_, m, _, _) if m == "deref_mut" || m == "deref") {
            return None;
        }
        let t = self.peek_ty(x)?;
        match self.resolve(&t) {
            Ty::Named(n) | Ty::App(n, _) if self.g.impls.contains(&(n.clone(), "DerefMut".to_string())) => Some(Expr::Deref(Box::new(Expr::MCall(x.clone(), "deref_mut".into(), vec![], vec![])))),
            _ => None,
        }
    }

    // a constant expression built only from literals, constants and constructors (what `&` promotes to a static)
    pub fn const_aggregate(&mut self, e: &Expr) -> bool {
        match e {
            Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Char(_) | Expr::Str(_) => true,
            Expr::Un("-", x) => matches!(**x, Expr::Int(_) | Expr::Float(_)),
            // a macro's expansion: a block that is only its value
            Expr::Block(b) if b.stmts.is_empty() => b.tail.as_ref().map_or(false, |t| self.const_aggregate(t)),
            Expr::Array(xs) | Expr::Tuple(xs) => xs.iter().all(|x| self.const_aggregate(x)),
            Expr::StructLit(_, fs) => fs.iter().all(|(_, x)| self.const_aggregate(x)),
            Expr::Call(n, _, xs) => (self.g.structs.get(n.as_str()).map_or(false, |d| d.tuple) || (!self.g.funcs.contains_key(n.as_str()) && self.variant(n, None).is_some())) && xs.iter().all(|x| self.const_aggregate(x)),
            Expr::Var(n) => self.lookup(n).is_none() && (self.g.structs.contains_key(n.as_str()) || self.g.consts.contains_key(n.as_str()) || self.variant(n, None).is_some()),
            _ => false,
        }
    }

    pub fn new_flex(&self) -> Ty {
        let mut n = self.flex_n.borrow_mut();
        *n += 1;
        Ty::Int(Box::leak(format!("?{}", *n).into_boxed_str()))
    }

    pub fn unify(&self, want: &Ty, got: &Ty, what: &str) -> R<()> {
        let (want, got) = (self.resolve(want), self.resolve(got));
        if want == got || got == Ty::Never || want == Ty::Never {
            return Ok(());
        }
        // `<B as Tr>::N` whose B still has unknowns: the impl's template (`type Item = T` for `impl<T> .. for X<T>`) relates them
        for (a, b) in [(&want, &got), (&got, &want)] {
            if let Ty::Assoc(base, n) = a {
                if matches!(b, Ty::Assoc(..)) && has_var(&self.deep(base)) {
                    // both sides are projections: each goes through its impl's template in turn
                    if let Some(t) = self.assoc_template(base, n) {
                        return self.unify(&t, b, what);
                    }
                }
                if !matches!(b, Ty::Assoc(..)) {
                    if let Some(t) = self.assoc_template(base, n) {
                        return self.unify(&t, b, what);
                    }
                    if matches!(self.resolve(base), Ty::Var(_)) && !matches!(b, Ty::Var(_)) {
                        // nothing says what the base is yet: whatever decides it later is held to this
                        self.assoc_later.borrow_mut().push((a.clone(), b.clone()));
                        return Ok(());
                    }
                }
            }
        }
        match (&want, &got) {
            (Ty::Var(a), _) => {
                self.tvars.borrow_mut().insert(*a, got.clone());
                Ok(())
            }
            (_, Ty::Var(b)) => {
                self.tvars.borrow_mut().insert(*b, want.clone());
                Ok(())
            }
            (Ty::Float(w), Ty::Float(g)) if g.starts_with('?') => {
                self.flex.borrow_mut().insert(g.to_string(), Ty::Float(w));
                Ok(())
            }
            (Ty::Float(w), Ty::Float(_)) if w.starts_with('?') => {
                self.flex.borrow_mut().insert(w.to_string(), got.clone());
                Ok(())
            }
            (Ty::Int(w), Ty::Int(g)) if is_flex(&got) => {
                self.flex.borrow_mut().insert(g.to_string(), Ty::Int(w));
                Ok(())
            }
            (Ty::Int(w), Ty::Int(_)) if is_flex(&want) => {
                self.flex.borrow_mut().insert(w.to_string(), got.clone());
                Ok(())
            }
            (Ty::Ref(a, ma), Ty::Ref(b, mb)) => {
                if *ma && !*mb {
                    return Err(format!("type mismatch in {}: expected &mut, found &", what));
                }
                self.unify(a, b, what)
            }
            (Ty::Ptr(a, ma), Ty::Ptr(b, mb)) | (Ty::Ptr(a, ma), Ty::Ref(b, mb)) => {
                if *ma && !*mb {
                    return Err(format!("type mismatch in {}: expected *mut, found *const", what));
                }
                self.unify(a, b, what)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b) {
                    self.unify(x, y, what)?;
                }
                Ok(())
            }
            (Ty::App(n, a), Ty::App(m, b)) if n == m && a.len() == b.len() => {
                for (x, y) in a.iter().zip(b) {
                    self.unify(x, y, what)?;
                }
                Ok(())
            }
            (Ty::Array(a, n), Ty::Array(b, m)) if n == m => self.unify(a, b, what),
            (Ty::Array(a, n), Ty::ArrayN(b, l)) | (Ty::ArrayN(b, l), Ty::Array(a, n)) => {
                self.unify(a, b, what)?;
                self.unify(&Ty::Named(format!("#{}", n)), l, what)
            }
            (Ty::ArrayN(a, n), Ty::ArrayN(b, l)) => {
                self.unify(a, b, what)?;
                self.unify(n, l, what)
            }
            (Ty::Opt(a), Ty::Opt(b)) | (Ty::Vec(a), Ty::Vec(b)) | (Ty::Boxed(a), Ty::Boxed(b)) | (Ty::Rc(a), Ty::Rc(b)) | (Ty::Weak(a), Ty::Weak(b)) | (Ty::Slice(a), Ty::Slice(b)) => self.unify(a, b, what),
            (Ty::Res(a, b), Ty::Res(c, d)) | (Ty::Map(a, b, _), Ty::Map(c, d, _)) => {
                self.unify(a, c, what)?;
                self.unify(b, d, what)
            }
            (Ty::Set(a, _), Ty::Set(b, _)) => self.unify(a, b, what),
            (Ty::FnPtr(a, r, _), Ty::FnPtr(b, q, _)) | (Ty::FnBox(a, r, _), Ty::FnBox(b, q, _)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b) {
                    self.unify(x, y, what)?;
                }
                self.unify(r, q, what)
            }
            (Ty::Dyn(a), Ty::Dyn(b)) if crate::syntax::dyn_same(a, b) => Ok(()),
            // `&T` against `&str` (T: ?Sized): T is the unsized `str`, and `&str` stays the one string type
            (Ty::Ref(a, _), Ty::Str) | (Ty::Str, Ty::Ref(a, _)) if matches!(self.resolve(a), Ty::Var(_)) => self.unify(a, &Ty::Named("str".into()), what),
            _ => Err(format!("type mismatch in {}: expected {}, found {}", what, show(&self.deep(&want)), show(&self.deep(&got)))),
        }
    }

    // does `got` fit `want` without binding anything? (used before trying a coercion)
    pub fn fits(&self, want: &Ty, got: &Ty) -> bool {
        let (w, g) = (self.resolve(want), self.resolve(got));
        match (&w, &g) {
            _ if w == g => true,
            (Ty::Var(_), _) | (_, Ty::Var(_)) | (_, Ty::Never) => true,
            (Ty::Int(_), Ty::Int(_)) => is_flex(&w) || is_flex(&g),
            (Ty::Float(a), Ty::Float(b)) if a.starts_with('?') || b.starts_with('?') => true,
            (Ty::Ref(a, ma), Ty::Ref(b, mb)) | (Ty::Ptr(a, ma), Ty::Ptr(b, mb)) | (Ty::Ptr(a, ma), Ty::Ref(b, mb)) => (!*ma || *mb) && self.fits(a, b),
            (Ty::Tuple(a), Ty::Tuple(b)) | (Ty::App(_, a), Ty::App(_, b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.fits(x, y)) && (!matches!(w, Ty::App(..)) || matches!((&w, &g), (Ty::App(n, _), Ty::App(m, _)) if n == m)),
            (Ty::Array(a, n), Ty::Array(b, m)) => n == m && self.fits(a, b),
            (Ty::Array(a, _), Ty::ArrayN(b, _)) | (Ty::ArrayN(b, _), Ty::Array(a, _)) => self.fits(a, b),
            (Ty::Opt(a), Ty::Opt(b)) | (Ty::Vec(a), Ty::Vec(b)) | (Ty::Boxed(a), Ty::Boxed(b)) | (Ty::Rc(a), Ty::Rc(b)) | (Ty::Weak(a), Ty::Weak(b)) | (Ty::Slice(a), Ty::Slice(b)) => self.fits(a, b),
            (Ty::Res(a, b), Ty::Res(c, d)) | (Ty::Map(a, b, _), Ty::Map(c, d, _)) => self.fits(a, c) && self.fits(b, d),
            (Ty::Set(a, _), Ty::Set(b, _)) => self.fits(a, b),
            (Ty::FnPtr(a, r, _), Ty::FnPtr(b, q, _)) | (Ty::FnBox(a, r, _), Ty::FnBox(b, q, _)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.fits(x, y)) && self.fits(r, q),
            (Ty::Dyn(a), Ty::Dyn(b)) => crate::syntax::dyn_same(a, b),
            _ => false,
        }
    }

    // implicit conversions at coercion sites: &String -> &str, &Vec<T> / &[T; N] -> &[T], &Box<T> -> &T, &&T -> &T
    pub fn coerce(&mut self, code: &str, from: &Ty, to: &Ty) -> Option<String> {
        // one level inside the pointer resolved too (`fn(&T)` with T = dyn Tr bound later)
        let shallow = |x: &Self, t: &Ty| match x.resolve(t) {
            Ty::Ref(i, m) => Ty::Ref(Box::new(x.resolve(&i)), m),
            Ty::Boxed(i) => Ty::Boxed(Box::new(x.resolve(&i))),
            Ty::Rc(i) => Ty::Rc(Box::new(x.resolve(&i))),
            Ty::Weak(i) => Ty::Weak(Box::new(x.resolve(&i))),
            t => t,
        };
        let (from, to) = (shallow(self, from), shallow(self, to));
        // Rc<A> -> Rc<B> and Weak<A> -> Weak<B> unsize like references (e.g. Rc<[T; N]> -> Rc<[T]>, Rc<T> -> Rc<dyn Tr>)
        if let (Ty::Rc(a), Ty::Rc(b)) | (Ty::Weak(a), Ty::Weak(b)) = (&from, &to) {
            return self.coerce(code, &Ty::Ref(a.clone(), false), &Ty::Ref(b.clone(), false));
        }
        // raw pointers unsize like references (*const [T; N] -> *const [T], *mut T -> *mut dyn Tr)
        if let (Ty::Ptr(a, ma), Ty::Ptr(b, mb)) = (&from, &to) {
            let unsized_to = matches!(self.resolve(b), Ty::Slice(_) | Ty::Dyn(_)) || unsized_app(&self.deep(b));
            let unsized_from = matches!(self.resolve(a), Ty::Slice(_) | Ty::Dyn(_)) || unsized_app(&self.deep(a));
            if unsized_to && !unsized_from {
                return self.coerce(code, &Ty::Ref(a.clone(), *ma), &Ty::Ref(b.clone(), *mb));
            }
        }
        // &Box<dyn Tr> / &Rc<dyn Tr> -> &dyn Tr: the smart pointer already holds the object
        if let (Ty::Ref(a, _), Ty::Ref(b, _)) = (&from, &to) {
            if let (Ty::Boxed(ai) | Ty::Rc(ai), Ty::Dyn(tb)) = (self.resolve(a), self.resolve(b)) {
                if let Ty::Dyn(ta) = self.resolve(&ai) {
                    if crate::syntax::dyn_same(&ta, &tb) {
                        return Some(format!("(*{})", code));
                    }
                }
            }
        }
        // &dyn Sub -> &dyn Super (Box too): the sub-trait's vtable holds its supertraits' vtables after its methods
        if let (Ty::Boxed(a) | Ty::Ref(a, _), Ty::Boxed(b) | Ty::Ref(b, _)) = (&from, &to) {
            if let (Ty::Dyn(ta), Ty::Dyn(tb)) = (self.resolve(a), self.resolve(b)) {
                if crate::syntax::dyn_same(&ta, &tb) {
                    return Some(code.to_string());
                }
                if ta != tb {
                    let base = self.sigs_of(&ta).map_or(0, |v| v.len());
                    let sups = self.supers_of(&ta);
                    // `dyn Sub` -> `dyn Super<X>`: the supertrait entry for Super
                    let k = sups.iter().position(|x| *x == tb).or_else(|| sups.iter().position(|x| crate::syntax::dyn_base(x) == crate::syntax::dyn_base(&tb)))?;
                    return Some(format!("({{ fl_dyn __up = {}; (fl_dyn){{ __up.d, (const void**)__up.vt[{}] }}; }})", code, base + k));
                }
            }
        }
        // Box<T> -> Box<dyn Trait>, &T -> &dyn Trait
        if let (Ty::Boxed(a) | Ty::Ref(a, _), Ty::Boxed(b) | Ty::Ref(b, _)) = (&from, &to) {
            if let (false, Ty::Dyn(tr)) = (matches!(**a, Ty::Dyn(_)), &**b) {
                if let Ty::Int(fl) = self.resolve(a) {
                    if fl.starts_with('?') {
                        // `&1 as &dyn Tr`: the integer type that implements Tr
                        const INTS: &[&str] = &["i32", "isize", "usize", "i64", "u64", "u32", "u8", "i8", "u16", "i16", "i128", "u128"];
                        if let Some(k) = INTS.iter().find(|k| self.g.impls.contains(&(k.to_string(), tr.clone()))) {
                            let _ = self.unify(&Ty::Int(k), a, "trait object");
                        }
                    }
                }
                if matches!(from, Ty::Boxed(_)) == matches!(to, Ty::Boxed(_)) {
                    let (dcode, a_conc) = if let Ty::Closure(cid) = self.resolve(a) {
                        if cid < GLOBAL_CLOSURE {
                            let (ec, et) = self.export_closure(cid).ok()?;
                            let c2 = format!("({{ {0}* __cp = malloc(sizeof *__cp); *__cp = {1}; __cp; }})", cty(&et), ec);
                            (c2, et)
                        } else {
                            (code.to_string(), (**a).clone())
                        }
                    } else {
                        (code.to_string(), (**a).clone())
                    };
                    let vt = match self.vtable(tr, &a_conc) {
                        Ok(v) => v,
                        Err(e) => {
                            if std::env::var("FLINT_DEBUG").is_ok() {
                                eprintln!("vtable {} for {}: {}", tr, show(&self.deep(&a_conc)), e);
                            }
                            return None;
                        }
                    };
                    return Some(format!("((fl_dyn){{ (void*)({}), {} }})", dcode, vt));
                }
            }
        }
        // &S<A> -> &S<dyn Tr> (Box, Rc too): the fat pointer carries the vtable and the tail's alignment
        if let (Ty::Ref(a, _) | Ty::Boxed(a), Ty::Ref(b, _) | Ty::Boxed(b)) = (&from, &to) {
            if matches!(from, Ty::Boxed(_)) == matches!(to, Ty::Boxed(_)) && unsized_dyn(&self.deep(b)).is_some() && !unsized_app(&self.deep(a)) {
                let (mut x, mut y) = (self.resolve(a), self.resolve(b));
                let leaf = loop {
                    match (x, y) {
                        (Ty::App(m, xa), Ty::App(m2, ya)) if m == m2 => {
                            let k = unsized_tail_of(&m)?;
                            let (xk, yk) = (self.resolve(xa.get(k)?), self.resolve(ya.get(k)?));
                            if let Ty::Dyn(tr) = &yk {
                                break (xk.clone(), tr.clone());
                            }
                            for (i, (p, q)) in xa.iter().zip(&ya).enumerate() {
                                if i != k {
                                    let _ = self.unify(q, p, "unsizing");
                                }
                            }
                            x = xk;
                            y = yk;
                        }
                        _ => return None,
                    }
                };
                let (conc, tr) = leaf;
                let vt = self.vtable(&tr, &conc).ok()?;
                self.use_ty(&to);
                self.use_ty(&from);
                return Some(format!("(({}){{ (char*)({}), {}, _Alignof({}) }})", cty(&self.deep(&to)), code, vt, fty(&self.deep(&conc))));
            }
        }
        // &S<[E; N]> -> &S<[E]> (Box too): the fat pointer carries the length
        if let (Ty::Ref(a, _) | Ty::Boxed(a), Ty::Ref(b, _) | Ty::Boxed(b)) = (&from, &to) {
            if matches!(from, Ty::Boxed(_)) == matches!(to, Ty::Boxed(_)) {
                if let Some(eb) = unsized_elem(&self.deep(b)) {
                    // walk the tails of both types in step: the array length where b has the slice
                    let arr_len = |me: &Self, x: &Ty, y: &Ty| -> Option<(Ty, usize)> {
                        let (mut x, mut y) = (me.resolve(x), me.resolve(y));
                        loop {
                            match (x, y) {
                                (Ty::Array(e, n), Ty::Slice(_)) => return Some(((*e).clone(), n)),
                                (Ty::App(m, xa), Ty::App(m2, ya)) if m == m2 => {
                                    let k = unsized_tail_of(&m)?;
                                    x = me.resolve(xa.get(k)?);
                                    y = me.resolve(ya.get(k)?);
                                }
                                _ => return None,
                            }
                        }
                    };
                    if let Some((ea, n)) = arr_len(self, a, b) {
                        if self.fits(&eb, &ea) {
                            let _ = self.unify(&eb, &ea, "unsizing");
                            // the arguments other than the unsized tail are the same on both sides
                            // (`&AlignAs<[u8; N], T>` -> `&AlignAs<[u8], u32>` settles T)
                            let (mut x, mut y) = (self.resolve(a), self.resolve(b));
                            while let (Ty::App(m, xa), Ty::App(m2, ya)) = (x.clone(), y.clone()) {
                                if m != m2 { break; }
                                let Some(k) = unsized_tail_of(&m) else { break };
                                for (j, (p, q)) in xa.iter().zip(ya.iter()).enumerate() {
                                    if j != k {
                                        let _ = self.unify(p, q, "unsizing");
                                    }
                                }
                                match (xa.get(k), ya.get(k)) {
                                    (Some(p), Some(q)) => { x = self.resolve(p); y = self.resolve(q); }
                                    _ => break,
                                }
                            }
                            self.use_ty(&to);
                            let Ty::App(sn, sa) = self.deep(b) else { return None };
                            let store = format!("S_{}__{}", sn, sa.iter().map(mangle).collect::<Vec<_>>().join("_"));
                            return Some(format!("(({}){{ (struct {}*)({}), {} }})", cty(&self.deep(&to)), store, code, n));
                        }
                    }
                }
            }
        }
        // &[T] -> [T; N] where the array is wanted (a slice whose try_into target was decided later): copied,
        // length checked
        if let (Ty::Ref(a, _), Ty::Array(e2, n)) = (&from, &to) {
            if let Ty::Slice(e1) = self.resolve(a) {
                if self.fits(&e1, e2) {
                    let _ = self.unify(&e1, e2, "slice to array");
                    self.use_ty(&to);
                    return Some(format!("({{ __auto_type __s = {}; if (__s.len != {}) fl_panic(\"could not convert slice to array\"); {} __a; memcpy(__a.a, __s.p, sizeof __a.a); __a; }})", code, n, cty(&self.deep(&to))));
                }
            }
        }
        // &T / &mut T -> *const T / *mut T (same representation)
        if let (Ty::Ref(a, ma), Ty::Ptr(b, mb)) = (&from, &to) {
            if (*ma || !*mb) && self.fits(b, a) {
                let _ = self.unify(b, a, "raw pointer");
                return Some(code.to_string());
            }
            if let Some(c2) = self.coerce(code, &from, &Ty::Ref(b.clone(), *mb)) {
                return Some(c2);
            }
        }
        match (&from, &to) {
            (Ty::Str, Ty::Ref(i, _)) if matches!(self.resolve(i), Ty::Int("i8") | Ty::Int("u8")) => return Some(format!("(({})(({}).p))", cty(&to), code)),
            (Ty::Ref(..), Ty::Str) => {
                let (c, t) = self.deref_code(code, &from);
                match self.resolve(&t) {
                    Ty::String => Some(format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c)),
                    Ty::Str => Some(c), // &&str -> &str
                    _ => None,
                }
            }
            (Ty::Ref(i, m), Ty::Ref(s, m2)) => {
                if let Ty::Slice(e) = self.resolve(s) {
                    let st = Ty::Ref(Box::new(Ty::Slice(e.clone())), *m2);
                    let (c, inner) = self.deref_code(code, &from);
                    let ok_mut = *m || !m2;
                    match self.resolve(&inner) {
                        Ty::Vec(e2) if ok_mut && self.fits(&e, &e2) => {
                            self.unify(&e, &e2, "slice").ok()?;
                            self.use_ty(&st);
                            let vt = Ty::Vec(e2.clone());
                            self.use_ty(&vt);
                            return Some(format!("({{ {}* __v = &{}; ({}){{ __v->p, __v->len }}; }})", cty(&vt), c, cty(&st)));
                        }
                        Ty::Array(e2, n) if ok_mut && self.fits(&e, &e2) => {
                            self.unify(&e, &e2, "slice").ok()?;
                            self.use_ty(&st);
                            return Some(format!("(({}){{ ({}).a, {} }})", cty(&st), c, n));
                        }
                        // &&[T] -> &[T]
                        Ty::Ref(x, xm) if ok_mut && (xm || !m2) && matches!(self.resolve(&x), Ty::Slice(ref e2) if self.fits(&e, e2)) => {
                            let Ty::Slice(e2) = self.resolve(&x) else { unreachable!() };
                            self.unify(&e, &e2, "slice").ok()?;
                            return Some(c);
                        }
                        _ => {}
                    }
                }
                let (c, inner) = self.deref_code(code, &from);
                if self.fits(s, &inner) && !matches!(self.resolve(s), Ty::Slice(_)) {
                    self.unify(s, &inner, "deref").ok()?;
                    return Some(if unsized_app(&self.deep(&inner)) { c } else { format!("(&{})", c) });
                }
                // deref coercion through a user Deref impl: &W -> &W::Target (DerefMut for &mut)
                if let Ty::Named(n) | Ty::App(n, _) = self.resolve(&inner) {
                    if self.g.impls.contains(&(n.clone(), "Deref".into())) {
                        let meth = if *m2 && self.resolve_method(&self.resolve(&inner), "deref_mut").ok()?.is_some() { "deref_mut" } else { "deref" };
                        let (name, gargs) = self.resolve_method(&self.resolve(&inner), meth).ok()??;
                        let (dc, dt) = self.call_with_codes(&name, gargs, (if unsized_app(&self.deep(&inner)) { c.clone() } else { format!("(&{})", c) }, Ty::Ref(Box::new(self.resolve(&inner)), *m2), false), vec![]).ok()?;
                        if let Ty::Ref(di, _) = self.resolve(&dt) {
                            if self.fits(s, &di) {
                                self.unify(s, &di, "deref").ok()?;
                                return Some(dc);
                            }
                            return self.coerce(&dc, &Ty::Ref(di, *m2), &to);
                        }
                    }
                }
                let _ = i;
                None
            }
            _ => None,
        }
    }

    // code of type `got` used where a `want` value is needed: a diverging (`!`) expression gets a dummy value after it
    pub fn never_as(&self, c: &str, got: &Ty, want: &Ty) -> String {
        let w = self.deep(want);
        if self.resolve(got) == Ty::Never && !matches!(w, Ty::Never | Ty::Unit) && !has_var(&w) {
            format!("({{ {}; __builtin_unreachable(); *({}*)0; }})", c, cty(&w))
        } else {
            c.to_string()
        }
    }

    // [T; N] (or Box<[T; N]>) into a fresh Vec<T> buffer: the representation of Box<[T]>
    pub fn array_to_vec(&mut self, c: &str, from: &Ty, want: &Ty) -> R<Option<String>> {
        let Ty::Vec(e) = self.resolve(want) else { return Ok(None) };
        let (c, from) = match self.resolve(from) {
            Ty::Boxed(i) => (format!("(*{})", c), self.resolve(&i)),
            t => (c.to_string(), t),
        };
        let Ty::Array(e2, n) = from else { return Ok(None) };
        if !self.fits(&e, &e2) {
            return Ok(None);
        }
        self.unify(&e, &e2, "value")?;
        let vt = Ty::Vec(e.clone());
        let at = Ty::Array(e2.clone(), n);
        self.use_ty(&vt);
        self.use_ty(&at);
        Ok(Some(format!("({{ {0} __a = {1}; {2} __d; __d.len = __d.cap = {3}; __d.p = malloc(sizeof(__a.a) ? sizeof(__a.a) : 1); memcpy(__d.p, __a.a, sizeof(__a.a)); __d; }})", cty(&at), c, cty(&vt), n)))
    }

    pub fn expr_coerce(&mut self, e: &Expr, want: &Ty) -> R<(String, Ty)> {
        // an iterator chain where an iterator object is wanted (`Box<dyn Iterator<Item = usize>>`): materialised,
        // its item type the wanted one
        if let Ty::App(wn, wa) = self.resolve(want) {
            if wn == "FlIter" && crate::ext::is_chain(e) {
                self.iter_hint = Some(wa[0].clone());
                let r = self.materialize(e);
                self.iter_hint = None;
                let (c, t) = r?;
                if let Ty::App(tn, ta) = self.resolve(&t) {
                    if tn == "FlIter" {
                        self.unify(&wa[0], &ta[0], "iterator item")?;
                        return Ok((c, t));
                    }
                }
            }
        }
        let (c, t) = self.expr(e, Some(want))?;
        // &closure where &dyn Fn is expected
        if let (Ty::Ref(inner, _), Ty::FnBox(..)) = (self.resolve(&t), self.resolve(want)) {
            if let Ty::Closure(id) = self.resolve(&inner) {
                if id < GLOBAL_CLOSURE {
                    let w = self.resolve(want);
                    return Ok((self.closure_value(id, &w)?, w));
                }
            }
        }
        if let (Ty::Closure(id), Ty::FnPtr(..) | Ty::FnBox(..)) = (self.resolve(&t), self.resolve(want)) {
            if id < GLOBAL_CLOSURE {
                let w = self.resolve(want);
                return Ok((self.closure_value(id, &w)?, w));
            }
        }
        if let (Ty::FnPtr(ps, r, _), Ty::FnBox(qs, q, _)) = (self.resolve(&t), self.resolve(want)) {
            self.unify(&Ty::FnPtr(ps.clone(), r.clone(), 0), &Ty::FnPtr(qs.clone(), q.clone(), 0), "function value")?;
            let w = self.resolve(want);
            return Ok((self.fnptr_box(&c, &Ty::FnPtr(ps, r, 0), &w)?, w));
        }
        // a closure a generic function received, boxed as a closure value
        if let (Ty::Closure(id), Ty::FnBox(..)) = (self.resolve(&t), self.resolve(want)) {
            if id >= GLOBAL_CLOSURE {
                let w = self.resolve(want);
                return Ok((self.global_closure_box(id - GLOBAL_CLOSURE, &c, &w)?, w));
            }
        }
        // &fn_item where &dyn Fn is expected: the function value itself
        if let (Ty::Ref(inner, _), Ty::FnBox(qs, q, _)) = (self.resolve(&t), self.resolve(want)) {
            if let Ty::FnPtr(ps, r, _) = self.resolve(&inner) {
                self.unify(&Ty::FnPtr(ps.clone(), r.clone(), 0), &Ty::FnPtr(qs.clone(), q.clone(), 0), "function value")?;
                let w = self.resolve(want);
                return Ok((self.fnptr_box(&format!("(*{})", c), &Ty::FnPtr(ps, r, 0), &w)?, w));
            }
        }
        // &closure / &mut closure passed for a generic parameter: export it, pass a pointer to its environment pointer
        if let (Ty::Ref(inner, m), Ty::Var(_) | Ty::Ref(..)) = (self.resolve(&t), self.resolve(want)) {
            if let Ty::Closure(id) = self.resolve(&inner) {
                let generic = match self.resolve(want) {
                    Ty::Var(_) => true,
                    Ty::Ref(w, _) => matches!(self.resolve(&w), Ty::Var(_)),
                    _ => false,
                };
                if id < GLOBAL_CLOSURE && generic {
                    let (code, gt) = self.export_closure(id)?;
                    let rt = Ty::Ref(Box::new(gt.clone()), m);
                    self.unify(want, &rt, "closure argument")?;
                    return Ok((format!("(&(({}[1]){{ {} }})[0])", cty(&gt), code), rt));
                }
            }
        }
        if let (Ty::Closure(id), Ty::Var(_)) = (self.resolve(&t), self.resolve(want)) {
            if id < GLOBAL_CLOSURE {
                let (code, gt) = self.export_closure(id)?;
                self.unify(want, &gt, "closure argument")?;
                return Ok((code, gt));
            }
        }
        // a diverging expression where a value is expected: give C a value of that type after it
        if self.resolve(&t) == Ty::Never {
            let w = self.deep(want);
            if !matches!(w, Ty::Never | Ty::Unit) && !has_var(&w) {
                // an open literal type in what is wanted (`(&str, {integer})`) stays open: the diverging value keeps
                // type `!` and joins the other branches as such
                if self.deep_open_with(want, true) != w {
                    return Ok((c, t));
                }
                return Ok((self.never_as(&c, &t, &w), w));
            }
        }
        if self.fits(want, &t) {
            self.unify(want, &t, "value")?;
            let t = match (self.resolve(want), self.resolve(&t)) {
                (Ty::FnPtr(_, _, whr), Ty::FnPtr(ps, r, thr)) if (thr == 0 && whr != 0) || (thr >= crate::syntax::FN_ITEM_BIT && whr < crate::syntax::FN_ITEM_BIT) => Ty::FnPtr(ps, r, whr),
                (Ty::FnBox(_, _, whr), Ty::FnBox(ps, r, 0)) if whr != 0 => Ty::FnBox(ps, r, whr),
                _ => t,
            };
            return Ok((c, t));
        }
        if let Some(c2) = self.coerce(&c, &t, want) {
            return Ok((c2, want.clone()));
        }
        if let (Ty::Boxed(_), Ty::Vec(_)) = (self.resolve(&t), self.resolve(want)) {
            if let Some(c2) = self.array_to_vec(&c, &t, want)? {
                return Ok((c2, want.clone()));
            }
        }
        self.unify(want, &t, "value")?;
        let t = match (self.resolve(want), self.resolve(&t)) {
            (Ty::FnPtr(_, _, whr), Ty::FnPtr(ps, r, thr)) if (thr == 0 && whr != 0) || (thr >= crate::syntax::FN_ITEM_BIT && whr < crate::syntax::FN_ITEM_BIT) => Ty::FnPtr(ps, r, whr),
            (Ty::FnBox(_, _, whr), Ty::FnBox(ps, r, 0)) if whr != 0 => Ty::FnBox(ps, r, whr),
            _ => t,
        };
        Ok((c, t))
    }

    pub fn deref_code(&self, code: &str, t: &Ty) -> (String, Ty) {
        let mut c = code.to_string();
        let mut t = self.resolve(t);
        loop {
            match t {
                // an unsized struct's reference is its fat pointer, the same representation as the value
                Ty::Ref(ref i, _) | Ty::Boxed(ref i) | Ty::Rc(ref i) if unsized_app(&self.deep(i)) => {
                    t = self.resolve(i);
                }
                Ty::Ref(ref i, _) if !matches!(**i, Ty::Slice(_) | Ty::Formatter | Ty::Dyn(_)) => {
                    c = format!("(*{})", c);
                    t = self.resolve(i);
                }
                Ty::Rc(ref i) if matches!(**i, Ty::Slice(_)) => {
                    t = Ty::Ref(i.clone(), false);
                }
                Ty::Boxed(ref i) | Ty::Rc(ref i) if !matches!(**i, Ty::Dyn(_)) => {
                    c = format!("(*{})", c);
                    t = self.resolve(i);
                }
                _ => return (c, t),
            }
        }
    }

    pub fn stmt(&mut self, s: &Stmt) -> R<String> {
        // the statement's temporaries (receivers of method calls, borrowed operands) live until it ends
        let outer = (self.defer_temps.replace(vec![]), std::mem::replace(&mut self.defer_refs, matches!(s, Stmt::Expr(_))));
        // a `let` extends the temporaries its initializer borrows in place (`S { r: &f() }`, a block's `&f()` tail)
        let outer_ext = std::mem::replace(&mut self.ext_temps, if matches!(s, Stmt::Let(..)) { Some((self.scopes.len() - 1, vec![])) } else { None });
        if std::env::var_os("FLINT_DEBUG_STMT").is_some() {
            CUR_STMT.with(|c| *c.borrow_mut() = format!("{:?}", s).chars().take(300).collect());
        }
        let r = self.stmt_outer(s);
        let deferred = std::mem::replace(&mut self.defer_temps, outer.0).unwrap_or_default();
        self.defer_refs = outer.1;
        let ext = std::mem::replace(&mut self.ext_temps, outer_ext).map(|x| x.1).unwrap_or_default();
        // FLINT_DEBUG_STMT: name the innermost statement an error comes from (for working on flint itself)
        let r = match r {
            Err(e) if !e.contains(" [in stmt ") && std::env::var_os("FLINT_DEBUG_STMT").is_some() => Err(format!("{} [in stmt {}]", e, format!("{:?}", s).chars().take(400).collect::<String>())),
            r => r,
        };
        let code = r?;
        let code = if ext.is_empty() { code } else { format!("{} {}", ext.join(" "), code) };
        if deferred.is_empty() {
            return Ok(code);
        }
        let decls: String = deferred.iter().map(|d| format!("{} ", d.0)).collect();
        let drops: String = deferred.iter().rev().map(|d| d.1.clone()).collect();
        Ok(format!("{}{} {}", decls, code, drops))
    }

    fn stmt_outer(&mut self, s: &Stmt) -> R<String> {
        let before = self.pending_unlocks.len();
        let clears_before = self.pending_clears.len();
        let code = self.stmt_inner(s)?;
        let code = if self.pending_clears.len() > clears_before {
            let cl: Vec<String> = self.pending_clears.drain(clears_before..).collect();
            format!("{} {}", cl.join(" "), code)
        } else {
            code
        };
        if self.pending_unlocks.len() == before {
            return Ok(code);
        }
        let new: Vec<String> = self.pending_unlocks.drain(before..).collect();
        if let Stmt::Let(Pat::Bind(n), _, _) = s {
            // the guard lives on only when the bound value may borrow from it (the guard itself, a reference
            // into the data); an owned result (`let n = m.lock().unwrap().len();`) ends the guard with the statement
            if let Some((t, c)) = self.lookup(n).filter(|(t, _)| may_borrow(&self.deep(t))) {
                let _ = t;
                let d = self.scopes.len();
                self.scope_unlocks.entry(d).or_default().extend(new.into_iter().map(|u| (c.clone(), u)));
                return Ok(code);
            }
        }
        Ok(format!("{} {}", code, new.join(" ")))
    }

    // unlock code for guards held in scopes at depth >= d (newest first), removing them
    pub fn take_unlocks(&mut self, d: usize) -> String {
        let mut depths: Vec<usize> = self.scope_unlocks.keys().copied().filter(|k| *k >= d).collect();
        depths.sort();
        let mut s = String::new();
        for k in depths.into_iter().rev() {
            for (_, u) in self.scope_unlocks.remove(&k).unwrap_or_default().into_iter().rev() {
                s.push_str(&u);
                s.push(' ');
            }
        }
        s
    }

    // unlock code for every guard currently held (used before `return`), without removing them
    pub fn all_unlocks(&self) -> String {
        let mut depths: Vec<&usize> = self.scope_unlocks.keys().collect();
        depths.sort();
        let mut s = String::new();
        for k in depths.into_iter().rev() {
            for (_, u) in self.scope_unlocks[k].iter().rev() {
                s.push_str(u);
                s.push(' ');
            }
        }
        s
    }

    fn stmt_inner(&mut self, s: &Stmt) -> R<String> {
        match s {
            Stmt::Let(p, t, init) => {
                let t = t.as_ref().map(|t| self.src_ty(t));
                let Some(e) = init else {
                    let Pat::Bind(n) = p else {
                        // `let (a, b);` / `let (x, Ok(y) | Err(y), z);`: declare each binding left-to-right with drop flags
                        let mut out = String::new();
                        let mut work = vec![(p.clone(), t.clone().unwrap_or_else(|| self.new_var()))];
                        while let Some((q, qt)) = work.pop() {
                            match q {
                                Pat::Wild | Pat::Lit(_) | Pat::Range(..) | Pat::Rest(None) => {}
                                Pat::Bind(n) | Pat::RefBind(n, _) | Pat::Rest(Some(n)) => {
                                    self.use_ty(&qt);
                                    let cn = self.fresh(&n);
                                    self.scopes.last_mut().unwrap().push((n, qt.clone(), cn.clone()));
                                    self.flags.insert(cn.clone());
                                    out.push_str(&format!("{} {}; uint8_t df_{} = 0; ", cty(&qt), cn, cn));
                                }
                                Pat::At(n, inner) => {
                                    work.push((*inner, qt.clone()));
                                    work.push((Pat::Bind(n), qt));
                                }
                                Pat::Ref(inner) => work.push((*inner, self.new_var())),
                                Pat::Or(ps) if !ps.is_empty() => {
                                    // primary (first) alternative determines the bindings' declaration and drop order
                                    work.push((ps.into_iter().next().unwrap(), qt));
                                }
                                Pat::Tuple(qs) => {
                                    let ts: Vec<Ty> = match self.resolve(&qt) {
                                        Ty::Tuple(ts) if ts.len() == qs.len() => ts,
                                        _ => {
                                            let ts: Vec<Ty> = qs.iter().map(|_| self.new_var()).collect();
                                            let _ = self.unify(&qt, &Ty::Tuple(ts.clone()), "let");
                                            ts
                                        }
                                    };
                                    work.extend(qs.into_iter().zip(ts).rev());
                                }
                                Pat::Slice(qs) => {
                                    let pairs: Vec<(Pat, Ty)> = qs.into_iter().map(|q| (q, self.new_var())).collect();
                                    work.extend(pairs.into_iter().rev());
                                }
                                Pat::Variant(_, qs) => {
                                    let pairs: Vec<(Pat, Ty)> = qs.into_iter().map(|q| (q, self.new_var())).collect();
                                    work.extend(pairs.into_iter().rev());
                                }
                                Pat::Struct(_, fs, _) => {
                                    let pairs: Vec<(Pat, Ty)> = fs.into_iter().map(|(_, q)| (q, self.new_var())).collect();
                                    work.extend(pairs.into_iter().rev());
                                }
                                _ => return Err("`let` without a value needs a plain name".into()),
                            }
                        }
                        return Ok(out);
                    };
                    let t = t.unwrap_or_else(|| self.new_var());
                    self.use_ty(&t);
                    let cn = self.fresh(n);
                    self.scopes.last_mut().unwrap().push((n.clone(), t.clone(), cn.clone()));
                    // not yet initialised: its drop flag starts clear, assignment sets it
                    self.flags.insert(cn.clone());
                    return Ok(format!("{} {}; uint8_t df_{} = 0;", cty(&t), cn, cn));
                };
                // cloning a `move` closure copies the state it owns
                if let (Expr::MCall(r, m, _, a), Pat::Bind(n)) = (e, p) {
                    if let (Expr::Var(x), true) = (&**r, m == "clone" && a.is_empty()) {
                        if let Some((Ty::Closure(id), _)) = self.lookup(x) {
                            if let Some(caps) = self.closure_scope(id) {
                                let entry = self.closures[id].clone();
                                self.closures.push(entry);
                                let nid = self.closures.len() - 1;
                                let nm = self.closure_name(id);
                                self.closure_names.insert(nid, nm);
                                let mut line = String::new();
                                let mut ncaps = Vec::new();
                                for (cn, ct, cc) in caps {
                                    let fresh = self.fresh(&format!("mv_{}", cn));
                                    let rt = self.resolve(&ct);
                                    let val = self.clone_code(&cc, &rt)?;
                                    line.push_str(&format!("{} {} = {}; ", cty(&rt), fresh, val));
                                    ncaps.push((cn, ct, fresh));
                                }
                                self.move_caps.insert(nid, ncaps);
                                self.scopes.last_mut().unwrap().push((n.clone(), Ty::Closure(nid), "0".into()));
                                return Ok(line);
                            }
                        }
                    }
                }
                // `let x = &temp...;`: the borrowed temporary lives (and drops) with the enclosing block
                // (`&temp as &Unsized` too: the cast is applied to the hoisted temporary's reference)
                let mut casts: Vec<Ty> = Vec::new();
                let mut core = e;
                while let Expr::Cast(b, ct) = core {
                    casts.push(ct.clone());
                    core = &**b;
                }
                if let Expr::Ref(..) = core {
                    let mut path: Vec<Expr> = Vec::new();
                    let mut cur = core.clone();
                    loop {
                        match cur {
                            Expr::Ref(_, ref b) | Expr::Field(ref b, _) => {
                                let nb = (**b).clone();
                                path.push(cur.clone());
                                cur = nb;
                            }
                            // `&[a, b][..]`: the array literal is the borrowed temporary
                            Expr::Index(ref b, ref ix) if matches!(**b, Expr::Array(_)) && matches!(**ix, Expr::Range(..) | Expr::Int(_)) => {
                                let nb = (**b).clone();
                                path.push(cur.clone());
                                cur = nb;
                            }
                            _ => break,
                        }
                    }
                    if !path.is_empty() {
                        // what the annotation says the borrowed temporary is (an array where a slice is declared)
                        let hint = match (path.len() + casts.len(), t.as_ref().map(|t| self.resolve(t))) {
                            (1, Some(Ty::Ref(i, _))) => match (self.resolve(&i), &cur) {
                                (Ty::Slice(el), Expr::Array(xs)) => Some(Ty::Array(el, xs.len())),
                                (Ty::Slice(_) | Ty::Dyn(_) | Ty::Str, _) => None,
                                (it, _) if !unsized_app(&self.deep(&it)) && !has_var(&self.deep(&it)) => Some(it),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some((decl, var)) = self.hoist_temp_as(&cur, hint.as_ref())? {
                            let mut rebuilt = var;
                            for outer in path.into_iter().rev() {
                                rebuilt = match outer {
                                    Expr::Ref(m, _) => Expr::Ref(m, Box::new(rebuilt)),
                                    Expr::Field(_, f) => Expr::Field(Box::new(rebuilt), f),
                                    Expr::Index(_, ix) => Expr::Index(Box::new(rebuilt), ix),
                                    _ => unreachable!(),
                                };
                            }
                            for ct in casts.into_iter().rev() {
                                rebuilt = Expr::Cast(Box::new(rebuilt), ct);
                            }
                            let rest = self.stmt_inner(&Stmt::Let(p.clone(), t.clone(), Some(rebuilt)))?;
                            return Ok(format!("{}{}", decl, rest));
                        }
                    }
                }
                if let (Expr::Closure(ps, body), Pat::Bind(n)) = (e, p) {
                    self.closures.push((ps.clone(), (**body).clone()));
                    let id = self.closures.len() - 1;
                    self.name_new_closure(id);
                    let line = self.move_captures(id)?;
                    self.scopes.last_mut().unwrap().push((n.clone(), Ty::Closure(id), "0".into()));
                    return Ok(line);
                }
                let hint = if t.is_none() { self.pat_type_hint(p) } else { None };
                let holes = t.as_ref().map_or(false, |t| has_var(&self.deep_open(t)));
                self.rc_fresh = false;
                // a `ref mut` binding borrows the place mutably (a user Deref goes through deref_mut)
                self.want_mut = pat_has_ref_mut(p) && matches!(e, Expr::Deref(_));
                let r = match &t {
                    Some(t) => self.expr_coerce(e, t),
                    None if hint.is_some() => self.expr(e, hint.as_ref()),
                    None => self.expr(e, None),
                };
                self.want_mut = false;
                let (c, ty) = r?;
                let rc_made = std::mem::take(&mut self.rc_fresh) && Self::rc_producer(e);
                // a partial annotation (`HashMap<_, _>`): the value's type fills in its holes, and names the variable
                if let Some(t0) = &t {
                    if self.fits(t0, &ty) {
                        let _ = self.unify(t0, &ty, "value");
                    }
                }
                let annotated = t.is_some();
                let ty = if holes && self.fits(t.as_ref().unwrap(), &ty) { ty } else { t.unwrap_or(ty) };
                let rty = self.resolve(&ty);
                if rty == Ty::Never && !annotated {
                    // `let c = panic!();`: c is never read at run time; its type is whatever its uses want
                    if let Pat::Bind(n) = p {
                        let v = self.new_var();
                        let code = format!("(*({}*)0)", cty(&v));
                        self.scopes.last_mut().unwrap().push((n.clone(), v, code));
                    }
                    return Ok(format!("{};", c));
                }
                if rty == Ty::Unit || rty == Ty::Never {
                    if let Pat::Bind(n) = p {
                        self.scopes.last_mut().unwrap().push((n.clone(), Ty::Unit, "0".into()));
                    }
                    return Ok(format!("{};", c));
                }
                if matches!(rty, Ty::Closure(id) if id < GLOBAL_CLOSURE) {
                    if let Pat::Bind(n) = p {
                        self.scopes.last_mut().unwrap().push((n.clone(), rty, "0".into()));
                    }
                    return Ok(String::new());
                }
                self.use_ty(&ty);
                if let Pat::Wild = p {
                    // `let _ = place;` neither moves nor drops the place
                    if matches!(e, Expr::Var(n) if self.lookup(n).is_some()) {
                        return Ok(format!("(void)({});", c));
                    }
                    return self.drop_temp(e, c, &ty);
                }
                if let Pat::Bind(_) = p {
                    self.consume(e, &ty);
                }
                if let Pat::Bind(n) = p {
                    let cn = self.fresh(n);
                    let mut line = if self.promote && !matches!(self.resolve(&ty), Ty::Unit | Ty::Never | Ty::Var(_)) { format!("static {0} {1}; {1} = {2};", self.cty_late(&ty), cn, c) } else { format!("{} {} = {};", self.cty_late(&ty), cn, c) };
                    let dt = self.deep(&ty);
                    if !has_var(&dt) && needs_drop_glue(self.g, &dt, 0) {
                        // a drop flag: the value is dropped at scope end only if no path moved it
                        line.push_str(&format!(" uint8_t df_{} = 1;", cn));
                        self.flags.insert(cn.clone());
                    }
                    if self.pending_free.take().as_deref() == Some(n.as_str()) {
                        self.freeable.insert(cn.clone());
                    }
                    let _ = rc_made;
                    self.decl_depth.insert(cn.clone(), self.loop_depth);
                    self.scopes.last_mut().unwrap().push((n.clone(), ty, cn));
                    return Ok(line);
                }
                if matches!(p, Pat::Wild) && !is_lvalue(e) {
                    // `let _ = value;`: nothing binds the value, it is dropped right away
                    let tmp = self.fresh("let");
                    let drops = self.drop_calls(&[("_".to_string(), ty.clone(), tmp.clone())])?;
                    return Ok(format!("{{ {} {} = {}; {} }}", cty(&ty), tmp, c, drops));
                }
                let tmp0 = self.fresh("let");
                let addr = pat_has_ref(p) && is_addressable(e);
                let tmp = if addr { format!("(*{})", tmp0) } else { tmp0.clone() };
                let (_, binds) = self.pat_test(p, &tmp, &ty, false, true)?;
                // a local with a drop flag: the flag records which parts this pattern moved out
                let mut flag_line = self.ensure_flag(e);
                let flagged = match e {
                    Expr::Var(n) => self.lookup(n).map_or(false, |(_, c)| self.flags.contains(&c)),
                    _ => false,
                };
                if flagged {
                    let own = self.pat_owns(e, &ty, &tmp, &[p])?;
                    if let PatOwn::Flag(..) = own {
                        flag_line.push_str(&self.pat_arm3(&own, &tmp, &ty, &binds)?.0);
                    }
                }
                // a destructuring `let` moves what it binds by value out of a local: those parts no longer drop there
                if matches!(e, Expr::Var(_)) && !pat_has_ref(p) && !flagged {
                    let binds_any = |q: &Pat| !matches!(q, Pat::Wild | Pat::Rest(None));
                    match (p, self.resolve(&ty)) {
                        (Pat::Tuple(ps), Ty::Tuple(ts)) if ps.len() == ts.len() => {
                            for (k, (q, qt)) in ps.iter().zip(ts.iter()).enumerate() {
                                if binds_any(q) {
                                    self.consume(&Expr::Field(Box::new(e.clone()), k.to_string()), qt);
                                }
                            }
                        }
                        (Pat::Struct(_, fs, _), _) => {
                            let ftys = struct_fields(self.g, &self.resolve(&ty)).map(|x| x.0).unwrap_or_default();
                            for (f, q) in fs {
                                if let (true, Some((_, ft))) = (binds_any(q), ftys.iter().find(|x| &x.0 == f)) {
                                    self.consume(&Expr::Field(Box::new(e.clone()), f.clone()), &ft.clone());
                                }
                            }
                        }
                        (Pat::Variant(_, ps), rt) if struct_fields(self.g, &rt).map_or(false, |x| x.1 && x.0.len() == ps.len()) => {
                            // a tuple struct: each part bound by value moves (Copy parts are copied)
                            let ftys = struct_fields(self.g, &rt).unwrap().0;
                            for (q, (f, ft)) in ps.iter().zip(ftys) {
                                if binds_any(q) {
                                    self.consume(&Expr::Field(Box::new(e.clone()), f), &ft);
                                }
                            }
                        }
                        (Pat::Slice(ps), Ty::Array(el, _)) if ps.iter().all(|q| binds_any(q)) && !self.is_copy(&el) => self.consume(e, &ty),
                        _ => {}
                    }
                }
                // the pattern may have settled the type (`let [a, b] = arr` fixes an inferred length)
                let ct = cty(&self.norm_ty(&ty));
                // in a const initializer, or a constant bound by `ref`: the value the pattern borrows from outlives the block
                let keep = !addr && (self.promote || ((pat_has_ref(p) || format!("{:?}", p).contains("Rest(Some(\"&")) && self.const_aggregate(e) && !needs_drop_glue(self.g, &self.deep(&ty), 0)));
                let mut line = if addr { format!("{}* {} = &({});", ct, tmp0, c) } else if keep { format!("static {0} {1}; {1} = {2};", ct, tmp0, c) } else { format!("{} {} = {};", ct, tmp0, c) };
                line.push_str(&format!(" {}", flag_line));
                let moves = self.pat_moves(&binds);
                if !addr && pat_has_ref(p) && matches!(e, Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..) | Expr::Tuple(_) | Expr::StructLit(..) | Expr::Array(_)) {
                    // `ref` bindings keep the temporary alive to the end of the scope: there the parts not moved out drop
                    let flag = self.pat_remainder("__let", &tmp0, &ty, &binds)?;
                    line.push_str(&format!(" {}", flag));
                }
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    line.push_str(&format!(" {};", vdecl(&self.resolve(&bt), &cn, &code)));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                // destructuring a temporary: the parts the pattern does not bind (`_`, `..`) drop at the end of the `let`
                if !is_lvalue(e) && !addr && !pat_has_ref(p) && !has_var(&self.deep(&ty)) && needs_drop_glue(self.g, &self.deep(&ty), 0) {
                    if moves.iter().all(|x| place_within(x, &tmp0)) {
                        if let Some(rest) = self.drop_glue_skipping(&tmp0, &ty, &moves)? {
                            line.push_str(&format!(" {}", rest));
                        }
                    }
                }
                Ok(line)
            }
            Stmt::Expr(e) => {
                let (c, t) = self.expr(e, None)?;
                Ok(self.drop_temp(e, c, &t)?)
            }
            Stmt::LetElse(p, t, e, els) => {
                let t = t.as_ref().map(|t| self.src_ty(t));
                let (c, ty) = match &t {
                    Some(t) => self.expr_coerce(e, t)?,
                    None => self.expr(e, None)?,
                };
                self.use_ty(&ty);
                let tmp0 = self.fresh("le");
                // `ref` bindings borrow the matched place itself
                let alias = is_addressable(e) && pat_has_ref(p) && !matches!(self.resolve(&ty), Ty::Never | Ty::Unit | Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) && !unsized_app(&self.deep(&ty));
                let tmp = if alias { format!("(*{})", tmp0) } else { tmp0.clone() };
                let own = if pat_has_ref(p) { PatOwn::No } else { self.pat_owns(e, &ty, &tmp, &[p])? };
                let (conds, binds) = self.pat_test(p, &tmp, &ty, false, false)?;
                // no match: a temporary is dropped whole before the else block runs
                let miss = if matches!(own, PatOwn::Temp) { self.drop_glue(&tmp, &ty)? } else { String::new() };
                // the else block diverges: what it moves stays in place for the code after the `let`
                let moved_before = self.moved.clone();
                let (ec, et) = self.block(els, None)?;
                self.moved = moved_before;
                if self.resolve(&et) != Ty::Never {
                    return Err("the `else` of a let-else must diverge (return, break, continue or panic)".into());
                }
                let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
                let decl = if alias { format!("{}* {} = &({});", cty(&self.resolve(&ty)), tmp0, c) } else { format!("{} {} = {};", cty(&ty), tmp0, c) };
                let mut line = format!("{} if (!({})) {{ {}{}; }}", decl, cond, miss, ec);
                // the bindings live on in this scope; what the pattern left in a temporary drops as the `let` ends
                let (enter, _, rest) = self.pat_arm3(&own, &tmp, &ty, &binds)?;
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    line.push_str(&format!(" {};", vdecl(&self.resolve(&bt), &cn, &code)));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                line.push_str(&format!(" {}{}", enter, rest));
                Ok(line)
            }
        }
    }

    // what `code` (a value of type `t`) still owns once the places in `skip` were moved out of it: its drop glue
    // without those parts. None when a moved place cannot be told apart (the caller then leaves the rest alone).
    pub fn drop_glue_skipping(&mut self, code: &str, t: &Ty, skip: &[String]) -> R<Option<String>> {
        if skip.iter().any(|s| s == code) {
            return Ok(Some(String::new()));
        }
        let inside = |s: &String| s != code && place_within(s, code);
        if !skip.iter().any(inside) {
            return Ok(Some(self.drop_glue(code, t)?));
        }
        let otc = cty(&self.deep_open_with(t, true));
        let t = self.deep(t);
        let mut s = String::new();
        match &t {
            Ty::Tuple(ts) => {
                for (k, x) in ts.iter().enumerate() {
                    match self.drop_glue_skipping(&format!("{}.m_{}", code, k), x, skip)? {
                        Some(c) => s.push_str(&c),
                        None => return Ok(None),
                    }
                }
            }
            Ty::Opt(i) => match self.drop_glue_skipping(&opt_val(&otc, code), i, skip)? {
                Some(c) if c.is_empty() => {}
                Some(c) => s = format!("if ({}) {{ {}}} ", opt_is(&otc, code), c),
                None => return Ok(None),
            },
            Ty::Res(a, b) => {
                let x = self.drop_glue_skipping(&format!("{}.u.ok", code), a, skip)?;
                let y = self.drop_glue_skipping(&format!("{}.u.err", code), b, skip)?;
                match (x, y) {
                    (Some(x), Some(y)) => s = format!("if ({}.tag) {{ {}}} else {{ {}}} ", code, y, x),
                    _ => return Ok(None),
                }
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some(vs) = enum_variants(self.g, &t) {
                    // the variant the moved places sit in keeps its other fields; any other variant is whole
                    let mut chain = String::new();
                    for (k, (vn, fs, _)) in vs.iter().enumerate() {
                        let vplace = format!("{}.u.v_{}", code, vn);
                        if !skip.iter().any(|x| place_within(x, &vplace)) {
                            continue;
                        }
                        let mut inner = String::new();
                        for (f, ft) in fs {
                            match self.drop_glue_skipping(&format!("{}.u.v_{}.m_{}", code, vn, f), ft, skip)? {
                                Some(c) => inner.push_str(&c),
                                None => return Ok(None),
                            }
                        }
                        chain.push_str(&format!("if ({}.tag == {}) {{ {}}} else ", code, k, inner));
                    }
                    if chain.is_empty() {
                        return Ok(None);
                    }
                    s = format!("{}{{ {}}} ", chain, self.drop_glue(code, &t)?);
                } else if let Some((fs, _)) = struct_fields(self.g, &t) {
                    let packed = matches!(&t, Ty::Named(n) | Ty::App(n, _) if reprs_of(n).iter().any(|r| r.starts_with("packed")));
                    for (f, ft) in fs {
                        let fc = format!("{}.m_{}", code, f);
                        if packed {
                            // a packed field may be misaligned: move it to an aligned temporary before dropping
                            let tmp = self.fresh("pf");
                            let sub_skip: Vec<String> = skip.iter().map(|x| place_retarget(x, &fc, &tmp)).collect();
                            match self.drop_glue_skipping(&tmp, &ft, &sub_skip)? {
                                Some(c) if c.is_empty() => {}
                                Some(c) => s.push_str(&format!("{{ {} {} = {}; {}}} ", cty(&ft), tmp, fc, c)),
                                None => return Ok(None),
                            }
                            continue;
                        }
                        match self.drop_glue_skipping(&fc, &ft, skip)? {
                            Some(c) => s.push_str(&c),
                            None => return Ok(None),
                        }
                    }
                } else {
                    return Ok(None);
                }
            }
            Ty::Array(e, n) if *n <= 64 => {
                for k in 0..*n {
                    match self.drop_glue_skipping(&format!("{}.a[{}]", code, k), e, skip)? {
                        Some(c) => s.push_str(&c),
                        None => return Ok(None),
                    }
                }
            }
            _ => return Ok(None),
        }
        Ok(Some(s))
    }

    // the places a pattern's bindings move out of the matched value (bindings by value of types with destructors)
    pub fn pat_moves(&self, binds: &[(String, Ty, String)]) -> Vec<String> {
        binds.iter().filter(|(_, t, c)| {
            let d = self.deep(t);
            !matches!(d, Ty::Ref(..) | Ty::Ptr(..)) && !c.starts_with("(&") && !has_var(&d) && needs_drop_glue(self.g, &d, 0)
        }).map(|(_, _, c)| c.clone()).collect()
    }

    // does a pattern-matching construct own its scrutinee `scrut` (held in `m`)? A temporary is owned outright
    // (Temp). A local is partly moved when a pattern binds some of it by value: with a drop flag the flag records
    // at run time which pattern took its parts (Flag), so the rest still drops where the local's scope ends;
    // without one the whole value moves into the construct (Temp again).
    pub fn pat_owns(&mut self, scrut: &Expr, st: &Ty, m: &str, pats: &[&Pat]) -> R<PatOwn> {
        let dst = self.deep(st);
        if matches!(dst, Ty::Ref(..) | Ty::Ptr(..) | Ty::Unit | Ty::Never) || has_var(&dst) || !needs_drop_glue(self.g, &dst, 0) {
            return Ok(PatOwn::No);
        }
        if !is_lvalue(scrut) {
            // a field of a temporary, a parenthesised place: not a value this construct made
            let made = matches!(scrut, Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..) | Expr::Tuple(_) | Expr::StructLit(..) | Expr::Array(_) | Expr::Block(_) | Expr::If(..) | Expr::IfLet(..) | Expr::Match(..));
            return Ok(if made { PatOwn::Temp } else { PatOwn::No });
        }
        let mut root = scrut;
        while let Expr::Field(b, _) = root {
            root = b;
        }
        let Expr::Var(n) = root else { return Ok(PatOwn::No) };
        let Some((vt, c)) = self.lookup(n) else { return Ok(PatOwn::No) };
        if matches!(self.raw(&vt), Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_) | Ty::Ptr(..)) || matches!(self.resolve(&vt), Ty::Ref(..) | Ty::Boxed(_) | Ty::Ptr(..)) {
            return Ok(PatOwn::No);
        }
        if self.moved.contains_key(&c) || self.moved_fields.contains_key(&c) {
            return Ok(PatOwn::No);
        }
        let flagged = matches!(scrut, Expr::Var(_)) && self.flags.contains(&c);
        // a move inside a loop of a variable from outside it is only known at run time
        if !flagged && self.decl_depth.get(&c).copied().unwrap_or(0) < self.loop_depth {
            return Ok(PatOwn::No);
        }
        let mut any = false;
        for p in pats {
            let saved = self.n;
            let moves = match self.pat_test(p, m, st, false, false) {
                Ok((_, binds)) => self.pat_moves(&binds),
                Err(_) => vec![],
            };
            self.n = saved;
            if !moves.is_empty() {
                // every moved place must be one drop_glue_skipping can leave out
                if moves.iter().any(|x| !place_within(x, m)) {
                    return Ok(PatOwn::No);
                }
                any = true;
            }
        }
        if !any {
            return Ok(PatOwn::No);
        }
        if flagged {
            return Ok(PatOwn::Flag(c, m.to_string()));
        }
        self.consume(scrut, st);
        Ok(PatOwn::Temp)
    }

    // a pattern of an owning construct was taken (its bindings exist, its guard passed): the code to run before
    // its body and the code that ends its scope (the bindings drop newest first, then what the pattern did not
    // move out of a temporary scrutinee)
    pub fn pat_arm(&mut self, own: &PatOwn, m: &str, st: &Ty, binds: &[(String, Ty, String)]) -> R<(String, String)> {
        let (enter, scope, rest) = self.pat_arm3(own, m, st, binds)?;
        Ok((enter, scope + &rest))
    }

    // the same, with the scope's drops and the scrutinee's remainder apart
    pub fn pat_arm3(&mut self, own: &PatOwn, m: &str, st: &Ty, binds: &[(String, Ty, String)]) -> R<(String, String, String)> {
        match own {
            PatOwn::No => Ok((String::new(), String::new(), String::new())),
            PatOwn::Temp => {
                let scope = self.scopes.last().cloned().unwrap_or_default();
                let s = self.drop_calls(&scope)?;
                let mut left = String::new();
                let moves = self.pat_moves(binds);
                if moves.iter().all(|x| place_within(x, m)) {
                    if let Some(rest) = self.drop_glue_skipping(m, st, &moves)? {
                        left = rest;
                    }
                }
                Ok((String::new(), s, left))
            }
            PatOwn::Flag(c, m) => {
                let moves = self.pat_moves(binds);
                if moves.is_empty() {
                    return Ok((String::new(), String::new(), String::new()));
                }
                // what stays in the local, addressed through the local itself: it drops where the local's scope ends
                let in_local: Vec<String> = moves.iter().map(|x| place_retarget(x, m, c)).collect();
                let rest = self.drop_glue_skipping(c, st, &in_local)?.unwrap_or_default();
                let k = if rest.is_empty() {
                    0
                } else {
                    let v = self.partials.entry(c.clone()).or_default();
                    match v.iter().position(|x| *x == rest) {
                        Some(k) => k + 2,
                        None => {
                            v.push(rest);
                            v.len() + 1
                        }
                    }
                };
                if k > 250 {
                    return Err("too many patterns move parts out of one variable".into());
                }
                let scope = self.scopes.last().cloned().unwrap_or_default();
                Ok((format!("df_{} = {}; ", c, k), self.drop_calls(&scope)?, String::new()))
            }
        }
    }

    // the condition of an `if` / `while`: its temporaries end once it is known
    pub fn condition(&mut self, c: &Expr) -> R<(String, Ty)> {
        let outer = (self.defer_temps.replace(vec![]), std::mem::replace(&mut self.defer_refs, true));
        let r = self.expr(c, Some(&Ty::Bool));
        let deferred = std::mem::replace(&mut self.defer_temps, outer.0).unwrap_or_default();
        self.defer_refs = outer.1;
        let (cc, ct) = r?;
        if deferred.is_empty() || self.resolve(&ct) != Ty::Bool {
            return Ok((cc, ct));
        }
        let decls: String = deferred.iter().map(|d| format!("{} ", d.0)).collect();
        let drops: String = deferred.iter().rev().map(|d| d.1.clone()).collect();
        Ok((format!("({{ {}bool __cv = {}; {}__cv; }})", decls, cc, drops), ct))
    }

    // evaluate the scrutinee of a match / if let / while let: its temporaries live until the construct ends.
    // Returns the value, its type, the temporaries' declarations and their drops (newest first).
    pub fn scrutinee(&mut self, scrut: &Expr) -> R<(String, Ty, String, String)> {
        let outer = (self.defer_temps.replace(vec![]), std::mem::replace(&mut self.defer_refs, true));
        let r = self.expr(scrut, None);
        let deferred = std::mem::replace(&mut self.defer_temps, outer.0).unwrap_or_default();
        self.defer_refs = outer.1;
        let (c, t) = r?;
        let decls: String = deferred.iter().map(|d| format!("{} ", d.0)).collect();
        let drops: String = deferred.iter().rev().map(|d| d.1.clone()).collect();
        Ok((c, t, decls, drops))
    }

    // a value destructured where it stays alive (a parameter, a temporary with `ref` bindings into it): the parts
    // the pattern did not move still drop when the scope ends. Enters the value into the scope (before the
    // bindings, so it ends after them) and returns the declaration of the flag that says so.
    pub fn pat_remainder(&mut self, name: &str, c: &str, t: &Ty, binds: &[(String, Ty, String)]) -> R<String> {
        let d = self.deep(t);
        if has_var(&d) || matches!(d, Ty::Ref(..) | Ty::Ptr(..) | Ty::Unit | Ty::Never) || !needs_drop_glue(self.g, &d, 0) {
            return Ok(String::new());
        }
        let moves = self.pat_moves(binds);
        if !moves.iter().all(|x| place_within(x, c)) {
            return Ok(String::new());
        }
        let rest = self.drop_glue_skipping(c, t, &moves)?.unwrap_or_default();
        if rest.is_empty() {
            return Ok(String::new());
        }
        self.flags.insert(c.to_string());
        self.partials.insert(c.to_string(), vec![rest]);
        self.scopes.last_mut().unwrap().push((name.to_string(), t.clone(), c.to_string()));
        Ok(format!("uint8_t df_{} = 2; ", c))
    }

    // give a local of the innermost scope a drop flag if it has none (a parameter, a pattern binding), so a
    // later pattern can move parts out of it; returns the flag's declaration
    pub fn ensure_flag(&mut self, e: &Expr) -> String {
        let Expr::Var(n) = e else { return String::new() };
        let Some((vt, c)) = self.lookup(n) else { return String::new() };
        let d = self.deep(&vt);
        if self.flags.contains(&c) || self.moved.contains_key(&c) || self.moved_fields.contains_key(&c) || has_var(&d) || !needs_drop_glue(self.g, &d, 0) {
            return String::new();
        }
        if matches!(self.raw(&vt), Ty::Ref(..) | Ty::Boxed(_) | Ty::Rc(_) | Ty::Ptr(..)) || !c.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_') {
            return String::new();
        }
        if !self.scopes.last().map_or(false, |sc| sc.iter().any(|x| x.2 == c)) || self.decl_depth.get(&c).copied().unwrap_or(self.loop_depth) != self.loop_depth {
            return String::new();
        }
        self.flags.insert(c.clone());
        format!("uint8_t df_{} = 1; ", c)
    }

    // a flagged local's destructor: whole while the flag is 1, the remaining parts after a pattern moved some out
    pub fn flag_drop(&self, c: &str, glue: &str) -> String {
        let mut s = String::new();
        if !glue.is_empty() {
            s.push_str(&format!("if (df_{} == 1) {{ {}}} ", c, glue));
        }
        for (k, rest) in self.partials.get(c).map(|v| v.as_slice()).unwrap_or(&[]).iter().enumerate() {
            s.push_str(&format!("{}if (df_{} == {}) {{ {}}} ", if s.is_empty() { "" } else { "else " }, c, k + 2, rest));
        }
        s
    }

    // `drop` calls for this scope's variables whose types implement Drop and that were not moved, newest first
    pub fn drop_calls(&mut self, scope: &[(String, Ty, String)]) -> R<String> {
        let mut s = String::new();
        for (_, t, c) in scope.iter().rev() {
            if self.rc_owned.contains(c) {
                s.push_str(&self.rc_drop_code(c, t)?);
                continue;
            }
            if let Some(paths) = self.moved_fields.get(c).cloned() {
                if !self.moved.contains_key(c) {
                    let glue = self.drop_glue_except(c, t, &paths)?;
                    s.push_str(&if self.flags.contains(c) && !glue.is_empty() { format!("if (df_{}) {{ {}}} ", c, glue) } else { glue });
                }
                continue;
            }
            if self.flags.contains(c) {
                let glue = self.drop_glue(c, t)?;
                s.push_str(&self.flag_drop(c, &glue));
                continue;
            }
            if self.moved.contains_key(c) {
                continue;
            }
            let free = if self.freeable.contains(c) { self.free_code(c, t)? } else { String::new() };
            s.push_str(&self.drop_glue(c, t)?);
            s.push_str(&free);
        }
        Ok(s)
    }

    // destructors of the live variables in scopes from `depth` up, newest first (break / continue / return)
    pub fn exit_drops(&mut self, depth: usize) -> R<String> {
        let mut s = String::new();
        // (a cleanup one past the innermost scope: values of the expression being built, which end first)
        for d in (depth..=self.scopes.len()).rev() {
            let scope = self.scopes.get(d).cloned().unwrap_or_default();
            for (_, t, c) in scope.iter().rev() {
                if self.rc_owned.contains(c) {
                    s.push_str(&self.rc_drop_code(c, t)?);
                } else if let Some(paths) = self.moved_fields.get(c).cloned() {
                    if !self.moved.contains_key(c) {
                        s.push_str(&self.drop_glue_except(c, t, &paths)?);
                    }
                } else if self.flags.contains(c) {
                    let glue = self.drop_glue(c, t)?;
                    s.push_str(&self.flag_drop(c, &glue));
                } else if !self.moved.contains_key(c) && c != "0" {
                    s.push_str(&self.drop_glue(c, t)?);
                }
            }
            // then what the construct owning this scope ends with (the rest of its scrutinee, its temporaries)
            for (cd, code) in self.cleanups.iter().rev() {
                if *cd == d {
                    s.push_str(code);
                }
            }
        }
        Ok(s)
    }

    // a `move` closure bound by `let` gets its own copies of the variables it captures, made here; its body sees
    // them (see closure_scope) in place of the originals
    pub fn move_captures(&mut self, id: usize) -> R<String> {
        let (ps, body) = self.closures[id].clone();
        if !is_move_body(&body) {
            return Ok(String::new());
        }
        let mut names = Vec::new();
        crate::ext::free_vars(&body, &mut names);
        let bound: Vec<String> = ps.iter().flat_map(|(p, _)| crate::ext::pat_names(p)).collect();
        let mut line = String::new();
        let mut caps = Vec::new();
        for n in names {
            if bound.contains(&n) || caps.iter().any(|(c, _, _): &(String, Ty, String)| *c == n) {
                continue;
            }
            if let Some((t, code)) = self.lookup(&n) {
                let rt = self.resolve(&t);
                if matches!(rt, Ty::Unit | Ty::Never | Ty::Closure(_)) || code == "0" {
                    continue;
                }
                let cn = self.fresh(&format!("mv_{}", n));
                self.use_ty(&rt);
                line.push_str(&format!("{} {} = {}; ", cty(&rt), cn, code));
                let var = Expr::Var(n.clone());
                self.consume(&var, &rt);
                caps.push((n, t, cn));
            }
        }
        self.move_caps.insert(id, caps);
        Ok(line)
    }

    // the scope a closure body is expanded in: its own copies of moved-in captures, if it has any
    pub fn closure_scope(&self, id: usize) -> Option<Vec<(String, Ty, String)>> {
        self.move_caps.get(&id).cloned()
    }

    // an rvalue with a destructor that a borrow keeps alive: evaluated into a variable of the current scope (so it
    // drops with the scope); returns the declaration and an expression naming it
    pub fn hoist_temp(&mut self, e: &Expr) -> R<Option<(String, Expr)>> {
        self.hoist_temp_as(e, None)
    }

    // `hint`: the type the context expects of the temporary (`let r: &[&dyn Tr] = &[&a, &b];` makes a [&dyn Tr; 2])
    pub fn hoist_temp_as(&mut self, e: &Expr, hint: Option<&Ty>) -> R<Option<(String, Expr)>> {
        if !matches!(e, Expr::StructLit(..) | Expr::Call(..) | Expr::MCall(..) | Expr::Tuple(_) | Expr::Array(_) | Expr::VecLit(_)) {
            return Ok(None);
        }
        let (pu, moved, nclos) = (self.pending_unlocks.len(), self.moved.clone(), self.closures.len());
        let (c, t) = self.expr(e, hint)?;
        let dt = self.deep(&t);
        if has_var(&dt) || !needs_drop_glue(self.g, &dt, 0) {
            // no destructor: the caller evaluates it as usual, so undo what this evaluation recorded
            self.pending_unlocks.truncate(pu);
            self.moved = moved;
            self.closures.truncate(nclos);
            return Ok(None);
        }
        self.n += 1;
        let name = format!("__tmp{}", self.n);
        let cn = self.fresh("ltmp");
        self.use_ty(&dt);
        self.scopes.last_mut().unwrap().push((name.clone(), dt.clone(), cn.clone()));
        Ok(Some((format!("{} {} = {}; ", cty(&dt), cn, c), Expr::Var(name))))
    }

    // a field of an unsized struct (slice or trait-object tail), read through its fat pointer
    pub fn unsized_field(&mut self, c: &str, t: &Ty, f: &str) -> R<Option<(String, Ty)>> {
                // a field of a struct with a trait-object tail
                if unsized_dyn(&self.deep(&t)).is_some() {
                    let dt = self.deep(&t);
                    let store = unsized_store(&dt);
                    let fs = struct_fields(self.g, &dt).map(|f| f.0).unwrap_or_default();
                    let k = fs.iter().position(|(n, _)| n == f).ok_or_else(|| format!("no field {} on {}", f, show(&dt)))?;
                    let ft = fs[k].1.clone();
                    if k + 1 < fs.len() {
                        return Ok(Some((format!("((struct {}*)({}).p)->m_{}", store, c, f), ft)));
                    }
                    // the tail starts at the end of the prefix, rounded up to its alignment
                    let tmp = self.fresh("dt");
                    let al = match &ft {
                        Ty::App(..) => format!("({0}.al > _Alignof(struct {1}) ? {0}.al : _Alignof(struct {1}))", tmp, unsized_store(&ft)),
                        _ => format!("{}.al", tmp),
                    };
                    // #[repr(packed(n))] caps the alignment the tail is placed at
                    let al = match unsized_pack(&dt) {
                        Some(k) => format!("FL_MINU({}, {}ULL)", al, k),
                        None => al,
                    };
                    let at = format!("{0}.p + ((__builtin_offsetof(struct {1}, _end) + {2} - 1) / {2} * {2})", tmp, store, al);
                    self.use_ty(&ft);
                    return Ok(Some((match &ft {
                        Ty::Dyn(_) => format!("({{ __auto_type {} = {}; (fl_dyn){{ (void*)({}), {}.vt }}; }})", tmp, c, at, tmp),
                        _ => format!("({{ __auto_type {} = {}; ({}){{ {}, {}.vt, {}.al }}; }})", tmp, c, cty(&ft), at, tmp, tmp),
                    }, ft)));
                }
                // a field of an unsized struct, through its fat pointer
                if let Some(e) = unsized_elem(&self.deep(&t)) {
                    let dt = self.deep(&t);
                    let fs = struct_fields(self.g, &dt).map(|f| f.0).unwrap_or_default();
                    let k = fs.iter().position(|(n, _)| n == f).ok_or_else(|| format!("no field {} on {}", f, show(&dt)))?;
                    let ft = fs[k].1.clone();
                    if k + 1 < fs.len() {
                        return Ok(Some((format!("({}).p->m_{}", c, f), ft)));
                    }
                    self.use_ty(&ft);
                    if let Ty::Slice(_) = ft {
                        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(e))), true);
                        self.use_ty(&st);
                        return Ok(Some((format!("(({}){{ ({}).p->m_{}, ({}).len }})", cty(&st), c, f, c), ft)));
                    }
                    return Ok(Some((format!("(({}){{ (void*)&({}).p->m_{}, ({}).len }})", cty(&ft), c, f, c), ft)));
                }
        Ok(None)
    }

    // a statement's value that nothing keeps: a temporary (not a place) whose type has drop glue is dropped now
    pub fn drop_temp(&mut self, e: &Expr, c: String, t: &Ty) -> R<String> {
        let temp = match e {
            Expr::StructLit(..) | Expr::Call(..) | Expr::MCall(..) | Expr::Tuple(_) | Expr::Array(_) | Expr::VecLit(_) => true,
            // `{ x };`: the block's value is a temporary too
            Expr::Block(b) if b.tail.is_some() => true,
            Expr::Var(n) => match self.lookup(n) {
                None => true,
                // `x;` moves x into a temporary that dies at once
                Some((vt, _)) if !self.is_copy(&vt) => {
                    self.consume(e, &vt);
                    true
                }
                Some(_) => false,
            },
            Expr::Deref(inner) => match &**inner {
                // `*x;` on a `Box<T>` moves `T` out of the box into a temporary that dies at once
                Expr::Var(n) if matches!(self.lookup(n).map(|(vt, _)| self.resolve(&vt)), Some(Ty::Boxed(_))) && !self.is_copy(t) => {
                    if let Some((_, cn)) = self.lookup(n) {
                        self.moved_fields.entry(cn).or_default().push(vec!["*".into()]);
                    }
                    true
                }
                _ => false,
            },
            _ => false,
        };
        let rt = self.resolve(t);
        if temp && !matches!(rt, Ty::Unit | Ty::Never) && !has_var(&self.deep(&rt)) && needs_drop_glue(self.g, &self.deep(&rt), 0) {
            let v = self.fresh("tmp");
            let glue = self.drop_glue(&v, &rt)?;
            return Ok(format!("{{ {} {} = {}; {}}}", cty(&rt), v, c, glue));
        }
        Ok(format!("{};", c))
    }

    // where a trait object's vtable keeps the concrete type's drop glue: after the methods and supertrait vtables
    // drop an unsized struct through its fat pointer: its Drop impl, then its fields (the tail through the vtable
    // or element by element)
    pub fn unsized_drop(&mut self, c: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        let mut s = String::new();
        if let Ty::App(n, _) = &t {
            if self.g.impls.contains(&(n.clone(), "Drop".into())) {
                if let Some((name, gargs)) = self.resolve_method(&t, "drop")? {
                    let cname = self.request(&name, &gargs);
                    s.push_str(&format!("{}({}); ", cname, c));
                }
            }
        }
        let fs = struct_fields(self.g, &t).map(|f| f.0).unwrap_or_default();
        for (k, (f, ft)) in fs.iter().enumerate() {
            let Some((fc, _)) = self.unsized_field(c, &t, f)? else { continue };
            if k + 1 < fs.len() {
                let tmp = self.fresh("uf");
                let g = self.drop_glue(&format!("(*{})", tmp), ft)?;
                if !g.is_empty() {
                    s.push_str(&format!("{{ __auto_type {} = &({}); {}}} ", tmp, fc, g));
                }
                continue;
            }
            match self.resolve(ft) {
                Ty::Dyn(tr) => {
                    let k = self.dyn_drop_index(&tr);
                    s.push_str(&format!("{{ fl_dyn __ud = {}; void (*__df)(void*) = (void (*)(void*))__ud.vt[{}]; if (__df) __df(__ud.d); }} ", fc, k));
                }
                Ty::Slice(e) => {
                    let k = self.fresh("uk");
                    let g = self.drop_glue(&format!("__us.p[{}]", k), &e)?;
                    if !g.is_empty() {
                        s.push_str(&format!("{{ __auto_type __us = {}; for (uint64_t {k} = 0; {k} < __us.len; {k}++) {{ {g}}} }} ", fc));
                    }
                }
                inner if unsized_app(&inner) => s.push_str(&self.unsized_drop(&fc, &inner)?),
                _ => {}
            }
        }
        Ok(s)
    }

    pub fn dyn_drop_index(&self, tr: &str) -> usize {
        match self.sigs_of(tr) {
            Some(sigs) => sigs.len() + self.supers_of(tr).len(),
            None => 1, // Debug / Display / Any / Send / Sync: one entry before it
        }
    }

    // drop glue for a value some of whose fields were moved out: the remaining fields drop, in order
    pub fn drop_glue_except(&mut self, c: &str, t: &Ty, moved: &[Vec<String>]) -> R<String> {
        if moved.iter().any(|p| p.is_empty()) {
            return Ok(String::new());
        }
        let t = self.deep(t);
        let fields: Vec<(String, Ty)> = match &t {
            Ty::Tuple(ts) => ts.iter().enumerate().map(|(k, x)| (k.to_string(), x.clone())).collect(),
            _ => match struct_fields(self.g, &t) {
                Some((fs, _)) => fs,
                None => return self.drop_glue(c, &t),
            },
        };
        let mut s = String::new();
        let packed = matches!(&t, Ty::Named(n) | Ty::App(n, _) if reprs_of(n).iter().any(|r| r.starts_with("packed")));
        for (f, ft) in fields {
            let sub: Vec<Vec<String>> = moved.iter().filter(|p| p[0] == f).map(|p| p[1..].to_vec()).collect();
            let fc = format!("({}).m_{}", c, f);
            if packed {
                // a packed field may be misaligned: what is left of it is moved to an aligned temporary and dropped there
                let tmp = self.fresh("pf");
                let glue = if sub.is_empty() { self.drop_glue(&tmp, &ft)? } else { self.drop_glue_except(&tmp, &ft, &sub)? };
                if !glue.is_empty() {
                    s.push_str(&format!("{{ {} {} = {}; {}}} ", cty(&ft), tmp, fc, glue));
                }
                continue;
            }
            if sub.is_empty() {
                s.push_str(&self.drop_glue(&fc, &ft)?);
            } else {
                s.push_str(&self.drop_glue_except(&fc, &ft, &sub)?);
            }
        }
        Ok(s)
    }

    // run the destructors a value owns (its own Drop impl, then its fields', elements', payloads'); `c` is an lvalue
    pub fn drop_glue(&mut self, c: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        if has_var(&t) || !needs_drop_glue(self.g, &t, 0) {
            return Ok(String::new());
        }
        Ok(match &t {
            Ty::Named(_) | Ty::App(..) => {
                let h = self.helper("dropg", &t)?;
                format!("{}(&{}); ", h, c)
            }
            Ty::Vec(e) => {
                let k = self.fresh("dk");
                let inner = self.drop_glue(&format!("({}).p[{}]", c, k), e)?;
                format!("for (uint64_t {k} = 0; {k} < ({c}).len; {k}++) {{ {inner}}} ")
            }
            Ty::Array(e, n) => {
                let k = self.fresh("dk");
                let inner = self.drop_glue(&format!("({}).a[{}]", c, k), e)?;
                format!("for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ {inner}}} ")
            }
            Ty::Boxed(i) if unsized_app(i) => self.unsized_drop(c, i)?,
            Ty::Boxed(i) if matches!(**i, Ty::Dyn(_)) => {
                let Ty::Dyn(tr) = &**i else { unreachable!() };
                let k = self.dyn_drop_index(tr);
                format!("{{ fl_dyn __dg = {}; void (*__df)(void*) = (void (*)(void*))__dg.vt[{}]; if (__df) __df(__dg.d); }} ", c, k)
            }
            Ty::Boxed(i) => self.drop_glue(&format!("(*{})", c), i)?,
            Ty::Rc(_) => self.rc_drop_code(c, &t)?,
            Ty::Weak(_) => format!("fl_weak_dec({}); ", self.rc_box_ptr(c, &t)),
            Ty::Opt(i) => format!("if ({}) {{ {}}} ", opt_is(&cty(&t), c), self.drop_glue(&opt_val(&cty(&t), c), i)?),
            Ty::Res(a, b) => {
                let x = self.drop_glue(&format!("({}).u.ok", c), a)?;
                let y = self.drop_glue(&format!("({}).u.err", c), b)?;
                format!("if (({}).tag) {{ {}}} else {{ {}}} ", c, y, x)
            }
            Ty::Tuple(ts) => {
                let mut s = String::new();
                for (k, x) in ts.iter().enumerate() {
                    s.push_str(&self.drop_glue(&format!("({}).m_{}", c, k), x)?);
                }
                s
            }
            Ty::Map(_, v, _) => {
                let k = self.fresh("dk");
                let inner = self.drop_glue(&format!("({}).v[{}]", c, k), v)?;
                format!("for (uint64_t {k} = 0; {k} < ({c}).len; {k}++) {{ {inner}}} ")
            }
            _ => String::new(),
        })
    }

    // body of a drop-glue helper: the type's Drop::drop, then its fields in declaration order
    pub fn drop_fields(&mut self, v: &str, t: &Ty) -> R<String> {
        let mut s = String::new();
        if let Ty::Named(n) | Ty::App(n, _) = t {
            if self.g.impls.contains(&(n.clone(), "Drop".into())) {
                if let Some((name, gargs)) = self.resolve_method(t, "drop")? {
                    let cname = self.request(&name, &gargs);
                    s.push_str(&format!("{}({}); ", cname, v));
                }
            }
        }
        let c = format!("(*{})", v);
        if let Some((fs, _)) = struct_fields(self.g, t) {
            let packed = matches!(t, Ty::Named(n) | Ty::App(n, _) if reprs_of(n).iter().any(|r| r.starts_with("packed")));
            for (f, ft) in &fs {
                if packed {
                    // a packed field may be misaligned: it is moved to an aligned temporary and dropped there
                    let tmp = self.fresh("pf");
                    let glue = self.drop_glue(&tmp, ft)?;
                    if !glue.is_empty() {
                        s.push_str(&format!("{{ {} {} = {}.m_{}; {}}} ", cty(ft), tmp, c, f, glue));
                    }
                    continue;
                }
                s.push_str(&self.drop_glue(&format!("{}.m_{}", c, f), ft)?);
            }
        } else if let Some(vs) = enum_variants(self.g, t) {
            for (k, (vn, fs, _)) in vs.iter().enumerate() {
                let mut inner = String::new();
                for (f, ft) in fs {
                    inner.push_str(&self.drop_glue(&format!("{}.u.v_{}.m_{}", c, vn, f), ft)?);
                }
                if !inner.is_empty() {
                    s.push_str(&format!("if ({}.tag == {}) {{ {}}} ", c, k, inner));
                }
            }
        }
        Ok(s)
    }

    // release what a value owns (String / Vec / Box / maps, recursively); Rc and references own nothing
    pub fn free_code(&mut self, c: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        if !needs_deep_clone(self.g, &t, 0) || has_var(&t) {
            return Ok(String::new());
        }
        Ok(match &t {
            Ty::String => format!("if (({0}).cap) free(({0}).p); ", c),
            Ty::Vec(e) => {
                let k = self.fresh("fk");
                let inner = self.free_code(&format!("({}).p[{}]", c, k), e)?;
                let lp = if inner.is_empty() { String::new() } else { format!("for (uint64_t {k} = 0; {k} < ({c}).len; {k}++) {{ {inner}}} ") };
                format!("{}free(({}).p); ", lp, c)
            }
            Ty::Boxed(i) if unsized_app(i) => format!("free(({}).p); ", c),
            Ty::Boxed(i) if !matches!(**i, Ty::Dyn(_)) => {
                let inner = self.free_code(&format!("(*{})", c), i)?;
                format!("{}free({}); ", inner, c)
            }
            Ty::Map(k, _, _) | Ty::Set(k, _) => {
                let kk = self.free_code(&format!("({}).k[__fj]", c), k)?;
                let vv = if let Ty::Map(_, v, _) = &t { self.free_code(&format!("({}).v[__fj]", c), v)? } else { String::new() };

                let lp = if kk.is_empty() && vv.is_empty() { String::new() } else { format!("for (uint64_t __fj = 0; __fj < ({c}).len; __fj++) {{ {kk}{vv}}} ") };
                format!("{}free(({c}).k); free(({c}).v); free(({c}).ix); ", lp)
            }
            Ty::Tuple(ts) => {
                let mut s = String::new();
                for (k, x) in ts.iter().enumerate() {
                    s.push_str(&self.free_code(&format!("({}).m_{}", c, k), x)?);
                }
                s
            }
            Ty::Opt(i) => {
                let inner = self.free_code(&opt_val(&cty(&t), c), i)?;
                format!("if ({}) {{ {}}} ", opt_is(&cty(&t), c), inner)
            }
            Ty::Named(_) | Ty::App(..) => {
                let h = self.helper("free", &t)?;
                format!("{}(&{}); ", h, c)
            }
            _ => String::new(),
        })
    }

    pub fn free_fields(&mut self, c: &str, t: &Ty) -> R<String> {
        let mut s = String::new();
        if let Some((fs, _)) = struct_fields(self.g, t) {
            for (f, ft) in &fs {
                s.push_str(&self.free_code(&format!("{}.m_{}", c, f), ft)?);
            }
        } else if let Some(vs) = enum_variants(self.g, t) {
            for (k, (vn, fs, _)) in vs.iter().enumerate() {
                let mut inner = String::new();
                for (f, ft) in fs {
                    inner.push_str(&self.free_code(&format!("{}.u.v_{}.m_{}", c, vn, f), ft)?);
                }
                if !inner.is_empty() {
                    s.push_str(&format!("if ({}.tag == {}) {{ {}}} ", c, k, inner));
                }
            }
        }
        Ok(s)
    }

    pub fn block(&mut self, b: &Block, expect: Option<&Ty>) -> R<(String, Ty)> {
        check_borrows(b)?;
        self.scopes.push(vec![]);
        let mut s = String::from("({ ");
        let mut diverges = false;
        for (si, st) in b.stmts.iter().enumerate() {
            if let Stmt::Let(Pat::Bind(n), _, Some(_)) = st {
                let later_ok = !b.stmts[si + 1..].iter().any(|x| stmt_escapes(x, n)) && !b.tail.as_deref().map_or(false, |t| escapes(t, n, true));
                self.pending_free = if later_ok { Some(n.clone()) } else { None };
            }
            if let Stmt::Expr(Expr::Return(_) | Expr::Break(..) | Expr::Continue(_)) = st {
                diverges = true;
            }
            // a nested block (a macro's expansion) that unconditionally breaks / returns
            fn jumps(b: &Block) -> bool {
                b.stmts.iter().any(|s| match s {
                    Stmt::Expr(Expr::Return(_) | Expr::Break(..) | Expr::Continue(_)) => true,
                    Stmt::Expr(Expr::Block(ib)) => jumps(ib),
                    _ => false,
                }) || matches!(b.tail.as_deref(), Some(Expr::Return(_) | Expr::Break(..) | Expr::Continue(_)))
            }
            if let Stmt::Expr(Expr::Block(ib)) = st {
                if jumps(ib) {
                    diverges = true;
                }
            }
            if let Stmt::Expr(Expr::Macro(m, _)) = st {
                if matches!(m.as_str(), "panic" | "unreachable" | "todo" | "unimplemented") {
                    diverges = true;
                }
            }
            if let Stmt::Expr(Expr::Loop(None, lb)) = st {
                if !crate::ext::loop_breaks(lb) {
                    diverges = true;
                }
            }
            // a call to a function that never returns (`fn my_err(..) -> !`)
            if let Stmt::Expr(Expr::Call(n, _, _)) = st {
                if self.lookup(n).is_none() && self.g.funcs.get(&self.norm(n)).map_or(false, |f| f.ret == Ty::Never) {
                    diverges = true;
                }
            }
            s.push_str(&self.stmt(st)?);
            s.push(' ');
        }
        let ty = match &b.tail {
            Some(t) => {
                let before = self.pending_unlocks.len();
                let clears_before = self.pending_clears.len();
                let outer_defer = self.defer_temps.take();
                if plain_chain(t) {
                    self.defer_temps = Some(vec![]);
                }
                let r = self.expr(t, expect);
                let deferred = std::mem::replace(&mut self.defer_temps, outer_defer).unwrap_or_default();
                let (c, ty) = r?;
                for (d, _) in &deferred {
                    s.push_str(d);
                    s.push(' ');
                }
                self.consume(t, &ty);
                if self.pending_clears.len() > clears_before {
                    let cl: Vec<String> = self.pending_clears.drain(clears_before..).collect();
                    s.push_str(&cl.join(" "));
                    s.push(' ');
                }
                let scope = self.scopes.last().cloned().unwrap_or_default();
                let mut drops = self.drop_calls(&scope)?;
                let temps: Vec<String> = self.pending_unlocks.drain(before..).collect();
                drops.push_str(&temps.join(" "));
                for (_, glue) in deferred.iter().rev() {
                    drops.push_str(glue);
                }
                drops.push_str(&self.take_unlocks(self.scopes.len()));
                if drops.is_empty() || matches!(self.resolve(&ty), Ty::Never) {
                    s.push_str(&c);
                    s.push_str("; ");
                } else if matches!(self.resolve(&ty), Ty::Unit) {
                    s.push_str(&format!("{}; {}", c, drops));
                } else {
                    let tmp = self.fresh("bv");
                    s.push_str(&format!("{} {} = {}; {}{}; ", cty(&ty), tmp, c, drops, tmp));
                }
                ty
            }
            None if diverges => Ty::Never,
            None => {
                let scope = self.scopes.last().cloned().unwrap_or_default();
                s.push_str(&self.drop_calls(&scope)?);
                s.push_str(&self.take_unlocks(self.scopes.len()));
                Ty::Unit
            }
        };
        s.push_str("})");
        self.scopes.pop();
        Ok((s, ty))
    }

    pub fn int_lit(&self, s: &str, expect: Option<&Ty>) -> R<(String, Ty)> {
        // a negative const-generic value (`R<-23, 23>`) arrives as `-23`
        if let Some(rest) = s.strip_prefix('-') {
            let (c, t) = self.int_lit(rest, expect)?;
            return Ok((format!("(-{})", c), t));
        }
        const SUF: &[&str] = &["usize", "isize", "i128", "u128", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];
        let hex = s.starts_with("0x");
        let suf = SUF.iter().find(|x| s.ends_with(**x) && s.len() > x.len()); let _ = hex;
        let (digits, ty) = match suf {
            Some(x) => (&s[..s.len() - x.len()], Ty::Int(x)),
            None => (
                s,
                match expect.map(|t| self.resolve(t)) {
                    Some(t @ Ty::Int(_)) => t,
                    Some(Ty::Float(f)) => return Ok((format!("((double){}.0)", s), Ty::Float(f))),
                    _ => self.new_flex(),
                },
            ),
        };
        let v: u128 = if let Some(h) = digits.strip_prefix("0x") {
            u128::from_str_radix(h, 16)
        } else if let Some(b) = digits.strip_prefix("0b") {
            u128::from_str_radix(b, 2)
        } else if let Some(o) = digits.strip_prefix("0o") {
            u128::from_str_radix(o, 8)
        } else {
            digits.parse()
        }
        .map_err(|_| format!("bad integer literal {}", s))?;
        if v > u64::MAX as u128 {
            return Ok((format!("(({0})(((fl_u128){1}ULL << 64) | (fl_u128){2}ULL))", cty(&ty), (v >> 64) as u64, v as u64), ty));
        }
        Ok((format!("(({}){}ULL)", cty(&ty), v), ty))
    }

    pub fn expr(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        // temporaries are kept for the enclosing statement by code that runs at most once in it (each has a
        // flag saying it was made): a loop or closure body, a block and the branches of a conditional end their own
        if self.defer_temps.is_some() && matches!(e, Expr::If(..) | Expr::IfLet(..) | Expr::Match(..) | Expr::While(..) | Expr::WhileLet(..) | Expr::For(..) | Expr::Loop(..) | Expr::Closure(..) | Expr::Block(_)) {
            let saved = (self.defer_temps.take(), std::mem::replace(&mut self.defer_refs, false));
            let r = self.expr(e, expect);
            self.defer_temps = saved.0;
            self.defer_refs = saved.1;
            return r;
        }
        // the arguments of a call are not extended by a `let`: temporaries borrowed there end with the statement
        if self.defer_temps.is_some() && !self.defer_refs && match e {
            Expr::Call(n, _, _) => !n.rsplit("::").next().unwrap_or("").starts_with(|c: char| c.is_uppercase()),
            Expr::MCall(..) => true,
            _ => false,
        } {
            self.defer_refs = true;
            let r = self.expr(e, expect);
            self.defer_refs = false;
            return r;
        }
        let r = self.expr_inner(e, expect)?;
        let t = r.1.clone();
        self.use_ty(&t);
        Ok(r)
    }

    fn expr_inner(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        Ok(match e {
            Expr::Int(s) => self.int_lit(s, expect)?,
            Expr::Float(s) => {
                let f32_ = s.ends_with("f32") || matches!(expect.map(|t| self.resolve(t)), Some(Ty::Float("f32")));
                let f64_ = s.ends_with("f64") || matches!(expect.map(|t| self.resolve(t)), Some(Ty::Float("f64")));
                let d = s.trim_end_matches("f64").trim_end_matches("f32");
                let d = if d.contains('.') || d.contains('e') || d.contains('E') { d.to_string() } else { format!("{}.0", d) };
                if f32_ {
                    (format!("{}f", d), Ty::Float("f32"))
                } else if f64_ {
                    (d, Ty::Float("f64"))
                } else {
                    // an unsuffixed float literal: f64 unless something later pins it to f32
                    let Ty::Int(id) = self.new_flex() else { unreachable!() };
                    let t = Ty::Float(id);
                    (format!("(({})({}))", cty(&t), d), t)
                }
            }
            Expr::Bool(b) => ((if *b { "true" } else { "false" }).into(), Ty::Bool),
            Expr::Char(c) => (format!("((uint32_t){})", c), Ty::Char),
            Expr::Str(s) => (fl_str_lit(s), Ty::Str),
            Expr::Var(n) => self.var(n, expect)?,
            Expr::Bin(op, l, r) => self.binop(op, l, r, expect)?,
            Expr::Un(op, x) => {
                let (c, t) = self.expr(x, expect)?;
                let (c, t) = self.deref_code(&c, &t);
                let uop = if *op == "-" { "neg" } else { "!" };
                if let Some(r) = self.user_op(uop, &c, &t, "", &Ty::Unit)? {
                    return Ok(r);
                }
                match (*op, &t) {
                    ("-", t2) if t2.is_num() => {
                        if t2.is_int() {
                            (format!("(({0})(-({0}){1}))", cty(&t), c), t)
                        } else {
                            (format!("(-{})", c), t)
                        }
                    }
                    ("!", Ty::Bool) => (format!("(!{})", c), t),
                    ("!", t2) if t2.is_int() => (format!("(({})(~{}))", cty(&t), c), t),
                    _ => return Err(format!("bad operand for unary {}: {}", op, show(&self.deep(&t)))),
                }
            }
            Expr::Call(name, targs, args) => self.call(name, targs, args, expect)?,
            Expr::CallE(f, args) => {
                let (c, t) = self.expr(f, None)?;
                if let Ty::Closure(id) = self.resolve(&t) {
                    let mut vals = Vec::new();
                    for a in args {
                        let v = self.expr(a, None)?;
                        self.consume(a, &v.1);
                        vals.push(v);
                    }
                    // a direct call moves its arguments in: the parameters end with the body
                    self.closure_args_owned = true;
                    if id >= GLOBAL_CLOSURE {
                        return self.apply_global(id - GLOBAL_CLOSURE, &c, vals);
                    }
                    return self.apply_closure(id, vals);
                }
                let (c, t) = self.deref_code(&c, &t);
                let tmp = self.fresh("fv");
                let (r, rt) = self.call_value(&tmp, &t, args)?;
                (format!("({{ {} {} = {}; {}; }})", cty(&self.resolve(&t)), tmp, c, r), rt)
            }
            Expr::MCall(recv, m, targs, args) => self.method(recv, m, targs, args, expect)?,
            Expr::Closure(ps, body) => {
                self.closures.push((ps.clone(), (**body).clone()));
                self.name_new_closure(self.closures.len() - 1);
                ("0".into(), Ty::Closure(self.closures.len() - 1))
            }
            Expr::Field(x, f) => {
                let wm = self.want_mut;
                let (c, t) = self.expr(x, None)?;
                let raw_is_ptr = matches!(self.resolve(&t), Ty::Ref(..) | Ty::Boxed(..) | Ty::Rc(..) | Ty::Ptr(..));
                let (c, t) = self.deref_code(&c, &t);
                if let Some(r) = self.unsized_field(&c, &t, f)? {
                    return Ok(r);
                }
                if let Ty::Named(n) | Ty::App(n, _) = &t {
                    // a field the type does not have, through its Deref target (x.f is (*x).f)
                    // (a private field of another module is not seen either: autoderef goes on to the target)
                    let has = struct_fields(self.g, &t).map_or(false, |(fs, _)| fs.iter().any(|(k, _)| k == f)) && self.accessible(&format!("{}.{}", n, f));
                    if !has && self.g.impls.contains(&(n.clone(), "Deref".into())) {
                        self.want_mut = wm;
                        let e = Expr::Field(Box::new(Expr::Deref(x.clone())), f.clone());
                        let r = self.expr(&e, expect);
                        self.want_mut = false;
                        return r;
                    }
                }
                let ft = match &t {
                    Ty::Named(_) | Ty::App(..) => {
                        let (fs, _) = struct_fields(self.g, &t).ok_or_else(|| format!("no field {} on {}", f, show(&t)))?;
                        fs.iter().find(|(n, _)| n == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, show(&t)))?
                    }
                    Ty::Tuple(ts) => {
                        let k: usize = f.parse().map_err(|_| format!("no field {} on a tuple", f))?;
                        ts.get(k).cloned().ok_or_else(|| format!("tuple has no field {}", k))?
                    }
                    Ty::Var(_) => return Err(format!("type annotations needed to access field {}", f)),
                    _ => return Err(format!("no field {} on {}", f, show(&self.deep(&t)))),
                };
                // a field read from a constant of a type with a destructor: the constant is a temporary that drops
                if let Expr::Var(n) = &**x {
                    if self.lookup(n).is_none() && !self.g.statics.contains_key(n) && self.is_copy(&ft) && !self.promote {
                        let dt = self.deep(&t);
                        if !has_var(&dt) && needs_drop_glue(self.g, &dt, 0) {
                            let tmp = self.fresh("ct");
                            let glue = self.drop_glue(&tmp, &dt)?;
                            return Ok((format!("({{ {} {} = {}; __auto_type __cf = {}.m_{}; {}__cf; }})", cty(&dt), tmp, c, tmp, f, glue), ft));
                        }
                    }
                }
                // a field of a non-place value (e.g. `{ ...; w }.0 += ...`) needs temporary storage so C can take its address
                let c = if wm && !raw_is_ptr && !is_addressable(x) && !matches!(&**x, Expr::Field(..) | Expr::Index(..) | Expr::Deref(..)) && !c.starts_with("(*") && !matches!(self.resolve(&t), Ty::Unit | Ty::Never) {
                    let dt = self.deep(&t);
                    self.use_ty(&dt);
                    format!("(({}[1]){{ {} }})[0]", cty(&dt), c)
                } else {
                    c
                };
                (format!("{}.m_{}", c, f), ft)
            }
            Expr::Index(a, i) => self.index(a, i)?,
            Expr::StructLit(n, fs) => self.struct_lit(n, fs, expect)?,
            Expr::Tuple(xs) => {
                let hints: Vec<Option<Ty>> = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Tuple(ts)) if ts.len() == xs.len() => ts.into_iter().map(Some).collect(),
                    _ => vec![None; xs.len()],
                };
                let mut parts = Vec::new();
                let mut tys = Vec::new();
                // a later part may leave (`break`, `return`, `?`): the parts made so far are dropped on the way out
                let guarded = xs.len() > 1 && xs[1..].iter().any(may_jump);
                let marks = self.cleanups.len();
                let depth = self.scopes.len();
                let mut pre = String::new();
                for (k, (x, h)) in xs.iter().zip(hints).enumerate() {
                    let r = match &h {
                        Some(h) => self.expr_coerce(x, h),
                        None => self.expr(x, None),
                    };
                    if r.is_err() {
                        self.cleanups.truncate(marks);
                    }
                    let (c, t) = r?;
                    self.consume(x, &t); // a tuple literal owns its parts
                    let dt = self.deep(&t);
                    if guarded && self.resolve(&t) == Ty::Never {
                        pre.push_str(&format!("{}; ", c));
                        parts.push(format!(".m_{} = 0", k));
                    } else if guarded && !has_var(&dt) && !matches!(dt, Ty::Unit) {
                        let e = self.fresh("el");
                        pre.push_str(&format!("{} {} = {}; ", cty(&dt), e, c));
                        if needs_drop_glue(self.g, &dt, 0) {
                            let glue = self.drop_glue(&e, &dt)?;
                            self.cleanups.push((depth, glue));
                        }
                        parts.push(format!(".m_{} = {}", k, e));
                    } else {
                        let c = self.slot(c, &t);
                        parts.push(format!(".m_{} = {}", k, c));
                    }
                    tys.push(t);
                }
                self.cleanups.truncate(marks);
                let t = self.norm_ty(&Ty::Tuple(tys));
                self.use_ty(&t);
                if !pre.is_empty() {
                    return Ok((format!("({{ {}(({}){{ {} }}); }})", pre, cty(&t), parts.join(", ")), t));
                }
                (format!("(({}){{ {} }})", cty(&t), parts.join(", ")), t)
            }
            Expr::Array(xs) => {
                let hint = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Array(el, _)) => Some(*el),
                    _ => None,
                };
                if xs.is_empty() {
                    let el = hint.unwrap_or_else(|| self.new_var());
                    let t = Ty::Array(Box::new(el), 0);
                    self.use_ty(&t);
                    return Ok((format!("(({}){{ 0 }})", cty(&t)), t));
                }
                let (c0, t0) = match &hint {
                    // a known element type: each element coerces to it ([&dyn Tr; N], [Box<dyn Fn()>; N], ..)
                    Some(h) if !has_var(&self.deep(h)) => {
                        let (c, _) = self.expr_coerce(&xs[0], h)?;
                        (c, h.clone())
                    }
                    _ => self.expr(&xs[0], hint.as_ref())?,
                };
                // an array literal owns its elements
                self.consume(&xs[0], &t0);
                let d0 = self.deep(&t0);
                if xs[1..].iter().any(may_jump) && !has_var(&d0) && needs_drop_glue(self.g, &d0, 0) {
                    // a later element may leave (`break`, `return`, `?`): the elements made so far are dropped on the way out
                    let marks = self.cleanups.len();
                    let depth = self.scopes.len();
                    let mut pre = String::new();
                    let mut names = Vec::new();
                    let mut cur = Some((c0, t0.clone()));
                    for k in 0..xs.len() {
                        let (c, ct) = match cur.take() {
                            Some(x) => x,
                            None => {
                                let r = self.expr_coerce(&xs[k], &t0);
                                if r.is_err() {
                                    self.cleanups.truncate(marks);
                                }
                                let r = r?;
                                self.consume(&xs[k], &t0);
                                r
                            }
                        };
                        let e = self.fresh("el");
                        if self.resolve(&ct) == Ty::Never {
                            pre.push_str(&format!("{} {}; {}; ", cty(&d0), e, c));
                        } else {
                            pre.push_str(&format!("{} {} = {}; ", cty(&d0), e, c));
                            let glue = self.drop_glue(&e, &d0)?;
                            self.cleanups.push((depth, glue));
                        }
                        names.push(e);
                    }
                    self.cleanups.truncate(marks);
                    let t = Ty::Array(Box::new(t0), xs.len());
                    self.use_ty(&t);
                    return Ok((format!("({{ {}(({}){{ .a = {{ {} }} }}); }})", pre, cty(&t), names.join(", ")), t));
                }
                let mut t0 = t0;
                let mut raw = vec![c0];
                for x in &xs[1..] {
                    let (c, _) = match self.expr_coerce(x, &t0) {
                        Ok(r) => r,
                        // a later element of a more general type (`[&s, "foo"]`): the earlier ones coerce to it
                        Err(e) if hint.is_none() && matches!(self.resolve(&t0), Ty::Ref(..)) => {
                            let (c, t) = self.expr(x, None)?;
                            let mut redone = Vec::new();
                            for r in &raw {
                                redone.push(self.coerce(r, &t0, &t).ok_or(e.clone())?);
                            }
                            raw = redone;
                            t0 = t;
                            (c, t0.clone())
                        }
                        Err(e) => return Err(e),
                    };
                    self.consume(x, &t0);
                    raw.push(c);
                }
                let parts: Vec<String> = raw.into_iter().map(|c| self.slot(c, &t0)).collect();
                let t = Ty::Array(Box::new(t0), xs.len());
                self.use_ty(&t);
                (format!("(({}){{ .a = {{ {} }} }})", cty(&t), parts.join(", ")), t)
            }
            Expr::Repeat(x, n) => {
                let hint = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Array(el, _)) => Some(*el),
                    _ => None,
                };
                let (c, t0) = match &hint {
                    // a known element type: the element coerces to it (`[r; 2]` as `[&dyn Tr; 2]`)
                    Some(h) if !has_var(&self.deep(h)) => {
                        let (c, _) = self.expr_coerce(x, h)?;
                        (c, h.clone())
                    }
                    _ => self.expr(x, hint.as_ref())?,
                };
                let t = Ty::Array(Box::new(t0.clone()), *n);
                self.use_ty(&t);
                let v = self.fresh("rep");
                let k = self.fresh("k");
                let cl = self.clone_code(&format!("{}__x", v), &t0)?;
                (format!("({{ {0} {1}; {2} {1}__x = {3}; for (uint64_t {4} = 0; {4} < {5}; {4}++) {1}.a[{4}] = {6}; {1}; }})", cty(&t), v, fty(&t0), self.slot(c.clone(), &t0), k, n, cl), t)
            }
            Expr::Range(lo, hi, incl) => {
                // a range value: one of the std::ops range structs
                let open = |x: &Expr| matches!(x, Expr::Var(v) if v == "..");
                let f = |n: &str, e: &Expr| (n.to_string(), e.clone());
                let lit = match (open(lo), open(hi), *incl) {
                    (false, false, false) => Expr::StructLit("Range".into(), vec![f("start", lo), f("end", hi)]),
                    (false, false, true) => Expr::StructLit("RangeInclusive".into(), vec![f("start", lo), f("end", hi), f("exhausted", &Expr::Bool(false))]),
                    (false, true, _) => Expr::StructLit("RangeFrom".into(), vec![f("start", lo)]),
                    (true, false, false) => Expr::StructLit("RangeTo".into(), vec![f("end", hi)]),
                    (true, false, true) => Expr::StructLit("RangeToInclusive".into(), vec![f("end", hi)]),
                    (true, true, _) => Expr::Var("RangeFull".into()),
                };
                if !self.g.structs.contains_key("Range") {
                    return Err("ranges can only be used in `for` loops, iterator chains, slicing and patterns for now".into());
                }
                return self.expr(&lit, expect);
            }
            Expr::Assign(op, l, r) => {
                // a field or index of a method result is a place too (`cell.borrow_mut().x = 1`)
                let through_call = matches!(&**l, Expr::Field(..) | Expr::Index(..));
                let bare = matches!(&**l, Expr::Var(v) if v == "_") || matches!(&**l, Expr::Range(a, b, false) if matches!((&**a, &**b), (Expr::Var(x), Expr::Var(y)) if x == ".." && y == ".."));
                if bare && *op == "=" {
                    let (rc, rt) = self.expr(r, None)?;
                    self.consume(r, &rt);
                    return Ok((format!("({{ (void)({}); }})", rc), Ty::Unit));
                }
                if *op == "=" && matches!(&**l, Expr::Block(b) if b.stmts.is_empty() && b.tail.is_none()) {
                    let (rc, rt) = self.expr(r, Some(&Ty::Unit))?;
                    self.unify(&rt, &Ty::Unit, "assignment")?;
                    self.consume(r, &rt);
                    return Ok((format!("({{ (void)({}); }})", rc), Ty::Unit));
                }
                if *op == "=" && matches!(&**l, Expr::Tuple(_) | Expr::Array(_) | Expr::StructLit(..) | Expr::Call(..)) {
                    // destructuring assignment: (a, b) = (b, a); [x, .., y] = arr; S { f, .. } = s
                    let (rc, rt) = self.expr(r, None)?;
                    self.consume(r, &rt);
                    let rt = self.resolve(&rt);
                    self.use_ty(&rt);
                    let tmp = self.fresh("da");
                    let body = self.destructure_assign(l, &tmp, &rt)?;
                    // parts of a tuple value assigned to `_` drop at the end of the statement
                    let mut rest = String::new();
                    if let (Expr::Tuple(es), Ty::Tuple(ts)) = (&**l, &rt) {
                        if es.len() == ts.len() && !is_lvalue(r) && !has_var(&self.deep(&rt)) {
                            let paths: Vec<Vec<String>> = es.iter().enumerate().filter(|(_, e)| !matches!(e, Expr::Var(v) if v == "_")).map(|(k, _)| vec![k.to_string()]).collect();
                            rest = self.drop_glue_except(&tmp, &self.deep(&rt), &paths)?;
                        }
                    }
                    return Ok((format!("({{ {} {} = {}; {} {} }})", cty(&rt), tmp, rc, body, rest), Ty::Unit));
                }
                if !is_lvalue(l) && !through_call {
                    return Err("can only assign to a variable, field, index or *reference".into());
                }
                // does the place hold a live value that this assignment must drop first?
                let mut holds_value = true;
                if let (Expr::Var(n), "=") = (&**l, *op) {
                    if let Some((_, c)) = self.lookup(n) {
                        holds_value = !self.moved.contains_key(&c) && !self.moved_fields.contains_key(&c);
                        self.moved.remove(&c);
                        self.moved_fields.remove(&c);
                    }
                }
                if let (Expr::Deref(inner), "=") = (&**l, *op) {
                    if let Expr::Var(n) = &**inner {
                        if let Some((_, c)) = self.lookup(n) {
                            if let Some(v) = self.moved_fields.get_mut(&c) {
                                if v.iter().any(|p| p.len() == 1 && p[0] == "*") {
                                    holds_value = false; // `*x` was moved out of Box<T>: re-initializing, nothing to drop
                                    v.retain(|p| !(p.len() == 1 && p[0] == "*"));
                                }
                            }
                        }
                    }
                }
                if let (Expr::Field(..), "=") = (&**l, *op) {
                    // assigning a moved-out field makes it live again
                    let mut path = Vec::new();
                    let mut cur = &**l;
                    while let Expr::Field(b, f) = cur {
                        path.push(f.clone());
                        cur = b;
                    }
                    if let Expr::Var(n) = cur {
                        if let Some((_, c)) = self.lookup(n) {
                            path.reverse();
                            if let Some(v) = self.moved_fields.get_mut(&c) {
                                if v.iter().any(|p| p.len() <= path.len() && path[..p.len()] == p[..]) {
                                    holds_value = false; // the field was moved out: nothing to drop
                                }
                                v.retain(|p| *p != path);
                            }
                        }
                    }
                }
                // `place = value` evaluates the value first: when working out the place has effects of its own
                // (a block, a call), the value is computed (and its moves checked) before them
                let mut busy = false;
                walk(l, &mut |x| busy |= matches!(x, Expr::Block(_) | Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..) | Expr::Macro(..)));
                if *op == "=" && busy && may_move(r) {
                    if let Some(lt) = self.peek_ty(l) {
                        let pt = self.deep(&lt);
                        if !has_var(&pt) && !matches!(pt, Ty::Unit | Ty::Never) {
                            let (rc, rt) = self.expr_coerce(r, &lt)?;
                            self.consume(r, &rt);
                            self.want_mut = true;
                            let lr = self.expr(l, None);
                            self.want_mut = false;
                            let (lc, _) = lr?;
                            let glue = if holds_value && needs_drop_glue(self.g, &pt, 0) { self.drop_glue("(*__pp)", &pt)? } else { String::new() };
                            return Ok((format!("({{ {0} __nv = {1}; {0}* __pp = &({2}); {3} *__pp = __nv; }})", fty(&pt), rc, lc, glue), Ty::Unit));
                        }
                    }
                }
                self.want_mut = true;
                let lr = self.expr(l, None);
                self.want_mut = false;
                let (lc, lt) = lr?;
                if *op == "=" {
                    let (rc, rt) = self.expr_coerce(r, &lt)?;
                    self.consume(r, &rt);
                    if matches!(self.resolve(&lt), Ty::Unit | Ty::Never) {
                        // a unit place holds no value: evaluate both sides for their effects
                        return Ok((format!("({{ (void)({}); (void)({}); }})", lc, rc), Ty::Unit));
                    }
                    // writing a zero-sized value through a pointer must not touch memory (it may be a dangling ZST address)
                    if matches!(&**l, Expr::Deref(_)) {
                        let pt = self.deep(&lt);
                        if !has_var(&pt) && !matches!(&pt, Ty::FnPtr(..)) && rust_layout(&pt, self.g).map_or(false, |l| l.0 == 0) && !needs_drop_glue(self.g, &pt, 0) {
                            let ptr = lc.strip_prefix("(*").and_then(|s| s.strip_suffix(')')).unwrap_or(&lc);
                            return Ok((format!("({{ (void)({}); (void)({}); }})", ptr, rc), Ty::Unit));
                        }
                    }
                    if let Expr::Var(n) = &**l {
                        // `x = x`: the place holds a value again
                        if let Some((vt, c)) = self.lookup(n) {
                            self.moved.remove(&c);
                            if self.flags.contains(&c) {
                                // the old value (if any) drops, the new one is live
                                let glue = self.drop_glue(&c, &vt)?;
                                let cl: Vec<String> = std::mem::take(&mut self.pending_clears);
                                let tmp = self.fresh("asg");
                                return Ok((format!("({{ __auto_type {} = {}; {} if (df_{c}) {{ {}}} {c} = {}; df_{c} = 1; }})", tmp, rc, cl.join(" "), glue, tmp, c = c), Ty::Unit));
                            }
                        }
                    }
                    // the place's old value drops after the new value is computed, before it is stored
                    let pt = self.deep(&lt);
                    if holds_value && !has_var(&pt) && needs_drop_glue(self.g, &pt, 0) {
                        let glue = self.drop_glue("(*__pp)", &pt)?;
                        return Ok((format!("({{ {0} __nv = {1}; {0}* __pp = &({2}); {3} *__pp = __nv; }})", fty(&pt), rc, lc, glue), Ty::Unit));
                    }
                    (format!("({} = {})", lc, rc), Ty::Unit)
                } else if *op == "+=" && matches!(self.resolve(&lt), Ty::String) {
                    let (rc, rt) = self.expr(r, Some(&Ty::Str))?;
                    let rc = self.as_flstr(&rc, &rt)?;
                    (format!("({{ fl_str __t = {}; fl_str_push_str(&{}, __t.p, __t.len); }})", rc, lc), Ty::Unit)
                } else {
                    let (lc2, lt2) = self.deref_code(&lc, &lt);
                    let (rc, rt) = self.expr(r, Some(&lt2))?;
                    let bop: &'static str = Box::leak(op[..op.len() - 1].to_string().into_boxed_str());
                    let (rc, rt) = self.deref_code(&rc, &rt);
                    if let Ty::Named(_) | Ty::App(..) = self.resolve(&lt2) {
                        // AddAssign if implemented, else a = a + b
                        let am = match bop { "+" => "add_assign", "-" => "sub_assign", "*" => "mul_assign", "/" => "div_assign", "%" => "rem_assign", "&" => "bitand_assign", "|" => "bitor_assign", "^" => "bitxor_assign", "<<" => "shl_assign", ">>" => "shr_assign", _ => "" };
                        let rl = self.resolve(&lt2);
                        if let Some((name, gargs)) = self.resolve_method(&rl, am)? {
                            // several impls (`ShlAssign<u8>` and `ShlAssign<u16>`): a method call picks the one the argument fits
                            let name = if self.g.overloads.contains_key(&name) { self.pick_overload(&name, Some(&rt)) } else { name };
                            let (c, _) = self.call_with_codes(&name, gargs, (if unsized_app(&self.deep(&rl)) { lc2.clone() } else { format!("(&{})", lc2) }, Ty::Ref(Box::new(rl.clone()), true), false), vec![(rc, rt)])?;
                            return Ok((c, Ty::Unit));
                        }
                        if let Some((c, _)) = self.user_op(bop, &lc2, &rl, &rc, &rt)? {
                            return Ok((format!("({} = {})", lc2, c), Ty::Unit));
                        }
                    }
                    // compound assignment evaluation order: generic `T: *Assign` desugars to a method call (LHS then RHS);
                    // concrete primitive compound assignment evaluates RHS then LHS
                    let assign_trait = match bop { "+" => "AddAssign", "-" => "SubAssign", "*" => "MulAssign", "/" => "DivAssign", "%" => "RemAssign", "&" => "BitAndAssign", "|" => "BitOrAssign", "^" => "BitXorAssign", "<<" => "ShlAssign", ">>" => "ShrAssign", _ => "" };
                    let lt_res = self.resolve(&lt2);
                    let generic_assign = !assign_trait.is_empty() && self.g.bounds.get(&self.cur_fn).map_or(false, |bs| {
                        bs.iter().any(|(pn, tr)| tr == assign_trait && self.sub.get(pn).map(|t| self.resolve(t)) == Some(lt_res.clone()))
                    });
                    let rv = self.fresh("rv");
                    let p = self.fresh("pl");
                    let code = self.arith(bop, &format!("(*{})", p), &lt2, &rv, &rt)?;
                    if generic_assign {
                        (format!("({{ __auto_type {} = &({}); __auto_type {} = {}; *{} = {}; }})", p, lc2, rv, rc, p, code), Ty::Unit)
                    } else {
                        (format!("({{ __auto_type {} = {}; __auto_type {} = &({}); *{} = {}; }})", rv, rc, p, lc2, p, code), Ty::Unit)
                    }
                }
            }
            Expr::If(c, t, el) => {
                let (cc, ct) = self.condition(c)?;
                // a diverging condition (`if return {}`) still needs a C scalar
                let cc = if self.resolve(&ct) == Ty::Never { format!("({{ {}; 0; }})", cc) } else { cc };
                self.unify(&Ty::Bool, &ct, "if condition")?;
                self.if_tail(cc, t, el.as_deref(), expect)?
            }
            Expr::IfLet(p, scrut, t, el) => {
                self.want_mut = pat_has_ref_mut(p);
                let r = self.scrutinee(scrut);
                self.want_mut = false;
                let (sc, st, tmp_decls, tmp_drops) = r?;
                // `ref` bindings borrow the matched place itself: the pattern then sees it through a pointer
                let alias = is_addressable(scrut) && pat_has_ref(p) && !matches!(self.resolve(&st), Ty::Never | Ty::Unit | Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) && !unsized_app(&self.deep(&st));
                // a diverging or unit scrutinee: evaluate it, then match a char placeholder
                let (sc, st) = if matches!(self.resolve(&st), Ty::Never | Ty::Unit) { (format!("({{ {}; (char)0; }})", sc), Ty::Unit) } else { (sc, st) };
                let tmp0 = self.fresh("iflet");
                let tmp = if alias { format!("(*{})", tmp0) } else { tmp0.clone() };
                let tmp_decl = if alias { format!("{}* {} = &({});", cty(&self.resolve(&st)), tmp0, sc) } else { format!("{} {} = {};", fty(&st), tmp0, sc) };
                let own = self.pat_owns(scrut, &st, &tmp, &[p])?;
                self.scopes.push(vec![]);
                let (conds, binds) = self.pat_test(p, &tmp, &st, false, false)?;
                let mut pre = String::new();
                for (n, bt, code) in binds.iter().cloned() {
                    let cn = self.fresh(&n);
                    pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &code)));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                let rest = self.pat_arm3(&own, &tmp, &st, &binds)?.2;
                self.cleanups.push((self.scopes.len() - 1, format!("{}{}", rest, tmp_drops)));
                let before_moved = self.moved.clone();
                let r = self.block(t, expect);
                self.cleanups.pop();
                let (tc, tt) = r?;
                // the bindings drop where the block ends, then what the pattern left in a temporary scrutinee
                let (enter, exit) = self.pat_arm(&own, &tmp, &st, &binds)?;
                self.scopes.pop();
                // what the block moved is still there in the else branch
                let after_then = std::mem::replace(&mut self.moved, before_moved);
                let before_else = self.moved.clone();
                pre.push_str(&enter);
                // the pattern did not match: a temporary scrutinee is dropped whole (from the 2024 edition before
                // the else block runs, earlier after it), and so are the scrutinee's temporaries
                let mut miss = if matches!(own, PatOwn::Temp) { self.drop_glue(&tmp, &st)? } else { String::new() };
                miss.push_str(&tmp_drops);
                let exit = format!("{}{}", exit, tmp_drops);
                let late = !crate::syntax::edition_2024() && el.is_some();
                let (ec, et) = match el {
                    Some(x) => {
                        let hint = if self.resolve(&tt) == Ty::Never { expect.cloned() } else { Some(tt.clone()) };
                        self.expr(x, hint.as_ref())?
                    }
                    None => ("({ })".into(), Ty::Unit),
                };
                if self.resolve(&et) == Ty::Never && el.is_some() {
                    self.moved = before_else;
                }
                if self.resolve(&tt) != Ty::Never {
                    self.moved.extend(after_then);
                }
                let ty = self.join(&tt, &et, "if let branches")?;
                let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
                let (miss_before, miss_after) = if late { (String::new(), miss) } else { (miss, String::new()) };
                if matches!(self.resolve(&ty), Ty::Unit | Ty::Never) {
                    let exit = if self.resolve(&tt) == Ty::Never { String::new() } else { exit };
                    let miss_after = if self.resolve(&et) == Ty::Never { String::new() } else { miss_after };
                    (format!("({{ {}{} if ({}) {{ {}{}; {}}} else {{ {}{}; {}}} }})", tmp_decls, tmp_decl, cond, pre, tc, exit, miss_before, ec, miss_after), ty)
                } else {
                    let v = self.fresh("r");
                    let set = |x: &Self, c: &str, t: &Ty, after: &str| if x.resolve(t) == Ty::Never { format!("{};", c) } else { format!("{} = {}; {}", v, c, after) };
                    let (s1, s2) = (set(self, &tc, &tt, &exit), set(self, &ec, &et, &miss_after));
                    (format!("({{ {}{} {} {}; if ({}) {{ {}{} }} else {{ {}{} }} {}; }})", tmp_decls, tmp_decl, cty(&ty), v, cond, pre, s1, miss_before, s2, v), ty)
                }
            }
            Expr::While(label, c, b) => {
                let k = self.push_loop(label.clone(), false);
                let (cc, ct) = self.condition(c)?;
                self.unify(&Ty::Bool, &ct, "while condition")?;
                let (bc, _) = self.block(b, None)?;
                let ctx = self.pop_loop(k);
                (format!("({{ while ({}) {{ {}; {}: ; }} {}: ; }})", cc, bc, ctx.cont, ctx.brk), Ty::Unit)
            }
            Expr::WhileLet(label, p, scrut, b) => {
                let k = self.push_loop(label.clone(), false);
                let tmp0 = self.fresh("wl");
                self.want_mut = pat_has_ref_mut(p);
                let r = self.scrutinee(scrut);
                self.want_mut = false;
                let (sc, st, tmp_decls, tmp_drops) = r?;
                // `ref` bindings borrow the matched place itself
                let alias = is_addressable(scrut) && pat_has_ref(p) && !matches!(self.resolve(&st), Ty::Never | Ty::Unit | Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) && !unsized_app(&self.deep(&st));
                let tmp = if alias { format!("(*{})", tmp0) } else { tmp0.clone() };
                let tmp_decl = if alias { format!("{}* {} = &({});", cty(&self.resolve(&st)), tmp0, sc) } else { format!("{} {} = {};", cty(&st), tmp0, sc) };
                let own = self.pat_owns(scrut, &st, &tmp, &[p])?;
                // a local the loop keeps matching is not consumed by one iteration
                let own = if matches!(own, PatOwn::Temp) && is_lvalue(scrut) || matches!(own, PatOwn::Flag(..)) { PatOwn::No } else { own };
                self.scopes.push(vec![]);
                let (conds, binds) = self.pat_test(p, &tmp, &st, false, false)?;
                let mut pre = String::new();
                for (n, bt, code) in binds.iter().cloned() {
                    let cn = self.fresh(&n);
                    pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &code)));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                let rest = self.pat_arm3(&own, &tmp, &st, &binds)?.2;
                self.cleanups.push((self.scopes.len() - 1, format!("{}{}", rest, tmp_drops)));
                let r = self.block(b, None);
                self.cleanups.pop();
                let (bc, bt) = r?;
                // each turn ends its bindings, then what the pattern left in a temporary scrutinee and its temporaries
                // (`continue` and `break` do the same on their way out)
                let (_, at_end, rest) = self.pat_arm3(&own, &tmp, &st, &binds)?;
                let at_end = if self.resolve(&bt) == Ty::Never { String::new() } else { format!("{}{}{}", at_end, rest, tmp_drops) };
                self.scopes.pop();
                let miss = if matches!(own, PatOwn::Temp) { self.drop_glue(&tmp, &st)? } else { String::new() };
                let ctx = self.pop_loop(k);
                let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
                (format!("({{ for (;;) {{ {}{} if (!({})) {{ {}{}break; }} {}{}; {}{}: ; }} {}: ; }})", tmp_decls, tmp_decl, cond, miss, tmp_drops, pre, bc, at_end, ctx.cont, ctx.brk), Ty::Unit)
            }
            Expr::For(label, p, it, b) => self.for_loop(label.clone(), p, it, b)?,
            Expr::Loop(label, b) => {
                if let Some(l) = label {
                    if let Some(bl) = l.strip_prefix("blk:") {
                        return self.labeled_block(bl, b, expect);
                    }
                }
                let k = self.push_loop(label.clone(), true);
                let (bc, _) = self.block(b, None)?;
                let ctx = self.pop_loop(k);
                let (v, t) = ctx.result.clone().unwrap();
                if ctx.valued {
                    (format!("({{ {} {}; for (;;) {{ {}; {}: ; }} {}: ; {}; }})", cty(&t), v, bc, ctx.cont, ctx.brk, v), t)
                } else {
                    (format!("({{ for (;;) {{ {}; {}: ; }} {}: ; }})", bc, ctx.cont, ctx.brk), if ctx.broke { Ty::Unit } else { Ty::Never })
                }
            }
            Expr::Match(scrut, arms) => self.match_expr(scrut, arms, expect)?,
            Expr::Block(b) => self.block(b, expect)?,
            Expr::Break(label, val) => self.brk(label.as_deref(), val.as_deref())?,
            Expr::Continue(label) => {
                let k = self.find_loop(label.as_deref())?;
                let drops = self.exit_drops(self.loops[k].depth)?;
                (format!("({{ {}goto {}; }})", drops, self.loops[k].cont), Ty::Never)
            }
            Expr::Return(x) if self.ret_label.is_some() => {
                let l = self.ret_label.clone().unwrap();
                self.brk(Some(&l), x.as_deref())?
            }
            Expr::Return(x) => {
                let ret = self.ret.clone();
                match x {
                    Some(x) => {
                        let (c, ct) = self.expr_coerce(x, &ret)?;
                        self.consume(x, &ct);
                        let un = self.all_unlocks() + &self.exit_drops(self.ret_base)?;
                        if ret == Ty::Unit {
                            (format!("({{ {}; {}return; }})", c, un), Ty::Never)
                        } else if un.is_empty() {
                            (format!("({{ return {}; }})", c), Ty::Never)
                        } else {
                            (format!("({{ {} __rv = {}; {}return __rv; }})", cty(&ret), c, un), Ty::Never)
                        }
                    }
                    None => {
                        if ret != Ty::Unit {
                            return Err(format!("`return;` in a function returning {}", show(&ret)));
                        }
                        (format!("({{ {}{}return; }})", self.all_unlocks(), self.exit_drops(self.ret_base)?), Ty::Never)
                    }
                }
            }
            Expr::Try(x) => {
                let ret = self.resolve(&self.ret.clone());
                let inner_exp = match (&ret, expect) {
                    (Ty::Res(..), Some(e)) => Some(Ty::Res(Box::new(e.clone()), Box::new(self.new_var()))),
                    (Ty::Opt(_), Some(e)) => Some(Ty::Opt(Box::new(e.clone()))),
                    _ => None,
                };
                let (c, t) = self.expr(x, inner_exp.as_ref())?;
                let t = self.norm_ty(&self.resolve(&t));
                let tmp = self.fresh("try");
                match (&t, &ret) {
                    (Ty::Opt(i), Ty::Opt(_)) => (format!("({{ {} {} = {}; if (!{}) return {}; {}; }})", cty(&t), tmp, c, opt_is(&cty(&t), &tmp), opt_none(&cty(&ret)), opt_val(&cty(&t), &tmp)), (**i).clone()),
                    (Ty::Res(ok, err), Ty::Res(_, rerr)) if !self.fits(rerr, err) => {
                        let conv = self.convert_into(&format!("{}.u.err", tmp), err, rerr)?.ok_or_else(|| format!("`?` cannot convert {} into {} (no From impl)", show(&self.deep(err)), show(&self.deep(rerr))))?;
                        (format!("({{ {} {} = {}; if ({}.tag) return (({}){{ .tag = 1, .u.err = {} }}); {}.u.ok; }})", cty(&t), tmp, c, tmp, cty(&ret), conv, tmp), (**ok).clone())
                    }
                    (Ty::Res(ok, err), Ty::Res(_, rerr)) => {
                        self.unify(rerr, err, "the error type of `?`")?;
                        (format!("({{ {} {} = {}; if ({}.tag) return (({}){{ .tag = 1, .u.err = {}.u.err }}); {}.u.ok; }})", cty(&t), tmp, c, tmp, cty(&ret), tmp, tmp), (**ok).clone())
                    }
                    _ => return Err(format!("`?` needs an Option or Result inside a function returning the same, found {}", show(&self.deep(&t)))),
                }
            }
            Expr::Ref(m, x) => {
                if let Expr::Index(base, ix) = &**x {
                    if let Expr::Range(..) = **ix {
                        return self.slice(base, ix, *m);
                    }
                }
                // &[..u8 literals..] (b"..."): a shared read-only constant (one address for equal contents, like rustc)
                if let Expr::Array(xs) = &**x {
                    let bytes: Option<Vec<u8>> = xs.iter().map(|e| match e { Expr::Int(v) => v.strip_suffix("u8").and_then(|d| d.parse::<u8>().ok()), _ => None }).collect();
                    if let (false, Some(bytes)) = (*m, bytes) {
                        if !bytes.is_empty() && !self.promote {
                            let at = Ty::Array(Box::new(Ty::Int("u8")), bytes.len());
                            self.use_ty(&at);
                            let lit: String = bytes.iter().map(|b| format!("\\x{:02x}", b)).collect();
                            return Ok((format!("(({}*)\"{}\")", cty(&at), lit), Ty::Ref(Box::new(at), false)));
                        }
                    }
                }
                if let Expr::Deref(y) = &**x {
                    // &*p reborrows; &*string / &*vec / &**ref_string reach the unsized str / [T]
                    let (c, t) = self.expr(y, None)?;
                    if let Ty::Named(n) | Ty::App(n, _) = self.resolve(&t) {
                        if self.g.impls.contains(&(n.clone(), "Deref".into())) {
                            // &*x / &mut *x through a user Deref / DerefMut
                            let meth = if *m && self.resolve_method(&self.resolve(&t), "deref_mut")?.is_some() { "deref_mut" } else { "deref" };
                            let call = Expr::MCall(y.clone(), meth.into(), vec![], vec![]);
                            let (dc, dt) = self.expr(&call, None)?;
                            if let Ty::Ref(i, _) = self.resolve(&dt) {
                                return Ok((dc, Ty::Ref(i, *m)));
                            }
                        }
                    }
                    return Ok(match self.resolve(&t) {
                        Ty::String => (format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c), Ty::Str),
                        Ty::Str => (c, Ty::Str),
                        Ty::Vec(e) => {
                            let st = Ty::Ref(Box::new(Ty::Slice(e.clone())), *m);
                            let vt = Ty::Vec(e);
                            self.use_ty(&st);
                            self.use_ty(&vt);
                            (format!("({{ {}* __v = &({}); ({}){{ __v->p, __v->len }}; }})", cty(&vt), c, cty(&st)), st)
                        }
                        Ty::Ref(i, _) | Ty::Ptr(i, _) | Ty::Rc(i) if matches!(self.resolve(&i), Ty::Slice(_) | Ty::Dyn(_)) => (c, Ty::Ref(i, *m)),
                        Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Ptr(i, _) => (c, Ty::Ref(i, *m)),
                        Ty::Var(_) => return Err("type annotations needed before dereferencing".into()),
                        t => return Err(format!("cannot dereference {}", show(&self.deep(&t)))),
                    });
                }
                let inner = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Ref(i, _)) if !matches!(self.resolve(&i), Ty::Slice(_) | Ty::Dyn(_) | Ty::Str) && !unsized_app(&self.deep(&i)) => Some((*i).clone()),
                    // &[a, b] where &[E] is expected: the array's elements are E
                    Some(Ty::Ref(i, _)) if matches!((self.resolve(&i), &**x), (Ty::Slice(_), Expr::Array(_))) => match (self.resolve(&i), &**x) {
                        (Ty::Slice(e), Expr::Array(xs)) => Some(Ty::Array(e, xs.len())),
                        _ => None,
                    },
                    // &{ [a, b] } / &if c { [..] } else { [..] } where &[E] is expected: the block's array has E elements
                    Some(Ty::Ref(i, _)) if matches!((self.resolve(&i), &**x), (Ty::Slice(_), Expr::Block(_) | Expr::If(..) | Expr::Match(..))) => match (self.resolve(&i), self.peek_ty(x)) {
                        (Ty::Slice(e), Some(Ty::Array(_, n))) => Some(Ty::Array(e, n)),
                        _ => None,
                    },
                    // &<[_; N]>::default() where &[E] is expected: the array's elements are E
                    Some(Ty::Ref(i, _)) if matches!((self.resolve(&i), &**x), (Ty::Slice(_), Expr::Call(cn, ts, _)) if cn == "__qpath" && matches!(ts.first(), Some(Ty::Array(..)))) => match (self.resolve(&i), &**x) {
                        (Ty::Slice(e), Expr::Call(_, ts, _)) => match &ts[0] {
                            Ty::Array(_, n) => Some(Ty::Array(e, *n)),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                self.want_mut = *m;
                let r = self.expr(x, inner.as_ref());
                self.want_mut = false;
                let (c, t) = r?;
                // `&literal` is a promoted constant: static storage, one address for equal values in a unit
                let lit = matches!(&**x, Expr::Int(_) | Expr::Bool(_) | Expr::Char(_)) || matches!(&**x, Expr::Un("-", y) if matches!(**y, Expr::Int(_)));
                if lit && !*m && matches!(self.resolve(&t), Ty::Int(_) | Ty::Bool | Ty::Char) {
                    let ct = cty(&self.resolve(&t));
                    let key: String = c.chars().map(|ch| if ch.is_ascii_alphanumeric() || ch == '_' { ch } else if ch == '-' { 'm' } else { '_' }).collect();
                    let name = format!("fl_lit_{}", key);
                    if self.helper_done.insert(name.clone()) {
                        self.helper_protos.push(format!("#ifndef D_{0}\n#define D_{0}\nstatic const {1} {0} = {2};\n#endif\n", name, ct, c));
                    }
                    return Ok((format!("(({}*)&{})", ct, name), Ty::Ref(Box::new(t), false)));
                }
                // `&[N(1), N(2)]`, `&(1, S { a: 2 })`: a constant aggregate behind `&` is promoted too (it outlives the function)
                if !*m && matches!(&**x, Expr::Array(_) | Expr::Tuple(_) | Expr::StructLit(..) | Expr::Call(..) | Expr::Block(_)) && self.const_aggregate(x) {
                    let dt = self.deep(&t);
                    if !has_var(&dt) && !matches!(dt, Ty::Unit | Ty::Never) && !needs_drop_glue(self.g, &dt, 0) {
                        self.use_ty(&dt);
                        let v = self.fresh("prom");
                        // typed by the value itself: an integer literal inside may still settle to another width
                        return Ok((format!("({{ static __typeof__({2}) {1}; static char {1}_i; if (!{1}_i) {{ {1} = {2}; {1}_i = 1; }} ({0}*)&{1}; }})", self.cty_late(&dt), v, c), Ty::Ref(Box::new(t), false)));
                    }
                }
                if self.resolve(&t) == Ty::Str && !m {
                    // &"lit" and &&str: keep a &&str
                    let code = if is_lvalue(x) && !c.starts_with("({") { format!("(&{})", c) } else { format!("(&((fl_str[1]){{ {} }})[0])", c) };
                    return Ok((code, Ty::Ref(Box::new(Ty::Str), false)));
                }
                if matches!(self.resolve(&t), Ty::Unit) {
                    // a unit field of a place or a static has a real address; an rvalue &() is dangling (align 1)
                    if (matches!(&**x, Expr::Field(..)) && is_lvalue(x) && c.contains(".m_"))
                        || matches!(&**x, Expr::Var(n) if self.g.statics.contains_key(n))
                    {
                        return Ok((format!("((void*)&({}))", c), Ty::Ref(Box::new(Ty::Unit), *m)));
                    }
                    return Ok((format!("({{ {}; (void*)(uintptr_t)1; }})", c), Ty::Ref(Box::new(Ty::Unit), *m)));
                }
                if matches!(self.resolve(&t), Ty::Closure(id) if id < GLOBAL_CLOSURE) {
                    return Ok(("(&((int[1]){ 0 })[0])".into(), Ty::Ref(Box::new(t), *m)));
                }
                // an unsized value (a slice tail, an unsized struct) is already its fat pointer
                if matches!(self.resolve(&t), Ty::Slice(_) | Ty::Dyn(_)) && matches!(&**x, Expr::Field(..) | Expr::Index(..)) || unsized_app(&self.deep(&t)) {
                    return Ok((c, Ty::Ref(Box::new(t), *m)));
                }
                // a function item is not a place: `&f` points at a temporary fn pointer
                let fn_item = matches!(&**x, Expr::Var(n) if self.lookup(n).is_none()) && matches!(self.resolve(&t), Ty::FnPtr(..));
                // constants (and const generic parameters) are values, not places; statics are places
                let fn_item = fn_item || (matches!(&**x, Expr::Var(n) if self.lookup(n).is_none()) && !c.starts_with("g_") && !c.starts_with("(g_") && !c.starts_with("(*"));
                // a place rooted in a variable or static (a const's field is a fresh value at each use)
                let place = !fn_item && is_lvalue(x) && !c.starts_with("((") && {
                    let mut r = &**x;
                    while let Expr::Field(b, _) | Expr::Index(b, _) = r {
                        r = b;
                    }
                    match r {
                        Expr::Var(n) => self.lookup(n).is_some() || self.g.statics.contains_key(n),
                        _ => true,
                    }
                };
                let dt = self.deep(&t);
                // a non-place reference to a zero-sized type (e.g. &Foo, &[]) is an aligned dangling address, no allocation
                // (a fn item is zero-sized in Rust layout but still represented as a C fn pointer when dereferenced)
                let zst_align = if !place && !*m && !matches!(&dt, Ty::FnPtr(..)) && !needs_drop_glue(self.g, &dt, 0) {
                    if let Ty::Array(e, 0) = &dt {
                        Some(rust_layout(e, self.g).map(|l| l.1.to_string()).unwrap_or_else(|| format!("_Alignof({})", fty(e))))
                    } else if !has_var(&dt) {
                        rust_layout(&dt, self.g).filter(|l| l.0 == 0).map(|l| l.1.to_string())
                    } else {
                        None
                    }
                } else {
                    None
                };
                let code = if place || (is_lvalue(x) && !fn_item && !self.promote) {
                    format!("(&{})", c)
                } else if let Some(al) = zst_align {
                    format!("({{ (void)({}); ({}*)(uintptr_t)({}); }})", c, cty(&t), al)
                } else if self.defer_refs && self.defer_temps.is_some() && !self.promote && !has_var(&dt) && !matches!(dt, Ty::Unit | Ty::Never) && needs_drop_glue(self.g, &dt, 0) && matches!(&**x, Expr::Call(..) | Expr::MCall(..) | Expr::StructLit(..) | Expr::Tuple(_)) {
                    // a borrowed temporary with a destructor: it is dropped when the enclosing statement ends
                    let tmp = self.fresh("btmp");
                    let glue = self.drop_glue(&tmp, &dt)?;
                    self.defer_temps.as_mut().unwrap().push((format!("{} {}; uint8_t {}_f = 0;", cty(&dt), tmp, tmp), format!("if ({}_f) {{ {}}} ", tmp, glue)));
                    format!("({{ {0} = {1}; {0}_f = 1; &{0}; }})", tmp, c)
                } else if self.ext_temps.is_some() && !self.promote && !has_var(&dt) && !matches!(dt, Ty::Unit | Ty::Never) && needs_drop_glue(self.g, &dt, 0) && matches!(&**x, Expr::Call(..) | Expr::MCall(..) | Expr::StructLit(..) | Expr::Tuple(_)) {
                    // borrowed where a `let` extends it: the temporary becomes a hidden local of the let's scope
                    let tmp = self.fresh("xtmp");
                    let (idx, decls) = self.ext_temps.as_mut().unwrap();
                    decls.push(format!("{} {}; uint8_t df_{} = 0;", cty(&dt), tmp, tmp));
                    let idx = (*idx).min(self.scopes.len() - 1);
                    self.flags.insert(tmp.clone());
                    self.scopes[idx].push(("__ext".into(), dt.clone(), tmp.clone()));
                    format!("({{ {0} = {1}; df_{0} = 1; &{0}; }})", tmp, c)
                } else if self.promote {
                    format!("({{ {0}* __pr = malloc(sizeof({0})); *__pr = {1}; __pr; }})", cty(&t), c)
                } else {
                    format!("(&(({}[1]){{ {} }})[0])", cty(&t), c)
                };
                (code, Ty::Ref(Box::new(t), *m))
            }
            Expr::Deref(x) => {
                let wm = std::mem::replace(&mut self.want_mut, false);
                let (c, t) = self.expr(x, None)?;
                if !wm && self.defer_temps.is_some() && matches!(&**x, Expr::Call(..) | Expr::MCall(..) | Expr::CallE(..)) {
                    let dt = self.deep(&t);
                    if let Ty::Rc(i) = &dt {
                        if !has_var(i) {
                            let tmp = self.fresh("btmp");
                            let glue = self.drop_glue(&tmp, &dt)?;
                            self.defer_temps.as_mut().unwrap().push((format!("{} {}; uint8_t {}_f = 0;", cty(&dt), tmp, tmp), format!("if ({}_f) {{ {}}} ", tmp, glue)));
                            let dc = if matches!(self.resolve(i), Ty::Slice(_) | Ty::Dyn(_)) || unsized_app(i) { tmp.clone() } else { format!("(*{})", tmp) };
                            return Ok((format!("({{ {0} = {1}; {0}_f = 1; {2}; }})", tmp, c, dc), (**i).clone()));
                        }
                    }
                }
                if let Ty::Named(n) | Ty::App(n, _) = self.resolve(&t) {
                    // a user Deref / DerefMut impl: *x is *x.deref() (or *x.deref_mut() where the place is written)
                    if self.g.impls.contains(&(n.clone(), "Deref".into())) {
                        let m = if wm && self.resolve_method(&self.resolve(&t), "deref_mut")?.is_some() { "deref_mut" } else { "deref" };
                        let call = Expr::MCall(x.clone(), m.into(), vec![], vec![]);
                        let (dc, dt) = self.expr(&call, None)?;
                        if let Ty::Ref(i, _) = self.resolve(&dt) {
                            if matches!(self.resolve(&i), Ty::Slice(_)) {
                                return Ok((dc, *i)); // [T] shares the representation of &[T]
                            }
                            return Ok((format!("(*{})", dc), *i));
                        }
                    }
                }
                match self.resolve(&t) {
                    // `[T]` shares the fat representation of `&[T]`
                    Ty::Ref(i, _) | Ty::Ptr(i, _) | Ty::Rc(i) if matches!(self.resolve(&i), Ty::Slice(_)) => (c, *i),
                    // a trait object behind a raw pointer is used through its fat pointer
                    Ty::Ptr(i, _) | Ty::Rc(i) if matches!(self.resolve(&i), Ty::Dyn(_)) => (c, *i),
                    Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Ptr(i, _) if unsized_app(&self.deep(&i)) => (c, *i),
                    Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Ptr(i, _) => (format!("(*{})", c), *i),
                    Ty::String => (format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c), Ty::Str), // *String: str
                    Ty::Vec(e) => {
                        // *Vec / *Box<[T]>: the [T] value (its fat pointer)
                        let st = Ty::Ref(Box::new(Ty::Slice(e.clone())), true);
                        self.use_ty(&st);
                        (format!("({{ __auto_type __dv = &({}); ({}){{ __dv->p, __dv->len }}; }})", c, cty(&st)), Ty::Slice(e))
                    }
                    t @ (Ty::FnBox(..) | Ty::FnPtr(..)) => (c, t), // (*boxed_fn)(x): the same callable
                    Ty::Str => (c, Ty::Str),
                    Ty::Var(_) => return Err("type annotations needed before dereferencing".into()),
                    t => return Err(format!("cannot dereference {}", show(&self.deep(&t)))),
                }
            }
            Expr::Cast(x, Ty::App(tf, targs)) if tf == "<turbofish>" => {
                let Expr::Var(n) = &**x else { unreachable!() };
                // std generic functions as values: size_of::<T> etc.
                let short = n.trim_start_matches("std::").trim_start_matches("core::").trim_start_matches("mem::");
                if matches!(short, "size_of" | "align_of") && !self.g.funcs.contains_key(n.as_str()) {
                    // a function item with nothing captured: zero-sized fn item unless coerced to fn()
                    let call = Expr::Call(n.clone(), targs.clone(), vec![]);
                    let arg_s = targs.first().map(|t| rust_type_name(self.g, &self.deep(&self.src_ty(t)))).unwrap_or_default();
                    let tag = if matches!(expect.map(|e| self.resolve(e)), Some(Ty::FnPtr(_, _, whr)) if whr < crate::syntax::FN_ITEM_BIT) {
                        0
                    } else {
                        crate::syntax::intern_fn_item(format!("core::mem::{}<{}>", short, arg_s))
                    };
                    let fp = Ty::FnPtr(vec![], Box::new(Ty::Int("usize")), tag);
                    return self.expr_coerce(&Expr::Closure(vec![], Box::new(call)), &fp);
                }
                // a user generic function with explicit type arguments
                if let Some(f) = self.g.funcs.get(&self.norm(n)) {
                    if !f.generics.is_empty() && f.self_kind.is_none() {
                        let nn = self.norm(n);
                        let own = targ_offset(f, targs.len());
                        let gargs: Vec<Ty> = f.generics.iter().map(|_| self.new_var()).collect();
                        for (k, ta) in targs.iter().enumerate() {
                            let ta = self.src_ty(ta);
                            if let Some(v) = gargs.get(own + k) {
                                self.unify(v, &ta, "type argument")?;
                            }
                        }
                        let map: HashMap<String, Ty> = f.generics.iter().cloned().zip(gargs.iter().cloned()).collect();
                        let ps: Vec<Ty> = f.params.iter().map(|p| self.norm_ty(&subst(&p.1, &map))).collect();
                        let ft = Ty::FnPtr(ps, Box::new(self.norm_ty(&subst(&f.ret, &map))), 0);
                        if let Some(e) = expect {
                            let _ = self.unify(e, &ft, "function value");
                        }
                        self.use_ty(&ft);
                        let cname = self.request(&nn, &gargs);
                        return Ok((cname, ft));
                    }
                }
                let hint = self.turbofish_hint(n, targs);
                if let Some(fp @ Ty::FnPtr(..)) = expect.map(|e| self.resolve(e)) {
                    let Ty::FnPtr(ref fps, _, _) = fp else { unreachable!() };
                    let v = self.var(n, Some(&fp)).or_else(|_| {
                        let ps: Vec<(Pat, Option<Ty>)> = (0..fps.len()).map(|i| (Pat::Bind(format!("__fa{}", i)), Some(fps[i].clone()))).collect();
                        let call = Expr::Call(n.clone(), targs.clone(), (0..fps.len()).map(|i| Expr::Var(format!("__fa{}", i))).collect());
                        self.expr_coerce(&Expr::Closure(ps, Box::new(call)), &fp)
                    })?;
                    if let (Some(h), Ty::FnPtr(_, vr, _)) = (hint, self.resolve(&v.1)) {
                        let _ = self.unify(&h, &vr, "value");
                    }
                    return Ok(v);
                }
                match hint {
                    Some(h) => {
                        let (c, t) = self.var(n, Some(&h))?;
                        self.unify(&h, &t, "value")?;
                        (c, t)
                    }
                    None => self.var(n, expect)?,
                }
            }
            Expr::Cast(x, t) => {
                let t = self.src_ty(t);
                // `e as _` where a raw pointer is expected
                let t = match (self.resolve(&t), expect.map(|e| self.resolve(e))) {
                    (Ty::Var(_), Some(e @ Ty::Ptr(..))) => e,
                    // `e as _` where a number of a known type is expected (`const X: c_int = Y as _;`)
                    (Ty::Var(_), Some(e @ (Ty::Int(_) | Ty::Float(_)))) if !matches!(e, Ty::Int(n) if n.starts_with('?')) => e,
                    _ => t,
                };
                // `as *const T` / `as *mut T`: the pointer cast rules, giving a raw pointer
                if let Ty::Ptr(i, m) = self.resolve(&t) {
                    let ex = match expect.map(|e| self.resolve(e)) {
                        Some(Ty::Ptr(a, mm)) | Some(Ty::Ref(a, mm)) => Some(Ty::Ref(a, mm)),
                        _ => None,
                    };
                    let (c, rt) = self.expr(&Expr::Cast(x.clone(), Ty::Ref(i, m)), ex.as_ref())?;
                    let rt = match self.resolve(&rt) {
                        Ty::Ref(a, mm) => Ty::Ptr(a, mm),
                        o => o,
                    };
                    return Ok((c, rt));
                }
                // `rc as Rc<_>` / `weak as Weak<dyn Tr>`: the coercion a typed binding does (the hole comes from the context)
                if let Ty::Rc(ti) | Ty::Weak(ti) = self.raw(&t) {
                    let is_weak = matches!(self.raw(&t), Ty::Weak(_));
                    if matches!(self.raw(&ti), Ty::Var(_)) {
                        if let Some(e) = expect {
                            if let Ty::Rc(ei) | Ty::Weak(ei) | Ty::Ref(ei, _) = self.raw(e) {
                                let _ = self.unify(&ti, &ei, "cast");
                            }
                        }
                    }
                    let inner = Box::new(self.deep(&ti));
                    let t = if is_weak { Ty::Weak(inner) } else { Ty::Rc(inner) };
                    return self.expr_coerce(x, &t);
                }
                let unsize = match self.resolve(&t) {
                    Ty::Boxed(i) | Ty::Ref(i, _) | Ty::Rc(i) => matches!(self.resolve(&i), Ty::Dyn(_) | Ty::Slice(_)) || unsized_app(&self.deep(&i)),
                    Ty::FnPtr(..) | Ty::FnBox(..) | Ty::Vec(_) | Ty::Var(_) => true,
                    Ty::Named(_) | Ty::App(..) | Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..) | Ty::String => true,
                    _ => false,
                };
                // a slice pointer cast to another slice pointer type reinterprets it (handled below), it is not a coercion
                let slice_to_slice = matches!(self.resolve(&t), Ty::Ref(ref i, _) if matches!(self.resolve(i), Ty::Slice(_)))
                    && match self.peek_ty(x).map(|f| self.resolve(&f)) {
                        Some(Ty::Str) => true,
                        Some(Ty::Ref(ref i, _) | Ty::Ptr(ref i, _)) => matches!(self.resolve(i), Ty::Slice(_)),
                        _ => false,
                    };
                let unsize = unsize && !slice_to_slice;
                // a raw pointer operand: unsizing (*const [T; N] as *const [T], *const T as *const dyn Tr) where that
                // coercion exists, the pointer cast rules below otherwise
                let mut pre: Option<(String, Ty)> = None;
                if matches!(self.resolve(&t), Ty::Ref(..)) {
                    if let Some(Ty::Ptr(a, pm)) = self.peek_ty(x) {
                        let (c, _) = self.expr(x, None)?;
                        let from = Ty::Ref(a, pm);
                        if unsize && self.deep(&from) != self.deep(&t) {
                            if let Some(cc) = self.coerce(&c, &from, &t) {
                                return Ok((cc, t.clone()));
                            }
                        }
                        pre = Some((c, Ty::Ptr(Box::new(match from { Ty::Ref(a, _) => *a, _ => unreachable!() }), pm)));
                    }
                }
                let unsize = unsize && pre.is_none();
                if unsize {
                    // `x as Box<dyn Tr>` / `&x as &dyn Tr` / `f as fn(A) -> R`: the same coercion a typed binding does
                    return self.expr_coerce(x, &t);
                }
                // `&string as &str`: a cast may do what a coercion does
                if matches!(self.resolve(&t), Ty::Str) {
                    if let Some(Ty::Ref(i, _)) = self.peek_ty(x).map(|f| self.resolve(&f)) {
                        if matches!(self.resolve(&i), Ty::String) {
                            return self.expr_coerce(x, &t);
                        }
                    }
                }
                let (c, from) = match pre {
                    Some(p) => p,
                    None => self.expr(x, None)?,
                };
                // a raw pointer source casts like a pointer (its address is the value)
                let from_ptr = matches!(self.resolve(&from), Ty::Ptr(..));
                let from = match self.resolve(&from) {
                    Ty::Ptr(a, m) => Ty::Ref(a, m),
                    f => f,
                };
                // `p as *const T as usize`: the inner cast made a raw pointer, its address is the value
                let raw_src = from_ptr || matches!(&**x, Expr::Cast(_, Ty::Ref(..) | Ty::Ptr(..)));
                let (c, from) = if matches!(t, Ty::Ref(..)) || matches!(self.resolve(&from), Ty::Ref(..)) && t.is_int() && (raw_src || !matches!(self.resolve(&from), Ty::Ref(ref i, _) if i.is_num())) { (c, self.resolve(&from)) } else { self.deref_code(&c, &from) };
                let from = if is_flex(&from) {
                    // only u8 casts to char: a literal cast to char is a u8
                    let k = if matches!(t, Ty::Char) { "u8" } else { "i32" };
                    self.unify(&Ty::Int(k), &from, "cast")?;
                    Ty::Int(k)
                } else {
                    from
                };
                // `as *const _`: the inferred parts come from the operand
                if has_var(&self.deep(&t)) {
                    if let Some(e) = expect {
                        if self.fits(&t, e) {
                            let _ = self.unify(&t, e, "cast");
                        }
                    }
                }
                // a raw pointer cast to `*const _` with nothing expected: later uses decide the pointee
                if let (Ty::Ref(ti, _), Ty::Ref(..)) = (self.resolve(&t), self.resolve(&from)) {
                    // (only an array reference has a choice: the array or its first element)
                    let open = matches!(self.resolve(&from), Ty::Ref(ref fi, _) if matches!(self.resolve(fi), Ty::Array(..) | Ty::Var(_)));
                    if matches!(self.resolve(&ti), Ty::Var(_)) && expect.is_none() && (open || from_ptr) {
                        self.cast_defaults.push((t.clone(), from.clone()));
                        return Ok((format!("(({})({}))", cty(&t), c), t.clone()));
                    }
                }
                if has_var(&self.deep(&t)) {
                    if self.fits(&t, &from) {
                        self.unify(&t, &from, "cast")?;
                    } else if from == Ty::Str {
                        self.unify(&t, &Ty::Ref(Box::new(Ty::Int("u8")), false), "cast")?;
                    }
                }
                let t = self.deep(&t);
                // a cast to the type the value already has
                if !has_var(&self.deep(&from)) && self.deep(&from) == self.deep(&t) && !matches!(self.resolve(&from), Ty::Int(_) | Ty::Float(_)) {
                    return Ok((c, t.clone()));
                }
                // `as` also performs the implicit coercions (&T as &dyn Trait, &Vec<T> as &[T], ...)
                if matches!((&from, &t), (Ty::Ref(..), Ty::Ref(..)) | (Ty::Boxed(_), Ty::Boxed(_))) && !self.fits(&t, &from) {
                    if let Some(cc) = self.coerce(&c, &from, &t) {
                        return Ok((cc, t.clone()));
                    }
                    if let (Ty::Ref(a, _) | Ty::Boxed(a), Ty::Ref(b, _) | Ty::Boxed(b)) = (&from, &t) {
                        if let Ty::Dyn(tr) = &**b {
                            if matches!(self.resolve(a), Ty::Dyn(_)) {
                                return Err(format!("trait object upcasting to dyn {} is not supported yet", tr));
                            }
                            self.vtable(tr, a)?;
                        }
                    }
                }
                match (&from, &t) {
                    (Ty::Float(_), Ty::Int(n)) => {
                        let (lo, hi) = match *n {
                            "i8" => ("-128", "127"),
                            "i16" => ("-32768", "32767"),
                            "i32" => ("-2147483648.0", "2147483647.0"),
                            "i64" | "isize" => ("-9223372036854775808.0", "9223372036854775807.0"),
                            "u8" => ("0", "255"),
                            "u16" => ("0", "65535"),
                            "u32" => ("0", "4294967295.0"),
                            _ => ("0", "18446744073709551615.0"),
                        };
                        (format!("FL_SAT({}, {}, {}, {})", ity(n), lo, hi, c), t.clone())
                    }
                    (Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char, Ty::Int(_) | Ty::Float(_)) => (format!("(({})({}))", cty(&t), c), t.clone()),
                    (Ty::Int("u8"), Ty::Char) => (format!("((uint32_t)({}))", c), Ty::Char),
                    (Ty::FnPtr(..), Ty::FnPtr(..)) => {
                        self.unify(&t, &from, "cast")?;
                        (c, t.clone())
                    }
                    (Ty::FnPtr(..), Ty::Int(_)) => (format!("(({})(uintptr_t)({}))", cty(&t), c), t.clone()),
                    // a function pointer cast to a thin raw pointer: its address
                    (Ty::FnPtr(..), Ty::Ref(ti, _)) if !matches!(self.resolve(ti), Ty::Slice(_) | Ty::Dyn(_) | Ty::Str) => {
                        if matches!(self.resolve(ti), Ty::Var(_)) {
                            self.unify(ti, &Ty::Unit, "cast")?;
                        }
                        self.use_ty(&t);
                        (format!("(({})(uintptr_t)({}))", cty(&t), c), t.clone())
                    }
                    (Ty::Ref(a, _) | Ty::Boxed(a), Ty::Ref(b, _) | Ty::Boxed(b)) if matches!(**b, Ty::Dyn(_)) && !matches!(self.resolve(a), Ty::Dyn(_)) => {
                        // `x as &dyn Trait`
                        let c2 = self.coerce(&c, &from, &t).ok_or_else(|| format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t)))?;
                        (c2, t.clone())
                    }
                    (Ty::Str, Ty::Str) => (c, t.clone()),
                    // slice pointer <-> str pointer keeps both address and length metadata
                    (Ty::Ref(fi, _), Ty::Str) if matches!(self.resolve(fi), Ty::Slice(_)) => {
                        (format!("({{ __typeof__({0}) __sc = {0}; (fl_str){{ (const char*)__sc.p, __sc.len }}; }})", c), Ty::Str)
                    }
                    (Ty::Str, Ty::Ref(ti, _)) if matches!(self.resolve(ti), Ty::Slice(_)) => {
                        let Ty::Slice(te) = self.resolve(ti) else { unreachable!() };
                        self.use_ty(&t);
                        (format!("({{ fl_str __sc = {0}; ({1}){{ ({2}*)__sc.p, __sc.len }}; }})", c, cty(&t), cty(&te)), t.clone())
                    }
                    (Ty::Ref(fi, _), Ty::Ref(ti, _)) if matches!(self.resolve(ti), Ty::Slice(_) | Ty::Dyn(_)) && self.deep(fi) == self.deep(ti) => (c, t.clone()),
                    // a slice pointer to another element type keeps the address and the length
                    (Ty::Ref(fi, _), Ty::Ref(ti, _)) if matches!((self.resolve(fi), self.resolve(ti)), (Ty::Slice(_), Ty::Slice(_))) => {
                        let Ty::Slice(te) = self.resolve(ti) else { unreachable!() };
                        self.use_ty(&t);
                        (format!("({{ __typeof__({0}) __sc = {0}; ({1}){{ ({2}*)__sc.p, __sc.len }}; }})", c, cty(&t), cty(&te)), t.clone())
                    }
                    // fat pointers: a slice or trait object cast to a thin pointer keeps the data pointer
                    (Ty::Ref(fi, _), Ty::Ref(ti, _)) if matches!(self.resolve(fi), Ty::Slice(_) | Ty::Dyn(_)) && !matches!(self.resolve(ti), Ty::Slice(_) | Ty::Dyn(_)) => {
                        let fld = if matches!(self.resolve(fi), Ty::Slice(_)) { "p" } else { "d" };
                        (format!("(({})({}).{})", cty(&t), c, fld), t.clone())
                    }
                    // pointers to unsized structs: another struct with the same kind of tail keeps the metadata, a thin
                    // pointer keeps the address
                    (Ty::Ref(fi, _), Ty::Ref(ti, _)) if unsized_app(&self.deep(fi)) => {
                        let (df, dt) = (self.deep(fi), self.deep(ti));
                        self.use_ty(&t);
                        let tmp = self.fresh("fp");
                        let src = format!("__auto_type {} = {};", tmp, c);
                        if unsized_elem(&df).is_some() && unsized_elem(&dt).is_some() {
                            (format!("({{ {} (({}){{ (struct {}*){}.p, {}.len }}); }})", src, cty(&t), unsized_store(&dt), tmp, tmp), t.clone())
                        } else if unsized_dyn(&df).is_some() && unsized_dyn(&dt).is_some() {
                            (format!("({{ {} (({}){{ {}.p, {}.vt, {}.al }}); }})", src, cty(&t), tmp, tmp, tmp), t.clone())
                        } else if let (Some(_), Ty::Slice(te)) = (unsized_elem(&df), &dt) {
                            (format!("({{ {} (({}){{ ({}*){}.p, {}.len }}); }})", src, cty(&t), cty(te), tmp, tmp), t.clone())
                        } else if !unsized_app(&dt) && !matches!(dt, Ty::Slice(_) | Ty::Dyn(_) | Ty::Str) {
                            (format!("(({})({}).p)", cty(&t), c), t.clone())
                        } else {
                            return Err(format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t)));
                        }
                    }
                    (Ty::Ref(fi, _), Ty::Ref(ti, _)) if matches!(self.resolve(ti), Ty::Slice(_) | Ty::Dyn(_)) && std::mem::discriminant(&self.resolve(fi)) != std::mem::discriminant(&self.resolve(ti)) => {
                        return Err(format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t)));
                    }
                    (Ty::Int(_), Ty::Ref(ti, _)) if matches!(self.resolve(ti), Ty::Slice(_) | Ty::Dyn(_)) => {
                        return Err(format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t)));
                    }
                    (Ty::Str, Ty::Ref(ti, _)) if matches!(self.resolve(ti), Ty::Dyn(_)) => {
                        return Err(format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t)));
                    }
                    (Ty::Str, Ty::Ref(..)) => {
                        let t = self.resolve(&t);
                        (format!("(({})(({}).p))", cty(&t), c), t)
                    }
                    (Ty::Ref(..) | Ty::Int(_), Ty::Ref(..)) => {
                        // `as *const _`: the pointee comes from the source pointer
                        if let (Ty::Ref(fi, _), Ty::Ref(ti, _)) = (&from, &t) {
                            if matches!(self.resolve(ti), Ty::Var(_)) {
                                self.unify(ti, fi, "cast")?;
                            }
                        }
                        let t = self.resolve(&t);
                        (format!("(({})({}))", cty(&t), c), t)
                    }
                    (Ty::Str, Ty::Int(_)) => (format!("(({})(uintptr_t)(({}).p))", cty(&t), c), t.clone()),
                    (Ty::Ref(..), Ty::Int(_)) => (format!("(({})(uintptr_t)({}))", cty(&t), c), t.clone()),
                    (Ty::Named(n), Ty::Int(_)) if self.g.enums.get(n).map_or(false, |v| v.variants.iter().all(|x| x.1.is_empty())) => {
                        let d = &self.g.enums[n].discrs;
                        if enum_int_tag(self.g, n).is_some() || d.iter().enumerate().all(|(k, v)| *v == k as i64) {
                            (format!("(({})({}).tag)", cty(&t), c), t.clone())
                        } else {
                            let tbl: Vec<String> = d.iter().map(|v| format!("{}LL", v)).collect();
                            (format!("(({})((int64_t[]){{ {} }})[({}).tag])", cty(&t), tbl.join(", "), c), t.clone())
                        }
                    }
                    (Ty::FnPtr(..), Ty::FnPtr(..)) if self.fits(&t, &from) => {
                        self.unify(&t, &from, "cast")?;
                        (c, t.clone())
                    }
                    (Ty::FnPtr(..), Ty::Int(_)) => (format!("(({})(uintptr_t)({}))", cty(&t), c), t.clone()),
                    // `&string as &str` (deref coercion written as a cast)
                    (Ty::String, Ty::Str) => (format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c), Ty::Str),
                    (Ty::Ref(i, _), Ty::Str) if matches!(self.resolve(i), Ty::String) => (format!("({{ fl_string* __fs = {}; (fl_str){{ __fs->p, __fs->len }}; }})", c), Ty::Str),
                    _ => match self.coerce(&c, &from, &t) {
                        Some(cc) => (cc, t.clone()),
                        None => return Err(format!("cannot cast {} as {}", show(&self.deep(&from)), show(&t))),
                    },
                }
            }
            Expr::Print(kind, fmt, args) => self.print(*kind, fmt, args)?,
            Expr::Macro(name, args) if name == "__track" => {
                // calling a #[track_caller] function: leave the location for it, put the previous one back after
                if let Expr::Index(base, _) = &args[0] {
                    // `a[i]`: tracked when it is a user Index impl (the place it yields stays a place)
                    let user = match self.peek_ty(base).map(|t| t.deref_all().clone()) {
                        Some(Ty::Named(n) | Ty::App(n, _)) => self.g.impls.contains(&(n.clone(), "Index".into())),
                        _ => false,
                    };
                    if !user {
                        return self.expr(&args[0], expect);
                    }
                    let (lc, _) = self.expr(&args[1], None)?;
                    let wm = self.want_mut;
                    let (c, t) = self.expr(&args[0], expect)?;
                    self.want_mut = wm;
                    if matches!(self.resolve(&t), Ty::Unit) {
                        return Ok((format!("({{ void* __sv = fl_caller_loc; fl_caller_loc = (void*){}; {}; fl_caller_loc = __sv; }})", lc, c), t));
                    }
                    if matches!(self.resolve(&t), Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) || !c.starts_with("(*") {
                        return Ok((c, t));
                    }
                    let tmp = self.fresh("tr");
                    return Ok((format!("(*({{ void* __sv = fl_caller_loc; fl_caller_loc = (void*){}; {}* {} = &{}; fl_caller_loc = __sv; {}; }}))", lc, self.cty_late(&t), tmp, c, tmp), t));
                }
                let (lc, _) = self.expr(&args[1], None)?;
                let (c, t) = self.expr(&args[0], expect)?;
                let rt = self.resolve(&t);
                if matches!(rt, Ty::Unit | Ty::Never) {
                    (format!("({{ void* __sv = fl_caller_loc; fl_caller_loc = (void*){}; {}; fl_caller_loc = __sv; }})", lc, c), t)
                } else {
                    let tmp = self.fresh("tr");
                    (format!("({{ void* __sv = fl_caller_loc; fl_caller_loc = (void*){}; {} {} = {}; fl_caller_loc = __sv; {}; }})", lc, self.cty_late(&t), tmp, c, tmp), t)
                }
            }
            Expr::Macro(name, args) => self.mac(name, args)?,
            Expr::VecLit(xs) => self.vec_lit(xs, expect)?,
            Expr::VecRep(x, n) => self.vec_rep(x, n, expect)?,
            Expr::Format(fmt, args) => {
                let parts = self.format(fmt, args, "__ms")?;
                (format!("({{ char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); (fl_string){{ __mb, __ml, __ml + 1 }}; }})", parts.join(" ")), Ty::String)
            }
            Expr::Write(target, nl, fmt, args) => {
                let (tc, tt) = self.expr(target, None)?;
                let mut f = fmt.clone();
                if *nl {
                    f.push('\n');
                }
                let rt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("FmtError".into())));
                self.use_ty(&rt);
                match self.resolve(&tt) {
                    Ty::Ref(i, _) if matches!(*i, Ty::Formatter) => {
                        let parts = self.format(&f, args, "__wf")?;
                        (format!("({{ FILE* __wf = {}; {} ({}){{ .tag = 0 }}; }})", tc, parts.join(" "), cty(&rt)), rt)
                    }
                    // io::Write::write_fmt on a std stream: an io::Result (whose error is an io::Error, `.kind()`-able)
                    Ty::Named(n) if crate::ext::std_stream(&n).is_some() => {
                        let parts = self.format(&f, args, crate::ext::std_stream(&n).unwrap())?;
                        let irt = Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("IoError".into())));
                        self.use_ty(&irt);
                        (format!("({{ {} ({}){{ .tag = 0 }}; }})", parts.join(" "), cty(&irt)), irt)
                    }
                    Ty::String if is_lvalue(target) => {
                        let parts = self.format(&f, args, "__ms")?;
                        (format!("({{ fl_string* __ws = &{}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); fl_str_push_str(__ws, __mb, __ml); free(__mb); ({}){{ .tag = 0 }}; }})", tc, parts.join(" "), cty(&rt)), rt)
                    }
                    Ty::Ref(i, true) if matches!(self.resolve(&i), Ty::String) => {
                        let parts = self.format(&f, args, "__ms")?;
                        (format!("({{ fl_string* __ws = {}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); fl_str_push_str(__ws, __mb, __ml); free(__mb); ({}){{ .tag = 0 }}; }})", tc, parts.join(" "), cty(&rt)), rt)
                    }
                    Ty::Ref(i, _) | Ty::Boxed(i) if matches!(self.resolve(&i), Ty::Dyn(ref d) if d == "Write") => {
                        // a dyn io::Write: format, then hand the bytes to the object's write entry
                        let parts = self.format(&f, args, "__ms")?;
                        (format!("({{ fl_dyn __dw = {}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); ((size_t (*)(void*, const uint8_t*, size_t))__dw.vt[0])(__dw.d, (const uint8_t*)__mb, __ml); free(__mb); ({}){{ .tag = 0 }}; }})", tc, parts.join(" "), cty(&rt)), rt)
                    }
                    // a user fmt::Write (`impl fmt::Write for Bar { fn write_str }`): the formatted text goes to write_str
                    t0 @ (Ty::Ref(_, true) | Ty::Named(_) | Ty::App(..)) if {
                        let it = match &t0 { Ty::Ref(i, _) => self.resolve(i), t => t.clone() };
                        matches!(it, Ty::Named(_) | Ty::App(..)) && (matches!(t0, Ty::Ref(..)) || is_lvalue(target)) && self.resolve_method(&it, "write_str").ok().flatten().is_some()
                    } => {
                        let (it, tc) = match &t0 { Ty::Ref(i, _) => (self.resolve(i), tc), t => (t.clone(), format!("(&{})", tc)) };
                        let (fname_, gargs) = self.resolve_method(&it, "write_str")?.unwrap();
                        let cname = self.request(&fname_, &gargs);
                        let ret = self.g.funcs.get(&fname_).map(|f| f.ret.clone()).unwrap_or(rt.clone());
                        let ret = self.src_ty(&ret);
                        self.use_ty(&ret);
                        let parts = self.format(&f, args, "__ms")?;
                        (format!("({{ __auto_type __wt = {0}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {1} fclose(__ms); {3} __wr = {2}(__wt, (fl_str){{ __mb, __ml }}); __wr; }})", tc, parts.join(" "), cname, cty(&ret)), ret)
                    }
                    // io::Write for Vec<u8>: the formatted bytes are appended
                    Ty::Ref(i, true) if matches!(self.resolve(&i), Ty::Vec(ref e) if matches!(self.resolve(e), Ty::Int("u8") | Ty::Var(_))) => {
                        if let Ty::Vec(e) = self.resolve(&i) {
                            self.unify(&Ty::Int("u8"), &e, "write!")?;
                        }
                        let vt = Ty::Vec(Box::new(Ty::Int("u8")));
                        self.use_ty(&vt);
                        let parts = self.format(&f, args, "__ms")?;
                        (format!("({{ {3}* __wv = {0}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {1} fclose(__ms); __wv->p = fl_grow(__wv->p, &__wv->cap, __wv->len + __ml, 1); memcpy(__wv->p + __wv->len, __mb, __ml); __wv->len += __ml; free(__mb); ({2}){{ .tag = 0 }}; }})", tc, parts.join(" "), cty(&rt), cty(&vt)), rt)
                    }
                    t => return Err(format!("write! needs a Formatter or &mut String, found {}", show(&self.deep(&t)))),
                }
            }
        })
    }

    pub fn push_loop(&mut self, label: Option<String>, can_value: bool) -> usize {
        self.loop_depth += 1;
        let brk = self.fresh("brk");
        let cont = self.fresh("cont");
        let result = if can_value { Some((self.fresh("lr"), self.new_var())) } else { None };
        let depth = self.scopes.len();
        self.loops.push(LoopCtx { label, brk, cont, result, broke: false, valued: false, depth });
        self.loops.len() - 1
    }

    pub fn pop_loop(&mut self, k: usize) -> LoopCtx {
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.loops.remove(k)
    }

    pub fn find_loop(&self, label: Option<&str>) -> R<usize> {
        match label {
            None => self.loops.iter().rposition(|l| !l.label.as_deref().map_or(false, |x| x.starts_with("blk:"))).ok_or_else(|| "`break`/`continue` outside a loop".into()),
            Some(l) => self.loops.iter().rposition(|x| x.label.as_deref() == Some(l) || x.label.as_deref() == Some(&format!("blk:{}", l))).ok_or_else(|| format!("unknown loop label '{}", l)),
        }
    }

    fn brk(&mut self, label: Option<&str>, val: Option<&Expr>) -> R<(String, Ty)> {
        let k = self.find_loop(label)?;
        self.loops[k].broke = true;
        let target = self.loops[k].brk.clone();
        match val {
            None => {
                let drops = self.exit_drops(self.loops[k].depth)?;
                Ok((format!("({{ {}goto {}; }})", drops, target), Ty::Never))
            }
            Some(v) => {
                let Some((rv, rt)) = self.loops[k].result.clone() else {
                    return Err("`break` with a value only works in `loop`".into());
                };
                let (c, t) = self.expr(v, Some(&rt))?;
                if self.resolve(&t) == Ty::Never {
                    // `break 'a { return x }`: the value never arrives, so it says nothing about the block's type
                    let drops = self.exit_drops(self.loops[k].depth)?;
                    return Ok((format!("({{ {}; {}goto {}; }})", c, drops, target), Ty::Never));
                }
                self.loops[k].valued = true;
                self.unify(&rt, &t, "break value")?;
                // the value is made (and a local it names moved out) before the scopes it leaves end
                self.consume(v, &t);
                let drops = self.exit_drops(self.loops[k].depth)?;
                if matches!(self.resolve(&t), Ty::Unit | Ty::Never) {
                    // `break 'a ()`: nothing to store
                    return Ok((format!("({{ {}; {}goto {}; }})", c, drops, target), Ty::Never));
                }
                Ok((format!("({{ {} = {}; {}goto {}; }})", rv, c, drops, target), Ty::Never))
            }
        }
    }

    pub fn labeled_block(&mut self, label: &str, b: &Block, expect: Option<&Ty>) -> R<(String, Ty)> {
        let k = self.push_loop(Some(format!("blk:{}", label)), true);
        let (bc, bt) = self.block(b, expect)?;
        let ctx = self.pop_loop(k);
        let (v, rt) = ctx.result.clone().unwrap();
        let ty = if ctx.valued { self.join(&rt, &bt, "labeled block")? } else { bt.clone() };
        if matches!(self.resolve(&ty), Ty::Unit | Ty::Never) {
            return Ok((format!("({{ {}; {}: ; }})", bc, ctx.brk), Ty::Unit));
        }
        let set = if self.resolve(&bt) == Ty::Never { format!("{};", bc) } else { format!("{} = {};", v, bc) };
        Ok((format!("({{ {} {}; {} {}: ; {}; }})", cty(&ty), v, set, ctx.brk, v), ty))
    }

    pub fn join(&self, a: &Ty, b: &Ty, what: &str) -> R<Ty> {
        if self.resolve(a) == Ty::Never {
            return Ok(b.clone());
        }
        if self.resolve(b) != Ty::Never {
            self.unify(a, b, what)?;
        }
        Ok(a.clone())
    }

    fn if_tail(&mut self, cc: String, t: &Block, el: Option<&Expr>, expect: Option<&Ty>) -> R<(String, Ty)> {
        let before = self.moved.clone();
        let (tc, tt) = self.block(t, expect)?;
        let after_then = std::mem::replace(&mut self.moved, before);
        // a branch that never finishes (return, break, panic) moves nothing for the code after the `if`
        let then_ends = self.resolve(&tt) != Ty::Never;
        let r = self.if_else(cc, tc, tt, el, expect);
        if then_ends {
            self.moved.extend(after_then);
        }
        r
    }

    fn if_else(&mut self, cc: String, mut tc: String, mut tt: Ty, el: Option<&Expr>, expect: Option<&Ty>) -> R<(String, Ty)> {
        let moved_before_else = self.moved.clone();
        // a wanted unsized reference (`let s: &[T] = if c { &[a, b] } else { &[c] }`): both branches coerce to it
        if let (Some(e), true) = (expect, el.is_some()) {
            if let Ty::Ref(ei, _) = self.resolve(e) {
                if matches!(self.resolve(&ei), Ty::Slice(_) | Ty::Dyn(_)) && self.resolve(&tt) != Ty::Never && !self.fits(e, &tt) {
                    if let Some(c2) = self.coerce(&tc, &tt, e) {
                        tc = c2;
                        tt = self.resolve(e);
                    }
                }
            }
        }
        let (ec, et) = match el {
            Some(x) => {
                let from_then = self.resolve(&tt) != Ty::Never;
                let hint = if !from_then { expect.cloned() } else { Some(tt.clone()) };
                match &hint {
                    Some(h) if !matches!(self.resolve(h), Ty::Unit | Ty::Var(_)) => match self.expr_coerce(x, &h.clone()) {
                        Ok(r) => r,
                        // the else branch may be the more general type (`if c { &s } else { "foo" }`): the then
                        // branch coerces to it
                        Err(e) if from_then && matches!(self.resolve(h), Ty::Ref(..)) => {
                            let (ec, et) = self.expr(x, None)?;
                            match self.coerce(&tc, &tt, &et) {
                                Some(c2) => {
                                    tc = c2;
                                    tt = et.clone();
                                    (ec, et)
                                }
                                None => return Err(e),
                            }
                        }
                        Err(e) => return Err(e),
                    },
                    _ => self.expr(x, hint.as_ref())?,
                }
            }
            None => ("({ })".into(), Ty::Unit),
        };
        if el.is_none() && !matches!(self.resolve(&tt), Ty::Unit | Ty::Never) {
            return Err(format!("`if` without `else` must have type (), found {}", show(&self.deep(&tt))));
        }
        if el.is_some() && (self.resolve(&et) == Ty::Never || el.map_or(false, always_diverges)) {
            self.moved = moved_before_else;
        }
        let ty = self.join(&tt, &et, "if/else branches")?;
        Ok(if matches!(self.resolve(&ty), Ty::Unit | Ty::Never) {
            (format!("({{ if ({}) {{ {}; }} else {{ {}; }} }})", cc, tc, ec), ty)
        } else {
            let v = self.fresh("if");
            let set = |x: &Self, c: &str, t: &Ty| if x.resolve(t) == Ty::Never { format!("{};", c) } else { format!("{} = {};", v, c) };
            let (s1, s2) = (set(self, &tc, &tt), set(self, &ec, &et));
            (format!("({{ {} {}; if ({}) {{ {} }} else {{ {} }} {}; }})", cty(&ty), v, cc, s1, s2, v), ty)
        })
    }

    // an associated const evaluated here, with Self and the impl's generics bound from the owner type
    pub fn inline_const(&mut self, full: &str, owner: Option<Ty>) -> Option<R<(String, Ty)>> {
        let (ct, e, ig, target) = self.g.inline_consts.get(full)?.clone();
        if self.const_depth > 16 {
            return Some(Err(format!("associated const {} refers to itself", full)));
        }
        let owner = owner.unwrap_or_else(|| {
            let seg = full.split("::").next().unwrap_or("");
            self.path_type(seg, &[], None).unwrap_or_else(|| target.clone())
        });
        let mut map: HashMap<String, Ty> = HashMap::new();
        crate::ext::match_ty(&target, &owner, &mut map);
        if std::env::var_os("FLINT_CONST_DEBUG").is_some() {
            eprintln!("inline_const {} owner={:?} target={:?} ig={:?} map={:?} self={:?}", full, self.deep(&owner), target, ig, map, self.sub.get("Self").map(|t| self.deep(t)));
        }
        let saved = self.sub.clone();
        // `Self::L` inside a method of the same impl: the owner's arguments are still open, but this instance has the
        // impl's generics bound already (`One::g::<V32>` has V = V32)
        let open = |x: &Self, t: Option<&Ty>| t.map_or(true, |t| matches!(x.resolve(t), Ty::Var(_)));
        if ig.iter().all(|g| open(self, map.get(g)) && self.sub.get(g).map_or(false, |t| !matches!(self.resolve(t), Ty::Var(_) | Ty::Param(_)))) {
            for g in &ig {
                let bound = self.sub[g].clone();
                if let Some(v) = map.get(g).cloned() {
                    let _ = self.unify(&v, &bound, "const");
                }
                map.insert(g.clone(), bound);
            }
        }
        for g in &ig {
            let v = map.get(g).cloned().unwrap_or_else(|| self.new_var());
            self.sub.insert(g.clone(), v);
        }
        self.sub.insert("Self".into(), owner.clone());
        self.const_depth += 1;
        let ct = subst(&ct, &self.sub);
        let r = self.expr_coerce(&e, &ct);
        self.const_depth -= 1;
        self.sub = saved;
        Some(r.map_err(|m| format!("in const {}: {}", full, m)))
    }

    // an integer constant expression evaluated here (array lengths that depend on generics and associated consts)
    pub fn const_int(&self, e: &Expr) -> Option<i128> {
        self.const_int_env(e, &self.sub, 0)
    }

    fn const_int_env(&self, e: &Expr, env: &HashMap<String, Ty>, d: usize) -> Option<i128> {
        if d > 24 {
            return None;
        }
        let ev = |x: &Expr| self.const_int_env(x, env, d + 1);
        match e {
            Expr::Int(t) => t.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().ok(),
            Expr::Bool(b) => Some(*b as i128),
            Expr::Cast(x, _) => ev(x),
            Expr::Block(b) if b.stmts.is_empty() && b.tail.is_some() => ev(b.tail.as_ref().unwrap()),
            Expr::Bin(op, l, r) => {
                let (a, b) = (ev(l)?, ev(r)?);
                Some(match *op {
                    "+" => a.checked_add(b)?,
                    "-" => a.checked_sub(b)?,
                    "*" => a.checked_mul(b)?,
                    "/" if b != 0 => a / b,
                    "%" if b != 0 => a % b,
                    "<<" => a.checked_shl(b as u32)?,
                    ">>" => a.checked_shr(b as u32)?,
                    "&" => a & b,
                    "|" => a | b,
                    "^" => a ^ b,
                    "==" => (a == b) as i128,
                    "!=" => (a != b) as i128,
                    "<" => (a < b) as i128,
                    "<=" => (a <= b) as i128,
                    ">" => (a > b) as i128,
                    ">=" => (a >= b) as i128,
                    "&&" => (a != 0 && b != 0) as i128,
                    "||" => (a != 0 || b != 0) as i128,
                    _ => return None,
                })
            }
            // `b"PaxHeaders/".len()` / `"abc".len()`
            Expr::MCall(r, m, _, a) if m == "len" && a.is_empty() => match &**r {
                Expr::Str(s) => Some(s.len() as i128),
                Expr::Ref(_, x) => match &**x {
                    Expr::Array(v) => Some(v.len() as i128),
                    Expr::Cast(y, _) if matches!(&**y, Expr::Array(v) if v.is_empty()) => Some(0),
                    _ => None,
                },
                _ => None,
            },
            Expr::Un("!", x) => Some((ev(x)? == 0) as i128),
            Expr::Un("-", x) => ev(x)?.checked_neg(),
            // `if Self::COMPRESS { 0 } else { N * 2 }` in an array length
            Expr::If(c, then, els) => {
                if ev(c)? != 0 {
                    if then.stmts.is_empty() { ev(then.tail.as_ref()?) } else { None }
                } else {
                    ev(els.as_ref()?)
                }
            }
            // size_of / align_of in an array length: the type's Rust layout
            Expr::Call(n, targs, args) if args.is_empty() && targs.len() == 1 && (n.ends_with("size_of") || n.ends_with("align_of")) => {
                let t = self.deep(&subst(&targs[0], env));
                let (size, align, _) = rust_layout(&t, self.g)?;
                Some(if n.ends_with("size_of") { size as i128 } else { align as i128 })
            }
            Expr::Call(n, targs, args) if n == "__assoc_const" && targs.len() == 1 && args.len() == 1 => {
                let owner = self.deep(&subst(&targs[0], env));
                let Expr::Var(name) = &args[0] else { return None };
                self.assoc_const_int(&owner, name.rsplit("::").next()?, d)
            }
            Expr::Var(n) => {
                if let Some(Ty::Named(k)) = env.get(n).map(|t| self.resolve(t)) {
                    if let Some(v) = k.strip_prefix('#') {
                        return v.parse().ok();
                    }
                }
                if let Some((o, m)) = n.rsplit_once("::") {
                    if let Some(owner) = env.get(o) {
                        let owner = self.deep(owner);
                        return self.assoc_const_int(&owner, m, d);
                    }
                }
                let normed = self.norm(n);
                // a primitive's own constant (`f64::MAX_10_EXP`) shadows a trait's of the same name, as inherent
                // items do (zmij's FloatTraits defines `const MAX_10_EXP: i32 = Self::MAX_10_EXP;`)
                let prim_owner = n.rsplit_once("::").map_or(false, |(o, _)| matches!(o.trim_start_matches("std::").trim_start_matches("core::"), "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "f32" | "f64"));
                let trait_const = n.rsplit_once("::").map_or(false, |(o, cn)| self.trait_const_on(o, cn));
                if let (true, true, Some((code, _))) = (prim_owner, trait_const, crate::ext::std_const(n)) {
                    let digits: String = code.chars().skip_while(|c| *c != ')').skip(1).filter(|c| c.is_ascii_digit() || *c == '-').collect();
                    if let Ok(v) = digits.parse::<i128>() {
                        return Some(v);
                    }
                }
                if let Some(e) = self.g.const_exprs.get(&normed) {
                    return self.const_int_env(e, &HashMap::new(), d + 1);
                }
                // a std constant (`f64::MAX_10_EXP`, `u8::MAX`): its value is the number in its C spelling
                if let Some((code, _)) = crate::ext::std_const(n) {
                    let digits: String = code.chars().skip_while(|c| *c != ')').skip(1).filter(|c| c.is_ascii_digit() || *c == '-').collect();
                    if let Ok(v) = digits.parse::<i128>() {
                        return Some(v);
                    }
                }
                if let Some((o, m)) = normed.rsplit_once("::") {
                    if self.g.structs.contains_key(o) || self.g.enums.contains_key(o) {
                        return self.assoc_const_int(&Ty::Named(o.to_string()), m, d);
                    }
                    // a trait's const implemented for a primitive (`f64::EXP_MASK`)
                    return self.assoc_const_int(&Ty::Named(o.to_string()), m, d);
                }
                None
            }
            _ => None,
        }
    }

    // `<owner>::NAME` as an integer: the impl's constant with its generics bound from the owner
    fn assoc_const_int(&self, owner: &Ty, m: &str, d: usize) -> Option<i128> {
        let full = format!("{}::{}", crate::syntax::type_key(owner), m);
        if let Some((_, e, ig, target)) = self.g.inline_consts.get(&full) {
            let mut map: HashMap<String, Ty> = HashMap::new();
            crate::ext::match_ty(target, owner, &mut map);
            let mut env: HashMap<String, Ty> = HashMap::new();
            for g in ig {
                if let Some(v) = map.get(g) {
                    env.insert(g.clone(), v.clone());
                }
            }
            env.insert("Self".into(), owner.clone());
            return self.const_int_env(e, &env, d + 1);
        }
        let e = self.g.const_exprs.get(&full)?;
        self.const_int_env(e, &HashMap::new(), d + 1)
    }

    // what a function body's end decides for types nothing else did: `as *const _` takes the operand's pointee,
    // anything still open is () (used for const initializers, which are lowered outside a function)
    pub fn settle_open_types(&mut self) {
        for (t, f) in std::mem::take(&mut self.cast_defaults) {
            if let Ty::Ref(ti, _) = self.resolve(&t) {
                if matches!(self.resolve(&ti), Ty::Var(_)) {
                    let _ = self.unify(&t, &f, "cast");
                }
            }
        }
        let n = *self.tv_n.borrow();
        let mut tv = self.tvars.borrow_mut();
        for id in 1..=n {
            tv.entry(id).or_insert(Ty::Unit);
        }
    }

    // is `owner::name` a trait impl's constant (registered as `owner::Trait::name`), not a module's or inherent one?
    fn trait_const_on(&self, owner: &str, name: &str) -> bool {
        let (pre, suf) = (format!("{}::", owner), format!("::{}", name));
        self.g.consts.keys().any(|k| k.starts_with(&pre) && k.ends_with(&suf) && k.matches("::").count() == 2)
    }

    pub fn var(&mut self, n: &str, expect: Option<&Ty>) -> R<(String, Ty)> {
        if self.lookup(n).is_none() {
            if let Some(base) = unhygiene(n) {
                return self.var(base, expect);
            }
            // a primitive's own constant shadows a trait's of the same name (`f64::MAX_10_EXP`)
            if let Some((o, cn)) = n.rsplit_once("::") {
                if matches!(o.trim_start_matches("std::").trim_start_matches("core::"), "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "f32" | "f64") && self.trait_const_on(o, cn) {
                    if let Some(r) = crate::ext::std_const(n) {
                        return Ok(r);
                    }
                }
            }
        }
        if let Some((t, c)) = self.lookup(n) {
            if self.moved.contains_key(&c) {
                if std::env::var_os("FLINT_DEBUG_STMT").is_some() {
                    return Err(format!("use of moved value: `{}` (moved in {})", n, MOVED_AT.with(|m| m.borrow().get(&c).cloned().unwrap_or_default())));
                }
                return Err(format!("use of moved value: `{}` (it was moved earlier; clone it or borrow it instead)", n));
            }
            return Ok((c, t));
        }
        let normed = self.norm(n);
        let n = normed.as_str();
        // `c_int::MIN`, `std::ffi::c_long::MAX`: the constant of the primitive the C alias is
        if self.lookup(n).is_none() {
            let segs: Vec<&str> = n.split("::").collect();
            if segs.len() >= 2 {
                if let Some(p) = crate::syntax::c_alias_prim(segs[segs.len() - 2]) {
                    if !self.g.structs.contains_key(segs[segs.len() - 2]) {
                        return self.var(&format!("{}::{}", p, segs[segs.len() - 1]), expect);
                    }
                }
            }
        }
        // std::fmt::Error as a value: the unit error a Display impl returns (`Err(fmt::Error)`)
        if matches!(n, "fmt::Error" | "std::fmt::Error" | "core::fmt::Error") && self.lookup(n).is_none() {
            let t = Ty::Named("FmtError".into());
            self.use_ty(&t);
            return Ok((format!("(({}){{ 0 }})", cty(&t)), t));
        }
        // `Self::LOOP_SIZE` (already spelled `One::LOOP_SIZE`) inside an instance of One<V>: Self's arguments bind
        // the impl's generics, so `4 * V::BYTES` sees this instance's V
        let self_owner = n.rsplit_once("::").and_then(|(o, _)| {
            let st = self.sub.get("Self").map(|t| self.deep(t))?;
            (crate::syntax::type_key(&st) == o).then_some(st)
        });
        if let Some(r) = self.inline_const(n, self_owner) {
            return r;
        }
        if let Some(t) = self.g.consts.get(n) {
            return Ok((format!("c_{}", n.replace("::", "__")), t.clone()));
        }
        if let Some(Ty::Named(k)) = self.sub.get(n).map(|t| self.resolve(t)) {
            if !k.starts_with('#') && (self.g.consts.contains_key(&k) || self.g.statics.contains_key(&k)) {
                // a const generic bound to a named constant
                return self.var(&k, expect);
            }
            if k == "true" || k == "false" {
                // a bool const generic
                return Ok(((if k == "true" { "1" } else { "0" }).to_string(), Ty::Bool));
            }
            if let Some(v) = k.strip_prefix('#') {
                // the parameter's declared type is not tracked: the value behaves like an integer literal
                let v = v.to_string();
                return self.int_lit(&v, expect);
            }
        }
        // `V::Mask::first_offset` as a value: the associated type of a generic parameter, settled for this instance
        if let Some((p, rest)) = n.split_once("::") {
            if let Some((a, m)) = rest.split_once("::").filter(|(_, m)| !m.contains("::")) {
                if let Some(pt) = self.sub.get(p).cloned() {
                    let pt = self.deep(&pt);
                    if let Some(at) = self.assoc_of(&pt, a).map(|t| self.deep(&t)) {
                        let full = format!("{}::{}", crate::syntax::type_key(&at), m);
                        if full != n {
                            return self.var(&full, expect);
                        }
                    }
                }
            }
        }
        // T::CONST where T is a generic parameter: the impl's associated const
        if let Some((tn, cn)) = n.split_once("::") {
            if let Some(t) = self.sub.get(tn).cloned() {
                let key = crate::syntax::type_key(&self.deep(&t));
                let full = format!("{}::{}", key, cn);
                if let Some(r) = self.inline_const(&full, Some(self.resolve(&t))) {
                    return r;
                }
                if self.g.funcs.contains_key(&full) && !self.g.consts.contains_key(&full) {
                    return self.var(&full, expect);
                }
                if let Some(ct) = self.g.consts.get(&full) {
                    return Ok((format!("c_{}", full.replace("::", "__")), ct.clone()));
                }
                // a blanket impl's const (`impl<T> Pointable for T { const ALIGN: usize = align_of::<T>(); }`):
                // evaluated with the blanket's parameter bound to this type
                let suffix = format!("::{}", cn);
                let blanket: Option<String> = self.g.inline_consts.iter().find(|(k, v)| k.ends_with(&suffix) && matches!(v.3, Ty::Param(_)) && k.matches("::").count() == 1).map(|(k, _)| k.clone());
                if let Some(bk) = blanket {
                    if let Some(r) = self.inline_const(&bk, Some(self.resolve(&t))) {
                        return r;
                    }
                }
            }
        }
        if let Some(t) = self.g.statics.get(n) {
            return Ok((format!("g_{}", n.replace("::", "__")), t.clone()));
        }
        if !self.g.consts.contains_key(n) && !self.g.statics.contains_key(n) {
            let short = n.trim_start_matches("std::");
            if matches!(short, "time::UNIX_EPOCH" | "UNIX_EPOCH" | "time::SystemTime::UNIX_EPOCH" | "SystemTime::UNIX_EPOCH") {
                let t = Ty::Named("FlSystemTime".into());
                self.use_ty(&t);
                return Ok((format!("(({}){{ .m_us = 0 }})", cty(&t)), t));
            }
            if matches!(short, "env::consts::ARCH" | "consts::ARCH") {
                return Ok(("((fl_str){ FL_ARCH, sizeof(FL_ARCH) - 1 })".into(), Ty::Str));
            }
            if matches!(short, "env::consts::OS" | "consts::OS") {
                return Ok(("((fl_str){ FL_OS, sizeof(FL_OS) - 1 })".into(), Ty::Str));
            }
        }
        if let Some(r) = crate::ext::std_const(n) {
            return Ok(r);
        }
        if n == "None" || n == "Option::None" {
            let t = match expect.map(|t| self.resolve(t)) {
                Some(t @ Ty::Opt(_)) => t,
                _ => Ty::Opt(Box::new(self.new_var())),
            };
            self.use_ty(&t);
            return Ok((opt_none(&cty(&t)), t));
        }
        if let Some((ety, k, fs)) = self.variant(n, expect) {
            if fs.is_empty() {
                self.use_ty(&ety);
                return Ok((format!("(({}){{ .tag = {} }})", cty(&ety), enum_tag(self.g, &self.deep(&ety), k)), ety));
            }
        }
        if let Some(d) = self.g.structs.get(n) {
            if d.fields.is_empty() && d.generics.is_empty() {
                return Ok((format!("((S_{}){{ ._unit = 0 }})", n), Ty::Named(n.into())));
            }
            if d.fields.is_empty() {
                let t = match expect.map(|e| self.resolve(e)) {
                    Some(t @ Ty::App(..)) if matches!(&t, Ty::App(m, _) if m == n) => t,
                    _ => Ty::App(n.into(), d.generics.iter().map(|_| self.new_var()).collect()),
                };
                self.use_ty(&t);
                return Ok((format!("(({}){{ ._unit = 0 }})", cty(&t)), t));
            }
        }
        // `Some` / `Ok` / `Err` used as a function value
        if matches!(n, "Some" | "Option::Some" | "Ok" | "Result::Ok" | "Err" | "Result::Err") {
            let (pt, rt, init) = match n.rsplit("::").next().unwrap() {
                "Some" => {
                    let a = match expect.map(|e| self.resolve(e)) { Some(Ty::FnPtr(ps, _, _)) if ps.len() == 1 => ps[0].clone(), _ => self.new_var() };
                    (a.clone(), Ty::Opt(Box::new(a.clone())), opt_some(&cty(&Ty::Opt(Box::new(a))), "a0"))
                }
                k => {
                    let (o, e) = match expect.map(|e| self.resolve(e)) { Some(Ty::FnPtr(_, r, _)) => match self.resolve(&r) { Ty::Res(o, e) => (*o, *e), _ => (self.new_var(), self.new_var()) }, _ => (self.new_var(), self.new_var()) };
                    let ok = k == "Ok";
                    (if ok { o.clone() } else { e.clone() }, Ty::Res(Box::new(o.clone()), Box::new(e.clone())), format!("({}){{ {} }}", cty(&Ty::Res(Box::new(o), Box::new(e))), if ok { ".tag = 0, .u.ok = a0" } else { ".tag = 1, .u.err = a0" }))
                }
            };
            let t = Ty::FnPtr(vec![pt.clone()], Box::new(rt.clone()), 0);
            self.use_ty(&t);
            self.use_ty(&rt);
            let name = format!("fl_ctor_{}_{}", n.rsplit("::").next().unwrap(), mangle(&t));
            if self.helper_done.insert(name.clone()) {
                self.helper_bodies.push(format!("#ifndef HC_{0}\n#define HC_{0}\nstatic {1} {0}({2} a0) {{ return {3}; }}\n#endif\n", name, cty(&rt), fty(&pt), init));
            }
            return Ok((name, t));
        }
        // a tuple struct or tuple variant constructor used as a function value
        let ctor_expect_ret = match expect.map(|e| self.resolve(e)) {
            Some(Ty::FnPtr(_, r, _)) => Some(*r),
            _ => None,
        };
        let ctor: Option<(Ty, Vec<Ty>, String)> = if let Some(d) = self.g.structs.get(n).filter(|d| d.tuple && !d.fields.is_empty()) {
            let rt = if d.generics.is_empty() {
                Ty::Named(n.to_string())
            } else {
                match ctor_expect_ret.as_ref().map(|r| self.resolve(r)) {
                    Some(t @ Ty::App(..)) if matches!(&t, Ty::App(m, _) if m == n) => t,
                    _ => Ty::App(n.to_string(), d.generics.iter().map(|_| self.new_var()).collect()),
                }
            };
            let fs = struct_fields(self.g, &rt).map(|x| x.0).unwrap_or_default();
            Some((rt, fs.into_iter().map(|f| f.1).collect(), String::new()))
        } else if let Some((ety, k, fs)) = self.variant(n, ctor_expect_ret.as_ref()).filter(|(_, _, fs)| !fs.is_empty()) {
            Some((ety, fs.iter().map(|f| f.1.clone()).collect(), format!("{}|{}", k, n.rsplit("::").next().unwrap())))
        } else {
            None
        };
        if let Some((rt, ps, var)) = ctor {
            let t = Ty::FnPtr(ps.clone(), Box::new(rt.clone()), 0);
            self.use_ty(&t);
            self.use_ty(&rt);
            let name = format!("fl_ctor_{}_{}", n.replace("::", "__"), mangle(&t));
            if self.helper_done.insert(name.clone()) {
                let params: Vec<String> = ps.iter().enumerate().map(|(i, pt)| format!("{} a{}", fty(pt), i)).collect();
                let body = if var.is_empty() {
                    let inits: Vec<String> = (0..ps.len()).map(|i| format!(".m_{0} = a{0}", i)).collect();
                    format!("return ({}){{ {} }};", cty(&rt), inits.join(", "))
                } else {
                    let (k, vn) = var.split_once('|').unwrap();
                    let mut inits = vec![enum_tag_init(self.g, &self.deep(&rt), k, vn)];
                    inits.extend((0..ps.len()).map(|i| format!(".u.v_{1}.m_{0} = a{0}", i, vn)));
                    format!("return ({}){{ {} }};", cty(&rt), inits.join(", "))
                };
                self.helper_bodies.push(format!("#ifndef HC_{0}\n#define HC_{0}\nstatic {1} {0}({2}) {{ {3} }}\n#endif\n", name, cty(&rt), params.join(", "), body));
            }
            return Ok((name, t));
        }
        if let Some(f) = self.g.funcs.get(n) {
            // a generic function becomes the instance its uses decide (fresh type variables, settled later)
            let gargs: Vec<Ty> = f.generics.iter().map(|_| self.new_var()).collect();
            let map: HashMap<String, Ty> = f.generics.iter().cloned().zip(gargs.iter().cloned()).collect();
            let mut ps: Vec<Ty> = Vec::new();
            if let (Some(sk), Some(st)) = (f.self_kind, &f.self_ty) {
                let st = subst(st, &map);
                ps.push(match sk {
                    SelfKind::Value => st,
                    SelfKind::Ref => Ty::Ref(Box::new(st), false),
                    SelfKind::RefMut => Ty::Ref(Box::new(st), true),
                });
            }
            ps.extend(f.params.iter().map(|p| self.norm_ty(&subst(&p.1, &map))));
            let item_path = crate::syntax::ITEM_TYPE_PATH.lock().unwrap().get(n).cloned().unwrap_or_else(|| n.to_string());
            let tag = match expect.map(|e| self.resolve(e)) {
                Some(Ty::FnPtr(_, _, whr)) if whr < crate::syntax::FN_ITEM_BIT => whr,
                _ => crate::syntax::intern_fn_item(item_path),
            };
            let t = Ty::FnPtr(ps, Box::new(self.norm_ty(&subst(&f.ret, &map))), tag);
            if let Some(e) = expect {
                if let Ty::FnPtr(..) | Ty::FnBox(..) = self.resolve(e) {
                    let w = match self.resolve(e) { Ty::FnBox(a, r, hr) => Ty::FnPtr(a, r, hr), w => w };
                    let _ = self.unify(&w, &t, "function value");
                }
            }
            self.use_ty(&t);
            let cname = self.request(n, &gargs);
            return Ok((cname, t));
        }
        // an extern "C" function used as a value: its C symbol is the function pointer
        if let Some(f) = self.g.externs.get(n).cloned() {
            if !f.params.iter().any(|p| p.1 == Ty::Never) {
                let t = Ty::FnPtr(f.params.iter().map(|p| p.1.clone()).collect(), Box::new(f.ret.clone()), 0);
                if let Some(e) = expect {
                    if let Ty::FnPtr(..) = self.resolve(e) {
                        let _ = self.unify(e, &t, "function value");
                    }
                }
                self.use_ty(&t);
                return Ok((format!("(&{})", f.name), t));
            }
        }
        // a constructor or trait method used as a function value: a closure that calls it
        let arity = match n {
            "Some" | "Ok" | "Err" | "Option::Some" | "Result::Ok" | "Result::Err" => Some(1),
            _ => n.rsplit_once("::").and_then(|(tr, m)| {
                let tr = tr.rsplit("::").next().unwrap_or(tr);
                if let Some(sigs) = self.g.trait_sigs.get(tr) {
                    sigs.iter().find(|f| f.name.rsplit("::").next() == Some(m)).map(|f| f.params.len() + f.self_kind.is_some() as usize)
                } else if matches!(tr, "ToString" | "Clone" | "Debug" | "Display" | "Into" | "From" | "FromIterator" | "AsRef" | "Deref" | "Iterator" | "IntoIterator" | "Hash" | "Neg" | "Not") {
                    Some(if m == "default" { 0 } else { 1 })
                } else if matches!(tr, "Add" | "Sub" | "Mul" | "Div" | "Rem" | "PartialEq" | "PartialOrd" | "Ord" | "BitAnd" | "BitOr" | "BitXor") {
                    Some(2)
                } else if tr == "Default" {
                    Some(0)
                } else {
                    None
                }
            }),
        };
        if let Some(k) = arity {
            let ps: Vec<(Pat, Option<Ty>)> = (0..k).map(|i| (Pat::Bind(format!("__fa{}", i)), None)).collect();
            let call = Expr::Call(n.to_string(), vec![], (0..k).map(|i| Expr::Var(format!("__fa{}", i))).collect());
            return self.expr(&Expr::Closure(ps, Box::new(call)), expect);
        }
        if n.contains("::") {
            let nn = self.norm(n);
            if nn != n && !nn.contains("::") || (nn != n && self.g.consts.contains_key(&nn)) {
                return self.var(&nn, expect);
            }
            if let Some(fp @ Ty::FnPtr(..)) = expect.map(|e| self.resolve(e)) {
                let Ty::FnPtr(ref fps, _, _) = fp else { unreachable!() };
                let ps: Vec<(Pat, Option<Ty>)> = (0..fps.len()).map(|i| (Pat::Bind(format!("__fa{}", i)), Some(fps[i].clone()))).collect();
                let call = Expr::Call(n.to_string(), vec![], (0..fps.len()).map(|i| Expr::Var(format!("__fa{}", i))).collect());
                return self.expr_coerce(&Expr::Closure(ps, Box::new(call)), &fp);
            }
            let last = n.rsplit("::").next().unwrap_or(n);
            if self.g.structs.contains_key(last) || self.g.funcs.contains_key(last) || self.g.statics.contains_key(last) || self.g.consts.contains_key(last) {
                return self.var(last, expect);
            }
        }
        Err(format!("unknown variable `{}`", n))
    }

    // the enum type named by a variant path with turbofish arguments (None::<T>, Ok::<T, E>, E::V::<T>)
    pub fn turbofish_hint(&mut self, name: &str, targs: &[Ty]) -> Option<Ty> {
        let targs: Vec<Ty> = targs.iter().map(|t| self.src_ty(t)).collect();
        let last = name.rsplit("::").next().unwrap_or("");
        match (last, targs.len()) {
            ("None" | "Some", 1) => return Some(Ty::Opt(Box::new(targs[0].clone()))),
            ("Ok" | "Err", 2) => return Some(Ty::Res(Box::new(targs[0].clone()), Box::new(targs[1].clone()))),
            _ => {}
        }
        let normed = self.norm(name);
        // a generic unit struct as a value (`PhantomData::<T>`), a tuple struct's constructor (`S::<I>(x)`)
        if let Some(d) = self.g.structs.get(&normed) {
            if (d.fields.is_empty() || d.tuple) && d.generics.len() == targs.len() {
                return Some(Ty::App(normed.clone(), targs));
            }
        }
        let (en, _) = normed.rsplit_once("::")?;
        let d = self.g.enums.get(en)?;
        if d.generics.len() != targs.len() || self.variant(&normed, None).is_none() {
            return None;
        }
        Some(Ty::App(en.to_string(), targs))
    }

    pub fn variant(&self, path: &str, expect: Option<&Ty>) -> Option<(Ty, usize, Vec<(String, Ty)>)> {
        let path = path.trim_start_matches("std::cmp::").trim_start_matches("cmp::");
        let normed = self.norm(path);
        let path = normed.as_str();
        let (en, vn) = path.rsplit_once("::")?;
        let d = self.g.enums.get(en)?;
        let k = d.variants.iter().position(|v| v.0 == vn)?;
        let ty = if d.generics.is_empty() {
            Ty::Named(en.to_string())
        } else {
            match expect.map(|t| self.resolve(t)) {
                Some(t @ Ty::App(..)) if matches!(&t, Ty::App(n, _) if n == en) => t,
                _ => Ty::App(en.to_string(), d.generics.iter().map(|_| self.new_var()).collect()),
            }
        };
        let vs = enum_variants(self.g, &ty)?;
        Some((ty, k, vs[k].1.clone()))
    }

    pub fn arith(&mut self, op: &'static str, lc: &str, lt: &Ty, rc: &str, rt: &Ty) -> R<String> {
        if matches!(self.resolve(rt), Ty::Never) || matches!(self.resolve(lt), Ty::Never) {
            // one side diverges (`n + { return n }`): evaluate the left, then the right, which never returns;
            // the value is never used, so a zero of the other side's type stands in for it
            let other = if matches!(self.resolve(lt), Ty::Never) { self.resolve(rt) } else { self.resolve(lt) };
            let zero = if matches!(other, Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool) { format!("({})0", cty(&other)) } else { "0".to_string() };
            return Ok(format!("({{ (void)({}); {}; {}; }})", lc, rc, zero));
        }
        let shift = matches!(op, "<<" | ">>");
        if !shift {
            self.unify(lt, rt, op)?;
        }
        let lt = self.resolve(lt);
        let rt = self.resolve(rt);
        if lt == Ty::Bool && matches!(op, "&" | "|" | "^") {
            return Ok(format!("({} {} {})", lc, op, rc));
        }
        if !lt.is_num() {
            return Err(format!("operator {} needs numbers, found {} (operator overloading is not supported yet)", op, show(&self.deep(&lt))));
        }
        if let Ty::Float(_) = lt {
            if matches!(op, "&" | "|" | "^" | "<<" | ">>") {
                return Err(format!("operator {} is not defined for floats", op));
            }
            if op == "%" {
                return Ok(format!("fmod({}, {})", lc, rc));
            }
            return Ok(format!("({} {} {})", lc, op, rc));
        }
        if !rt.is_int() {
            return Err(format!("shift amount must be an integer, found {}", show(&rt)));
        }
        let c = cty(&lt);
        Ok(match op {
            "/" | "%" => {
                let d = self.fresh("d");
                let msg = if op == "/" { "attempt to divide by zero" } else { "attempt to calculate the remainder with a divisor of zero" };
                format!("({{ {0} {1} = {2}; if ({1} == 0) fl_panic(\"{3}\"); ({0})({4} {5} {1}); }})", c, d, rc, msg, lc, op)
            }
            "<<" | ">>" => {
                let bits = if is_flex(&lt) { 32 } else { int_bits(&lt) };
                format!("(({})({} {} (({}) & {})))", c, lc, op, rc, bits - 1)
            }
            "+" | "-" | "*" if signed(&lt) => {
                let u = if int_bits(&lt) == 128 { "fl_u128" } else { "uint64_t" };
                format!("(({0})(({4})({1}) {2} ({4})({3})))", c, lc, op, rc, u)
            }
            _ => format!("(({})({} {} {}))", c, lc, op, rc),
        })
    }

    // the type a destructuring pattern names (`let S { .. } = e`, `let (S(a), b) = e`): a hint for e
    pub fn pat_type_hint(&self, p: &Pat) -> Option<Ty> {
        match p {
            Pat::Struct(name, _, _) | Pat::Variant(name, _) => {
                let n = self.norm(name);
                let d = self.g.structs.get(n.as_str())?;
                Some(if d.generics.is_empty() { Ty::Named(n.clone()) } else { Ty::App(n.clone(), d.generics.iter().map(|_| self.new_var()).collect()) })
            }
            Pat::Tuple(ps) if !ps.iter().any(|q| matches!(q, Pat::Rest(_))) => {
                let ts: Vec<Option<Ty>> = ps.iter().map(|q| self.pat_type_hint(q)).collect();
                if ts.iter().all(|t| t.is_none()) {
                    return None;
                }
                Some(Ty::Tuple(ts.into_iter().map(|t| t.unwrap_or_else(|| self.new_var())).collect()))
            }
            _ => None,
        }
    }

    fn binop(&mut self, op: &'static str, l: &Expr, r: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        if matches!(op, "==" | "!=") {
            if let Expr::Deref(x) = l {
                // `*obj == v` on a trait object whose trait has PartialEq as a supertrait: the vtable's eq entry
                let (xc, xt) = self.expr(x, None)?;
                if let Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) = self.resolve(&xt) {
                    if let Ty::Dyn(tr) = self.resolve(&i) {
                        if let Some(k) = self.g.trait_supers.get(&tr).and_then(|v| v.iter().position(|x| x == "PartialEq")) {
                            let base = self.g.trait_sigs.get(&tr).map_or(0, |v| v.len());
                            let (rc, rt) = self.expr(r, None)?;
                            let (rc, rt) = self.deref_code(&rc, &rt);
                            let rt = self.deep(&rt);
                            let neg = if op == "!=" { "!" } else { "" };
                            return Ok((format!("({{ fl_dyn __qd = {}; {} __qr = {}; {}((bool (*)(const void*, const void*))((const void**)__qd.vt[{}])[0])(__qd.d, &__qr); }})", xc, fty(&rt), rc, neg, base + k), Ty::Bool));
                        }
                    }
                }
            }
        }
        let cmp = matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=");
        let logic = matches!(op, "&&" | "||");
        let shift = matches!(op, "<<" | ">>");
        if logic {
            let (lc, lt) = self.expr(l, Some(&Ty::Bool))?;
            let (rc, rt) = self.expr(r, Some(&Ty::Bool))?;
            self.unify(&Ty::Bool, &lt, op)?;
            self.unify(&Ty::Bool, &rt, op)?;
            let (lc, rc) = (self.never_as(&lc, &lt, &Ty::Bool), self.never_as(&rc, &rt, &Ty::Bool));
            return Ok((format!("({} {} {})", lc, op, rc), Ty::Bool));
        }
        let lexp = if cmp || matches!(l, Expr::Ref(..)) { None } else { expect.cloned() };
        let lit = |e: &Expr| matches!(e, Expr::Int(_) | Expr::Float(_)) || matches!(e, Expr::Un("-", x) if matches!(**x, Expr::Int(_) | Expr::Float(_)));
        let (lc, lt, rc, rt) = if lit(l) && !shift {
            let (rc, rt) = self.expr(r, lexp.as_ref())?;
            let (_, rt0) = self.deref_code(&rc, &rt);
            let (lc, lt) = self.expr(l, Some(&rt0))?;
            (lc, lt, rc, rt)
        } else {
            let (lc, lt) = self.expr(l, lexp.as_ref())?;
            let (_, lt0) = self.deref_code(&lc, &lt);
            let rexp = if shift || matches!(r, Expr::Ref(..)) { None } else { Some(lt0) };
            let (rc, rt) = self.expr(r, rexp.as_ref())?;
            (lc, lt, rc, rt)
        };
        // a raw pointer compared with a reference or pointer: the addresses are compared
        if cmp && (matches!(self.resolve(&lt), Ty::Ptr(..)) || matches!(self.resolve(&rt), Ty::Ptr(..))) {
            let thin = |x: &Self, c: &str, t: &Ty| -> String {
                match x.resolve(t) {
                    Ty::Ptr(i, _) | Ty::Ref(i, _) if matches!(x.resolve(&i), Ty::Slice(_)) => format!("(uintptr_t)({}).p", c),
                    Ty::Ptr(i, _) | Ty::Ref(i, _) if matches!(x.resolve(&i), Ty::Dyn(_)) => format!("(uintptr_t)({}).d", c),
                    Ty::Ptr(i, _) | Ty::Ref(i, _) if unsized_app(&x.deep(&i)) => format!("(uintptr_t)({}).p", c),
                    _ => format!("(uintptr_t)({})", c),
                }
            };
            if let (Ty::Ptr(a, _), Ty::Ref(b, _) | Ty::Ptr(b, _)) | (Ty::Ref(b, _), Ty::Ptr(a, _)) = (self.resolve(&lt), self.resolve(&rt)) {
                if self.fits(&a, &b) {
                    let _ = self.unify(&a, &b, op);
                }
                // fat pointers compare their metadata too (equal data addresses, then length / vtable)
                if matches!((self.resolve(&a), self.resolve(&b)), (Ty::Slice(_) | Ty::Dyn(_), Ty::Slice(_) | Ty::Dyn(_))) || unsized_app(&self.deep(&a)) && unsized_app(&self.deep(&b)) {
                    let pt = Ty::Ptr(a.clone(), false);
                    let (x, y) = (self.fresh("pa"), self.fresh("pb"));
                    let c = self.cmp_code(&x, &y, &pt)?;
                    return Ok((format!("({{ {0} {1} = {2}; {0} {3} = {4}; ({5}) {6} 0; }})", cty(&self.deep(&pt)), x, lc, y, rc, c, op), Ty::Bool));
                }
            }
            return Ok((format!("({} {} {})", thin(self, &lc, &lt), op, thin(self, &rc, &rt)), Ty::Bool));
        }
        let (lc, lt) = self.deref_code(&lc, &lt);
        let (rc, rt) = self.deref_code(&rc, &rt);
        if cmp {
            let as_str = |x: &Self, c: &str, t: &Ty| -> Option<String> {
                match x.resolve(t) {
                    Ty::Str => Some(c.to_string()),
                    Ty::String => Some(format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c)),
                    _ => None,
                }
            };
            if let (Some(a), Some(b)) = (as_str(self, &lc, &lt), as_str(self, &rc, &rt)) {
                return Ok((format!("(fl_str_cmp({}, {}) {} 0)", a, b, op), Ty::Bool));
            }
            if matches!(op, "==" | "!=") {
                let (a, b) = (self.fresh("ea"), self.fresh("eb"));
                if let Some(eq) = self.mixed_seq_eq(&a, &lt, &b, &rt)? {
                    let neg = if op == "!=" { "!" } else { "" };
                    return Ok((format!("({{ __typeof__({0}) {1} = {0}; __typeof__({2}) {3} = {2}; {4}({5}); }})", lc, a, rc, b, neg, eq), Ty::Bool));
                }
            }
            // `level <= max_level` with `impl PartialOrd<LevelFilter> for Level`: two different user types compare
            // through the impl that takes the right-hand side's type
            {
                let (ld, rd) = (self.deep(&lt), self.deep(&rt));
                let user = |t: &Ty| matches!(t, Ty::Named(_) | Ty::App(..));
                if user(&ld) && user(&rd) && crate::syntax::type_key(&ld) != crate::syntax::type_key(&rd) {
                    let m = if matches!(op, "==" | "!=") { "eq" } else { "partial_cmp" };
                    let name0 = format!("{}::{}", crate::syntax::type_key(&ld), m);
                    let rref = Ty::Ref(Box::new(rd.clone()), false);
                    let cands: Vec<String> = self.g.overloads.get(&name0).cloned().unwrap_or_else(|| vec![name0.clone()]);
                    let hit = cands.into_iter().find(|c| self.g.funcs.get(c).map_or(false, |f| f.params.first().map_or(false, |p| self.fits(&p.1, &rref))));
                    if let Some(name) = hit {
                        let rcode = format!("(&(({}[1]){{ {} }})[0])", cty(&rd), rc);
                        let (c, _) = self.call_with_codes(&name, vec![], (lc.clone(), ld.clone(), false), vec![(rcode, rref)])?;
                        return Ok(match op {
                            "==" => (c, Ty::Bool),
                            "!=" => (format!("(!{})", c), Ty::Bool),
                            _ => {
                                let test = match op { "<" => "== 0", "<=" => "!= 2", ">" => "== 2", _ => "!= 0" };
                                (format!("({{ __typeof__({0}) __po = {0}; {2} && {3}.tag {1}; }})", c, test, opt_is("T_o_NOrdering", "__po"), opt_val("T_o_NOrdering", "__po")), Ty::Bool)
                            }
                        });
                    }
                }
            }
            self.unify(&lt, &rt, op)?;
            let t = self.resolve(&lt);
            // a hand-written PartialEq / PartialOrd wins over the derived comparison
            if let Ty::Named(_) | Ty::App(..) = &t {
                let m = if matches!(op, "==" | "!=") { "eq" } else { "partial_cmp" };
                if let Some((name, gargs)) = self.resolve_method(&t, m)? {
                    let rref = Ty::Ref(Box::new(t.clone()), false);
                    let rcode = format!("(&(({}[1]){{ {} }})[0])", cty(&t), rc);
                    let (c, _) = self.call_with_codes(&name, gargs, (lc.clone(), t.clone(), false), vec![(rcode, rref)])?;
                    return Ok(match op {
                        "==" => (c, Ty::Bool),
                        "!=" => (format!("(!{})", c), Ty::Bool),
                        _ => {
                            let test = match op { "<" => "== 0", "<=" => "!= 2", ">" => "== 2", _ => "!= 0" };
                            (format!("({{ __typeof__({0}) __po = {0}; {2} && {3}.tag {1}; }})", c, test, opt_is("T_o_NOrdering", "__po"), opt_val("T_o_NOrdering", "__po")), Ty::Bool)
                        }
                    });
                }
            }
            return Ok(match &t {
                Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool => (format!("({} {} {})", lc, op, rc), Ty::Bool),
                Ty::Var(_) => return Err(format!("type annotations needed before comparing with {}", op)),
                _ if matches!(op, "==" | "!=") => {
                    let (a, b) = (self.fresh("ea"), self.fresh("eb"));
                    let eq = self.eq_code(&a, &b, &t)?;
                    let neg = if op == "!=" { "!" } else { "" };
                    (format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}({6}); }})", fty(&t), a, sval(&t, &lc), b, sval(&t, &rc), neg, eq), Ty::Bool)
                }
                _ => {
                    let (a, b) = (self.fresh("ca"), self.fresh("cb"));
                    let c = self.cmp_code(&a, &b, &t)?;
                    (format!("({{ {0} {1} = {2}; {0} {3} = {4}; int __pc = ({5}); __pc != 99 && __pc {6} 0; }})", fty(&t), a, sval(&t, &lc), b, sval(&t, &rc), c, op), Ty::Bool)
                }
            });
        }
        if let Some(r) = self.user_op(op, &lc, &lt, &rc, &rt)? {
            return Ok(r);
        }
        if op == "+" && matches!(self.resolve(&lt), Ty::String) {
            let rcs = self.as_flstr(&rc, &rt)?;
            return Ok((format!("({{ fl_string __s = {}; fl_str __t = {}; fl_str_push_str(&__s, __t.p, __t.len); __s; }})", lc, rcs), Ty::String));
        }
        let code = self.arith(op, &lc, &lt, &rc, &rt)?;
        Ok((code, lt))
    }

    // `T::from(x)` / `x.into()`: a user From impl for (from -> to), or a conversion into Box<dyn Error> / String
    pub fn convert_into(&mut self, c: &str, from: &Ty, to: &Ty) -> R<Option<String>> {
        let (from, to) = (self.resolve(from), self.resolve(to));
        if let Ty::Named(n) = &to {
            if n == "BoxError" {
                if from == Ty::Named("BoxError".into()) {
                    return Ok(Some(c.to_string()));
                }
                let tmp = self.fresh("be");
                let disp = self.display_code(&tmp, &from, &crate::ext::plain_spec(), "__ms")?;
                let dbg = self.debug_code(&tmp, &from, "__ms")?;
                return Ok(Some(format!("({{ {0} {1} = {2}; char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {3} fclose(__ms); fl_string __m = {{ __mb, __ml, __ml + 1 }}; __mb = 0; __ml = 0; __ms = open_memstream(&__mb, &__ml); {4} fclose(__ms); (S_BoxError){{ .m_msg = __m, .m_dbg = {{ __mb, __ml, __ml + 1 }} }}; }})", cty(&from), tmp, c, disp, dbg)));
            }
        }
        if let (Ty::Str, Ty::String) = (&from, &to) {
            return Ok(Some(format!("({{ fl_str __t = {}; fl_str_from(__t.p, __t.len); }})", c)));
        }
        // into a real Box<dyn Error>: a message becomes the prelude's message error, any error type is boxed
        if let Ty::Boxed(inner) = &to {
            if matches!(self.resolve(inner), Ty::Dyn(ref tr) if crate::syntax::dyn_base(tr) == "Error") && self.g.structs.contains_key("__FlMsgError") {
                let (val, vt) = match &from {
                    Ty::Str | Ty::String => {
                        let s = if from == Ty::Str { format!("({{ fl_str __t = {}; fl_str_from(__t.p, __t.len); }})", c) } else { c.to_string() };
                        let mt = Ty::Named("__FlMsgError".into());
                        self.use_ty(&mt);
                        (format!("(({}){{ .m_0 = {} }})", cty(&mt), s), mt)
                    }
                    Ty::Named(k) | Ty::App(k, _) if self.implements(k, "Error", 0) => (c.to_string(), from.clone()),
                    Ty::Boxed(_) => return Ok(None),
                    _ => return Ok(None),
                };
                let bt = Ty::Boxed(Box::new(vt.clone()));
                self.use_ty(&bt);
                let boxed = format!("({{ {0}* __bx = malloc(sizeof({0}) ? sizeof({0}) : 1); *__bx = {1}; __bx; }})", cty(&vt), val);
                return Ok(self.coerce(&boxed, &bt, &to));
            }
        }
        let owner = match &to {
            Ty::Named(n) | Ty::App(n, _) => n.clone(),
            _ => return Ok(None),
        };
        let prefix = format!("{}::from__", owner);
        let mut cands: Vec<String> = self.g.funcs.keys().filter(|k| k.starts_with(&prefix)).cloned().collect();
        cands.sort();
        for name in cands {
            let f = &self.g.funcs[&name];
            let (gens, pt0, ret0, self_ty) = (f.generics.clone(), f.params[0].1.clone(), f.ret.clone(), f.self_ty.clone());
            // `impl<T> From<Vec<T>> for W<Vec<T>>`: the impl's generics are fresh unknowns, settled by the argument
            let mut m: HashMap<String, Ty> = HashMap::new();
            for g in &gens {
                let v = self.new_var();
                m.insert(g.clone(), v);
            }
            m.insert("Self".into(), self_ty.map(|t| subst(&t, &m)).unwrap_or_else(|| to.clone()));
            let (pt, ret) = (subst(&pt0, &m), subst(&ret0, &m));
            if self.fits(&pt, &from) && (gens.is_empty() || self.fits(&ret, &to)) {
                self.unify(&pt, &from, "From")?;
                if !gens.is_empty() {
                    self.unify(&ret, &to, "From")?;
                }
                let targs: Vec<Ty> = gens.iter().map(|g| self.deep(&m[g])).collect();
                let cname = self.request(&name, &targs);
                return Ok(Some(format!("{}({})", cname, c)));
            }
        }
        Ok(None)
    }

    pub fn as_flstr(&self, c: &str, t: &Ty) -> R<String> {
        let (c, t) = self.deref_code(c, t);
        match self.resolve(&t) {
            Ty::Str => Ok(c),
            Ty::String => Ok(format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c)),
            t => Err(format!("expected a string, found {}", show(&self.deep(&t)))),
        }
    }

    pub fn as_cstr(&self, c: &str, t: &Ty) -> R<String> {
        let (c, t) = self.deref_code(c, t);
        match self.resolve(&t) {
            Ty::Str => Ok(format!("fl_str_nul({})", c)),
            Ty::String => Ok(format!("({}).p", c)),
            t => Err(format!("expected a string, found {}", show(&self.deep(&t)))),
        }
    }

    pub fn eq_code(&mut self, a: &str, b: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        Ok(match &t {
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool | Ty::FnPtr(..) => format!("({} == {})", a, b),
            Ty::Str => format!("fl_str_eq({}, {})", a, b),
            Ty::String => format!("({0}.len == {1}.len && ({0}.len == 0 || memcmp({0}.p, {1}.p, {0}.len) == 0))", a, b),
            Ty::Unit => "1".into(),
            Ty::Never => "1".into(), // never evaluated: the operand diverged
            Ty::Ref(i, _) | Ty::Rc(i) if matches!(**i, Ty::Slice(_)) => {
                let Ty::Slice(e) = &**i else { unreachable!() };
                self.seq_eq(a, b, e)?
            }
            Ty::Ptr(i, _) if matches!(self.resolve(i), Ty::Slice(_)) || unsized_elem(&self.deep(i)).is_some() => format!("((void*)({0}).p == (void*)({1}).p && ({0}).len == ({1}).len)", a, b),
            Ty::Ptr(i, _) if unsized_dyn(&self.deep(i)).is_some() => format!("(({0}).p == ({1}).p && ({0}).vt == ({1}).vt)", a, b),
            Ty::Ptr(i, _) if matches!(self.resolve(i), Ty::Dyn(_)) => format!("(({0}).d == ({1}).d && ({0}).vt == ({1}).vt)", a, b),
            Ty::Ptr(..) => format!("((void*)({}) == (void*)({}))", a, b),
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => self.eq_code(&format!("(*{})", a), &format!("(*{})", b), i)?,
            Ty::Vec(e) => self.seq_eq(a, b, e)?,
            Ty::Tuple(ts) => {
                let mut v = vec!["1".to_string()];
                for (k, x) in ts.iter().enumerate() {
                    v.push(self.eq_code(&format!("{}.m_{}", a, k), &format!("{}.m_{}", b, k), x)?);
                }
                format!("({})", v.join(" && "))
            }
            Ty::Array(el, n) => {
                let k = self.fresh("k");
                let inner = self.eq_code(&format!("{}.a[{}]", a, k), &format!("{}.a[{}]", b, k), el)?;
                format!("({{ bool __eq = 1; for (uint64_t {0} = 0; {0} < {1} && __eq; {0}++) __eq = {2}; __eq; }})", k, n, inner)
            }
            Ty::Opt(i) => {
                let inner = self.eq_code(&opt_val(&cty(&t), a), &opt_val(&cty(&t), b), i)?;
                format!("({0} == {1} && (!{0} || {2}))", opt_is(&cty(&t), a), opt_is(&cty(&t), b), inner)
            }
            Ty::Res(o, e) => {
                let io = self.eq_code(&format!("{}.u.ok", a), &format!("{}.u.ok", b), o)?;
                let ie = self.eq_code(&format!("{}.u.err", a), &format!("{}.u.err", b), e)?;
                format!("({0}.tag == {1}.tag && ({0}.tag ? {3} : {2}))", a, b, io, ie)
            }
            // a hand-written `impl PartialEq` (not derived): call it, also for values nested in derived types
            Ty::Named(_) | Ty::App(..) if self.g.funcs.get(&format!("{}::eq", crate::syntax::type_key(&t))).map_or(false, |f| f.trait_name.as_deref() == Some("PartialEq")) => {
                match self.resolve_method(&t, "eq")? {
                    Some((name, gargs)) => {
                        let cname = self.request(&name, &gargs);
                        let ct = cty(&t);
                        format!("({{ {0} __ea = {1}; {0} __eb = {2}; {3}(&__ea, &__eb); }})", ct, a, b, cname)
                    }
                    None => return Err(format!("cannot compare {}", show(&t))),
                }
            }
            Ty::Named(_) | Ty::App(..) if !self.expand_here(&t) => {
                let h = self.helper("eq", &t)?;
                format!("{}(&{}, &{})", h, a, b)
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some((fs, _)) = struct_fields(self.g, &t) {
                    let mut v = vec!["1".to_string()];
                    for (f, ft) in &fs {
                        v.push(self.eq_code(&format!("{}.m_{}", a, f), &format!("{}.m_{}", b, f), ft)?);
                    }
                    format!("({})", v.join(" && "))
                } else {
                    let vs = enum_variants(self.g, &t).ok_or("unknown type")?;
                    let mut arms = String::from("0");
                    for (k, (vn, fs, _)) in vs.iter().enumerate().rev() {
                        let mut v = vec!["1".to_string()];
                        for (f, ft) in fs {
                            v.push(self.eq_code(&format!("{}.u.v_{}.m_{}", a, vn, f), &format!("{}.u.v_{}.m_{}", b, vn, f), ft)?);
                        }
                        arms = format!("({}.tag == {} ? ({}) : {})", a, enum_tag(self.g, &t, k), v.join(" && "), arms);
                    }
                    format!("({}.tag == {}.tag && {})", a, b, arms)
                }
            }
            // a type a later line decides (`assert_eq!(list.front(), None)` before the first push): settled at the end
            Ty::Var(_) => {
                self.n += 1;
                let ph = format!("__FLEQ{}__", self.n);
                self.pending_eqs.push((ph.clone(), a.to_string(), b.to_string(), t.clone()));
                ph
            }
            _ => return Err(format!("cannot compare {}", show(&t))),
        })
    }

    // a Vec / [T; N] / &[T] value viewed as (pointer, length, element type), after deref_code
    pub fn seq_parts(&self, c: &str, t: &Ty) -> Option<(String, String, Ty)> {
        match self.resolve(t) {
            Ty::Vec(e) => Some((format!("{}.p", c), format!("{}.len", c), *e)),
            Ty::Ref(i, _) if matches!(*i, Ty::Slice(_)) => {
                let Ty::Slice(e) = *i else { unreachable!() };
                Some((format!("{}.p", c), format!("{}.len", c), *e))
            }
            Ty::Array(e, n) => Some((format!("{}.a", c), format!("(uint64_t){}", n), *e)),
            _ => None,
        }
    }

    // `==` between two different sequence types (Vec<T> == [T; N], &[T] == Vec<T>, ..): elementwise
    pub fn mixed_seq_eq(&mut self, a: &str, at: &Ty, b: &str, bt: &Ty) -> R<Option<String>> {
        let (rat, rbt) = (self.resolve(at), self.resolve(bt));
        if rat == rbt {
            return Ok(None);
        }
        let (Some((ap, al, ae)), Some((bp, bl, be))) = (self.seq_parts(a, &rat), self.seq_parts(b, &rbt)) else { return Ok(None) };
        if self.unify(&ae, &be, "==").is_err() {
            return Ok(None);
        }
        let e = self.deep(&ae);
        let k = self.fresh("k");
        let inner = self.eq_code(&format!("{}[{}]", ap, k), &format!("{}[{}]", bp, k), &e)?;
        Ok(Some(format!("({{ bool __eq = {0} == {1}; for (uint64_t {2} = 0; __eq && {2} < {0}; {2}++) __eq = {3}; __eq; }})", al, bl, k, inner)))
    }

    fn seq_eq(&mut self, a: &str, b: &str, e: &Ty) -> R<String> {
        let k = self.fresh("k");
        let inner = self.eq_code(&format!("{}.p[{}]", a, k), &format!("{}.p[{}]", b, k), e)?;
        Ok(format!("({{ bool __eq = {0}.len == {1}.len; for (uint64_t {2} = 0; __eq && {2} < {0}.len; {2}++) __eq = {3}; __eq; }})", a, b, k, inner))
    }

    pub fn cmp_code(&mut self, a: &str, b: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        Ok(match &t {
            // floats: 99 when unordered (NaN), which partial comparisons treat as "none of < = >"
            Ty::Float(_) => format!("(({0} > {1}) - ({0} < {1}) + 99 * ({0} != {0} || {1} != {1}))", a, b),
            Ty::Int(_) | Ty::Char | Ty::Bool => format!("(({0} > {1}) - ({0} < {1}))", a, b),
            Ty::Str => format!("fl_str_cmp({}, {})", a, b),
            Ty::String => format!("fl_str_cmp((fl_str){{ {0}.p, {0}.len }}, (fl_str){{ {1}.p, {1}.len }})", a, b),
            Ty::Unit => "0".into(),
            Ty::Ref(i, _) | Ty::Rc(i) if matches!(**i, Ty::Slice(_)) => {
                let Ty::Slice(e) = &**i else { unreachable!() };
                self.seq_cmp(a, b, e)?
            }
            Ty::Ptr(i, _) if matches!(self.resolve(i), Ty::Slice(_)) || unsized_elem(&self.deep(i)).is_some() => format!("((uintptr_t)({0}).p != (uintptr_t)({1}).p ? (((uintptr_t)({0}).p > (uintptr_t)({1}).p) - ((uintptr_t)({0}).p < (uintptr_t)({1}).p)) : ((({0}).len > ({1}).len) - (({0}).len < ({1}).len)))", a, b),
            Ty::Ptr(i, _) if unsized_dyn(&self.deep(i)).is_some() => format!("((uintptr_t)({0}).p != (uintptr_t)({1}).p ? (((uintptr_t)({0}).p > (uintptr_t)({1}).p) - ((uintptr_t)({0}).p < (uintptr_t)({1}).p)) : (((uintptr_t)({0}).vt > (uintptr_t)({1}).vt) - ((uintptr_t)({0}).vt < (uintptr_t)({1}).vt)))", a, b),
            Ty::Ptr(i, _) if matches!(self.resolve(i), Ty::Dyn(_)) => format!("((uintptr_t)({0}).d != (uintptr_t)({1}).d ? (((uintptr_t)({0}).d > (uintptr_t)({1}).d) - ((uintptr_t)({0}).d < (uintptr_t)({1}).d)) : (((uintptr_t)({0}).vt > (uintptr_t)({1}).vt) - ((uintptr_t)({0}).vt < (uintptr_t)({1}).vt)))", a, b),
            Ty::Ptr(..) => format!("(((uintptr_t)({0}) > (uintptr_t)({1})) - ((uintptr_t)({0}) < (uintptr_t)({1})))", a, b),
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => self.cmp_code(&format!("(*{})", a), &format!("(*{})", b), i)?,
            Ty::Vec(e) => self.seq_cmp(a, b, e)?,
            Ty::Tuple(ts) => {
                let mut s = String::from("({ int __c = 0; ");
                for (k, x) in ts.iter().enumerate() {
                    let c = self.cmp_code(&format!("{}.m_{}", a, k), &format!("{}.m_{}", b, k), x)?;
                    s.push_str(&format!("if (!__c) __c = {}; ", c));
                }
                s.push_str("__c; })");
                s
            }
            Ty::Array(el, n) => {
                let k = self.fresh("k");
                let inner = self.cmp_code(&format!("{}.a[{}]", a, k), &format!("{}.a[{}]", b, k), el)?;
                format!("({{ int __c = 0; for (uint64_t {0} = 0; {0} < {1} && !__c; {0}++) __c = {2}; __c; }})", k, n, inner)
            }
            Ty::Opt(i) => {
                let inner = self.cmp_code(&opt_val(&cty(&t), a), &opt_val(&cty(&t), b), i)?;
                format!("({0} != {1} ? ({0} ? 1 : -1) : ({0} ? {2} : 0))", opt_is(&cty(&t), a), opt_is(&cty(&t), b), inner)
            }
            Ty::App(n, targs) if n == "Reverse" => self.cmp_code(&format!("{}.m_0", b), &format!("{}.m_0", a), &targs[0])?,
            // a hand-written `impl Ord`: call it, also for values nested in BTreeMap/BTreeSet/derived types
            Ty::Named(_) | Ty::App(..) if self.g.funcs.get(&format!("{}::cmp", crate::syntax::type_key(&t))).map_or(false, |f| f.trait_name.as_deref() == Some("Ord")) => {
                match self.resolve_method(&t, "cmp")? {
                    Some((name, gargs)) => {
                        let cname = self.request(&name, &gargs);
                        let ct = cty(&t);
                        format!("({{ {0} __ca = {1}; {0} __cb = {2}; (int)({3}(&__ca, &__cb).tag) - 1; }})", ct, a, b, cname)
                    }
                    None => return Err(format!("cannot order {}", show(&t))),
                }
            }
            Ty::Named(_) | Ty::App(..) if !self.expand_here(&t) => {
                let h = self.helper("cmp", &t)?;
                format!("{}(&{}, &{})", h, a, b)
            }
            Ty::Named(_) | Ty::App(..) => {
                if let Some((fs, _)) = struct_fields(self.g, &t) {
                    let mut s = String::from("({ int __c = 0; ");
                    for (f, ft) in &fs {
                        let c = self.cmp_code(&format!("{}.m_{}", a, f), &format!("{}.m_{}", b, f), ft)?;
                        s.push_str(&format!("if (!__c) __c = {}; ", c));
                    }
                    s.push_str("__c; })");
                    s
                } else {
                    let vs = enum_variants(self.g, &t).ok_or("unknown type")?;
                    let mut arms = String::from("0");
                    for (k, (vn, fs, _)) in vs.iter().enumerate().rev() {
                        let mut s = String::from("({ int __c = 0; ");
                        for (f, ft) in fs {
                            let c = self.cmp_code(&format!("{}.u.v_{}.m_{}", a, vn, f), &format!("{}.u.v_{}.m_{}", b, vn, f), ft)?;
                            s.push_str(&format!("if (!__c) __c = {}; ", c));
                        }
                        s.push_str("__c; })");
                        arms = format!("({}.tag == {} ? {} : {})", a, enum_tag(self.g, &t, k), s, arms);
                    }
                    // variants order by discriminant value
                    let ds = match &t { Ty::Named(n) | Ty::App(n, _) => self.g.enums.get(n).map(|d| d.discrs.clone()).unwrap_or_default(), _ => vec![] };
                    // a fieldless enum stores its discriminant: the tags themselves order (signed or unsigned by the tag's type)
                    if matches!(&t, Ty::Named(n) | Ty::App(n, _) if enum_int_tag(self.g, n).is_some()) {
                        return Ok(format!("(({0}.tag > {1}.tag) - ({0}.tag < {1}.tag))", a, b));
                    }
                    if ds.iter().enumerate().any(|(k, d)| *d != k as i64) && ds.len() == vs.len() {
                        // an unsigned repr (u8 .. u64, usize) orders its discriminants as unsigned numbers
                        let en = match &t { Ty::Named(n) | Ty::App(n, _) => n.clone(), _ => String::new() };
                        let unsigned = reprs_of(&en).iter().any(|r| matches!(r.as_str(), "u8" | "u16" | "u32" | "u64" | "u128" | "usize"));
                        let ct = if unsigned { "uint64_t" } else { "int64_t" };
                        let table = ds.iter().map(|d| if unsigned { format!("{}ULL", *d as u64) } else if *d == i64::MIN { "(-9223372036854775807LL - 1)".to_string() } else { format!("{}LL", d) }).collect::<Vec<_>>().join(", ");
                        return Ok(format!("({0}.tag != {1}.tag ? ({{ static const {4} __dt[] = {{ {3} }}; (__dt[{0}.tag] > __dt[{1}.tag]) - (__dt[{0}.tag] < __dt[{1}.tag]); }}) : {2})", a, b, arms, table, ct));
                    }
                    format!("({0}.tag != {1}.tag ? (({0}.tag > {1}.tag) - ({0}.tag < {1}.tag)) : {2})", a, b, arms)
                }
            }
            _ => return Err(format!("cannot order {}", show(&t))),
        })
    }

    fn seq_cmp(&mut self, a: &str, b: &str, e: &Ty) -> R<String> {
        let k = self.fresh("k");
        let inner = self.cmp_code(&format!("{}.p[{}]", a, k), &format!("{}.p[{}]", b, k), e)?;
        Ok(format!("({{ int __c = 0; uint64_t {2}; for ({2} = 0; !__c && {2} < {0}.len && {2} < {1}.len; {2}++) __c = {3}; if (!__c) __c = ({0}.len > {1}.len) - ({0}.len < {1}.len); __c; }})", a, b, k, inner))
    }

    pub fn clone_code(&mut self, c: &str, t: &Ty) -> R<String> {
        // C type names keep not-yet-defaulted integer literals as placeholders (settled at the end)
        let tn = cty(&self.resolve(t));
        let t = self.deep(t);
        if !needs_deep_clone(self.g, &t, 0) {
            return Ok(c.to_string());
        }
        Ok(match &t {
            Ty::String => format!("({{ fl_string __cs = {}; fl_str_from(__cs.p, __cs.len); }})", c),
            Ty::Map(..) | Ty::Set(..) => self.map_clone(c, &t)?,
            Ty::Vec(e) => {
                let k = self.fresh("k");
                let src = self.fresh("cs");
                let inner = self.clone_code(&format!("{}.p[{}]", src, k), e)?;
                format!("({{ {0} {4} = {1}; {0} __d = {{ malloc(({4}.len ? {4}.len : 1) * sizeof *{4}.p), {4}.len, {4}.len }}; for (uint64_t {2} = 0; {2} < {4}.len; {2}++) __d.p[{2}] = {3}; __d; }})", tn, c, k, inner, src)
            }
            Ty::Boxed(i) => {
                let src = self.fresh("cb");
                let inner = self.clone_code(&format!("(*{})", src), i)?;
                format!("({{ {0} {3} = {1}; {0} __n = malloc(sizeof *__n); *__n = {2}; __n; }})", cty(&t), c, inner, src)
            }
            Ty::Rc(_) => self.rc_clone_code(c, &t),
            Ty::Weak(_) => self.weak_clone_code(c, &t),
            Ty::Tuple(ts) => {
                let tmp = self.fresh("cl");
                let mut parts = Vec::new();
                for (k, x) in ts.iter().enumerate() {
                    parts.push(format!(".m_{} = {}", k, self.clone_code(&format!("{}.m_{}", tmp, k), x)?));
                }
                format!("({{ {0} {1} = {2}; ({0}){{ {3} }}; }})", cty(&t), tmp, c, parts.join(", "))
            }
            Ty::Array(e, n) => {
                let k = self.fresh("k");
                let src = self.fresh("ca");
                let inner = self.clone_code(&format!("{}.a[{}]", src, k), e)?;
                format!("({{ {0} {5} = {1}, __d; for (uint64_t {2} = 0; {2} < {3}; {2}++) __d.a[{2}] = {4}; __d; }})", cty(&t), c, k, n, inner, src)
            }
            Ty::Opt(i) => {
                let src = self.fresh("co");
                let inner = self.clone_code(&opt_val(&cty(&t), &src), i)?;
                format!("({{ {0} {3} = {1}; if ({4}) {5} = {2}; {3}; }})", cty(&t), c, inner, src, opt_is(&cty(&t), &src), opt_val(&cty(&t), &src))
            }
            Ty::Res(o, e) => {
                let src = self.fresh("cr");
                let io = self.clone_code(&format!("{}.u.ok", src), o)?;
                let ie = self.clone_code(&format!("{}.u.err", src), e)?;
                format!("({{ {0} {4} = {1}; if ({4}.tag) {4}.u.err = {3}; else {4}.u.ok = {2}; {4}; }})", cty(&t), c, io, ie, src)
            }
            Ty::Named(_) | Ty::App(..) if !self.expand_here(&t) => {
                let h = self.helper("clone", &t)?;
                let tmp = self.fresh("cv");
                format!("({{ {} {} = {}; {}(&{}); }})", cty(&t), tmp, c, h, tmp)
            }
            Ty::Named(_) | Ty::App(..) => {
                let tmp = self.fresh("cl");
                if let Some((fs, _)) = struct_fields(self.g, &t) {
                    let mut s = format!("({{ {} {} = {}; ", cty(&t), tmp, c);
                    for (f, ft) in &fs {
                        let cc = self.clone_code(&format!("{}.m_{}", tmp, f), ft)?;
                        s.push_str(&format!("{}.m_{} = {}; ", tmp, f, cc));
                    }
                    s.push_str(&format!("{}; }})", tmp));
                    s
                } else {
                    let vs = enum_variants(self.g, &t).ok_or("unknown type")?;
                    let mut s = format!("({{ {} {} = {}; ", cty(&t), tmp, c);
                    for (k, (vn, fs, _)) in vs.iter().enumerate() {
                        s.push_str(&format!("if ({}.tag == {}) {{ ", tmp, enum_tag(self.g, &t, k)));
                        for (f, ft) in fs {
                            let p = format!("{}.u.v_{}.m_{}", tmp, vn, f);
                            let cc = self.clone_code(&p, ft)?;
                            s.push_str(&format!("{} = {}; ", p, cc));
                        }
                        s.push_str("} ");
                    }
                    s.push_str(&format!("{}; }})", tmp));
                    s
                }
            }
            _ => c.to_string(),
        })
    }

    pub fn struct_lit(&mut self, n: &str, fs: &[(String, Expr)], expect: Option<&Ty>) -> R<(String, Ty)> {
        let normed = self.norm(n);
        let n = normed.as_str();
        let (fields, target, ty) = if let Some((ety, k, vf)) = self.variant(n, expect) {
            let vn = n.rsplit("::").next().unwrap().to_string();
            (vf, Some((k, vn)), ety)
        } else if let Some(d) = self.g.structs.get(n) {
            let ty = if d.generics.is_empty() {
                Ty::Named(n.to_string())
            } else {
                match expect.map(|t| self.resolve(t)) {
                    Some(t @ Ty::App(..)) if matches!(&t, Ty::App(m, _) if m == n) => t,
                    _ => Ty::App(n.to_string(), d.generics.iter().map(|_| self.new_var()).collect()),
                }
            };
            (struct_fields(self.g, &ty).unwrap().0, None, ty)
        } else if let Some(at) = n.split_once("::").filter(|(p, a)| self.sub.contains_key(*p) && !a.contains("::")).map(|(p, a)| self.resolve(&Ty::Assoc(Box::new(self.sub[p].clone()), a.to_string()))).filter(|t| matches!(t, Ty::Named(_) | Ty::App(..))) {
            // `T::A { .. }`: the struct the associated type names
            let sn = crate::syntax::type_key(&at);
            return self.struct_lit(&sn, fs, Some(&at));
        } else {
            return Err(format!("unknown struct {}", n));
        };
        let mut parts = Vec::new();
        // `..base`: fields not written come from base
        let base = fs.iter().find(|(f, _)| f == "..").map(|(_, e)| e.clone());
        let fs: Vec<(String, Expr)> = fs.iter().filter(|(f, _)| f != "..").cloned().collect();
        let fs = &fs[..];
        let mut base_tmp = None;
        // C evaluates initializers in no fixed order: with side effects in play (or a base), evaluate them first, in source order
        let effectful = |e: &Expr| !matches!(e, Expr::Var(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Char(_) | Expr::Str(_) | Expr::Field(..) | Expr::Ref(..));
        let hoist = fs.iter().filter(|(_, v)| effectful(v)).count() > 1;
        let mut pre = String::new();
        for (f, v) in fs {
            let ft = fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, n))?;
            // a field whose array length is a constant expression: evaluated (it must agree with the value's)
            let ft = self.norm_ty(&ft);
            let (c, ct) = self.expr_coerce(v, &ft)?;
            self.consume(v, &ct);
            let c = self.slot(c, &ft);
            let c = if base.is_some() || (hoist && effectful(v)) {
                let tmp = self.fresh("fi");
                pre.push_str(&format!("__auto_type {} = {}; ", tmp, c));
                tmp
            } else {
                c
            };
            parts.push(match &target {
                Some((_, vn)) => format!(".u.v_{}.m_{} = {}", vn, f, c),
                None => format!(".m_{} = {}", f, c),
            });
        }
        if let Some(b) = &base {
            let (bc, _) = self.expr_coerce(b, &ty)?;
            let tmp = self.fresh("upd");
            base_tmp = Some((tmp, bc));
        }
        if let Some((tmp, _)) = &base_tmp {
            for (f, _) in &fields {
                if !fs.iter().any(|(x, _)| x == f) {
                    parts.push(format!(".m_{} = {}.m_{}", f, tmp, f));
                }
            }
        } else if fs.len() != fields.len() && !(fs.len() == 1 && self.g.structs.get(n).map_or(false, |d| d.union)) {
            return Err(format!("{} literal needs all {} fields", n, fields.len()));
        }
        if let Some((k, vn)) = &target {
            parts.insert(0, enum_tag_init(self.g, &self.deep(&ty), &k.to_string(), vn));
        }
        if parts.is_empty() {
            parts.push("._unit = 0".into());
        }
        self.use_ty(&ty);
        if let Some((tmp, bc)) = base_tmp {
            let b = base.as_ref().unwrap();
            let mut drops = String::new();
            if is_lvalue(b) {
                // the fields taken from a place move out of it; the rest stay there
                for (f, ft) in &fields {
                    if !fs.iter().any(|(x, _)| x == f) {
                        self.consume(&Expr::Field(Box::new(b.clone()), f.clone()), &ft.clone());
                    }
                }
            } else if matches!(b, Expr::Call(..) | Expr::MCall(..) | Expr::StructLit(..) | Expr::CallE(..)) {
                // a temporary base: the fields the literal wrote itself are dropped with it
                for (f, ft) in &fields {
                    if fs.iter().any(|(x, _)| x == f) {
                        drops.push_str(&self.drop_glue(&format!("{}.m_{}", tmp, f), ft)?);
                    }
                }
            }
            if drops.is_empty() {
                return Ok((format!("({{ {}{} {} = {}; ({}){{ {} }}; }})", pre, cty(&ty), tmp, bc, cty(&ty), parts.join(", ")), ty));
            }
            return Ok((format!("({{ {}{} {} = {}; {} __fru = ({}){{ {} }}; {}__fru; }})", pre, cty(&ty), tmp, bc, cty(&ty), cty(&ty), parts.join(", "), drops), ty));
        }
        if !pre.is_empty() {
            return Ok((format!("({{ {}({}){{ {} }}; }})", pre, cty(&ty), parts.join(", ")), ty));
        }
        Ok((format!("(({}){{ {} }})", cty(&ty), parts.join(", ")), ty))
    }

    pub fn str_arg(&mut self, a: Option<&Expr>) -> R<String> {
        let a = a.ok_or("expected a message")?;
        let (c, t) = self.expr(a, Some(&Ty::Str))?;
        self.as_cstr(&c, &t)
    }

    pub fn flstr_arg(&mut self, a: Option<&Expr>) -> R<String> {
        let a = a.ok_or("expected a string")?;
        let (c, t) = self.expr(a, Some(&Ty::Str))?;
        self.as_flstr(&c, &t)
    }

    pub fn receiver(&mut self, recv: &Expr, sk: SelfKind, owner_ty: &Ty) -> R<String> {
        let (mut c, t) = self.expr(recv, None)?;
        let mut t = self.resolve(&t);
        loop {
            match t.clone() {
                Ty::Ref(i, _) | Ty::Boxed(i) if matches!(self.resolve(&i), Ty::Ref(..) | Ty::Boxed(_)) || sk == SelfKind::Value => {
                    c = format!("(*{})", c);
                    t = self.resolve(&i);
                }
                Ty::Boxed(i) => {
                    t = Ty::Ref(i, true);
                }
                _ => break,
            }
        }
        match (&t, sk) {
            (Ty::Ref(i, _), SelfKind::Ref | SelfKind::RefMut) => {
                self.unify(owner_ty, i, "method receiver")?;
                Ok(c)
            }
            (_, SelfKind::Value) => {
                self.unify(owner_ty, &t, "method receiver")?;
                Ok(c)
            }
            (_, _) => {
                self.unify(owner_ty, &t, "method receiver")?;
                Ok(if is_lvalue(recv) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) })
            }
        }
    }

    pub fn pat_test(&mut self, p: &Pat, code: &str, ty: &Ty, by_ref: bool, irrefutable: bool) -> R<(Vec<String>, Vec<(String, Ty, String)>)> {
        self.pat_test_m(p, code, ty, if by_ref { 1 } else { 0 }, irrefutable)
    }

    // ref_mode: 0 = by value (move), 1 = default `&T`, 2 = default `&mut T`
    fn pat_test_m(&mut self, p: &Pat, code: &str, ty: &Ty, by_ref: u8, irrefutable: bool) -> R<(Vec<String>, Vec<(String, Ty, String)>)> {
        // `(a, .., z)` / `V(x, ..)`: fill the rest with wildcards once the arity is known
        let expand = |ps: &Vec<Pat>, n: usize| -> Vec<Pat> {
            match ps.iter().position(|q| matches!(q, Pat::Rest(None))) {
                Some(r) if !matches!(ty, Ty::Ref(..)) || true => {
                    let fill = n.saturating_sub(ps.len() - 1);
                    let mut v: Vec<Pat> = ps[..r].to_vec();
                    v.extend(std::iter::repeat(Pat::Wild).take(fill));
                    v.extend(ps[r + 1..].iter().cloned());
                    v
                }
                _ => ps.clone(),
            }
        };
        if let Pat::Tuple(ps) = p {
            if ps.iter().any(|q| matches!(q, Pat::Rest(None))) {
                if let Ty::Tuple(ts) = self.resolve(&self.deref_code("", ty).1) {
                    return self.pat_test_m(&Pat::Tuple(expand(ps, ts.len())), code, ty, by_ref, irrefutable);
                }
            }
        }
        if let Pat::Variant(name, ps) = p {
            if ps.iter().any(|q| matches!(q, Pat::Rest(None))) {
                let base = self.resolve(&self.deref_code("", ty).1);
                let last = name.rsplit("::").next().unwrap_or("");
                let n = if let Some(vs) = enum_variants(self.g, &base) {
                    vs.iter().find(|v| v.0 == last).map(|v| v.1.len())
                } else {
                    struct_fields(self.g, &base).map(|f| f.0.len())
                };
                let n = n.unwrap_or(if matches!(last, "Some" | "Ok" | "Err") { 1 } else { 0 });
                return self.pat_test_m(&Pat::Variant(name.clone(), expand(ps, n)), code, ty, by_ref, irrefutable);
            }
        }
        // a binding keeps Rc as Rc (so clone stays a pointer copy)
        if let (Pat::Bind(n), Ty::Rc(_), 0) = (p, self.raw(ty), by_ref) {
            return Ok((vec![], vec![(n.clone(), self.raw(ty), code.to_string())]));
        }
        if let (Pat::Bind(n) | Pat::RefBind(n, false), Ty::Rc(_), true) = (p, self.raw(ty), by_ref > 0 || matches!(p, Pat::RefBind(..))) {
            // a reference to an Rc stays a reference to an Rc (so .clone() copies the pointer)
            return Ok((vec![], vec![(n.clone(), Ty::Ref(Box::new(self.raw(ty)), by_ref == 2 && !matches!(p, Pat::RefBind(_, false))), format!("(&{})", code))]));
        }
        let ty = self.resolve(ty);
        let mut conds = Vec::new();
        let mut binds = Vec::new();
        // a lowercase name that a `use` brings in as a unit variant of the matched enum is a path pattern
        if let Pat::Bind(n) = p {
            if !n.contains("::") && self.lookup(n).is_none() {
                let normed = self.norm(n);
                if normed != *n {
                    if let Some((vt, _, fs)) = self.variant(n, Some(&ty)) {
                        if fs.is_empty() && crate::syntax::type_key(&vt) == crate::syntax::type_key(ty.deref_all()) {
                            return self.pat_test_m(&Pat::Variant(normed, vec![]), code, &ty, by_ref, irrefutable);
                        }
                    }
                }
            }
        }
        if let Pat::RefBind(n, m) = p {
            // `ref x` / `ref mut x`: a reference to the matched place (in by-reference mode the same as a plain binding)
            if ty == Ty::Str {
                // a reference to an unsized str place is the &str itself
                binds.push((n.clone(), Ty::Str, code.to_string()));
                return Ok((conds, binds));
            }
            if let (Ty::Slice(_), Some(fat)) = (&ty, code.strip_prefix("(*").and_then(|c| c.strip_suffix(')'))) {
                binds.push((n.clone(), Ty::Ref(Box::new(ty.clone()), *m), fat.to_string()));
                return Ok((conds, binds));
            }
            // an unsized value is already its fat pointer
            let unsized_v = matches!(self.resolve(&ty), Ty::Slice(_) | Ty::Dyn(_)) || unsized_app(&self.deep(&ty));
            binds.push((n.clone(), Ty::Ref(Box::new(ty.clone()), *m), if unsized_v { code.to_string() } else { format!("(&{})", code) }));
            return Ok((conds, binds));
        }
        if let Ty::Ref(inner, _) | Ty::Boxed(inner) = &ty {
            let boxed = matches!(ty, Ty::Boxed(_));
            let rmut = matches!(ty, Ty::Ref(_, true));
            let slice = matches!(**inner, Ty::Slice(_)) || unsized_app(&self.deep(inner));
            match p {
                Pat::Bind(n) => {
                    binds.push((n.clone(), if by_ref > 0 { Ty::Ref(Box::new(ty.clone()), by_ref == 2) } else { ty.clone() }, if by_ref > 0 { format!("(&{})", code) } else { code.to_string() }));
                    return Ok((conds, binds));
                }
                Pat::Wild => return Ok((conds, binds)),
                Pat::Variant(name, qs) if qs.is_empty() && !slice && matches!(self.g.consts.get(self.norm(name).as_str()), Some(Ty::Ref(..))) => {
                    // a reference-typed constant as a pattern: compare what both point at
                    let (cc, ct) = self.var(name, Some(&ty))?;
                    if let Ty::Ref(ci, _) = self.resolve(&ct) {
                        self.unify(inner, &ci, "pattern")?;
                        let it = self.resolve(inner);
                        if matches!(it, Ty::Unit) {
                            return Ok((conds, binds));
                        }
                        let (a, b) = (self.fresh("ca"), self.fresh("cb"));
                        let eq = self.eq_code(&a, &b, &it)?;
                        conds.push(format!("({{ {0} {1} = *({2}); {0} {3} = *({4}); {5}; }})", cty(&it), a, code, b, cc, eq));
                        return Ok((conds, binds));
                    }
                }
                Pat::Ref(q) if !boxed && slice => return self.pat_test_m(q, code, inner, 0, irrefutable),
                Pat::Ref(q) if !boxed => return self.pat_test_m(q, &format!("(*{})", code), inner, 0, irrefutable),
                _ if !slice => {
                    let next_mode = if boxed { by_ref } else if by_ref == 0 { if rmut { 2 } else { 1 } } else if by_ref == 2 && !rmut { 1 } else { by_ref };
                    return self.pat_test_m(p, &format!("(*{})", code), inner, next_mode, irrefutable);
                }
                _ => {}
            }
        }
        match p {
            Pat::Wild => {}
            Pat::Bind(n) => {
                if by_ref > 0 {
                    binds.push((n.clone(), Ty::Ref(Box::new(ty.clone()), by_ref == 2), format!("(&{})", code)));
                } else {
                    binds.push((n.clone(), ty.clone(), code.to_string()));
                }
            }
            // `&p` against a `&str` (flint's str is already the reference): `&ref s` binds the same &str
            Pat::Ref(q) if matches!(self.resolve(&ty), Ty::Str) => match &**q {
                Pat::RefBind(n, _) => binds.push((n.clone(), Ty::Str, code.to_string())),
                q => return self.pat_test_m(q, code, &ty, 0, irrefutable),
            },
            Pat::Ref(_) => return Err(format!("`&` pattern against a non-reference {}", show(&self.deep(&ty)))),
            Pat::Lit(e) => {
                let (c, t) = self.expr(e, Some(&ty))?;
                if let (Ty::String, Ty::Str) = (&ty, self.resolve(&t)) {
                    conds.push(format!("fl_str_eq((fl_str){{ {0}.p, {0}.len }}, {1})", code, c));
                } else {
                    let rt = self.resolve(&ty);
                    let lt = self.resolve(&t);
                    let byte_lit = matches!(&lt, Ty::Ref(i, _) if matches!(&**i, Ty::Array(e, _) | Ty::Slice(e) if **e == Ty::Int("u8")));
                    if matches!((&rt, &lt), (Ty::Ref(..), Ty::Ref(..))) || (byte_lit && matches!(rt, Ty::Array(..))) {
                        // b"abc" against a byte slice / array (reference): compare contents as &[u8]
                        let st = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int("u8")))), false);
                        self.use_ty(&st);
                        let (code_s, rt_s) = if matches!(rt, Ty::Array(..)) { (format!("(&{})", code), Ty::Ref(Box::new(rt.clone()), false)) } else { (code.to_string(), rt.clone()) };
                        let sc = if self.fits(&st, &rt_s) { code_s } else { self.coerce(&code_s, &rt_s, &st).ok_or("byte-string pattern against a non-byte value")? };
                        let c = if self.fits(&st, &lt) { c } else { self.coerce(&c, &lt, &st).ok_or("byte-string pattern against a non-byte value")? };
                        let (a, b) = (self.fresh("pa"), self.fresh("pb"));
                        let eq = self.eq_code(&a, &b, &st)?;
                        conds.push(format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}; }})", cty(&st), a, sc, b, c, eq));
                    } else {
                        self.unify(&ty, &t, "pattern")?;
                        conds.push(if rt == Ty::Str { format!("fl_str_eq({}, {})", code, c) } else if matches!(rt, Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool) { format!("({} == {})", code, c) } else {
                            let (a, b) = (self.fresh("la"), self.fresh("lb"));
                            let eq = self.eq_code(&a, &b, &rt)?;
                            format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}; }})", cty(&rt), a, code, b, c, eq)
                        });
                    }
                }
            }
            Pat::Range(lo, hi, _) if matches!(&**hi, Expr::Var(v) if v == "..") => {
                let (a, at) = self.expr(lo, Some(&ty))?;
                self.unify(&ty, &at, "range pattern")?;
                conds.push(format!("({} >= {})", code, a));
            }
            Pat::Range(lo, hi, incl) if matches!(&**lo, Expr::Var(v) if v == "..") => {
                let (b, bt) = self.expr(hi, Some(&ty))?;
                self.unify(&ty, &bt, "range pattern")?;
                conds.push(format!("({} {} {})", code, if *incl { "<=" } else { "<" }, b));
            }
            Pat::Range(lo, hi, incl) => {
                let (a, at) = self.expr(lo, Some(&ty))?;
                let (b, bt) = self.expr(hi, Some(&ty))?;
                self.unify(&ty, &at, "range pattern")?;
                self.unify(&ty, &bt, "range pattern")?;
                // a range covering every value of the type always matches
                let lit = |e: &Expr| -> Option<i128> {
                    match e {
                        Expr::Int(s) => crate::syntax::int_lit(s),
                        Expr::Un("-", x) => match &**x { Expr::Int(s) => crate::syntax::int_lit(s).map(|v| -v), _ => None },
                        Expr::Char(c) => Some(*c as i128),
                        _ => None,
                    }
                };
                let bounds = match self.resolve(&ty) {
                    Ty::Char => Some((0i128, 0x10FFFF)),
                    Ty::Int(k) => match k {
                        "u8" => Some((0, u8::MAX as i128)),
                        "u16" => Some((0, u16::MAX as i128)),
                        "u32" => Some((0, u32::MAX as i128)),
                        "u64" | "usize" => Some((0, u64::MAX as i128)),
                        "i8" => Some((i8::MIN as i128, i8::MAX as i128)),
                        "i16" => Some((i16::MIN as i128, i16::MAX as i128)),
                        "i64" | "isize" => Some((i64::MIN as i128, i64::MAX as i128)),
                        "u128" | "i128" => None,
                        _ => Some((i32::MIN as i128, i32::MAX as i128)),
                    },
                    _ => None,
                };
                if let (Some((min, max)), Some(l), Some(h), true) = (bounds, lit(lo), lit(hi), *incl) {
                    if l <= min && h >= max {
                        return Ok((conds, binds));
                    }
                }
                conds.push(format!("({} >= {} && {} {} {})", code, a, code, if *incl { "<=" } else { "<" }, b));
            }
            Pat::Or(ps) => {
                let mut alts = Vec::new();
                let mut alt_binds: Vec<Vec<(String, Ty, String)>> = Vec::new();
                for q in ps {
                    let (c, b) = self.pat_test_m(q, code, &ty, by_ref, false)?;
                    alts.push(if c.is_empty() { "1".to_string() } else { format!("({})", c.join(" && ")) });
                    alt_binds.push(b);
                }
                if !(irrefutable && (self.or_covers(ps, &ty) || alts.iter().any(|a| a == "1"))) {
                    conds.push(format!("({})", alts.join(" || ")));
                }
                // each alternative binds the same names: pick the binding of whichever alternative matched
                if let Some(first) = alt_binds.first().cloned() {
                    for (k, (n, t, _)) in first.iter().enumerate() {
                        let last_b = alt_binds.last().unwrap().iter().find(|b| &b.0 == n).ok_or_else(|| format!("`{}` is not bound in every alternative", n))?;
                        self.unify(t, &last_b.1, "or-pattern")?;
                        let mut code_n = last_b.2.clone();
                        for (ai, ab) in alt_binds.iter().enumerate().rev().skip(1) {
                            let b = ab.iter().find(|b| &b.0 == n).ok_or_else(|| format!("`{}` is not bound in every alternative", n))?;
                            self.unify(t, &b.1, "or-pattern")?;
                            code_n = format!("({} ? {} : {})", alts[ai], b.2, code_n);
                        }
                        let _ = k;
                        binds.push((n.clone(), self.resolve(t), code_n));
                    }
                }
            }
            Pat::At(n, q) if n.starts_with('&') => {
                // `ref [mut] x @ P`: x borrows the matched place
                let (c, b) = self.pat_test_m(q, code, &ty, by_ref, irrefutable)?;
                conds.extend(c);
                binds.extend(b);
                let m = n.starts_with("&mut ");
                let name = n.trim_start_matches("&mut ").trim_start_matches('&').to_string();
                binds.push((name, Ty::Ref(Box::new(ty.clone()), m), format!("(&{})", code)));
            }
            Pat::At(n, q) => {
                let (c, b) = self.pat_test_m(q, code, &ty, by_ref, irrefutable)?;
                conds.extend(c);
                binds.extend(b);
                if by_ref > 0 {
                    binds.push((n.clone(), Ty::Ref(Box::new(ty.clone()), by_ref == 2), format!("(&{})", code)));
                } else {
                    binds.push((n.clone(), ty.clone(), code.to_string()));
                }
            }
            Pat::Rest(_) => return Err("`..` only works inside a slice pattern".into()),
            Pat::RefBind(..) => unreachable!(),
            Pat::Slice(ps) => {
                // over arrays, slices and Vecs (through a reference)
                if let Ty::ArrayN(e, _) = self.resolve(&ty) {
                    if !ps.iter().any(|q| matches!(q, Pat::Rest(_))) {
                        // `let [a, b] = arr` with an inferred length: the pattern fixes it
                        self.unify(&ty, &Ty::Array(e.clone(), ps.len()), "slice pattern")?;
                    }
                }
                let ty = match self.resolve(&ty) { t @ Ty::Array(..) => t, _ => ty.clone() };
                let (el, len, ptr, slice_mut) = match &self.resolve(&ty) {
                    Ty::Array(e, n) => ((**e).clone(), n.to_string(), format!("{}.a", code), true),
                    // a `[T]` place (behind a matched reference) is represented like `&[T]`
                    Ty::Slice(e) => ((**e).clone(), format!("{}.len", code), format!("{}.p", code), true),
                    Ty::Ref(s, m) if matches!(**s, Ty::Slice(_)) => {
                        let Ty::Slice(e) = &**s else { unreachable!() };
                        ((**e).clone(), format!("{}.len", code), format!("{}.p", code), *m)
                    }
                    Ty::Vec(e) => ((**e).clone(), format!("{}.len", code), format!("{}.p", code), true),
                    // an unsized slice place `*fat` (behind `&[..]` patterns or default binding modes)
                    Ty::Slice(e) if code.starts_with("(*") && code.ends_with(')') => {
                        let fat = &code[2..code.len() - 1];
                        ((**e).clone(), format!("({}).len", fat), format!("({}).p", fat), true)
                    }
                    _ => return Err(format!("slice pattern against {}", show(&self.deep(&ty)))),
                };
                let rest = ps.iter().position(|q| matches!(q, Pat::Rest(_)));
                let fixed = ps.len() - rest.is_some() as usize;
                let known = if let Ty::Array(_, n) = &self.resolve(&ty) { rest.map_or(*n == fixed, |_| *n >= fixed) } else { rest.is_some() && fixed == 0 };
                if !known {
                    conds.push(match rest {
                        None => format!("({} == {})", len, fixed),
                        Some(_) => format!("({} >= {})", len, fixed),
                    });
                }
                let by_ref_el = match &ty {
                    Ty::Ref(_, m) => if by_ref == 0 { if *m { 2 } else { 1 } } else if by_ref == 2 && !*m { 1 } else { by_ref },
                    _ => by_ref,
                };
                for (k, q) in ps.iter().enumerate() {
                    if let Pat::Rest(name) = q {
                        if let Some(n) = name {
                            let (n, shared, ref_mut) = if let Some(m) = n.strip_prefix("&mut ") {
                                (m.to_string(), false, true)
                            } else if let Some(m) = n.strip_prefix('&') {
                                (m.to_string(), true, false)
                            } else {
                                (n.clone(), false, false)
                            };
                            if let Ty::Array(_, total) = self.resolve(&ty) {
                                // the rest of an array is an array: by value, or a reference to it in place
                                let at = Ty::Array(Box::new(el.clone()), total.saturating_sub(fixed));
                                self.use_ty(&at);
                                let place = format!("(({}*)({} + {}))", cty(&at), ptr, k);
                                if by_ref > 0 || shared || ref_mut {
                                    binds.push((n, Ty::Ref(Box::new(at), ref_mut || (by_ref == 2 && !shared)), place));
                                } else {
                                    binds.push((n, at, format!("(*{})", place)));
                                }
                                continue;
                            }
                            let st = Ty::Ref(Box::new(Ty::Slice(Box::new(el.clone()))), ref_mut || (slice_mut && by_ref != 1 && !shared));
                            self.use_ty(&st);
                            binds.push((n, st.clone(), format!("(({}){{ {} + {}, {} - {} }})", cty(&st), ptr, k, len, fixed)));
                        }
                        continue;
                    }
                    let idx = match rest {
                        // (a known array length gives the plain index: the place is then recognisable as that element)
                        Some(r) if k > r => match len.parse::<usize>() {
                            Ok(n) if n >= ps.len() - k => (n - (ps.len() - k)).to_string(),
                            _ => format!("({} - {})", len, ps.len() - k),
                        },
                        _ => k.to_string(),
                    };
                    let (c, b) = self.pat_test_m(q, &format!("{}[{}]", ptr, idx), &el, by_ref_el, false)?;
                    conds.extend(c);
                    binds.extend(b);
                }
            }
            Pat::Tuple(ps) => {
                let ts = match &ty {
                    Ty::Tuple(ts) => ts.clone(),
                    Ty::Unit if ps.is_empty() => vec![],
                    Ty::Var(_) if ps.is_empty() => {
                        self.unify(&ty, &Ty::Unit, "unit pattern")?;
                        vec![]
                    }
                    Ty::Var(_) => {
                        let ts: Vec<Ty> = ps.iter().map(|_| self.new_var()).collect();
                        self.unify(&ty, &Ty::Tuple(ts.clone()), "tuple pattern")?;
                        ts
                    }
                    Ty::Unit | Ty::Never if ps.is_empty() => return Ok((conds, binds)),
                    _ => return Err(format!("tuple pattern against {}", show(&self.deep(&ty)))),
                };
                if ts.len() != ps.len() {
                    return Err(format!("tuple pattern has {} parts, the value has {}", ps.len(), ts.len()));
                }
                for (k, (q, t)) in ps.iter().zip(&ts).enumerate() {
                    let (c, b) = self.pat_test_m(q, &format!("{}.m_{}", code, k), t, by_ref, irrefutable)?;
                    conds.extend(c);
                    binds.extend(b);
                }
            }
            Pat::Variant(name, ps) => {
                let last = name.rsplit("::").next().unwrap();
                match &ty {
                    Ty::Opt(i) if matches!(last, "Some" | "None") => {
                        if last == "None" {
                            conds.push(format!("(!{})", opt_is(&cty(&self.deep_open_with(&ty, true)), code)));
                        } else {
                            conds.push(format!("({})", opt_is(&cty(&self.deep_open_with(&ty, true)), code)));
                            let q = ps.first().ok_or("Some(..) pattern needs one part")?;
                            let (c, b) = self.pat_test_m(q, &opt_val(&cty(&self.deep_open_with(&ty, true)), code), i, by_ref, false)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    Ty::Res(o, e) if matches!(last, "Ok" | "Err") => {
                        let (tag, field, t) = if last == "Ok" { (0, "ok", o) } else { (1, "err", e) };
                        conds.push(format!("({}.tag == {})", code, tag));
                        let q = ps.first().ok_or("Ok/Err pattern needs one part")?;
                        let (c, b) = self.pat_test_m(q, &format!("{}.u.{}", code, field), t, by_ref, false)?;
                        conds.extend(c);
                        binds.extend(b);
                    }
                    Ty::Named(_) | Ty::App(..) if enum_variants(self.g, &ty).is_some() => {
                        let vs = enum_variants(self.g, &ty).unwrap();
                        let Some(k) = vs.iter().position(|v| v.0 == last) else {
                            // a constant of the enum type used as a pattern (FOO, Type::CONST): compare by value
                            let cn = self.norm(name);
                            if ps.is_empty() && (self.g.consts.contains_key(cn.as_str()) || self.g.consts.contains_key(name.as_str())) {
                                let (c, t) = self.var(name, Some(&ty))?;
                                self.unify(&ty, &t, "pattern")?;
                                let (a, b) = (self.fresh("ka"), self.fresh("kb"));
                                let eq = self.eq_code(&a, &b, &ty)?;
                                conds.push(format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}; }})", cty(&ty), a, code, b, c, eq));
                                if irrefutable && !conds.is_empty() {
                                    return Err("refutable pattern in `let` (use `if let` or `match`)".into());
                                }
                                return Ok((conds, binds));
                            }
                            return Err(format!("no variant {} in {}", last, show(&ty)));
                        };
                        let (vn, fs, _) = &vs[k];
                        if !ps.is_empty() && ps.len() != fs.len() {
                            return Err(format!("pattern {} has {} parts, the variant has {}", name, ps.len(), fs.len()));
                        }
                        let only = vs.len() == 1;
                        if !only {
                            conds.push(format!("({}.tag == {})", code, enum_tag(self.g, &self.deep(&ty), k)));
                        }
                        for (q, (f, ft)) in ps.iter().zip(fs) {
                            let (c, b) = self.pat_test_m(q, &format!("{}.u.v_{}.m_{}", code, vn, f), ft, by_ref, only && irrefutable)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    Ty::Named(_) | Ty::App(..) if struct_fields(self.g, &ty).map_or(false, |s| s.1) => {
                        let fs = struct_fields(self.g, &ty).unwrap().0;
                        let unsized_v = unsized_app(&self.deep(&ty));
                        for (q, (f, ft)) in ps.iter().zip(&fs) {
                            // an unsized struct's fields are reached through its fat pointer
                            let fc = match unsized_v {
                                true => self.unsized_field(code, &ty, f)?.map(|x| x.0).unwrap_or_default(),
                                false => format!("{}.m_{}", code, f),
                            };
                            let (c, b) = self.pat_test_m(q, &fc, ft, by_ref, irrefutable)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    Ty::Var(_) if matches!(last, "Some" | "None" | "Ok" | "Err") => {
                        return Err("type annotations needed before matching on this value".into());
                    }
                    Ty::Int(_) | Ty::Float(_) | Ty::Char if ps.is_empty() && matches!(name.rsplit("::").next(), Some("MIN" | "MAX")) => {
                        // u8::MAX / i32::MIN as a pattern
                        let (c, t) = self.var(name, Some(&ty))?;
                        self.unify(&ty, &t, "pattern")?;
                        conds.push(format!("({} == {})", code, c));
                    }
                    _ if ps.is_empty() && self.g.consts.contains_key(name.as_str()) => {
                        let (c, t) = self.var(name, None)?;
                        // a reference constant against the (auto-dereferenced) value: compare the referents
                        let (c, t) = match (self.resolve(&t), self.resolve(&ty)) {
                            (Ty::Ref(i, _), r) if !matches!(r, Ty::Ref(..)) && !matches!(*i, Ty::Slice(_) | Ty::Str | Ty::Dyn(_)) => (format!("(*{})", c), *i),
                            _ => (c, t),
                        };
                        self.unify(&ty, &t, "pattern")?;
                        let rt = self.resolve(&ty);
                        conds.push(if rt == Ty::Str { format!("fl_str_eq({}, {})", code, c) } else if matches!(rt, Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool) { format!("({} == {})", code, c) } else {
                            // a constant of a compound type compares by PartialEq
                            let (a, b) = (self.fresh("la"), self.fresh("lb"));
                            let eq = self.eq_code(&a, &b, &rt)?;
                            format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}; }})", fty(&rt), a, sval(&rt, code), b, sval(&rt, &c), eq)
                        });
                    }
                    _ if ps.is_empty() && !name.contains("::") => {
                        binds.push((name.clone(), ty.clone(), code.to_string()));
                    }
                    // a std constant as a pattern (`io::ErrorKind::NotFound`, `ExitCode::SUCCESS`)
                    Ty::Int(_) if ps.is_empty() && crate::ext::std_const(name).is_some() => {
                        let (c, _) = crate::ext::std_const(name).unwrap();
                        conds.push(format!("({} == {})", code, c));
                    }
                    _ => return Err(format!("pattern {} does not match type {}", name, show(&self.deep(&ty)))),
                }
            }
            // `None { .. }` / `Option::None::<u8> { .. }`: Option's variants in braces
            Pat::Struct(name, fs, _) if fs.is_empty() && matches!(name.trim_start_matches("std::").trim_start_matches("option::").trim_start_matches("Option::"), "None" | "Some") && !self.g.enums.contains_key("Option") => {
                let vn = name.rsplit("::").next().unwrap().to_string();
                let q = if vn == "None" { Pat::Variant(vn, vec![]) } else { Pat::Variant(vn, vec![Pat::Wild]) };
                return self.pat_test_m(&q, code, &ty, by_ref, irrefutable);
            }
            Pat::Struct(name, fs, rest) => {
                // a struct pattern against a not-yet-known type names that type
                let ty = if let Ty::Var(_) = ty {
                    match self.pat_type_hint(p) {
                        Some(h) => {
                            self.unify(&ty, &h, "pattern")?;
                            self.resolve(&ty)
                        }
                        None => ty,
                    }
                } else {
                    ty
                };
                let (fields, prefix, cond) = if let Some((ety, k, _)) = self.variant(name, Some(&ty)) {
                    self.unify(&ty, &ety, "pattern")?;
                    let vn = name.rsplit("::").next().unwrap();
                    let vf = enum_variants(self.g, &self.resolve(&ty)).map(|v| v[k].1.clone()).unwrap_or_default();
                    let only = enum_variants(self.g, &self.resolve(&ty)).map_or(false, |v| v.len() == 1);
                    (vf, format!("{}.u.v_{}.", code, vn), if only { None } else { Some(format!("({}.tag == {})", code, enum_tag(self.g, &self.deep(&ty), k))) })
                } else if let Some((f, _)) = struct_fields(self.g, &ty) {
                    (f, format!("{}.", code), None)
                } else {
                    return Err(format!("unknown struct pattern {}", name));
                };
                conds.extend(cond);
                let is_union = matches!(&ty, Ty::Named(x) | Ty::App(x, _) if self.g.structs.get(x).map_or(false, |d| d.union));
                if !rest && fs.len() != fields.len() && !(is_union && fs.len() == 1) {
                    return Err(format!("pattern {} must list every field or end with `..`", name));
                }
                let unsized_v = unsized_app(&self.deep(&ty));
                for (f, q) in fs {
                    let ft = fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} in {}", f, name))?;
                    let fc = match unsized_v {
                        true => self.unsized_field(code, &ty, f)?.map(|x| x.0).unwrap_or_default(),
                        false => format!("{}m_{}", prefix, f),
                    };
                    let (c, b) = self.pat_test_m(q, &fc, &ft, by_ref, false)?;
                    conds.extend(c);
                    binds.extend(b);
                }
            }
        }
        if irrefutable && !conds.is_empty() {
            return Err("refutable pattern in `let` (use `if let` or `match`)".into());
        }
        Ok((conds, binds))
    }

    fn destructure_assign(&mut self, l: &Expr, code: &str, ty: &Ty) -> R<String> {
        let is_rest = |e: &Expr| matches!(e, Expr::Range(a, b, false) if matches!((&**a, &**b), (Expr::Var(x), Expr::Var(y)) if x == ".." && y == ".."));
        let ty = self.resolve(ty);
        // positional parts with an optional `..`: (index into the value, sub-expression)
        let spread = |es: &[Expr], n: usize| -> R<Vec<(usize, Expr)>> {
            let rest = es.iter().position(|e| is_rest(e));
            let fixed = es.len() - rest.is_some() as usize;
            if (rest.is_none() && fixed != n) || fixed > n {
                return Err(format!("destructuring assignment has {} parts, the value has {}", fixed, n));
            }
            let mut v = Vec::new();
            for (k, e) in es.iter().enumerate() {
                match rest {
                    Some(r) if k == r => continue,
                    Some(r) if k > r => v.push((n - (es.len() - k), e.clone())),
                    _ => v.push((k, e.clone())),
                }
            }
            Ok(v)
        };
        let mut out = String::new();
        match (l, &ty) {
            (Expr::Var(v), _) if v == "_" => {}
            (Expr::Tuple(es), Ty::Tuple(ts)) => {
                for (k, e) in spread(es, ts.len())? {
                    out.push_str(&self.destructure_assign(&e, &format!("{}.m_{}", code, k), &ts[k])?);
                }
            }
            (Expr::Tuple(es), Ty::Unit) if es.iter().all(|e| is_rest(e)) => {}
            (Expr::Block(b), _) if b.stmts.is_empty() && b.tail.is_none() => {
                self.unify(&ty, &Ty::Unit, "assignment")?;
            }
            (e, _) if is_rest(e) => {}
            (Expr::Array(es), Ty::Array(el, n)) => {
                for (k, e) in spread(es, *n)? {
                    out.push_str(&self.destructure_assign(&e, &format!("{}.a[{}]", code, k), el)?);
                }
            }
            (Expr::Call(name, _, es), _) if struct_fields(self.g, &ty).map_or(false, |s| s.1) => {
                let fs = struct_fields(self.g, &ty).unwrap().0;
                let _ = name;
                for (k, e) in spread(es, fs.len())? {
                    out.push_str(&self.destructure_assign(&e, &format!("{}.m_{}", code, fs[k].0), &fs[k].1)?);
                }
            }
            (Expr::Call(_, _, es), _) if enum_variants(self.g, &ty).map_or(false, |v| v.len() == 1) => {
                let (vn, fs, _) = enum_variants(self.g, &ty).unwrap().remove(0);
                for (k, e) in spread(es, fs.len())? {
                    out.push_str(&self.destructure_assign(&e, &format!("{}.u.v_{}.m_{}", code, vn, fs[k].0), &fs[k].1)?);
                }
            }
            (Expr::StructLit(_, es), _) if struct_fields(self.g, &ty).is_some() => {
                let fs = struct_fields(self.g, &ty).unwrap().0;
                for (f, e) in es {
                    if f == ".." {
                        continue;
                    }
                    let ft = fs.iter().find(|x| &x.0 == f).map(|x| x.1.clone()).ok_or_else(|| format!("no field {}", f))?;
                    out.push_str(&self.destructure_assign(e, &format!("{}.m_{}", code, f), &ft)?);
                }
            }
            _ => {
                if !is_lvalue(l) {
                    return Err("can only assign to a variable, field, index or *reference".into());
                }
                let mut flag = None;
                if let Expr::Var(n) = l {
                    if let Some((_, c)) = self.lookup(n) {
                        self.moved.remove(&c);
                        if self.flags.contains(&c) {
                            flag = Some(c);
                        }
                    }
                }
                let (lc, lt) = self.expr(l, None)?;
                self.unify(&lt, &ty, "assignment")?;
                match flag {
                    // a local with a drop flag: drop what it held, take the new value, mark it live
                    Some(c) => {
                        let glue = self.drop_glue(&lc, &self.deep(&ty))?;
                        out.push_str(&format!("if (df_{c}) {{ {} }} {} = {}; df_{c} = 1; ", glue, lc, code, c = c));
                    }
                    None => out.push_str(&format!("{} = {}; ", lc, code)),
                }
            }
        }
        Ok(out)
    }

    // do these or-pattern alternatives (variants with plain-binding parts) cover every variant of the type?
    fn or_covers(&self, ps: &[Pat], ty: &Ty) -> bool {
        // a part that always matches: a binding, or a struct / tuple pattern made of such parts
        fn always(g: &Globals, q: &Pat) -> bool {
            match q {
                Pat::Bind(_) | Pat::Wild | Pat::RefBind(..) | Pat::Rest(None) => true,
                Pat::Tuple(ps) => ps.iter().all(|x| always(g, x)),
                Pat::At(_, x) => always(g, x),
                Pat::Struct(n, fs, _) => g.structs.contains_key(n.rsplit("::").next().unwrap_or("")) && fs.iter().all(|(_, x)| always(g, x)),
                Pat::Variant(n, ps) => !ps.is_empty() && g.structs.contains_key(n.rsplit("::").next().unwrap_or("")) && ps.iter().all(|x| always(g, x)),
                _ => false,
            }
        }
        let g = self.g;
        let trivial = |q: &Pat| always(g, q);
        if ps.iter().any(trivial) {
            return true;
        }
        let rty = self.resolve(ty);
        if matches!(rty, Ty::Bool) {
            let has_t = ps.iter().any(|q| matches!(q, Pat::Lit(e) if matches!(&**e, Expr::Bool(true))));
            let has_f = ps.iter().any(|q| matches!(q, Pat::Lit(e) if matches!(&**e, Expr::Bool(false))));
            if has_t && has_f {
                return true;
            }
        }
        if let Ty::Tuple(ts) = &rty {
            if !ts.is_empty() && ps.iter().all(|q| matches!(q, Pat::Tuple(qs) if qs.len() == ts.len())) {
                for col in 0..ts.len() {
                    let others_ok = ps.iter().all(|q| {
                        let Pat::Tuple(qs) = q else { return false };
                        qs.iter().enumerate().all(|(k, x)| k == col || trivial(x))
                    });
                    if others_ok {
                        let col_pats: Vec<Pat> = ps.iter().map(|q| { let Pat::Tuple(qs) = q else { unreachable!() }; qs[col].clone() }).collect();
                        if self.or_covers(&col_pats, &ts[col]) {
                            return true;
                        }
                    }
                }
            }
        }
        let mut names = Vec::new();
        for q in ps {
            match q {
                Pat::Variant(n, qs) if qs.iter().all(trivial) => names.push(n.rsplit("::").next().unwrap_or("").to_string()),
                Pat::Struct(n, fs, _) if fs.iter().all(|(_, q)| trivial(q)) => names.push(n.rsplit("::").next().unwrap_or("").to_string()),
                q if trivial(q) => return true,
                _ => return false,
            }
        }
        let all: Vec<String> = match rty {
            Ty::Opt(_) => vec!["Some".into(), "None".into()],
            Ty::Res(..) => vec!["Ok".into(), "Err".into()],
            t => match enum_variants(self.g, &t) {
                Some(vs) => vs.iter().map(|v| v.0.clone()).collect(),
                None => return false,
            },
        };
        all.iter().all(|a| names.contains(a))
    }

    fn match_expr(&mut self, scrut: &Expr, arms: &[(Pat, Option<Expr>, Expr)], expect: Option<&Ty>) -> R<(String, Ty)> {
        // a guarded arm with or-patterns that bind: when the guard fails for one alternative the next is tried,
        // so each alternative becomes an arm of its own
        if arms.iter().any(|(p, g, _)| g.is_some() && pat_has_or(p) && !crate::emit::pat_names_of(p).is_empty()) {
            let mut out = Vec::new();
            for (p, g, b) in arms {
                if g.is_some() && pat_has_or(p) {
                    for alt in or_alternatives(p) {
                        out.push((alt, g.clone(), b.clone()));
                    }
                } else {
                    out.push((p.clone(), g.clone(), b.clone()));
                }
            }
            return self.match_expr(scrut, &out, expect);
        }
        // a `ref mut` binding borrows the scrutinee place mutably (a user Deref goes through deref_mut)
        self.want_mut = arms.iter().any(|a| pat_has_ref_mut(&a.0));
        let r = self.scrutinee(scrut);
        self.want_mut = false;
        let (sc, st, tmp_decls, tmp_drops) = r?;
        let st = self.resolve(&st);
        let m = self.fresh("m");
        let alias = is_addressable(scrut) && arms.iter().any(|a| pat_has_ref(&a.0));
        let m_decl = if matches!(st, Ty::Unit | Ty::Never) { format!("{}; char {} = 0; (void){};", sc, m, m) } else if alias { format!("{}* {} = &({});", cty(&st), m, sc) } else { format!("{} {} = {};", cty(&st), m, sc) };
        let (m_decl, alias) = match &st {
            // `match *s` on a slice: hold the fat pointer, patterns see the place `(*m)`
            Ty::Slice(_) if sc.starts_with("(*") && sc.ends_with(')') => (format!("{} {} = {};", cty(&st), m, &sc[2..sc.len() - 1]), true),
            _ => (m_decl, alias),
        };
        let m = if alias { format!("(*{})", m) } else { m };
        let end = self.fresh("mend");
        let r = self.fresh("mr");
        let mut ty = Ty::Never;
        let mut parts: Vec<(String, String, String, String, Ty, String)> = Vec::new();
        let mut hint = expect.cloned();
        let mut hint_from_arm = false;
        let closure_arity = |x: &Self, e: &Expr| -> Option<usize> {
            match e {
                Expr::Closure(ps, _) => Some(ps.len()),
                Expr::Var(n) => match x.lookup(n) {
                    Some((Ty::Closure(id), _)) if id < GLOBAL_CLOSURE => Some(x.closures[id].0.len()),
                    _ => None,
                },
                _ => None,
            }
        };
        let clos: Vec<usize> = arms.iter().filter_map(|a| closure_arity(self, &a.2)).collect();
        let same_var = {
            let names: Vec<&String> = arms.iter().filter_map(|a| if let Expr::Var(n) = &a.2 { Some(n) } else { None }).collect();
            names.len() == clos.len() && names.windows(2).all(|w| w[0] == w[1])
        };
        if hint.is_none() && !same_var && clos.len() >= 2 && clos.iter().all(|k| *k == clos[0]) && arms.iter().all(|a| closure_arity(self, &a.2).is_some() || matches!(a.2, Expr::Macro(..))) {
            // several closures in one match: they meet at a fn pointer type
            hint = Some(Ty::FnPtr((0..clos[0]).map(|_| self.new_var()).collect(), Box::new(self.new_var()), 0));
        }
        if hint.is_none() && arms.iter().any(|a| matches!(a.2, Expr::Closure(..))) {
            // arms mixing closures and fn items: the closures become fn pointers of the fn item's type
            for a in arms {
                if let Expr::Var(n) = &a.2 {
                    let nn = self.norm(n);
                    if self.lookup(n).is_none() && self.g.funcs.get(nn.as_str()).map_or(false, |f| f.generics.is_empty() && f.self_kind.is_none()) {
                        if let Ok((_, t @ Ty::FnPtr(..))) = self.var(n, None) {
                            hint = Some(t);
                            break;
                        }
                    }
                }
            }
        }
        let own = {
            let pats: Vec<&Pat> = arms.iter().map(|a| &a.0).collect();
            self.pat_owns(scrut, &st, &m, &pats)?
        };
        let before = self.moved.clone();
        let mut all_moved = before.clone();
        for (p, guard, body) in arms {
            self.moved = before.clone();
            self.scopes.push(vec![]);
            let (conds, binds) = self.pat_test(p, &m, &st, false, false)?;
            let arm_binds = binds.clone();
            let mut pre = String::new();
            for (n, bt, code) in binds {
                let cn = self.fresh(&n);
                pre.push_str(&format!("{}; ", vdecl(&self.resolve(&bt), &cn, &code)));
                self.scopes.last_mut().unwrap().push((n, bt, cn));
            }
            // leaving the arm early also ends the scrutinee (what this pattern left of it, its temporaries)
            let cleanups_before = self.cleanups.len();
            {
                let rest = self.pat_arm3(&own, &m, &st, &arm_binds)?.2;
                self.cleanups.push((self.scopes.len() - 1, format!("{}{}", rest, tmp_drops)));
            }
            let mut close = String::new();
            // the `let`s of an if-let guard: (ownership, scrutinee, its type, bindings, its temporaries' drops)
            let mut guard_lets: Vec<(PatOwn, String, Ty, Vec<(String, Ty, String)>, String)> = Vec::new();
            let g = match guard {
                Some(gx) if guard_has_let(gx) => {
                    // an if-let guard: evaluate each element in order, binding pattern variables for the body
                    let mut items = Vec::new();
                    flatten_and(gx, &mut items);
                    let mut closes: Vec<String> = Vec::new();
                    for it in items {
                        match it {
                            Expr::IfLet(q, e, _, None) => {
                                let (ec, et, tmp_decls, tmp_drops) = self.scrutinee(e)?;
                                let tmp = self.fresh("gl");
                                let gown = self.pat_owns(e, &et, &tmp, &[q])?;
                                let (qc, qb) = self.pat_test(q, &tmp, &et, false, false)?;
                                pre.push_str(&format!("{{ {}{} {} = {}; if ({}) {{ ", tmp_decls, cty(&et), tmp, ec, if qc.is_empty() { "1".to_string() } else { qc.join(" && ") }));
                                self.scopes.push(vec![]);
                                for (n, bt, code) in qb.iter().cloned() {
                                    let cn = self.fresh(&n);
                                    pre.push_str(&format!("{} {} = {}; ", cty(&bt), cn, code));
                                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                                }
                                // a later part of the guard fails: this `let` ends (its bindings, the rest of a
                                // temporary scrutinee, its temporaries); it did not match: the temporary drops whole
                                let (mut hit, mut miss) = (String::new(), String::new());
                                if matches!(gown, PatOwn::Temp) {
                                    let (_, sc, rest) = self.pat_arm3(&gown, &tmp, &et, &qb)?;
                                    self.cleanups.push((self.scopes.len() - 1, format!("{}{}", rest, tmp_drops)));
                                    hit = sc + &rest;
                                    miss = self.drop_glue(&tmp, &et)?;
                                } else {
                                    self.cleanups.push((self.scopes.len() - 1, tmp_drops.clone()));
                                }
                                closes.push(format!("{}}} else {{ {}}} {}}} ", hit, miss, tmp_drops));
                                guard_lets.push((gown, tmp, et, qb, tmp_drops));
                            }
                            c => {
                                let (gc, gt) = self.condition(c)?;
                                self.unify(&Ty::Bool, &gt, "match guard")?;
                                pre.push_str(&format!("if ({}) {{ ", gc));
                                closes.push("} ".into());
                            }
                        }
                    }
                    closes.reverse();
                    close = closes.concat();
                    "1".into()
                }
                Some(gx) => {
                    let before = self.pending_unlocks.len();
                    let (gc, gt) = self.expr(gx, Some(&Ty::Bool))?;
                    self.unify(&Ty::Bool, &gt, "match guard")?;
                    // a diverging guard (`x if return`): still a condition in C
                    let gc = if self.resolve(&gt) == Ty::Never { format!("({{ {}; 0; }})", gc) } else { gc };
                    // temporaries of the guard (mutex guards) end with it
                    let un: Vec<String> = self.pending_unlocks.drain(before..).collect();
                    if un.is_empty() { gc } else { format!("({{ bool __g = {}; {} __g; }})", gc, un.join(" ")) }
                }
                None => "1".into(),
            };
            let clears_before = self.pending_clears.len();
            // `x => ..` binding the whole scrutinee by value moves it into the arm: it drops when the arm ends
            let whole_move = matches!(p, Pat::Bind(_)) && matches!(scrut, Expr::Var(_)) && !self.is_copy(&st) && !has_var(&self.deep(&st)) && needs_drop_glue(self.g, &self.deep(&st), 0);
            let whole_move = whole_move && matches!(own, PatOwn::No);
            if whole_move {
                self.consume(scrut, &st);
            }
            let (bc, bt) = match &hint {
                Some(h) if !matches!(self.resolve(h), Ty::Unit | Ty::Never | Ty::Var(_)) => match self.expr_coerce(body, &h.clone()) {
                    Ok(r) => r,
                    // the hint only came from an earlier arm: this arm may be the more general type
                    Err(_) if hint_from_arm && matches!(self.resolve(h), Ty::Ref(..)) => self.expr(body, None)?,
                    Err(e) => return Err(e),
                },
                _ => self.expr(body, hint.as_ref())?,
            };
            self.cleanups.truncate(cleanups_before);
            // the arm ran: the guard's `let`s end after its body, newest first
            let bc = if guard_lets.is_empty() {
                bc
            } else {
                let (mut g_enter, mut g_exit) = (String::new(), String::new());
                for (gown, tmp, et, qb, tmp_drops) in guard_lets.iter().rev() {
                    let (en, sc, rest) = self.pat_arm3(gown, tmp, et, qb)?;
                    g_enter.push_str(&en);
                    g_exit.push_str(&format!("{}{}{}", sc, rest, tmp_drops));
                    self.scopes.pop();
                }
                if self.resolve(&bt) == Ty::Never || g_exit.is_empty() {
                    if g_enter.is_empty() { bc } else { format!("({{ {}{}; }})", g_enter, bc) }
                } else if matches!(self.resolve(&bt), Ty::Unit) {
                    format!("({{ {}{}; {} }})", g_enter, bc, g_exit)
                } else {
                    format!("({{ {}{} __ga = {}; {} __ga; }})", g_enter, fty(&self.resolve(&bt)), bc, g_exit)
                }
            };
            let bc = if whole_move {
                let scope = self.scopes.last().cloned().unwrap_or_default();
                let drops = self.drop_calls(&scope)?;
                if drops.is_empty() {
                    bc
                } else if matches!(self.resolve(&bt), Ty::Unit | Ty::Never) {
                    format!("({{ {}; {} }})", bc, drops)
                } else {
                    format!("({{ {} __ar = {}; {} __ar; }})", fty(&self.resolve(&bt)), bc, drops)
                }
            } else {
                // the bindings drop where the arm ends, then what the pattern left in a temporary scrutinee
                let (enter, exit) = self.pat_arm(&own, &m, &st, &arm_binds)?;
                if self.resolve(&bt) == Ty::Never || exit.is_empty() {
                    if enter.is_empty() { bc } else { format!("({{ {}{}; }})", enter, bc) }
                } else if matches!(self.resolve(&bt), Ty::Unit) {
                    format!("({{ {}{}; {} }})", enter, bc, exit)
                } else {
                    format!("({{ {}{} __ar = {}; {} __ar; }})", enter, fty(&self.resolve(&bt)), bc, exit)
                }
            };
            // moves in this arm clear their drop flags only when the arm runs
            let bc = if self.pending_clears.len() > clears_before {
                let cl: Vec<String> = self.pending_clears.drain(clears_before..).collect();
                format!("({{ {} {}; }})", cl.join(" "), bc)
            } else {
                bc
            };
            self.scopes.pop();
            ty = match self.join(&ty, &bt, "match arms") {
                Ok(t) => t,
                Err(e) => {
                    // a later arm of a more general type (`&v` then `&v[..]`): the earlier arms coerce to it
                    let mut recoded = Vec::new();
                    for (k, part) in parts.iter().enumerate() {
                        if self.resolve(&part.4) == Ty::Never {
                            continue;
                        }
                        match self.coerce(&part.3, &part.4, &bt) {
                            Some(c) => recoded.push((k, c)),
                            None => return Err(e),
                        }
                    }
                    for (k, c) in recoded {
                        parts[k].3 = c;
                        parts[k].4 = bt.clone();
                    }
                    hint = Some(bt.clone());
                    bt.clone()
                }
            };
            if self.resolve(&bt) != Ty::Never && hint.is_none() {
                hint = Some(bt.clone());
                hint_from_arm = true;
            }
            let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
            // (a diverging arm coerced to the match's type still never finishes)
            let arm_ends = self.resolve(&bt) != Ty::Never && !always_diverges(body);
            parts.push((cond, pre, g, bc, bt, close));
            let arm_moved = std::mem::take(&mut self.moved);
            if arm_ends {
                all_moved.extend(arm_moved);
            }
        }
        self.moved = all_moved;
        let valued = !matches!(self.resolve(&ty), Ty::Unit | Ty::Never);
        let mut s = format!("({{ {}{} ", tmp_decls, m_decl);
        if valued {
            s.push_str(&format!("{} {}; ", cty(&ty), r));
        }
        for (cond, pre, g, bc, bt, close) in parts {
            let set = if valued && self.resolve(&bt) != Ty::Never { format!("{} = {};", r, bc) } else { format!("{};", bc) };
            s.push_str(&format!("if ({}) {{ {}if ({}) {{ {} goto {}; }} {}}} ", cond, pre, g, set, end, close));
        }
        s.push_str(&format!("fl_panic(\"internal error: entered unreachable code: no match arm matched\"); {}: ; {}", end, tmp_drops));
        if valued {
            s.push_str(&format!("{}; ", r));
        }
        s.push_str("})");
        Ok((s, ty))
    }

    pub fn display_code(&mut self, c: &str, t: &Ty, sp: &Spec, stream: &str) -> R<String> {
        let t = self.deep(t);
        // a fn pointer prints its address too
        if let Ty::FnPtr(..) = &t {
            let (w, al, fill) = (sp.width.map_or("0".to_string(), |w| w.to_string()), if sp.align == '\0' { "0".to_string() } else { format!("'{}'", sp.align) }, format!("'{}'", sp.fill));
            return Ok(format!("{{ char __b[48]; snprintf(__b, sizeof __b, \"%p\", (void*)({})); fl_out({}, __b, {}, {}, {}, 1); }}", c, stream, w, al, fill));
        }
        // a raw pointer prints its address (Debug and {:p})
        if let Ty::Ptr(i, _) = &t {
            let a = match self.resolve(i) {
                Ty::Slice(_) => format!("(void*)({}).p", c),
                Ty::Dyn(_) => format!("(void*)({}).d", c),
                _ => format!("(void*)({})", c),
            };
            let (w, al, fill) = (sp.width.map_or("0".to_string(), |w| w.to_string()), if sp.align == '\0' { "0".to_string() } else { format!("'{}'", sp.align) }, format!("'{}'", sp.fill));
            return Ok(format!("{{ char __b[48]; snprintf(__b, sizeof __b, \"%p\", {}); fl_out({}, __b, {}, {}, {}, 1); }}", a, stream, w, al, fill));
        }
        if let Ty::Ref(i, _) | Ty::Boxed(i) = &t {
            if let Ty::Dyn(tr) = &**i {
                if matches!(tr.as_str(), "Debug" | "Display") && !self.g.trait_sigs.contains_key(tr.as_str()) {
                    return Ok(format!("{{ fl_dyn __dd = {}; ((void (*)(const void*, FILE*))__dd.vt[0])(__dd.d, {}); }}", c, stream));
                }
                // dyn Error prints through its impl's Display / Debug (the prelude's hidden methods)
                let base = crate::syntax::dyn_base(tr);
                let hidden = if sp.debug { "__fl_debug" } else { "__fl_display" };
                if self.g.trait_sigs.get(base.as_str()).map_or(false, |v| v.iter().any(|f| f.name.ends_with(hidden))) {
                    let tr = tr.clone();
                    self.scopes.push(vec![("__fl_fmtf".into(), Ty::Ref(Box::new(Ty::Formatter), true), stream.to_string())]);
                    let r = self.dyn_call("__dd", &tr, hidden, &[Expr::Var("__fl_fmtf".into())]);
                    self.scopes.pop();
                    let (call, _) = r?;
                    return Ok(format!("{{ fl_dyn __dd = {}; (void)({}); }}", c, call));
                }
                // dyn Any's Debug hides the value
                if tr == "Any" && sp.debug && !self.g.trait_sigs.contains_key("Any") {
                    return Ok(format!("fputs(\"Any {{ .. }}\", {});", stream));
                }
            }
        }
        let w = sp.width_expr.clone().unwrap_or_else(|| sp.width.map_or(0, |w| w as i64).to_string());
        let (al, fill) = (if sp.align == '\0' { "0".to_string() } else { format!("'{}'", sp.align) }, if sp.zero { "'0'".to_string() } else { format!("'{}'", sp.fill) });
        if sp.debug && sp.alt {
            // {:#?}: the same Debug output, laid out one item per line
            let inner = self.display_code(c, &t, &Spec { debug: true, width: sp.width, width_expr: sp.width_expr.clone(), ..Default::default() }, stream)?;
            return Ok(format!("{{ fl_pretty = 1; fl_ind = 0; {} fl_pretty = 0; }}", inner));
        }
        if let (Ty::Int(_), 'x' | 'X' | 'o' | 'b') = (&t, sp.kind) {
            let bits = int_bits(&t);
            let prefix = if sp.alt { match sp.kind { 'x' | 'X' => "0x", 'o' => "0o", _ => "0b" } } else { "" };
            return Ok(format!("{{ char __b[80]; fl_radix(__b, (uint64_t)({}) & (~0ULL >> (64 - {})), '{}'); fl_out_prefixed({}, \"{}\", __b, {}, {}, {}, {}); }}", c, bits, sp.kind, stream, prefix, w, al, fill, sp.zero as u8));
        }
        if let (Ty::Float(_) | Ty::Int(_), 'e' | 'E') = (&t, sp.kind) {
            let prec = sp.prec.map(|p| p as i64).unwrap_or(-1);
            return Ok(format!("{{ char __b[80]; fl_exp(__b, (double)({}), {}, {}); fl_out({}, __b, {}, {}, {}, 1); }}", c, prec, (sp.kind == 'E') as u8, stream, w, al, fill));
        }
        Ok(match &t {
            Ty::Int(n) if *n == "i128" || *n == "u128" => {
                format!("{{ char __b[48]; fl_fmt128(__b, (fl_u128)({}), {}, {}); fl_out({}, __b, {}, {}, {}, 1); }}", c, signed(&t) as u8, sp.plus as u8, stream, w, al, fill)
            }
            Ty::Int(_) => {
                let (f, cast) = if signed(&t) { (if sp.plus { "%+lld" } else { "%lld" }, "(long long)") } else { ("%llu", "(unsigned long long)") };
                format!("{{ char __b[48]; snprintf(__b, sizeof __b, \"{}\", {}({})); fl_out({}, __b, {}, {}, {}, 1); }}", f, cast, c, stream, w, al, fill)
            }
            Ty::Float(_) if sp.prec_expr.is_some() => format!("{{ char __b[400]; snprintf(__b, sizeof __b, \"%{}.*f\", (int)({}), (double)({})); fl_out({}, __b, {}, {}, {}, 1); }}", if sp.plus { "+" } else { "" }, sp.prec_expr.as_ref().unwrap(), c, stream, w, al, fill),
            Ty::Float(_) => match sp.prec {
                Some(p) => format!("{{ char __b[400]; snprintf(__b, sizeof __b, \"%{}.{}f\", (double)({})); fl_out({}, __b, {}, {}, {}, 1); }}", if sp.plus { "+" } else { "" }, p, c, stream, w, al, fill),
                None if t == Ty::Float("f32") => format!("{{ char __b[400]; fl_f32(__b, sizeof __b, (float)({}), {}); fl_out({}, __b, {}, {}, {}, 1); }}", c, sp.debug as u8, stream, w, al, fill),
                None => format!("{{ char __b[400]; fl_f64(__b, sizeof __b, (double)({}), {}); fl_out({}, __b, {}, {}, {}, 1); }}", c, sp.debug as u8, stream, w, al, fill),
            },
            Ty::Bool => format!("fl_out({}, ({}) ? \"true\" : \"false\", {}, {}, {}, 0);", stream, c, w, al, fill),
            Ty::Char if sp.debug => format!("fl_dbg_char({}, {});", stream, c),
            Ty::Char => format!("{{ char __b[8]; fl_utf8(__b, {}); fl_out({}, __b, {}, {}, {}, 0); }}", c, stream, w, al, fill),
            Ty::Str | Ty::String if sp.debug => format!("fl_dbg_str({}, {});", stream, if t == Ty::String { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c) } else { c.to_string() }),
            Ty::Str | Ty::String => {
                let s = if t == Ty::String { format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", c) } else { c.to_string() };
                let prec = sp.prec.map(|p| p as i64).unwrap_or(-1);
                format!("fl_out_str({}, {}, {}, {}, {}, {});", stream, s, w, al, fill, prec)
            }
            Ty::Ref(i, _) | Ty::Rc(i) if !matches!(**i, Ty::Slice(_)) => self.display_code(&format!("(*{})", c), i, sp, stream)?,
            Ty::Boxed(i) => self.display_code(&format!("(*{})", c), i, sp, stream)?,
            Ty::Unit if sp.debug => format!("fputs(\"()\", {});", stream),
            Ty::Named(n) if n == "IoError" => {
                if sp.debug {
                    format!("fprintf({0}, \"Os {{ code: %d, kind: %s, message: \\\"%s\\\" }}\", ({1}).m_code, ({1}).m_code == 2 ? \"NotFound\" : ({1}).m_code == 13 ? \"PermissionDenied\" : \"Other\", strerror(({1}).m_code));", stream, c)
                } else {
                    format!("fprintf({0}, \"%s (os error %d)\", strerror(({1}).m_code), ({1}).m_code);", stream, c)
                }
            }
            // std's parse / conversion errors print their messages
            Ty::Named(n) if !sp.debug && matches!(n.as_str(), "ParseIntError" | "ParseFloatError" | "TryFromIntError" | "FmtError" | "Utf8Error") && !self.g.impls.contains(&(n.clone(), "Display".into())) => {
                let msg = match n.as_str() {
                    "ParseIntError" => "invalid digit found in string",
                    "ParseFloatError" => "invalid float literal",
                    "TryFromIntError" => "out of range integral type conversion attempted",
                    "FmtError" => "an error occurred when formatting an argument",
                    _ => "invalid utf-8 sequence",
                };
                format!("((void)({}), fputs(\"{}\", {}));", c, msg, stream)
            }
            Ty::Named(n) if n == "FlBacktrace" => format!("((void)({}), fputs(\"{}\", {}));", c, if sp.debug { "<disabled>" } else { "disabled backtrace" }, stream),
            Ty::Named(n) if n == "BoxError" => format!("fputs(({}).m_{}.p, {});", c, if sp.debug { "dbg" } else { "msg" }, stream),
            Ty::Named(n) if n == "VarError" => format!("fputs(\"{}\", {});", if sp.debug { "NotPresent" } else { "environment variable not found" }, stream),
            Ty::Named(n) | Ty::App(n, _) if !sp.debug && self.g.impls.contains(&(n.clone(), "Display".into())) => {
                let tmp = self.fresh("dv");
                let call = self.user_fmt(&tmp, &t, "fmt", stream)?;
                if sp.width.is_some() {
                    let call2 = call.replace(&format!(", {});", stream), ", __ps);");
                    return Ok(format!("{{ {} {} = {}; char* __pb = 0; size_t __pl = 0; FILE* __ps = open_memstream(&__pb, &__pl); {} fclose(__ps); fl_out({}, __pb, {}, {}, {}, 0); free(__pb); }}", cty(&t), tmp, c, call2, stream, w, al, fill));
                }
                format!("{{ {} {} = {}; {} }}", cty(&t), tmp, c, call)
            }
            _ if sp.debug => {
                let tmp = self.fresh("dv");
                if sp.width.is_some() {
                    let inner = self.debug_code(&tmp, &t, "__ps")?;
                    return Ok(format!("{{ {} {} = {}; char* __pb = 0; size_t __pl = 0; FILE* __ps = open_memstream(&__pb, &__pl); {} fclose(__ps); fl_out({}, __pb, {}, {}, {}, 0); free(__pb); }}", cty(&t), tmp, c, inner, stream, w, al, fill));
                }
                let inner = self.debug_code(&tmp, &t, stream)?;
                format!("{{ {} {} = {}; {} }}", cty(&t), tmp, c, inner)
            }
            _ => return Err(format!("{} cannot be formatted with {{}} (no impl Display; use {{:?}})", show(&t))),
        })
    }

    fn user_fmt(&mut self, tmp: &str, t: &Ty, m: &str, stream: &str) -> R<String> {
        let (fname_, args) = self.resolve_method(t, m)?.ok_or_else(|| format!("no {} for {}", m, show(t)))?;
        let cname = self.request(&fname_, &args);
        Ok(format!("{}(&{}, {});", cname, tmp, stream))
    }

    pub fn debug_code(&mut self, c: &str, t: &Ty, stream: &str) -> R<String> {
        let t = self.deep(t);
        let sp = Spec { debug: true, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false, ..Default::default() };
        let lit = |s: &str| format!("fputs(\"{}\", {});", esc_c(s), stream);
        Ok(match &t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::String | Ty::Unit => self.display_code(c, &t, &sp, stream)?,
            Ty::Ref(i, _) | Ty::Rc(i) if matches!(**i, Ty::Slice(_)) => {
                let Ty::Slice(e) = &**i else { unreachable!() };
                self.seq_debug(c, e, stream)?
            }
            Ty::Ptr(..) => self.display_code(c, &t, &sp, stream)?,
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) if matches!(&**i, Ty::Dyn(d) if matches!(d.as_str(), "Any" | "Debug") && !self.g.trait_sigs.contains_key(d.as_str())) => self.display_code(c, &t, &sp, stream)?,
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => self.debug_code(&format!("(*{})", c), i, stream)?,
            Ty::Weak(_) => lit("(Weak)"),
            Ty::App(n, a) if n == "PhantomData" && a.len() == 1 => lit(&format!("PhantomData<{}>", rust_type_name_plain(&a[0]))),
            Ty::Vec(e) => self.seq_debug(c, e, stream)?,
            Ty::Map(..) | Ty::Set(..) => self.map_debug(c, &t, stream)?,
            Ty::Tuple(ts) => {
                let mut s = format!("fl_open({}, \"(\", \"(\", 1);", stream);
                for (k, x) in ts.iter().enumerate() {
                    if k > 0 {
                        s.push_str(&format!("fl_sep({});", stream));
                    }
                    s.push_str(&self.debug_code(&format!("{}.m_{}", c, k), x, stream)?);
                }
                if ts.len() == 1 {
                    s.push_str(&format!("if (!fl_pretty) {}", lit(",")));
                }
                s.push_str(&format!("fl_close({}, \")\", \")\", 1);", stream));
                s
            }
            Ty::Array(el, n) => {
                let k = self.fresh("k");
                let inner = self.debug_code(&format!("{}.a[{}]", c, k), el, stream)?;
                format!("fl_open({s}, \"[\", \"[\", {n} > 0); for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ if ({k}) fl_sep({s}); {inner} }} fl_close({s}, \"]\", \"]\", {n} > 0);", s = stream)
            }
            Ty::Opt(i) => {
                let inner = self.debug_code(&opt_val(&cty(&t), c), i, stream)?;
                format!("if ({}) {{ {} fl_open({s}, \"(\", \"(\", 1); {} fl_close({s}, \")\", \")\", 1); }} else {{ {} }}", opt_is(&cty(&t), c), lit("Some"), inner, lit("None"), s = stream)
            }
            Ty::Res(o, e) => {
                let io = self.debug_code(&format!("{}.u.ok", c), o, stream)?;
                let ie = self.debug_code(&format!("{}.u.err", c), e, stream)?;
                format!("if (!{}.tag) {{ {} fl_open({s}, \"(\", \"(\", 1); {} fl_close({s}, \")\", \")\", 1); }} else {{ {} fl_open({s}, \"(\", \"(\", 1); {} fl_close({s}, \")\", \")\", 1); }}", c, lit("Ok"), io, lit("Err"), ie, s = stream)
            }
            Ty::Named(n) if n == "BoxError" => self.display_code(c, &t, &Spec { debug: true, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false, ..Default::default() }, stream)?,
            Ty::Named(n) | Ty::App(n, _) if !self.g.impls.contains(&(n.clone(), "Debug".into())) && !self.expand_here(&t) => {
                let h = self.helper("dbg", &t)?;
                format!("{}({}, &{});", h, stream, c)
            }
            Ty::Named(n) | Ty::App(n, _) => {
                if self.g.impls.contains(&(n.clone(), "Debug".into())) {
                    return self.user_fmt(c, &t, "fmt_dbg", stream);
                }
                if n == "ParseIntError" || n == "ParseFloatError" {
                    return Ok(lit(&format!("{} {{ kind: InvalidDigit }}", n)));
                }
                // std::fmt::Error's Debug is its own name, `Error`
                if n == "FmtError" && !self.g.enums.contains_key("FmtError") {
                    return Ok(lit("Error"));
                }
                if let Some((fs, tuple)) = struct_fields(self.g, &t) {
                    self.debug_fields(n, &format!("{}.", c), &fs, tuple, stream)?
                } else {
                    let vs = enum_variants(self.g, &t).ok_or("unknown type")?;
                    let mut s = String::new();
                    for (k, (vn, fs, is_struct)) in vs.iter().enumerate() {
                        let body = if fs.is_empty() { lit(vn) } else { self.debug_fields(vn, &format!("{}.u.v_{}.", c, vn), fs, !is_struct, stream)? };
                        s.push_str(&format!("if ({}.tag == {}) {{ {} }} ", c, enum_tag(self.g, &t, k), body));
                    }
                    s
                }
            }
            Ty::Never => String::new(),
            // a function pointer prints its address
            Ty::FnPtr(..) => format!("{{ char __b[48]; snprintf(__b, sizeof __b, \"%p\", (void*)(uintptr_t)({})); fl_out({}, __b, 0, 0, ' ', 1); }}", c, stream),
            // a type a later line decides: printed once it is known
            Ty::Var(_) => {
                self.n += 1;
                let ph = format!("__FLDBG{}__", self.n);
                self.pending_dbgs.push((ph.clone(), c.to_string(), stream.to_string(), t.clone()));
                ph
            }
            _ => return Err(format!("{} cannot be printed with {{:?}} yet", show(&t))),
        })
    }

    fn seq_debug(&mut self, c: &str, e: &Ty, stream: &str) -> R<String> {
        let k = self.fresh("k");
        let inner = self.debug_code(&format!("({}).p[{}]", c, k), e, stream)?;
        Ok(format!("fl_open({s}, \"[\", \"[\", ({c}).len > 0); for (uint64_t {k} = 0; {k} < ({c}).len; {k}++) {{ if ({k}) fl_sep({s}); {inner} }} fl_close({s}, \"]\", \"]\", ({c}).len > 0);", s = stream))
    }

    fn debug_fields(&mut self, name: &str, prefix: &str, fs: &[(String, Ty)], tuple: bool, stream: &str) -> R<String> {
        // items declared inside a function body carry a `__inN` suffix (see Parser::rename_block_items)
        let name = match name.rfind("__in") {
            Some(k) if name[k + 4..].chars().all(|c| c.is_ascii_digit()) && k + 4 < name.len() => &name[..k],
            _ => name,
        };
        let lit = |s: &str| format!("fputs(\"{}\", {});", esc_c(s), stream);
        if fs.is_empty() {
            return Ok(lit(name));
        }
        let mut s = lit(name);
        s.push_str(&if tuple { format!("fl_open({}, \"(\", \"(\", 1);", stream) } else { format!("fl_open({}, \" {{ \", \" {{\", 1);", stream) });
        for (k, (f, t)) in fs.iter().enumerate() {
            if k > 0 {
                s.push_str(&format!("fl_sep({});", stream));
            }
            if !tuple {
                s.push_str(&lit(&format!("{}: ", f.strip_suffix("__r").unwrap_or(f))));
            }
            s.push_str(&self.debug_code(&format!("{}m_{}", prefix, f), t, stream)?);
        }
        s.push_str(&if tuple { format!("fl_close({}, \")\", \")\", 1);", stream) } else { format!("fl_close({}, \" }}\", \"}}\", 1);", stream) });
        Ok(s)
    }

    pub fn format(&mut self, fmt: &str, args: &[Expr], stream: &str) -> R<Vec<String>> {
        // named arguments: format!("{x:>w$}", x = .., w = ..)
        let named: Vec<(String, Expr)> = args.iter().filter_map(|a| if let Expr::Assign("=", l, r) = a { if let Expr::Var(n) = &**l { Some((n.clone(), (**r).clone())) } else { None } } else { None }).collect();
        let positional: Vec<Expr> = args.iter().filter(|a| !matches!(a, Expr::Assign("=", l, _) if matches!(**l, Expr::Var(_)))).cloned().collect();
        let args = &positional[..];
        let lookup_named = |n: &str| named.iter().find(|(k, _)| k == n).map(|(_, e)| e.clone());
        let mut out = Vec::new();
        let mut lit = String::new();
        let flush = |lit: &mut String, out: &mut Vec<String>| {
            if !lit.is_empty() {
                out.push(format!("fputs(\"{}\", {});", esc_c(lit), stream));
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
                let close = ch[i..].iter().position(|c| *c == '}').ok_or("unclosed { in format string")? + i;
                let inner: String = ch[i + 1..close].iter().collect();
                let (arg, spec) = match inner.split_once(':') {
                    Some((a, s)) => (a.to_string(), s.to_string()),
                    None => (inner.clone(), String::new()),
                };
                flush(&mut lit, &mut out);
                let mut sp = parse_spec(&spec)?;
                for (which, name) in [(0, sp.width_arg.clone()), (1, sp.prec_arg.clone())] {
                    if let Some(name) = name {
                        let e = if let Ok(k) = name.parse::<usize>() { args.get(k).ok_or("format width argument out of range")?.clone() } else { lookup_named(&name).unwrap_or(Expr::Var(name.clone())) };
                        let (wc, _) = self.expr_coerce(&e, &Ty::Int("usize"))?;
                        if which == 0 {
                            sp.width_expr = Some(format!("(int)({})", wc));
                        } else {
                            sp.prec_expr = Some(wc);
                        }
                    }
                }
                let e = if arg.is_empty() {
                    let a = args.get(ai).ok_or("missing format argument")?.clone();
                    ai += 1;
                    a
                } else if let Ok(k) = arg.parse::<usize>() {
                    args.get(k).ok_or("format argument index out of range")?.clone()
                } else {
                    lookup_named(&arg).unwrap_or(Expr::Var(arg.clone()))
                };
                let (c, t) = self.expr(&e, None)?;
                let t = self.deep(&t);
                let tmp = self.fresh("fa");
                let code = self.display_code(&tmp, &t, &sp, stream)?;
                out.push(format!("{{ {}; {} }}", vdecl(&t, &tmp, &c), code));
                i = close + 1;
            } else {
                lit.push(ch[i]);
                i += 1;
            }
        }
        flush(&mut lit, &mut out);
        Ok(out)
    }

    fn print(&mut self, kind: u8, fmt: &str, args: &[Expr]) -> R<(String, Ty)> {
        let stream = if kind >= 2 { "stderr" } else { "stdout" };
        let mut f = fmt.to_string();
        if kind == 1 || kind == 3 {
            f.push('\n');
        }
        let parts = self.format(&f, args, stream)?;
        Ok((format!("({{ {} }})", parts.join(" ")), Ty::Unit))
    }

    pub fn panic_with(&mut self, args: &[Expr], default: &str) -> R<String> {
        if args.is_empty() {
            return Ok(format!("fl_panic(\"{}\");", esc_c(default)));
        }
        let Expr::Str(fmt) = &args[0] else {
            return Err("panic message must be a string literal".into());
        };
        let parts = self.format(fmt, &args[1..], "__ms")?;
        Ok(format!("{{ char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); fl_panic(__mb); }}", parts.join(" ")))
    }

    // asm!: GNU C inline assembly. Outputs are numbered before inputs (as GCC numbers them); Rust's x86 default
    // Intel syntax is switched on around the template (`.intel_syntax prefix`, so operands may keep their `%`)
    fn inline_asm(&mut self, args: &[Expr]) -> R<(String, Ty)> {
        let (Some(Expr::Str(tmpl)), Some(Expr::Str(kinds)), Some(Expr::Str(opts))) = (args.first(), args.get(1), args.get(2)) else {
            return Err("bad asm!".into());
        };
        let x86 = cfg!(any(target_arch = "x86_64", target_arch = "x86"));
        let opts: Vec<&str> = opts.split(',').filter(|o| !o.is_empty()).collect();
        if opts.iter().any(|o| o.starts_with("clobber_abi")) {
            return Err("asm! clobber_abi is not supported yet".into());
        }
        let constraint = |class: &str| -> R<&'static str> {
            Ok(match class {
                "reg" => "r",
                "reg_abcd" if x86 => "Q",
                "reg_byte" if x86 => "q",
                "xmm_reg" | "ymm_reg" if x86 => "x",
                "vreg" if !x86 => "w",
                "\"eax" | "\"rax" | "\"ax" | "\"al" if x86 => "a",
                "\"ebx" | "\"rbx" | "\"bx" | "\"bl" if x86 => "b",
                "\"ecx" | "\"rcx" | "\"cx" | "\"cl" if x86 => "c",
                "\"edx" | "\"rdx" | "\"dx" | "\"dl" if x86 => "d",
                "\"esi" | "\"rsi" | "\"si" if x86 => "S",
                "\"edi" | "\"rdi" | "\"di" if x86 => "D",
                o => return Err(format!("asm! register class {} is not supported yet", o.trim_start_matches('"'))),
            })
        };
        if x86 && !opts.contains(&"att_syntax") {
            return self.inline_asm_intel(tmpl, kinds, &opts, &args[3..]);
        }
        let mut pre = Vec::new();
        let mut outs: Vec<String> = Vec::new(); // constraint(expr)
        let mut ins: Vec<String> = Vec::new();
        // per Rust operand: (is output, index within its list, is const, name)
        let mut ops: Vec<(bool, usize, bool, String)> = Vec::new();
        let mut late_ins: Vec<(usize, String)> = Vec::new(); // inputs tied to an output: (rust op, code)
        let mut ei = 3;
        for k in kinds.split('|').filter(|k| !k.is_empty()) {
            let mut parts = k.splitn(3, ':');
            let dir = parts.next().unwrap_or("");
            let class = parts.next().unwrap_or("");
            let name = parts.next().unwrap_or("").to_string();
            let e = args.get(ei).ok_or("bad asm! operands")?;
            ei += 1;
            let tmp = self.fresh("asm");
            match dir {
                "const" => {
                    let (c, _) = self.expr(e, None)?;
                    ops.push((false, ins.len(), true, name));
                    ins.push(format!("\"i\"({})", c));
                }
                "in" => {
                    let (c, t) = self.expr(e, None)?;
                    let t = self.deep(&t);
                    pre.push(format!("{} {} = {};", cty(&t), tmp, c));
                    ops.push((false, ins.len(), false, name));
                    ins.push(format!("\"{}\"({})", constraint(class)?, tmp));
                }
                "out" | "lateout" | "inout" | "inlateout" => {
                    let c = constraint(class)?;
                    let place = if matches!(e, Expr::Var(v) if v == "_") {
                        pre.push(format!("uint64_t {};", tmp));
                        tmp.clone()
                    } else {
                        let (pc, _) = self.expr(e, None)?;
                        pc
                    };
                    let early = if dir == "out" { "&" } else { "" };
                    let mode = if dir.contains("inout") { "+" } else { "=" };
                    ops.push((true, outs.len(), false, name));
                    outs.push(format!("\"{}{}{}\"({})", mode, early, c, place));
                }
                "inout2" | "inlateout2" => {
                    // inout(reg) a => b: b is the output, a goes in through the same register
                    let (ic, it) = self.expr(e, None)?;
                    let it = self.deep(&it);
                    pre.push(format!("{} {} = {};", cty(&it), tmp, ic));
                    let o = args.get(ei).ok_or("bad asm! operands")?;
                    ei += 1;
                    let place = if matches!(o, Expr::Var(v) if v == "_") {
                        let t2 = self.fresh("asm");
                        pre.push(format!("{} {};", cty(&it), t2));
                        t2
                    } else {
                        self.expr(o, None)?.0
                    };
                    let c = constraint(class)?;
                    ops.push((true, outs.len(), false, name));
                    late_ins.push((outs.len(), tmp));
                    outs.push(format!("\"={}\"({})", c, place));
                }
                _ => return Err(format!("asm! operand {} is not supported yet", dir)),
            }
        }
        for (oi, code) in late_ins {
            ins.push(format!("\"{}\"({})", oi, code));
        }
        let nouts = outs.len();
        let gcc_no = |op: &(bool, usize, bool, String)| if op.0 { op.1 } else { nouts + op.1 };
        // the template: {N} / {name} / {} with :modifiers; % doubled; {{ }} literal braces
        let mut t = String::new();
        let cs: Vec<char> = tmpl.chars().collect();
        let mut i = 0;
        let mut next_pos = 0;
        while i < cs.len() {
            match cs[i] {
                '{' if cs.get(i + 1) == Some(&'{') => {
                    t.push('{');
                    i += 2;
                }
                '}' if cs.get(i + 1) == Some(&'}') => {
                    t.push('}');
                    i += 2;
                }
                '{' => {
                    let end = cs[i..].iter().position(|&c| c == '}').map(|p| i + p).ok_or("bad asm! template")?;
                    let inner: String = cs[i + 1..end].iter().collect();
                    let (sel, modi) = inner.split_once(':').unwrap_or((inner.as_str(), ""));
                    let op = if sel.is_empty() {
                        next_pos += 1;
                        ops.get(next_pos - 1)
                    } else if let Ok(n) = sel.parse::<usize>() {
                        ops.get(n)
                    } else {
                        ops.iter().find(|o| o.3 == sel)
                    }
                    .ok_or("asm! template names an operand that does not exist")?;
                    let m = match (x86, modi) {
                        (_, "") => "",
                        (true, "l") => "b",
                        (true, "h") => "h",
                        (true, "x") => "w",
                        (true, "e") => "k",
                        (true, "r") => "q",
                        (false, "w") => "w",
                        (false, "x") => "x",
                        _ => return Err(format!("asm! template modifier :{} is not supported yet", modi)),
                    };
                    let m = if op.2 { "c" } else { m };
                    t.push_str(&format!("%{}{}", m, gcc_no(op)));
                    i = end + 1;
                }
                '%' => {
                    t.push_str("%%");
                    i += 1;
                }
                c => {
                    t.push(c);
                    i += 1;
                }
            }
        }
        let t = if x86 && !opts.contains(&"att_syntax") { format!(".intel_syntax prefix\n{}\n.att_syntax prefix", t) } else { t };
        let mut clob: Vec<&str> = Vec::new();
        if !opts.contains(&"nomem") {
            clob.push("\"memory\"");
        }
        if !opts.contains(&"preserves_flags") && x86 {
            clob.push("\"cc\"");
        }
        let noret = opts.contains(&"noreturn");
        let code = format!("({{ {} __asm__ volatile(\"{}\" : {} : {} : {}); {} }})", pre.join(" "), esc_c(&t), outs.join(", "), ins.join(", "), clob.join(", "), if noret { "__builtin_unreachable();" } else { "" });
        Ok((code, if noret { Ty::Never } else { Ty::Unit }))
    }

    // x86 asm! in Rust's default Intel syntax. The C compiler prints operands AT&T-style (`%rax`), which Intel
    // syntax rejects, so every register operand is pinned to a register of its own (a local register variable)
    // and the template names that register directly.
    fn inline_asm_intel(&mut self, tmpl: &str, kinds: &str, opts: &[&str], exprs: &[Expr]) -> R<(String, Ty)> {
        const POOL: &[&str] = &["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"];
        let reg_names = |r: &str, m: &str| -> String {
            let (b, num) = (r.trim_start_matches('r'), r.starts_with("r") && r[1..].chars().all(|c| c.is_ascii_digit()));
            if num {
                return match m { "e" => format!("{}d", r), "x" => format!("{}w", r), "l" => format!("{}b", r), _ => r.to_string() };
            }
            // rax/rcx/rdx/rbx: eax ax al; rsi/rdi: esi si sil
            match m {
                "e" => format!("e{}", b),
                "x" => b.to_string(),
                "l" => if b.ends_with('x') { format!("{}l", &b[..1]) } else { format!("{}l", b) },
                "h" if b.ends_with('x') => format!("{}h", &b[..1]),
                _ => r.to_string(),
            }
        };
        let explicit = |class: &str| -> Option<&'static str> {
            Some(match class.trim_start_matches('"') {
                "eax" | "rax" | "ax" | "al" => "rax",
                "ebx" | "rbx" | "bx" | "bl" => "rbx",
                "ecx" | "rcx" | "cx" | "cl" => "rcx",
                "edx" | "rdx" | "dx" | "dl" => "rdx",
                "esi" | "rsi" | "si" | "sil" => "rsi",
                "edi" | "rdi" | "di" | "dil" => "rdi",
                "r8" | "r8d" | "r8w" | "r8b" => "r8",
                "r9" | "r9d" | "r9w" | "r9b" => "r9",
                "r10" | "r10d" | "r10w" | "r10b" => "r10",
                "r11" | "r11d" | "r11w" | "r11b" => "r11",
                "r12" | "r12d" | "r12w" | "r12b" => "r12",
                "r13" | "r13d" | "r13w" | "r13b" => "r13",
                "r14" | "r14d" | "r14w" | "r14b" => "r14",
                "r15" | "r15d" | "r15w" | "r15b" => "r15",
                _ => return None,
            })
        };
        let kinds: Vec<&str> = kinds.split('|').filter(|k| !k.is_empty()).collect();
        let mut used: Vec<&str> = kinds.iter().filter_map(|k| k.split(':').nth(1)).filter_map(|c| if c.starts_with('"') { explicit(c) } else { None }).collect();
        let mut pre = Vec::new();
        let mut post = Vec::new();
        let mut outs: Vec<String> = Vec::new();
        let mut ins: Vec<String> = Vec::new();
        // per Rust operand: (register name or "" for a const, const's input index, name)
        let mut ops: Vec<(String, usize, String)> = Vec::new();
        let mut ei = 0;
        for k in kinds {
            let mut parts = k.splitn(3, ':');
            let dir = parts.next().unwrap_or("");
            let class = parts.next().unwrap_or("");
            let name = parts.next().unwrap_or("").to_string();
            let e = exprs.get(ei).ok_or("bad asm! operands")?;
            ei += 1;
            if dir == "const" {
                let (c, _) = self.expr(e, None)?;
                ops.push((String::new(), ins.len(), name));
                ins.push(format!("\"i\"({})", c));
                continue;
            }
            let reg: &str = if class.starts_with('"') {
                explicit(class).ok_or_else(|| format!("asm! register {} is not supported yet", class.trim_start_matches('"')))?
            } else if matches!(class, "reg" | "reg_abcd" | "reg_byte") {
                let r = POOL.iter().copied().find(|r| !used.contains(r) && (class == "reg" || matches!(*r, "rax" | "rcx" | "rdx"))).ok_or("asm! uses more registers than flint pins")?;
                used.push(r);
                r
            } else {
                return Err(format!("asm! register class {} is not supported yet", class));
            };
            let v = self.fresh("asmr");
            let place_ty = |me: &mut Self, x: &Expr| -> R<Option<(String, Ty)>> {
                if matches!(x, Expr::Var(n) if n == "_") {
                    Ok(None)
                } else {
                    let (c, t) = me.expr(x, None)?;
                    Ok(Some((c, me.deep(&t))))
                }
            };
            match dir {
                "in" => {
                    let (c, _) = self.expr(e, None)?;
                    pre.push(format!("register uint64_t {} __asm__(\"{}\") = (uint64_t)({});", v, reg, c));
                    ins.push(format!("\"r\"({})", v));
                }
                "out" | "lateout" => {
                    pre.push(format!("register uint64_t {} __asm__(\"{}\");", v, reg));
                    outs.push(format!("\"=r\"({})", v));
                    if let Some((c, t)) = place_ty(self, e)? {
                        post.push(format!("{} = ({}){};", c, cty(&t), v));
                    }
                }
                "inout" | "inlateout" => {
                    let (c, t) = place_ty(self, e)?.ok_or("asm! inout needs a place")?;
                    pre.push(format!("register uint64_t {} __asm__(\"{}\") = (uint64_t)({});", v, reg, c));
                    outs.push(format!("\"+r\"({})", v));
                    post.push(format!("{} = ({}){};", c, cty(&t), v));
                }
                "inout2" | "inlateout2" => {
                    let (c, _) = self.expr(e, None)?;
                    let o = exprs.get(ei).ok_or("bad asm! operands")?;
                    ei += 1;
                    pre.push(format!("register uint64_t {} __asm__(\"{}\") = (uint64_t)({});", v, reg, c));
                    outs.push(format!("\"+r\"({})", v));
                    if let Some((oc, ot)) = place_ty(self, o)? {
                        post.push(format!("{} = ({}){};", oc, cty(&ot), v));
                    }
                }
                _ => return Err(format!("asm! operand {} is not supported yet", dir)),
            }
            ops.push((reg.to_string(), 0, name));
        }
        let nouts = outs.len();
        let mut t = String::new();
        let cs: Vec<char> = tmpl.chars().collect();
        let (mut i, mut next_pos) = (0, 0);
        while i < cs.len() {
            match cs[i] {
                '{' if cs.get(i + 1) == Some(&'{') => {
                    t.push('{');
                    i += 2;
                }
                '}' if cs.get(i + 1) == Some(&'}') => {
                    t.push('}');
                    i += 2;
                }
                '{' => {
                    let end = cs[i..].iter().position(|&c| c == '}').map(|p| i + p).ok_or("bad asm! template")?;
                    let inner: String = cs[i + 1..end].iter().collect();
                    let (sel, modi) = inner.split_once(':').unwrap_or((inner.as_str(), ""));
                    let op = if sel.is_empty() {
                        next_pos += 1;
                        ops.get(next_pos - 1)
                    } else if let Ok(n) = sel.parse::<usize>() {
                        ops.get(n)
                    } else {
                        ops.iter().find(|o| o.2 == sel)
                    }
                    .ok_or("asm! template names an operand that does not exist")?;
                    if op.0.is_empty() {
                        t.push_str(&format!("%c{}", nouts + op.1));
                    } else {
                        t.push_str(&reg_names(&op.0, modi));
                    }
                    i = end + 1;
                }
                '%' => {
                    t.push_str("%%");
                    i += 1;
                }
                c => {
                    t.push(c);
                    i += 1;
                }
            }
        }
        let t = format!(".intel_syntax noprefix\n{}\n.att_syntax prefix", t);
        let mut clob: Vec<&str> = Vec::new();
        if !opts.contains(&"nomem") {
            clob.push("\"memory\"");
        }
        if !opts.contains(&"preserves_flags") {
            clob.push("\"cc\"");
        }
        let noret = opts.contains(&"noreturn");
        let code = format!("({{ {} __asm__ volatile(\"{}\" : {} : {} : {}); {} {} }})", pre.join(" "), esc_c(&t), outs.join(", "), ins.join(", "), clob.join(", "), post.join(" "), if noret { "__builtin_unreachable();" } else { "" });
        Ok((code, if noret { Ty::Never } else { Ty::Unit }))
    }

    fn mac(&mut self, name: &str, args: &[Expr]) -> R<(String, Ty)> {
        Ok(match name {
            "__move" => ("((void)0)".into(), Ty::Unit),
            "__async" | "__async_cl" => match &args[0] {
                Expr::Closure(ps, body) => self.make_future(ps, body, name == "__async_cl")?,
                _ => return Err("an async block needs a body".into()),
            },
            "__await" => self.await_value(&args[0])?,
            "__asm" => self.inline_asm(args)?,
            "__location" => {
                // a source position: one static Location per site
                let (c, t) = self.expr(&args[0], None)?;
                let ct = cty(&self.resolve(&t));
                (format!("({{ static {0} __sl; static char __si; if (!__si) {{ __sl = {1}; __si = 1; }} &__sl; }})", ct, c), Ty::Ref(Box::new(t), false))
            }
            "__caller" => {
                // entering a #[track_caller] function: take the location the call site left (else the definition's)
                let (c, t) = self.expr(&args[0], None)?;
                (format!("({{ void* __cl = fl_caller_loc; fl_caller_loc = 0; __cl ? __cl : (void*){}; }})", c), t)
            }
            "panic" => (format!("({{ {} }})", self.panic_with(args, "explicit panic")?), Ty::Never),
            "unreachable" => (format!("({{ {} }})", self.panic_with(args, "internal error: entered unreachable code")?), Ty::Never),
            "todo" => (format!("({{ {} }})", self.panic_with(args, "not yet implemented")?), Ty::Never),
            "unimplemented" => (format!("({{ {} }})", self.panic_with(args, "not implemented")?), Ty::Never),
            "dbg" if args.is_empty() => {
                // `dbg!()` prints the location and gives back ()
                (format!("({{ fprintf(stderr, \"[%s:%d:%d]\\n\", \"{}\", 0, 0); }})", "src/main.rs"), Ty::Unit)
            }
            "dbg" => {
                let a = args.first().ok_or("dbg! needs a value")?;
                let (c, t) = self.expr(a, None)?;
                let tmp = self.fresh("dbg");
                let d = self.display_code(&tmp, &t, &Spec { debug: true, alt: true, ..Default::default() }, "stderr")?;
                (format!("({{ {} {} = {}; fputs(\"[src/main.rs] = \", stderr); {} fputs(\"\\n\", stderr); {}; }})", cty(&t), tmp, c, d, tmp), t)
            }
            "assert" => {
                let c = args.first().ok_or("assert! needs a condition")?;
                let (cc, ct) = self.expr(c, Some(&Ty::Bool))?;
                self.unify(&Ty::Bool, &ct, "assert!")?;
                let msg = if args.len() > 1 { self.panic_with(&args[1..], "")? } else { "fl_panic(\"assertion failed\");".to_string() };
                (format!("({{ if (!({})) {{ {} }} }})", cc, msg), Ty::Unit)
            }
            "assert_eq" | "assert_ne" => {
                if args.len() < 2 {
                    return Err(format!("{}! needs two values", name));
                }
                if let Expr::Deref(x) = &args[0] {
                    // `assert_eq!(*obj, v)` on a trait object: compare through its PartialEq supertrait
                    let (_, xt) = self.expr(x, None)?;
                    if let Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) = self.resolve(&xt) {
                        if let Ty::Dyn(tr) = self.resolve(&i) {
                            if self.g.trait_supers.get(&tr).map_or(false, |v| v.iter().any(|x| x == "PartialEq")) {
                                let op: &'static str = if name == "assert_eq" { "==" } else { "!=" };
                                return self.mac("assert", &[Expr::Bin(op, Box::new(args[0].clone()), Box::new(args[1].clone()))]);
                            }
                        }
                    }
                }
                // an untyped literal, or an argument-less method call whose impl the other side's type picks, is checked second
                let untyped_lit = match &args[0] {
                    Expr::Int(s) => !s.contains('i') && !s.contains('u'),
                    Expr::Float(s) => !s.ends_with("f32") && !s.ends_with("f64"),
                    _ => false,
                };
                let lit_first = untyped_lit || (matches!(&args[0], Expr::MCall(_, _, ta, a) if a.is_empty() && ta.is_empty()) && matches!(&args[1], Expr::Var(_)));
                let (a, at, b, bt) = if lit_first {
                    let (b, bt) = self.expr(&args[1], None)?;
                    let (a, at) = self.expr(&args[0], Some(&bt))?;
                    (a, at, b, bt)
                } else {
                    let (a, at) = self.expr(&args[0], None)?;
                    let (b, bt) = self.expr(&args[1], Some(&at))?;
                    (a, at, b, bt)
                };
                let (a, at) = self.deref_code(&a, &at);
                let (b, bt) = self.deref_code(&b, &bt);
                let (a, at, b, bt) = match (self.resolve(&at), self.resolve(&bt)) {
                    (Ty::String, Ty::Str) => (format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", a), Ty::Str, b, bt),
                    (Ty::Str, Ty::String) => (a, at, format!("({{ fl_string __fs = {}; (fl_str){{ __fs.p, __fs.len }}; }})", b), Ty::Str),
                    _ => (a, at, b, bt),
                };
                let (x, y) = (self.fresh("l"), self.fresh("r"));
                // same shape (e.g. Vec<{integer}> and Vec<usize>): settle the literals' type before comparing
                if self.fits(&at, &bt) {
                    self.unify(&at, &bt, name)?;
                }
                let (eq, t, t2) = if let Some(eq) = self.mixed_seq_eq(&x, &at, &y, &bt)? {
                    (eq, self.deep(&at), self.deep(&bt))
                } else {
                    self.unify(&at, &bt, name)?;
                    let t = self.deep(&at);
                    (self.eq_code(&x, &y, &t)?, t.clone(), t)
                };
                let dx = self.debug_code(&x, &t, "__ms")?;
                let dy = self.debug_code(&y, &t2, "__ms")?;
                let op = if name == "assert_eq" { "==" } else { "!=" };
                let extra = if args.len() > 2 {
                    let Expr::Str(f) = &args[2] else { return Err("assert message must be a string literal".into()) };
                    let parts = self.format(f, &args[3..], "__ms")?;
                    format!("fputs(\": \", __ms); {}", parts.join(" "))
                } else {
                    String::new()
                };
                (format!("({{ {0}; {1}; if ({2}({3})) {{ char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); fputs(\"assertion `left {4} right` failed\", __ms); {5} fputs(\"\\n  left: \", __ms); {6} fputs(\"\\n right: \", __ms); {7} fclose(__ms); fl_panic(__mb); }} }})",
                    vdecl(&self.deep_open(&at), &x, &a), vdecl(&self.deep_open(&bt), &y, &b), if name == "assert_eq" { "!" } else { "" }, eq, op, extra, dx, dy), Ty::Unit)
            }
            _ => return Err(format!("macro {}! is not supported yet", name)),
        })
    }
}

// does dropping a value of this type run any Drop impl?
thread_local! {
    // FLINT_DEBUG_STMT: the statement being lowered, and where each moved local was moved
    static CUR_STMT: RefCell<String> = const { RefCell::new(String::new()) };
    static MOVED_AT: RefCell<HashMap<String, String>> = RefCell::new(HashMap::new());
}

thread_local! {
    // types already explored by the needs_drop_glue query in progress, and finished answers per program
    static NDG_SEEN: RefCell<Option<HashSet<String>>> = const { RefCell::new(None) };
    static NDG_CACHE: RefCell<HashMap<(usize, String), bool>> = RefCell::new(HashMap::new());
}

pub fn needs_drop_glue(g: &Globals, t: &Ty, depth: usize) -> bool {
    let top = NDG_SEEN.with(|s| s.borrow().is_none());
    if top {
        // the answer is an `any` over the type graph: a type met a second time adds nothing (it is in progress, or
        // already answered false), so each named type is explored once and recursive types terminate
        let key = (g as *const Globals as usize, format!("{:?}", t));
        if let Some(r) = NDG_CACHE.with(|c| c.borrow().get(&key).copied()) {
            return r;
        }
        NDG_SEEN.with(|s| *s.borrow_mut() = Some(HashSet::new()));
        let r = needs_drop_glue_in(g, t, depth);
        NDG_SEEN.with(|s| *s.borrow_mut() = None);
        NDG_CACHE.with(|c| c.borrow_mut().insert(key, r));
        return r;
    }
    if let Ty::Named(_) | Ty::App(..) = t {
        if !NDG_SEEN.with(|s| s.borrow_mut().as_mut().map_or(true, |s| s.insert(format!("{:?}", t)))) {
            return false;
        }
    }
    needs_drop_glue_in(g, t, depth)
}

fn needs_drop_glue_in(g: &Globals, t: &Ty, depth: usize) -> bool {
    match t {
        Ty::Vec(i) | Ty::Array(i, _) | Ty::Opt(i) | Ty::Map(_, i, _) => needs_drop_glue(g, i, depth + 1),
        Ty::Boxed(i) if matches!(**i, Ty::Dyn(_)) => true, // the vtable's drop entry decides
        Ty::Boxed(i) if unsized_dyn(i).is_some() => true,
        Ty::Boxed(i) => needs_drop_glue(g, i, depth + 1),
        Ty::Rc(_) | Ty::Weak(_) => true,
        Ty::Tuple(ts) => ts.iter().any(|x| needs_drop_glue(g, x, depth + 1)),
        Ty::Res(a, b) => needs_drop_glue(g, a, depth + 1) || needs_drop_glue(g, b, depth + 1),
        Ty::Named(n) | Ty::App(n, _) => {
            if g.impls.contains(&(n.clone(), "Drop".into())) {
                return true;
            }
            if let Some((fs, _)) = struct_fields(g, t) {
                !g.structs.get(n).map_or(false, |d| d.union) && fs.iter().any(|(_, x)| needs_drop_glue(g, x, depth + 1))
            } else if let Some(vs) = enum_variants(g, t) {
                vs.iter().any(|v| v.1.iter().any(|(_, x)| needs_drop_glue(g, x, depth + 1)))
            } else {
                false
            }
        }
        _ => false,
    }
}

pub fn needs_deep_clone(g: &Globals, t: &Ty, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    match t {
        Ty::String | Ty::Vec(_) | Ty::Boxed(_) | Ty::Rc(_) | Ty::Weak(_) | Ty::Map(..) | Ty::Set(..) => true,
        Ty::Tuple(ts) => ts.iter().any(|x| needs_deep_clone(g, x, depth + 1)),
        Ty::Array(i, _) | Ty::Opt(i) => needs_deep_clone(g, i, depth + 1),
        Ty::Res(a, b) => needs_deep_clone(g, a, depth + 1) || needs_deep_clone(g, b, depth + 1),
        Ty::Named(_) | Ty::App(..) => {
            if let Some((fs, _)) = struct_fields(g, t) {
                fs.iter().any(|(_, x)| needs_deep_clone(g, x, depth + 1))
            } else if let Some(vs) = enum_variants(g, t) {
                vs.iter().any(|v| v.1.iter().any(|(_, x)| needs_deep_clone(g, x, depth + 1)))
            } else {
                false
            }
        }
        _ => false,
    }
}

pub fn show(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => "{integer}".into(),
        Ty::Float(n) if n.starts_with('?') => "{float}".into(),
        Ty::Int(n) | Ty::Float(n) => n.to_string(),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Str => "&str".into(),
        Ty::Unit => "()".into(),
        Ty::Never => "!".into(),
        Ty::Named(n) => n.clone(),
        Ty::Ref(i, m) => match &**i {
            Ty::Slice(e) => format!("&{}[{}]", if *m { "mut " } else { "" }, show(e)),
            _ => format!("&{}{}", if *m { "mut " } else { "" }, show(i)),
        },
        Ty::Ptr(i, m) => format!("*{} {}", if *m { "mut" } else { "const" }, show(i)),
        Ty::Tuple(ts) => format!("({})", ts.iter().map(show).collect::<Vec<_>>().join(", ")),
        Ty::Array(i, n) => format!("[{}; {}]", show(i), n),
        Ty::Opt(i) => format!("Option<{}>", show(i)),
        Ty::Res(a, b) => format!("Result<{}, {}>", show(a), show(b)),
        Ty::Param(n) => n.clone(),
        Ty::App(n, a) => format!("{}<{}>", n, a.iter().map(show).collect::<Vec<_>>().join(", ")),
        Ty::Vec(i) => format!("Vec<{}>", show(i)),
        Ty::String => "String".into(),
        Ty::Boxed(i) => format!("Box<{}>", show(i)),
        Ty::Slice(i) => format!("[{}]", show(i)),
        Ty::Var(_) => "_".into(),
        Ty::Closure(_) => "closure".into(),
        Ty::Formatter => "Formatter".into(),
        Ty::Map(k, v, so) => format!("{}<{}, {}>", if *so { "BTreeMap" } else { "HashMap" }, show(k), show(v)),
        Ty::Set(k, so) => format!("{}<{}>", if *so { "BTreeSet" } else { "HashSet" }, show(k)),
        Ty::Dyn(t) => format!("dyn {}", t),
        Ty::Rc(t) => format!("Rc<{}>", show(t)),
        Ty::Weak(t) => format!("Weak<{}>", show(t)),
        Ty::Assoc(b, n) => format!("<{}>::{}", show(b), n),
        Ty::ArrayN(t, n) => format!("[{}; {}]", show(t), show(n)),
        Ty::FnPtr(ps, r, _) => format!("fn({}) -> {}", ps.iter().map(show).collect::<Vec<_>>().join(", "), show(r)),
        Ty::FnBox(ps, r, _) => format!("Box<dyn Fn({}) -> {}>", ps.iter().map(show).collect::<Vec<_>>().join(", "), show(r)),
    }
}

// ---- reading back a Ty from its Debug form (for the on-disk lowering cache)
pub fn parse_ty(s: &str) -> Option<Ty> {
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let t = pty(&b, &mut i)?;
    Some(t)
}

fn skip_ws(b: &[char], i: &mut usize) {
    while *i < b.len() && (b[*i] == ' ' || b[*i] == ',') {
        *i += 1;
    }
}

fn pword(b: &[char], i: &mut usize) -> String {
    skip_ws(b, i);
    let st = *i;
    while *i < b.len() && (b[*i].is_alphanumeric() || b[*i] == '_') {
        *i += 1;
    }
    b[st..*i].iter().collect()
}

fn pstr(b: &[char], i: &mut usize) -> Option<String> {
    skip_ws(b, i);
    if b.get(*i) != Some(&'"') {
        return None;
    }
    *i += 1;
    let mut out = String::new();
    while *i < b.len() && b[*i] != '"' {
        if b[*i] == '\\' {
            *i += 1;
        }
        out.push(b[*i]);
        *i += 1;
    }
    *i += 1;
    Some(out)
}

fn plist(b: &[char], i: &mut usize) -> Option<Vec<Ty>> {
    skip_ws(b, i);
    if b.get(*i) != Some(&'[') {
        return None;
    }
    *i += 1;
    let mut v = Vec::new();
    loop {
        skip_ws(b, i);
        if b.get(*i) == Some(&']') {
            *i += 1;
            return Some(v);
        }
        v.push(pty(b, i)?);
    }
}

fn open(b: &[char], i: &mut usize) -> Option<()> {
    skip_ws(b, i);
    if b.get(*i) == Some(&'(') {
        *i += 1;
        Some(())
    } else {
        None
    }
}

fn close(b: &[char], i: &mut usize) -> Option<()> {
    skip_ws(b, i);
    if b.get(*i) == Some(&')') {
        *i += 1;
        Some(())
    } else {
        None
    }
}

fn pbool(b: &[char], i: &mut usize) -> Option<bool> {
    match pword(b, i).as_str() {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

fn pty(b: &[char], i: &mut usize) -> Option<Ty> {
    let w = pword(b, i);
    let leak = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
    let bx = |b: &[char], i: &mut usize| -> Option<Box<Ty>> { Some(Box::new(pty(b, i)?)) };
    Some(match w.as_str() {
        "Bool" => Ty::Bool,
        "Char" => Ty::Char,
        "Str" => Ty::Str,
        "Unit" => Ty::Unit,
        "Never" => Ty::Never,
        "String" => Ty::String,
        "Formatter" => Ty::Formatter,
        _ => {
            open(b, i)?;
            let t = match w.as_str() {
                "Int" => Ty::Int(leak(pstr(b, i)?)),
                "Float" => Ty::Float(leak(pstr(b, i)?)),
                "Named" => Ty::Named(pstr(b, i)?),
                "Param" => Ty::Param(pstr(b, i)?),
                "Dyn" => Ty::Dyn(pstr(b, i)?),
                "Ref" => {
                    let t = bx(b, i)?;
                    Ty::Ref(t, pbool(b, i)?)
                }
                "Tuple" => Ty::Tuple(plist(b, i)?),
                "Array" => {
                    let t = bx(b, i)?;
                    let n: usize = pword(b, i).parse().ok()?;
                    Ty::Array(t, n)
                }
                "Opt" => Ty::Opt(bx(b, i)?),
                "Res" => {
                    let a = bx(b, i)?;
                    Ty::Res(a, bx(b, i)?)
                }
                "App" => {
                    let n = pstr(b, i)?;
                    Ty::App(n, plist(b, i)?)
                }
                "Vec" => Ty::Vec(bx(b, i)?),
                "Boxed" => Ty::Boxed(bx(b, i)?),
                "Slice" => Ty::Slice(bx(b, i)?),
                "Rc" => Ty::Rc(bx(b, i)?),
                "Weak" => Ty::Weak(bx(b, i)?),
                "Var" => Ty::Var(pword(b, i).parse().ok()?),
                "Closure" => Ty::Closure(pword(b, i).parse().ok()?),
                "Map" => {
                    let k = bx(b, i)?;
                    let v = bx(b, i)?;
                    Ty::Map(k, v, pbool(b, i)?)
                }
                "Set" => {
                    let k = bx(b, i)?;
                    Ty::Set(k, pbool(b, i)?)
                }
                _ => return None,
            };
            close(b, i)?;
            t
        }
    })
}

pub fn parse_ty_list(s: &str) -> Option<Vec<Ty>> {
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut v = Vec::new();
    loop {
        skip_ws(&b, &mut i);
        if i >= b.len() {
            return Some(v);
        }
        v.push(pty(&b, &mut i)?);
    }
}

fn v_of(_t: &Ty) {}

// ---- escape analysis for freeing: does `x` (possibly) leave its owner in this code?
// Borrowing positions (method receivers except into_*, &x, field reads used as borrows, formatting, comparisons)
// keep x local; anything else (by-value arguments, stores, returns, closure bodies) counts as escaping.
pub fn stmt_escapes(s: &Stmt, x: &str) -> bool {
    match s {
        Stmt::Let(Pat::Bind(n), _, Some(e)) if n == x => escapes(e, x, true), // shadowing: later uses are the new x
        Stmt::Let(_, _, Some(e)) => escapes(e, x, true),
        Stmt::Expr(e) => escapes(e, x, false),
        _ => false,
    }
}

fn blk_escapes(b: &Block, x: &str, value: bool) -> bool {
    for st in &b.stmts {
        if let Stmt::Let(Pat::Bind(n), _, Some(e)) = st {
            if n == x {
                return escapes(e, x, true);
            }
        }
        if stmt_escapes(st, x) {
            return true;
        }
    }
    b.tail.as_deref().map_or(false, |t| escapes(t, x, value))
}

fn mentions(e: &Expr, x: &str) -> bool {
    let mut v = Vec::new();
    crate::ext::free_vars(e, &mut v);
    v.iter().any(|n| n == x)
}

pub fn escapes(e: &Expr, x: &str, value: bool) -> bool {
    let ev = |e: &Expr| escapes(e, x, true);
    let eb = |e: &Expr| escapes(e, x, false);
    match e {
        Expr::Var(n) => n == x && value,
        Expr::Ref(_, inner) => eb(inner),
        Expr::Field(b, _) => escapes(b, x, value),
        Expr::Index(b, i) => escapes(b, x, value) || ev(i),
        Expr::MCall(r, m, _, args) => {
            let consumes = m.starts_with("into") || m == "leak" || m == "unwrap" || m == "expect" || m == "unwrap_or" || m == "unwrap_or_default";
            escapes(r, x, consumes) || args.iter().any(|a| ev(a))
        }
        Expr::Call(_, _, args) => args.iter().any(|a| ev(a)),
        Expr::CallE(f, args) => eb(f) || args.iter().any(|a| ev(a)),
        Expr::Bin(op, l, r) => {
            if *op == "+" {
                escapes(l, x, value) || eb(r)
            } else {
                eb(l) || eb(r)
            }
        }
        Expr::Un(_, a) | Expr::Cast(a, _) => eb(a),
        Expr::Deref(a) => escapes(a, x, value),
        Expr::Assign(_, l, r) => {
            let lhs = match &**l {
                Expr::Var(n) if n == x => false,
                other => eb(other),
            };
            lhs || ev(r)
        }
        Expr::Print(_, _, a) | Expr::Format(_, a) => a.iter().any(|y| eb(y)),
        Expr::Write(t, _, _, a) => eb(t) || a.iter().any(|y| eb(y)),
        Expr::Macro(_, a) => a.iter().any(|y| eb(y)),
        Expr::Closure(..) => mentions(e, x),
        Expr::If(c, t, el) => eb(c) || blk_escapes(t, x, value) || el.as_deref().map_or(false, |y| escapes(y, x, value)),
        Expr::IfLet(_, c, t, el) => ev(c) || blk_escapes(t, x, value) || el.as_deref().map_or(false, |y| escapes(y, x, value)),
        Expr::While(_, c, b) => eb(c) || blk_escapes(b, x, false),
        Expr::WhileLet(_, _, c, b) => ev(c) || blk_escapes(b, x, false),
        Expr::For(_, _, it, b) => ev(it) || blk_escapes(b, x, false),
        Expr::Loop(_, b) => blk_escapes(b, x, false),
        Expr::Block(b) => blk_escapes(b, x, value),
        Expr::Match(sc, arms) => ev(sc) || arms.iter().any(|(_, g, b)| g.as_ref().map_or(false, |g| eb(g)) || escapes(b, x, value)),
        Expr::Return(Some(a)) | Expr::Break(_, Some(a)) | Expr::Try(a) => ev(a),
        Expr::Tuple(v) | Expr::Array(v) | Expr::VecLit(v) => v.iter().any(|y| ev(y)),
        Expr::StructLit(_, fs) => fs.iter().any(|(_, y)| ev(y)),
        Expr::Range(a, b, _) | Expr::VecRep(a, b) => ev(a) || ev(b),
        Expr::Repeat(a, _) => ev(a),
        _ => mentions(e, x),
    }
}

// ---- borrow conflicts (E0499 / E0502 / E0506), with non-lexical lifetimes for references held in `let`s:
// a borrow lives from its `let` to the last statement that mentions it
fn root_var(e: &Expr) -> Option<&str> {
    match e {
        Expr::Var(n) => Some(n),
        Expr::Field(b, _) | Expr::Index(b, _) | Expr::Deref(b) => root_var(b),
        _ => None,
    }
}

// the field path of a place expression: a.b.c -> [a, b, c]; indexing and derefs keep the path of their base
fn place_path(e: &Expr) -> Option<Vec<String>> {
    match e {
        Expr::Var(n) => Some(vec![n.clone()]),
        Expr::Field(b, f) => place_path(b).map(|mut p| {
            p.push(f.clone());
            p
        }),
        Expr::Index(b, _) | Expr::Deref(b) => place_path(b),
        _ => None,
    }
}

fn overlap(p: &[String], q: &[String]) -> bool {
    let k = p.len().min(q.len());
    p[..k] == q[..k]
}

fn overlap_excl(p: &(Vec<String>, Vec<String>), q: &[String]) -> bool {
    let (path, excl) = p;
    if !excl.is_empty() && path.len() < q.len() && q[..path.len()] == path[..] && excl.contains(&q[path.len()]) {
        return false;
    }
    overlap(path, q)
}

// an irrefutable non-binding wildcard pattern that does not inspect or read the scrutinee (Rust 2021 disjoint capture)
fn pat_no_read(p: &Pat) -> bool {
    match p {
        Pat::Wild | Pat::Rest(None) => true,
        Pat::Tuple(ps) | Pat::Slice(ps) => ps.iter().all(pat_no_read),
        _ => false,
    }
}

// every maximal place expression mentioned in e (a.x inside f(a.x) is a.x, not a);
// each entry carries any child fields excluded by struct-update (`S { f: v, ..x }` does not read `x.f`)
fn places_in(e: &Expr) -> Vec<(Vec<String>, Vec<String>)> {
    let mut covered: HashSet<*const Expr> = HashSet::new();
    let mut out = Vec::new();
    // mark places inside closures that are only matched against irrefutable non-binding patterns (not captured)
    walk(e, &mut |n| {
        if let Expr::Closure(_, body) = n {
            walk(body, &mut |m| match m {
                Expr::Match(sc, arms) if arms.len() == 1 && arms[0].1.is_none() && pat_no_read(&arms[0].0) => {
                    covered.insert(&**sc as *const Expr);
                }
                Expr::Block(b) => {
                    for st in &b.stmts {
                        if let Stmt::Let(p, _, Some(init)) = st {
                            if pat_no_read(p) && place_path(init).is_some() {
                                covered.insert(init as *const Expr);
                            }
                        }
                    }
                }
                _ => {}
            });
        }
    });
    walk(e, &mut |n| {
        if let Expr::StructLit(_, fs) = n {
            if let Some((_, base)) = fs.iter().find(|(f, _)| f == "..") {
                if let Some(bp) = place_path(base) {
                    let excl: Vec<String> = fs.iter().filter(|(f, _)| f != "..").map(|(f, _)| f.clone()).collect();
                    out.push((bp, excl));
                    covered.insert(base as *const Expr);
                }
            }
        }
        if covered.contains(&(n as *const Expr)) {
            if let Expr::Field(b, _) | Expr::Deref(b) | Expr::Index(b, _) = n {
                covered.insert(&**b as *const Expr);
            }
            return;
        }
        if let Some(p) = place_path(n) {
            out.push((p, vec![]));
            if let Expr::Field(b, _) | Expr::Deref(b) | Expr::Index(b, _) = n {
                covered.insert(&**b as *const Expr);
            }
        }
    });
    // closures capture whole variables (excluding non-read wildcard match/let places)
    walk(e, &mut |n| {
        if let Expr::Closure(ps, body) = n {
            let bound: Vec<String> = ps.iter().flat_map(|(p, _)| crate::ext::pat_names(p)).collect();
            let mut v = Vec::new();
            walk(body, &mut |m| {
                if covered.contains(&(m as *const Expr)) {
                    return;
                }
                if let Expr::Var(x) = m {
                    if !bound.contains(x) {
                        v.push(x.clone());
                    }
                }
            });
            out.extend(v.into_iter().map(|x| (vec![x], vec![])));
        }
    });
    out
}

// the places this code mutates (mutating method receivers, assignment targets, &mut borrows)
fn mutated_places(e: &Expr) -> Vec<(Vec<String>, &'static str)> {
    const MUTATING: &[&str] = &["push", "push_str", "insert", "remove", "clear", "sort", "sort_by", "sort_by_key", "sort_unstable", "sort_unstable_by", "sort_unstable_by_key", "dedup", "retain", "truncate", "pop", "extend", "extend_from_slice", "append", "drain", "swap", "reverse", "fill", "iter_mut", "get_mut", "entry", "swap_remove", "first_mut", "last_mut", "values_mut", "as_mut"];
    let mut out = Vec::new();
    walk(e, &mut |n| match n {
        Expr::MCall(r, m, _, _) if MUTATING.contains(&m.as_str()) => out.extend(place_path(r).map(|p| (p, "mutable"))),
        Expr::Assign(_, l, _) => out.extend(place_path(l).map(|p| (p, "assign"))),
        Expr::Ref(true, inner) => out.extend(place_path(inner).map(|p| (p, "mutable"))),
        _ => {}
    });
    out
}

// `let r = <init>`: the borrowed place, if init borrows one
fn borrow_place(init: &Expr) -> Option<Vec<String>> {
    match init {
        Expr::Ref(_, e) => place_path(e),
        Expr::MCall(r, _, _, _) => place_path(r),
        _ => None,
    }
}

// `let r = <init>`: does init borrow a variable, and mutably?
fn borrow_of(init: &Expr) -> Option<(String, bool)> {
    const SHARED: &[&str] = &["as_str", "as_slice", "as_bytes", "iter", "get", "first", "last", "keys", "values", "as_ref", "chars", "split", "split_whitespace", "lines", "trim", "windows", "chunks", "bytes", "char_indices"];
    const MUT: &[&str] = &["iter_mut", "get_mut", "first_mut", "last_mut", "values_mut", "as_mut", "as_mut_slice"];
    match init {
        Expr::Ref(m, e) => root_var(e).map(|x| (x.to_string(), *m)),
        Expr::MCall(r, m, _, _) if SHARED.contains(&m.as_str()) || MUT.contains(&m.as_str()) => root_var(r).map(|x| (x.to_string(), MUT.contains(&m.as_str()))),
        _ => None,
    }
}

// does this code mutate `x` (a mutating method on it, an assignment into it, or a &mut borrow of it)?
pub fn mutates(e: &Expr, x: &str) -> Option<&'static str> {
    const MUTATING: &[&str] = &["push", "push_str", "insert", "remove", "clear", "sort", "sort_by", "sort_by_key", "sort_unstable", "sort_unstable_by", "sort_unstable_by_key", "dedup", "retain", "truncate", "pop", "extend", "extend_from_slice", "append", "drain", "swap", "reverse", "fill", "iter_mut", "get_mut", "entry", "swap_remove", "first_mut", "last_mut", "values_mut", "as_mut"];
    let mut found = None;
    walk(e, &mut |n| {
        if found.is_some() {
            return;
        }
        match n {
            Expr::MCall(r, m, _, _) if MUTATING.contains(&m.as_str()) && root_var(r) == Some(x) => found = Some("mutable"),
            Expr::Assign(_, l, _) if root_var(l) == Some(x) => found = Some("assign"),
            Expr::Ref(true, inner) if root_var(inner) == Some(x) => found = Some("mutable"),
            _ => {}
        }
    });
    found
}

pub fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    let wb = |b: &Block, f: &mut dyn FnMut(&Expr)| {
        for st in &b.stmts {
            match st {
                Stmt::Let(_, _, Some(x)) | Stmt::Expr(x) => walk(x, f),
                Stmt::LetElse(_, _, x, eb) => {
                    walk(x, f);
                    for st2 in &eb.stmts {
                        if let Stmt::Expr(y) | Stmt::Let(_, _, Some(y)) = st2 {
                            walk(y, f);
                        }
                    }
                    if let Some(t) = &eb.tail {
                        walk(t, f);
                    }
                }
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            walk(t, f);
        }
    };
    match e {
        Expr::Bin(_, a, b) | Expr::Assign(_, a, b) | Expr::Index(a, b) | Expr::Range(a, b, _) | Expr::VecRep(a, b) => {
            walk(a, f);
            walk(b, f);
        }
        Expr::Un(_, a) | Expr::Field(a, _) | Expr::Try(a) | Expr::Ref(_, a) | Expr::Deref(a) | Expr::Cast(a, _) | Expr::Repeat(a, _) => walk(a, f),
        Expr::Call(_, _, v) | Expr::Tuple(v) | Expr::Array(v) | Expr::VecLit(v) | Expr::Macro(_, v) | Expr::Print(_, _, v) | Expr::Format(_, v) => v.iter().for_each(|x| walk(x, f)),
        Expr::CallE(g, v) => {
            walk(g, f);
            v.iter().for_each(|x| walk(x, f));
        }
        Expr::MCall(r, _, _, v) => {
            walk(r, f);
            v.iter().for_each(|x| walk(x, f));
        }
        Expr::Write(t, _, _, v) => {
            walk(t, f);
            v.iter().for_each(|x| walk(x, f));
        }
        Expr::StructLit(_, fs) => fs.iter().for_each(|(_, x)| walk(x, f)),
        Expr::Closure(_, b) => walk(b, f),
        Expr::If(c, t, el) | Expr::IfLet(_, c, t, el) => {
            walk(c, f);
            wb(t, f);
            if let Some(x) = el {
                walk(x, f);
            }
        }
        Expr::While(_, c, b) | Expr::WhileLet(_, _, c, b) | Expr::For(_, _, c, b) => {
            walk(c, f);
            wb(b, f);
        }
        Expr::Loop(_, b) | Expr::Block(b) => wb(b, f),
        Expr::Match(sc, arms) => {
            walk(sc, f);
            for (_, g, b) in arms {
                if let Some(g) = g {
                    walk(g, f);
                }
                walk(b, f);
            }
        }
        Expr::Return(Some(a)) | Expr::Break(_, Some(a)) => walk(a, f),
        _ => {}
    }
}

fn stmt_expr(s: &Stmt) -> Option<&Expr> {
    match s {
        Stmt::Let(_, _, Some(e)) | Stmt::Expr(e) => Some(e),
        _ => None,
    }
}

fn stmt_mentions(s: &Stmt, x: &str) -> bool {
    stmt_expr(s).map_or(false, |e| {
        let mut v = Vec::new();
        crate::ext::free_vars(e, &mut v);
        v.iter().any(|n| n == x)
    })
}

pub fn check_borrows(b: &Block) -> R<()> {
    let n = b.stmts.len();
    let at = |j: usize| -> Option<&Expr> { if j < n { stmt_expr(&b.stmts[j]) } else { b.tail.as_deref() } };
    let mentions_at = |j: usize, x: &str| -> bool {
        if j < n {
            stmt_mentions(&b.stmts[j], x)
        } else {
            b.tail.as_deref().map_or(false, |e| {
                let mut v = Vec::new();
                crate::ext::free_vars(e, &mut v);
                v.iter().any(|m| m == x)
            })
        }
    };
    for (i, st) in b.stmts.iter().enumerate() {
        let Stmt::Let(Pat::Bind(r), lt, Some(init)) = st else { continue };
        // a raw pointer made from a borrow holds no borrow
        if matches!(lt, Some(Ty::Ptr(..))) {
            continue;
        }
        let Some((x, mutable)) = borrow_of(init) else { continue };
        if &x == r {
            continue;
        }
        let bp = borrow_place(init).unwrap_or_else(|| vec![x.clone()]);
        // the borrow's last use
        let Some(last) = (i + 1..=n).rev().find(|&j| mentions_at(j, r)) else { continue };
        for j in i + 1..=last {
            // stop if either name is re-bound in between
            if let Some(Stmt::Let(Pat::Bind(m), _, _)) = b.stmts.get(j) {
                if *m == x || m == r {
                    break;
                }
            }
            let Some(e) = at(j) else { continue };
            if mutable {
                if mentions_at(j, &x) && places_in(e).iter().any(|p| overlap_excl(p, &bp)) {
                    return Err(if mutated_places(e).iter().any(|(p, _)| overlap(p, &bp)) {
                        format!("cannot borrow `{x}` as mutable more than once at a time: `{r}` is used later (error[E0499])")
                    } else {
                        format!("cannot borrow `{x}` as immutable because it is also borrowed as mutable by `{r}`, which is used later (error[E0502])")
                    });
                }
            } else if let Some(kind) = mutated_places(e).iter().find(|(p, _)| overlap(p, &bp)).map(|x| x.1) {
                // `x = &r[..]`: x is itself a reference that `r` reborrowed through, and it is given a value derived
                // from that reborrow (the place x was never borrowed)
                if kind == "assign" {
                    let mut assigns = 0;
                    let mut from_r = 0;
                    walk(e, &mut |y| {
                        if let Expr::Assign("=", lhs, rhs) = y {
                            if root_var(lhs) == Some(x.as_str()) {
                                assigns += 1;
                                let mut v = Vec::new();
                                crate::ext::free_vars(rhs, &mut v);
                                if v.iter().any(|m| m == r) && matches!(**lhs, Expr::Var(_)) {
                                    from_r += 1;
                                }
                            }
                        }
                    });
                    if assigns > 0 && assigns == from_r {
                        continue;
                    }
                    // `let r = &x[..n]; x = &x[n..];`: x is a reference being advanced (reslicing), r borrowed
                    // through it, so moving x on leaves r alone
                    let mut reslice = 0;
                    walk(e, &mut |y| {
                        if let Expr::Assign("=", lhs, rhs) = y {
                            if matches!(&**lhs, Expr::Var(v) if *v == x) {
                                let mut v = Vec::new();
                                crate::ext::free_vars(rhs, &mut v);
                                if v.iter().any(|m| *m == x) && matches!(&**rhs, Expr::Ref(..) | Expr::MCall(..)) {
                                    reslice += 1;
                                }
                            }
                        }
                    });
                    if assigns > 0 && reslice == assigns && matches!(init, Expr::Ref(_, ie) if matches!(&**ie, Expr::Index(..))) {
                        continue;
                    }
                }
                return Err(if kind == "assign" {
                    format!("cannot assign to `{x}` because it is borrowed by `{r}`, which is used later (error[E0506])")
                } else {
                    format!("cannot borrow `{x}` as mutable because it is also borrowed as immutable by `{r}`, which is used later (error[E0502])")
                });
            }
        }
    }
    Ok(())
}

fn pat_has_or(p: &Pat) -> bool {
    match p {
        Pat::Or(_) => true,
        Pat::Tuple(ps) | Pat::Variant(_, ps) | Pat::Slice(ps) => ps.iter().any(pat_has_or),
        Pat::Struct(_, fs, _) => fs.iter().any(|(_, q)| pat_has_or(q)),
        Pat::Ref(q) | Pat::At(_, q) => pat_has_or(q),
        _ => false,
    }
}

pub fn pat_names_of(p: &Pat) -> Vec<String> {
    let mut v = Vec::new();
    fn go(p: &Pat, v: &mut Vec<String>) {
        match p {
            Pat::Bind(n) => v.push(n.clone()),
            Pat::At(n, q) => {
                v.push(n.trim_start_matches("&mut ").trim_start_matches('&').to_string());
                go(q, v);
            }
            Pat::Rest(Some(n)) => v.push(n.trim_start_matches("&mut ").trim_start_matches('&').to_string()),
            Pat::Or(ps) | Pat::Tuple(ps) | Pat::Variant(_, ps) | Pat::Slice(ps) => ps.iter().for_each(|q| go(q, v)),
            Pat::Struct(_, fs, _) => fs.iter().for_each(|(_, q)| go(q, v)),
            Pat::Ref(q) => go(q, v),
            _ => {}
        }
    }
    go(p, &mut v);
    v
}

// every or-free pattern an or-pattern stands for, leftmost alternatives first, the last `|` varying fastest
fn or_alternatives(p: &Pat) -> Vec<Pat> {
    fn product(ps: &[Pat]) -> Vec<Vec<Pat>> {
        let mut acc: Vec<Vec<Pat>> = vec![vec![]];
        for q in ps {
            let alts = or_alternatives(q);
            acc = acc.into_iter().flat_map(|pre| alts.iter().map(move |a| { let mut v = pre.clone(); v.push(a.clone()); v })).collect();
        }
        acc
    }
    match p {
        Pat::Or(ps) => ps.iter().flat_map(or_alternatives).collect(),
        Pat::Tuple(ps) => product(ps).into_iter().map(Pat::Tuple).collect(),
        Pat::Slice(ps) => product(ps).into_iter().map(Pat::Slice).collect(),
        Pat::Variant(n, ps) => product(ps).into_iter().map(|v| Pat::Variant(n.clone(), v)).collect(),
        Pat::Struct(n, fs, r) => {
            let qs: Vec<Pat> = fs.iter().map(|(_, q)| q.clone()).collect();
            product(&qs).into_iter().map(|v| Pat::Struct(n.clone(), fs.iter().map(|(f, _)| f.clone()).zip(v).collect(), *r)).collect()
        }
        Pat::Ref(q) => or_alternatives(q).into_iter().map(|a| Pat::Ref(Box::new(a))).collect(),
        Pat::At(n, q) => or_alternatives(q).into_iter().map(|a| Pat::At(n.clone(), Box::new(a))).collect(),
        _ => vec![p.clone()],
    }
}

pub fn is_move_body(b: &Expr) -> bool {
    matches!(b, Expr::Block(bl) if matches!(bl.stmts.first(), Some(Stmt::Expr(Expr::Macro(m, _))) if m == "__move"))
}

// std::any::type_name spelling of a type
pub fn rust_type_name_plain(t: &Ty) -> String {
    match t {
        Ty::String => "alloc::string::String".into(),
        Ty::Str => "&str".into(),
        Ty::Vec(e) => format!("alloc::vec::Vec<{}>", rust_type_name_plain(e)),
        Ty::Boxed(e) => format!("alloc::boxed::Box<{}>", rust_type_name_plain(e)),
        Ty::Rc(e) => format!("alloc::rc::Rc<{}>", rust_type_name_plain(e)),
        Ty::Weak(e) => format!("alloc::rc::Weak<{}>", rust_type_name_plain(e)),
        Ty::Opt(e) => format!("core::option::Option<{}>", rust_type_name_plain(e)),
        Ty::Res(a, b) => format!("core::result::Result<{}, {}>", rust_type_name_plain(a), rust_type_name_plain(b)),
        Ty::Ref(i, m) => format!("&{}{}", if *m { "mut " } else { "" }, rust_type_name_plain(i)),
        Ty::Tuple(ts) => format!("({}{})", ts.iter().map(rust_type_name_plain).collect::<Vec<_>>().join(", "), if ts.len() == 1 { "," } else { "" }),
        Ty::Array(e, n) => format!("[{}; {}]", rust_type_name_plain(e), n),
        Ty::Slice(e) => format!("[{}]", rust_type_name_plain(e)),
        Ty::Named(n) => n.clone(),
        Ty::App(n, a) => format!("{}<{}>", n, a.iter().map(rust_type_name_plain).collect::<Vec<_>>().join(", ")),
        t => show(t),
    }
}

// a tail expression made only of calls, method calls, fields and operators (no closures, loops or blocks):
// its temporaries can be declared in the block and dropped after the block's locals, as Rust does
pub fn plain_chain(e: &Expr) -> bool {
    match e {
        Expr::MCall(r, _, _, a) => plain_chain(r) && a.iter().all(plain_chain),
        Expr::Call(_, _, a) => a.iter().all(plain_chain),
        Expr::Field(b, _) => plain_chain(b),
        Expr::Var(_) | Expr::Int(_) | Expr::Str(_) | Expr::Bool(_) => true,
        _ => false,
    }
}

// `void v_x = E;` (a `()` value bound to a variable once its type settled): C has no void variables, so the
// expression runs for its effects and the variable becomes a char placeholder: `char v_x = ({ E; (char)0; });`
pub fn void_vars(text: String) -> String {
    if !text.contains("void v_") {
        return text;
    }
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len() + 64);
    let mut i = 0;
    while let Some(off) = text[i..].find("void v_") {
        let p = i + off;
        // only a declaration: preceded by a statement boundary, then `void NAME = `
        let prev = text[..p].trim_end().chars().last();
        let name_end = text[p + 5..].find(|c: char| !(c.is_alphanumeric() || c == '_')).map(|k| p + 5 + k);
        let ok = matches!(prev, Some(';') | Some('{') | Some('}') | None);
        match name_end {
            Some(ne) if ok && text[ne..].starts_with(" = ") => {
                // find the `;` ending the initializer at nesting depth 0 (skipping strings and chars)
                let mut j = ne + 3;
                let mut depth = 0i32;
                let mut end = None;
                while j < b.len() {
                    match b[j] {
                        b'"' | b'\'' => {
                            let q = b[j];
                            j += 1;
                            while j < b.len() && b[j] != q {
                                if b[j] == b'\\' {
                                    j += 1;
                                }
                                j += 1;
                            }
                        }
                        b'(' | b'{' | b'[' => depth += 1,
                        b')' | b'}' | b']' => depth -= 1,
                        b';' if depth == 0 => {
                            end = Some(j);
                            break;
                        }
                        _ => {}
                    }
                    j += 1;
                }
                if let Some(e) = end {
                    out.push_str(&text[i..p]);
                    out.push_str(&format!("char {} = ({{ {}; (char)0; }});", &text[p + 5..ne], &text[ne + 3..e]));
                    i = e + 1;
                    continue;
                }
                out.push_str(&text[i..p + 7]);
                i = p + 7;
            }
            _ => {
                out.push_str(&text[i..p + 7]);
                i = p + 7;
            }
        }
    }
    out.push_str(&text[i..]);
    out
}
