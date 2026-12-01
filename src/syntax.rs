// Lexer, AST and parser for flint's Rust subset.

use std::collections::HashMap;

// std::ffi / std::os::raw C type aliases and the primitive each one is on this target
pub fn c_alias_prim(n: &str) -> Option<&'static str> {
    Some(match n {
        "c_int" => "i32",
        "c_uint" => "u32",
        "c_long" | "c_longlong" | "ssize_t" | "c_ssize_t" | "ptrdiff_t" | "c_ptrdiff_t" => "i64",
        "c_ulong" | "c_ulonglong" | "size_t" => "u64",
        "c_short" => "i16",
        "c_ushort" => "u16",
        "c_char" if cfg!(all(any(target_os = "linux", target_os = "android"), not(any(target_arch = "x86_64", target_arch = "x86")))) => "u8",
        "c_char" | "c_schar" => "i8",
        "c_uchar" => "u8",
        "c_double" => "f64",
        "c_float" => "f32",
        _ => return None,
    })
}

// a fast 64-bit hasher for the compiler's own cache keys (std's SipHash is built to resist attackers, which a
// build cache does not need, and was a large share of front-end time): 8 bytes per step, 128-bit multiply mixing
pub struct FastHasher(u64);
impl Default for FastHasher {
    fn default() -> Self {
        FastHasher(0x243f_6a88_85a3_08d3)
    }
}
#[inline]
fn fh_mix(a: u64, b: u64) -> u64 {
    let r = (a as u128).wrapping_mul(b as u128);
    (r as u64) ^ ((r >> 64) as u64)
}
impl std::hash::Hasher for FastHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        let mut it = bytes.chunks_exact(8);
        for c in &mut it {
            h = fh_mix(h ^ u64::from_le_bytes(c.try_into().unwrap()), 0x9e37_79b9_7f4a_7c15);
        }
        let r = it.remainder();
        let mut t = [0u8; 8];
        t[..r.len()].copy_from_slice(r);
        h = fh_mix(h ^ u64::from_le_bytes(t) ^ ((r.len() as u64) << 56), 0xbf58_476d_1ce4_e5b9);
        self.0 = h;
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.0 = fh_mix(self.0 ^ x, 0x9e37_79b9_7f4a_7c15);
    }
    #[inline]
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
    fn finish(&self) -> u64 {
        fh_mix(self.0, 0x94d0_49bb_1331_11eb)
    }
}

#[derive(Debug, Clone, PartialEq, Hash)]
pub enum Tok {
    Ident(String),
    Int(String),
    Float(String),
    Str(String),
    DocStr(String),
    Char(u32),
    ByteStr(String),
    Lifetime(String),
    P(&'static str),
    Eof,
}

const PUNCT: &[&str] = &[
    "<<=", ">>=", "...", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "<<", ">>", "..", "+", "-", "*", "/", "%", "=", "<", ">", "!", "&", "|", "^", "(", ")", "{",
    "}", "[", "]", ",", ";", ":", ".", "#", "?", "@", "'", "$",
    // `~` is a Rust token (no expression uses it; macro patterns such as syn's `Token![~]` match it)
    "~",
];

// #[target_feature(enable = "avx2,..")] of each fn by name: its C definition is compiled for those features
pub static TARGET_FEATURES: std::sync::LazyLock<std::sync::Mutex<HashMap<String, String>>> = std::sync::LazyLock::new(Default::default);
// functions marked #[unsafe(naked)] / #[naked]: emitted as file-scope assembly defining their symbol
pub static NAKED_FNS: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);

// #[repr(..)] of each struct / enum by name: "C", "packed", "packed(2)", "align(16)", "u8", ..
pub static REPRS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<String>>>> = std::sync::LazyLock::new(Default::default);

// trait objects of generic traits: (specialised trait name, trait, type arguments)
pub static DYN_SPECS: std::sync::LazyLock<std::sync::Mutex<Vec<(String, String, Vec<Ty>)>>> = std::sync::LazyLock::new(Default::default);

thread_local! {
    // the type arguments of the last pattern path with a turbofish (`Foo::<i32>(a, b)`): (path, arguments)
    static PAT_TARGS: std::cell::RefCell<Option<(String, Vec<Ty>)>> = const { std::cell::RefCell::new(None) };
}

// private fields ("Type.field") and private inherent methods ("Type::method") declared inside a module: that module's path
thread_local! {
    static TL_NAMES: std::cell::RefCell<std::collections::HashSet<String>> = std::cell::RefCell::new(Default::default());
}
pub static PRIVATE: std::sync::LazyLock<std::sync::Mutex<HashMap<String, String>>> = std::sync::LazyLock::new(Default::default);
// the module each function inside a module was declared in
pub static FN_MODS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, String>>> = std::sync::LazyLock::new(Default::default);

// the type arguments each trait gives its supertraits (`trait Foo<T>: Bar<i32> + Bar<T>`): (supertrait, arguments), in order
pub static SUPER_ARGS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<(String, Vec<Ty>)>>>> = std::sync::LazyLock::new(Default::default);

// trait default methods copied into an impl that did not write them (impl type::method names)
pub static COPIED_DEFAULTS: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);

// trait methods taking `self: Box<Self>` (their copies into impls are methods of Box<Target>)
pub static BOX_SELF: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);

// types with #[derive(Clone)] or #[derive(Copy)]
pub static CLONE_DERIVES: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);

// methods with `where Self: Sized` (never called through a trait object, so not in its vtable)
// the Rust edition being compiled (`--edition`): 2024 changes where temporaries of `if let` and block tails drop
pub static EDITION: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(2021);
pub fn edition_2024() -> bool {
    EDITION.load(std::sync::atomic::Ordering::Relaxed) >= 2024
}
thread_local! {
    // #[track_caller]: names of the functions carrying the attribute (prescan), whether the attribute was just seen,
    // and whether the function body being parsed is a tracked one
    static TRACKED_NAMES: std::cell::RefCell<std::collections::HashSet<String>> = Default::default();
    static TRACK_NEXT: std::cell::Cell<bool> = Default::default();
    static NAKED_NEXT: std::cell::Cell<bool> = Default::default();
    // #[target_feature(enable = "..")] just seen: the features, for the fn that follows
    static TF_NEXT: std::cell::RefCell<Option<String>> = Default::default();
    static IN_TRACKED: std::cell::Cell<bool> = Default::default();
}
// names of the fns carrying #[track_caller]; those declared inside a `trait` block also go to TRACKED_DECLS
fn scan_tracked(t: &[Tok]) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let mut decls = std::collections::HashSet::new();
    if t.iter().any(|x| matches!(x, Tok::Ident(n) if n == "Location")) {
        let mut depth = 0usize;
        let mut trait_at: Option<usize> = None; // brace depth of the enclosing trait block
        let mut pending_trait = false;
        for i in 0..t.len() {
            match &t[i] {
                Tok::Ident(k) if k == "trait" && matches!(t.get(i + 1), Some(Tok::Ident(_))) && trait_at.is_none() => pending_trait = true,
                Tok::P(";") => pending_trait = false,
                Tok::P("{") => {
                    depth += 1;
                    if std::mem::take(&mut pending_trait) {
                        trait_at = Some(depth);
                    }
                }
                Tok::P("}") => {
                    if trait_at == Some(depth) {
                        trait_at = None;
                    }
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            if let [Tok::P("#"), Tok::P("["), Tok::Ident(a), Tok::P("]")] = &t[i..(i + 4).min(t.len())] {
                if a == "track_caller" {
                    // the fn this attribute sits on: past other attributes and qualifiers
                    let mut k = i + 4;
                    while k + 1 < t.len() && k < i + 512 {
                        if t[k] == Tok::P("#") && (t.get(k + 1) == Some(&Tok::P("[")) || (t.get(k + 1) == Some(&Tok::P("!")) && t.get(k + 2) == Some(&Tok::P("[")))) {
                            k += if t.get(k + 1) == Some(&Tok::P("!")) { 2 } else { 1 };
                            k += tree_len(t, k).max(1);
                            continue;
                        }
                        match (&t[k], &t[k + 1]) {
                            (Tok::Ident(f), Tok::Ident(n)) if f == "fn" => {
                                out.insert(n.clone());
                                if trait_at.is_some() {
                                    decls.insert(n.clone());
                                }
                                break;
                            }
                            (Tok::P("{") | Tok::P("}") | Tok::P(";"), _) => break,
                            _ => k += 1,
                        }
                    }
                }
            }
        }
        if !out.is_empty() {
            decls.insert("#any".into());
            // std declares Index::index and IndexMut::index_mut with the attribute: `a[i]` on a user impl is a tracked call
            decls.insert("index".into());
            decls.insert("index_mut".into());
            if t.windows(2).any(|w| matches!(w, [Tok::Ident(f), Tok::Ident(n)] if f == "fn" && (n == "index" || n == "index_mut"))) {
                out.insert("index".into());
                out.insert("index_mut".into());
            }
        }
    }
    *TRACKED_DECLS.lock().unwrap() = decls;
    out
}
pub static TRACKED_DECLS: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);
// `&Location { file, line, column }` for the token at `pos`
thread_local! {
    // line starts of the source a position is in (keyed by the text's address): finding a line is a binary search
    static LINE_STARTS: std::cell::RefCell<(usize, Vec<usize>)> = Default::default();
}

fn location_lit(pos: usize) -> Expr {
    let (path, src, at) = source_at(pos);
    let at = at.min(src.len());
    let key = src.as_ptr() as usize ^ src.len();
    let (line, start) = LINE_STARTS.with(|ls| {
        let mut ls = ls.borrow_mut();
        if ls.0 != key {
            let mut v = vec![0];
            v.extend(src.match_indices('\n').map(|(i, _)| i + 1));
            *ls = (key, v);
        }
        let k = ls.1.partition_point(|&s| s <= at); // lines starting at or before `at`
        (k, ls.1[k - 1])
    });
    let col = src[start..at].chars().count() + 1;
    Expr::Macro("__location".into(), vec![Expr::StructLit("Location".into(), vec![("file".into(), Expr::Str(path)), ("line".into(), Expr::Int(format!("{}u32", line))), ("column".into(), Expr::Int(format!("{}u32", col)))])])
}
// a call of a #[track_caller] function hands its own position (or, inside a tracked function, that function's caller)
fn track_call(call: Expr, name: &str, pos: usize) -> Expr {
    let last = name.rsplit("::").next().unwrap_or(name);
    if !TRACKED_NAMES.with(|t| t.borrow().contains(last)) {
        return call;
    }
    let loc = if IN_TRACKED.with(|c| c.get()) { Expr::Var("__caller_loc".into()) } else { location_lit(pos) };
    Expr::Macro("__track".into(), vec![call, loc])
}
pub static SIZED_SELF: std::sync::LazyLock<std::sync::Mutex<std::collections::HashSet<String>>> = std::sync::LazyLock::new(Default::default);

// `NAME__l3`: a local item renamed for its block
fn unhygiene_l(n: &str) -> bool {
    ["__l", "__in"].iter().any(|sep| matches!(n.rsplit_once(sep), Some((b, k)) if !b.is_empty() && !k.is_empty() && k.bytes().all(|c| c.is_ascii_digit())))
}

// bounds with trait arguments (`V: A<T>`, `G: GetRef<'a, isize>`), by function: (parameter, trait, arguments)
pub static BOUND_ARGS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<(String, String, Vec<Ty>)>>>> = std::sync::LazyLock::new(Default::default);
thread_local! {
    static BOUND_ARG_POS: std::cell::RefCell<Vec<(String, String, usize)>> = const { std::cell::RefCell::new(Vec::new()) };
}

// the associated types a `dyn Foo<A = Bar>` specialisation fixes, by specialised trait name
pub static DYN_BINDS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<(String, Ty)>>>> = std::sync::LazyLock::new(Default::default);
// canonical higher-rank lifetime signatures for `dyn for<..> Tr<..>` specialisations
pub static DYN_LIFE: std::sync::LazyLock<std::sync::Mutex<HashMap<String, String>>> = std::sync::LazyLock::new(Default::default);
// interned canonical higher-rank lifetime signatures for `fn(..)` / `dyn Fn(..)` types (1-indexed; 0 = none)
pub static HR_TAGS: std::sync::LazyLock<std::sync::Mutex<Vec<String>>> = std::sync::LazyLock::new(Default::default);
// high bit in Ty::FnPtr's 3rd field marks a zero-sized function item (distinct size_of = 0 and type_name)
pub const FN_ITEM_BIT: u32 = 0x8000_0000;
pub static FN_ITEM_NAMES: std::sync::LazyLock<std::sync::Mutex<Vec<String>>> = std::sync::LazyLock::new(Default::default);
// lifetime parameter count of each struct, enum, or trait (for std::any::type_name)
pub static LIFE_ARITY: std::sync::LazyLock<std::sync::Mutex<HashMap<String, usize>>> = std::sync::LazyLock::new(Default::default);
// lexical item path for hoisted local items and impl methods (for std::any::type_name)
pub static ITEM_TYPE_PATH: std::sync::LazyLock<std::sync::Mutex<HashMap<String, String>>> = std::sync::LazyLock::new(Default::default);
// `where P: Tr<Name = Pat>` bounds on trait impls, keyed by impl owner type_key (for resolving associated types)
pub static IMPL_ASSOC_BOUNDS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<(String, String, Ty)>>>> = std::sync::LazyLock::new(Default::default);

pub fn intern_hr(s: String) -> u32 {
    let mut v = HR_TAGS.lock().unwrap();
    if let Some(i) = v.iter().position(|x| x == &s) {
        return (i + 1) as u32;
    }
    v.push(s);
    v.len() as u32
}

pub fn intern_fn_item(s: String) -> u32 {
    let mut v = FN_ITEM_NAMES.lock().unwrap();
    if let Some(i) = v.iter().position(|x| x == &s) {
        return FN_ITEM_BIT | (i as u32);
    }
    v.push(s);
    FN_ITEM_BIT | ((v.len() - 1) as u32)
}

pub fn fn_item_name(tag: u32) -> Option<String> {
    if tag < FN_ITEM_BIT {
        return None;
    }
    FN_ITEM_NAMES.lock().unwrap().get((tag & !FN_ITEM_BIT) as usize).cloned()
}

fn fmt_impl_target_path(t: &Ty, raw: &[Tok]) -> String {
    let fn_tr = raw.iter().find_map(|tok| match tok {
        Tok::Ident(k) if matches!(k.as_str(), "FnOnce" | "FnMut" | "Fn") => Some(k.as_str()),
        _ => None,
    }).unwrap_or("Fn");
    fn go(t: &Ty, fn_tr: &str) -> String {
        match t {
            Ty::Param(_) | Ty::Var(_) => "_".into(),
            Ty::Int(n) | Ty::Float(n) => n.to_string(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Str => "&str".into(),
            Ty::Unit => "()".into(),
            Ty::Never => "!".into(),
            Ty::String => "alloc::string::String".into(),
            Ty::Vec(i) => format!("alloc::vec::Vec<{}>", go(i, fn_tr)),
            Ty::Opt(i) => format!("core::option::Option<{}>", go(i, fn_tr)),
            Ty::Res(a, b) => format!("core::result::Result<{}, {}>", go(a, fn_tr), go(b, fn_tr)),
            Ty::Boxed(i) => format!("alloc::boxed::Box<{}>", go(i, fn_tr)),
            Ty::Rc(i) => format!("alloc::rc::Rc<{}>", go(i, fn_tr)),
            Ty::Ref(i, m) => format!("&{}{}", if *m { "mut " } else { "" }, go(i, fn_tr)),
            Ty::Ptr(i, m) => format!("*{} {}", if *m { "mut" } else { "const" }, go(i, fn_tr)),
            Ty::Slice(e) => format!("[{}]", go(e, fn_tr)),
            Ty::Array(e, n) => format!("[{}; {}]", go(e, fn_tr), n),
            Ty::Tuple(ts) => format!("({}{})", ts.iter().map(|x| go(x, fn_tr)).collect::<Vec<_>>().join(", "), if ts.len() == 1 { "," } else { "" }),
            Ty::FnBox(ps, r, _) => {
                let rs = if **r == Ty::Unit { String::new() } else { format!(" -> {}", go(r, fn_tr)) };
                format!("alloc::boxed::Box<dyn core::ops::function::{}({}){}>", fn_tr, ps.iter().map(|x| go(x, fn_tr)).collect::<Vec<_>>().join(", "), rs)
            }
            Ty::FnPtr(ps, r, _) => {
                let rs = if **r == Ty::Unit { String::new() } else { format!(" -> {}", go(r, fn_tr)) };
                format!("fn({}){}", ps.iter().map(|x| go(x, fn_tr)).collect::<Vec<_>>().join(", "), rs)
            }
            Ty::Named(n) => ITEM_TYPE_PATH.lock().unwrap().get(n).cloned().unwrap_or_else(|| n.clone()),
            Ty::App(n, a) => {
                let base = ITEM_TYPE_PATH.lock().unwrap().get(n).cloned().unwrap_or_else(|| n.clone());
                let n_life = LIFE_ARITY.lock().unwrap().get(n).copied().unwrap_or(0);
                let mut parts: Vec<String> = vec!["'_".into(); n_life];
                parts.extend(a.iter().map(|x| go(x, fn_tr)));
                format!("{}<{}>", base, parts.join(", "))
            }
            Ty::Dyn(d) => format!("dyn {}", d),
            _ => "_".into(),
        }
    }
    go(t, fn_tr)
}

// count lifetime parameters declared on each struct, enum, or trait (`struct Foo<'a>` -> 1)
fn scan_life_arity(toks: &[Tok]) -> HashMap<String, usize> {
    let mut out = HashMap::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if matches!(&toks[i], Tok::Ident(k) if k == "struct" || k == "enum" || k == "trait") {
            if let (Tok::Ident(name), Tok::P("<")) = (&toks[i + 1], &toks[i + 2]) {
                let mut depth = 1i32;
                let mut j = i + 3;
                let mut count = 0usize;
                let mut expect_param = true;
                while j < toks.len() && depth > 0 {
                    match &toks[j] {
                        Tok::P("<") => depth += 1,
                        Tok::P(">") => depth -= 1,
                        Tok::P(">>") => depth -= 2,
                        Tok::P(",") if depth == 1 => expect_param = true,
                        Tok::Lifetime(_) if depth == 1 && expect_param => {
                            count += 1;
                            expect_param = false;
                        }
                        _ if depth == 1 => expect_param = false,
                        _ => {}
                    }
                    j += 1;
                }
                if count > 0 {
                    out.insert(name.clone(), count);
                }
            }
        }
        i += 1;
    }
    out
}

// canonical De Bruijn lifetime signature of a higher-rank fn / Fn / dyn Trait type, for TypeId and Any
fn canon_hr_life(raw: &[Tok], life_arity: &HashMap<String, usize>) -> Option<String> {
    struct Scope {
        names: Vec<(String, Option<usize>)>,
        next_id: usize,
        inputs: Vec<String>,
        in_ret: bool,
    }
    let mut toks: Vec<Tok> = Vec::with_capacity(raw.len() + 2);
    for t in raw {
        if matches!(t, Tok::P(">>")) {
            toks.push(Tok::P(">"));
            toks.push(Tok::P(">"));
        } else {
            toks.push(t.clone());
        }
    }
    fn elided_life(scopes: &mut [Scope], has_life: &mut bool) -> String {
        *has_life = true;
        if let Some(sc) = scopes.last_mut() {
            if sc.in_ret && sc.inputs.len() == 1 {
                return sc.inputs[0].clone();
            }
            let k = sc.next_id;
            sc.next_id += 1;
            let s = format!("^0.{}", k);
            if !sc.in_ret {
                sc.inputs.push(s.clone());
            }
            s
        } else {
            "'e".into()
        }
    }
    fn resolve_life(l: &str, scopes: &mut [Scope], has_life: &mut bool) -> String {
        *has_life = true;
        if l == "'static" {
            return "'s".into();
        }
        if l == "'_" {
            return elided_life(scopes, has_life);
        }
        let n = scopes.len();
        for si in (0..n).rev() {
            if let Some(idx) = scopes[si].names.iter().position(|(nm, _)| nm == l) {
                let k = match scopes[si].names[idx].1 {
                    Some(k) => k,
                    None => {
                        let k = scopes[si].next_id;
                        scopes[si].next_id += 1;
                        scopes[si].names[idx].1 = Some(k);
                        k
                    }
                };
                let db = n - 1 - si;
                let s = format!("^{}.{}", db, k);
                if si + 1 == n && !scopes[si].in_ret {
                    scopes[si].inputs.push(s.clone());
                }
                return s;
            }
        }
        if let Some(sc) = scopes.last_mut() {
            if !sc.in_ret {
                sc.inputs.push("'f".into());
            }
        }
        "'f".into()
    }
    fn parse_for(toks: &[Tok], i: &mut usize) -> Vec<(String, Option<usize>)> {
        let mut names = Vec::new();
        if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "for") && matches!(toks.get(*i + 1), Some(Tok::P("<"))) {
            *i += 2;
            while *i < toks.len() && !matches!(toks[*i], Tok::P(">")) {
                if let Tok::Lifetime(l) = &toks[*i] {
                    names.push((l.clone(), None));
                }
                *i += 1;
            }
            if matches!(toks.get(*i), Some(Tok::P(">"))) {
                *i += 1;
            }
        }
        names
    }
    fn parse_fn(toks: &[Tok], i: &mut usize, names: Vec<(String, Option<usize>)>, scopes: &mut Vec<Scope>, life_arity: &HashMap<String, usize>, out: &mut String, has_life: &mut bool) {
        scopes.push(Scope { names, next_id: 0, inputs: vec![], in_ret: false });
        out.push_str("fn(");
        if matches!(toks.get(*i), Some(Tok::P("("))) {
            *i += 1;
            let mut first = true;
            while *i < toks.len() && !matches!(toks[*i], Tok::P(")")) {
                if !first {
                    out.push(',');
                }
                first = false;
                if matches!(toks.get(*i), Some(Tok::Ident(_))) && matches!(toks.get(*i + 1), Some(Tok::P(":"))) && !matches!(toks.get(*i + 2), Some(Tok::P(":"))) {
                    *i += 2;
                }
                if matches!(toks.get(*i), Some(Tok::P("..."))) {
                    *i += 1;
                } else {
                    parse_ty(toks, i, scopes, life_arity, out, has_life);
                }
                if matches!(toks.get(*i), Some(Tok::P(","))) {
                    *i += 1;
                }
            }
            if matches!(toks.get(*i), Some(Tok::P(")"))) {
                *i += 1;
            }
        }
        out.push(')');
        if matches!(toks.get(*i), Some(Tok::P("->"))) {
            *i += 1;
            if let Some(sc) = scopes.last_mut() {
                sc.in_ret = true;
            }
            out.push_str("->");
            parse_ty(toks, i, scopes, life_arity, out, has_life);
        }
        scopes.pop();
    }
    fn parse_ty(toks: &[Tok], i: &mut usize, scopes: &mut Vec<Scope>, life_arity: &HashMap<String, usize>, out: &mut String, has_life: &mut bool) {
        if *i >= toks.len() {
            return;
        }
        if matches!(toks[*i], Tok::P("&")) {
            *i += 1;
            let l = if let Some(Tok::Lifetime(l)) = toks.get(*i) {
                let s = resolve_life(l, scopes, has_life);
                *i += 1;
                s
            } else {
                elided_life(scopes, has_life)
            };
            if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "mut") {
                *i += 1;
            }
            out.push('&');
            out.push_str(&l);
            out.push('(');
            parse_ty(toks, i, scopes, life_arity, out, has_life);
            out.push(')');
            return;
        }
        if matches!(toks[*i], Tok::P("&&")) {
            *i += 1;
            let l1 = elided_life(scopes, has_life);
            let l2 = if let Some(Tok::Lifetime(l)) = toks.get(*i) {
                let s = resolve_life(l, scopes, has_life);
                *i += 1;
                s
            } else {
                elided_life(scopes, has_life)
            };
            if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "mut") {
                *i += 1;
            }
            out.push('&');
            out.push_str(&l1);
            out.push_str("(&");
            out.push_str(&l2);
            out.push('(');
            parse_ty(toks, i, scopes, life_arity, out, has_life);
            out.push_str("))");
            return;
        }
        if matches!(toks[*i], Tok::P("*")) {
            *i += 1;
            if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "const" || k == "mut") {
                *i += 1;
            }
            parse_ty(toks, i, scopes, life_arity, out, has_life);
            return;
        }
        if matches!(toks[*i], Tok::P("(")) {
            *i += 1;
            out.push('(');
            let mut first = true;
            while *i < toks.len() && !matches!(toks[*i], Tok::P(")")) {
                if !first {
                    out.push(',');
                }
                first = false;
                parse_ty(toks, i, scopes, life_arity, out, has_life);
                if matches!(toks.get(*i), Some(Tok::P(","))) {
                    *i += 1;
                }
            }
            if matches!(toks.get(*i), Some(Tok::P(")"))) {
                *i += 1;
            }
            out.push(')');
            return;
        }
        if matches!(toks[*i], Tok::P("[")) {
            *i += 1;
            out.push('[');
            parse_ty(toks, i, scopes, life_arity, out, has_life);
            if matches!(toks.get(*i), Some(Tok::P(";"))) {
                let mut d = 1i32;
                *i += 1;
                while *i < toks.len() && d > 0 {
                    match toks[*i] {
                        Tok::P("[") => d += 1,
                        Tok::P("]") => d -= 1,
                        _ => {}
                    }
                    if d > 0 {
                        *i += 1;
                    }
                }
            }
            if matches!(toks.get(*i), Some(Tok::P("]"))) {
                *i += 1;
            }
            out.push(']');
            return;
        }
        if matches!(toks[*i], Tok::Ident(ref k) if k == "dyn") {
            *i += 1;
            out.push_str("dyn(");
            parse_ty(toks, i, scopes, life_arity, out, has_life);
            out.push(')');
            return;
        }
        let for_names = parse_for(toks, i);
        while matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "unsafe" || k == "extern") {
            *i += 1;
            if matches!(toks.get(*i), Some(Tok::Str(_))) {
                *i += 1;
            }
        }
        if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "fn") {
            *i += 1;
            parse_fn(toks, i, for_names, scopes, life_arity, out, has_life);
            return;
        }
        if matches!(toks.get(*i), Some(Tok::Ident(k)) if k == "Fn" || k == "FnMut" || k == "FnOnce") && matches!(toks.get(*i + 1), Some(Tok::P("("))) {
            *i += 1;
            parse_fn(toks, i, for_names, scopes, life_arity, out, has_life);
            while matches!(toks.get(*i), Some(Tok::P("+"))) {
                *i += 1;
                if let Some(Tok::Lifetime(l)) = toks.get(*i) {
                    out.push('+');
                    out.push_str(&resolve_life(l, scopes, has_life));
                    *i += 1;
                } else if *i < toks.len() {
                    *i += 1;
                }
            }
            return;
        }
        let pushed_for = !for_names.is_empty();
        if pushed_for {
            scopes.push(Scope { names: for_names, next_id: 0, inputs: vec![], in_ret: false });
        }
        if matches!(toks.get(*i), Some(Tok::P("::"))) {
            *i += 1;
        }
        let mut short = String::new();
        if let Some(Tok::Ident(id)) = toks.get(*i) {
            short = id.clone();
            *i += 1;
            while matches!(toks.get(*i), Some(Tok::P("::"))) && matches!(toks.get(*i + 1), Some(Tok::Ident(_))) {
                if let Some(Tok::Ident(id)) = toks.get(*i + 1) {
                    short = id.clone();
                }
                *i += 2;
            }
        } else {
            *i += 1;
        }
        if matches!(toks.get(*i), Some(Tok::P("<"))) {
            *i += 1;
            out.push('<');
            let mut first = true;
            while *i < toks.len() && !matches!(toks[*i], Tok::P(">")) {
                if !first {
                    out.push(',');
                }
                first = false;
                if let Tok::Lifetime(l) = &toks[*i] {
                    out.push_str(&resolve_life(l, scopes, has_life));
                    *i += 1;
                } else if matches!(toks.get(*i), Some(Tok::Ident(_))) && matches!(toks.get(*i + 1), Some(Tok::P("="))) {
                    *i += 2;
                    parse_ty(toks, i, scopes, life_arity, out, has_life);
                } else {
                    parse_ty(toks, i, scopes, life_arity, out, has_life);
                }
                if matches!(toks.get(*i), Some(Tok::P(","))) {
                    *i += 1;
                }
            }
            if matches!(toks.get(*i), Some(Tok::P(">"))) {
                *i += 1;
            }
            out.push('>');
        } else if let Some(&k) = life_arity.get(&short) {
            out.push('<');
            for j in 0..k {
                if j > 0 {
                    out.push(',');
                }
                out.push_str(&elided_life(scopes, has_life));
            }
            out.push('>');
        }
        while matches!(toks.get(*i), Some(Tok::P("+"))) {
            *i += 1;
            if let Some(Tok::Lifetime(l)) = toks.get(*i) {
                out.push('+');
                out.push_str(&resolve_life(l, scopes, has_life));
                *i += 1;
            } else if *i < toks.len() {
                *i += 1;
            }
        }
        if pushed_for {
            scopes.pop();
        }
    }
    let mut i = 0;
    let mut scopes = Vec::new();
    let mut out = String::new();
    let mut has_life = false;
    parse_ty(&toks, &mut i, &mut scopes, life_arity, &mut out, &mut has_life);
    has_life.then_some(out)
}

// array lengths written as constant expressions the parser cannot evaluate (`[T; <S<Z>>::N]`, `[T; N + 1]`):
// the type keeps `__cexpr<k>` as its length, evaluated where the type is used
pub static CONST_EXPRS: std::sync::LazyLock<std::sync::Mutex<Vec<Expr>>> = std::sync::LazyLock::new(Default::default);

pub fn const_expr_of(name: &str) -> Option<Expr> {
    let k: usize = name.strip_prefix("__cexpr")?.parse().ok()?;
    CONST_EXPRS.lock().unwrap().get(k).cloned()
}

// the trait a `dyn Foo<A>` specialisation was made from (the name itself for any other trait)
pub fn dyn_base(n: &str) -> String {
    if !n.contains("__dyn") {
        return n.to_string();
    }
    DYN_SPECS.lock().unwrap().iter().find(|s| s.0 == n).map_or_else(|| n.to_string(), |s| s.1.clone())
}

// the type arguments of a `dyn Foo<A>` specialisation
pub fn dyn_args(n: &str) -> Option<(String, Vec<Ty>)> {
    if !n.contains("__dyn") {
        return None;
    }
    DYN_SPECS.lock().unwrap().iter().find(|s| s.0 == n).map(|s| (s.1.clone(), s.2.clone()))
}

pub fn has_param(t: &Ty) -> bool {
    format!("{:?}", t).contains("Param(")
}

// `dyn Foo` and `dyn Foo<A>` written in generic code are the same object type as any `dyn Foo<X>` specialisation
pub fn dyn_same(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    if dyn_base(a) != dyn_base(b) {
        return false;
    }
    let generic = |n: &str| !n.contains("__dyn") || dyn_args(n).map_or(false, |(_, xs)| xs.iter().any(has_param));
    generic(a) || generic(b)
}

pub fn reprs_of(name: &str) -> Vec<String> {
    REPRS.lock().unwrap().get(name).cloned().unwrap_or_default()
}

pub struct Lexed {
    pub toks: Vec<Tok>,
    pub pos: Vec<usize>,
}

fn escape(b: &[u8], i: &mut usize) -> u32 {
    // b[*i] is the char after the backslash
    let c = b[*i];
    *i += 1;
    match c {
        b'n' => 10,
        b't' => 9,
        b'r' => 13,
        b'0' => 0,
        b'\\' => 92,
        b'\'' => 39,
        b'"' => 34,
        b'x' => {
            let v = u32::from_str_radix(std::str::from_utf8(&b[*i..*i + 2]).unwrap_or("0"), 16).unwrap_or(0);
            *i += 2;
            v
        }
        b'u' => {
            // \u{XXXX}
            let close = b[*i..].iter().position(|x| *x == b'}').unwrap_or(0);
            let v = u32::from_str_radix(&std::str::from_utf8(&b[*i + 1..*i + close]).unwrap_or("0").replace('_', ""), 16).unwrap_or(0);
            *i += close + 1;
            v
        }
        o => o as u32,
    }
}

pub fn lex(src: &str) -> Result<Lexed, String> {
    // like rustc: CRLF line endings read as LF
    let crlf = if src.contains("\r\n") { Some(src.replace("\r\n", "\n")) } else { None };
    let src: &str = crlf.as_deref().unwrap_or(src);
    let b = src.as_bytes();
    let (mut i, mut toks, mut pos) = (0usize, Vec::new(), Vec::new());
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() || c == 0x0b {
            i += 1;
            continue;
        }
        if c >= 0x80 {
            // unicode whitespace (BOM, LRM/RLM, NEL, line/paragraph separators) and identifiers
            let ch = src[i..].chars().next().unwrap();
            if matches!(ch, '\u{feff}' | '\u{200e}' | '\u{200f}' | '\u{85}' | '\u{2028}' | '\u{2029}') || ch.is_whitespace() {
                i += ch.len_utf8();
                continue;
            }
            if ch.is_alphabetic() {
                pos.push(i);
                let s = i;
                while i < b.len() {
                    let ch = src[i..].chars().next().unwrap();
                    if ch.is_alphanumeric() || ch == '_' {
                        i += ch.len_utf8();
                    } else {
                        break;
                    }
                }
                toks.push(Tok::Ident(src[s..i].to_string()));
                continue;
            }
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            let start = i;
            let inner = b.get(i + 2) == Some(&b'!');
            let outer = b.get(i + 2) == Some(&b'/') && b.get(i + 3) != Some(&b'/');
            let content_start = i + 3;
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            if inner || outer {
                let doc = src[content_start..i].to_string();
                let emit: &[Tok] = if inner {
                    &[Tok::P("#"), Tok::P("!"), Tok::P("["), Tok::Ident("doc".into()), Tok::P("="), Tok::DocStr(doc), Tok::P("]")]
                } else {
                    &[Tok::P("#"), Tok::P("["), Tok::Ident("doc".into()), Tok::P("="), Tok::DocStr(doc), Tok::P("]")]
                };
                for tk in emit {
                    pos.push(start);
                    toks.push(tk.clone());
                }
            }
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let start = i;
            let inner = b.get(i + 2) == Some(&b'!');
            let outer = b.get(i + 2) == Some(&b'*') && b.get(i + 3) != Some(&b'*') && b.get(i + 3) != Some(&b'/');
            let content_start = start + 3;
            i += 2;
            let mut depth = 1;
            while i + 1 < b.len() && depth > 0 {
                if b[i] == b'/' && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let content_end = if depth == 0 {
                i - 2
            } else {
                i = b.len();
                b.len()
            };
            if (inner || outer) && content_end >= content_start {
                let doc = src[content_start..content_end].to_string();
                let emit: &[Tok] = if inner {
                    &[Tok::P("#"), Tok::P("!"), Tok::P("["), Tok::Ident("doc".into()), Tok::P("="), Tok::DocStr(doc), Tok::P("]")]
                } else {
                    &[Tok::P("#"), Tok::P("["), Tok::Ident("doc".into()), Tok::P("="), Tok::DocStr(doc), Tok::P("]")]
                };
                for tk in emit {
                    pos.push(start);
                    toks.push(tk.clone());
                }
            }
            continue;
        }
        pos.push(i);
        // r"..." / r#"..."# / br"..."
        let raw_at = if c == b'r' { Some(i + 1) } else if c == b'b' && b.get(i + 1) == Some(&b'r') { Some(i + 2) } else { None };
        if let Some(mut j) = raw_at {
            let mut hashes = 0;
            while b.get(j) == Some(&b'#') {
                hashes += 1;
                j += 1;
            }
            if b.get(j) == Some(&b'"') {
                let start = j + 1;
                let close: String = std::iter::once('"').chain(std::iter::repeat('#').take(hashes)).collect();
                let end = src[start..].find(&close).ok_or_else(|| format!("unterminated raw string at byte {}", i))? + start;
                let text = src[start..end].to_string();
                toks.push(if c == b'b' { Tok::ByteStr(text.bytes().map(|b| b as char).collect()) } else { Tok::Str(text) });
                i = end + close.len();
                continue;
            }
        }
        // raw identifier r#name
        if c == b'r' && b.get(i + 1) == Some(&b'#') && b.get(i + 2).map_or(false, |x| x.is_ascii_alphabetic() || *x == b'_') {
            let s = i + 2;
            i = s;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let w = &src[s..i];
            // a raw identifier that spells a keyword gets a name no keyword check matches
            let kw = matches!(w, "as" | "break" | "const" | "continue" | "crate" | "else" | "enum" | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct" | "super" | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while" | "async" | "await" | "dyn" | "union" | "macro_rules" | "try" | "yield" | "gen" | "default" | "auto" | "raw");
            toks.push(Tok::Ident(if kw { format!("{}__r", w) } else { w.to_string() }));
            continue;
        }
        // c"..." : a C string literal (a NUL-terminated byte string)
        if c == b'c' && b.get(i + 1) == Some(&b'"') {
            i += 2;
            let mut s: Vec<u8> = Vec::new();
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                    let x = b[i] == b'x';
                    let v = escape(b, &mut i);
                    if x {
                        s.push(v as u8);
                    } else {
                        let mut buf = [0u8; 4];
                        s.extend_from_slice(char::from_u32(v).unwrap_or('?').encode_utf8(&mut buf).as_bytes());
                    }
                } else {
                    s.push(b[i]);
                    i += 1;
                }
            }
            i += 1;
            s.push(0);
            toks.push(Tok::ByteStr(s.iter().map(|&b| b as char).collect()));
            continue;
        }
        // b'x' and b"..."
        if c == b'b' && b.get(i + 1) == Some(&b'\'') {
            i += 2;
            let v = if b[i] == b'\\' {
                i += 1;
                escape(b, &mut i)
            } else {
                i += 1;
                b[i - 1] as u32
            };
            i += 1;
            toks.push(Tok::Int(format!("{}u8", v)));
            continue;
        }
        if c == b'b' && b.get(i + 1) == Some(&b'"') {
            i += 2;
            let mut s: Vec<u8> = Vec::new();
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                    if b.get(i) == Some(&b'\n') {
                        while i < b.len() && b[i].is_ascii_whitespace() {
                            i += 1;
                        }
                        continue;
                    }
                    let v = escape(b, &mut i);
                    s.push(v as u8);
                } else {
                    s.push(b[i]);
                    i += 1;
                }
            }
            i += 1;
            toks.push(Tok::ByteStr(s.iter().map(|&b| b as char).collect()));
            continue;
        }
        if c == b'r' && b.get(i + 1) == Some(&b'#') && b.get(i + 2).map_or(false, |x| x.is_ascii_alphabetic() || *x == b'_') {
            // raw identifier r#name: the name itself; a keyword gets a spelling no keyword has
            let s = i + 2;
            i = s;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let w = &src[s..i];
            const KW: &[&str] = &["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "union", "self", "Self"];
            toks.push(Tok::Ident(if KW.contains(&w) { format!("r_{}", w) } else { w.to_string() }));
        } else if c.is_ascii_alphabetic() || c == b'_' {
            let s = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || (b[i] >= 0x80 && src[i..].chars().next().map_or(false, |ch| ch.is_alphanumeric()))) {
                i += src[i..].chars().next().map_or(1, |ch| ch.len_utf8());
            }
            toks.push(Tok::Ident(src[s..i].to_string()));
        } else if c.is_ascii_digit() {
            let s = i;
            let hex = b[i] == b'0' && i + 1 < b.len() && matches!(b[i + 1], b'x' | b'o' | b'b');
            let mut float = false;
            while i < b.len() {
                let ch = b[i];
                if ch.is_ascii_digit() || ch == b'_' || (hex && ch.is_ascii_hexdigit()) || (hex && i == s + 1) {
                    i += 1;
                } else if ch == b'.' && !float && !hex && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
                    float = true;
                    i += 1;
                } else if ch == b'.' && !float && !hex && b.get(i + 1).map_or(true, |x| !(x.is_ascii_alphabetic() || *x == b'_' || *x == b'.' || *x >= 0x80))
                    && !(toks.last() == Some(&Tok::P(".")))
                {
                    // `1.` is a float literal
                    float = true;
                    i += 1;
                    break;
                } else if (ch == b'e' || ch == b'E') && !hex && i + 1 < b.len()
                    && (b[i + 1].is_ascii_digit() || ((b[i + 1] == b'+' || b[i + 1] == b'-') && i + 2 < b.len() && b[i + 2].is_ascii_digit()))
                {
                    float = true;
                    i += 2;
                } else if ch.is_ascii_alphabetic() {
                    // type suffix: u8, i64, usize, f32 ..
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                        i += 1;
                    }
                    break;
                } else {
                    break;
                }
            }
            let mut t = src[s..i].replace('_', "");
            if (float && !hex) || t.ends_with("f64") || t.ends_with("f32") {
                toks.push(Tok::Float(t));
            } else {
                toks.push(Tok::Int(t));
            }
        } else if c == b'"' {
            i += 1;
            let mut s: Vec<u8> = Vec::new();
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 1;
                    if b[i] == b'\n' {
                        // line continuation: skip the newline and leading whitespace
                        while i < b.len() && b[i].is_ascii_whitespace() {
                            i += 1;
                        }
                        continue;
                    }
                    let v = escape(b, &mut i);
                    let mut buf = [0u8; 4];
                    s.extend_from_slice(char::from_u32(v).unwrap_or('?').encode_utf8(&mut buf).as_bytes());
                } else {
                    s.push(b[i]);
                    i += 1;
                }
            }
            i += 1;
            toks.push(Tok::Str(String::from_utf8_lossy(&s).to_string()));
        } else if c == b'\'' {
            // char literal, or a lifetime ('a) which we skip
            let is_char = (i + 2 < b.len() && b[i + 1] == b'\\') || {
                // 'x' : one utf-8 char then a quote
                let rest = &src[i + 1..];
                let ch = rest.chars().next();
                ch.map_or(false, |ch| rest[ch.len_utf8()..].starts_with('\''))
            };
            if is_char {
                i += 1;
                let v = if b[i] == b'\\' {
                    i += 1;
                    escape(b, &mut i)
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                    ch as u32
                };
                i += 1; // closing quote
                toks.push(Tok::Char(v));
            } else {
                let st = i + 1;
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                toks.push(Tok::Lifetime(src[st..i].to_string()));
            }
        } else {
            let p = PUNCT.iter().find(|p| src[i..].starts_with(**p)).ok_or_else(|| format!("unexpected character '{}' at byte {}", c as char, i))?;
            i += p.len();
            toks.push(Tok::P(p));
        }
    }
    pos.push(b.len());
    toks.push(Tok::Eof);
    // `Box<Fn(i32)>`, `&FnMut()` (2015 edition, before `dyn`): a bare Fn trait object is `dyn Fn`
    let mut k = 1;
    while k + 1 < toks.len() {
        let bare = matches!(&toks[k], Tok::Ident(f) if f == "Fn" || f == "FnMut" || f == "FnOnce") && toks[k + 1] == Tok::P("(");
        let after = match &toks[k - 1] {
            Tok::P("<") | Tok::P("&") | Tok::P("&&") => true,
            Tok::Ident(m) if m == "mut" => k >= 2 && matches!(toks[k - 2], Tok::P("&") | Tok::P("&&")),
            _ => false,
        };
        if bare && after {
            toks.insert(k, Tok::Ident("dyn".into()));
            let p = pos[k];
            pos.insert(k, p);
            k += 1;
        }
        k += 1;
    }
    // `super let x = e;` (what pin! expands to): a let whose value outlives its block; without lifetimes it is a let
    if toks.windows(2).any(|w| matches!(w, [Tok::Ident(a), Tok::Ident(b)] if a == "super" && b == "let")) {
        let mut k = 0;
        while k + 1 < toks.len() {
            if matches!((&toks[k], &toks[k + 1]), (Tok::Ident(a), Tok::Ident(b)) if a == "super" && b == "let") {
                toks.remove(k);
                pos.remove(k);
            } else {
                k += 1;
            }
        }
    }
    Ok(Lexed { toks, pos })
}

#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Int(&'static str),
    Float(&'static str),
    Bool,
    Char,
    Str, // &str (string literals)
    Unit,
    Named(String), // struct or enum
    Ref(Box<Ty>, bool),
    Tuple(Vec<Ty>),
    Array(Box<Ty>, usize),
    Opt(Box<Ty>),
    Res(Box<Ty>, Box<Ty>),
    Never,
    Param(String),         // a generic parameter, before monomorphization
    App(String, Vec<Ty>),  // a generic struct/enum applied to types
    Vec(Box<Ty>),
    String,
    Boxed(Box<Ty>),
    Slice(Box<Ty>),        // only behind a reference: &[T]
    Var(u32),              // an inference variable
    Closure(usize),        // a closure value (expanded inline at each call)
    Formatter,             // fmt::Formatter, a C stream
    Map(Box<Ty>, Box<Ty>, bool), // HashMap / BTreeMap (sorted)
    Set(Box<Ty>, bool),          // HashSet / BTreeSet
    Dyn(String),                 // dyn Trait (only behind & or Box)
    Rc(Box<Ty>),                 // Rc / Arc: ref-counted shared heap pointer
    Weak(Box<Ty>),               // Weak<T>: weak reference to an Rc / Arc box (null when empty)
    Assoc(Box<Ty>, String),      // an associated type: <T as Trait>::Name, Self::Item
    ArrayN(Box<Ty>, Box<Ty>),    // [T; N] with a const-generic length (Param N / Var / Named("#k"))
    FnPtr(Vec<Ty>, Box<Ty>, u32), // fn(A) -> R (last: higher-rank lifetime tag or FN_ITEM_BIT | idx, 0 = none)
    FnBox(Vec<Ty>, Box<Ty>, u32), // Box<dyn Fn(A) -> R> / &dyn Fn / impl Fn returned: code + environment
    Ptr(Box<Ty>, bool),          // raw pointer *const T / *mut T (same C representation as a reference)
}

impl Ty {
    pub fn is_int(&self) -> bool {
        matches!(self, Ty::Int(_))
    }
    pub fn is_num(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Float(_))
    }
    pub fn deref_all(&self) -> &Ty {
        match self {
            Ty::Ref(t, _) => t.deref_all(),
            t => t,
        }
    }
}

#[derive(Debug, Clone)]
pub enum Pat {
    Wild,
    Bind(String),
    Lit(Box<Expr>),
    Range(Box<Expr>, Box<Expr>, bool),
    Or(Vec<Pat>),
    Tuple(Vec<Pat>),
    Variant(String, Vec<Pat>),                 // E::V(p, q) / Some(p) / None / Point(a, b)
    Struct(String, Vec<(String, Pat)>, bool), // E::V { x, y: p, .. } / Point { x, .. }
    Ref(Box<Pat>),
    Slice(Vec<Pat>),            // [a, b, .., z]
    Rest(Option<String>),       // `..` or `name @ ..` inside a slice pattern
    At(String, Box<Pat>),       // name @ pattern
    RefBind(String, bool),      // `ref name` / `ref mut name`: binds a reference to the matched place
}

#[derive(Debug, Clone)]
pub enum Expr {
    Int(String),
    Float(String),
    Bool(bool),
    Char(u32),
    Str(String),
    Var(String),
    Bin(&'static str, Box<Expr>, Box<Expr>),
    Un(&'static str, Box<Expr>),
    Call(String, Vec<Ty>, Vec<Expr>),
    CallE(Box<Expr>, Vec<Expr>), // calling the value of an expression
    MCall(Box<Expr>, String, Vec<Ty>, Vec<Expr>),
    Closure(Vec<(Pat, Option<Ty>)>, Box<Expr>),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    StructLit(String, Vec<(String, Expr)>),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat(Box<Expr>, usize),
    Range(Box<Expr>, Box<Expr>, bool),
    Assign(&'static str, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    IfLet(Pat, Box<Expr>, Block, Option<Box<Expr>>),
    While(Option<String>, Box<Expr>, Block),
    WhileLet(Option<String>, Pat, Box<Expr>, Block),
    For(Option<String>, Pat, Box<Expr>, Block),
    Loop(Option<String>, Block),
    Match(Box<Expr>, Vec<(Pat, Option<Expr>, Expr)>),
    Block(Block),
    Break(Option<String>, Option<Box<Expr>>),
    Continue(Option<String>),
    Return(Option<Box<Expr>>),
    Try(Box<Expr>),
    Ref(bool, Box<Expr>),
    Deref(Box<Expr>),
    Cast(Box<Expr>, Ty),
    Print(u8, String, Vec<Expr>), // 0 print, 1 println, 2 eprint, 3 eprintln
    Macro(String, Vec<Expr>),     // panic!, assert!, assert_eq!, assert_ne!, unreachable!, todo!
    VecLit(Vec<Expr>),
    VecRep(Box<Expr>, Box<Expr>),
    Format(String, Vec<Expr>),
    Write(Box<Expr>, bool, String, Vec<Expr>), // write!/writeln!(f, ...)
}

// the std functions the standard macros expand to (`-Zunpretty=expanded` output), mapped back to the macro forms
// flint implements: println! is `::std::io::_print(format_args!(..))`, format! is `::alloc::fmt::format(..)`, ..
fn expanded_std_call(name: &str, mut a: Vec<Expr>) -> Result<Expr, Vec<Expr>> {
    let n = name.strip_prefix("core::").or_else(|| name.strip_prefix("alloc::")).or_else(|| name.strip_prefix("std::"));
    let Some(n) = n else { return Err(a) };
    let fmt_arg = |a: &mut Vec<Expr>| -> Option<(String, Vec<Expr>)> {
        match a.as_slice() {
            [Expr::Format(..)] => match a.pop() {
                Some(Expr::Format(f, x)) => Some((f, x)),
                _ => None,
            },
            _ => None,
        }
    };
    let esc = |m: &str| m.replace('{', "{{").replace('}', "}}");
    match n {
        "io::_print" | "io::_eprint" => match fmt_arg(&mut a) {
            Some((f, x)) => Ok(Expr::Print(if n == "io::_print" { 0 } else { 2 }, f, x)),
            None => Err(a),
        },
        "fmt::format" => match fmt_arg(&mut a) {
            Some((f, x)) => Ok(Expr::Format(f, x)),
            None => Err(a),
        },
        "__export::must_use" if a.len() == 1 => Ok(a.pop().unwrap()),
        // vec![a, b]: `box_assume_init_into_vec_unsafe(write_box_via_move(Box::new_uninit(), [a, b]))`
        "boxed::box_assume_init_into_vec_unsafe" if a.len() == 1 => match a.pop().unwrap() {
            Expr::Call(w, _, mut wa) if w.ends_with("intrinsics::write_box_via_move") && wa.len() == 2 => match wa.pop().unwrap() {
                Expr::Array(xs) => Ok(Expr::VecLit(xs)),
                x => {
                    wa.push(x);
                    Err(vec![Expr::Call(w, vec![], wa)])
                }
            },
            x => Err(vec![x]),
        },
        // vec![x; n]
        "vec::from_elem" if a.len() == 2 => {
            let n = a.pop().unwrap();
            let x = a.pop().unwrap();
            Ok(Expr::VecRep(Box::new(x), Box::new(n)))
        }
        // assert_eq!/assert_ne!: `assert_failed(kind, &*left, &*right, None | Some(format_args!(..)))`
        "panicking::assert_failed" if a.len() == 4 => {
            let msg = a.pop().unwrap();
            let r = a.pop().unwrap();
            let l = a.pop().unwrap();
            let kind = a.pop().unwrap();
            let mut args = vec![kind, l, r];
            let fmt = match msg {
                Expr::Call(n, _, mut m) if (n == "Some" || n.ends_with("Option::Some")) && m.len() == 1 => {
                    args.insert(1, m.pop().unwrap());
                    "assertion `left {} right` failed: {}\n  left: {:?}\n right: {:?}"
                }
                _ => "assertion `left {} right` failed\n  left: {:?}\n right: {:?}",
            };
            Ok(Expr::Macro("panic".into(), std::iter::once(Expr::Str(fmt.into())).chain(args).collect()))
        }
        // #[derive(Debug)]: `Formatter::debug_struct_field2_finish(f, "S", "a", &x, "b", &y)` is
        // `f.debug_struct("S").field("a", &x).field("b", &y).finish()`
        _ if a.len() >= 2 && !n.contains("_fields_finish") && (n.starts_with("fmt::Formatter::debug_struct_field") || n.starts_with("fmt::Formatter::debug_tuple_field")) && n.ends_with("_finish") => {
            let st = n.contains("debug_struct");
            let mut it = a.into_iter();
            let f = it.next().unwrap();
            let nm = it.next().unwrap();
            let mut e = Expr::MCall(Box::new(f), if st { "debug_struct" } else { "debug_tuple" }.into(), vec![], vec![nm]);
            let rest: Vec<Expr> = it.collect();
            for c in rest.chunks(if st { 2 } else { 1 }) {
                e = Expr::MCall(Box::new(e), "field".into(), vec![], c.to_vec());
            }
            Ok(Expr::MCall(Box::new(e), "finish".into(), vec![], vec![]))
        }
        "fmt::Formatter::write_str" | "fmt::Formatter::write_fmt" if a.len() == 2 => {
            let x = a.pop().unwrap();
            let f = a.pop().unwrap();
            if let Expr::Format(fs, fa) = x {
                return Ok(Expr::Write(Box::new(f), false, fs, fa));
            }
            Ok(Expr::Write(Box::new(f), false, "{}".into(), vec![x]))
        }
        "panicking::panic_fmt" => match fmt_arg(&mut a) {
            Some((f, x)) => Ok(Expr::Macro("panic".into(), std::iter::once(Expr::Str(f)).chain(x).collect())),
            None => Err(a),
        },
        "panicking::panic" | "panicking::panic_str_2015" => match a.as_slice() {
            [Expr::Str(m)] => Ok(Expr::Macro("panic".into(), vec![Expr::Str(esc(m))])),
            _ => Err(a),
        },
        "panicking::panic_display" | "panicking::panic_str" if a.len() == 1 => Ok(Expr::Macro("panic".into(), vec![Expr::Str("{}".into()), a.pop().unwrap()])),
        "panicking::unreachable_display" if a.len() == 1 => Ok(Expr::Macro("panic".into(), vec![Expr::Str("internal error: entered unreachable code: {}".into()), a.pop().unwrap()])),
        _ => Err(a),
    }
}

// #[derive(Debug)] on a struct with more than five fields:
//   let names: &'static _ = &["a", ..]; let values: &[&dyn Debug] = &[&self.a, ..];
//   Formatter::debug_struct_fields_finish(f, "S", names, values)
// is `f.debug_struct("S").field("a", &self.a)...finish()`
fn debug_fields_block(b: &mut Block) {
    let Some(Expr::Call(n, _, a)) = b.tail.as_deref() else { return };
    let (n, a) = (n.clone(), a.clone());
    if !n.ends_with("fmt::Formatter::debug_struct_fields_finish") && !n.ends_with("fmt::Formatter::debug_tuple_fields_finish") {
        return;
    }
    let st = n.ends_with("debug_struct_fields_finish");
    let arr = |b: &Block, v: &Expr| -> Option<Vec<Expr>> {
        let Expr::Var(v) = v else { return None };
        b.stmts.iter().find_map(|s| match s {
            Stmt::Let(Pat::Bind(x), _, Some(Expr::Ref(_, e))) if x == v => match &**e {
                Expr::Array(xs) => Some(xs.clone()),
                _ => None,
            },
            _ => None,
        })
    };
    let (names, values) = if st {
        if a.len() != 4 {
            return;
        }
        match (arr(b, &a[2]), arr(b, &a[3])) {
            (Some(n), Some(v)) if n.len() == v.len() => (n, v),
            _ => return,
        }
    } else {
        if a.len() != 3 {
            return;
        }
        match arr(b, &a[2]) {
            Some(v) => (vec![], v),
            None => return,
        }
    };
    let mut e = Expr::MCall(Box::new(a[0].clone()), if st { "debug_struct" } else { "debug_tuple" }.into(), vec![], vec![a[1].clone()]);
    for (k, v) in values.into_iter().enumerate() {
        let mut fa = vec![];
        if st {
            fa.push(names[k].clone());
        }
        fa.push(v);
        e = Expr::MCall(Box::new(e), "field".into(), vec![], fa);
    }
    b.tail = Some(Box::new(Expr::MCall(Box::new(e), "finish".into(), vec![], vec![])));
    let used: Vec<String> = a[2..].iter().filter_map(|x| if let Expr::Var(v) = x { Some(v.clone()) } else { None }).collect();
    b.stmts.retain(|s| !matches!(s, Stmt::Let(Pat::Bind(x), _, _) if used.contains(x)));
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let(Pat, Option<Ty>, Option<Expr>),
    LetElse(Pat, Option<Ty>, Expr, Block),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SelfKind {
    Value,
    Ref,
    RefMut,
}

#[derive(Debug, Clone)]
pub struct Func {
    pub name: String,
    pub self_kind: Option<SelfKind>,
    pub owner: Option<String>,
    pub params: Vec<(Pat, Ty)>,
    pub ret: Ty,
    pub body: Block,
    pub generics: Vec<String>,    // impl generics followed by the fn's own
    pub self_ty: Option<Ty>,      // the impl's target type (may mention generics)
    pub trait_name: Option<String>,
    pub trait_args: Vec<Ty>,      // the trait's type arguments in the impl this method comes from (`impl Bar<i32> for S`)
    pub fn_bounds: Vec<(String, Ty)>, // `F: Fn(A) -> R` bounds on the fn's own generic parameters
    pub assoc_bounds: Vec<(String, String, Ty)>, // `P: Trait<Name = T>` bounds (fn and impl generics): <P>::Name == T
    pub src_hash: u64, // hash of the function's tokens (after macro expansion), for the lowering cache
}

#[derive(Debug, Clone)]
pub struct Struct {
    pub union: bool,
    pub copy: bool,
    pub name: String,
    pub generics: Vec<String>,
    pub fields: Vec<(String, Ty)>,
    pub tuple: bool,
}

#[derive(Debug, Clone)]
pub struct Enum {
    pub discrs: Vec<i64>, // explicit / implicit discriminant per variant
    pub copy: bool,
    pub name: String,
    pub generics: Vec<String>,
    // variant name, payload fields (names are "0", "1".. for tuple variants), is_struct_variant
    pub variants: Vec<(String, Vec<(String, Ty)>, bool)>,
}

pub struct Program {
    pub funcs: Vec<Func>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub consts: Vec<(String, Ty, Expr)>,
    pub traits: Vec<Trait>,
    pub impls: Vec<(Option<String>, Ty, Vec<String>)>, // (trait, target, impl generics)
    pub impl_bounds: Vec<Vec<(String, String)>>,       // per impl: (impl generic, trait) bounds
    pub externs: Vec<Func>,                            // extern "C" declarations
    pub impl_targs: Vec<Vec<Ty>>,                      // the trait's type arguments, per impl (parallel to impls)
    pub statics: Vec<(String, Ty, Expr)>,              // `static` items: real global variables
    pub assoc: Vec<(String, String, Ty, Vec<String>, Ty)>, // (type key, name, type, impl generics, impl target)
    pub uses: Vec<(String, String)>, // (local name, full path); local name "*" is a glob of the path
    pub generic_consts: Vec<(String, Vec<String>, Ty)>, // impl consts evaluated per use: (name, impl generics, impl target)
    pub bounds: HashMap<String, Vec<(String, String)>>, // function name -> (generic parameter, trait) bounds
}

#[derive(Debug, Clone)]
pub struct Trait {
    pub const_defaults: Vec<(String, Ty, Expr)>,
    pub name: String,
    pub generics: Vec<String>,
    pub required: Vec<String>,
    pub defaults: Vec<Func>, // methods with a body; `Self` is Ty::Param("Self")
    pub sigs: Vec<Func>,     // every method, in declaration order (the vtable layout)
    pub supers: Vec<String>, // supertraits (last path segment)
}

pub struct Parser<'a> {
    gen_defaults: HashMap<String, Vec<(String, Option<Ty>)>>, // struct/enum -> its generics with their defaults
    last_gen: Vec<(String, Option<Ty>)>,                       // defaults seen by the latest generics() call
    t: Vec<Tok>,
    pos: Vec<usize>,
    _l: std::marker::PhantomData<&'a ()>,
    macros: HashMap<String, Vec<(Vec<Tok>, Vec<Tok>)>>,
    expansions: usize,
    i: usize,
    self_ty: Option<Ty>,
    self_name: Option<String>,
    gparams: Vec<String>,
    no_struct: bool,
    consts: std::rc::Rc<HashMap<String, usize>>,
    gt: bool, // a `>` left over from splitting `>>`
    mod_depth: usize,
    aliases: std::rc::Rc<HashMap<String, Ty>>,
    alias_params: std::rc::Rc<HashMap<String, Vec<String>>>,
    impl_n: usize,
    impl_params: Vec<String>,
    derives: Vec<String>,
    in_ret: bool,
    cfg_off: bool, // the item after the last attribute is configured out
    pub local_uses: Vec<(String, String)>,
    const_generics: std::collections::HashSet<String>,
    struct_names: std::rc::Rc<std::collections::HashSet<String>>,
    enum_names: std::rc::Rc<std::collections::HashSet<String>>, // every `enum NAME` in the program
    trait_names: std::rc::Rc<std::collections::HashSet<String>>, // every `trait NAME` in the program
    bounds: Vec<(String, String)>, // (generic parameter, trait) bounds seen in the current item
    fn_bounds: HashMap<String, Vec<(String, String)>>,
    extra_funcs: Vec<Func>, // functions synthesised from derives (Default on an enum)
    last_item: Option<Ty>,  // the `Item = T` binding seen by the last type_args
    last_binds: Vec<(String, Ty)>, // every `Name = T` binding seen by the last type_args
    self_box: bool,        // the last method parsed takes `self: Box<Self>`
    self_wrap: Option<Ty>,  // the last method parsed takes self through nested pointers: `self: &Box<Rc<Self>>` (the type under the reference)
    var_scopes: Vec<HashMap<String, String>>,
    var_seq: usize,
    fn_has_macro: bool,
    in_hr: bool,
    in_type_name: bool,
    scope_path: Vec<String>,
    life_arity: std::rc::Rc<HashMap<String, usize>>,
    const_toks: std::rc::Rc<HashMap<String, Option<Vec<Tok>>>>, // `const NAME: T = <tokens>;` (None: the name is ambiguous)
    enum_discr: std::rc::Rc<HashMap<String, i64>>,                           // "Enum::Variant" -> discriminant, for constant evaluation
    const_env: std::cell::RefCell<Vec<HashMap<String, Expr>>>,  // locals of the const fn being evaluated
    alias_src: std::rc::Rc<HashMap<String, Vec<Tok>>>,          // every item-level `type X = ..;`, for aliases used before their declaration
    mod_names: Vec<String>,                                     // the enclosing `mod` blocks, for module_path!
    fn_bound_pos: Vec<(String, usize)>, // (generic parameter, token index of its Fn(..) bound)
    assoc_bound_pos: Vec<(String, String, usize)>, // (parameter, associated type, token index of the bound type)
    impl_assoc_bounds: Vec<(String, String, usize)>, // the same, declared on the enclosing impl
    thread_locals: std::collections::HashSet<String>, // statics declared by thread_local! (KEY.with(f) is f(&KEY))
    dup_items: std::rc::Rc<std::collections::HashSet<String>>, // item names declared more than once (outside impls)
    renames: usize,
    macro_block: bool, // the block at i is a macro expansion: its items are renamed apart
    seen_types: std::collections::HashSet<String>, // struct / enum names parsed so far
}

thread_local! {
    // the source file (path, text) being compiled, for file! / line! / column! / module_path! / include_str!
    static SOURCE: std::cell::RefCell<(String, std::rc::Rc<String>)> = Default::default();
}

thread_local! {
    // files spliced in by include!: their tokens' positions are (index + 1) << 40 plus the offset in the file
    static INCLUDED: std::cell::RefCell<Vec<(String, std::rc::Rc<String>)>> = Default::default();
}

// the file (path, text) and offset a token position refers to
fn source_at(pos: usize) -> (String, std::rc::Rc<String>, usize) {
    if pos >= 1 << 40 {
        if let Some((p, t)) = INCLUDED.with(|v| v.borrow().get((pos >> 40) - 1).cloned()) {
            return (p, t, pos & ((1 << 40) - 1));
        }
    }
    let (p, t) = SOURCE.with(|s| s.borrow().clone());
    (p, t, pos)
}

pub fn set_source(path: &str, text: &str) {
    SOURCE.with(|s| *s.borrow_mut() = (path.to_string(), std::rc::Rc::new(text.to_string())));
}

// a token's text, as stringify! prints it
fn tok_text(t: &Tok) -> String {
    match t {
        Tok::Ident(s) => s.strip_suffix("__r").map(|b| format!("r#{}", b)).unwrap_or_else(|| s.clone()),
        Tok::Int(s) | Tok::Float(s) => s.clone(),
        Tok::Str(s) => format!("{:?}", s),
        Tok::DocStr(s) => {
            let mut h = 0usize;
            while s.contains(&format!("\"{}", "#".repeat(h))) {
                h += 1;
            }
            let hashes = "#".repeat(h);
            format!("r{}\"{}\"{}", hashes, s, hashes)
        }
        Tok::ByteStr(s) => format!("b{:?}", s),
        Tok::Char(c) => format!("{:?}", char::from_u32(*c).unwrap_or('?')),
        Tok::Lifetime(l) => format!("'{}", l),
        Tok::P(p) => p.to_string(),
        Tok::Eof => String::new(),
    }
}

// stringify!: source spacing where the tokens come straight from the source, rustc's pretty-printer spacing otherwise
fn tts_to_string(t: &[Tok], pos: &[usize]) -> String {
    let src = SOURCE.with(|s| s.borrow().1.clone());
    let mut out = String::new();
    for k in 0..t.len() {
        let cur = tok_text(&t[k]);
        if k > 0 {
            let prev = tok_text(&t[k - 1]);
            let space = if pos[k] > pos[k - 1] && src.len() >= pos[k] && src.get(pos[k - 1]..pos[k]).map_or(false, |g| g.starts_with(prev.as_str())) {
                // both tokens from the source: was there whitespace between them?
                src[pos[k - 1] + prev.len()..pos[k]].chars().any(|c| c.is_whitespace())
            } else {
                let tight_after = matches!(prev.as_str(), "(" | "[" | "." | "::" | "#" | "$" | "&" | "!" | "'");
                let tight_before = matches!(cur.as_str(), "," | ";" | "." | ")" | "]" | "?" | "::" | ":")
                    || (cur == "(" && matches!(t[k - 1], Tok::Ident(_)))
                    || (cur == "!" && matches!(t[k - 1], Tok::Ident(_)))
                    || (cur == "[" && matches!(t[k - 1], Tok::Ident(_) | Tok::P(")") | Tok::P("]")))
                    || (cur == "<" && matches!(t[k - 1], Tok::Ident(_)))
                    || (cur == ">" && !matches!(t[k - 1], Tok::P("-") | Tok::P("=")))
                    || prev == "<" && k >= 2 && matches!(t[k - 2], Tok::Ident(_));
                !(tight_after || tight_before)
            };
            if space {
                out.push(' ');
            }
        }
        out.push_str(&cur);
    }
    out
}

type R<T> = Result<T, String>;

// `struct S(.., [T]);` / `struct S { .., tail: dyn Tr }`: a struct whose last field is unsized without being generic.
// It is the generic unsized struct at that tail: `struct S__dst<__Tail: ?Sized>(.., __Tail); type S = S__dst<[T]>;`
fn desugar_unsized_structs(lx: &Lexed) -> Lexed {
    let t = &lx.toks;
    let closer = |open: usize| -> Option<usize> {
        let mut d = 0i32;
        for (k, x) in t.iter().enumerate().skip(open) {
            match x {
                Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                Tok::P(")") | Tok::P("]") | Tok::P("}") => {
                    d -= 1;
                    if d == 0 {
                        return Some(k);
                    }
                }
                _ => {}
            }
        }
        None
    };
    // (struct keyword index, tail type range, end of the item)
    let mut found: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut i = 0;
    while i + 3 < t.len() {
        let is_struct = matches!((&t[i], &t[i + 1], &t[i + 2]), (Tok::Ident(k), Tok::Ident(_), Tok::P("(") | Tok::P("{")) if k == "struct");
        if !is_struct || (i > 0 && matches!(&t[i - 1], Tok::P(".") | Tok::P("::") | Tok::P("$"))) {
            i += 1;
            continue;
        }
        let tuple = t[i + 2] == Tok::P("(");
        let Some(close) = closer(i + 2) else { break };
        // the last field: after the last top-level comma (a trailing comma aside)
        let mut end = close;
        if end > i + 3 && t[end - 1] == Tok::P(",") {
            end -= 1;
        }
        let (mut start, mut d, mut angle) = (i + 3, 0i32, 0i32);
        for k in i + 3..end {
            match &t[k] {
                Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                Tok::P(")") | Tok::P("]") | Tok::P("}") => d -= 1,
                Tok::P("<") => angle += 1,
                Tok::P(">") => angle -= 1,
                Tok::P(">>") => angle -= 2,
                Tok::P(",") if d == 0 && angle <= 0 => start = k + 1,
                _ => {}
            }
        }
        // skip attributes, visibility and (in a record struct) the field name
        loop {
            if start + 1 < end && t[start] == Tok::P("#") && t[start + 1] == Tok::P("[") {
                match closer(start + 1) {
                    Some(c) if c < end => start = c + 1,
                    _ => break,
                }
            } else if start < end && matches!(&t[start], Tok::Ident(k) if k == "pub") {
                start += 1;
                if start < end && t[start] == Tok::P("(") {
                    match closer(start) {
                        Some(c) if c < end => start = c + 1,
                        _ => break,
                    }
                }
            } else {
                break;
            }
        }
        if !tuple && start + 1 < end && matches!(&t[start], Tok::Ident(_)) && t[start + 1] == Tok::P(":") {
            start += 2;
        }
        let slice = start < end && t[start] == Tok::P("[") && closer(start) == Some(end - 1) && {
            let mut d = 0i32;
            !t[start..end].iter().any(|x| {
                match x {
                    Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                    Tok::P(")") | Tok::P("]") | Tok::P("}") => d -= 1,
                    _ => {}
                }
                d == 1 && *x == Tok::P(";")
            })
        };
        let object = start < end && matches!(&t[start], Tok::Ident(k) if k == "dyn");
        let item_end = if tuple { close + 1 } else { close };
        if (slice || object) && (!tuple || t.get(close + 1) == Some(&Tok::P(";"))) {
            found.push((i, start, end, item_end));
        }
        i = close + 1;
    }
    if found.is_empty() {
        return Lexed { toks: lx.toks.clone(), pos: lx.pos.clone() };
    }
    let mut toks = Vec::with_capacity(t.len() + 16 * found.len());
    let mut pos = Vec::with_capacity(t.len() + 16 * found.len());
    let mut next = found.iter().peekable();
    let mut k = 0;
    while k < t.len() {
        let at = lx.pos.get(k).copied().unwrap_or(0);
        let mut push = |x: Tok| {
            toks.push(x);
            pos.push(at);
        };
        match next.peek() {
            Some(&&(si, ts, te, ie)) if k == si + 1 => {
                let Tok::Ident(name) = &t[k] else { unreachable!() };
                push(Tok::Ident(format!("{}__dst", name)));
                for x in [Tok::P("<"), Tok::Ident("__Tail".into()), Tok::P(":"), Tok::P("?"), Tok::Ident("Sized".into()), Tok::P(">")] {
                    push(x);
                }
                for x in &t[k + 1..ts] {
                    push(x.clone());
                }
                push(Tok::Ident("__Tail".into()));
                for x in &t[te..=ie] {
                    push(x.clone());
                }
                for x in [Tok::Ident("type".into()), Tok::Ident(name.clone()), Tok::P("="), Tok::Ident(format!("{}__dst", name)), Tok::P("<")] {
                    push(x);
                }
                for x in &t[ts..te] {
                    push(x.clone());
                }
                push(Tok::P(">"));
                push(Tok::P(";"));
                k = ie + 1;
                next.next();
            }
            _ => {
                push(t[k].clone());
                k += 1;
            }
        }
    }
    Lexed { toks, pos }
}

// `::core::x` / `::alloc::x` / `::std::x` (absolute paths, as macro expansions write them) and `core::x` /
// `alloc::x` where no local module of that name exists name the same std items: rewritten to `std::x`
fn normalize_std_paths(lx: &Lexed) -> Lexed {
    let t = &lx.toks;
    let has_mod = |n: &str| t.windows(2).any(|w| matches!(w, [Tok::Ident(k), Tok::Ident(m)] if k == "mod" && m == n));
    let (local_core, local_alloc) = (has_mod("core"), has_mod("alloc"));
    let mut out = Lexed { toks: Vec::with_capacity(t.len()), pos: Vec::with_capacity(t.len()) };
    let mut i = 0;
    while i < t.len() {
        let prev_joins = i > 0 && matches!(&t[i - 1], Tok::Ident(_) | Tok::P(">") | Tok::P(">>") | Tok::P(")") | Tok::P("."));
        if t[i] == Tok::P("::") && !prev_joins && matches!(t.get(i + 1), Some(Tok::Ident(n)) if n == "core" || n == "alloc" || n == "std") && t.get(i + 2) == Some(&Tok::P("::")) {
            out.toks.push(Tok::Ident("std".into()));
            out.pos.push(lx.pos[i + 1]);
            i += 2;
            continue;
        }
        if let Tok::Ident(n) = &t[i] {
            let before = i > 0 && matches!(&t[i - 1], Tok::P("::") | Tok::P("."));
            if !before && t.get(i + 1) == Some(&Tok::P("::")) && ((n == "core" && !local_core) || (n == "alloc" && !local_alloc)) {
                out.toks.push(Tok::Ident("std".into()));
                out.pos.push(lx.pos[i]);
                i += 1;
                continue;
            }
        }
        out.toks.push(t[i].clone());
        out.pos.push(lx.pos[i]);
        i += 1;
    }
    // `std::option::Option::Some` / `std::result::Result::Ok` (derive output) are the prelude's Some / Ok
    let (lx, t) = (&out, &out.toks);
    let mut out = Lexed { toks: Vec::with_capacity(t.len()), pos: Vec::with_capacity(t.len()) };
    let mut i = 0;
    while i < t.len() {
        if t[i] == Tok::Ident("std".into()) {
            let seg = |k: usize| match t.get(i + 2 * k) {
                Some(Tok::Ident(n)) => n.as_str(),
                _ => "",
            };
            let colons = (0..3).all(|k| t.get(i + 2 * k + 1) == Some(&Tok::P("::")));
            if colons && ((seg(1) == "option" && seg(2) == "Option" && matches!(seg(3), "Some" | "None")) || (seg(1) == "result" && seg(2) == "Result" && matches!(seg(3), "Ok" | "Err"))) && !matches!(t.get(i + 7), Some(Tok::P("::"))) {
                out.toks.push(t[i + 6].clone());
                out.pos.push(lx.pos[i]);
                i += 7;
                continue;
            }
        }
        out.toks.push(t[i].clone());
        out.pos.push(lx.pos[i]);
        i += 1;
    }
    out
}

pub fn parse(lx: &Lexed) -> R<Program> {
    // the defaults of every generic type's parameters, before any use of a type is parsed (a crate may use
    // `List<T>` above `struct List<T, C = T>`); a prelude's own parse keeps the program's
    if lx.toks.len() > 4096 || STRUCT_DEFAULTS.with(|m| m.borrow().is_empty()) {
        scan_struct_defaults(&lx.toks);
        // does the program implement std::error::Error for its own types? then dyn Error is a real trait object
        let mentions = lx.toks.windows(3).any(|w| matches!(w, [Tok::Ident(e), Tok::P("::"), Tok::Ident(r)] if e == "error" && r == "Error"));
        let real = mentions && lx.toks.windows(2).any(|w| matches!(w, [Tok::Ident(r), Tok::Ident(f)] if r == "Error" && f == "for"));
        REAL_ERROR_TRAIT.with(|c| c.set(real));
    }
    let normalized = normalize_std_paths(lx);
    let desugared = desugar_unsized_structs(&normalized);
    let lx = &desugared;
    // pre-scan `const NAME: T = INT;` so array lengths can name them
    let mut consts = HashMap::new();
    for w in lx.toks.windows(6) {
        if let [Tok::Ident(k), Tok::Ident(n), Tok::P(":"), Tok::Ident(_), Tok::P("="), Tok::Int(v)] = w {
            if k == "const" {
                if let Ok(v) = v.trim_end_matches(char::is_alphabetic).trim_end_matches(char::is_numeric).parse::<usize>().or_else(|_| {
                    v.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse::<usize>()
                }) {
                    consts.insert(n.clone(), v);
                }
            }
        }
    }
    // every thread_local! static, wherever declared (a block's items are hoisted and parsed after its body)
    for (k, w) in lx.toks.windows(3).enumerate() {
        if matches!(&w[0], Tok::Ident(t) if t == "thread_local") && w[1] == Tok::P("!") && matches!(w[2], Tok::P("(") | Tok::P("{")) {
            let end = k + 2 + tree_len(&lx.toks, k + 2);
            for j in k + 2..end.min(lx.toks.len()).saturating_sub(1) {
                if let (Tok::Ident(st), Tok::Ident(n)) = (&lx.toks[j], &lx.toks[j + 1]) {
                    if st == "static" {
                        TL_NAMES.with(|t| t.borrow_mut().insert(n.clone()));
                    }
                }
            }
        }
    }
    let life_arity_map = scan_life_arity(&lx.toks);
    LIFE_ARITY.lock().unwrap().extend(life_arity_map.iter().map(|(k, v)| (k.clone(), *v)));
    let mut p = Parser { gen_defaults: HashMap::new(), last_gen: vec![], t: lx.toks.clone(), pos: lx.pos.clone(), _l: std::marker::PhantomData, macros: HashMap::new(), expansions: 0, i: 0, self_ty: None, self_name: None, gparams: vec![], no_struct: false, consts: std::rc::Rc::new(consts), gt: false, mod_depth: 0, aliases: Default::default(), alias_params: Default::default(), impl_n: 0, impl_params: vec![], derives: vec![], in_ret: false, cfg_off: false, local_uses: vec![], const_generics: Default::default(), fn_bound_pos: vec![], assoc_bound_pos: vec![], impl_assoc_bounds: vec![], thread_locals: Default::default(), dup_items: std::rc::Rc::new(scan_dup_items(&lx.toks)), renames: 0, macro_block: false, seen_types: Default::default(), struct_names: std::rc::Rc::new(lx.toks.windows(2).filter_map(|w| match w { [Tok::Ident(k), Tok::Ident(n)] if k == "struct" || k == "union" => Some(n.clone()), _ => None }).collect()), enum_names: std::rc::Rc::new(lx.toks.windows(2).filter_map(|w| match w { [Tok::Ident(k), Tok::Ident(n)] if k == "enum" => Some(n.clone()), _ => None }).collect()), trait_names: std::rc::Rc::new(lx.toks.windows(2).filter_map(|w| match w { [Tok::Ident(k), Tok::Ident(n)] if k == "trait" => Some(n.clone()), _ => None }).collect()), const_toks: std::rc::Rc::new(scan_consts(&lx.toks)), enum_discr: Default::default(), const_env: Default::default(), alias_src: std::rc::Rc::new(scan_aliases(&lx.toks)), mod_names: vec![], bounds: vec![], fn_bounds: HashMap::new(), extra_funcs: vec![], last_item: None, last_binds: vec![], self_box: false, self_wrap: None, var_scopes: vec![], var_seq: 0, fn_has_macro: false, in_hr: false, in_type_name: false, scope_path: vec![], life_arity: std::rc::Rc::new(life_arity_map) };
    if lx.toks.iter().any(|x| matches!(x, Tok::Ident(n) if n == "track_caller")) {
        TRACKED_NAMES.with(|t| *t.borrow_mut() = scan_tracked(&lx.toks));
    }
    let mut deferred_consts: Vec<(String, Ty, Expr)> = Vec::new();
    let mut prog = Program { funcs: vec![], structs: vec![], enums: vec![], consts: vec![], traits: vec![], impls: vec![], impl_bounds: vec![], externs: vec![], impl_targs: vec![], statics: vec![], assoc: vec![], uses: vec![], bounds: HashMap::new(), generic_consts: vec![] };
    while p.peek() != &Tok::Eof {
        p.bounds.clear();
        p.gt = false;
        p.skip_attrs()?;
        if p.peek() == &Tok::Eof {
            break;
        }
        let item_pub = p.is_kw("pub");
        p.vis();
        if std::mem::take(&mut p.cfg_off) {
            p.skip_item();
            continue;
        }
        if p.is_kw("unsafe") && matches!(p.peek_at(1), Tok::Ident(k) if k == "impl" || k == "trait") {
            p.i += 1;
        }
        if p.is_kw("auto") && matches!(p.peek_at(1), Tok::Ident(k) if k == "trait") {
            p.i += 1;
        }
        if !p.is_kw("struct") && !p.is_kw("enum") && !p.is_kw("union") {
            p.derives.clear();
        }
        if p.is_kw("union") && matches!(p.peek_at(1), Tok::Ident(_)) && matches!(p.peek_at(2), Tok::P("{") | Tok::P("<")) {
            p.t[p.i] = Tok::Ident("struct".into());
            let mut st = p.strukt()?;
            st.union = true;
            p.seen_types.insert(st.name.clone());
            prog.structs.push(st);
            continue;
        }
        if p.is_kw("unsafe") && matches!(p.peek_at(1), Tok::Ident(k) if k == "extern") && (matches!(p.peek_at(2), Tok::P("{")) || matches!(p.peek_at(3), Tok::P("{"))) {
            p.i += 1; // unsafe extern "C" { .. }
        }
        if p.std_local_key_item() {
            // rustc's expansion of thread_local! (`const KEY: ::std::thread::LocalKey<T> = { .. init_fn .. };` and
            // its `static __RUST_STD_INTERNAL_VAL..: LazyStorage<..>`): flint runs thread-locals as globals, so the
            // key is `static KEY: T = init_fn();` and std's storage statics go away
            let start = p.i;
            let is_static = p.is_kw("static");
            let name = match p.peek_at(1) { Tok::Ident(n) => n.clone(), _ => String::new() };
            // the item's end: `;` at depth 0
            let mut k = p.i;
            let mut d = 0i32;
            while k < p.t.len() {
                match &p.t[k] {
                    Tok::P("{") | Tok::P("(") | Tok::P("[") => d += 1,
                    Tok::P("}") | Tok::P(")") | Tok::P("]") => d -= 1,
                    Tok::P(";") if d == 0 => break,
                    Tok::Eof => break,
                    _ => {}
                }
                k += 1;
            }
            let end = (k + 1).min(p.t.len());
            let mut out: Vec<Tok> = Vec::new();
            if !is_static {
                // T: between `LocalKey <` and its `>`
                let lk = (start..end).find(|&j| matches!(&p.t[j], Tok::Ident(w) if w == "LocalKey")).unwrap_or(start);
                let mut j = lk + 2;
                let mut a = 1i32;
                let tstart = j;
                while j < end {
                    match &p.t[j] {
                        Tok::P("<") => a += 1,
                        Tok::P(">") => { a -= 1; if a == 0 { break; } }
                        Tok::P(">>") => { a -= 2; if a <= 0 { break; } }
                        _ => {}
                    }
                    j += 1;
                }
                let ty: Vec<Tok> = p.t[tstart..j].to_vec();
                let init = (start..end).find_map(|q| match &p.t[q] { Tok::Ident(w) if w.starts_with("__rust_std_internal_init_fn") => Some(w.clone()), _ => None });
                if let Some(init) = init {
                    out.push(Tok::Ident("static".into()));
                    out.push(Tok::Ident(name.clone()));
                    out.push(Tok::P(":"));
                    out.extend(ty);
                    out.extend([Tok::P("="), Tok::Ident(init), Tok::P("("), Tok::P(")"), Tok::P(";")]);
                    p.thread_locals.insert(name.clone());
                    TL_NAMES.with(|t| t.borrow_mut().insert(name.clone()));
                }
            }
            let at = p.pos[start];
            let n = out.len();
            p.t.splice(start..end, out);
            p.pos.splice(start..end, std::iter::repeat(at).take(n));
            continue;
        }
        if p.fn_qualifiers_then_fn() {
            let mut f = p.func(None, vec![], None)?;
            if !p.mod_names.is_empty() && !f.name.contains("::") && (p.seen_types.contains(&f.name) || p.dup_items.contains(&f.name)) {
                f.name = format!("{}::{}", p.mod_names.join("::"), f.name);
            }
            if !p.mod_names.is_empty() {
                FN_MODS.lock().unwrap().insert(f.name.clone(), p.mod_names.join("::"));
                // a private module function: out of reach of other modules' glob imports
                if !item_pub && f.name.contains("::") {
                    PRIVATE.lock().unwrap().insert(f.name.clone(), p.mod_names.join("::"));
                }
            }
            p.seen_types.insert(f.name.clone());
            prog.funcs.push(f);
        } else if p.is_kw("struct") {
            let st = p.strukt()?;
            p.seen_types.insert(st.name.clone());
            prog.structs.push(st);
        } else if p.is_kw("enum") {
            let en = p.enm()?;
            p.seen_types.insert(en.name.clone());
            prog.enums.push(en);
        } else if p.is_kw("const") || p.is_kw("static") {
            let is_static = p.is_kw("static");
            p.i += 1;
            p.eat_kw("mut");
            let n = p.ident()?;
            p.seen_types.insert(n.clone());
            p.expect(":")?;
            let t = p.ty()?;
            p.expect("=")?;
            let e = p.expr()?;
            p.expect(";")?;
            if is_static {
                prog.statics.push((n, t, e));
            } else {
                prog.consts.push((n, t, e));
            }
        } else if p.is_kw("impl") {
            p.i += 1;
            p.assoc_bound_pos.clear();
            p.fn_bound_pos.clear();
            let ig = p.generics()?;
            p.gparams = ig.clone();
            let first_start = p.i;
            // `impl PartialEq<Self> for X`: Self in the trait's arguments is the target type, parsed first
            let mut self_set = false;
            {
                let (mut k, mut d, mut for_at, mut has_self) = (p.i, 0i32, None, false);
                while k < p.t.len() {
                    match &p.t[k] {
                        Tok::P("<") => d += 1,
                        Tok::P(">") => d -= 1,
                        Tok::P(">>") => d -= 2,
                        Tok::P("{") | Tok::P(";") | Tok::Eof if d <= 0 => break,
                        Tok::Ident(w) if d <= 0 && w == "where" => break,
                        Tok::Ident(w) if d <= 0 && w == "for" && !matches!(p.t.get(k + 1), Some(Tok::P("<"))) => {
                            for_at = Some(k);
                            break;
                        }
                        Tok::Ident(w) if w == "Self" => has_self = true,
                        _ => {}
                    }
                    k += 1;
                }
                if let (Some(fa), true, None) = (for_at, has_self, &p.self_ty) {
                    let save = p.i;
                    p.i = fa + 1;
                    if let Ok(tg) = p.ty() {
                        p.self_name = Some(type_key(&tg));
                        p.self_ty = Some(tg);
                        self_set = true;
                    }
                    p.gt = false;
                    p.i = save;
                }
            }
            let first = p.ty();
            if self_set {
                p.self_ty = None;
                p.self_name = None;
            }
            let first = first?;
            let first_end = p.i;
            let first_trait = if p.is_kw("for") { Some(first.clone()) } else { None };
            let (trait_name, target, tgt_span) = if p.eat_kw("for") {
                let tn = match &first {
                    Ty::Named(n) | Ty::App(n, _) => n.rsplit("::").next().unwrap().to_string(),
                    _ => return Err(p.err("expected a trait name")),
                };
                let ts = p.i;
                let tg = p.ty()?;
                (Some(tn), tg, (ts, p.i))
            } else {
                (None, first, (first_start, first_end))
            };
            p.where_clause()?;
            p.impl_assoc_bounds = std::mem::take(&mut p.assoc_bound_pos);
            let impl_fn_bounds = std::mem::take(&mut p.fn_bound_pos);
            // `where Xs: Add<Ys, Output = Rec>` where `Rec` is not in the impl header: `Rec` is `<Xs as Add<Ys>>::Output`
            let mut impl_wmap: HashMap<String, Ty> = HashMap::new();
            let mut impl_bound_pats: Vec<(String, String, Ty)> = Vec::new();
            let header_str = format!("{:?} {:?}", target, first_trait);
            for (bn, ba, bpos) in p.impl_assoc_bounds.clone() {
                let save = p.i;
                p.i = bpos;
                let rhs = p.ty();
                p.gt = false;
                p.i = save;
                if let Ok(bt) = rhs {
                    if let Ty::Param(rec) = bt {
                        if !header_str.contains(&format!("Param({:?})", rec)) {
                            let mut k = bpos.saturating_sub(2);
                            let mut d = 0i32;
                            let mut open = None;
                            while k > 0 {
                                k -= 1;
                                match &p.t[k] {
                                    Tok::P(">") => d += 1,
                                    Tok::P(">>") => d += 2,
                                    Tok::P("<") => {
                                        if d == 0 {
                                            open = Some(k);
                                            break;
                                        }
                                        d -= 1;
                                    }
                                    Tok::P("{") | Tok::P(";") => break,
                                    _ => {}
                                }
                            }
                            let mut targs = Vec::new();
                            if let Some(op) = open {
                                let mut d2 = 0i32;
                                let mut toks = Vec::new();
                                for tk in p.t.iter().skip(op) {
                                    match tk {
                                        Tok::P("<") => d2 += 1,
                                        Tok::P(">") => d2 -= 1,
                                        Tok::P(">>") if d2 == 1 => {
                                            toks.push(Tok::P(">"));
                                            d2 = 0;
                                            break;
                                        }
                                        Tok::P(">>") => d2 -= 2,
                                        Tok::P("{") | Tok::P(";") | Tok::Eof => break,
                                        _ => {}
                                    }
                                    toks.push(tk.clone());
                                    if d2 == 0 {
                                        break;
                                    }
                                }
                                if d2 == 0 && toks.first() == Some(&Tok::P("<")) {
                                    let mut sp = p.sub_parser(&toks);
                                    if let Ok(a) = sp.type_args() {
                                        targs = a;
                                    }
                                }
                            }
                            let base = if targs.is_empty() {
                                Ty::Param(bn)
                            } else {
                                Ty::App("__tr".into(), std::iter::once(Ty::Param(bn)).chain(targs).collect())
                            };
                            impl_wmap.insert(rec, Ty::Assoc(Box::new(base), ba));
                        }
                    } else if has_param(&bt) {
                        impl_bound_pats.push((bn, ba, bt));
                    }
                }
            }
            for (pn, pos) in impl_fn_bounds {
                let save = p.i;
                p.i = pos;
                if !p.iter_bound_here() {
                    if let Ok(Ty::FnBox(_, ret, _)) = p.fn_sig_ty(true) {
                        if let Ty::Param(u) = *ret {
                            if !header_str.contains(&format!("Param({:?})", u)) {
                                impl_wmap.entry(u).or_insert_with(|| Ty::Assoc(Box::new(Ty::Param(pn)), "Output".into()));
                            }
                        }
                    }
                }
                p.gt = false;
                p.i = save;
            }
            // `impl Tr for <i32 as Int>::T`: the projection of an impl seen earlier
            let target = match &target {
                Ty::Assoc(b, an) => prog.assoc.iter().find(|a| a.0 == type_key(b) && &a.1 == an).map(|a| a.2.clone()).unwrap_or(target.clone()),
                _ => target,
            };
            let owner = type_key(&target);
            if !impl_bound_pats.is_empty() {
                IMPL_ASSOC_BOUNDS.lock().unwrap().entry(owner.clone()).or_default().extend(impl_bound_pats);
            }
            p.expect("{")?;
            prog.impls.push((trait_name.clone(), target.clone(), ig.clone()));
            // the impl's own bounds (`impl<T: Foo> Quux for T`), so a blanket impl applies only to types that meet them
            prog.impl_bounds.push(p.bounds.iter().filter(|(q, _)| ig.contains(q)).cloned().collect());
            prog.impl_targs.push(match (&first_trait, &trait_name) {
                (Some(Ty::App(_, a)), Some(tn)) => p.fill_defaults(tn, a.clone()),
                (Some(_), Some(tn)) => p.fill_defaults(tn, vec![]),
                _ => vec![],
            });
            p.self_ty = Some(target.clone());
            p.self_name = Some(owner.clone());
            let impl_scope = fmt_impl_target_path(&target, &p.t[tgt_span.0..tgt_span.1]);
            p.scope_path.push(impl_scope);
            // this impl's own associated types and where its functions start: `Self::Output` in a method's signature
            // is this impl's `type Output`, not another impl's on the same type (typenum: Add/Sub/Mul for Z0)
            let mut own_assoc: HashMap<String, Ty> = HashMap::new();
            let fstart = prog.funcs.len();
            while !p.eat("}") {
                p.skip_attrs()?;
                if p.eat("}") {
                    break;
                }
                if std::mem::take(&mut p.cfg_off) {
                    p.skip_item();
                    continue;
                }
                let item_private = !p.is_kw("pub") && trait_name.is_none() && !p.mod_names.is_empty();
                p.vis();
                if p.is_kw("type") {
                    // `type Item = T;` : recorded so Self::Item / <X as Trait>::Item resolve
                    p.i += 1;
                    let an = p.ident()?;
                    let saved_g = p.gparams.clone();
                    let mut own_g: Vec<String> = vec![];
                    if p.is("<") {
                        let own = p.generics()?;
                        own_g = own.clone();
                        p.gparams.extend(own); // a generic associated type's own parameters
                    }
                    p.where_clause()?;
                    if p.eat("=") {
                        let at = p.ty();
                        p.gparams = saved_g.clone();
                        let mut at = at?;
                        if !impl_wmap.is_empty() {
                            at = subst_params(&at, &impl_wmap);
                        }
                        // the GAT's own parameters ride along in the generics list, marked with '@'
                        let mut ig2 = ig.clone();
                        ig2.extend(own_g.iter().map(|g| format!("@{}", g)));
                        // the impl's trait arguments ride along in the target (`__tr<target, trait args..>`)
                        let ta = prog.impl_targs.last().cloned().unwrap_or_default();
                        let tgt = if ta.is_empty() { target.clone() } else { Ty::App("__tr".into(), std::iter::once(target.clone()).chain(ta).collect()) };
                        if own_g.is_empty() {
                            own_assoc.insert(an.clone(), at.clone());
                        }
                        prog.assoc.push((owner.clone(), an, at, ig2, tgt));
                    }
                    p.gparams = saved_g;
                    while !p.eat(";") {
                        p.i += 1;
                    }
                    continue;
                }
                if p.is_kw("const") && matches!(p.peek_at(1), Tok::Ident(_)) && matches!(p.peek_at(2), Tok::P(":")) {
                    p.i += 1;
                    let n = p.ident()?;
                    p.expect(":")?;
                    let t = p.ty()?;
                    p.expect("=")?;
                    let e = p.expr()?;
                    p.expect(";")?;
                    if !ig.is_empty() {
                        // depends on the impl's generics: evaluated where it is used
                        prog.generic_consts.push((format!("{}::{}", owner, n), ig.clone(), target.clone()));
                        if let Some(tn) = &trait_name {
                            prog.generic_consts.push((format!("{}::{}::{}", owner, tn, n), ig.clone(), target.clone()));
                        }
                    }
                    if let Some(tn) = &trait_name {
                        // a trait impl's const: `<T as Tr>::N` names it; `T::N` only if no inherent const does
                        prog.consts.push((format!("{}::{}::{}", owner, tn, n), t.clone(), e.clone()));
                        deferred_consts.push((format!("{}::{}", owner, n), t, e));
                    } else {
                        prog.consts.push((format!("{}::{}", owner, n), t, e));
                    }
                    continue;
                }
                if p.eat(";") {
                    continue;
                }
                if matches!(p.peek(), Tok::Ident(n) if p.macros.contains_key(n)) && p.peek_at(1) == &Tok::P("!") {
                    // a macro invocation producing impl items
                    p.expand_at(false)?;
                    continue;
                }
                p.self_box = false;
                p.self_wrap = None;
                let mut f = p.func(Some(owner.clone()), ig.clone(), Some(target.clone()))?;
                if !impl_wmap.is_empty() {
                    f.ret = subst_params(&f.ret, &impl_wmap);
                    for (_, pt) in &mut f.params {
                        *pt = subst_params(pt, &impl_wmap);
                    }
                    f.assoc_bounds.retain(|(_, _, t)| !matches!(t, Ty::Param(n) if impl_wmap.contains_key(n)));
                }
                f.trait_name = trait_name.clone();
                if trait_name.is_some() {
                    f.trait_args = prog.impl_targs.last().cloned().unwrap_or_default();
                }
                if let Some(w) = p.self_wrap.take() {
                    // `self: &Box<Rc<Self>>`: a method of Box<Rc<Target>>
                    let base = f.name.rsplit("::").next().unwrap().to_string();
                    f.name = format!("{}::{}", type_key(&w), base);
                    f.self_ty = Some(w);
                }
                if std::mem::take(&mut p.self_box) {
                    // `self: Box<Self>`: a method of Box<Target>
                    let base = f.name.rsplit("::").next().unwrap().to_string();
                    f.name = format!("Box_{}::{}", owner, base);
                    f.self_ty = Some(Ty::Boxed(Box::new(target.clone())));
                }
                if !p.mod_names.is_empty() {
                    FN_MODS.lock().unwrap().insert(f.name.clone(), p.mod_names.join("::"));
                    if item_private {
                        PRIVATE.lock().unwrap().insert(f.name.clone(), p.mod_names.join("::"));
                    }
                }
                let fb = p.fn_bounds.remove(&f.name);
                if trait_name.as_deref() == Some("Debug") && f.name.ends_with("::fmt") {
                    f.name.push_str("_dbg"); // Display and Debug both define fmt
                }
                if trait_name.as_deref() == Some("From") && f.name.ends_with("::from") {
                    // a type can implement From for many sources: from__<source>
                    let src = f.params.first().map(|p| format!("{:?}", p.1)).unwrap_or_default();
                    let tag: String = src.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
                    f.name = format!("{}__{}", f.name, tag);
                }
                if let Some(fb) = fb {
                    p.fn_bounds.insert(f.name.clone(), fb);
                }
                prog.funcs.push(f);
            }
            if trait_name.is_some() && !own_assoc.is_empty() {
                for f in &mut prog.funcs[fstart..] {
                    f.ret = own_assoc_subst(&f.ret, &target, &own_assoc);
                    for (_, pt) in &mut f.params {
                        *pt = own_assoc_subst(pt, &target, &own_assoc);
                    }
                }
            }
            p.scope_path.pop();
            p.impl_assoc_bounds.clear();
            p.self_ty = None;
            p.self_name = None;
            p.gparams.clear();
        } else if p.is_kw("trait") {
            p.i += 1;
            let name = p.ident()?;
            let tgen = p.generics()?;
            if p.last_gen.iter().any(|g| g.1.is_some()) {
                p.gen_defaults.insert(name.clone(), p.last_gen.clone());
            }
            let mut supers = Vec::new();
            let mut super_args: Vec<(String, Vec<Ty>)> = Vec::new();
            if p.eat(":") {
                let mut depth = 0i32;
                while !p.is("{") && !p.is_kw("where") {
                    match p.peek().clone() {
                        Tok::P("<") | Tok::P("(") => depth += 1,
                        Tok::P(">") | Tok::P(")") => depth -= 1,
                        Tok::P(">>") => depth -= 2,
                        Tok::Ident(n) if depth == 0 && !matches!(p.peek_at(1), Tok::P("::")) && !matches!(p.t.get(p.i.wrapping_sub(1)), Some(Tok::P("?"))) && n != "for" && n != "dyn" => {
                            // the supertrait's own type arguments, when it has any
                            let mut sargs = Vec::new();
                            if matches!(p.peek_at(1), Tok::P("<")) {
                                let (save, saved_g) = (p.i, p.gparams.clone());
                                p.gparams = std::iter::once("Self".to_string()).chain(tgen.iter().cloned()).collect();
                                p.i += 1;
                                if let Ok(a) = p.type_args() {
                                    sargs = a;
                                }
                                p.gt = false;
                                p.i = save;
                                p.gparams = saved_g;
                            }
                            super_args.push((n.clone(), sargs));
                            supers.push(n)
                        }
                        _ => {}
                    }
                    p.i += 1;
                }
            }
            if super_args.iter().any(|(_, a)| !a.is_empty()) {
                SUPER_ARGS.lock().unwrap().insert(name.clone(), super_args);
            }
            p.where_clause()?;
            p.expect("{")?;
            p.self_ty = Some(Ty::Param("Self".into()));
            p.self_name = Some("Self".into());
            p.gparams = vec!["Self".into()];
            p.gparams.extend(tgen.iter().cloned());
            let mut tr = Trait { const_defaults: vec![], name: name.clone(), generics: tgen.clone(), required: vec![], defaults: vec![], sigs: vec![], supers };
            while !p.eat("}") {
                p.skip_attrs()?;
                if p.eat("}") {
                    break;
                }
                if std::mem::take(&mut p.cfg_off) {
                    p.skip_item();
                    continue;
                }
                if p.is_kw("type") {
                    while !p.eat(";") {
                        p.i += 1;
                    }
                    continue;
                }
                if p.is_kw("const") && !matches!(p.peek_at(1), Tok::Ident(k) if k == "fn") {
                    // `const N: T;` / `const N: T = default;` in a trait
                    p.i += 1;
                    let cn = p.ident()?;
                    p.expect(":")?;
                    let ct = p.ty()?;
                    if p.eat("=") {
                        let e = p.expr()?;
                        tr.const_defaults.push((cn, ct, e));
                    }
                    p.expect(";")?;
                    continue;
                }
                let mut outer = vec!["Self".to_string()];
                outer.extend(tgen.iter().cloned());
                if p.eat(";") {
                    continue;
                }
                if matches!(p.peek(), Tok::Ident(n) if p.macros.contains_key(n)) && p.peek_at(1) == &Tok::P("!") {
                    p.expand_at(false)?;
                    continue;
                }
                p.self_box = false;
                let (f, has_body) = p.func_sig_or_def(Some("Self".into()), outer, Some(Ty::Param("Self".into())))?;
                if std::mem::take(&mut p.self_box) {
                    BOX_SELF.lock().unwrap().insert(f.name.clone());
                }
                tr.sigs.push(f.clone());
                if has_body {
                    tr.defaults.push(f);
                } else {
                    tr.required.push(f.name.rsplit("::").next().unwrap().to_string());
                }
            }
            p.self_ty = None;
            p.self_name = None;
            p.gparams.clear();
            prog.traits.push(tr);
        } else if p.is_kw("extern") && matches!(p.peek_at(1), Tok::Ident(k) if k == "crate") {
            // `extern crate name [as alias];`: std/core/alloc are built in; another crate's alias is a `use`
            p.i += 2;
            let n = p.ident()?;
            let alias = if p.eat_kw("as") { p.ident()? } else { n.clone() };
            p.expect(";")?;
            if alias != n && alias != "_" {
                prog.uses.push((alias, n));
            }
        } else if p.is_kw("use") {
            p.i += 1;
            let mut out = Vec::new();
            p.use_tree(String::new(), &mut out);
            p.eat(";");
            for (local, full) in &out {
                if matches!(full.trim_start_matches("std::").trim_start_matches("core::").trim_start_matches("alloc::"), "option::IntoIter" | "vec::IntoIter" | "array::IntoIter") {
                    std::rc::Rc::make_mut(&mut p.aliases).insert(local.clone(), Ty::App("FlIter".into(), vec![Ty::Param("__T".into())]));
                    std::rc::Rc::make_mut(&mut p.alias_params).insert(local.clone(), vec!["__T".into()]);
                }
            }
            prog.uses.extend(out);
        } else if p.is_kw("mod") && matches!(p.peek_at(2), Tok::P("{")) {
            p.i += 3; // mod NAME {  ... the closing brace is skipped below
            p.mod_depth += 1;
            if let Tok::Ident(m) = p.t[p.i - 2].clone() {
                p.mod_names.push(m);
                p.qualify_mod_fns(p.i - 1);
            }
        } else if p.mod_depth > 0 && p.is("}") {
            p.i += 1;
            p.mod_depth -= 1;
            p.mod_names.pop();
        } else if p.is_kw("type") {
            // type alias: `type Grid = Vec<Vec<u8>>;`
            p.i += 1;
            let n = p.ident()?;
            let ap = p.generics()?;
            note_alias_defaults(&n, &p.last_gen);
            p.gparams = ap.clone();
            p.where_clause()?;
            p.expect("=")?;
            let t = p.ty()?;
            p.gparams.clear();
            p.expect(";")?;
            std::rc::Rc::make_mut(&mut p.aliases).insert(n.clone(), t);
            std::rc::Rc::make_mut(&mut p.alias_params).insert(n, ap);
        } else if p.eat(";") {
        } else if p.is_kw("extern") && ((matches!(p.peek_at(1), Tok::Str(_)) && matches!(p.peek_at(2), Tok::P("{"))) || matches!(p.peek_at(1), Tok::P("{"))) {
            // `extern "C" { .. }`, or `extern { .. }` (the ABI defaults to C)
            p.i += if matches!(p.peek_at(1), Tok::P("{")) { 2 } else { 3 };
            while !p.eat("}") {
                p.skip_attrs()?;
                if p.eat("}") {
                    break;
                }
                if std::mem::take(&mut p.cfg_off) {
                    p.skip_item();
                    continue;
                }
                p.vis();
                if p.is_kw("static") || p.is_kw("type") || (p.is_kw("safe") && matches!(p.peek_at(1), Tok::Ident(k) if k == "static")) || (p.is_kw("unsafe") && matches!(p.peek_at(1), Tok::Ident(k) if k == "static")) {
                    // foreign statics / types are not modelled (`static V: [c_char; 0usize];`: brackets skipped whole)
                    while !p.eat(";") && p.peek() != &Tok::Eof {
                        if p.is("[") || p.is("(") || p.is("{") {
                            p.i += tree_len(&p.t, p.i);
                        } else {
                            p.i += 1;
                        }
                    }
                    continue;
                }
                let (mut f, _) = p.func_sig_or_def(None, vec![], None)?;
                f.trait_name = Some("extern".into());
                prog.externs.push(f);
            }
        } else if p.is_kw("cfg_select") && matches!(p.peek_at(1), Tok::P("!")) && !p.macros.contains_key("cfg_select") {
            p.cfg_select_at(false)?;
        } else if p.is_kw("include") && matches!(p.peek_at(1), Tok::P("!")) && !p.macros.contains_key("include") {
            p.include_at(false)?;
        } else if p.is_kw("thread_local") && matches!(p.peek_at(1), Tok::P("!")) && !p.macros.contains_key("thread_local") {
            // thread_local! { static NAME: T = init; .. }: plain statics (flint programs run their
            // thread-locals as globals); `NAME.with(f)` becomes `f(&NAME)`
            let start = p.i;
            p.i += 2;
            let body = p.group()?;
            let end = p.i;
            let mut out = Vec::new();
            let mut k = 0;
            while k < body.len() {
                if body[k] == Tok::Ident("static".into()) {
                    if let Some(Tok::Ident(n)) = body.get(k + 1) {
                        p.thread_locals.insert(n.clone());
                        // (a block's thread_local! is parsed by a parser of its own: remembered for the enclosing one)
                        TL_NAMES.with(|t| t.borrow_mut().insert(n.clone()));
                    }
                }
                if body[k] == Tok::P("=") && body.get(k + 1) == Some(&Tok::Ident("const".into())) && body.get(k + 2) == Some(&Tok::P("{")) {
                    out.push(Tok::P("="));
                    k += 2; // `= const { e }` is `= { e }`
                    continue;
                }
                out.push(body[k].clone());
                k += 1;
            }
            if out.last() != Some(&Tok::P(";")) {
                out.push(Tok::P(";"));
            }
            let at = p.pos[start];
            let n = out.len();
            p.t.splice(start..end, out);
            p.pos.splice(start..end, std::iter::repeat(at).take(n));
            p.i = start;
        } else if p.is_kw("macro_rules") && matches!(p.peek_at(1), Tok::P("!")) {
            p.macro_def()?;
        } else if matches!(p.peek(), Tok::Ident(n) if p.macros.contains_key(n)) && matches!(p.peek_at(1), Tok::P("!")) {
            // an item-position invocation: splice the expansion in place
            p.expand_at(false)?;
            p.eat(";");
        } else if p.is_kw("mod") || p.is_kw("macro_rules") {
            return Err(p.err(&format!("`{:?}` items are not supported yet", p.peek())));
        } else {
            return Err(p.err("expected an item (fn, struct, enum, impl, const)"));
        }
    }
    for c in deferred_consts {
        if !prog.consts.iter().any(|x| x.0 == c.0) {
            prog.consts.push(c);
        }
    }
    prog.uses.extend(std::mem::take(&mut p.local_uses));
    prog.bounds = std::mem::take(&mut p.fn_bounds);
    prog.funcs.extend(std::mem::take(&mut p.extra_funcs));
    // extern declarations whose definition is provided locally (e.g. `#[no_mangle] fn` in a module):
    // bind the extern name to a forwarding shim (preserving #[track_caller] declaration site for fn-ptr calls)
    let mut keep_externs = Vec::new();
    for mut ef in std::mem::take(&mut prog.externs) {
        let local_target = prog.funcs.iter().find(|f| f.name != ef.name && f.name.rsplit("::").next() == Some(ef.name.as_str())).map(|f| f.name.clone());
        if let Some(target) = local_target {
            if !prog.funcs.iter().any(|f| f.name == ef.name) {
                let mut params = Vec::new();
                let mut call_args = Vec::new();
                for (k, (_, pt)) in ef.params.iter().enumerate() {
                    let pn = format!("__ep{}", k);
                    params.push((Pat::Bind(pn.clone()), pt.clone()));
                    call_args.push(Expr::Var(pn));
                }
                let call = Expr::Call(target, vec![], call_args);
                let mut stmts = Vec::new();
                let tail = if let Some(Stmt::Expr(decl_loc)) = ef.body.stmts.first().cloned() {
                    stmts.push(Stmt::Let(Pat::Bind("__caller_loc".into()), None, Some(Expr::Macro("__caller".into(), vec![decl_loc]))));
                    Expr::Macro("__track".into(), vec![call, Expr::Var("__caller_loc".into())])
                } else {
                    call
                };
                ef.params = params;
                ef.trait_name = None;
                ef.body = Block { stmts, tail: Some(Box::new(tail)) };
                prog.funcs.push(ef);
                continue;
            }
        }
        keep_externs.push(ef);
    }
    prog.externs = keep_externs;
    if !prog.funcs.iter().any(|f| f.name == "main") {
        // `use path::to::f as main;`
        if let Some((_, full)) = prog.uses.iter().find(|(l, _)| l == "main").cloned() {
            let extra = parse(&lex(&format!("fn main() {{ {}(); }}", full))?)?;
            prog.funcs.extend(extra.funcs);
        }
    }
    Ok(prog)
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &Tok {
        &self.t[self.i]
    }
    fn peek_at(&self, k: usize) -> &Tok {
        &self.t[(self.i + k).min(self.t.len() - 1)]
    }
    fn err(&self, m: &str) -> String {
        if std::env::var_os("FLINT_PARSE_DEBUG").is_some() {
            let a = self.i.saturating_sub(12);
            eprintln!("parse error context: {:?} >>> {:?} <<< {:?} | gparams {:?}", &self.t[a..self.i], self.peek(), &self.t[self.i + 1..(self.i + 6).min(self.t.len())], self.gparams);
        }
        format!("{} at byte {} (found {:?})", m, self.pos[self.i], self.peek())
    }
    fn is(&self, p: &str) -> bool {
        matches!(self.peek(), Tok::P(x) if *x == p || (p == "<" && *x == "<<"))
    }
    // replace the current token by two (`<<` -> `<` `<`, `>>=` -> `>` `>=`)
    // skip a balanced `<..>` group starting at the current `<`
    fn skip_angles(&mut self) {
        let mut d = 0i32;
        loop {
            // `use<T, C>>`: the second `>` closes an enclosing list
            if d == 1 && matches!(self.peek(), Tok::P(">>")) {
                self.split_tok(">", ">");
            }
            match self.peek() {
                Tok::P("<") => d += 1,
                Tok::P("<<") => d += 2,
                Tok::P(">") => d -= 1,
                Tok::P(">>") => d -= 2,
                Tok::Eof => return,
                _ => {}
            }
            self.i += 1;
            if d <= 0 {
                return;
            }
        }
    }
    // `Trait + 'a` / `Trait + Send` up to the argument's end: a `+` at depth 0 before `,` or `>`
    fn bare_trait_sum_ahead(&self) -> bool {
        let mut k = self.i;
        let mut d = 0i32;
        while k < self.t.len() {
            match &self.t[k] {
                Tok::P("<") | Tok::P("(") => d += 1,
                Tok::P(")") => d -= 1,
                Tok::P(">") | Tok::P(">>") if d == 0 => return false,
                Tok::P(">") => d -= 1,
                Tok::P(">>") => d -= 2,
                Tok::P(",") if d == 0 => return false,
                Tok::P("+") if d == 0 => return true,
                Tok::P(";") | Tok::P("{") | Tok::Eof => return false,
                _ => {}
            }
            k += 1;
        }
        false
    }
    // `const K: ::std::thread::LocalKey<..>` or `static __RUST_STD_INTERNAL_VAL..: ::std::thread::local_impl::..`
    fn std_local_key_item(&self) -> bool {
        if !(self.is_kw("const") || self.is_kw("static")) || !matches!(self.peek_at(1), Tok::Ident(_)) || !matches!(self.peek_at(2), Tok::P(":")) {
            return false;
        }
        let mut k = self.i + 3;
        if matches!(self.t.get(k), Some(Tok::P("::"))) {
            k += 1;
        }
        let seg = |j: usize| match self.t.get(j) { Some(Tok::Ident(w)) => w.as_str(), _ => "" };
        if seg(k) != "std" || !matches!(self.t.get(k + 1), Some(Tok::P("::"))) || seg(k + 2) != "thread" || !matches!(self.t.get(k + 3), Some(Tok::P("::"))) {
            return false;
        }
        if self.is_kw("const") { seg(k + 4) == "LocalKey" } else { seg(k + 4) == "local_impl" }
    }
    fn split_tok(&mut self, a: &'static str, b: &'static str) {
        self.t[self.i] = Tok::P(a);
        self.t.insert(self.i + 1, Tok::P(b));
        let p = self.pos[self.i];
        self.pos.insert(self.i + 1, p);
    }
    fn eat(&mut self, p: &str) -> bool {
        if p == "<" && matches!(self.peek(), Tok::P("<<")) {
            // a qualified path right after a generic list: Vec<<T as Tr>::A>
            self.t[self.i] = Tok::P("<");
            return true;
        }
        if self.is(p) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, p: &str) -> R<()> {
        if self.eat(p) {
            Ok(())
        } else {
            Err(self.err(&format!("expected '{}'", p)))
        }
    }
    fn is_kw(&self, k: &str) -> bool {
        matches!(self.peek(), Tok::Ident(x) if x == k)
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        if self.is_kw(k) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    // `const unsafe extern "C" fn` ...: qualifiers followed by `fn`
    fn fn_qualifiers_then_fn(&self) -> bool {
        let mut k = 0;
        loop {
            match self.peek_at(k) {
                Tok::Ident(q) if q == "fn" => return true,
                Tok::Ident(q) if q == "const" || q == "async" || q == "unsafe" || q == "safe" => k += 1,
                Tok::Ident(q) if q == "extern" => {
                    k += 1;
                    if let Tok::Str(_) = self.peek_at(k) {
                        k += 1;
                    }
                }
                _ => return false,
            }
        }
    }
    fn vis(&mut self) {
        if self.is_kw("pub") && self.peek_at(1) == &Tok::P("(") && !matches!(self.peek_at(2), Tok::Ident(k) if k == "crate" || k == "self" || k == "super" || k == "in") {
            self.i += 1; // `pub ()` in a tuple struct is a public unit field
            return;
        }
        if self.eat_kw("pub") && self.is("(") {
            // pub(crate)
            while !self.eat(")") {
                self.i += 1;
            }
        }
    }
    fn ident(&mut self) -> R<String> {
        match self.peek().clone() {
            Tok::Ident(s) => {
                self.i += 1;
                Ok(s)
            }
            _ => Err(self.err("expected identifier")),
        }
    }
    fn skip_attrs(&mut self) -> R<()> {
        while self.is("#") {
            self.i += 1;
            self.eat("!");
            self.expect("[")?;
            if self.is_kw("track_caller") && matches!(self.peek_at(1), Tok::P("]")) {
                TRACK_NEXT.with(|c| c.set(true));
            }
            if (self.is_kw("naked") && matches!(self.peek_at(1), Tok::P("]"))) || (self.is_kw("unsafe") && matches!(self.peek_at(1), Tok::P("(")) && matches!(self.peek_at(2), Tok::Ident(k) if k == "naked")) {
                NAKED_NEXT.with(|c| c.set(true));
            }
            if self.is_kw("target_feature") && matches!(self.peek_at(1), Tok::P("(")) {
                if let (Tok::Ident(k), Tok::P("="), Tok::Str(f)) = (self.peek_at(2).clone(), self.peek_at(3).clone(), self.peek_at(4).clone()) {
                    if k == "enable" {
                        TF_NEXT.with(|c| {
                            let mut c = c.borrow_mut();
                            *c = Some(match c.take() {
                                Some(o) => format!("{},{}", o, f),
                                None => f,
                            });
                        });
                    }
                }
            }
            if self.is_kw("cfg") && matches!(self.peek_at(1), Tok::P("(")) {
                let start = self.i + 2;
                let mut depth = 1;
                let mut k = start;
                while depth > 0 && k < self.t.len() {
                    match &self.t[k] {
                        Tok::P("(") => depth += 1,
                        Tok::P(")") => depth -= 1,
                        _ => {}
                    }
                    k += 1;
                }
                let toks = self.t[start..k - 1].to_vec();
                if !cfg_true(&toks) {
                    self.cfg_off = true;
                }
            }
            if self.is_kw("repr") && matches!(self.peek_at(1), Tok::P("(")) {
                let mut k = self.i + 2;
                while k < self.t.len() && self.t[k] != Tok::P(")") {
                    if let Tok::Ident(d) = &self.t[k] {
                        let mut r = d.trim_start_matches("r#").to_string();
                        if let (Some(Tok::P("(")), Some(Tok::Int(n))) = (self.t.get(k + 1), self.t.get(k + 2)) {
                            r = format!("{}({})", r, n);
                            k += 3;
                        }
                        self.derives.push(format!("repr:{}", r));
                    }
                    k += 1;
                }
            }
            if self.is_kw("derive") {
                let mut k = self.i;
                while k < self.t.len() && self.t[k] != Tok::P("]") {
                    if let Tok::Ident(d) = &self.t[k] {
                        self.derives.push(d.clone());
                    }
                    k += 1;
                }
            }
            let mut depth = 1;
            while depth > 0 {
                match self.peek() {
                    Tok::P("[") => depth += 1,
                    Tok::P("]") => depth -= 1,
                    Tok::Eof => return Err(self.err("unclosed attribute")),
                    _ => {}
                }
                self.i += 1;
            }
        }
        Ok(())
    }

    // at `Iterator<Item = ..>` (or a sibling iterator trait with an Item binding)?
    fn iter_bound_here(&self) -> bool {
        matches!(self.peek(), Tok::Ident(k) if matches!(k.as_str(), "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator" | "IntoIterator"))
            && matches!(self.peek_at(1), Tok::P("<"))
            && matches!(self.peek_at(2), Tok::Ident(k) if k == "Item")
            && matches!(self.peek_at(3), Tok::P("="))
    }

    // `Foo<A>` for `struct Foo<T, U = T>`: append the defaults of the missing arguments
    fn fill_defaults(&self, name: &str, mut a: Vec<Ty>) -> Vec<Ty> {
        // a type used before its definition (`List<Local>` above `struct List<T, C = T>`): its defaults from the
        // token pre-scan
        let scanned;
        let gs = match self.gen_defaults.get(name) {
            Some(gs) => gs,
            None => {
                let Some((ps, ds)) = STRUCT_DEFAULTS.with(|m| m.borrow().get(name).cloned()) else { return a };
                let mut v = Vec::new();
                for (pn, d) in ps.iter().zip(ds.iter()) {
                    let t = d.as_ref().and_then(|toks| {
                        let mut sp = self.sub_parser(toks);
                        sp.gparams = ps.clone();
                        sp.ty().ok()
                    });
                    v.push((pn.clone(), t));
                }
                scanned = v;
                &scanned
            }
        };
        if a.len() >= gs.len() {
            return a;
        }
        for k in a.len()..gs.len() {
            let Some(d) = &gs[k].1 else { return a };
            let m: HashMap<String, Ty> = gs.iter().map(|g| g.0.clone()).zip(a.iter().cloned()).collect();
            a.push(crate::emit::subst(d, &m));
        }
        a
    }

    fn type_args(&mut self) -> R<Vec<Ty>> {
        self.expect("<")?;
        let mut v = Vec::new();
        if self.eat(">") {
            return Ok(v);
        }
        if self.is(">>") {
            // `Header<>>`: an empty argument list whose `>` the lexer joined with the next one
            self.t[self.i] = Tok::P(">");
            return Ok(v);
        }
        loop {
            let pushed = self.is("{") && !{
                // a const argument block: evaluate it when it is a constant expression (parsed from a copy of
                // its tokens: parsing the stream itself could run past the `}` into an item body and move items)
                let at = self.i;
                let mut j = at + 1;
                let mut depth = 1;
                while j < self.t.len() && depth > 0 {
                    match &self.t[j] {
                        Tok::P("{") => depth += 1,
                        Tok::P("}") => depth -= 1,
                        Tok::Eof => break,
                        _ => {}
                    }
                    j += 1;
                }
                let closes = matches!(self.t.get(j), Some(Tok::P(",") | Tok::P(">") | Tok::P(">>")));
                let r = if closes && depth == 0 {
                    let toks = self.t[at..j].to_vec();
                    let mut sp = self.sub_parser(&toks);
                    let e = sp.expr().ok().filter(|_| sp.peek() == &Tok::Eof);
                    // macros the block defines stay defined
                    for (k, v) in std::mem::take(&mut sp.macros) {
                        self.macros.entry(k).or_insert(v);
                    }
                    e.and_then(|e| self.const_eval(&e))
                } else {
                    None
                };
                match r {
                    Some(n) => {
                        v.push(Ty::Named(format!("#{}", n)));
                        self.i = j;
                        false
                    }
                    None if closes && depth == 0 && j >= at + 3 && self.t[at + 1..j - 1].iter().all(|t| matches!(t, Tok::Ident(_) | Tok::P("::"))) && !self.t[at + 1..j - 1].iter().any(|t| matches!(t, Tok::Ident(n) if self.gparams.contains(n))) => {
                        // a named constant flint cannot evaluate (`{ STRUCT_VARIANT_ID }`): kept as an opaque
                        // constant named by its tokens, equal only to the same spelling
                        let text: String = self.t[at + 1..j - 1].iter().map(|t| format!("{:?}", t)).collect::<Vec<_>>().join(" ");
                        v.push(Ty::Named(format!("#{{{}}}", text.chars().filter(|c| c.is_alphanumeric() || *c == '_').collect::<String>())));
                        self.i = j;
                        false
                    }
                    None => {
                        self.i = at;
                        true
                    }
                }
            };
            if pushed {
            } else if let Tok::Lifetime(_) = self.peek() {
                self.i += 1;
            } else if let Some(k) = self.named_const_arg() {
                // a named constant as a const-generic argument (`f::<FOUR>()`)
                self.i += 1;
                v.push(Ty::Named(format!("#{}", k)));
            } else if self.eat_kw("_") {
                v.push(Ty::Var(u32::MAX)); // "infer this"
            } else if let Tok::Int(k) = self.peek().clone() {
                // a const-generic argument
                self.i += 1;
                let d: String = k.chars().take_while(|c| c.is_ascii_digit()).collect();
                v.push(Ty::Named(format!("#{}", d)));
            } else if self.is("-") && matches!(self.peek_at(1), Tok::Int(_)) {
                // a negative const-generic argument: `OptionRangedI8<-23, 23>`
                let Tok::Int(k) = self.peek_at(1).clone() else { unreachable!() };
                self.i += 2;
                let d: String = k.chars().take_while(|c| c.is_ascii_digit()).collect();
                v.push(Ty::Named(format!("#-{}", d)));
            } else if self.is("{") && matches!(self.peek_at(1), Tok::Ident(n) if self.gparams.contains(n)) && matches!(self.peek_at(2), Tok::P("}")) {
                // `{N}`: a const generic parameter
                if let Tok::Ident(n) = self.peek_at(1).clone() {
                    v.push(Ty::Param(n));
                }
                self.i += 3;
            } else if self.is("{") && {
                // `{ const expr }`: evaluated now
                let st = self.i;
                let mut j = st + 1;
                let mut depth = 1;
                while j < self.t.len() && depth > 0 {
                    match &self.t[j] {
                        Tok::P("{") => depth += 1,
                        Tok::P("}") => depth -= 1,
                        Tok::Eof => break,
                        _ => {}
                    }
                    j += 1;
                }
                let toks = self.t[st + 1..j.saturating_sub(1)].to_vec();
                let mut sp = self.sub_parser(&toks);
                match sp.expr().ok().and_then(|e| if sp.peek() == &Tok::Eof { self.const_eval(&e) } else { None }) {
                    Some(k) if k >= 0 => {
                        v.push(Ty::Named(format!("#{}", k)));
                        self.i = j;
                        true
                    }
                    _ => false,
                }
            } {
            } else if self.is("{") {
                self.i += 1;
                let mut depth = 1;
                let mut lit = None;
                while depth > 0 {
                    match self.peek().clone() {
                        Tok::P("{") => depth += 1,
                        Tok::P("}") => depth -= 1,
                        Tok::Int(k) if lit.is_none() => lit = Some(k.chars().take_while(|c| c.is_ascii_digit()).collect::<String>()),
                        Tok::Eof => break,
                        _ => {}
                    }
                    self.i += 1;
                }
                v.push(Ty::Named(format!("#{}", lit.unwrap_or_else(|| "0".into()))));
            } else if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::P("=")) && !matches!(self.peek_at(2), Tok::P("=")) {
                // an associated-type binding: Iterator<Item = u32> (constraints only; dropped)
                let is_item = matches!(self.peek(), Tok::Ident(k) if k == "Item");
                let bn = match self.peek() { Tok::Ident(k) => k.clone(), _ => String::new() };
                self.i += 2;
                let t = self.ty()?;
                self.last_binds.push((bn, t.clone()));
                if is_item {
                    self.last_item = Some(t);
                }
            } else if matches!(self.peek(), Tok::Ident(k) if (self.trait_names.contains(k) || matches!(k.as_str(), "Any" | "Error" | "Debug" | "Display")) && !self.gparams.contains(k)) && self.bare_trait_sum_ahead() {
                // 2015 edition: `Box<Any + 'static>`, a bare trait object as an argument
                v.push(self.dyn_trait()?);
            } else {
                v.push(self.ty()?);
            }
            if self.gt {
                self.gt = false;
                break;
            }
            if self.eat(",") {
                if self.eat(">") {
                    break;
                }
                if self.is(">>") {
                    self.i += 1;
                    self.gt = true;
                    break;
                }
                continue;
            }
            if self.is(">>") {
                // `>>` closes this list and the enclosing one
                self.i += 1;
                self.gt = true;
                break;
            }
            if self.is(">>=") {
                self.split_tok(">", ">=");
            } else if self.is(">=") {
                self.split_tok(">", "=");
            }
            self.expect(">")?;
            break;
        }
        Ok(v)
    }

    pub fn ty(&mut self) -> R<Ty> {
        // a type nested this deep is a parser loop (a branch that re-enters ty() without consuming a token): an
        // error at the spot instead of a stack overflow
        let d = TY_DEPTH.with(|c| { c.set(c.get() + 1); c.get() });
        let r = if d > 2000 { Err(self.err("type nested too deeply (parser loop)")) } else { self.ty_inner() };
        TY_DEPTH.with(|c| c.set(c.get() - 1));
        r
    }

    fn ty_inner(&mut self) -> R<Ty> {
        if self.is_kw("_") {
            self.i += 1;
            return Ok(Ty::Var(u32::MAX)); // `_`: infer this
        }
        if self.eat("&") || { if self.is("&&") { self.i += 1; true } else { false } } {
            let double = matches!(self.t[self.i - 1], Tok::P("&&"));
            if let Tok::Lifetime(_) = self.peek() {
                self.i += 1;
            }
            let m = self.eat_kw("mut");
            let inner = if self.is("[") {
                match self.ty()? {
                    Ty::Slice(t) => Ty::Ref(Box::new(Ty::Slice(t)), m),
                    a => Ty::Ref(Box::new(a), m),
                }
            } else if self.is_kw("str") || ((self.is_kw("Path") || self.is_kw("OsStr")) && !self.struct_names.contains("Path") && !self.struct_names.contains("OsStr")) || (self.is_kw("CStr") && !self.struct_names.contains("CStr")) {
                // &Path / &OsStr are string slices here
                self.i += 1;
                Ty::Str
            } else if self.is_kw("dyn") {
                self.i += 1;
                match self.dyn_trait()? {
                    t @ Ty::FnBox(..) => t,
                    t => Ty::Ref(Box::new(t), m),
                }
            } else {
                // `&(dyn Fn(..) + Sync)`: a parenthesised dyn Fn is the same closure object as `&dyn Fn(..)`
                // (only the parenthesised form: `&&dyn Fn(..)` stays a reference to the closure object)
                let paren = self.is("(");
                match self.ty()? {
                    t @ Ty::FnBox(..) if paren => t,
                    t => Ty::Ref(Box::new(t), m),
                }
            };
            return Ok(if double { Ty::Ref(Box::new(inner), false) } else { inner });
        }
        if self.eat("<") {
            let base = self.ty()?;
            let mut tr_args: Vec<Ty> = vec![];
            if self.eat_kw("as") {
                // `<B as Tr<A..>>::N`: the trait's arguments can decide N (`impl<X> Tr<X> for B { type N = X; }`)
                if let Ok(Ty::App(_, a)) = self.ty() {
                    tr_args = a;
                }
            }
            if self.gt {
                self.gt = false;
            } else {
                self.expect(">")?;
            }
            self.expect("::")?;
            let mut an = self.ident()?;
            let mut base = base;
            if !tr_args.is_empty() {
                base = Ty::App("__tr".into(), std::iter::once(base).chain(tr_args).collect());
            }
            if self.is("<") {
                let a = self.type_args()?;
                if !a.is_empty() {
                    base = Ty::App("__gat".into(), std::iter::once(base).chain(a).collect());
                }
            }
            while self.is("::") && matches!(self.peek_at(1), Tok::Ident(_)) {
                self.i += 1;
                base = Ty::Assoc(Box::new(base), an);
                an = self.ident()?;
            }
            return Ok(Ty::Assoc(Box::new(base), an));
        }
        if self.eat("(") {
            let mut ts = Vec::new();
            while !self.eat(")") {
                ts.push(self.ty()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    if ts.len() == 1 {
                        return Ok(ts.pop().unwrap()); // `(T)` is just T; `(T,)` is a one-tuple
                    }
                    break;
                }
            }
            return Ok(if ts.is_empty() { Ty::Unit } else { Ty::Tuple(ts) });
        }
        if self.eat("[") {
            let t = self.ty()?;
            if self.eat("]") {
                return Ok(Ty::Slice(Box::new(t)));
            }
            self.expect(";")?;
            if let Tok::Ident(cn) = self.peek().clone() {
                if self.gparams.contains(&cn) {
                    self.i += 1;
                    self.expect("]")?;
                    return Ok(Ty::ArrayN(Box::new(t), Box::new(Ty::Param(cn))));
                }
            }
            if self.is_kw("_") && matches!(self.peek_at(1), Tok::P("]")) {
                // `[T; _]`: the length is inferred
                self.i += 2;
                return Ok(Ty::ArrayN(Box::new(t), Box::new(Ty::Var(u32::MAX))));
            }
            if self.is("{") {
                let at = self.i;
                if let Ok(e) = self.expr() {
                    if let (Some(n), true) = (self.const_eval(&e), self.is("]")) {
                        if n >= 0 {
                            self.i += 1;
                            return Ok(Ty::Array(Box::new(t), n as usize));
                        }
                    }
                }
                self.i = at;
                // [T; { N }] : a const expression we only handle as a single name or literal
                self.i += 1;
                let inner_t = self.ty()?;
                self.expect("}")?;
                self.expect("]")?;
                return Ok(Ty::ArrayN(Box::new(t), Box::new(inner_t)));
            }
            let at = self.i;
            let saved = self.no_struct;
            self.no_struct = false;
            let len = self.expr();
            self.no_struct = saved;
            let len = len?;
            let n = match self.const_eval(&len) {
                Some(n) if n >= 0 => n as usize,
                _ if self.is("]") && (matches!(len, Expr::Call(ref c, ..) if c == "__assoc_const" || c.ends_with("size_of") || c.ends_with("align_of")) || matches!(len, Expr::Bin(..) | Expr::Cast(..) | Expr::If(..) | Expr::Un(..) | Expr::Var(..) | Expr::MCall(..) | Expr::Block(..))) => {
                    // evaluated at the use, once the generics are known
                    self.i += 1;
                    let mut ce = CONST_EXPRS.lock().unwrap();
                    ce.push(len);
                    return Ok(Ty::ArrayN(Box::new(t), Box::new(Ty::Named(format!("__cexpr{}", ce.len() - 1)))));
                }
                _ => {
                    if std::env::var_os("FLINT_CONST_DEBUG").is_some() {
                        eprintln!("array length {:?} -> value {:?}", len, self.const_value(&len, 0));
                    }
                    // a length flint cannot evaluate here (computed by const fns: const_format's concatenation):
                    // an opaque length, so only code that uses the type fails, not the whole program's parse
                    if self.is("]") {
                        self.i += 1;
                        let mut ce = CONST_EXPRS.lock().unwrap();
                        ce.push(len);
                        return Ok(Ty::ArrayN(Box::new(t), Box::new(Ty::Named(format!("__cexpr{}", ce.len() - 1)))));
                    }
                    self.i = at;
                    return Err(self.err("array length must be a constant expression"));
                }
            };
            self.expect("]")?;
            return Ok(Ty::Array(Box::new(t), n));
        }
        if self.eat("!") {
            return Ok(Ty::Never);
        }
        if matches!(self.peek(), Tok::Ident(k) if k == "_") {
            self.i += 1;
            return Ok(Ty::Var(u32::MAX)); // "infer this"
        }
        if self.is("*") && (matches!(self.peek_at(1), Tok::Ident(k) if k == "const" || k == "mut")) {
            self.i += 1;
            let m = self.ident()? == "mut";
            // raw pointers share the reference representation (`*const str` is a fat &str)
            if self.is_kw("str") {
                self.i += 1;
                return Ok(Ty::Str);
            }
            let is_dyn = self.is_kw("dyn");
            return Ok(match self.ty()? {
                t @ Ty::FnBox(..) if is_dyn => t,
                t => Ty::Ptr(Box::new(t), m),
            });
        }
        if self.is_kw("for") && matches!(self.peek_at(1), Tok::P("<")) {
            let start = self.i;
            let was = std::mem::replace(&mut self.in_hr, true);
            self.i += 1;
            self.type_args().ok();
            let res = self.ty();
            self.in_hr = was;
            let mut ty = res?;
            if !was {
                if let Some(sig) = canon_hr_life(&self.t[start..self.i], &self.life_arity) {
                    let tag = intern_hr(sig);
                    match &mut ty {
                        Ty::FnPtr(_, _, h) | Ty::FnBox(_, _, h) => *h = tag,
                        _ => {}
                    }
                }
            }
            return Ok(ty);
        }
        if self.is_kw("dyn") {
            self.i += 1;
            return self.dyn_trait();
        }
        if self.is_kw("impl") && self.in_ret && (matches!(self.peek_at(1), Tok::Ident(k) if k == "Fn" || k == "FnMut" || k == "FnOnce")) {
            self.i += 1;
            let t = self.fn_sig_ty(true)?;
            while self.eat("+") {
                if let Tok::Lifetime(_) = self.peek() {
                    self.i += 1;
                } else if self.is_kw("use") && matches!(self.peek_at(1), Tok::P("<")) {
                    // `+ use<'_, K, V>`: which generics the hidden type captures, nothing flint needs
                    self.i += 1;
                    self.skip_angles();
                } else {
                    self.ident()?;
                }
            }
            return Ok(t);
        }
        if self.is_kw("impl") && matches!(self.peek_at(1), Tok::Ident(k) if (k == "Iterator" || k == "DoubleEndedIterator" || k == "ExactSizeIterator") && !self.declares_trait(k)) && matches!(self.peek_at(2), Tok::P("<")) {
            let save = self.i;
            self.i += 1;
            if let Ok(Ty::App(n, a)) = self.dyn_trait() {
                if n == "FlIter" {
                    return Ok(Ty::App(n, a));
                }
            }
            self.i = save;
        }
        if self.is_kw("impl") && self.in_ret && matches!(self.peek_at(1), Tok::Ident(k) if k == "Termination" || k == "std") && {
            let mut k = self.i + 1;
            while matches!(self.t.get(k), Some(Tok::Ident(_))) && self.t.get(k + 1) == Some(&Tok::P("::")) {
                k += 2;
            }
            self.t.get(k) == Some(&Tok::Ident("Termination".into()))
        } {
            // `-> impl Termination` (main): the unit status
            while !matches!(self.peek(), Tok::P("{") | Tok::P(";") | Tok::Eof) && !self.is_kw("where") {
                self.i += 1;
            }
            return Ok(Ty::Unit);
        }
        if self.is_kw("impl") {
            // `impl Trait` in an argument: an anonymous generic parameter of the function
            self.i += 1;
            let mut depth = 0i32;
            let g = format!("__impl{}", self.impl_n + 1);
            while !(depth == 0 && (matches!(self.peek(), Tok::P(",") | Tok::P(")") | Tok::P("]") | Tok::P(">") | Tok::P("{") | Tok::P(";") | Tok::P("=") | Tok::P(">>")) || self.is_kw("where"))) && self.peek() != &Tok::Eof {
                // `impl IntoIterator<Item = u32>`: the binding constrains the argument's associated type
                if depth == 1 && !self.in_ret && matches!(self.peek_at(1), Tok::P("=")) && !matches!(self.peek_at(2), Tok::P("=")) && !matches!(self.peek_at(2), Tok::Ident(k) if k == "impl" || k == "dyn") {
                    if let Tok::Ident(a) = self.peek().clone() {
                        self.assoc_bound_pos.push((g.clone(), a, self.i + 2));
                    }
                }
                // `Buf<impl AsMut<[u8]>>`: the `>>` closes our own list and the enclosing one, which is not ours
                if depth == 1 && matches!(self.peek(), Tok::P(">>")) {
                    self.split_tok(">", ">");
                }
                match self.peek() {
                    Tok::P("<<") => depth += 2, // `Option<<F as Tr>::Output>`
                    Tok::P("<") | Tok::P("(") | Tok::P("[") => depth += 1,
                    Tok::P(">") | Tok::P(")") | Tok::P("]") => depth -= 1,
                    Tok::P(">>") => depth -= 2,
                    _ => {}
                }
                self.i += 1;
            }
            self.impl_n += 1;
            let g = format!("__impl{}", self.impl_n);
            self.gparams.push(g.clone());
            self.impl_params.push(g.clone());
            return Ok(Ty::Param(g));
        }
        if self.is_kw("fn") || ((self.is_kw("unsafe") || self.is_kw("extern")) && !matches!(self.peek_at(1), Tok::P("{"))) {
            // fn(A, B) -> R : a function pointer
            let start = self.i;
            let was = std::mem::replace(&mut self.in_hr, true);
            while self.is_kw("unsafe") || self.is_kw("extern") {
                self.i += 1;
                if let Tok::Str(_) = self.peek() {
                    self.i += 1;
                }
            }
            let res = self.fn_sig_ty(false);
            self.in_hr = was;
            let mut ty = res?;
            if !was {
                if let Some(sig) = canon_hr_life(&self.t[start..self.i], &self.life_arity) {
                    if let Ty::FnPtr(_, _, h) = &mut ty {
                        *h = intern_hr(sig);
                    }
                }
            }
            return Ok(ty);
        }
        let fn_param = matches!(self.peek(), Tok::Ident(k) if self.gparams.contains(k));
        if !fn_param && (self.is_kw("Fn") || self.is_kw("FnMut") || self.is_kw("FnOnce")) && matches!(self.peek_at(1), Tok::P("(")) {
            // 2015 edition: a bare trait in a type position is a trait object (`type Action = Fn(&T) + Send;`)
            return self.dyn_trait();
        }
        if !fn_param && (self.is_kw("Fn") || self.is_kw("FnMut") || self.is_kw("FnOnce")) {
            return Err(self.err("bare Fn types need dyn or impl"));
        }
        if matches!(self.peek(), Tok::Ident(n) if self.macros.contains_key(n)) && self.peek_at(1) == &Tok::P("!") {
            // a macro in type position
            self.expand_at(false)?;
            return self.ty();
        }
        self.eat("::");
        let mut n = self.ident()?;
        while self.is("::") && matches!(self.peek_at(1), Tok::Ident(_)) {
            self.i += 1;
            n = format!("{}::{}", n, self.ident()?);
        }
        // core:: and alloc:: are the same items as std:: (macro-expanded code names them that way)
        for pre in ["core::", "alloc::"] {
            if let Some(r) = n.strip_prefix(pre) {
                n = format!("std::{}", r);
            }
        }
        // std paths: keep the last segment for the types we model
        let last = n.rsplit("::").next().unwrap().to_string();
        // Self::Item / T::Item : an associated type of Self or of a generic parameter
        if let Some((first, rest)) = n.split_once("::") {
            if !rest.contains("::") && (first == "Self" || self.gparams.iter().any(|g| g == first)) {
                let mut base = if first == "Self" { self.self_ty.clone().unwrap_or(Ty::Param("Self".into())) } else { Ty::Param(first.to_string()) };
                if self.is("<") {
                    // a generic associated type's arguments: kept next to the base (`__gat<base, args..>`)
                    let a = self.type_args()?;
                    if !a.is_empty() {
                        base = Ty::App("__gat".into(), std::iter::once(base).chain(a).collect());
                    }
                }
                return Ok(Ty::Assoc(Box::new(base), rest.to_string()));
            }
        }
        // module paths are flattened: geometry::Point is Point
        let short = last.clone();
        if self.gparams.iter().any(|g| *g == short) && !n.contains("::") {
            return Ok(Ty::Param(short)); // a generic parameter shadows std names (`trait Index<Result>`)
        }
        if !n.contains("::") && matches!(short.as_str(), "Box" | "Vec" | "Option" | "Result" | "String" | "Rc" | "Arc" | "Cell" | "RefCell" | "HashMap" | "HashSet" | "Mutex" | "Duration" | "Formatter") && (self.struct_names.contains(&short) || self.enum_names.contains(&short)) {
            // a user type that shadows a std name
            if self.is("<") {
                let a = self.type_args()?;
                if !a.is_empty() {
                    return Ok(Ty::App(short, a));
                }
            }
            return Ok(Ty::Named(short));
        }
        if !self.aliases.contains_key(&short) && !self.struct_names.contains(&short) && !self.gparams.contains(&short) {
            if let Some(toks) = self.alias_src.get(&short).cloned() {
                // an alias used before its declaration: parse the declaration now
                let mut sp = self.sub_parser(&toks);
                sp.gparams.clear();
                sp.i = 2;
                let ap = sp.generics()?;
                note_alias_defaults(&short, &sp.last_gen);
                sp.gparams = ap.clone();
                sp.where_clause()?;
                sp.expect("=")?;
                if let Ok(t) = sp.ty() {
                    std::rc::Rc::make_mut(&mut self.aliases).insert(short.clone(), t);
                    std::rc::Rc::make_mut(&mut self.alias_params).insert(short.clone(), ap);
                }
            }
        }
        if let Some(t) = self.aliases.get(&short).cloned() {
            let ps = self.alias_params.get(&short).cloned().unwrap_or_default();
            if ps.is_empty() && self.is("<") {
                self.type_args()?; // lifetime arguments only
            }
            if !ps.is_empty() && self.is("<") {
                let args = self.type_args()?;
                let mut m: HashMap<String, Ty> = HashMap::new();
                // `IResult<I, O>` of `type IResult<I, O, E = Error<I>>`: missing arguments take their defaults,
                // which may mention the earlier parameters
                let defs = ALIAS_DEFAULTS.lock().unwrap().get(&short).cloned().unwrap_or_default();
                for (k, pn) in ps.iter().enumerate() {
                    let v = match args.get(k) {
                        Some(a) => a.clone(),
                        None => match defs.iter().find(|d| &d.0 == pn).and_then(|d| d.1.clone()) {
                            Some(d) => subst_params(&d, &m),
                            None => continue,
                        },
                    };
                    m.insert(pn.clone(), v);
                }
                return Ok(subst_params(&t, &m));
            }
            return Ok(t);
        }
        if n == "fmt::Result" || n == "std::fmt::Result" {
            return Ok(Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Named("FmtError".into()))));
        }
        if self.is("<") && self.peek_at(1) == &Tok::P(">") {
            self.i += 2; // empty generic arguments: `i32<>`, `S<>`
        } else if self.is("<") && self.peek_at(1) == &Tok::P(">>") {
            self.i += 1;
            self.t[self.i] = Tok::P(">"); // `S<>>`: the second `>` closes an outer list
        }
        Ok(match short.as_str() {
            "i8" => Ty::Int("i8"),
            "i16" => Ty::Int("i16"),
            "i32" => Ty::Int("i32"),
            "i64" => Ty::Int("i64"),
            "u8" => Ty::Int("u8"),
            "u16" => Ty::Int("u16"),
            "u32" => Ty::Int("u32"),
            "u64" => Ty::Int("u64"),
            "isize" => Ty::Int("isize"),
            "usize" => Ty::Int("usize"),
            "i128" => Ty::Int("i128"),
            "u128" => Ty::Int("u128"),
            "f32" => Ty::Float("f32"),
            "f64" => Ty::Float("f64"),
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "c_int" => Ty::Int("i32"),
            "c_uint" => Ty::Int("u32"),
            "c_long" | "c_longlong" => Ty::Int("i64"),
            "c_ulong" | "c_ulonglong" | "size_t" => Ty::Int("u64"),
            "c_short" => Ty::Int("i16"),
            "c_ushort" => Ty::Int("u16"),
            "ssize_t" | "c_ssize_t" | "ptrdiff_t" | "c_ptrdiff_t" => Ty::Int("i64"),
            // char is unsigned on Linux/Android for arm64 (and other non-x86) targets, signed elsewhere
            "c_char" if cfg!(all(any(target_os = "linux", target_os = "android"), not(any(target_arch = "x86_64", target_arch = "x86")))) => Ty::Int("u8"),
            "c_char" | "c_schar" => Ty::Int("i8"),
            "c_uchar" => Ty::Int("u8"),
            "c_double" => Ty::Float("f64"),
            "c_float" => Ty::Float("f32"),
            "c_void" => Ty::Unit,
            "String" => Ty::String,
            "Formatter" => {
                if self.is("<") {
                    self.type_args()?;
                }
                Ty::Formatter
            }
            "Self" => self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))?,
            "Cow" if self.is("<") && !self.struct_names.contains("Cow") => {
                if self.in_type_name {
                    let mut a = self.type_args()?;
                    let el = a.pop().ok_or_else(|| self.err("Cow needs a type argument"))?;
                    Ty::App("__tn_Cow".into(), vec![el])
                } else {
                    // Cow is always owned here: Cow<str> = String, Cow<[T]> = Vec<T>, Cow<T> = T
                    match self.type_args()?.pop() {
                        Some(Ty::Str) => Ty::String,
                        Some(Ty::Slice(t)) => Ty::Vec(t),
                        Some(t) => t,
                        None => return Err(self.err("Cow needs a type argument")),
                    }
                }
            }
            "PathBuf" | "OsString" if !self.struct_names.contains(&short) => Ty::String,
            // an unsized OsStr / Path by itself (`Cow<'_, OsStr>`): the string slice, as &OsStr is
            "OsStr" | "Path" if !self.struct_names.contains(&short) => Ty::Str,
            "Backtrace" if !self.struct_names.contains(&short) => Ty::Named("FlBacktrace".into()),
            "BacktraceStatus" if !self.struct_names.contains(&short) && !self.enum_names.contains(&short) => Ty::Int("i32"),
            // std iterator types are iterator objects
            "IntoIter" | "Iter" | "IterMut" | "Drain" if self.is("<") && !self.struct_names.contains(&short) => {
                let a = self.type_args()?;
                // `array::IntoIter<T, N>` ends with const-generic `#N`; `btree_map::IntoIter<K, V>` has two types
                let el = match a.last() {
                    Some(Ty::Named(k)) if k.starts_with('#') && a.len() >= 2 => a[0].clone(),
                    Some(t) => t.clone(),
                    // `path::Iter<'a>` / `str::Chars<'a>`-like: lifetimes only, an iterator over path parts (as str)
                    None => Ty::Str,
                };
                let el = match short.as_str() {
                    "Iter" => Ty::Ref(Box::new(el), false),
                    "IterMut" => Ty::Ref(Box::new(el), true),
                    _ => el,
                };
                Ty::App("FlIter".into(), vec![el])
            }
            // std's iterator adapters held in a struct field: iterator objects of the items they yield
            // (`Enumerate<Chunks<'a, T>>` yields (usize, &[T]))
            "Enumerate" | "Chunks" | "ChunksExact" | "ChunksMut" | "Windows" | "Rev" | "Skip" | "Take" | "StepBy" | "Copied" | "Cloned" | "Fuse" | "Peekable" if self.is("<") && !self.struct_names.contains(&short) => {
                let a = self.type_args()?;
                let inner = a.last().cloned().unwrap_or(Ty::Unit);
                let item_of = |t: &Ty| match t { Ty::App(n, a) if n == "FlIter" => a[0].clone(), t => t.clone() };
                let el = match short.as_str() {
                    "Enumerate" => Ty::Tuple(vec![Ty::Int("usize"), item_of(&inner)]),
                    "Chunks" | "ChunksExact" | "Windows" => Ty::Ref(Box::new(Ty::Slice(Box::new(inner.clone()))), false),
                    "ChunksMut" => Ty::Ref(Box::new(Ty::Slice(Box::new(inner.clone()))), true),
                    "Copied" | "Cloned" => match item_of(&inner) { Ty::Ref(i, _) => *i, t => t },
                    _ => item_of(&inner),
                };
                Ty::App("FlIter".into(), vec![el])
            }
            "Empty" | "Once" if self.is("<") && !self.struct_names.contains(&short) && (n.contains("iter::") || n == short) => {
                let a = self.type_args()?;
                Ty::App("FlIter".into(), vec![a.last().cloned().unwrap_or(Ty::Unit)])
            }
            // fmt::Arguments<'a>: what format_args! makes; flint formats it right away, so it is the formatted String
            "Arguments" if !self.struct_names.contains(&short) && (n.contains("fmt::") || !self.t.iter().any(|t| matches!(t, Tok::Ident(x) if x == "Arguments")) || self.t.windows(2).any(|w| matches!(w, [Tok::Ident(a), Tok::P("::")] if a == "fmt"))) => {
                if self.is("<") {
                    self.type_args()?;
                }
                Ty::String
            }
            // str::CharIndices<'a>: what char_indices() returns, an iterator object over (byte index, char)
            "CharIndices" if !self.struct_names.contains(&short) => {
                if self.is("<") {
                    self.type_args()?;
                }
                Ty::App("FlIter".into(), vec![Ty::Tuple(vec![Ty::Int("usize"), Ty::Char])])
            }
            "Chars" if !self.struct_names.contains(&short) => {
                if self.is("<") {
                    self.type_args()?;
                }
                Ty::App("FlIter".into(), vec![Ty::Char])
            }
            "TypeId" if !self.struct_names.contains(&short) => Ty::Int("u64"),
            // mem::Discriminant<T>: what mem::discriminant returns (the variant's index)
            "Discriminant" if self.is("<") && !self.struct_names.contains(&short) => {
                self.type_args()?;
                Ty::Int("u64")
            }
            "ExitCode" if !self.struct_names.contains(&short) => Ty::Int("u8"),
            // NonZero integers are their integers
            "NonZero" if self.is("<") && !self.struct_names.contains(&short) => self.type_args()?.remove(0),
            "NonZeroU8" | "NonZeroU16" | "NonZeroU32" | "NonZeroU64" | "NonZeroUsize" | "NonZeroI8" | "NonZeroI16" | "NonZeroI32" | "NonZeroI64" | "NonZeroIsize" | "NonZeroU128" | "NonZeroI128" if !self.struct_names.contains(&short) => {
                let t = short.trim_start_matches("NonZero").to_lowercase();
                Ty::Int(Box::leak(t.into_boxed_str()))
            }
            "str" => if self.in_type_name { Ty::Named("__tn_str".into()) } else { Ty::Str },
            // NonNull<T> is a raw pointer
            "NonNull" if self.is("<") && !self.struct_names.contains(&short) => {
                let t = self.type_args()?.remove(0);
                Ty::Ptr(Box::new(t), true)
            }
            "DefaultHasher" | "SipHasher" | "SipHasher13" if !self.struct_names.contains(&short) => Ty::Named("FlHasher".into()),
            // std::io::Error
            "Error" if (n == "fmt::Error" || n == "std::fmt::Error") => Ty::Named("FmtError".into()),
            "Error" if (n == "io::Error" || n == "std::io::Error") => Ty::Named("IoError".into()),
            "Error" if !self.struct_names.contains(&short) && !n.contains("fmt::") && !self.t.windows(2).any(|w| matches!(w, [Tok::Ident(k), Tok::Ident(x)] if (k == "enum" || k == "trait" || k == "type") && x == "Error")) && self.t.iter().any(|t| matches!(t, Tok::Ident(x) if x == "io")) => Ty::Named("IoError".into()),
            "Option" => Ty::Opt(Box::new(self.type_args()?.remove(0))),
            "Vec" => Ty::Vec(Box::new(self.type_args()?.remove(0))),
            "Box" => match self.type_args()?.remove(0) {
                // Box<dyn Error> is a message pair, unless the program uses std::error::Error as a trait (then a
                // real trait object: anyhow and friends box their own error types into it)
                Ty::Dyn(t) if t == "Error" && !REAL_ERROR_TRAIT.with(|c| c.get()) => Ty::Named("BoxError".into()),
                t @ Ty::FnBox(..) => t,
                Ty::Slice(e) => Ty::Vec(e), // Box<[T]>: an owned buffer, same layout as Vec<T>
                Ty::Str => Ty::String,      // Box<str>: same (p, len, cap) layout as Box<[u8]>
                t => Ty::Boxed(Box::new(t)),
            },
            "Result" => {
                let mut g = self.type_args()?;
                if g.len() == 1 {
                    // io::Result<T>
                    g.push(Ty::Named("IoError".into()));
                }
                if g.len() != 2 {
                    return Err(self.err("Result needs two type arguments"));
                }
                let b = g.pop().unwrap();
                Ty::Res(Box::new(g.pop().unwrap()), Box::new(b))
            }
            "HashMap" | "BTreeMap" if !self.struct_names.contains(&short) => {
                let mut g = self.type_args()?;
                if g.len() == 3 && short == "HashMap" {
                    // HashMap<K, V, S>: flint's maps hash with their own function (iteration order is
                    // unspecified either way)
                    g.pop();
                }
                if g.len() != 2 {
                    return Err(self.err("maps need two type arguments"));
                }
                let v = g.pop().unwrap();
                Ty::Map(Box::new(g.pop().unwrap()), Box::new(v), short == "BTreeMap")
            }
            "HashSet" | "BTreeSet" if !self.struct_names.contains(&short) => Ty::Set(Box::new(self.type_args()?.remove(0)), short == "BTreeSet"),
            // shared ownership is modelled as a shared heap pointer; interior mutability as the value itself
            // (no reference counts and no runtime borrow checks: memory is never freed yet)
            "Rc" | "Arc" => Ty::Rc(Box::new(self.type_args()?.remove(0))),
            "RefCell" => self.type_args()?.remove(0),
            // a lazily initialized value is the value (statics initialized by LazyLock::new run their
            // initializer on first use, see static_defs)
            "LazyLock" | "LazyCell" => self.type_args()?.remove(0),
            "OnceLock" | "OnceCell" => Ty::App("OnceLock".into(), vec![self.type_args()?.remove(0)]),
            "Mutex" | "RwLock" => Ty::App("Mutex".into(), vec![self.type_args()?.remove(0)]),
            "AtomicUsize" => Ty::Int("usize"),
            "AtomicIsize" => Ty::Int("isize"),
            "AtomicU64" => Ty::Int("u64"),
            "AtomicI64" => Ty::Int("i64"),
            "AtomicU32" => Ty::Int("u32"),
            "AtomicI32" => Ty::Int("i32"),
            "AtomicBool" => Ty::Bool,
            // io::BufWriter<W> / LineWriter<W>: the writer itself (C's FILE* is already buffered)
            "BufWriter" | "LineWriter" if self.is("<") && !self.struct_names.contains(&short) => self.type_args()?.remove(0),
            "AtomicU8" => Ty::Int("u8"),
            "AtomicI8" => Ty::Int("i8"),
            "AtomicU16" => Ty::Int("u16"),
            "AtomicI16" => Ty::Int("i16"),
            "AtomicPtr" if self.is("<") => Ty::Ptr(Box::new(self.type_args()?.remove(0)), true),
            "Sender" | "Receiver" | "SyncSender" => Ty::Rc(Box::new(Ty::Vec(Box::new(self.type_args()?.remove(0))))),
            "JoinHandle" => Ty::Ref(Box::new(Ty::App("JoinHandle".into(), vec![self.type_args()?.remove(0)])), true),
            "Duration" => Ty::Int("u64"), // microseconds
            "Instant" if !self.struct_names.contains(&short) => Ty::Named("FlInstant".into()),
            "SystemTime" if !self.struct_names.contains(&short) => Ty::Named("FlSystemTime".into()),
            "Command" if !self.struct_names.contains(&short) && n.contains("process") || (short == "Command" && !self.struct_names.contains(&short) && self.t.iter().any(|t| matches!(t, Tok::Ident(x) if x == "process"))) => Ty::Named("FlCommand".into()),
            "ExitCode" => Ty::Int("u8"),  // std::process::ExitCode: the exit status
            "ExitStatus" if !self.struct_names.contains(&short) => Ty::Named("FlExitStatus".into()),
            "Metadata" if !self.struct_names.contains(&short) => Ty::Named("FlMetadata".into()),
            "Condvar" if !self.struct_names.contains(&short) => Ty::Named("FlCondvar".into()),
            // std::thread::ThreadId: the thread's pthread id, compared and hashed as a number
            // std::sync::atomic::Ordering as a value of its own (flint's atomics are sequentially consistent)
            "Ordering" if n.contains("atomic") => Ty::Int("u8"),
            "ThreadId" if !self.struct_names.contains(&short) => Ty::Int("u64"),
            "Sink" if n.contains("io::Sink") => Ty::Named("FlIoSink".into()),
            // io::ErrorKind: its variants are small integers (as io::Error::kind() returns them)
            "ErrorKind" if !self.struct_names.contains(&short) && !self.enum_names.contains(&short) => Ty::Int("i32"),
            "Builder" if !self.struct_names.contains(&short) && n.contains("thread") => Ty::Named("FlThreadBuilder".into()),
            "RawFd" | "c_int" if !self.struct_names.contains(&short) && !self.alias_src.contains_key(&short) => Ty::Int("i32"),
            "WaitTimeoutResult" if !self.struct_names.contains(&short) => Ty::Named("FlWaitTimeout".into()),
            "Output" if !self.struct_names.contains(&short) && n.contains("process") => Ty::Named("FlOutput".into()),
            // VecDeque and LinkedList are Vecs (front operations shift)
            "VecDeque" | "LinkedList" if self.is("<") && !self.struct_names.contains(&short) => Ty::Vec(Box::new(self.type_args()?.remove(0))),
            "Weak" if self.is("<") && !self.struct_names.contains(&short) => Ty::Weak(Box::new(self.type_args()?.remove(0))),
            _ if self.gparams.iter().any(|g| *g == short) => Ty::Param(short),
            _ => {
                if self.is("<") {
                    let a = self.type_args()?;
                    let a = self.fill_defaults(&short, a);
                    // only lifetime arguments (`Foo<'a>`): the plain type
                    if a.is_empty() { Ty::Named(short) } else { Ty::App(short, a) }
                } else if self.gen_defaults.contains_key(&short) || STRUCT_DEFAULTS.with(|m| m.borrow().get(&short).map_or(false, |(_, ds)| !ds.is_empty() && ds.iter().all(|d| d.is_some()))) {
                    // `ErrorImpl` for `struct ErrorImpl<E = ()>`: every parameter takes its default
                    let a = self.fill_defaults(&short, vec![]);
                    if a.is_empty() { Ty::Named(short) } else { Ty::App(short, a) }
                } else {
                    Ty::Named(short)
                }
            }
        })
    }

    // an item (fn, struct, impl, ..) declared inside a function body?
    fn item_starts_here(&self) -> bool {
        let k = |o: usize| match self.peek_at(o) {
            Tok::Ident(s) => s.clone(),
            _ => String::new(),
        };
        match k(0).as_str() {
            "union" => matches!(self.peek_at(1), Tok::Ident(_)) && matches!(self.peek_at(2), Tok::P("{") | Tok::P("<")),
            "fn" | "struct" | "enum" | "impl" | "trait" | "mod" | "static" => matches!(self.peek_at(1), Tok::Ident(_)) || k(0) == "impl",
            "type" => matches!(self.peek_at(1), Tok::Ident(_)) && matches!(self.peek_at(2), Tok::P("=") | Tok::P("<")),
            "const" => matches!(self.peek_at(1), Tok::Ident(_)) && (matches!(self.peek_at(2), Tok::P(":")) || self.fn_qualifiers_then_fn()),
            "unsafe" | "async" => self.fn_qualifiers_then_fn() || k(1) == "impl" || k(1) == "trait" || (k(1) == "extern" && !matches!(self.peek_at(2), Tok::P("|"))),
            "extern" => matches!(self.peek_at(1), Tok::Str(_)) && (k(2) == "fn" || matches!(self.peek_at(2), Tok::P("{"))),
            "pub" => true,
            "thread_local" => matches!(self.peek_at(1), Tok::P("!")) && !self.macros.contains_key("thread_local"),
            _ => false,
        }
    }

    // a `use` tree: a::b::{c, d as e, f::*}
    fn use_tree(&mut self, prefix: String, out: &mut Vec<(String, String)>) {
        self.eat("::");
        let mut path = prefix;
        loop {
            match self.peek().clone() {
                Tok::P("{") => {
                    self.i += 1;
                    while !self.eat("}") {
                        if matches!(self.peek(), Tok::Eof) {
                            return;
                        }
                        self.use_tree(path.clone(), out);
                        self.eat(",");
                    }
                    return;
                }
                Tok::P("*") => {
                    self.i += 1;
                    out.push(("*".into(), path));
                    return;
                }
                Tok::Ident(n) => {
                    self.i += 1;
                    let full = if path.is_empty() { n.clone() } else { format!("{}::{}", path, n) };
                    if self.eat("::") {
                        path = full;
                        continue;
                    }
                    let local = if self.eat_kw("as") {
                        match self.peek().clone() {
                            Tok::Ident(a) => {
                                self.i += 1;
                                a
                            }
                            _ => n.clone(),
                        }
                    } else {
                        n.clone()
                    };
                    let full = if n == "self" && !path.is_empty() { path.clone() } else { full };
                    if local != "_" && local != "self" {
                        // a renamed type (`use a::Foo as Bar`) is known to type parsing under its new name
                        let last = full.rsplit("::").next().unwrap_or("").to_string();
                        if local != last && local.chars().next().map_or(false, |c| c.is_ascii_uppercase()) && last.chars().next().map_or(false, |c| c.is_ascii_uppercase()) && !self.aliases.contains_key(&local) && !self.struct_names.contains(&local) && (self.struct_names.contains(&last) || self.t.windows(2).any(|w| matches!(w, [Tok::Ident(k), Tok::Ident(x)] if k == "enum" && *x == last))) {
                            std::rc::Rc::make_mut(&mut self.aliases).insert(local.clone(), Ty::Named(last));
                        }
                        out.push((local, full));
                    } else if n == "self" && !path.is_empty() {
                        let last = path.rsplit("::").next().unwrap_or("").to_string();
                        out.push((last, path.clone()));
                    }
                    return;
                }
                _ => {
                    // unexpected: skip to the end of the declaration
                    while !matches!(self.peek(), Tok::P(";") | Tok::Eof) {
                        self.i += 1;
                    }
                    return;
                }
            }
        }
    }

    // after attributes: if they configured the next list element out, skip it (up to `,` or the closing bracket)
    fn cfg_skip_elem(&mut self) -> bool {
        if !std::mem::take(&mut self.cfg_off) {
            return false;
        }
        let mut depth = 0i32;
        loop {
            match self.peek() {
                Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                Tok::P(")") | Tok::P("]") | Tok::P("}") => {
                    if depth == 0 {
                        return true;
                    }
                    depth -= 1;
                }
                Tok::P(",") if depth == 0 => {
                    self.i += 1;
                    return true;
                }
                Tok::Eof => return true,
                _ => {}
            }
            self.i += 1;
        }
    }

    // skip one item / statement (for #[cfg(..)] that is off)
    fn skip_item(&mut self) {
        let mut depth = 0i32;
        let mut seen_brace = false;
        loop {
            match self.peek() {
                Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P(")") | Tok::P("]") => depth -= 1,
                Tok::P("{") => {
                    depth += 1;
                    seen_brace = true;
                }
                Tok::P("}") => {
                    if depth == 0 {
                        return; // end of the enclosing block
                    }
                    depth -= 1;
                    if depth == 0 && seen_brace {
                        self.i += 1;
                        self.eat(";");
                        return;
                    }
                }
                Tok::P(";") | Tok::P(",") if depth == 0 => {
                    self.i += 1;
                    return;
                }
                Tok::Eof => return,
                _ => {}
            }
            self.i += 1;
        }
    }

    // move the item at i to the end of the token stream: it is parsed as a top-level item (names are flattened)
    fn hoist_item(&mut self) {
        let start = self.i;
        // a local static / const whose name is declared more than once: give it a name of its own, used for the
        // rest of the enclosing block
        if let (Tok::Ident(k), Tok::Ident(n)) = (self.peek().clone(), self.peek_at(1).clone()) {
            let n = if n == "mut" { match self.peek_at(2) { Tok::Ident(x) => x.clone(), _ => n } } else { n };
            if (k == "static" || k == "const") && n != "_" && n != "fn" && n != "unsafe" && n != "extern" {
                let decls = self.t.windows(3).filter(|w| matches!(&w[0], Tok::Ident(x) if x == "static" || x == "const") && (w[1] == Tok::Ident(n.clone()) || (w[1] == Tok::Ident("mut".into()) && w[2] == Tok::Ident(n.clone())))).count();
                if decls > 1 {
                    self.impl_n += 1;
                    let fresh = format!("{}__l{}", n, self.impl_n);
                    let mut depth = 0i32;
                    let mut j = start;
                    while j < self.t.len() {
                        match &self.t[j] {
                            Tok::P("{") => depth += 1,
                            Tok::P("}") => {
                                if depth == 0 {
                                    break;
                                }
                                depth -= 1;
                            }
                            Tok::Ident(x) if *x == n && !matches!(self.t.get(j.wrapping_sub(1)), Some(Tok::P(".")) | Some(Tok::P("::"))) => self.t[j] = Tok::Ident(fresh.clone()),
                            Tok::Eof => break,
                            _ => {}
                        }
                        j += 1;
                    }
                }
            }
        }
        let semi_only = matches!(self.peek(), Tok::Ident(s) if s == "const" || s == "static" || s == "type") && !self.fn_qualifiers_then_fn();
        let mut j = start;
        // the item's attributes (already read past) move with it: they are read again where the item is parsed
        let mut start = start;
        while start >= 3 && self.t[start - 1] == Tok::P("]") {
            let mut k = start - 1;
            let mut d = 0i32;
            loop {
                match &self.t[k] {
                    Tok::P("]") => d += 1,
                    Tok::P("[") => d -= 1,
                    _ => {}
                }
                if d == 0 || k == 0 {
                    break;
                }
                k -= 1;
            }
            if d != 0 || k == 0 || self.t[k - 1] != Tok::P("#") {
                break;
            }
            start = k - 1;
        }
        if start != j {
            self.derives.clear();
            TRACK_NEXT.with(|c| c.set(false));
            self.i = start;
        }
        let mut depth = 0i32;
        loop {
            match &self.t[j] {
                Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P(")") | Tok::P("]") => depth -= 1,
                Tok::P("{") => depth += 1,
                Tok::P("}") => {
                    depth -= 1;
                    if depth == 0 && !semi_only {
                        j += 1;
                        break;
                    }
                }
                Tok::P(";") if depth == 0 => {
                    j += 1;
                    break;
                }
                Tok::Eof => break,
                _ => {}
            }
            j += 1;
        }
        if !self.scope_path.is_empty() {
            let mut k = start;
            while k < j && self.t[k] == Tok::P("#") {
                k += 1;
                if k < j && self.t[k] == Tok::P("[") {
                    k += tree_len(&self.t, k);
                }
            }
            while k < j && matches!(&self.t[k], Tok::Ident(w) if matches!(w.as_str(), "pub" | "unsafe" | "const" | "async" | "extern")) {
                k += 1;
                if k < j && self.t[k] == Tok::P("(") {
                    k += tree_len(&self.t, k);
                }
                if k < j && matches!(self.t[k], Tok::Str(_)) {
                    k += 1;
                }
            }
            if k + 1 < j && matches!(&self.t[k], Tok::Ident(w) if matches!(w.as_str(), "struct" | "enum" | "fn" | "trait")) {
                if let Tok::Ident(nm) = &self.t[k + 1] {
                    let disp = nm.split("__in").next().unwrap_or(nm);
                    let full = format!("{}::{}", self.scope_path.join("::"), disp);
                    ITEM_TYPE_PATH.lock().unwrap().entry(nm.clone()).or_insert(full);
                }
            }
        }
        let toks: Vec<Tok> = self.t.drain(start..j).collect();
        let poss: Vec<usize> = self.pos.drain(start..j).collect();
        let eof = self.t.len() - 1;
        self.t.splice(eof..eof, toks);
        let pe = self.pos.len() - 1;
        self.pos.splice(pe..pe, poss);
    }

    // ---- macro_rules!
    fn group(&mut self) -> R<Vec<Tok>> {
        // a delimited token group at i; returns its inner tokens and moves past it
        let (open, close) = match self.peek() {
            Tok::P("(") => ("(", ")"),
            Tok::P("[") => ("[", "]"),
            Tok::P("{") => ("{", "}"),
            _ => return Err(self.err("expected ( [ or {")),
        };
        self.i += 1;
        let start = self.i;
        let mut depth = 0;
        loop {
            match self.peek() {
                Tok::P(p) if *p == open || matches!(*p, "(" | "[" | "{") => depth += 1,
                Tok::P(p) if (*p == close && depth == 0) => break,
                Tok::P(")") | Tok::P("]") | Tok::P("}") => depth -= 1,
                Tok::Eof => return Err(self.err("unclosed macro group")),
                _ => {}
            }
            self.i += 1;
        }
        let inner = self.t[start..self.i].to_vec();
        self.i += 1;
        let _ = open;
        Ok(inner)
    }

    fn macro_def(&mut self) -> R<()> {
        self.i += 2; // macro_rules !
        let name = self.ident()?;
        let body = self.group()?;
        let mut arms = Vec::new();
        let mut j = 0;
        let take_group = |toks: &[Tok], j: &mut usize| -> R<Vec<Tok>> {
            let close = match toks.get(*j) {
                Some(Tok::P("(")) => ")",
                Some(Tok::P("[")) => "]",
                Some(Tok::P("{")) => "}",
                _ => return Err("macro_rules! arms look like (pattern) => { body }".into()),
            };
            *j += 1;
            let start = *j;
            let mut depth = 0;
            while *j < toks.len() {
                match &toks[*j] {
                    Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                    Tok::P(p) if *p == close && depth == 0 => break,
                    Tok::P(")") | Tok::P("]") | Tok::P("}") => depth -= 1,
                    _ => {}
                }
                *j += 1;
            }
            let g = toks[start..*j].to_vec();
            *j += 1;
            Ok(g)
        };
        while j < body.len() {
            let pat = take_group(&body, &mut j)?;
            if body.get(j) != Some(&Tok::P("=>")) {
                return Err(format!("macro {}: expected => in an arm", name));
            }
            j += 1;
            let mut out = take_group(&body, &mut j)?;
            if !self.var_scopes.is_empty() {
                let mut def_map = HashMap::new();
                for sc in &self.var_scopes {
                    for (k, v) in sc {
                        def_map.insert(k.clone(), v.clone());
                    }
                }
                if !def_map.is_empty() {
                    out = apply_def_scope(&out, &def_map);
                }
            }
            arms.push((pat, out));
            if body.get(j) == Some(&Tok::P(";")) {
                j += 1;
            }
        }
        self.eat(";");
        self.macros.insert(name, arms);
        Ok(())
    }

    // replace the invocation at i (`name ! (...)`) by its expansion; in expression position wrap it in braces
    fn expand_at(&mut self, as_expr: bool) -> R<()> {
        self.expansions += 1;
        if self.expansions > 20000 {
            return Err(self.err("macro expansion does not terminate"));
        }
        let start = self.i;
        let name = self.ident()?;
        self.expect("!")?;
        let args = self.group()?;
        let end = self.i;
        let arms = self.macros.get(&name).cloned().unwrap();
        let mut out = None;
        for (pat, body) in &arms {
            let mut b = HashMap::new();
            if let Some(n) = mmatch(pat, &args, &mut b) {
                if n == args.len() {
                    out = Some(transcribe(&hygiene(body, self.expansions), &b)?);
                    break;
                }
            }
        }
        if out.is_none() && args.iter().any(|t| matches!(t, Tok::P(">>") | Tok::P(">>=") | Tok::P(">="))) {
            // a type argument list may close inside `>>`: retry with the closers split
            let mut split = Vec::new();
            for t in &args {
                match t {
                    Tok::P(">>") => split.extend([Tok::P(">"), Tok::P(">")]),
                    Tok::P(">>=") => split.extend([Tok::P(">"), Tok::P(">=")]),
                    t => split.push(t.clone()),
                }
            }
            for (pat, body) in &arms {
                let mut b = HashMap::new();
                if mmatch(pat, &split, &mut b) == Some(split.len()) {
                    out = Some(transcribe(body, &b)?);
                    break;
                }
            }
        }
        let mut out = out.ok_or_else(|| format!("no rule of macro {}! matches this invocation at byte {}", name, self.pos[start]))?;
        if as_expr {
            out.insert(0, Tok::P("{"));
            out.push(Tok::P("}"));
        }
        let p = self.pos[start];
        let n = out.len();
        self.t.splice(start..end, out);
        self.pos.splice(start..end, std::iter::repeat(p).take(n));
        self.i = start;
        Ok(())
    }

    // an extra bound on a trait object or impl Trait (`+ Send`, `+ ?Sized`, `+ path::Captures<'a>`): it constrains
    // the hidden type only, so it is read past
    fn skip_extra_bound(&mut self) -> R<()> {
        self.eat("?");
        self.eat("::");
        self.ident()?;
        while self.eat("::") {
            self.ident()?;
        }
        if self.is("<") {
            let mut d = 0i32;
            loop {
                match self.peek() {
                    Tok::P("<") => d += 1,
                    Tok::P(">") => d -= 1,
                    Tok::P(">>") => d -= 2,
                    Tok::Eof => break,
                    _ => {}
                }
                self.i += 1;
                if d <= 0 {
                    break;
                }
            }
        }
        Ok(())
    }

    fn dyn_trait(&mut self) -> R<Ty> {
        if self.is("(") {
            self.i += 1;
            let t = self.dyn_trait()?;
            self.expect(")")?;
            // `dyn (FnMut(&mut T) -> &mut dyn X) + Send + Sync`: auto traits and lifetimes after the group
            while self.is("+") && matches!(self.peek_at(1), Tok::Ident(_) | Tok::Lifetime(_)) {
                self.i += 2;
            }
            return Ok(t);
        }
        self.eat("::");
        self.eat("?");
        // leading lifetimes and auto traits (`dyn Send + Iterator<Item = T>`): the main trait comes after them,
        // unless an auto trait is all there is (`dyn Send`)
        loop {
            if let Tok::Lifetime(_) = self.peek() {
                self.i += 1;
                self.eat("+");
                continue;
            }
            let auto = matches!(self.peek(), Tok::Ident(k) if matches!(k.as_str(), "Send" | "Sync" | "Unpin" | "UnwindSafe" | "RefUnwindSafe")) && matches!(self.peek_at(1), Tok::P("+"));
            if auto {
                self.i += 2;
                continue;
            }
            break;
        }
        let hr_start = self.i;
        let has_for = self.is_kw("for") && matches!(self.peek_at(1), Tok::P("<"));
        if has_for {
            self.i += 1;
            self.type_args().ok();
        }
        if (self.is_kw("Fn") || self.is_kw("FnMut") || self.is_kw("FnOnce")) && matches!(self.peek_at(1), Tok::P("(")) {
            let was = std::mem::replace(&mut self.in_hr, true);
            let res = self.fn_sig_ty(true);
            self.in_hr = was;
            let mut t = res?;
            let sig_end = self.i;
            if !was {
                if let Some(sig) = canon_hr_life(&self.t[hr_start..sig_end], &self.life_arity) {
                    if let Ty::FnBox(_, _, h) = &mut t {
                        *h = intern_hr(sig);
                    }
                }
            }
            while self.eat("+") {
                if self.is_kw("use") && matches!(self.peek_at(1), Tok::P("<")) {
                    // `+ use<..>`: the captured generics, nothing flint needs
                    self.i += 1;
                    self.skip_angles();
                    continue;
                }
                if let Tok::Lifetime(_) = self.peek() {
                    self.i += 1;
                } else {
                    self.skip_extra_bound()?;
                }
            }
            return Ok(t);
        }
        let mut n = self.ident()?;
        while self.eat("::") {
            n = self.ident()?;
        }
        let mut item = None;
        let mut targs = Vec::new();
        let mut binds = Vec::new();
        if self.is("<") {
            self.last_item = None;
            let saved = std::mem::take(&mut self.last_binds);
            targs = self.type_args()?;
            item = self.last_item.take();
            binds = std::mem::replace(&mut self.last_binds, saved);
        }
        let dyn_end = self.i;
        let life = if has_for && !self.in_hr { canon_hr_life(&self.t[hr_start..dyn_end], &self.life_arity).unwrap_or_default() } else { String::new() };
        if let (Some(t), true) = (&item, matches!(n.as_str(), "Iterator" | "DoubleEndedIterator" | "ExactSizeIterator") && !self.declares_trait(&n)) {
            // an iterator object: a materialised sequence with a cursor
            let t = t.clone();
            while self.eat("+") {
                if self.is_kw("use") && matches!(self.peek_at(1), Tok::P("<")) {
                    // `+ use<..>`: the captured generics, nothing flint needs
                    self.i += 1;
                    self.skip_angles();
                    continue;
                }
                if let Tok::Lifetime(_) = self.peek() {
                    self.i += 1;
                } else {
                    self.skip_extra_bound()?;
                }
            }
            return Ok(Ty::App("FlIter".into(), vec![t]));
        }
        while self.eat("+") {
            if self.is_kw("use") && matches!(self.peek_at(1), Tok::P("<")) {
                // `+ use<..>`: the captured generics, nothing flint needs
                self.i += 1;
                self.skip_angles();
                continue;
            }
            // `dyn Trait + Send`: marker traits change nothing here
            if let Tok::Lifetime(_) = self.peek() {
                self.i += 1;
            } else {
                self.skip_extra_bound()?;
            }
        }
        // `dyn Foo<isize>`: a copy of Foo specialised to these type arguments (built in globals)
        // `dyn Foo<A = Bar>`: the associated types the object fixes are part of the specialisation
        // `dyn for<'a> Foo<'a, 'a>`: higher-rank lifetime structure is part of the specialisation
        let binds: Vec<(String, Ty)> = binds.into_iter().filter(|(b, t)| !b.is_empty() && !matches!(t, Ty::Param(_) | Ty::Var(_))).collect();
        if (!targs.is_empty() || !binds.is_empty() || !life.is_empty()) && !targs.iter().any(|t| matches!(t, Ty::Var(_))) && self.declares_trait(&n) {
            let key = format!("{:?}{:?}{}", targs, binds, life);
            let mut specs = DYN_SPECS.lock().unwrap();
            let mut all_binds = DYN_BINDS.lock().unwrap();
            let mut all_life = DYN_LIFE.lock().unwrap();
            let name = match specs.iter().find(|s| s.1 == n && format!("{:?}{:?}{}", s.2, all_binds.get(&s.0).cloned().unwrap_or_default(), all_life.get(&s.0).map(String::as_str).unwrap_or("")) == key) {
                Some(s) => s.0.clone(),
                None => {
                    let name = format!("{}__dyn{}", n, specs.len());
                    specs.push((name.clone(), n.clone(), targs));
                    if !binds.is_empty() {
                        all_binds.insert(name.clone(), binds);
                    }
                    if !life.is_empty() {
                        all_life.insert(name.clone(), life);
                    }
                    name
                }
            };
            return Ok(Ty::Dyn(name));
        }
        Ok(Ty::Dyn(n))
    }

    // `fn(A, B) -> R` (boxed = false) or `Fn(A, B) -> R` (boxed = true, a closure value)
    fn fn_sig_ty(&mut self, boxed: bool) -> R<Ty> {
        self.i += 1; // fn / Fn / FnMut / FnOnce
        self.expect("(")?;
        let mut ps = Vec::new();
        while !self.eat(")") {
            // fn pointer params may be named: fn(x: i32)
            if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::P(":")) && !matches!(self.peek_at(2), Tok::P(":")) {
                self.i += 2;
            }
            if self.eat("...") {
                continue;
            }
            ps.push(self.ty()?);
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        let ret = if self.eat("->") { self.ty()? } else { Ty::Unit };
        Ok(if boxed { Ty::FnBox(ps, Box::new(ret), 0) } else { Ty::FnPtr(ps, Box::new(ret), 0) })
    }

    // the type arguments of a bound's trait (`<Self, u8>` of `C: Factory<Self, u8>`), from the token after the trait name
    fn bound_args_at(&mut self, pos: usize) -> Option<Vec<Ty>> {
        let mut depth = 0i32;
        let mut toks = Vec::new();
        for t in self.t.iter().skip(pos) {
            match t {
                Tok::P("<") => depth += 1,
                Tok::P(">") => depth -= 1,
                Tok::P(">>") if depth == 1 => {
                    toks.push(Tok::P(">"));
                    depth = 0;
                    break;
                }
                Tok::P(">>") => depth -= 2,
                Tok::P("{") | Tok::P(";") | Tok::Eof => break,
                _ => {}
            }
            toks.push(t.clone());
            if depth == 0 {
                break;
            }
        }
        if depth != 0 || toks.first() != Some(&Tok::P("<")) {
            return None;
        }
        let mut sp = self.sub_parser(&toks);
        sp.type_args().ok().filter(|a| !a.is_empty() && !a.iter().any(|t| matches!(t, Ty::Var(_))))
    }

    fn strukt(&mut self) -> R<Struct> {
        self.i += 1;
        let name = self.ident()?;
        self.note_reprs(&name);
        let bp0 = BOUND_ARG_POS.with(|b| b.borrow().len());
        let generics = self.generics()?;
        let bound_pos: Vec<(String, String, usize)> = BOUND_ARG_POS.with(|b| { let mut b = b.borrow_mut(); let k = bp0.min(b.len()); b.split_off(k) });
        if self.last_gen.iter().any(|g| g.1.is_some()) {
            self.gen_defaults.insert(name.clone(), self.last_gen.clone());
        }
        // `Self` in a field type is the type being declared
        let self_was = self.self_ty.clone();
        let self_name_was = self.self_name.clone();
        if self_was.is_none() {
            self.self_ty = Some(if generics.is_empty() { Ty::Named(name.clone()) } else { Ty::App(name.clone(), generics.iter().map(|g| Ty::Param(g.clone())).collect()) });
            // and `Self::CONST` in an array length names the type's own associated const
            self.self_name = Some(name.clone());
        }
        let r = self.strukt_body(name, generics);
        self.self_name = self_name_was;
        // `C: Factory<Self>` on the struct: `C::Out` in a field is the associated type of that impl, `<C as Factory<Self>>::Out`
        let r = r.map(|mut st| {
            let saved_gp = std::mem::replace(&mut self.gparams, st.generics.clone());
            for (param, _tr, pos) in &bound_pos {
                if bound_pos.iter().filter(|b| &b.0 == param).count() != 1 {
                    continue;
                }
                let Some(args) = self.bound_args_at(*pos) else { continue };
                fn fix(t: &Ty, param: &str, args: &[Ty]) -> Ty {
                    let r = |x: &Ty| Box::new(fix(x, param, args));
                    match t {
                        Ty::Assoc(b, n) if matches!(&**b, Ty::Param(q) if q == param) => Ty::Assoc(Box::new(Ty::App("__tr".into(), std::iter::once((**b).clone()).chain(args.iter().cloned()).collect())), n.clone()),
                        Ty::App(n, xs) => Ty::App(n.clone(), xs.iter().map(|x| fix(x, param, args)).collect()),
                        Ty::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| fix(x, param, args)).collect()),
                        Ty::Opt(x) => Ty::Opt(r(x)),
                        Ty::Vec(x) => Ty::Vec(r(x)),
                        Ty::Boxed(x) => Ty::Boxed(r(x)),
                        Ty::Rc(x) => Ty::Rc(r(x)),
                        Ty::Weak(x) => Ty::Weak(r(x)),
                        Ty::Ref(x, m) => Ty::Ref(r(x), *m),
                        Ty::Array(x, k) => Ty::Array(r(x), *k),
                        t => t.clone(),
                    }
                }
                for f in st.fields.iter_mut() {
                    f.1 = fix(&f.1, param, &args);
                }
            }
            self.gparams = saved_gp;
            st
        });
        self.self_ty = self_was;
        // `F: FnOnce() -> T` on the struct: `F::Output` in a field is T
        let mut st = r?;
        let mut outs: Vec<(String, Ty)> = Vec::new();
        let saved_gp = std::mem::replace(&mut self.gparams, st.generics.clone());
        for (n, pos) in std::mem::take(&mut self.fn_bound_pos) {
            let save = self.i;
            self.i = pos;
            if let Ok(Ty::FnBox(_, ret, _)) = self.fn_sig_ty(true) {
                outs.push((n, *ret));
            }
            self.i = save;
        }
        self.gparams = saved_gp;
        if !outs.is_empty() {
            fn fix(t: &Ty, outs: &[(String, Ty)]) -> Ty {
                match t {
                    Ty::Assoc(b, a) if a == "Output" => match &**b {
                        Ty::Param(p) => outs.iter().find(|o| &o.0 == p).map_or_else(|| t.clone(), |o| o.1.clone()),
                        _ => t.clone(),
                    },
                    Ty::App(n, xs) => Ty::App(n.clone(), xs.iter().map(|x| fix(x, outs)).collect()),
                    Ty::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| fix(x, outs)).collect()),
                    Ty::Opt(x) => Ty::Opt(Box::new(fix(x, outs))),
                    Ty::Vec(x) => Ty::Vec(Box::new(fix(x, outs))),
                    Ty::Boxed(x) => Ty::Boxed(Box::new(fix(x, outs))),
                    Ty::Ref(x, m) => Ty::Ref(Box::new(fix(x, outs)), *m),
                    t => t.clone(),
                }
            }
            for f in st.fields.iter_mut() {
                f.1 = fix(&f.1, &outs);
            }
        }
        Ok(st)
    }

    fn strukt_body(&mut self, name: String, generics: Vec<String>) -> R<Struct> {
        let mut fields = Vec::new();
        self.gparams = generics.clone();
        self.where_clause()?;
        if self.eat(";") {
            self.gparams.clear();
            return Ok(Struct { union: false, copy: std::mem::take(&mut self.derives).iter().any(|d| d == "Copy"), name, generics, fields, tuple: false });
        }
        if self.eat("(") {
            let mut k = 0;
            while !self.eat(")") {
                self.vis();
                self.skip_attrs()?;
                if self.cfg_skip_elem() {
                    continue;
                }
                if !self.is_kw("pub") && !self.mod_names.is_empty() {
                    PRIVATE.lock().unwrap().insert(format!("{}.{}", name, k), self.mod_names.join("::"));
                }
                self.vis();
                fields.push((k.to_string(), self.ty()?));
                k += 1;
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            self.where_clause()?;
            self.expect(";")?;
            self.gparams.clear();
            return Ok(Struct { union: false, copy: std::mem::take(&mut self.derives).iter().any(|d| d == "Copy"), name, generics, fields, tuple: true });
        }
        self.expect("{")?;
        while !self.eat("}") {
            self.skip_attrs()?;
            if self.cfg_skip_elem() {
                continue;
            }
            let private = !self.is_kw("pub") && !self.mod_names.is_empty();
            self.vis();
            let f = self.ident()?;
            if private {
                PRIVATE.lock().unwrap().insert(format!("{}.{}", name, f), self.mod_names.join("::"));
            }
            self.expect(":")?;
            fields.push((f, self.ty()?));
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        self.gparams.clear();
        Ok(Struct { union: false, copy: std::mem::take(&mut self.derives).iter().any(|d| d == "Copy"), name, generics, fields, tuple: false })
    }

    // discriminants given as constant expressions (`= CONST`, `= Other::X as isize + 1`, `= !0 as u8`); implicit
    // ones count on from the previous variant
    fn eval_discrs(&self, en: &str, variants: &[(String, Vec<(String, Ty)>, bool)], exprs: &[(usize, Vec<Tok>)], lits: &[i64]) -> Vec<i64> {
        fn var_val(k: usize, en: &str, vs: &[(String, Vec<(String, Ty)>, bool)], exprs: &[(usize, Vec<Tok>)], lits: &[i64], consts: &HashMap<String, usize>, memo: &mut Vec<Option<i64>>, depth: usize) -> i64 {
            if let Some(v) = memo[k] {
                return v;
            }
            if depth > 64 {
                return 0;
            }
            let v = if let Some((_, toks)) = exprs.iter().find(|e| e.0 == k) {
                let mut i = 0;
                ex(toks, &mut i, 0, en, vs, exprs, lits, consts, memo, depth)
            } else if k > 0 {
                // implicit: previous + 1 (the previous may be an expression)
                var_val(k - 1, en, vs, exprs, lits, consts, memo, depth + 1) + 1
            } else {
                lits[k]
            };
            memo[k] = Some(v);
            v
        }
        fn prec(op: &str) -> u8 {
            match op {
                "|" => 1,
                "^" => 2,
                "&" => 3,
                "<<" | ">>" => 4,
                "+" | "-" => 5,
                "*" | "/" | "%" => 6,
                _ => 0,
            }
        }
        #[allow(clippy::too_many_arguments)]
        fn atom(t: &[Tok], i: &mut usize, en: &str, vs: &[(String, Vec<(String, Ty)>, bool)], exprs: &[(usize, Vec<Tok>)], lits: &[i64], consts: &HashMap<String, usize>, memo: &mut Vec<Option<i64>>, depth: usize, nocast: bool) -> i64 {
            let mut v = match t.get(*i) {
                Some(Tok::P("-")) => {
                    *i += 1;
                    -atom(t, i, en, vs, exprs, lits, consts, memo, depth, true)
                }
                Some(Tok::P("!")) => {
                    *i += 1;
                    !atom(t, i, en, vs, exprs, lits, consts, memo, depth, true)
                }
                Some(Tok::P("(")) => {
                    *i += 1;
                    let v = ex(t, i, 0, en, vs, exprs, lits, consts, memo, depth);
                    *i += 1;
                    v
                }
                Some(Tok::Int(s)) => {
                    *i += 1;
                    let d: String = s.chars().filter(|c| *c != '_').collect();
                    let d = if let Some(h) = d.strip_prefix("0x") { format!("0x{}", h.chars().take_while(|c| c.is_ascii_hexdigit()).collect::<String>()) } else if d.starts_with("0b") || d.starts_with("0o") { d.chars().take(2).chain(d.chars().skip(2).take_while(|c| c.is_ascii_digit())).collect() } else { d.chars().take_while(|c| c.is_ascii_digit()).collect() };
                    let d = d.as_str();
                    if let Some(h) = d.strip_prefix("0x") { i64::from_str_radix(h, 16).unwrap_or(0) } else if let Some(b) = d.strip_prefix("0b") { i64::from_str_radix(b, 2).unwrap_or(0) } else if let Some(o) = d.strip_prefix("0o") { i64::from_str_radix(o, 8).unwrap_or(0) } else { d.parse().unwrap_or(0) }
                }
                Some(Tok::Ident(n)) => {
                    *i += 1;
                    let mut last = n.clone();
                    while t.get(*i) == Some(&Tok::P("::")) {
                        if let Some(Tok::Ident(m)) = t.get(*i + 1) {
                            last = m.clone();
                        }
                        *i += 2;
                    }
                    let _ = en;
                    if let Some(k) = vs.iter().position(|v| v.0 == last) {
                        var_val(k, en, vs, exprs, lits, consts, memo, depth + 1)
                    } else {
                        consts.get(&last).map_or(0, |v| *v as i64)
                    }
                }
                _ => {
                    *i += 1;
                    0
                }
            };
            while !nocast && matches!(t.get(*i), Some(Tok::Ident(a)) if a == "as") {
                if let Some(Tok::Ident(ty)) = t.get(*i + 1) {
                    v = match ty.as_str() {
                        "u8" => v as u8 as i64,
                        "i8" => v as i8 as i64,
                        "u16" => v as u16 as i64,
                        "i16" => v as i16 as i64,
                        "u32" => v as u32 as i64,
                        "i32" => v as i32 as i64,
                        _ => v,
                    };
                }
                *i += 2;
            }
            v
        }
        #[allow(clippy::too_many_arguments)]
        fn ex(t: &[Tok], i: &mut usize, min: u8, en: &str, vs: &[(String, Vec<(String, Ty)>, bool)], exprs: &[(usize, Vec<Tok>)], lits: &[i64], consts: &HashMap<String, usize>, memo: &mut Vec<Option<i64>>, depth: usize) -> i64 {
            let mut l = atom(t, i, en, vs, exprs, lits, consts, memo, depth, false);
            while matches!(t.get(*i), Some(Tok::Ident(a)) if a == "as") {
                if let Some(Tok::Ident(ty)) = t.get(*i + 1) {
                    l = match ty.as_str() { "u8" => l as u8 as i64, "i8" => l as i8 as i64, "u16" => l as u16 as i64, "i16" => l as i16 as i64, "u32" => l as u32 as i64, "i32" => l as i32 as i64, _ => l };
                }
                *i += 2;
            }
            loop {
                let op = match t.get(*i) {
                    Some(Tok::P(p)) if prec(p) > min => *p,
                    _ => return l,
                };
                *i += 1;
                let r = ex(t, i, prec(op), en, vs, exprs, lits, consts, memo, depth);
                l = match op {
                    "|" => l | r,
                    "^" => l ^ r,
                    "&" => l & r,
                    "<<" => l.wrapping_shl(r as u32),
                    ">>" => l.wrapping_shr(r as u32),
                    "+" => l.wrapping_add(r),
                    "-" => l.wrapping_sub(r),
                    "*" => l.wrapping_mul(r),
                    "/" => if r != 0 { l / r } else { 0 },
                    "%" => if r != 0 { l % r } else { 0 },
                    _ => l,
                };
            }
        }
        // integer `const NAME: T = expr;` items join the evaluation as extra named entries
        let mut vs = variants.to_vec();
        let mut exprs = exprs.to_vec();
        let mut lits = lits.to_vec();
        for k in 0..self.t.len().saturating_sub(5) {
            if let (Tok::Ident(c), Tok::Ident(n), Tok::P(":"), Tok::Ident(ty), Tok::P("=")) = (&self.t[k], &self.t[k + 1], &self.t[k + 2], &self.t[k + 3], &self.t[k + 4]) {
                if c == "const" && (ty.starts_with('i') || ty.starts_with('u')) && !vs.iter().any(|v| &v.0 == n) {
                    let mut j = k + 5;
                    while j < self.t.len() && self.t[j] != Tok::P(";") {
                        j += 1;
                    }
                    exprs.push((vs.len(), self.t[k + 5..j].to_vec()));
                    vs.push((n.clone(), vec![], false));
                    lits.push(0);
                }
            }
        }
        let mut memo = vec![None; vs.len()];
        (0..variants.len()).map(|k| var_val(k, en, &vs, &exprs, &lits, &self.consts, &mut memo, 0)).collect()
    }

    fn note_reprs(&mut self, name: &str) {
        if self.derives.iter().any(|d| d == "Clone" || d == "Copy") {
            CLONE_DERIVES.lock().unwrap().insert(name.to_string());
        }
        let r: Vec<String> = self.derives.iter().filter_map(|d| d.strip_prefix("repr:")).map(String::from).collect();
        if !r.is_empty() {
            REPRS.lock().unwrap().insert(name.to_string(), r);
        }
    }

    fn enm(&mut self) -> R<Enum> {
        self.i += 1;
        let name = self.ident()?;
        self.note_reprs(&name);
        let generics = self.generics()?;
        if self.last_gen.iter().any(|g| g.1.is_some()) {
            self.gen_defaults.insert(name.clone(), self.last_gen.clone());
        }
        // `Self` in a field type is the type being declared
        let self_was = self.self_ty.clone();
        let self_name_was = self.self_name.clone();
        if self_was.is_none() {
            self.self_ty = Some(if generics.is_empty() { Ty::Named(name.clone()) } else { Ty::App(name.clone(), generics.iter().map(|g| Ty::Param(g.clone())).collect()) });
            // and `Self::CONST` in an array length names the type's own associated const
            self.self_name = Some(name.clone());
        }
        let r = self.enm_body(name, generics);
        self.self_name = self_name_was;
        self.self_ty = self_was;
        r
    }

    fn enm_body(&mut self, name: String, generics: Vec<String>) -> R<Enum> {
        self.gparams = generics.clone();
        self.where_clause()?;
        self.expect("{")?;
        let mut variants = Vec::new();
        let mut discrs: Vec<i64> = Vec::new();
        let mut next_discr: i64 = 0;
        let mut default_variant: Option<String> = None;
        let mut disc_exprs: Vec<(usize, Vec<Tok>)> = Vec::new();
        let mut disc_failed = false;
        while !self.eat("}") {
            let is_default = matches!((self.peek(), self.peek_at(1), self.peek_at(2), self.peek_at(3)), (Tok::P("#"), Tok::P("["), Tok::Ident(d), Tok::P("]")) if d == "default");
            self.skip_attrs()?;
            if self.cfg_skip_elem() {
                continue;
            }
            let v = self.ident()?;
            if is_default {
                default_variant = Some(v.clone());
            }
            let mut fields = Vec::new();
            let mut is_struct = false;
            if self.eat("(") {
                let mut k = 0;
                while !self.eat(")") {
                    self.skip_attrs()?;
                    if self.cfg_skip_elem() {
                        continue;
                    }
                self.vis();
                fields.push((k.to_string(), self.ty()?));
                    k += 1;
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                }
            } else if self.eat("{") {
                is_struct = true;
                while !self.eat("}") {
                    self.skip_attrs()?;
                    if self.cfg_skip_elem() {
                        continue;
                    }
                    self.vis();
                    let f = self.ident()?;
                    self.expect(":")?;
                    fields.push((f, self.ty()?));
                    if !self.eat(",") {
                        self.expect("}")?;
                        break;
                    }
                }
            }
            let mut disc_at = None;
            if self.eat("=") {
                let at = self.i;
                disc_at = Some(at);
                let saved = self.no_struct;
                self.no_struct = false;
                let e = self.expr();
                self.no_struct = saved;
                match e.ok().and_then(|e| self.const_eval(&e)) {
                    Some(v) => next_discr = v as i64,
                    None => {
                        // a constant expression we cannot evaluate here (it may name a later variant): skip it,
                        // keep counting, and evaluate it once every variant is known (eval_discrs)
                        disc_failed = true;
                        self.i = at;
                        let mut depth = 0i32;
                        while !((self.is(",") || self.is("}")) && depth == 0) && self.peek() != &Tok::Eof {
                            match self.peek() {
                                Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                                Tok::P(")") | Tok::P("]") | Tok::P("}") => depth -= 1,
                                _ => {}
                            }
                            self.i += 1;
                        }
                    }
                }
            }
            if let Some(at) = disc_at {
                disc_exprs.push((variants.len(), self.t[at..self.i].to_vec()));
            }
            std::rc::Rc::make_mut(&mut self.enum_discr).insert(format!("{}::{}", name, v), next_discr);
            std::rc::Rc::make_mut(&mut self.enum_discr).insert(format!("Self::{}", v), next_discr);
            discrs.push(next_discr);
            next_discr += 1;
            variants.push((v, fields, is_struct));
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        if disc_failed {
            discrs = self.eval_discrs(&name, &variants, &disc_exprs, &discrs);
        }
        self.gparams.clear();
        if let (Some(dv), true) = (&default_variant, self.derives.iter().any(|d| d == "Default")) {
            // #[derive(Default)] with a #[default] unit variant: fn default() -> Self { Self::Variant }
            let st = if generics.is_empty() { Ty::Named(name.clone()) } else { Ty::App(name.clone(), generics.iter().map(|g| Ty::Param(g.clone())).collect()) };
            self.extra_funcs.push(Func {
                name: format!("{}::default", name),
                self_kind: None,
                owner: Some(name.clone()),
                params: vec![],
                ret: st.clone(),
                body: Block { stmts: vec![], tail: Some(Box::new(Expr::Var(format!("{}::{}", name, dv)))) },
                generics: generics.clone(),
                self_ty: Some(st),
                trait_name: Some("Default".into()),
                trait_args: vec![],
                fn_bounds: vec![],
                assoc_bounds: vec![],
                src_hash: {
                    use std::hash::{Hash, Hasher};
                    let mut h = std::collections::hash_map::DefaultHasher::new();
                    format!("derive Default {} {} {:?}", name, dv, generics).hash(&mut h);
                    h.finish()
                },
            });
        }
        Ok(Enum { discrs, copy: std::mem::take(&mut self.derives).iter().any(|d| d == "Copy"), name, generics, variants })
    }

    // `<'a, T: Bound + Other, U>` -> ["T", "U"]
    fn generics(&mut self) -> R<Vec<String>> {
        let mut v = Vec::new();
        self.last_gen.clear();
        // an item header starts fresh: a `>` left pending by an earlier (failed, retried) type parse is stale
        self.gt = false;
        if !self.eat("<") {
            return Ok(v);
        }
        loop {
            if self.eat(">") {
                break;
            }
            match self.peek().clone() {
                Tok::Lifetime(_) => self.i += 1,
                Tok::Ident(n) if n == "const" => {
                    self.i += 1;
                    let cn = self.ident()?;
                    v.push(cn.clone());
                    self.const_generics.insert(cn.clone());
                    self.expect(":")?;
                    let _ = self.ty()?;
                    let mut dflt = None;
                    if self.eat("=") {
                        let st = self.i;
                        while !self.is(",") && !self.is(">") {
                            self.i += 1;
                        }
                        if self.i == st + 1 {
                            dflt = match &self.t[st] {
                                Tok::Int(k) => Some(Ty::Named(format!("#{}", k.chars().take_while(|c| c.is_ascii_digit()).collect::<String>()))),
                                Tok::Ident(n) => Some(Ty::Param(n.clone())),
                                _ => None,
                            };
                        }
                    }
                    self.last_gen.push((cn.clone(), dflt));
                    if !self.eat(",") {
                        self.expect(">")?;
                        break;
                    }
                    continue;
                }
                Tok::Ident(n) => {
                    self.i += 1;
                    v.push(n.clone());
                    self.last_gen.push((n, None));
                }
                _ => return Err(self.err("expected a generic parameter")),
            }
            if self.is("=") {
                // a type default: `T = i32`
                self.i += 1;
                let st = self.i;
                // earlier parameters are in scope in a default (`T = [u8; N]`)
                let gp = self.gparams.len();
                self.gparams.extend(v.iter().cloned());
                let parsed = self.ty();
                self.gparams.truncate(gp);
                match parsed {
                    Ok(t) if self.is(",") || self.is(">") || self.gt => {
                        if let Some(l) = self.last_gen.last_mut() {
                            l.1 = Some(t);
                        }
                    }
                    _ => {
                        self.i = st - 1;
                        self.gt = false;
                    }
                }
            }
            let is_bound = self.is(":");
            // after a default that closed the list (`E = Error<I>>`), the next `=` is the alias's, not ours
            if !self.gt && (self.eat(":") || self.eat("=")) {
                // skip bounds / defaults up to the next top-level `,` or `>`
                let mut depth = 0i32;
                let param = v.last().cloned().unwrap_or_default();
                let mut want = is_bound;
                loop {
                    if depth == 0 && matches!(self.peek(), Tok::Ident(k) if k == "Fn" || k == "FnMut" || k == "FnOnce") && matches!(self.peek_at(1), Tok::P("(")) {
                        if let Some(n) = v.last() {
                            self.fn_bound_pos.push((n.clone(), self.i));
                        }
                    }
                    if depth == 0 && self.iter_bound_here() {
                        if let Some(n) = v.last() {
                            self.fn_bound_pos.push((n.clone(), self.i));
                        }
                    }
                    if depth == 1 && matches!(self.peek_at(1), Tok::P("=")) {
                        if let (Tok::Ident(a), Some(n)) = (self.peek().clone(), v.last()) {
                            self.assoc_bound_pos.push((n.clone(), a, self.i + 2));
                        }
                    }
                    if depth == 0 {
                        match self.peek().clone() {
                            Tok::P("+") => want = is_bound,
                            Tok::Ident(n) if want && n != "for" && n != "dyn" => {
                                let mut last = n;
                                while matches!(self.peek_at(1), Tok::P("::")) {
                                    if let Tok::Ident(m) = self.peek_at(2).clone() {
                                        last = m;
                                        self.i += 2;
                                    } else {
                                        break;
                                    }
                                }
                                if matches!(self.peek_at(1), Tok::P("<")) {
                                    BOUND_ARG_POS.with(|b| b.borrow_mut().push((param.clone(), last.clone(), self.i + 1)));
                                }
                                self.bounds.push((param.clone(), last));
                                want = false;
                            }
                            _ => {}
                        }
                    }
                    match self.peek() {
                        Tok::P("<") => depth += 1,
                        Tok::P("<<") => depth += 2, // `G: Parser<<F as Parser<I>>::Output>`
                        Tok::P(">") if depth == 0 => break,
                        Tok::P(">") => depth -= 1,
                        Tok::P(">>") if depth == 1 => {
                            // closes the bound's list and ours
                            self.i += 1;
                            self.gt = true;
                            break;
                        }
                        Tok::P(">>") => depth -= 2,
                        Tok::P(">=") if depth > 0 => depth -= 1, // `Item<'a>=&'a T`
                        Tok::P(",") if depth == 0 => break,
                        Tok::P("(") => depth += 1,
                        Tok::P(")") => depth -= 1,
                        Tok::Eof => return Err(self.err("unclosed generics")),
                        _ => {}
                    }
                    if self.gt && depth == 0 {
                        break;
                    }
                    self.i += 1;
                }
            }
            if self.gt {
                self.gt = false;
                break;
            }
            if !self.eat(",") {
                self.expect(">")?;
                break;
            }
        }
        Ok(v)
    }

    fn where_clause(&mut self) -> R<()> {
        if self.eat_kw("where") {
            // record `T: Trait + Trait` bounds on plain parameters
            let mut depth = 0i32;
            let mut param: Option<String> = None;
            let mut want = false;
            let mut at_start = true;
            let mut sq = 0i32; // [ ] depth: `[u8; N]: Bound`
            while !((self.is("{") || self.is(";")) && sq == 0 && depth <= 0) && self.peek() != &Tok::Eof {
                if self.is("{") {
                    // a const argument block inside a bound (`T: Has<{ ID }>`): not the body
                    self.i += 1 + tree_len(&self.t, self.i).saturating_sub(1);
                    continue;
                }
                match self.peek() {
                    Tok::P("[") => sq += 1,
                    Tok::P("]") => sq -= 1,
                    _ => {}
                }
                match self.peek().clone() {
                    Tok::P("<") | Tok::P("(") | Tok::P("[") => depth += 1,
                    Tok::P(">") | Tok::P(")") | Tok::P("]") => depth -= 1,
                    Tok::P(">>") => depth -= 2,
                    Tok::Ident(a) if depth == 1 && matches!(self.peek_at(1), Tok::P("=")) => {
                        if let Some(n) = &param {
                            self.assoc_bound_pos.push((n.clone(), a, self.i + 2));
                        }
                    }
                    Tok::P(",") if depth == 0 => {
                        param = None;
                        want = false;
                        at_start = true;
                        self.i += 1;
                        continue;
                    }
                    Tok::P("+") if depth == 0 && param.is_some() => want = true,
                    // `for<'a> ..` and `&'a T: Tr`: the bound still constrains T (a reference to it implements Tr)
                    Tok::Ident(k) if depth == 0 && at_start && k == "for" && matches!(self.peek_at(1), Tok::P("<")) => {
                        self.i += 2;
                        while !matches!(self.peek(), Tok::P(">") | Tok::Eof) {
                            self.i += 1;
                        }
                        self.i += 1;
                        continue;
                    }
                    Tok::P("&") if depth == 0 && at_start => {
                        self.i += 1;
                        while matches!(self.peek(), Tok::Lifetime(_)) || self.is_kw("mut") {
                            self.i += 1;
                        }
                        continue;
                    }
                    Tok::Ident(n) if depth == 0 && at_start && matches!(self.peek_at(1), Tok::P(":")) => {
                        param = Some(n);
                        want = true;
                        self.i += 2;
                        at_start = false;
                        continue;
                    }
                    Tok::Ident(_) if depth == 0 && self.iter_bound_here() => {
                        if let Some(n) = &param {
                            self.fn_bound_pos.push((n.clone(), self.i));
                        }
                    }
                    Tok::Ident(k) if depth == 0 && (k == "Fn" || k == "FnMut" || k == "FnOnce") && matches!(self.peek_at(1), Tok::P("(")) => {
                        if let Some(n) = &param {
                            self.fn_bound_pos.push((n.clone(), self.i));
                            self.bounds.push((n.clone(), k));
                        }
                        want = false;
                    }
                    Tok::Ident(n) if depth == 0 && want && n != "for" && n != "dyn" => {
                        let mut last = n;
                        while matches!(self.peek_at(1), Tok::P("::")) {
                            if let Tok::Ident(m) = self.peek_at(2).clone() {
                                last = m;
                                self.i += 2;
                            } else {
                                break;
                            }
                        }
                        if let Some(pn) = &param {
                            if matches!(self.peek_at(1), Tok::P("<")) {
                                BOUND_ARG_POS.with(|b| b.borrow_mut().push((pn.clone(), last.clone(), self.i + 1)));
                            }
                            self.bounds.push((pn.clone(), last));
                        }
                        want = false;
                    }
                    _ => {}
                }
                at_start = false;
                self.i += 1;
            }
        }
        Ok(())
    }

    fn func(&mut self, owner: Option<String>, outer: Vec<String>, self_ty: Option<Ty>) -> R<Func> {
        let (f, has_body) = self.func_sig_or_def(owner, outer, self_ty)?;
        if !has_body {
            return Err(self.err("function without a body"));
        }
        Ok(f)
    }

    fn func_sig_or_def(&mut self, owner: Option<String>, outer: Vec<String>, self_ty: Option<Ty>) -> R<(Func, bool)> {
        let fn_start = self.i;
        while self.is_kw("const") || self.is_kw("unsafe") || self.is_kw("extern") || self.is_kw("async") || self.is_kw("safe") || self.is_kw("default") {
            // async fn runs synchronously; .await is a no-op
            self.i += 1;
            if let Tok::Str(_) = self.peek() {
                self.i += 1;
            }
        }
        let tok_start = self.i;
        if !self.eat_kw("fn") {
            return Err(self.err("expected fn"));
        }
        let base = self.ident()?;
        // tracked: the attribute is on this fn, or on the trait method this one implements
        let target_features = TF_NEXT.with(|c| c.borrow_mut().take());
        let tracked = TRACK_NEXT.with(|c| c.replace(false)) || (owner.as_deref().map_or(false, |o| o != "Self") && TRACKED_DECLS.lock().unwrap().contains(&base));
        let tracked = tracked && TRACKED_DECLS.lock().unwrap().contains("#any");
        let def_pos = self.pos[fn_start.min(self.pos.len() - 1)];
        let bounds_mark = self.bounds.len();
        self.fn_bound_pos.clear();
        self.assoc_bound_pos.clear();
        let own = self.generics()?;
        let mut generics = outer.clone();
        generics.extend(own);
        let saved = std::mem::replace(&mut self.gparams, generics.clone());
        self.expect("(")?;
        let mut params = Vec::new();
        let mut self_kind = None;
        while !self.eat(")") {
            // `#[allow(unused_variables)] d: &Data`: attributes on a parameter change nothing flint does
            while self.is("#") && matches!(self.peek_at(1), Tok::P("[")) {
                self.i += 2;
                let mut depth = 1;
                while depth > 0 && self.i < self.t.len() {
                    match self.peek() {
                        Tok::P("[") => depth += 1,
                        Tok::P("]") => depth -= 1,
                        _ => {}
                    }
                    self.i += 1;
                }
            }
            if self.is(")") {
                continue;
            }
            // 2015 edition trait methods may leave a parameter unnamed (`fn read(r: &mut R, SampleFormat, n: u16)`):
            // no `:` at depth 0 before the parameter ends, and not a `self` form
            if !self.is_kw("self") && !self.is_kw("mut") && !self.is("&") && !self.is("...") && !self.is("..") && {
                let mut k = self.i;
                let mut d = 0i32;
                let mut colon = false;
                while k < self.t.len() {
                    match &self.t[k] {
                        Tok::P("(") | Tok::P("[") | Tok::P("<") | Tok::P("{") => d += 1,
                        Tok::P("<<") => d += 2,
                        Tok::P(")") | Tok::P("]") | Tok::P(">") | Tok::P("}") if d > 0 => d -= 1,
                        Tok::P(">>") if d > 0 => d -= 2,
                        Tok::P(",") | Tok::P(")") if d == 0 => break,
                        Tok::P(":") if d == 0 => { colon = true; break; }
                        Tok::Eof => break,
                        _ => {}
                    }
                    k += 1;
                }
                !colon
            } {
                let t = self.ty()?;
                let n = format!("__anon{}", params.len());
                params.push((Pat::Bind(n), t));
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
                continue;
            }
            if self.is("&") && matches!(self.peek_at(1), Tok::Lifetime(_)) {
                self.i += 1;
                self.i += 1;
                self.i -= 1;
                // `&'a self` / `&'a mut self`
                let save = self.i;
                self.i += 1;
                let m = self.eat_kw("mut");
                if self.eat_kw("self") {
                    self_kind = Some(if m { SelfKind::RefMut } else { SelfKind::Ref });
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                    continue;
                }
                self.i = save - 1;
            }
            if self.is("&") && matches!(self.peek_at(1), Tok::Ident(s) if s == "self") {
                self.i += 2;
                self_kind = Some(SelfKind::Ref);
            } else if self.is("&") && matches!(self.peek_at(1), Tok::Ident(s) if s == "mut") && matches!(self.peek_at(2), Tok::Ident(s) if s == "self") {
                self.i += 3;
                self_kind = Some(SelfKind::RefMut);
            } else if self.is_kw("self") || (self.is_kw("mut") && matches!(self.peek_at(1), Tok::Ident(s) if s == "self")) {
                self.eat_kw("mut");
                self.i += 1;
                self_kind = Some(SelfKind::Value);
                if self.eat(":") {
                    match self.ty()? {
                        Ty::Ref(i, m) => {
                            self_kind = Some(if m { SelfKind::RefMut } else { SelfKind::Ref });
                            if ptr_nest(&i) {
                                self.self_wrap = Some(*i);
                            }
                        }
                        Ty::Boxed(i) if !matches!(*i, Ty::Boxed(_) | Ty::Rc(_)) => self.self_box = true,
                        t if ptr_nest(&t) => self.self_wrap = Some(t),
                        _ => {}
                    }
                }
            } else if self.eat("...") {
                params.push((Pat::Wild, Ty::Never)); // C varargs marker
            } else {
                let p = self.pat()?;
                self.expect(":")?;
                {
                    params.push((p, self.ty()?));
                }
            }
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        // `-> impl Into<X>`: callers can only convert it, so the function returns the X its value converts to
        let into_ret = self.is("->") && matches!(self.peek_at(1), Tok::Ident(k) if k == "impl") && matches!(self.peek_at(2), Tok::Ident(k) if k == "Into") && matches!(self.peek_at(3), Tok::P("<")) && {
            let save = self.i;
            self.i += 3;
            let ok = matches!(self.type_args().as_deref(), Ok([_])) && !self.is("+");
            self.i = save;
            ok
        };
        let ret = if into_ret {
            self.i += 3;
            Ok(self.type_args()?.remove(0))
        } else {
            self.in_ret = true;
            let r = if self.eat("->") { self.ty() } else { Ok(Ty::Unit) };
            self.in_ret = false;
            r
        };
        let ret = ret?;
        generics.extend(self.impl_params.drain(..));
        self.where_clause()?;
        let mut fn_bounds = Vec::new();
        for (n, pos) in std::mem::take(&mut self.fn_bound_pos) {
            let save = self.i;
            self.i = pos;
            if self.iter_bound_here() {
                // `Iterator<Item = X>`: recorded as an iterator object of X
                self.i += 4;
                if let Ok(t) = self.ty() {
                    if self.is(">") || self.is(">>") || self.gt {
                        fn_bounds.push((n, Ty::App("FlIter".into(), vec![t])));
                    }
                }
                self.gt = false;
            } else if let Ok(t) = self.fn_sig_ty(true) {
                fn_bounds.push((n, t));
            }
            self.i = save;
        }
        let mut bound_args = Vec::new();
        for (n, tr, pos) in BOUND_ARG_POS.with(|b| std::mem::take(&mut *b.borrow_mut())) {
            // parsed from a copy of the argument list: parsing in place could split a `>>` token
            let mut depth = 0i32;
            let mut toks = Vec::new();
            for t in self.t.iter().skip(pos) {
                match t {
                    Tok::P("<") => depth += 1,
                    Tok::P(">") => depth -= 1,
                    Tok::P(">>") if depth == 1 => {
                        toks.push(Tok::P(">"));
                        depth = 0;
                        break;
                    }
                    Tok::P(">>") => depth -= 2,
                    Tok::P("{") | Tok::P(";") | Tok::Eof => break,
                    _ => {}
                }
                if depth == 0 {
                    toks.push(t.clone());
                    break;
                }
                toks.push(t.clone());
            }
            if depth != 0 || toks.first() != Some(&Tok::P("<")) {
                continue;
            }
            let mut sp = self.sub_parser(&toks);
            if let Ok(a) = sp.type_args() {
                if !a.is_empty() && !a.iter().any(|t| matches!(t, Ty::Var(_))) {
                    bound_args.push((n, tr, a));
                }
            }
        }
        let mut assoc_bounds = Vec::new();
        let mut abs = std::mem::take(&mut self.assoc_bound_pos);
        abs.extend(self.impl_assoc_bounds.iter().cloned());
        for (n, a, pos) in abs {
            let save = self.i;
            self.i = pos;
            if let Ok(t) = self.ty() {
                assoc_bounds.push((n, a, t));
            }
            self.gt = false;
            self.i = save;
        }
        let name = match &owner {
            Some(o) => format!("{}::{}", o, base),
            None => base.clone(),
        };
        let disp_base = base.split("__in").next().unwrap_or(&base).to_string();
        if !self.scope_path.is_empty() {
            let full = format!("{}::{}", self.scope_path.join("::"), disp_base);
            ITEM_TYPE_PATH.lock().unwrap().entry(name.clone()).or_insert(full);
        }
        if !bound_args.is_empty() {
            BOUND_ARGS.lock().unwrap().insert(name.clone(), bound_args);
        }
        let own_bounds = self.bounds.split_off(bounds_mark);
        if own_bounds.iter().any(|(p, t)| p == "Self" && t == "Sized") {
            SIZED_SELF.lock().unwrap().insert(name.clone());
        }
        let all_bounds: Vec<(String, String)> = self.bounds.iter().chain(own_bounds.iter()).filter(|(p, _)| generics.contains(p)).cloned().collect();
        if !all_bounds.is_empty() {
            self.fn_bounds.insert(name.clone(), all_bounds);
        }
        let has_body = !self.eat(";");
        let saved_fhm = self.fn_has_macro;
        let saved_vs = std::mem::take(&mut self.var_scopes);
        if has_body {
            let bend = (self.i + tree_len(&self.t, self.i)).min(self.t.len());
            self.fn_has_macro = self.t[self.i..bend].iter().any(|tk| matches!(tk, Tok::Ident(w) if w == "macro_rules"));
        } else {
            self.fn_has_macro = false;
        }
        let was_tracked = IN_TRACKED.with(|c| c.replace(tracked));
        let pushed_scope = if has_body {
            let seg = if self.scope_path.is_empty() {
                ITEM_TYPE_PATH.lock().unwrap().get(&name).cloned().unwrap_or_else(|| disp_base.clone())
            } else {
                disp_base
            };
            self.scope_path.push(seg);
            true
        } else {
            false
        };
        let body = if has_body { self.block() } else { Ok(Block { stmts: vec![], tail: None }) };
        if pushed_scope {
            self.scope_path.pop();
        }
        IN_TRACKED.with(|c| c.set(was_tracked));
        self.fn_has_macro = saved_fhm;
        self.var_scopes = saved_vs;
        let mut body = body?;
        if tracked && has_body {
            // the caller's location (this definition when the call did not pass one: a fn pointer, a trait object)
            body.stmts.insert(0, Stmt::Let(Pat::Bind("__caller_loc".into()), None, Some(Expr::Macro("__caller".into(), vec![location_lit(def_pos)]))));
        } else if tracked && !has_body {
            body.stmts.push(Stmt::Expr(location_lit(def_pos)));
        }
        if into_ret && has_body {
            body = Block { stmts: vec![], tail: Some(Box::new(Expr::Call("__into_ret".into(), vec![], vec![Expr::Block(body)]))) };
        }
        self.gparams = saved;
        let src_hash = {
            use std::hash::{Hash, Hasher};
            let mut h = FastHasher::default();
            self.t[tok_start..self.i].hash(&mut h);
            h.finish()
        };
        if let Some(tf) = target_features {
            TARGET_FEATURES.lock().unwrap().insert(name.clone(), tf);
        }
        if NAKED_NEXT.with(|c| c.replace(false)) {
            NAKED_FNS.lock().unwrap().insert(name.clone());
        }
        Ok((Func { name, self_kind, owner, params, ret, body, generics, self_ty, trait_name: None, trait_args: vec![], fn_bounds, assoc_bounds, src_hash }, has_body))
    }

    // ---- patterns
    pub fn pat(&mut self) -> R<Pat> {
        self.eat("|");
        let first = self.pat1()?;
        if self.is("|") {
            let mut v = vec![first];
            while self.eat("|") {
                v.push(self.pat1()?);
            }
            return Ok(Pat::Or(v));
        }
        Ok(first)
    }

    // the expansion of a pattern macro spliced at i: one pattern (possibly an or-pattern)
    fn pat_in_parens_expansion(&mut self) -> R<Pat> {
        self.pat()
    }

    fn lit_pat_expr(&mut self) -> R<Option<Expr>> {
        let neg = self.is("-") && matches!(self.peek_at(1), Tok::Int(_) | Tok::Float(_));
        if neg {
            self.i += 1;
        }
        let e = match self.peek().clone() {
            Tok::Int(s) => Expr::Int(s),
            Tok::Float(s) => Expr::Float(s),
            Tok::Char(c) => Expr::Char(c),
            Tok::Str(s) | Tok::DocStr(s) => Expr::Str(s),
            Tok::ByteStr(s) => Expr::Ref(false, Box::new(Expr::Array(s.chars().map(|b| Expr::Int(format!("{}u8", b as u32))).collect()))),
            Tok::Ident(s) if s == "true" => Expr::Bool(true),
            Tok::Ident(s) if s == "false" => Expr::Bool(false),
            _ => return Ok(None),
        };
        self.i += 1;
        Ok(Some(if neg { Expr::Un("-", Box::new(e)) } else { e }))
    }

    fn pat1(&mut self) -> R<Pat> {
        // `::core::option::Option::Some(x)`: a path from the crate root, the same path without the leading `::`
        if self.is("::") && matches!(self.peek_at(1), Tok::Ident(_)) {
            self.i += 1;
        }
        if matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::P("!") {
            // a macro in pattern position
            if matches!(self.peek(), Tok::Ident(n) if self.macros.contains_key(n)) {
                self.expand_at(false)?;
                let start = self.i;
                let _ = start;
                return self.pat_in_parens_expansion();
            }
            if self.builtin_lit_macro()? {
                return self.pat1();
            }
        }
        if self.eat("&") {
            self.eat_kw("mut");
            return Ok(Pat::Ref(Box::new(self.pat1()?)));
        }
        if self.eat("&&") {
            self.eat_kw("mut");
            return Ok(Pat::Ref(Box::new(Pat::Ref(Box::new(self.pat1()?)))));
        }
        if (self.is("..=") || self.is("..")) && !matches!(self.peek_at(1), Tok::P(",") | Tok::P(")") | Tok::P("]") | Tok::P("|") | Tok::P("=>") | Tok::P("}")) {
            // a half-open range pattern: ..=hi / ..hi
            let incl = self.is("..=");
            self.i += 1;
            let hi = match self.lit_pat_expr()? {
                Some(h) => h,
                None => {
                    let mut h = self.ident()?;
                    while self.eat("::") {
                        h = format!("{}::{}", h, self.ident()?);
                    }
                    Expr::Var(h)
                }
            };
            return Ok(Pat::Range(Box::new(Expr::Var("..".into())), Box::new(hi), incl));
        }
        if let Some(lo) = self.lit_pat_expr()? {
            if self.is("..=") || self.is("...") || self.is("..") {
                let incl = !self.is("..");
                self.i += 1;
                let hi = match self.lit_pat_expr()? {
                    Some(h) => h,
                    None if matches!(self.peek(), Tok::P("=>") | Tok::P(",") | Tok::P(")") | Tok::P("]") | Tok::P("|") | Tok::P("}")) || self.is_kw("if") => Expr::Var("..".into()),
                    None => {
                        let mut h = self.ident()?;
                        while self.eat("::") {
                            h = format!("{}::{}", h, self.ident()?);
                        }
                        Expr::Var(h)
                    }
                };
                return Ok(Pat::Range(Box::new(lo), Box::new(hi), incl));
            }
            return Ok(Pat::Lit(Box::new(lo)));
        }
        if self.eat("(") {
            let mut v = Vec::new();
            let mut comma = false;
            while !self.eat(")") {
                if self.eat("..") {
                    v.push(Pat::Rest(None));
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                    comma = true;
                    continue;
                }
                v.push(self.pat()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
                comma = true;
            }
            // `(p)` is just p; `(p,)` is a one-element tuple
            return Ok(if v.len() == 1 && !comma && !matches!(v[0], Pat::Rest(None)) { v.pop().unwrap() } else { Pat::Tuple(v) });
        }
        if self.is("<") || self.is("<<") {
            // <T as Trait>::CONST / <Self>::Variant
            let e = self.primary()?;
            return Ok(match e {
                Expr::Var(n) => {
                    if self.is("(") {
                        let mut v = Vec::new();
                        self.i += 1;
                        while !self.eat(")") {
                            v.push(self.pat()?);
                            if !self.eat(",") {
                                self.expect(")")?;
                                break;
                            }
                        }
                        Pat::Variant(n, v)
                    } else {
                        Pat::Variant(n, vec![])
                    }
                }
                _ => return Err(self.err("unsupported qualified path pattern")),
            });
        }
        if self.eat("[") {
            let mut v = Vec::new();
            while !self.eat("]") {
                if self.eat("..") {
                    v.push(Pat::Rest(None));
                } else if {
                    // [ref mut] name @ ..
                    let mut k = 0;
                    while matches!(self.peek_at(k), Tok::Ident(s) if s == "ref" || s == "mut") {
                        k += 1;
                    }
                    matches!(self.peek_at(k), Tok::Ident(_)) && matches!(self.peek_at(k + 1), Tok::P("@")) && matches!(self.peek_at(k + 2), Tok::P("..")) && matches!(self.peek_at(k + 3), Tok::P(",") | Tok::P("]"))
                } {
                    let shared_ref = self.is_kw("ref") && !matches!(self.peek_at(1), Tok::Ident(s) if s == "mut");
                    let mut_ref = self.is_kw("ref") && matches!(self.peek_at(1), Tok::Ident(s) if s == "mut");
                    while self.is_kw("ref") || self.is_kw("mut") {
                        self.i += 1;
                    }
                    let n = self.ident()?;
                    self.i += 2;
                    // `ref rest @ ..` / `ref mut rest @ ..` bind a reference to the subslice/subarray
                    v.push(Pat::Rest(Some(if mut_ref { format!("&mut {}", n) } else if shared_ref { format!("&{}", n) } else { n })));
                } else {
                    v.push(self.pat()?);
                }
                if !self.eat(",") {
                    self.expect("]")?;
                    break;
                }
            }
            return Ok(Pat::Slice(v));
        }
        let mut name = self.ident()?;
        if name == "_" {
            return Ok(Pat::Wild);
        }
        if name == "ref" {
            let m = self.eat_kw("mut");
            name = self.ident()?;
            if !self.eat("@") {
                return Ok(Pat::RefBind(name, m));
            }
            // `ref [mut] x @ P`: At whose name carries the borrow ("&x" / "&mut x")
            let inner = self.pat1()?;
            return Ok(Pat::At(format!("{}{}", if m { "&mut " } else { "&" }, name), Box::new(inner)));
        }
        if name == "mut" {
            name = self.ident()?;
            if self.eat("@") {
                let inner = self.pat1()?;
                return Ok(Pat::At(name, Box::new(inner)));
            }
            return Ok(Pat::Bind(name));
        }
        if name == "Self" {
            name = self.self_name.clone().ok_or_else(|| self.err("Self outside impl"))?;
        }
        let mut alias_of = None;
        if self.is("{") || self.is("::") || self.is("(") {
            if let Some(n) = self.alias_head(&name) {
                alias_of = Some(name.clone());
                name = n;
            }
        }
        while self.eat("::") {
            if self.is("<") {
                let mut ta = self.type_args()?;
                // through `type Alias<U> = S<U, char>`: the alias's arguments in S's places
                if let Some(an) = &alias_of {
                    if let (Some(Ty::App(sn, aargs)), Some(ap)) = (self.aliases.get(an).cloned(), self.alias_params.get(an).cloned()) {
                        if sn == name {
                            let m: HashMap<String, Ty> = ap.iter().cloned().enumerate().map(|(k, p)| (p, ta.get(k).cloned().unwrap_or(Ty::Var(u32::MAX)))).collect();
                            ta = aargs.iter().map(|a| subst_params(a, &m)).collect();
                        }
                    }
                }
                PAT_TARGS.with(|p| *p.borrow_mut() = Some((name.clone(), ta)));
                continue;
            }
            name = format!("{}::{}", name, self.ident()?);
        }
        // `Alias::Variant` through a type alias
        if let Some((head, rest)) = name.split_once("::") {
            if let Some(at) = self.aliases.get(head) {
                let k = type_key(at);
                if !k.starts_with("__") && k != head {
                    name = format!("{}::{}", k.rsplit("::").next().unwrap(), rest);
                }
            }
        }
        if self.is("..=") || self.is("...") || self.is("..") {
            // CONST..=hi / i32::MIN..=-1 / CONST..
            let incl = !self.is("..");
            self.i += 1;
            let hi = match self.lit_pat_expr()? {
                Some(h) => h,
                // `CONST.. =>`: open above
                None if matches!(self.peek(), Tok::P("=>") | Tok::P(",") | Tok::P(")") | Tok::P("]") | Tok::P("|") | Tok::P("}")) || self.is_kw("if") => Expr::Var("..".into()),
                None => {
                    let mut h = self.ident()?;
                    while self.eat("::") {
                        h = format!("{}::{}", h, self.ident()?);
                    }
                    Expr::Var(h)
                }
            };
            return Ok(Pat::Range(Box::new(Expr::Var(name)), Box::new(hi), incl));
        }
        if self.eat("(") {
            let mut v = Vec::new();
            while !self.eat(")") {
                if self.eat("..") {
                    v.push(Pat::Rest(None));
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                    continue;
                }
                v.push(self.pat()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            return Ok(Pat::Variant(name, v));
        }
        if self.is("{") {
            self.i += 1;
            let mut fs = Vec::new();
            let mut rest = false;
            while !self.eat("}") {
                if self.eat("..") {
                    rest = true;
                    self.expect("}")?;
                    break;
                }
                let is_ref = self.eat_kw("ref");
                let is_mut = self.eat_kw("mut");
                let f = match self.peek().clone() {
                    Tok::Int(k) => {
                        self.i += 1;
                        k
                    }
                    _ => self.ident()?,
                };
                let p = if self.eat(":") { self.pat()? } else if is_ref { Pat::RefBind(f.clone(), is_mut) } else { Pat::Bind(f.clone()) };
                fs.push((f, p));
                if !self.eat(",") {
                    self.expect("}")?;
                    break;
                }
            }
            return Ok(Pat::Struct(name, fs, rest));
        }
        if self.eat("@") {
            let inner = self.pat1()?;
            return Ok(Pat::At(name, Box::new(inner)));
        }
        // a bare path or an uppercase name is a unit variant / const (None, Color::Red), else a binding
        if name.contains("::") || name.chars().next().map_or(false, |c| c.is_ascii_uppercase()) {
            return Ok(Pat::Variant(name, vec![]));
        }
        Ok(Pat::Bind(name))
    }

    // functions declared directly in the `mod` block opening at `open` whose names are declared elsewhere too
    // are named by their module path (`m::f`): calls `m::f()` from outside resolve to them, and references
    // inside the module are rewritten to the qualified name
    fn qualify_mod_fns(&mut self, open: usize) {
        let close = open + tree_len(&self.t, open) - 1;
        let mut names = Vec::new();
        let mut types = Vec::new();
        let mut depth = 0i32;
        for k in open..close {
            match &self.t[k] {
                Tok::P("{") | Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P("}") | Tok::P(")") | Tok::P("]") => depth -= 1,
                Tok::Ident(kw) if depth == 1 && ((matches!(kw.as_str(), "struct" | "enum" | "union") && matches!(self.t.get(k + 2), Some(Tok::P("{") | Tok::P("<") | Tok::P("(") | Tok::P(";")))) || (matches!(kw.as_str(), "static" | "const") && self.t.get(k + 2) == Some(&Tok::P(":")))) => {
                    // a type whose name is declared elsewhere too (or already, by an earlier macro expansion)
                    if let Some(Tok::Ident(n)) = self.t.get(k + 1) {
                        if (self.dup_items.contains(n) || self.seen_types.contains(n)) && !types.contains(n) {
                            types.push(n.clone());
                        }
                    }
                }
                Tok::Ident(kw) if depth == 1 && kw == "fn" => {
                    if let Some(Tok::Ident(n)) = self.t.get(k + 1) {
                        if (self.dup_items.contains(n) || self.seen_types.contains(n)) && !names.contains(n) && !n.contains("::") {
                            names.push(n.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        let path = self.mod_names.join("::");
        // nested `mod` blocks are qualified on their own
        let mut skip = vec![false; close - open];
        for k in open + 1..close {
            if self.t[k] == Tok::Ident("mod".into()) && matches!(self.t.get(k + 1), Some(Tok::Ident(_))) && self.t.get(k + 2) == Some(&Tok::P("{")) {
                let e = k + 2 + tree_len(&self.t, k + 2);
                for x in k..e.min(close) {
                    skip[x - open] = true;
                }
            }
        }
        for n in types {
            self.renames += 1;
            let new = format!("{}__in{}", n, self.renames);
            let modname = self.mod_names.last().cloned().unwrap_or_default();
            for k in open..close {
                if skip[k - open] || self.t[k] != Tok::Ident(n.clone()) {
                    continue;
                }
                let prev = &self.t[k - 1];
                let next = self.t.get(k + 1).cloned().unwrap_or(Tok::Eof);
                let self_path = *prev == Tok::P("::") && matches!(self.t.get(k.wrapping_sub(2)), Some(Tok::Ident(x)) if x == "self" || x == "Self");
                if (matches!(prev, Tok::P(".") | Tok::P("::") | Tok::P("$")) && !self_path) || next == Tok::P("!") || (next == Tok::P(":") && !matches!(prev, Tok::Ident(kw) if kw == "struct" || kw == "static" || kw == "const" || kw == "mut")) {
                    continue;
                }
                self.t[k] = Tok::Ident(new.clone());
            }
            // `modname::Name` elsewhere names the renamed type
            let mut k = 0;
            while k + 2 < self.t.len() {
                if self.t[k] == Tok::Ident(modname.clone()) && self.t[k + 1] == Tok::P("::") && self.t[k + 2] == Tok::Ident(n.clone()) && (k < open || k >= close) {
                    self.t.splice(k..k + 3, [Tok::Ident(new.clone())]);
                    let p = self.pos[k];
                    self.pos.splice(k..k + 3, [p]);
                }
                k += 1;
            }
        }
        if names.is_empty() {
            return;
        }
        for n in names {
            let new = format!("{}::{}", path, n);
            // a block inside the module that declares its own item `n` shadows the module's `n` in all of that block
            let mut shadow = vec![false; close - open];
            let mut stack: Vec<usize> = Vec::new();
            for k in open + 1..close {
                match &self.t[k] {
                    Tok::P("{") => stack.push(k),
                    Tok::P("}") => {
                        stack.pop();
                    }
                    // a `let` binding of the same name: a local value shadows the item from there to the block's end
                    // (also `let (a, n)`, `if let Some(n) =`, `while let`: a binding anywhere in the pattern)
                    Tok::Ident(kw) if !stack.is_empty() && kw == "let" && {
                        let mut j = k + 1;
                        let mut d = 0i32;
                        let mut bound = false;
                        while j < close {
                            match &self.t[j] {
                                Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                                Tok::P(")") | Tok::P("]") | Tok::P("}") => d -= 1,
                                Tok::P("=") | Tok::P(";") if d <= 0 => break,
                                Tok::Ident(x) if *x == n && !matches!(self.t[j - 1], Tok::P("::") | Tok::P(".")) && !matches!(self.t.get(j + 1), Some(Tok::P("(") | Tok::P("::") | Tok::P("{") | Tok::P("!"))) => bound = true,
                                _ => {}
                            }
                            if d < 0 {
                                break;
                            }
                            j += 1;
                        }
                        bound
                    } => {
                        let b = *stack.last().unwrap();
                        let e = b + tree_len(&self.t, b);
                        for x in k..e.min(close) {
                            shadow[x - open] = true;
                        }
                    }
                    Tok::Ident(kw) if !stack.is_empty() && matches!(kw.as_str(), "fn" | "static" | "const") && self.t.get(k + 1) == Some(&Tok::Ident(n.clone())) && !matches!(self.t[k - 1], Tok::P("$")) => {
                        let b = *stack.last().unwrap();
                        // only an item directly in that block (not inside parentheses or brackets of an expression)
                        let mut d = 0i32;
                        let direct = (b + 1..k).all(|x| {
                            match &self.t[x] {
                                Tok::P("{") | Tok::P("(") | Tok::P("[") => d += 1,
                                Tok::P("}") | Tok::P(")") | Tok::P("]") => d -= 1,
                                _ => {}
                            }
                            true
                        }) && d == 0;
                        if direct {
                            let e = b + tree_len(&self.t, b);
                            for x in b..e.min(close) {
                                shadow[x - open] = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
            for k in open..close {
                if skip[k - open] || shadow[k - open] {
                    continue;
                }
                if self.t[k] == Tok::Ident(n.clone()) {
                    let prev = &self.t[k - 1];
                    let next = self.t.get(k + 1).cloned().unwrap_or(Tok::Eof);
                    let self_path = *prev == Tok::P("::") && matches!(self.t.get(k.wrapping_sub(2)), Some(Tok::Ident(x)) if x == "self");
                    if (matches!(prev, Tok::P(".") | Tok::P("::") | Tok::P("$")) && !self_path) || next == Tok::P("!") || next == Tok::P(":") {
                        continue;
                    }
                    self.t[k] = Tok::Ident(new.clone());
                }
            }
        }
    }

    // items declared directly in the block at i (a `{`) whose names are declared elsewhere too get a unique
    // name within the block, so hoisting them to the top level does not clash
    fn rename_block_items(&mut self) {
        let all = self.macro_block;
        if self.t.get(self.i + 1) != Some(&Tok::P("{")) {
            self.macro_block = false; // `{ { items } }`: the flag carries to the inner block
        }
        if self.dup_items.is_empty() && !all {
            return;
        }
        let open = self.i;
        let close = open + tree_len(&self.t, open) - 1;
        let mut names = Vec::new();
        let mut depth = 0i32;
        let mut k = open;
        while k < close {
            match &self.t[k] {
                Tok::P("{") | Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P("}") | Tok::P(")") | Tok::P("]") => depth -= 1,
                Tok::Ident(kw) if depth == 1 && matches!(kw.as_str(), "fn" | "struct" | "enum" | "union" | "trait" | "static" | "const") => {
                    let after = self.t.get(k + 2).cloned().unwrap_or(Tok::Eof);
                    let is_item = match kw.as_str() {
                        "union" => matches!(after, Tok::P("{") | Tok::P("<")),
                        "type" => matches!(after, Tok::P("=") | Tok::P("<")),
                        "static" | "const" => after == Tok::P(":"),
                        _ => true,
                    };
                    if !is_item {
                        k += 1;
                        continue;
                    }
                    if let Some(Tok::Ident(n)) = self.t.get(k + 1) {
                        // a macro-expanded block's items stay visible to the enclosing scope (macros are not
                        // hygienic for items), unless an earlier expansion already declared the name
                        let again = all && !self.seen_types.insert(n.clone());
                        if (again || self.dup_items.contains(n)) && !names.contains(n) && self.t[k - 1] != Tok::P("$") && !(kw == "const" && n == "fn") && !(matches!(kw.as_str(), "const" | "static") && matches!(self.t[k - 1], Tok::P("*") | Tok::P("&"))) {
                            names.push(n.clone());
                        }
                    }
                }
                _ => {}
            }
            k += 1;
        }
                for n in names {
            self.renames += 1;
            let new = format!("{}__in{}", n, self.renames);
            for k in open..close {
                if self.t[k] == Tok::Ident(n.clone()) {
                    let prev = &self.t[k - 1];
                    let next = self.t.get(k + 1).cloned().unwrap_or(Tok::Eof);
                    if matches!(prev, Tok::P(".") | Tok::P("::") | Tok::P("$")) || next == Tok::P("!") || (next == Tok::P(":") && !matches!(prev, Tok::Ident(kw) if kw == "static" || kw == "const")) {
                        continue;
                    }
                    self.t[k] = Tok::Ident(new.clone());
                }
            }
        }
    }

    fn lookup_var_scope(&self, name: &str) -> Option<String> {
        for sc in self.var_scopes.iter().rev() {
            if let Some(v) = sc.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    fn rename_pat_with(&mut self, p: &mut Pat, assigned: &mut HashMap<String, String>) {
        let mut fresh_for = |n: &mut String| {
            if n == "_" || n.contains("__h") || n.contains("__s") {
                return;
            }
            let mapped = assigned.entry(n.clone()).or_insert_with(|| {
                self.var_seq += 1;
                format!("{}__s{}", n, self.var_seq)
            }).clone();
            if let Some(sc) = self.var_scopes.last_mut() {
                sc.insert(n.clone(), mapped.clone());
            }
            *n = mapped;
        };
        match p {
            Pat::Bind(n) | Pat::RefBind(n, _) => fresh_for(n),
            Pat::Rest(Some(n)) => fresh_for(n),
            Pat::At(n, inner) => {
                fresh_for(n);
                self.rename_pat_with(inner, assigned);
            }
            Pat::Ref(inner) => self.rename_pat_with(inner, assigned),
            Pat::Tuple(ps) | Pat::Slice(ps) | Pat::Variant(_, ps) | Pat::Or(ps) => {
                for q in ps {
                    self.rename_pat_with(q, assigned);
                }
            }
            Pat::Struct(_, fs, _) => {
                for (_, q) in fs {
                    self.rename_pat_with(q, assigned);
                }
            }
            _ => {}
        }
    }

    fn rename_pat(&mut self, p: &mut Pat) {
        if self.fn_has_macro && !self.var_scopes.is_empty() {
            let mut assigned = HashMap::new();
            self.rename_pat_with(p, &mut assigned);
        }
    }

    fn block(&mut self) -> R<Block> {
        // local type aliases and renamed imports are scoped to the block
        let saved_aliases = self.aliases.clone();
        if self.fn_has_macro {
            self.var_scopes.push(HashMap::new());
        }
        let r = self.block_inner().map(collect_target_from_later_let);
        if self.fn_has_macro {
            self.var_scopes.pop();
        }
        self.aliases = saved_aliases;
        r
    }

    fn block_inner(&mut self) -> R<Block> {
        if self.is("{") {
            self.rename_block_items();
        }
        self.expect("{")?;
        let saved = self.no_struct;
        self.no_struct = false;
        let mut stmts = Vec::new();
        let mut tail = None;
        loop {
            if self.eat("}") {
                break;
            }
            if self.eat(";") {
                continue;
            }
            self.skip_attrs()?;
            if self.is(";") || self.is("}") {
                // an inner attribute (`#![allow(..)]`) followed by an empty statement or the block's end
                continue;
            }
            if self.eat("}") {
                break;
            }
            // an empty statement after attributes (`#![allow(..)] ;`, as rustc's expanded output prints it)
            if self.is(";") && !self.cfg_off {
                self.i += 1;
                continue;
            }
            if std::mem::take(&mut self.cfg_off) {
                // a configured-out statement: an if / match / loop chain spans several braces
                let at = self.i;
                if self.block_like_start() && !self.is("{") && self.block_like_expr().is_ok() {
                    self.eat(";");
                    continue;
                }
                self.i = at;
                self.skip_item();
                continue;
            }
            if self.eat_kw("let") {
                PAT_TARGS.with(|p| *p.borrow_mut() = None);
                let mut pat = self.pat()?;
                let mut t = if self.eat(":") { Some(self.ty()?) } else { None };
                // `let S::<A>(x, y) = ..`: the pattern's type arguments give the value's type
                if t.is_none() {
                    if let (Some((pn, ta)), Pat::Variant(n, _) | Pat::Struct(n, _, _)) = (PAT_TARGS.with(|p| p.borrow_mut().take()), &pat) {
                        if pn == *n && self.struct_names.contains(n) && !ta.is_empty() && !ta.iter().any(|x| matches!(x, Ty::Var(_))) {
                            t = Some(Ty::App(pn, ta));
                        }
                    }
                }
                let init = if self.eat("=") { Some(self.expr()?) } else { None };
                if self.eat_kw("else") {
                    let els = self.block()?;
                    self.expect(";")?;
                    self.rename_pat(&mut pat);
                    stmts.push(Stmt::LetElse(pat, t, init.ok_or_else(|| self.err("let-else needs a value"))?, els));
                    continue;
                }
                self.expect(";")?;
                self.rename_pat(&mut pat);
                stmts.push(Stmt::Let(pat, t, init));
                continue;
            }
            if self.is_kw("use") {
                self.i += 1;
                let mut out = Vec::new();
                self.use_tree(String::new(), &mut out);
                self.eat(";");
                self.local_uses.extend(out);
                continue;
            }
            if self.is_kw("macro_rules") && matches!(self.peek_at(1), Tok::P("!")) {
                self.macro_def()?;
                continue;
            }
            if self.is_kw("type") && matches!(self.peek_at(1), Tok::Ident(_)) && matches!(self.peek_at(2), Tok::P("=")) {
                // a local type alias: known from here on
                self.i += 1;
                let n = self.ident()?;
                self.expect("=")?;
                let t = self.ty()?;
                self.expect(";")?;
                std::rc::Rc::make_mut(&mut self.aliases).insert(n.clone(), t);
                std::rc::Rc::make_mut(&mut self.alias_params).insert(n, vec![]);
                continue;
            }
            // a statement-position macro whose expansion declares items or `let` bindings: its statements belong to this block
            if matches!(self.peek(), Tok::Ident(n) if self.macros.contains_key(n)) && self.peek_at(1) == &Tok::P("!") && matches!(self.peek_at(2), Tok::P("(") | Tok::P("[") | Tok::P("{")) {
                let start = self.i;
                let inv = 2 + tree_len(&self.t, start + 2);
                let saved_t: Vec<Tok> = self.t[start..start + inv].to_vec();
                let saved_p: Vec<usize> = self.pos[start..start + inv].to_vec();
                let saved_exp = self.expansions;
                let before = self.t.len();
                if self.expand_at(false).is_ok() {
                    let n_out = self.t.len() + inv - before;
                    let first = self.t.get(start).cloned();
                    let mut declares = n_out > 0 && matches!(&first, Some(Tok::Ident(k)) if matches!(k.as_str(), "let" | "fn" | "struct" | "enum" | "impl" | "trait" | "static" | "const" | "use" | "macro_rules"));
                    if !declares && n_out > 0 && matches!(self.t.get(start + n_out), Some(Tok::P(";") | Tok::P("}"))) {
                        let mut d = 0i32;
                        for tk in &self.t[start..start + n_out] {
                            match tk {
                                Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                                Tok::P(")") | Tok::P("]") | Tok::P("}") => d -= 1,
                                Tok::Ident(k) if d == 0 && matches!(k.as_str(), "let" | "macro_rules" | "fn" | "struct" | "enum" | "impl" | "trait" | "static" | "const" | "use") => {
                                    declares = true;
                                    break;
                                }
                                _ => {}
                            }
                        }
                    }
                    if declares {
                        continue;
                    }
                    self.t.splice(start..start + n_out, saved_t);
                    self.pos.splice(start..start + n_out, saved_p);
                    self.expansions = saved_exp;
                }
                self.i = start;
            }
            if self.item_starts_here() {
                self.hoist_item();
                continue;
            }
            let brace_macro = matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::P("!")) && matches!(self.peek_at(2), Tok::P("{"));
            // a braced macro call in statement position is a statement of its own too (`m! {} |x| x`)
            let block_like = self.block_like_start() || brace_macro;
            // a block-like expression statement ends at its closing brace (`match x {} (a, b)` is two
            // statements) unless a method call or `?` follows
            let e = if block_like { self.block_like_expr()? } else { self.expr()? };
            let block_like = block_like || brace_macro;
            if self.eat(";") {
                stmts.push(Stmt::Expr(e));
            } else if self.is("}") {
                tail = Some(Box::new(e));
            } else if block_like {
                stmts.push(Stmt::Expr(e));
            } else {
                return Err(self.err("expected ';' or '}'"));
            }
        }
        self.no_struct = saved;
        let mut b = Block { stmts, tail };
        debug_fields_block(&mut b);
        Ok(b)
    }

    pub fn expr(&mut self) -> R<Expr> {
        self.assign()
    }

    // is there a `let` in the condition starting here (an `if let` or a let chain), before its block?
    fn let_chain_ahead(&self) -> bool {
        let mut k = self.i;
        let mut depth = 0i32;
        while k < self.t.len() {
            match &self.t[k] {
                Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P(")") | Tok::P("]") => {
                    depth -= 1;
                    if depth < 0 {
                        return false;
                    }
                }
                Tok::P("{") if depth == 0 => {
                    // `match x { .. } && let ..`: a brace group the condition continues after is part of it
                    let mut m = k + 1;
                    let mut d = 1i32;
                    while m < self.t.len() && d > 0 {
                        match &self.t[m] {
                            Tok::P("{") => d += 1,
                            Tok::P("}") => d -= 1,
                            Tok::Eof => return false,
                            _ => {}
                        }
                        m += 1;
                    }
                    if matches!(self.t.get(m), Some(Tok::P("&&") | Tok::P("||") | Tok::P(".") | Tok::P("?") | Tok::P("==") | Tok::P("!="))) {
                        k = m;
                        continue;
                    }
                    return false;
                }
                Tok::P("=>") | Tok::P(";") | Tok::P("}") if depth == 0 => return false,
                Tok::Ident(w) if w == "let" && depth == 0 => {
                    // only `let` that starts the condition or follows `&&`
                    return k == self.i || matches!(self.t[k - 1], Tok::P("&&"));
                }
                Tok::Eof => return false,
                _ => {}
            }
            k += 1;
        }
        false
    }

    // a chain with a single element: plain `while let P = e {`
    fn chain_len_one(&self) -> bool {
        let mut k = self.i;
        let mut depth = 0i32;
        while k < self.t.len() {
            match &self.t[k] {
                Tok::P("(") | Tok::P("[") => depth += 1,
                Tok::P(")") | Tok::P("]") => depth -= 1,
                Tok::P("{") if depth == 0 => return true,
                Tok::P("&&") if depth == 0 => return false,
                Tok::Eof => return true,
                _ => {}
            }
            k += 1;
        }
        true
    }

    // `let P = e && cond && let Q = f`: (Some(pattern), scrutinee) or (None, condition) per element
    fn let_chain(&mut self) -> R<Vec<(Option<Pat>, Expr)>> {
        let saved = self.no_struct;
        self.no_struct = true;
        let mut v = Vec::new();
        loop {
            if self.eat_kw("let") {
                let p = self.pat()?;
                self.expect("=")?;
                let e = self.binary(3)?;
                v.push((Some(p), e));
            } else {
                let e = self.binary(3)?;
                v.push((None, e));
            }
            if !self.eat("&&") {
                break;
            }
        }
        self.no_struct = saved;
        Ok(v)
    }

    // a match guard: an expression, or a let chain (`if let P = e && c`), represented as `&&` of
    // `IfLet(P, e, {__let_cond}, None)` markers that the match emitter binds into the arm
    fn guard(&mut self) -> R<Expr> {
        if !self.let_chain_ahead() {
            return self.expr();
        }
        let items = self.let_chain()?;
        let mut out: Option<Expr> = None;
        for (p, e) in items {
            let x = match p {
                Some(p) => Expr::IfLet(p, Box::new(e), Block { stmts: vec![], tail: Some(Box::new(Expr::Var("__let_cond".into()))) }, None),
                None => e,
            };
            out = Some(match out {
                None => x,
                Some(l) => Expr::Bin("&&", Box::new(l), Box::new(x)),
            });
        }
        Ok(out.unwrap())
    }

    fn block_like_start(&self) -> bool {
        self.is_kw("if") || self.is_kw("while") || self.is_kw("loop") || self.is_kw("for") || self.is_kw("match") || self.is("{") || (matches!(self.peek(), Tok::Lifetime(_)) && matches!(self.peek_at(1), Tok::P(":"))) || ((self.is_kw("unsafe") || self.is_kw("async") || self.is_kw("const")) && matches!(self.peek_at(1), Tok::P("{")))
    }

    // cfg_select! { pred => { .. } _ => { .. } }: splice the tokens of the first arm whose predicate holds
    fn cfg_select_at(&mut self, as_expr: bool) -> R<()> {
        let start = self.i;
        let at = self.pos[start];
        self.i += 2;
        let body = self.group()?;
        let end = self.i;
        let mut k = 0;
        let mut chosen: Option<Vec<Tok>> = None;
        while k < body.len() {
            let ps = k;
            while k < body.len() && body[k] != Tok::P("=>") {
                k += tree_len(&body, k).max(1);
            }
            let mut pred: Vec<Tok> = body[ps..k].to_vec();
            while pred.first() == Some(&Tok::P("(")) && tree_len(&pred, 0) == pred.len() && pred.len() >= 2 {
                pred = pred[1..pred.len() - 1].to_vec();
            }
            k += 1; // =>
            let n = tree_len(&body, k);
            let arm: Vec<Tok> = if body.get(k) == Some(&Tok::P("{")) { body[k + 1..k + n - 1].to_vec() } else { body[k..k + n].to_vec() };
            k += n;
            if body.get(k) == Some(&Tok::P(",")) {
                k += 1;
            }
            let holds = pred == [Tok::Ident("_".into())] || cfg_true(&pred);
            if holds && chosen.is_none() {
                chosen = Some(arm);
            }
        }
        let mut out = chosen.unwrap_or_default();
        if as_expr {
            out.insert(0, Tok::P("{"));
            out.push(Tok::P("}"));
        }
        let n = out.len();
        self.t.splice(start..end, out);
        self.pos.splice(start..end, std::iter::repeat(at).take(n));
        self.i = start;
        Ok(())
    }

    // include!("file"): splice the file's tokens in place of the invocation (wrapped in parens as an expression)
    fn include_at(&mut self, as_expr: bool) -> R<()> {
        let start = self.i;
        let at = self.pos[start];
        self.i += 2;
        let close = match self.peek() {
            Tok::P("(") => ")",
            Tok::P("[") => "]",
            _ => "}",
        };
        self.i += 1;
        while matches!(self.peek(), Tok::Ident(n) if n == "concat" || n == "stringify") && self.builtin_lit_macro()? {}
        let file = match self.peek().clone() {
            Tok::Str(f) => f,
            _ => return Err(self.err("include! needs a file name")),
        };
        self.i += 1;
        self.eat(",");
        self.expect(close)?;
        let end = self.i;
        let path = SOURCE.with(|s| s.borrow().0.clone());
        let dir = std::path::Path::new(&path).parent().map(|d| d.to_path_buf()).unwrap_or_default();
        let full = dir.join(&file);
        let text = std::fs::read_to_string(&full).map_err(|e| self.err(&format!("include!: cannot read {}: {}", file, e)))?;
        let lx = lex(&text)?;
        let mut toks = lx.toks;
        toks.pop(); // Eof
        let base = INCLUDED.with(|v| {
            let mut v = v.borrow_mut();
            v.push((full.to_string_lossy().to_string(), std::rc::Rc::new(text.clone())));
            v.len() << 40
        });
        let mut poss: Vec<usize> = lx.pos[..toks.len()].iter().map(|p| base + p).collect();
        if as_expr {
            poss.insert(0, at);
            poss.push(at);
        }
        if as_expr {
            toks.insert(0, Tok::P("("));
            toks.push(Tok::P(")"));
        }
        self.t.splice(start..end, toks);
        self.pos.splice(start..end, poss);
        self.i = start;
        Ok(())
    }

    // built-in macros that produce a literal token: stringify!, concat!, line!, column!, file!, module_path!,
    // include_str!. The invocation at i is replaced by the literal; returns false if there is none here.
    fn builtin_lit_macro(&mut self) -> R<bool> {
        let name = match (self.peek(), self.peek_at(1), self.peek_at(2)) {
            (Tok::Ident(n), Tok::P("!"), Tok::P("(") | Tok::P("[") | Tok::P("{")) => n.clone(),
            _ => return Ok(false),
        };
        if self.macros.contains_key(&name) || !matches!(name.as_str(), "stringify" | "concat" | "line" | "column" | "file" | "module_path" | "include_str" | "include_bytes" | "env") {
            return Ok(false);
        }
        let start = self.i;
        let (path, src, at) = source_at(self.pos[start]);
        let at_raw = self.pos[start];
        self.i += 2;
        let lit = match name.as_str() {
            "stringify" => {
                let open = self.i;
                let inner = self.group()?;
                Tok::Str(tts_to_string(&inner, &self.pos[open + 1..open + 1 + inner.len()]))
            }
            "line" | "column" => {
                self.group()?;
                let before = &src[..at.min(src.len())];
                let line = before.matches('\n').count() + 1;
                let col = before.rsplit('\n').next().unwrap_or("").chars().count() + 1;
                Tok::Int(format!("{}u32", if name == "line" { line } else { col }))
            }
            "file" => {
                self.group()?;
                Tok::Str(path.clone())
            }
            "module_path" => {
                self.group()?;
                let stem = std::path::Path::new(&path).file_stem().and_then(|x| x.to_str()).unwrap_or("main").replace('-', "_");
                let mut v = vec![stem];
                v.extend(self.mod_names.iter().cloned());
                Tok::Str(v.join("::"))
            }
            _ => {
                // concat!(..) / include_str!("f") / env!("X"): arguments are expressions that must fold to literals
                let close = match self.peek() {
                    Tok::P("(") => ")",
                    Tok::P("[") => "]",
                    _ => "}",
                };
                self.i += 1;
                let mut parts = Vec::new();
                while !self.eat(close) {
                    let e = self.expr()?;
                    parts.push(lit_string(&e).ok_or_else(|| self.err(&format!("{}! needs literal arguments", name)))?);
                    if !self.eat(",") {
                        self.expect(close)?;
                        break;
                    }
                }
                let joined = parts.concat();
                match name.as_str() {
                    "concat" => Tok::Str(joined),
                    "env" => Tok::Str(std::env::var(&joined).map_err(|_| self.err(&format!("environment variable `{}` not defined at compile time", joined)))?),
                    _ => {
                        let dir = std::path::Path::new(&path).parent().map(|d| d.to_path_buf()).unwrap_or_default();
                        let bytes = std::fs::read(dir.join(&joined)).map_err(|e| self.err(&format!("{}!: cannot read {}: {}", name, joined, e)))?;
                        if name == "include_str" {
                            Tok::Str(String::from_utf8_lossy(&bytes).to_string())
                        } else {
                            Tok::ByteStr(bytes.iter().map(|&b| b as char).collect())
                        }
                    }
                }
            }
        };
        let end = self.i;
        self.t.splice(start..end, [lit]);
        self.pos.splice(start..end, [at_raw]);
        self.i = start;
        Ok(true)
    }

    // a block-like expression (if / match / loop / { .. }) in statement or match-arm position: it ends at
    // its closing brace unless `.method()` or `?` follows, in which case the whole expression continues
    fn block_like_expr(&mut self) -> R<Expr> {
        let start = self.i;
        let e = self.primary()?;
        if self.is(".") || self.is("?") {
            self.i = start;
            return self.expr();
        }
        Ok(e)
    }

    fn assign(&mut self) -> R<Expr> {
        let l = self.range()?;
        for op in ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="] {
            if self.is(op) {
                self.i += 1;
                let r = self.assign()?;
                if op == "=" && matches!(&l, Expr::Var(v) if v == "_") {
                    // `_ = e;` evaluates and drops e
                    return Ok(Expr::Block(Block { stmts: vec![Stmt::Let(Pat::Wild, None, Some(r))], tail: None }));
                }
                let op: &'static str = PUNCT.iter().find(|p| **p == op).unwrap();
                return Ok(Expr::Assign(op, Box::new(l), Box::new(r)));
            }
        }
        Ok(l)
    }

    fn range_end(&self) -> bool {
        matches!(self.peek(), Tok::P("]") | Tok::P(")") | Tok::P(",") | Tok::P(";") | Tok::P("}")) || (self.is("{") && self.no_struct)
    }

    fn range(&mut self) -> R<Expr> {
        if self.is("..") || self.is("..=") {
            // `..b`, `..=b`, `..`
            let incl = self.is("..=");
            self.i += 1;
            let r = if self.range_end() { Expr::Var("..".into()) } else { self.binary(0)? };
            return Ok(Expr::Range(Box::new(Expr::Var("..".into())), Box::new(r), incl));
        }
        let l = self.binary(0)?;
        if self.is("..") || self.is("..=") {
            let incl = self.is("..=");
            self.i += 1;
            let r = if self.range_end() { Expr::Var("..".into()) } else { self.binary(0)? };
            return Ok(Expr::Range(Box::new(l), Box::new(r), incl));
        }
        Ok(l)
    }

    fn binary(&mut self, min: u8) -> R<Expr> {
        let mut l = self.unary()?;
        loop {
            let (op, prec) = match self.peek() {
                Tok::P(p) => match *p {
                    "||" => ("||", 1),
                    "&&" => ("&&", 2),
                    "==" | "!=" | "<" | ">" | "<=" | ">=" => (*p, 3),
                    "|" => ("|", 4),
                    "^" => ("^", 5),
                    "&" => ("&", 6),
                    "<<" | ">>" => (*p, 7),
                    "+" | "-" => (*p, 8),
                    "*" | "/" | "%" => (*p, 9),
                    _ => break,
                },
                Tok::Ident(s) if s == "as" => ("as", 10),
                _ => break,
            };
            if prec < min {
                break;
            }
            self.i += 1;
            if op == "as" {
                let t = self.ty()?;
                l = Expr::Cast(Box::new(l), t);
                continue;
            }
            let r = self.binary(prec + 1)?;
            l = Expr::Bin(op, Box::new(l), Box::new(r));
        }
        Ok(l)
    }

    fn unary(&mut self) -> R<Expr> {
        if self.eat("-") {
            return Ok(Expr::Un("-", Box::new(self.unary()?)));
        }
        if self.eat("!") {
            return Ok(Expr::Un("!", Box::new(self.unary()?)));
        }
        if self.eat("*") {
            return Ok(Expr::Deref(Box::new(self.unary()?)));
        }
        if self.eat("&") {
            // `&raw const x` / `&raw mut x`: a raw pointer to the place, no borrow
            let raw = self.is_kw("raw") && matches!(self.peek_at(1), Tok::Ident(k) if k == "const" || k == "mut");
            if raw {
                self.i += 1;
            }
            let m = self.eat_kw("mut");
            if !m {
                self.eat_kw("const");
            }
            if self.is("..") || self.is("..=") {
                return Ok(Expr::Ref(m, Box::new(self.range()?)));
            }
            let e = Expr::Ref(m, Box::new(self.unary()?));
            if raw {
                return Ok(Expr::Cast(Box::new(e), Ty::Ptr(Box::new(Ty::Var(u32::MAX)), m)));
            }
            return Ok(e);
        }
        if self.eat("&&") {
            let m = self.eat_kw("mut");
            if self.is("..") || self.is("..=") {
                return Ok(Expr::Ref(false, Box::new(Expr::Ref(m, Box::new(self.range()?)))));
            }
            return Ok(Expr::Ref(false, Box::new(Expr::Ref(m, Box::new(self.unary()?)))));
        }
        self.postfix()
    }

    fn postfix(&mut self) -> R<Expr> {
        let start_pos = self.pos[self.i.min(self.pos.len() - 1)];
        let mut e = self.primary()?;
        if let Expr::Call(n, _, a) = &e {
            if a.is_empty() && (n == "Location::caller" || n.ends_with("::Location::caller")) {
                e = if IN_TRACKED.with(|c| c.get()) { Expr::Var("__caller_loc".into()) } else { location_lit(start_pos) };
            } else {
                let n = n.clone();
                e = track_call(e, &n, start_pos);
            }
        }
        loop {
            if self.eat(".") {
                let name_pos = self.pos[self.i.min(self.pos.len() - 1)];
                let n = match self.peek().clone() {
                    Tok::Int(s) => {
                        self.i += 1;
                        s
                    }
                    Tok::Float(s) if s.split('.').all(|p| p.chars().all(|c| c.is_ascii_digit())) => {
                        // `t.0.1` lexes as Float "0.1"
                        self.i += 1;
                        let mut parts = s.split('.');
                        let a = parts.next().unwrap().to_string();
                        e = Expr::Field(Box::new(e), a);
                        parts.next().unwrap().to_string()
                    }
                    _ => self.ident()?,
                };
                if n == "await" {
                    // `fut.await`: an async block's future runs here (other values are already complete)
                    e = Expr::Macro("__await".into(), vec![e]);
                    continue;
                }
                if n == "with" && self.is("(") && matches!(&e, Expr::Var(v) if self.thread_locals.contains(v) || TL_NAMES.with(|t| t.borrow().contains(v))) {
                    let a = self.args()?;
                    if a.len() == 1 {
                        e = Expr::CallE(Box::new(a.into_iter().next().unwrap()), vec![Expr::Ref(false, Box::new(e))]);
                        continue;
                    }
                    e = Expr::MCall(Box::new(e), n, vec![], a);
                    continue;
                }
                let mut targs = Vec::new();
                if self.is("::") && matches!(self.peek_at(1), Tok::P("<" | "<<")) {
                    self.i += 1;
                    // `.cast::<<I as Tr>::Buffer>()`: the `<<` is the list's `<` and a qualified path's
                    if matches!(self.peek(), Tok::P("<<")) {
                        self.split_tok("<", "<");
                    }
                    targs = self.type_args()?;
                }
                if self.is("(") {
                    let a = self.args()?;
                    if n == "write_fmt" && a.len() == 1 && matches!(a[0], Expr::Format(..)) {
                        // `f.write_fmt(format_args!(..))` is what write! expands to
                        let Some(Expr::Format(f, fa)) = a.into_iter().next() else { unreachable!() };
                        e = Expr::Write(Box::new(e), false, f, fa);
                        continue;
                    }
                    e = Expr::MCall(Box::new(e), n.clone(), targs, a);
                    e = track_call(e, &n, name_pos);
                } else {
                    e = Expr::Field(Box::new(e), n);
                }
            } else if self.is("[") {
                let open_pos = self.pos[self.i.min(self.pos.len() - 1)];
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let ix = self.expr()?;
                self.no_struct = saved;
                self.expect("]")?;
                e = Expr::Index(Box::new(e), Box::new(ix));
                e = track_call(e, "index", open_pos);
            } else if self.is("(") {
                let a = self.args()?;
                e = match e {
                    Expr::Var(n) => Expr::Call(n, vec![], a),
                    Expr::Cast(inner, Ty::App(ref tf, ref targs)) if tf == "<turbofish>" && matches!(&*inner, Expr::Var(_)) => {
                        let Expr::Var(n) = *inner else { unreachable!() };
                        Expr::Call(n, targs.clone(), a)
                    }
                    other => Expr::CallE(Box::new(other), a),
                };
            } else if self.eat("?") {
                e = Expr::Try(Box::new(e));
            } else {
                break;
            }
        }
        Ok(e)
    }

    fn args(&mut self) -> R<Vec<Expr>> {
        self.expect("(")?;
        let saved = self.no_struct;
        self.no_struct = false;
        let mut a = Vec::new();
        while !self.eat(")") {
            let off = self.cfg_elem_off()?;
            let e = self.expr()?;
            if !off {
                a.push(e);
            }
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        self.no_struct = saved;
        Ok(a)
    }

    // attributes on a list element (`f(a, #[cfg(x)] b)`): is the element configured out?
    fn cfg_elem_off(&mut self) -> R<bool> {
        if !self.is("#") {
            return Ok(false);
        }
        self.skip_attrs()?;
        Ok(std::mem::take(&mut self.cfg_off))
    }

    fn cond(&mut self) -> R<Expr> {
        let saved = self.no_struct;
        self.no_struct = true;
        let e = self.expr();
        self.no_struct = saved;
        e
    }

    // asm!("template", operands.., options(..)) -> Macro("__asm", [Str(template), Str(operand kinds), Str(options),
    // operand expressions..]). Each operand kind is `dir:class:name` (dir in/out/lateout/inout/inlateout/const/sym,
    // class reg/reg_byte/xmm_reg/.. or an explicit register in quotes; name empty when positional); an `inout(r) a
    // => b` operand contributes two expressions; `out(r) _` contributes `_`.
    fn asm_macro(&mut self) -> R<Expr> {
        let close = if self.eat("(") { ")" } else if self.eat("[") { "]" } else { self.expect("{")?; "}" };
        let mut tmpl: Vec<String> = Vec::new();
        let mut kinds: Vec<String> = Vec::new();
        let mut opts: Vec<String> = Vec::new();
        let mut exprs: Vec<Expr> = Vec::new();
        while !self.eat(close) {
            if let Tok::Str(t) = self.peek().clone() {
                self.i += 1;
                tmpl.push(t);
            } else if self.is_kw("options") && matches!(self.peek_at(1), Tok::P("(")) {
                self.i += 2;
                while !self.eat(")") {
                    if let Tok::Ident(o) = self.peek().clone() {
                        opts.push(o);
                    }
                    self.i += 1;
                }
            } else if self.is_kw("clobber_abi") && matches!(self.peek_at(1), Tok::P("(")) {
                self.i += 2;
                while !self.eat(")") {
                    if let Tok::Str(a) = self.peek().clone() {
                        opts.push(format!("clobber_abi={}", a));
                    }
                    self.i += 1;
                }
            } else {
                let mut name = String::new();
                if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::P("=")) && !matches!(self.peek_at(2), Tok::P("=")) {
                    name = self.ident()?;
                    self.expect("=")?;
                }
                let dir = self.ident()?;
                match dir.as_str() {
                    "const" => {
                        kinds.push(format!("const::{}", name));
                        exprs.push(self.expr()?);
                    }
                    "sym" => {
                        kinds.push(format!("sym::{}", name));
                        exprs.push(self.expr()?);
                    }
                    "in" | "out" | "lateout" | "inout" | "inlateout" => {
                        self.expect("(")?;
                        let class = match self.peek().clone() {
                            Tok::Str(r) => {
                                self.i += 1;
                                format!("\"{}", r)
                            }
                            _ => self.ident()?,
                        };
                        self.expect(")")?;
                        let e = if self.eat_kw("_") { Expr::Var("_".into()) } else { self.expr()? };
                        if (dir == "inout" || dir == "inlateout") && self.eat("=>") {
                            let o = if self.eat_kw("_") { Expr::Var("_".into()) } else { self.expr()? };
                            kinds.push(format!("{}2:{}:{}", dir, class, name));
                            exprs.push(e);
                            exprs.push(o);
                        } else {
                            kinds.push(format!("{}:{}:{}", dir, class, name));
                            exprs.push(e);
                        }
                    }
                    _ => return Err(self.err("unsupported asm! operand")),
                }
            }
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        let mut args = vec![Expr::Str(tmpl.join("\n")), Expr::Str(kinds.join("|")), Expr::Str(opts.join(","))];
        args.extend(exprs);
        Ok(Expr::Macro("__asm".into(), args))
    }

    fn macro_args(&mut self) -> R<(Option<String>, Vec<Expr>)> {
        let close = if self.eat("(") {
            ")"
        } else if self.eat("[") {
            "]"
        } else {
            self.expect("{")?;
            "}"
        };
        let saved = self.no_struct;
        self.no_struct = false;
        let mut fmt = None;
        let mut a = Vec::new();
        while matches!(self.peek(), Tok::Ident(n) if n == "concat" || n == "stringify") && self.builtin_lit_macro()? {}
        if let Tok::Str(f) = self.peek().clone() {
            if matches!(self.peek_at(1), Tok::P(",") | Tok::P(")") | Tok::P("]") | Tok::P("}")) {
                self.i += 1;
                fmt = Some(f);
                self.eat(",");
            }
        }
        while !self.eat(close) {
            a.push(self.expr()?);
            if !self.eat(",") {
                self.expect(close)?;
                break;
            }
        }
        self.no_struct = saved;
        Ok((fmt, a))
    }

    fn primary(&mut self) -> R<Expr> {
        if self.is("#") && self.peek_at(1) == &Tok::P("[") {
            // an attribute on an expression (`#[allow(..)] match ..`): no effect on its meaning
            self.i += 1;
            self.group()?;
            return self.primary();
        }
        match self.peek().clone() {
            Tok::Int(s) => {
                self.i += 1;
                Ok(Expr::Int(s))
            }
            Tok::Float(s) => {
                self.i += 1;
                Ok(Expr::Float(s))
            }
            Tok::Char(c) => {
                self.i += 1;
                Ok(Expr::Char(c))
            }
            Tok::Str(s) | Tok::DocStr(s) => {
                self.i += 1;
                Ok(Expr::Str(s))
            }
            Tok::ByteStr(s) => {
                // b"..." is a &[u8; N]
                self.i += 1;
                if s.is_empty() {
                    // b"": no element says u8
                    return Ok(Expr::Ref(false, Box::new(Expr::Cast(Box::new(Expr::Array(vec![])), Ty::Array(Box::new(Ty::Int("u8")), 0)))));
                }
                Ok(Expr::Ref(false, Box::new(Expr::Array(s.chars().map(|b| Expr::Int(format!("{}u8", b as u32))).collect()))))
            }
            Tok::P("(") => {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let mut v = Vec::new();
                let mut trailing = false;
                let mut commas = false;
                while !self.eat(")") {
                    let off = self.cfg_elem_off()?;
                    let e = self.expr()?;
                    if !off {
                        v.push(e);
                    }
                    trailing = false;
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                    trailing = true;
                    commas = true;
                }
                self.no_struct = saved;
                Ok(match v.len() {
                    0 => Expr::Block(Block { stmts: vec![], tail: None }),
                    1 if !trailing && !commas => v.pop().unwrap(),
                    _ => Expr::Tuple(v),
                })
            }
            Tok::P("[") => {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let first_off = self.cfg_elem_off()?;
                let first = if self.is("]") { None } else { Some(self.expr()?) };
                let first = if first_off {
                    self.eat(",");
                    None
                } else {
                    first
                };
                if let Some(f) = &first {
                    if self.eat(";") {
                        let len = self.expr()?;
                        let generic = matches!(&len, Expr::Var(cn) if self.const_generics.contains(cn) || self.gparams.contains(cn));
                        let n = match self.const_eval(&len) {
                            Some(n) if n >= 0 && !generic => n as usize,
                            _ => {
                                // a length known only at instantiation (const generic) or computed: a runtime repeat
                                self.expect("]")?;
                                self.no_struct = saved;
                                return Ok(Expr::Call("__repeat_array".into(), vec![], vec![f.clone(), len]));
                            }
                        };
                        self.expect("]")?;
                        self.no_struct = saved;
                        return Ok(Expr::Repeat(Box::new(f.clone()), n));
                    }
                }
                let mut v: Vec<Expr> = first.into_iter().collect();
                if !v.is_empty() && !self.is("]") {
                    self.expect(",")?;
                }
                while !self.eat("]") {
                    let off = self.cfg_elem_off()?;
                    let e = self.expr()?;
                    if !off {
                        v.push(e);
                    }
                    if !self.eat(",") {
                        self.expect("]")?;
                        break;
                    }
                }
                self.no_struct = saved;
                Ok(Expr::Array(v))
            }
            Tok::P("{") => Ok(Expr::Block(self.block()?)),
            Tok::P("::") if matches!(self.peek_at(1), Tok::Ident(_)) => {
                self.i += 1;
                self.primary()
            }
            Tok::P("<<") => {
                self.split_tok("<", "<");
                self.primary()
            }
            Tok::P("<") => {
                // <Type as Trait>::name  /  <Type>::name
                self.i += 1;
                let mut t = self.ty()?;
                let mut via_trait = None;
                let mut trait_args: Option<(String, Vec<Ty>)> = None;
                if self.eat_kw("as") {
                    if self.gt {
                        return Err(self.err("expected a trait after `as`"));
                    }
                    let tt = self.ty()?;
                    if let Ty::App(tn, ta) = &tt {
                        trait_args = Some((tn.rsplit("::").next().unwrap_or(tn).to_string(), ta.clone()));
                    }
                    via_trait = match tt {
                        Ty::Named(n) | Ty::App(n, _) => Some(n.rsplit("::").next().unwrap_or(&n).to_string()),
                        _ => None,
                    };
                }
                if self.gt {
                    self.gt = false;
                } else {
                    self.expect(">")?;
                }
                self.expect("::")?;
                let mut m = self.ident()?;
                let mut targs = Vec::new();
                // <T as Tr>::Assoc::method : resolve through the associated type
                while self.is("::") {
                    self.i += 1;
                    if self.is("<") {
                        targs = self.type_args()?;
                        continue;
                    }
                    t = Ty::Assoc(Box::new(t), m);
                    m = self.ident()?;
                }
                let owner = type_key(&t);
                let name = format!("{}::{}", owner, m);
                // `<usize as NumCast>::from(x)`: a primitive's method through a named trait keeps the trait, so it
                // does not fall to std's `usize::from`
                let prim_owner = matches!(t, Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char);
                if trait_args.is_none() && prim_owner && self.is("(") {
                    if let Some(tr) = via_trait.clone().filter(|tr| !matches!(tr.as_str(), "From" | "Into" | "TryFrom" | "TryInto" | "Default" | "Clone" | "PartialEq" | "PartialOrd" | "Ord" | "Hash" | "Debug" | "Display" | "FromStr" | "Add" | "Sub" | "Mul" | "Div" | "Rem" | "Neg" | "Not" | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr")) {
                        trait_args = Some((tr, vec![]));
                    }
                }
                if self.is("(") && trait_args.is_some() && !matches!(t, Ty::Assoc(..)) {
                    // <S as Tr<A>>::f(..): the trait's arguments pick the impl and bind its generics
                    let (tn, ta) = trait_args.clone().unwrap();
                    let a = self.args()?;
                    let mut tys = vec![t.clone(), Ty::App(tn, ta)];
                    tys.extend(targs);
                    return Ok(Expr::Call("__qtrait".into(), tys, std::iter::once(Expr::Var(m)).chain(a).collect()));
                }
                if self.is("(") && (matches!(t, Ty::Assoc(..)) || (m == "default" && !matches!(t, Ty::Named(_) | Ty::Param(_) | Ty::Var(_)))) {
                    // <T as Tr>::A::f(..) or <CompoundType>::default(): keep the exact type
                    let a = self.args()?;
                    return Ok(Expr::Call("__qpath".into(), std::iter::once(t).chain(targs).collect(), std::iter::once(Expr::Var(m)).chain(a).collect()));
                }
                if self.is("(") {
                    let a = self.args()?;
                    if m == "default" && a.is_empty() && targs.is_empty() && matches!(t, Ty::Array(..) | Ty::Ref(..) | Ty::Slice(_) | Ty::Tuple(_) | Ty::Boxed(_) | Ty::Opt(_) | Ty::Vec(_)) {
                        targs.push(t);
                    }
                    return Ok(Expr::Call(name, targs, a));
                }
                let const_like = m.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
                if const_like && via_trait.is_none() && matches!(t, Ty::App(..) | Ty::Array(..) | Ty::ArrayN(..) | Ty::Tuple(_) | Ty::Ref(..) | Ty::Slice(_)) {
                    // <S<A, B>>::CONST: the owner's type arguments bind the impl's generics
                    return Ok(Expr::Call("__assoc_const".into(), vec![t], vec![Expr::Var(name)]));
                }
                if let (Some(tr), true) = (via_trait, m.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')) {
                    // <T as Tr>::CONST: the trait impl's constant (falls back to T::CONST)
                    return Ok(Expr::Var(format!("{}::{}::{}", owner, tr, m)));
                }
                Ok(Expr::Var(name))
            }
            Tok::P("|") | Tok::P("||") => self.closure(),
            Tok::P("..") | Tok::P("..=") => self.range(), // a prefix range as an operand: `x + ..4`
            Tok::Lifetime(l) => {
                self.i += 1;
                self.expect(":")?;
                match self.primary()? {
                    Expr::Loop(_, b) => Ok(Expr::Loop(Some(l), b)),
                    Expr::While(_, c, b) => Ok(Expr::While(Some(l), c, b)),
                    Expr::WhileLet(_, p, c, b) => Ok(Expr::WhileLet(Some(l), p, c, b)),
                    Expr::For(_, p, it, b) => Ok(Expr::For(Some(l), p, it, b)),
                    Expr::Block(b) => Ok(Expr::Loop(Some(format!("blk:{}", l)), b)),
                    _ => Err(self.err("a label must be followed by a loop")),
                }
            }
            Tok::Ident(_) if self.peek_at(1) == &Tok::P("::") && {
                // `std::ptr::addr_of!(..)`, `core::mem::offset_of!(..)`: a macro by path
                let mut k = self.i;
                while matches!(self.t.get(k), Some(Tok::Ident(_))) && self.t.get(k + 1) == Some(&Tok::P("::")) && matches!(self.t.get(k + 2), Some(Tok::Ident(_))) {
                    k += 2;
                }
                k > self.i && self.t.get(k + 1) == Some(&Tok::P("!"))
            } => {
                let mut k = self.i;
                while self.t.get(k + 1) == Some(&Tok::P("::")) {
                    k += 2;
                }
                self.t.drain(self.i..k);
                self.pos.drain(self.i..k);
                self.primary()
            }
            Tok::Ident(s) => {
                self.i += 1;
                match s.as_str() {
                    "true" => return Ok(Expr::Bool(true)),
                    "false" => return Ok(Expr::Bool(false)),
                    // `builtin # offset_of(T, f)` is what `offset_of!(T, f)` expands to: read it as the macro
                    "builtin" if self.is("#") && matches!(self.peek_at(1), Tok::Ident(k) if k == "offset_of") && !self.macros.contains_key("offset_of") => {
                        let at = self.i - 1;
                        self.t[at] = Tok::Ident("offset_of".into());
                        self.t[at + 1] = Tok::P("!");
                        self.t.remove(at + 2);
                        self.pos.remove(at + 2);
                        self.i = at;
                        return self.primary();
                    }
                    "if" if self.let_chain_ahead() => {
                        let items = self.let_chain()?;
                        let t = self.block()?;
                        let el = self.else_part()?;
                        return Ok(chain_if(items, t, el));
                    }
                    "while" if self.let_chain_ahead() && !(self.is_kw("let") && self.chain_len_one()) => {
                        // while <chain> { body }  =>  loop { if <chain> { body } else { break } }
                        let items = self.let_chain()?;
                        let t = self.block()?;
                        let brk = Expr::Block(Block { stmts: vec![Stmt::Expr(Expr::Break(None, None))], tail: None });
                        return Ok(Expr::Loop(None, Block { stmts: vec![], tail: Some(Box::new(chain_if(items, t, Some(Box::new(brk))))) }));
                    }
                    "if" => {
                        if self.eat_kw("let") {
                            let mut p = self.pat()?;
                            self.expect("=")?;
                            let e = self.cond()?;
                            if self.fn_has_macro {
                                self.var_scopes.push(HashMap::new());
                                self.rename_pat(&mut p);
                            }
                            let t = self.block();
                            if self.fn_has_macro {
                                self.var_scopes.pop();
                            }
                            let el = self.else_part()?;
                            return Ok(Expr::IfLet(p, Box::new(e), t?, el));
                        }
                        let c = self.cond()?;
                        let t = self.block()?;
                        let e = self.else_part()?;
                        return Ok(Expr::If(Box::new(c), t, e));
                    }
                    "while" => {
                        if self.eat_kw("let") {
                            let mut p = self.pat()?;
                            self.expect("=")?;
                            let e = self.cond()?;
                            if self.fn_has_macro {
                                self.var_scopes.push(HashMap::new());
                                self.rename_pat(&mut p);
                            }
                            let b = self.block();
                            if self.fn_has_macro {
                                self.var_scopes.pop();
                            }
                            return Ok(Expr::WhileLet(None, p, Box::new(e), b?));
                        }
                        let c = self.cond()?;
                        return Ok(Expr::While(None, Box::new(c), self.block()?));
                    }
                    "for" => {
                        let mut p = self.pat()?;
                        if !self.eat_kw("in") {
                            return Err(self.err("expected `in`"));
                        }
                        let it = self.cond()?;
                        if self.fn_has_macro {
                            self.var_scopes.push(HashMap::new());
                            self.rename_pat(&mut p);
                        }
                        let b = self.block();
                        if self.fn_has_macro {
                            self.var_scopes.pop();
                        }
                        return Ok(Expr::For(None, p, Box::new(it), b?));
                    }
                    "loop" => return Ok(Expr::Loop(None, self.block()?)),
                    "move" if self.is("|") || self.is("||") => return self.closure(),
                    // `async || ..` / `async move |x| ..`: a closure whose body is an async block (calling it makes a future)
                    "async" if self.is("|") || self.is("||") || (self.is_kw("move") && matches!(self.peek_at(1), Tok::P("|") | Tok::P("||"))) => {
                        return match self.closure()? {
                            Expr::Closure(ps, body) => Ok(Expr::Closure(ps, Box::new(Expr::Macro("__async_cl".into(), vec![Expr::Closure(vec![], body)])))),
                            e => Ok(e),
                        };
                    }
                    "match" => {
                        let mut scrut = self.cond()?;
                        self.expect("{")?;
                        let mut arms = Vec::new();
                        let mut ascribe: Option<Ty> = None;
                        while !self.eat("}") {
                            self.skip_attrs()?;
                            let arm_off = std::mem::take(&mut self.cfg_off);
                            PAT_TARGS.with(|p| *p.borrow_mut() = None);
                            let mut p = self.pat()?;
                            // `S::<A> { .. } =>`: the pattern's type arguments type the scrutinee
                            if let (Some((pn, ta)), Pat::Variant(n, _) | Pat::Struct(n, _, _)) = (PAT_TARGS.with(|x| x.borrow_mut().take()), &p) {
                                if ascribe.is_none() && pn == *n && self.struct_names.contains(n) && ta.iter().any(|x| !matches!(x, Ty::Var(_))) {
                                    ascribe = Some(Ty::App(pn, ta));
                                }
                            }
                            if self.fn_has_macro {
                                self.var_scopes.push(HashMap::new());
                                self.rename_pat(&mut p);
                            }
                            let guard = if self.eat_kw("if") { Some(self.guard()?) } else { None };
                            self.expect("=>")?;
                            let body = if self.block_like_start() { self.block_like_expr() } else { self.expr() };
                            if self.fn_has_macro {
                                self.var_scopes.pop();
                            }
                            let body = body?;
                            let blocky = matches!(body, Expr::Block(_) | Expr::If(..) | Expr::Match(..) | Expr::Loop(..) | Expr::While(..) | Expr::For(..) | Expr::IfLet(..));
                            if !arm_off {
                                arms.push((p, guard, body));
                            }
                            if !self.eat(",") && !blocky && !self.is("}") {
                                return Err(self.err("expected ',' after match arm"));
                            }
                        }
                        if let Some(t) = ascribe {
                            scrut = Expr::Cast(Box::new(scrut), t);
                        }
                        return Ok(Expr::Match(Box::new(scrut), arms));
                    }
                    "break" => {
                        let label = if let Tok::Lifetime(l) = self.peek().clone() {
                            self.i += 1;
                            Some(l)
                        } else {
                            None
                        };
                        let val = if self.is(";") || self.is("}") || self.is(",") || self.is(")") || self.is("]") || self.is("=>") || (self.is("{") && self.no_struct) { None } else { Some(Box::new(self.expr()?)) };
                        return Ok(Expr::Break(label, val));
                    }
                    "continue" => {
                        let label = if let Tok::Lifetime(l) = self.peek().clone() {
                            self.i += 1;
                            Some(l)
                        } else {
                            None
                        };
                        return Ok(Expr::Continue(label));
                    }
                    "return" => {
                        if self.is(";") || self.is("}") || self.is(",") || self.is(")") || self.is("]") || self.is("=>") || (self.is("{") && self.no_struct) {
                            return Ok(Expr::Return(None));
                        }
                        return Ok(Expr::Return(Some(Box::new(self.expr()?))));
                    }
                    "async" if self.is("{") || self.is_kw("move") => {
                        // `async { .. }`: a future, a closure-like value whose body runs when it is awaited or polled
                        let mv = self.eat_kw("move");
                        let b = Expr::Block(self.block()?);
                        let body = if mv { Expr::Block(Block { stmts: vec![Stmt::Expr(Expr::Macro("__move".into(), vec![]))], tail: Some(Box::new(b)) }) } else { b };
                        return Ok(Expr::Macro("__async".into(), vec![Expr::Closure(vec![], Box::new(body))]));
                    }
                    "unsafe" | "const" if self.is("{") => {
                        return Ok(Expr::Block(self.block()?));
                    }
                    _ => {}
                }
                if self.is("!") && self.macros.contains_key(&s) {
                    self.i -= 1;
                    self.expand_at(true)?;
                    self.macro_block = true;
                    return self.primary();
                }
                if self.is("!") {
                    self.i -= 1;
                    if self.builtin_lit_macro()? {
                        return self.primary();
                    }
                    self.i += 1;
                }
                if self.is("!") && s == "offset_of" && !self.macros.contains_key("offset_of") {
                    // offset_of!(Type, a.b.0): the byte offset of a (nested) field
                    self.i += 1;
                    let close = if self.eat("(") { ")" } else { self.expect("[")?; "]" };
                    let t = self.ty()?;
                    self.expect(",")?;
                    let mut path = Vec::new();
                    while !self.is(close) && !self.is(",") {
                        match self.peek().clone() {
                            Tok::Ident(f) | Tok::Int(f) => path.push(f),
                            Tok::Float(f) => path.extend(f.split('.').filter(|x| !x.is_empty()).map(|x| x.to_string())),
                            Tok::P(".") => {}
                            _ => return Err(self.err("unexpected token in offset_of!")),
                        }
                        self.i += 1;
                    }
                    self.eat(",");
                    self.expect(close)?;
                    return Ok(Expr::Call("__offset_of".into(), vec![t], vec![Expr::Str(path.join("."))]));
                }
                if self.is("!") && (s == "addr_of" || s == "addr_of_mut") {
                    // raw pointers are modelled as references
                    self.i += 1;
                    let close = if self.eat("(") { ")" } else { self.expect("[")?; "]" };
                    let e = self.expr()?;
                    self.eat(",");
                    self.expect(close)?;
                    let m = s == "addr_of_mut";
                    return Ok(Expr::Cast(Box::new(Expr::Ref(m, Box::new(e))), Ty::Ptr(Box::new(Ty::Var(u32::MAX)), m)));
                }
                if self.is("!") && (s == "assert_matches" || s == "debug_assert_matches") {
                    // assert_matches!(e, pat) is assert!(matches!(e, pat))
                    self.t[self.i - 1] = Tok::Ident("matches".into());
                    let at = self.pos[self.i - 1];
                    let close_at = self.i + tree_len(&self.t, self.i + 1) + 1;
                    self.t.splice(close_at..close_at, [Tok::P(")")]);
                    self.pos.splice(close_at..close_at, [at]);
                    self.t.splice(self.i - 1..self.i - 1, [Tok::Ident("assert".into()), Tok::P("!"), Tok::P("(")]);
                    self.pos.splice(self.i - 1..self.i - 1, [at, at, at]);
                    self.i -= 1;
                    return self.primary();
                }
                if self.is("!") && s == "cfg_select" && !self.macros.contains_key("cfg_select") {
                    self.i -= 1;
                    self.cfg_select_at(true)?;
                    return self.primary();
                }
                if self.is("!") && s == "include" {
                    self.i -= 1;
                    self.include_at(true)?;
                    return self.primary();
                }
                if self.is("!") && (s == "is_x86_feature_detected" || s == "is_aarch64_feature_detected") && !self.macros.contains_key(&s) {
                    // the CPU is asked at run time (what the std_detect expansion calls)
                    self.i += 1;
                    let inner = self.group()?;
                    if let Some(Tok::Str(f)) = inner.first() {
                        return Ok(Expr::Call(format!("std_detect::detect::__is_feature_detected::{}", f.replace('.', "_")), vec![], vec![]));
                    }
                    return Err(self.err("feature detection needs a feature name"));
                }
                if self.is("!") && (s == "asm" || s.ends_with("::asm")) && !self.macros.contains_key("asm") {
                    self.i += 1;
                    return self.asm_macro();
                }
                if self.is("!") && (s == "naked_asm" || s.ends_with("::naked_asm")) && !self.macros.contains_key("naked_asm") {
                    self.i += 1;
                    // the whole body of a naked fn: it never falls through (it returns by itself, in assembly)
                    let mut e = self.asm_macro()?;
                    if let Expr::Macro(_, a) = &mut e {
                        if let Some(Expr::Str(o)) = a.get_mut(2) {
                            o.push_str(if o.is_empty() { "noreturn,naked" } else { ",noreturn,naked" });
                        }
                    }
                    return Ok(e);
                }
                if self.is("!") && s == "cfg" {
                    self.i += 1;
                    let inner = self.group()?;
                    return Ok(Expr::Bool(cfg_true(&inner)));
                }
                if self.is("!") && s == "option_env" {
                    self.i += 1;
                    let inner = self.group()?;
                    let v = match inner.first() {
                        Some(Tok::Str(k)) => std::env::var(k).ok(),
                        _ => None,
                    };
                    let mut sp = self.sub_parser(&lex(&match v {
                        Some(v) => format!("{{ let __oe: Option<&'static str> = Some({:?}); __oe }}", v),
                        None => "{ let __oe: Option<&'static str> = None; __oe }".to_string(),
                    })?.toks[..]);
                    sp.t.pop();
                    return sp.expr();
                }
                if self.is("!") && s == "matches" {
                    self.i += 1;
                    let close = if self.eat("(") { ")" } else { self.expect("[")?; "]" };
                    let e = self.expr()?;
                    self.expect(",")?;
                    let p = self.pat()?;
                    let guard = if self.eat_kw("if") { Some(self.expr()?) } else { None };
                    self.eat(",");
                    self.expect(close)?;
                    return Ok(Expr::Match(Box::new(e), vec![(p, guard, Expr::Bool(true)), (Pat::Wild, None, Expr::Bool(false))]));
                }
                if self.is("!") && s == "vec" {
                    self.i += 1;
                    let close = if self.eat("[") { "]" } else if self.eat("(") { ")" } else { self.expect("{")?; "}" };
                    let saved = self.no_struct;
                    self.no_struct = false;
                    let mut v = Vec::new();
                    while !self.eat(close) {
                        let e = self.expr()?;
                        if v.is_empty() && self.eat(";") {
                            let n = self.expr()?;
                            self.expect(close)?;
                            self.no_struct = saved;
                            return Ok(Expr::VecRep(Box::new(e), Box::new(n)));
                        }
                        v.push(e);
                        if !self.eat(",") {
                            self.expect(close)?;
                            break;
                        }
                    }
                    self.no_struct = saved;
                    return Ok(Expr::VecLit(v));
                }
                if self.is("!") && (s == "write" || s == "writeln") {
                    self.i += 1;
                    self.expect("(")?;
                    let target = self.expr()?;
                    let mut fmt = String::new();
                    let mut a = Vec::new();
                    if self.eat(",") {
                        if let Tok::Str(f) = self.peek().clone() {
                            self.i += 1;
                            fmt = f;
                        }
                        while self.eat(",") {
                            if self.is(")") {
                                break;
                            }
                            a.push(self.expr()?);
                        }
                    }
                    self.expect(")")?;
                    return Ok(Expr::Write(Box::new(target), s == "writeln", fmt, a));
                }
                if self.is("!") && s == "pin" {
                    self.i += 1;
                    let mut a = self.args()?;
                    let v = a.pop().ok_or_else(|| self.err("pin! needs an expression"))?;
                    return Ok(Expr::Call("Pin::new".into(), vec![], vec![Expr::Ref(true, Box::new(v))]));
                }
                if self.is("!") {
                    self.i += 1;
                    let (fmt, a) = self.macro_args()?;
                    return Ok(match s.as_str() {
                        "format" | "format_args" => Expr::Format(fmt.unwrap_or_default(), a),
                        "println" => Expr::Print(1, fmt.unwrap_or_default(), a),
                        "print" => Expr::Print(0, fmt.unwrap_or_default(), a),
                        "eprint" => Expr::Print(2, fmt.unwrap_or_default(), a),
                        "eprintln" => Expr::Print(3, fmt.unwrap_or_default(), a),
                        "dbg" => Expr::Macro("dbg".into(), a),
                        "panic" | "unreachable" | "todo" | "unimplemented" | "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq" => {
                            let mut v = Vec::new();
                            if let Some(f) = fmt {
                                v.push(Expr::Str(f));
                            }
                            v.extend(a);
                            Expr::Macro(s.trim_start_matches("debug_").to_string(), v)
                        }
                        _ => return Err(self.err(&format!("macro {}! is not supported yet", s))),
                    });
                }
                let was_self = s == "Self";
                let mut name = if s == "Self" { self.self_name.clone().ok_or_else(|| self.err("Self outside impl"))? } else { s };
                let mut alias_of = None;
                if self.is("{") || self.is("::") || self.is("(") {
                    if let Some(n) = self.alias_head(&name) {
                        alias_of = Some(name.clone());
                        name = n; // `Alias { .. }` / `Alias::Variant` / `Alias(..)` name the aliased type
                    }
                }
                let mut targs = Vec::new();
                if self.is("<") && name.chars().next().map_or(false, |c| c.is_ascii_uppercase()) && matches!(self.peek_at(2), Tok::P(">") | Tok::P(",")) && matches!(self.peek_at(3), Tok::P("::")) {
                    // Type<T>::f (no turbofish needed in expression position for some forms)
                    targs = self.type_args()?;
                }
                while self.eat("::") {
                    if self.is("<") {
                        let is_tn = name == "type_name" || name.ends_with("::type_name");
                        let prev = std::mem::replace(&mut self.in_type_name, is_tn);
                        let res = self.type_args();
                        self.in_type_name = prev;
                        targs = res?;
                        continue;
                    }
                    let m = self.ident()?;
                    name = format!("{}::{}", name, m);
                }
                // `Alias::f` / `Alias::Variant` through a type alias
                if let Some((head, rest)) = name.split_once("::").filter(|_| !was_self) {
                    if let Some(at) = self.aliases.get(head) {
                        let k = type_key(at);
                        if !k.starts_with("__") && k != head {
                            if let (Ty::Vec(e), true) = (at, targs.is_empty()) {
                                targs = vec![(**e).clone()];
                            }
                            name = format!("{}::{}", k.rsplit("::").next().unwrap(), rest);
                        }
                    }
                }
                match name.as_str() {
                    // the comparison an assert_eq!/assert_ne! expansion reports
                    "std::panicking::AssertKind::Eq" => return Ok(Expr::Str("==".into())),
                    "std::panicking::AssertKind::Ne" => return Ok(Expr::Str("!=".into())),
                    "std::panicking::AssertKind::Match" => return Ok(Expr::Str("matches".into())),
                    _ => {}
                }
                if !self.struct_names.contains("ExitCode") {
                    match name.as_str() {
                        "ExitCode::SUCCESS" | "process::ExitCode::SUCCESS" | "std::process::ExitCode::SUCCESS" => return Ok(Expr::Int("0u8".into())),
                        "ExitCode::FAILURE" | "process::ExitCode::FAILURE" | "std::process::ExitCode::FAILURE" => return Ok(Expr::Int("1u8".into())),
                        "ExitCode::from" if self.is("(") => {
                            let mut a = self.args()?;
                            if a.len() == 1 {
                                return Ok(Expr::Cast(Box::new(a.remove(0)), Ty::Int("u8")));
                            }
                        }
                        _ => {}
                    }
                }
                if self.is("(") {
                    let a = self.args()?;
                    let a = match expanded_std_call(&name, a) {
                        Ok(e) => return Ok(e),
                        Err(a) => a,
                    };
                    let name = if self.fn_has_macro && !name.contains("::") && targs.is_empty() {
                        self.lookup_var_scope(&name).unwrap_or(name)
                    } else {
                        name
                    };
                    return Ok(Expr::Call(name, targs, a));
                }
                if self.is("{") && !self.no_struct && (name.rsplit("::").next().unwrap().chars().next().map_or(false, |c| c.is_ascii_uppercase()) || self.struct_names.contains(name.rsplit("::").next().unwrap())) {
                    self.i += 1;
                    let mut fs = Vec::new();
                    while !self.eat("}") {
                        if self.is("#") {
                            // an attribute on a field initializer (`#[allow(..)] byte: x`)
                            self.skip_attrs()?;
                            continue;
                        }
                        if self.eat("..") {
                            // `S { a, .. } = s` (destructuring assignment) has no base
                            let base = if self.is("}") { Expr::Var("_".into()) } else { self.expr()? };
                            fs.push(("..".to_string(), base));
                            self.eat(",");
                            self.expect("}")?;
                            break;
                        }
                        let f = match self.peek().clone() {
                            Tok::Int(k) => {
                                self.i += 1;
                                k
                            }
                            _ => self.ident()?,
                        };
                        let v = if self.eat(":") {
                            self.expr()?
                        } else {
                            let vn = if self.fn_has_macro { self.lookup_var_scope(&f).unwrap_or_else(|| f.clone()) } else { f.clone() };
                            Expr::Var(vn)
                        };
                        fs.push((f, v));
                        if !self.eat(",") {
                            self.expect("}")?;
                            break;
                        }
                    }
                    let lit = Expr::StructLit(name.clone(), fs);
                    // `Alias::<A> { .. }` for `type Alias<U> = S<U, char>`: the alias's arguments in S's places
                    if let Some(an) = &alias_of {
                        if let (Some(Ty::App(sn, aargs)), Some(ap)) = (self.aliases.get(an).cloned(), self.alias_params.get(an).cloned()) {
                            if sn == name && !ap.is_empty() {
                                let m: HashMap<String, Ty> = ap.iter().cloned().enumerate().map(|(k, p)| (p, targs.get(k).cloned().unwrap_or(Ty::Var(u32::MAX)))).collect();
                                targs = aargs.iter().map(|a| subst_params(a, &m)).collect();
                            }
                        }
                    }
                    // `Self { .. }` in a generic impl: the impl's own type arguments
                    if was_self && targs.is_empty() {
                        if let Some(Ty::App(sn, sa)) = &self.self_ty {
                            if *sn == name {
                                targs = sa.clone();
                            }
                        }
                    }
                    let real: Vec<Ty> = targs.iter().filter(|t| !matches!(t, Ty::Var(u32::MAX))).cloned().collect();
                    if !real.is_empty() && (real.len() == targs.len() || alias_of.is_some()) && !name.contains("::") {
                        // `S::<A> { .. }`: the type arguments are kept as the literal's declared type
                        let tn = format!("__sl{}", self.i);
                        return Ok(Expr::Block(Block { stmts: vec![Stmt::Let(Pat::Bind(tn.clone()), Some(Ty::App(name, targs)), Some(lit))], tail: Some(Box::new(Expr::Var(tn))) }));
                    }
                    return Ok(lit);
                }
                if !targs.is_empty() {
                    // `None::<T>` / `E::V::<T>` / `f::<T>` as a value: keep the type arguments as a marker cast
                    return Ok(Expr::Cast(Box::new(Expr::Var(name)), Ty::App("<turbofish>".into(), targs)));
                }
                let name = if self.fn_has_macro && !name.contains("::") {
                    self.lookup_var_scope(&name).unwrap_or(name)
                } else {
                    name
                };
                Ok(Expr::Var(name))
            }
            _ => Err(self.err("expected an expression")),
        }
    }

    fn closure(&mut self) -> R<Expr> {
        let is_move = self.eat_kw("move") || (self.i > 0 && self.t[self.i - 1] == Tok::Ident("move".into()));
        let mut params = Vec::new();
        if !self.eat("||") {
            self.expect("|")?;
            while !self.eat("|") {
                let p = self.pat1()?;
                let t = if self.eat(":") { Some(self.ty()?) } else { None };
                params.push((p, t));
                if self.is("||") {
                    // `|_||x| ..`: this closure's `|` then the next closure's
                    self.t[self.i] = Tok::P("|");
                    self.i += 1;
                    self.t.insert(self.i, Tok::P("|"));
                    let p = self.pos[self.i - 1];
                    self.pos.insert(self.i, p);
                    break;
                }
                if !self.eat(",") {
                    self.expect("|")?;
                    break;
                }
            }
        }
        if self.fn_has_macro {
            self.var_scopes.push(HashMap::new());
            for (p, _) in &mut params {
                self.rename_pat(p);
            }
        }
        let body = if self.eat("->") {
            // `|x| -> T { .. }`: the declared return type types the body
            let rt = self.ty();
            let b = rt.and_then(|rt| {
                let b = Expr::Block(self.block()?);
                Ok(if matches!(rt, Ty::Var(_) | Ty::Never) {
                    b
                } else {
                    Expr::Block(Block { stmts: vec![Stmt::Let(Pat::Bind("__cret".into()), Some(rt), Some(b))], tail: Some(Box::new(Expr::Var("__cret".into()))) })
                })
            });
            b
        } else {
            let saved = self.no_struct;
            self.no_struct = false;
            let e = self.expr();
            self.no_struct = saved;
            e
        };
        if self.fn_has_macro {
            self.var_scopes.pop();
        }
        let body = body?;
        // a `move` closure: its body starts with the marker statement `__move!()` (it owns copies of what it captures)
        let body = if is_move { Expr::Block(Block { stmts: vec![Stmt::Expr(Expr::Macro("__move".into(), vec![]))], tail: Some(Box::new(body)) }) } else { body };
        Ok(Expr::Closure(params, Box::new(body)))
    }

    fn else_part(&mut self) -> R<Option<Box<Expr>>> {
        Ok(if self.eat_kw("else") {
            if self.is_kw("if") {
                Some(Box::new(self.primary()?))
            } else {
                Some(Box::new(Expr::Block(self.block()?)))
            }
        } else {
            None
        })
    }
}

// every `const NAME: T = value;` in the program: NAME -> the value's tokens (also under the bare name for
// associated consts `S::NAME`); names declared twice map to None
fn scan_consts(t: &[Tok]) -> HashMap<String, Option<Vec<Tok>>> {
    let mut m: HashMap<String, Option<Vec<Tok>>> = HashMap::new();
    let mut owners: Vec<Option<String>> = Vec::new(); // per open brace: the impl's self type
    let mut pending: Option<String> = None;
    let mut i = 0;
    while i + 3 < t.len() {
        match &t[i] {
            Tok::P("{") => owners.push(pending.take()),
            Tok::P("}") => {
                owners.pop();
            }
            Tok::Ident(k) if k == "impl" && item_pos(t, i) => {
                // the self type's name: after `for` if there is one, skipping generic arguments
                let mut j = i + 1;
                let mut depth = 0i32;
                let mut last: Option<String> = None;
                while j < t.len() && !(depth == 0 && matches!(t[j], Tok::P("{") | Tok::P(";"))) && t[j] != Tok::Eof {
                    match &t[j] {
                        Tok::P("<") => depth += 1,
                        Tok::P(">") => depth -= 1,
                        Tok::P(">>") => depth -= 2,
                        Tok::Ident(w) if depth == 0 && w == "for" => last = None,
                        Tok::Ident(w) if depth == 0 && w == "where" => break,
                        Tok::Ident(w) if depth == 0 => last = Some(w.clone()),
                        _ => {}
                    }
                    j += 1;
                }
                pending = last;
            }
            _ => {}
        }
        let owner = owners.iter().rev().find_map(|o| o.clone());
        let mut q = i + 1;
        if t[i] == Tok::Ident("const".into()) {
            while matches!(&t[q], Tok::Ident(x) if x == "unsafe" || x == "extern") || matches!(t[q], Tok::Str(_)) {
                q += 1;
            }
        }
        if let (Tok::Ident(k), Tok::Ident(f), Some(Tok::Ident(n))) = (&t[i], &t[q], t.get(q + 1)) {
            if k == "const" && f == "fn" {
                let ii = q - 1;
                // const fn NAME(..) -> T { .. }: keep the tokens from the name to the closing brace
                let mut j = ii + 3;
                while j < t.len() && !matches!(t[j], Tok::P("{") | Tok::P(";") | Tok::Eof) {
                    j += 1;
                }
                let mut depth = 0;
                while j < t.len() {
                    match &t[j] {
                        Tok::P("{") => depth += 1,
                        Tok::P("}") => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        Tok::Eof => break,
                        _ => {}
                    }
                    j += 1;
                }
                let body = t[ii + 1..(j + 1).min(t.len())].to_vec();
                // also under its impl's type (`fn AsciiSet::contains`): method names repeat across types
                if let Some(o) = &owner {
                    let okey = format!("fn {}::{}", o, n);
                    if m.contains_key(&okey) {
                        m.insert(okey, None);
                    } else {
                        m.insert(okey, Some(body.clone()));
                    }
                }
                let key = format!("fn {}", n);
                if m.contains_key(&key) {
                    m.insert(key, None);
                } else {
                    m.insert(key, Some(body));
                }
                i = j + 1;
                continue;
            }
        }
        if let (Tok::Ident(k), Tok::Ident(n), Tok::P(":")) = (&t[i], &t[i + 1], &t[i + 2]) {
            if k == "const" && n != "fn" && !(i > 0 && matches!(t[i - 1], Tok::P("<") | Tok::P(","))) {
                // the type, up to `=` at depth 0
                let mut j = i + 3;
                let mut depth = 0i32;
                while j < t.len() {
                    match &t[j] {
                        Tok::P("(") | Tok::P("[") | Tok::P("{") | Tok::P("<") => depth += 1,
                        Tok::P(")") | Tok::P("]") | Tok::P("}") | Tok::P(">") => depth -= 1,
                        Tok::P(">>") => depth -= 2,
                        Tok::P("=") | Tok::P(";") if depth <= 0 => break,
                        Tok::P("->") | Tok::Eof => break,
                        // a const generic parameter (`<const N: usize, ..>`), not a const item
                        Tok::P(",") if depth <= 0 => break,
                        _ => {}
                    }
                    if depth < 0 {
                        break;
                    }
                    j += 1;
                }
                if t.get(j) == Some(&Tok::P("=")) {
                    let st = j + 1;
                    let mut k = st;
                    let mut depth = 0i32;
                    while k < t.len() {
                        match &t[k] {
                            Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                            Tok::P(")") | Tok::P("]") | Tok::P("}") => depth -= 1,
                            Tok::P(";") if depth == 0 => break,
                            Tok::Eof => break,
                            _ => {}
                        }
                        if depth < 0 {
                            break;
                        }
                        k += 1;
                    }
                    let v = t[st..k].to_vec();
                    if let Some(o) = &owner {
                        m.insert(format!("{}::{}", o, n), Some(v.clone()));
                    }
                    // an associated const (directly inside an impl block) is only `Type::NAME`: it must not make a
                    // free const of the same name ambiguous (jiff's `LEN`s vs bytes' `const LEN: usize = 16`)
                    let associated = matches!(owners.last(), Some(Some(_)));
                    if associated {
                        i = k;
                        continue;
                    }
                    match m.get(n) {
                        Some(Some(old)) if *old != v => {
                            m.insert(n.clone(), None);
                        }
                        Some(_) => {}
                        None => {
                            m.insert(n.clone(), Some(v));
                        }
                    }
                    i = k;
                    continue;
                }
            }
        }
        i += 1;
    }
    m
}

// a literal expression's text, for concat!
fn lit_string(e: &Expr) -> Option<String> {
    Some(match e {
        Expr::Str(s) => s.clone(),
        Expr::Int(s) | Expr::Float(s) => {
            let mut t = s.clone();
            for suf in ["i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64"] {
                if !s.starts_with("0x") && t.ends_with(suf) {
                    t.truncate(t.len() - suf.len());
                    break;
                }
            }
            t
        }
        Expr::Char(c) => char::from_u32(*c)?.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Un("-", x) => format!("-{}", lit_string(x)?),
        Expr::Block(b) if b.stmts.is_empty() => lit_string(b.tail.as_deref()?)?,
        _ => return None,
    })
}

// `if <let chain> { t } else { e }` as nested if / if let (the else branch is repeated at each level)
fn chain_if(items: Vec<(Option<Pat>, Expr)>, t: Block, el: Option<Box<Expr>>) -> Expr {
    // `if a && let P = b { T } else { E }`  =>  'chain: { if a { if let P = b { break 'chain T } } E }
    // Leaving the nested conditions ends every binding and temporary of the chain (newest first) before E runs.
    if items.len() == 1 {
        let (p, e) = items.into_iter().next().unwrap();
        return match p {
            Some(p) => Expr::IfLet(p, Box::new(e), t, el),
            None => Expr::If(Box::new(e), t, el),
        };
    }
    thread_local! {
        static CHAINS: std::cell::Cell<usize> = Default::default();
    }
    let label = format!("__chain{}", CHAINS.with(|c| c.replace(c.get() + 1)));
    let mut body = Block { stmts: vec![], tail: Some(Box::new(Expr::Break(Some(label.clone()), Some(Box::new(Expr::Block(t)))))) };
    let mut out = None;
    for (p, e) in items.into_iter().rev() {
        let x = match p {
            Some(p) => Expr::IfLet(p, Box::new(e), body, None),
            None => Expr::If(Box::new(e), body, None),
        };
        body = Block { stmts: vec![], tail: Some(Box::new(x.clone())) };
        out = Some(x);
    }
    Expr::Loop(Some(format!("blk:{}", label)), Block { stmts: vec![Stmt::Expr(out.unwrap())], tail: el })
}

// is the keyword at i at the start of an item (not `impl Trait` in a type)?
fn item_pos(t: &[Tok], i: usize) -> bool {
    i == 0 || matches!(&t[i - 1], Tok::P("}") | Tok::P(";") | Tok::P("{") | Tok::P("]") | Tok::P(")")) || matches!(&t[i - 1], Tok::Ident(k) if k == "unsafe" || k == "pub" || k == "default" || k == "auto")
}

// names declared by more than one item (fn, struct, enum, union, trait, type, static, const), not counting
// impl / trait members
fn scan_dup_items(t: &[Tok]) -> std::collections::HashSet<String> {
    let mut seen = std::collections::HashSet::new();
    let mut dup = std::collections::HashSet::new();
    let mut stack: Vec<bool> = Vec::new();
    let mut last_kw_assoc = false;
    for i in 0..t.len() {
        match &t[i] {
            Tok::Ident(k) if (k == "impl" || k == "trait") && item_pos(t, i) => last_kw_assoc = true,
            Tok::Ident(k) if k == "fn" || k == "mod" || k == "struct" || k == "enum" || k == "union" => last_kw_assoc = false,
            Tok::P("{") => {
                stack.push(last_kw_assoc);
                last_kw_assoc = false;
            }
            Tok::P("}") => {
                stack.pop();
            }
            _ => {}
        }
        if let (Tok::Ident(k), Some(Tok::Ident(n))) = (&t[i], t.get(i + 1)) {
            let after = t.get(i + 2).cloned().unwrap_or(Tok::Eof);
            let item = match k.as_str() {
                "fn" | "struct" | "enum" | "trait" => true,
                "union" => matches!(after, Tok::P("{") | Tok::P("<")),
                "type" => matches!(after, Tok::P("=") | Tok::P("<")),
                "static" | "const" => after == Tok::P(":"),
                _ => false,
            };
            if item && !stack.last().copied().unwrap_or(false) && n != "fn" && n != "mut" && n != "_" && !(i > 0 && t[i - 1] == Tok::P("$")) {
                if !seen.insert(n.clone()) {
                    dup.insert(n.clone());
                }
            }
        }
    }
    dup
}

thread_local! {
    // the generic arguments of the const fns being evaluated (innermost last)
    static CONST_TYS: std::cell::RefCell<Vec<HashMap<String, Ty>>> = Default::default();
    // const fn calls left for the current constant: a recursive const fn (`fib(n - 1) + fib(n - 2)`) can branch
    // exponentially within the depth limit
    static CONST_FUEL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn const_ty_subst(t: &Ty) -> Ty {
    CONST_TYS.with(|c| match c.borrow().last() {
        Some(m) => subst_params(t, m),
        None => t.clone(),
    })
}

// item-level type aliases (not associated types inside impl / trait blocks): name -> tokens `type .. ;`
fn scan_aliases(t: &[Tok]) -> HashMap<String, Vec<Tok>> {
    let mut m: HashMap<String, Vec<Tok>> = HashMap::new();
    let mut dup = std::collections::HashSet::new();
    let mut stack: Vec<bool> = Vec::new(); // is this brace an impl / trait body?
    let mut last_kw_assoc = false;
    let mut i = 0;
    while i < t.len() {
        match &t[i] {
            Tok::Ident(k) if (k == "impl" || k == "trait") && item_pos(t, i) => last_kw_assoc = true,
            Tok::Ident(k) if k == "fn" || k == "mod" || k == "struct" || k == "enum" || k == "union" => last_kw_assoc = false,
            Tok::P("{") => {
                stack.push(last_kw_assoc);
                last_kw_assoc = false;
            }
            Tok::P("}") => {
                stack.pop();
            }
            Tok::Ident(k) if k == "type" && !stack.last().copied().unwrap_or(false) => {
                if let Some(Tok::Ident(n)) = t.get(i + 1) {
                    let mut j = i;
                    while j < t.len() && !matches!(t[j], Tok::P(";") | Tok::P("{") | Tok::P("}") | Tok::Eof) {
                        j += 1;
                    }
                    if t.get(j) == Some(&Tok::P(";")) && t[i..j].contains(&Tok::P("=")) {
                        if m.insert(n.clone(), t[i..=j].to_vec()).is_some() {
                            dup.insert(n.clone());
                        }
                        i = j;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    for d in dup {
        m.remove(&d);
    }
    m
}

// an integer literal's value (hex / octal / binary, `_` separators and a type suffix allowed)
pub fn int_lit(s: &str) -> Option<i128> {
    let s = s.replace('_', "");
    let (radix, body) = if let Some(h) = s.strip_prefix("0x") { (16, h.to_string()) } else if let Some(o) = s.strip_prefix("0o") { (8, o.to_string()) } else if let Some(b) = s.strip_prefix("0b") { (2, b.to_string()) } else { (10, s.clone()) };
    let digits: String = body.chars().take_while(|c| c.is_digit(radix)).collect();
    u128::from_str_radix(&digits, radix).ok().map(|v| v as i128)
}

fn int_bits(k: &str) -> Option<(u32, bool)> {
    Some(match k {
        "i8" => (8, true),
        "i16" => (16, true),
        "i32" => (32, true),
        "i64" | "isize" => (64, true),
        "i128" => (128, true),
        "u8" => (8, false),
        "u16" => (16, false),
        "u32" => (32, false),
        "u64" | "usize" => (64, false),
        "u128" => (128, false),
        _ => return None,
    })
}

fn wrap_int(v: i128, k: &str) -> i128 {
    match int_bits(k) {
        Some((128, _)) | None => v,
        Some((b, signed)) => {
            let m = (v as u128) & ((1u128 << b) - 1);
            if signed && m >> (b - 1) & 1 == 1 { (m as i128) - (1i128 << b) } else { m as i128 }
        }
    }
}

impl<'a> Parser<'a> {
    // `type A = S<..>;`: the struct / enum name an alias stands for (None when n is not an alias of one)
    fn alias_head(&mut self, n: &str) -> Option<String> {
        if self.struct_names.contains(n) || self.gparams.iter().any(|g| g == n) {
            return None;
        }
        if !self.aliases.contains_key(n) {
            let toks = self.alias_src.get(n).cloned()?;
            let mut sp = self.sub_parser(&toks);
            sp.gparams.clear();
            sp.i = 2;
            let ap = sp.generics().ok()?;
            note_alias_defaults(n, &sp.last_gen);
            sp.gparams = ap.clone();
            sp.where_clause().ok()?;
            sp.expect("=").ok()?;
            let t = sp.ty().ok()?;
            std::rc::Rc::make_mut(&mut self.aliases).insert(n.to_string(), t);
            std::rc::Rc::make_mut(&mut self.alias_params).insert(n.to_string(), ap);
        }
        // an alias of a std type flint lowers to something else (`type R = AtomicU64;`, an integer underneath):
        // `R::new(..)` is the std type's own `AtomicU64::new`
        if let Some(toks) = self.alias_src.get(n) {
            if let Some(Tok::Ident(last)) = toks.iter().rev().find(|t| matches!(t, Tok::Ident(_))) {
                if last.starts_with("Atomic") && toks.iter().rev().nth(1).map_or(false, |t| matches!(t, Tok::Ident(_) | Tok::P("::"))) {
                    return Some(last.clone());
                }
            }
        }
        match self.aliases.get(n)? {
            Ty::Named(m) | Ty::App(m, _) if m != n => Some(m.clone()),
            _ => None,
        }
    }

    // does the program declare its own trait of this name (shadowing std's)?
    fn declares_trait(&self, n: &str) -> bool {
        self.trait_names.contains(n)
    }

    // the value of a named constant standing alone as a generic argument (`::<FOUR>`, `::<N>` with a local const N)
    fn named_const_arg(&self) -> Option<i128> {
        let Tok::Ident(n) = self.peek() else { return None };
        if !matches!(self.peek_at(1), Tok::P(",") | Tok::P(">") | Tok::P(">>")) || self.gparams.contains(n) || self.struct_names.contains(n) {
            return None;
        }
        // a local constant renamed for its block (`N__l3`) is declared under its own name
        let base = match n.rsplit_once("__l") {
            Some((b, k)) if !b.is_empty() && !k.is_empty() && k.bytes().all(|c| c.is_ascii_digit()) => b,
            _ => n.as_str(),
        };
        if !matches!(self.const_toks.get(base), Some(Some(_))) || self.aliases.contains_key(base) {
            return None;
        }
        self.const_eval(&Expr::Var(base.to_string())).filter(|k| *k >= 0)
    }

    // a parser over a token slice that shares this one's macros, constants and aliases
    fn sub_parser(&self, toks: &[Tok]) -> Parser<'a> {
        let mut t = toks.to_vec();
        t.push(Tok::Eof);
        Parser { gen_defaults: self.gen_defaults.clone(), last_gen: vec![], pos: vec![self.pos.get(self.i).copied().unwrap_or(0); t.len()], t, _l: std::marker::PhantomData, macros: self.macros.clone(), expansions: 0, i: 0, self_ty: self.self_ty.clone(), self_name: self.self_name.clone(), gparams: self.gparams.clone(), no_struct: false, consts: self.consts.clone(), gt: false, mod_depth: 0, aliases: self.aliases.clone(), alias_params: self.alias_params.clone(), impl_n: 0, impl_params: vec![], derives: vec![], in_ret: false, cfg_off: false, local_uses: vec![], const_generics: self.const_generics.clone(), struct_names: self.struct_names.clone(), enum_names: self.enum_names.clone(), trait_names: self.trait_names.clone(), const_toks: self.const_toks.clone(), enum_discr: self.enum_discr.clone(), const_env: Default::default(), alias_src: self.alias_src.clone(), mod_names: self.mod_names.clone(), fn_bound_pos: vec![], assoc_bound_pos: vec![], impl_assoc_bounds: vec![], thread_locals: self.thread_locals.clone(), dup_items: self.dup_items.clone(), renames: 0, macro_block: false, bounds: vec![], fn_bounds: HashMap::new(), extra_funcs: vec![], last_item: None, last_binds: vec![], self_box: false, self_wrap: None, seen_types: Default::default(), var_scopes: vec![], var_seq: 0, fn_has_macro: false, in_hr: self.in_hr, in_type_name: self.in_type_name, scope_path: vec![], life_arity: self.life_arity.clone() }
    }

    fn const_value_of(&self, toks: &[Tok], d: usize) -> Option<Expr> {
        let mut sp = self.sub_parser(toks);
        let v = sp.expr().ok()?;
        if sp.peek() != &Tok::Eof {
            return None;
        }
        self.const_value(&v, d + 1)
    }

    // resolve named constants, tuple fields and array indexing down to a literal-ish expression
    fn const_value(&self, e: &Expr, d: usize) -> Option<Expr> {
        if d > 64 {
            return None;
        }
        match e {
            Expr::Var(n) if self.const_env.borrow().last().map_or(false, |m| m.contains_key(n)) => {
                let v = self.const_env.borrow().last().unwrap()[n].clone();
                Some(v)
            }
            Expr::Call(..) if self.const_env.borrow().len() < 32 && self.const_fn_of(e).is_some() => self.const_call(e, d + 1),
            Expr::Var(n) => {
                let last = n.rsplit("::").next().unwrap_or(n);
                let n2 = match (n.strip_prefix("Self::"), &self.self_name) {
                    (Some(r), Some(sn)) => format!("{}::{}", sn, r),
                    _ => n.clone(),
                };
                let n = &n2;
                match self.const_toks.get(n.as_str()).or_else(|| if n.contains("::") && !self.const_toks.contains_key(n.as_str()) && self.const_toks.keys().any(|k| k.ends_with(&format!("::{}", last)) && k != last) && n.split("::").count() >= 2 { None } else { self.const_toks.get(last) }) {
                    None if unhygiene_l(n) => {
                        // a block-local constant renamed for its block (`FOO__l2`): its own declaration
                        let k = self.t.windows(3).position(|w| matches!(w, [Tok::Ident(c), Tok::Ident(x), Tok::P(":")] if c == "const" && x == n))?;
                        let mut j = k + 3;
                        while j < self.t.len() && self.t[j] != Tok::P("=") {
                            j += 1;
                        }
                        let mut depth = 0i32;
                        let mut toks = Vec::new();
                        for t in self.t.iter().skip(j + 1) {
                            match t {
                                Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                                Tok::P(")") | Tok::P("]") | Tok::P("}") => depth -= 1,
                                Tok::P(";") if depth == 0 => break,
                                Tok::Eof => return None,
                                _ => {}
                            }
                            toks.push(t.clone());
                        }
                        self.const_value_of(&toks, d)
                    }
                    Some(Some(toks)) => {
                        thread_local!(static DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) });
                        if DEPTH.with(|x| x.get()) > 32 {
                            return None; // a constant defined in terms of itself
                        }
                        DEPTH.with(|x| x.set(x.get() + 1));
                        let r = self.const_value_of(toks, d);
                        DEPTH.with(|x| x.set(x.get() - 1));
                        r
                    }
                    Some(None) => None,
                    None => Some(e.clone()),
                }
            }
            Expr::Field(b, f) => match self.const_value(b, d + 1).map(|v| match v {
                Expr::Ref(_, x) => *x, // a field through a reference (`self.mask` for `&self`)
                v => v,
            })? {
                Expr::Tuple(v) => self.const_value(v.get(f.parse::<usize>().ok()?)?, d + 1),
                Expr::Call(_, _, v) => self.const_value(v.get(f.parse::<usize>().ok()?)?, d + 1),
                Expr::StructLit(_, fs) => self.const_value(&fs.iter().find(|(n, _)| n == f)?.1, d + 1),
                _ => None,
            },
            Expr::Index(b, ix) => match self.const_value(b, d + 1)? {
                Expr::Array(v) => self.const_value(v.get(self.const_eval_d(ix, d + 1)? as usize)?, d + 1),
                Expr::Repeat(x, n) => {
                    if (self.const_eval_d(ix, d + 1)? as usize) < n {
                        self.const_value(&x, d + 1)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Expr::Block(b) if b.stmts.is_empty() => self.const_value(b.tail.as_ref()?, d + 1),
            // #[track_caller] bookkeeping around an index: the index itself
            Expr::Macro(n, a) if n == "__track" && !a.is_empty() => self.const_value(&a[0], d + 1),
            _ => Some(e.clone()),
        }
    }

    // the size of a type whose layout we know without the type checker
    fn const_size(&self, t: &Ty) -> Option<(i128, i128)> {
        let t = &const_ty_subst(t);
        Some(match t {
            Ty::Int(k) => {
                let b = int_bits(k)?.0 as i128 / 8;
                (b, b.min(16))
            }
            Ty::Float(k) => if *k == "f32" { (4, 4) } else { (8, 8) },
            Ty::Bool => (1, 1),
            Ty::Char => (4, 4),
            Ty::Unit => (0, 1),
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) | Ty::Weak(i) => match &**i {
                Ty::Slice(_) | Ty::Str | Ty::Dyn(_) => (16, 8),
                _ => (8, 8),
            },
            Ty::Str => (16, 8),
            Ty::FnPtr(..) => (8, 8),
            Ty::Named(n) if simd_bytes(n).is_some() => {
                let b = simd_bytes(n)? as i128;
                (b, b)
            }
            Ty::Array(i, n) => {
                let (s, a) = self.const_size(i)?;
                (s * *n as i128, a)
            }
            Ty::Tuple(ts) => {
                // rustc reorders fields: largest alignment first, so there is padding only at the end
                let mut size = 0;
                let mut al = 1;
                for t in ts {
                    let (s, a) = self.const_size(t)?;
                    size += s;
                    al = al.max(a);
                }
                ((size + al - 1) / al * al, al)
            }
            _ => return None,
        })
    }

    // a constant's value as an expression: an integer when it evaluates to one, else its resolved form
    fn const_bind_value(&self, e: &Expr, d: usize) -> Option<Expr> {
        fn boolish(e: &Expr) -> bool {
            match e {
                Expr::Bool(_) => true,
                Expr::Bin(op, ..) => matches!(*op, "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||"),
                Expr::Un("!", x) => boolish(x),
                _ => false,
            }
        }
        if boolish(e) {
            return Some(Expr::Bool(self.const_eval_d(e, d + 1)? != 0));
        }
        if let Some(v) = self.const_eval_d(e, d + 1) {
            return Some(if v < 0 { Expr::Un("-", Box::new(Expr::Int((-v).to_string()))) } else { Expr::Int(v.to_string()) });
        }
        let v = self.const_value(e, d + 1)?;
        // array / struct / tuple literals hold resolved elements
        Some(match v {
            Expr::Array(xs) => Expr::Array(xs.iter().map(|x| self.const_bind_value(x, d + 1)).collect::<Option<Vec<_>>>()?),
            Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|x| self.const_bind_value(x, d + 1)).collect::<Option<Vec<_>>>()?),
            Expr::StructLit(n, fs) => Expr::StructLit(n, fs.iter().map(|(f, x)| Some((f.clone(), self.const_bind_value(x, d + 1)?))).collect::<Option<Vec<_>>>()?),
            v => v,
        })
    }

    // the `const fn` a call names
    fn const_fn_of(&self, e: &Expr) -> Option<Func> {
        let Expr::Call(n, _, args) = e else { return None };
        if n.starts_with("std::") {
            return None; // a std function (`std::mem::size_of`), never a program's const fn of the same name
        }
        let last = n.rsplit("::").next().unwrap_or(n);
        // `Type::f` / a method whose receiver's type is known (`Type::f` spelled by the caller): that type's fn
        let owned = n.rsplit_once("::").and_then(|(o, l)| self.const_toks.get(&format!("fn {}::{}", o.rsplit("::").next().unwrap_or(o), l)).cloned().flatten());
        let toks = match owned {
            Some(t) => t,
            None => self.const_toks.get(&format!("fn {}", last))?.clone()?,
        };
        let mut sp = self.sub_parser(&toks);
        sp.gparams.clear();
        let f = sp.func(None, vec![], None).ok()?;
        if f.params.len() != args.len() {
            return None;
        }
        Some(f)
    }

    // an expression whose value is a bool (so `!` is logical, not bitwise, on its 0/1 constant value)
    fn const_is_bool(&self, e: &Expr) -> bool {
        match e {
            Expr::Bool(_) => true,
            Expr::Bin(op, _, _) => matches!(*op, "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||"),
            Expr::Un("!", x) => self.const_is_bool(x),
            Expr::Block(b) => b.tail.as_deref().map_or(false, |t| self.const_is_bool(t)),
            Expr::MCall(_, m, t, a) => self.const_fn_of(&Expr::Call(m.clone(), t.clone(), a.clone())).map_or(false, |f| f.ret == Ty::Bool),
            Expr::Call(..) => self.const_fn_of(e).map_or(false, |f| f.ret == Ty::Bool),
            _ => false,
        }
    }

    // a call of a `const fn`: its body evaluated with the arguments bound
    fn const_call(&self, e: &Expr, d: usize) -> Option<Expr> {
        if CONST_FUEL.with(|f| {
            let n = f.get();
            f.set(n.saturating_sub(1));
            n == 0
        }) {
            return None;
        }
        let f = self.const_fn_of(e)?;
        let Expr::Call(_, targs, args) = e else { return None };
        // generic arguments: the callee's type parameters, for size_of::<T>() in its body
        let tmap: HashMap<String, Ty> = f.generics.iter().cloned().zip(targs.iter().map(|t| const_ty_subst(t))).collect();
        // the arguments are evaluated in the caller's context
        let mut env = HashMap::new();
        for ((p, _), a) in f.params.iter().zip(args) {
            match p {
                Pat::Bind(pn) => {
                    env.insert(pn.clone(), self.const_bind_value(a, d + 1)?);
                }
                _ => return None,
            }
        }
        CONST_TYS.with(|c| c.borrow_mut().push(tmap));
        self.const_env.borrow_mut().push(env);
        let r = self.const_block_value(&f.body, d + 1);
        self.const_env.borrow_mut().pop();
        CONST_TYS.with(|c| c.borrow_mut().pop());
        r
    }

    fn const_block_value(&self, b: &Block, d: usize) -> Option<Expr> {
        for st in &b.stmts {
            match st {
                Stmt::Let(Pat::Bind(n), _, Some(e)) => {
                    let v = self.const_bind_value(e, d + 1)?;
                    self.const_env.borrow_mut().last_mut()?.insert(n.clone(), v);
                }
                Stmt::Expr(Expr::Closure(..)) => {} // no effect
                // `return x;` as the last statement: its value
                Stmt::Expr(Expr::Return(Some(e))) => return self.const_bind_value(e, d + 1),
                _ => return None,
            }
        }
        match b.tail.as_deref()? {
            Expr::Return(Some(e)) => self.const_bind_value(e, d + 1),
            e => self.const_bind_value(e, d + 1),
        }
    }

    // a const fn body / block: `let` bindings, then the tail (early `return` is not handled)
    fn const_block(&self, b: &Block, d: usize) -> Option<i128> {
        let v = self.const_block_value(b, d)?;
        self.const_eval_d(&v, d + 1)
    }

    pub fn const_eval(&self, e: &Expr) -> Option<i128> {
        self.const_eval_d(e, 0)
    }

    fn const_eval_d(&self, e: &Expr, d: usize) -> Option<i128> {
        if d > 64 {
            return None;
        }
        // a call wrapped for #[track_caller] (`__track(call, location)`): the call's value
        if let Expr::Macro(m, a) = e {
            if m == "__track" && !a.is_empty() {
                return self.const_eval_d(&a[0], d + 1);
            }
        }
        // `b"PaxHeaders/".len()` / `"abc".len()` in an array length
        if let Expr::MCall(r, m, _, a) = e {
            if m == "len" && a.is_empty() {
                // `CONST_TABLE.len()`: count the named constant's elements (`const T: &[X] = &[..]`, `[X; 3]`)
                if let Expr::Var(name) = &**r {
                    // the elements of the initializer `&[a, b, ..]` / `[a, b, ..]`, counted from its tokens (the
                    // elements need not be evaluable: `Tag::new(b"nukt")`)
                    if let Some(Some(toks)) = self.const_toks.get(name.as_str()) {
                        let mut k = 0;
                        while matches!(toks.get(k), Some(Tok::P("&"))) || matches!(toks.get(k), Some(Tok::Ident(w)) if w == "mut") {
                            k += 1;
                        }
                        if matches!(toks.get(k), Some(Tok::P("["))) {
                            let (mut depth, mut n, mut any, mut last_comma, mut semi) = (0i32, 0i128, false, false, false);
                            for t in &toks[k..] {
                                match t {
                                    Tok::P("[") | Tok::P("(") | Tok::P("{") => {
                                        depth += 1;
                                        if depth > 1 { any = true; last_comma = false; }
                                    }
                                    Tok::P("]") | Tok::P(")") | Tok::P("}") => {
                                        depth -= 1;
                                        if depth == 0 { break; }
                                    }
                                    Tok::P(",") if depth == 1 => { n += 1; last_comma = true; }
                                    Tok::P(";") if depth == 1 => { semi = true; }
                                    _ if depth >= 1 => { any = true; last_comma = false; }
                                    _ => {}
                                }
                            }
                            if !semi {
                                return Some(if !any { 0 } else if last_comma { n } else { n + 1 });
                            }
                        }
                    }
                    let mut v = self.const_value(r, d + 1);
                    if let Some(Expr::Ref(_, x)) = &v {
                        v = Some((**x).clone());
                    }
                    match v {
                        Some(Expr::Array(items)) => return Some(items.len() as i128),
                        Some(Expr::Str(s)) => return Some(s.len() as i128),
                        _ => {}
                    }
                }
                match &**r {
                    Expr::Str(s) => return Some(s.len() as i128),
                    Expr::Ref(_, x) => match &**x {
                        Expr::Array(v) => return Some(v.len() as i128),
                        Expr::Cast(y, _) if matches!(&**y, Expr::Array(v) if v.is_empty()) => return Some(0),
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        if d == 0 {
            CONST_FUEL.with(|f| f.set(100_000));
        }
        let ev = |x: &Expr| self.const_eval_d(x, d + 1);
        let e = self.const_value(e, d)?;
        Some(match &e {
            Expr::Int(s) => {
                let v = int_lit(s)?;
                match s.trim_start_matches(|c: char| c.is_ascii_hexdigit() || c == 'x' || c == 'o' || c == '_') {
                    k if int_bits(k).is_some() => wrap_int(v, k),
                    _ => v,
                }
            }
            Expr::Bool(b) => *b as i128,
            Expr::Char(c) => *c as i128,
            Expr::Deref(x) => match self.const_value(x, d + 1)? {
                Expr::Ref(_, e) => ev(&e)?,
                _ => return None,
            },
            Expr::Un("-", x) => -ev(x)?,
            Expr::Un("!", x) => match self.const_value(x, d + 1)? {
                Expr::Bool(b) => !b as i128,
                _ if self.const_is_bool(x) => (ev(x)? == 0) as i128,
                _ => !ev(x)?,
            },
            Expr::Bin(op, a, b) => {
                let (x, y) = (ev(a)?, ev(b)?);
                match *op {
                    "+" => x.checked_add(y)?,
                    "-" => x.checked_sub(y)?,
                    "*" => x.checked_mul(y)?,
                    "/" => x.checked_div(y)?,
                    "%" => x.checked_rem(y)?,
                    "<<" => x.checked_shl(y as u32)?,
                    ">>" => x >> (y.min(127) as u32),
                    "&" => x & y,
                    "|" => x | y,
                    "^" => x ^ y,
                    "==" => (x == y) as i128,
                    "!=" => (x != y) as i128,
                    "<" => (x < y) as i128,
                    ">" => (x > y) as i128,
                    "<=" => (x <= y) as i128,
                    ">=" => (x >= y) as i128,
                    "&&" => (x != 0 && y != 0) as i128,
                    "||" => (x != 0 || y != 0) as i128,
                    _ => return None,
                }
            }
            Expr::Cast(x, t) => {
                let v = ev(x)?;
                match t {
                    Ty::Int(k) => wrap_int(v, k),
                    Ty::Bool | Ty::Char => v,
                    _ => return None,
                }
            }
            Expr::If(c, t, f) => {
                if ev(c)? != 0 {
                    ev(t.tail.as_ref()?)?
                } else {
                    match f.as_deref()? {
                        Expr::Block(b) => ev(b.tail.as_ref()?)?,
                        x => ev(x)?,
                    }
                }
            }
            Expr::Var(n) => {
                if let Some(v) = self.enum_discr.get(n.as_str()) {
                    return Some(*v as i128);
                }
                let (ty, c) = n.rsplit_once("::")?;
                let ty = ty.rsplit("::").next().unwrap();
                let (bits, signed) = int_bits(ty)?;
                match c {
                    "MAX" => if signed { (1i128 << (bits - 1)) - 1 } else if bits == 128 { u128::MAX as i128 } else { (1i128 << bits) - 1 },
                    "MIN" => if signed { -(1i128 << (bits - 1)) } else { 0 },
                    "BITS" => bits as i128,
                    _ => return None,
                }
            }
            Expr::Call(n, targs, args) if args.is_empty() && targs.len() == 1 && (n.ends_with("size_of") || n.ends_with("align_of")) => {
                let (s, a) = self.const_size(&targs[0])?;
                if n.ends_with("size_of") { s } else { a }
            }
            Expr::Call(..) if self.const_env.borrow().len() < 32 => {
                // a call of a `const fn`: evaluate its body with the arguments bound
                let v = self.const_call(&e, d + 1)?;
                ev(&v)?
            }
            Expr::Block(b) => {
                let env = self.const_env.borrow().last().cloned().unwrap_or_default();
                self.const_env.borrow_mut().push(env);
                let r = self.const_block(b, d + 1);
                self.const_env.borrow_mut().pop();
                r?
            }
            Expr::MCall(r, m, _, a) if a.is_empty() && m == "len" => match self.const_value(r, d + 1)? {
                Expr::Str(s) => s.len() as i128,
                Expr::MCall(s, m, _, _) if m == "as_bytes" => match *s {
                    Expr::Str(s) => s.len() as i128,
                    _ => return None,
                },
                Expr::Array(v) => v.len() as i128,
                Expr::Repeat(_, n) => n as i128,
                _ => return None,
            },
            // a const fn method on a constant value (`CONTROLS.contains(0x00)`)
            Expr::MCall(r, m, targs, a) if !matches!(m.as_str(), "ilog10" | "ilog2" | "count_ones" | "pow" | "min" | "max" | "abs" | "isqrt" | "len") && self.const_env.borrow().len() < 32 => {
                let recv = self.const_bind_value(r, d + 1)?;
                let owner = match &recv {
                    Expr::StructLit(o, _) => Some(o.clone()),
                    Expr::Ref(_, x) => match &**x {
                        Expr::StructLit(o, _) => Some(o.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let call = Expr::Call(owner.map_or(m.clone(), |o| format!("{}::{}", o, m)), targs.clone(), a.clone());
                let f = self.const_fn_of(&call)?;
                if f.self_kind.is_none() {
                    return None;
                }
                let mut env = HashMap::new();
                env.insert("self".to_string(), recv);
                for ((p, _), x) in f.params.iter().zip(a) {
                    match p {
                        Pat::Bind(pn) => {
                            env.insert(pn.clone(), self.const_bind_value(x, d + 1)?);
                        }
                        _ => return None,
                    }
                }
                self.const_env.borrow_mut().push(env);
                let v = self.const_block_value(&f.body, d + 1);
                self.const_env.borrow_mut().pop();
                ev(&v?)?
            }
            // integer methods usable in constants (`u8::MAX.ilog10() as usize + 1`)
            Expr::MCall(r, m, _, a) if a.len() <= 1 && matches!(m.as_str(), "ilog10" | "ilog2" | "count_ones" | "pow" | "min" | "max" | "abs" | "isqrt") => {
                let v = ev(r)?;
                let x = match a.first() {
                    Some(x) => Some(ev(x)?),
                    None => None,
                };
                match (m.as_str(), x) {
                    // a negative value here is u128::MAX's bit pattern (constants are evaluated in i128)
                    ("ilog10", None) if v != 0 => (v as u128).ilog10() as i128,
                    ("ilog2", None) if v != 0 => (v as u128).ilog2() as i128,
                    ("count_ones", None) => (v as u128).count_ones() as i128,
                    ("abs", None) => v.checked_abs()?,
                    ("isqrt", None) if v >= 0 => v.isqrt(),
                    ("pow", Some(e)) if (0..128).contains(&e) => v.checked_pow(e as u32)?,
                    ("min", Some(e)) => v.min(e),
                    ("max", Some(e)) => v.max(e),
                    _ => return None,
                }
            }
            _ => return None,
        })
    }
}

// ---- macro_rules! matching and transcription
#[derive(Debug, Clone)]
enum Bind {
    One(Vec<Tok>, bool), // tokens, is an expression (wrapped in parens when substituted)
    Many(Vec<HashMap<String, Bind>>),
}

fn tree_len(t: &[Tok], i: usize) -> usize {
    // length of the token tree starting at i
    match t.get(i) {
        Some(Tok::P("(")) | Some(Tok::P("[")) | Some(Tok::P("{")) => {
            let mut depth = 0;
            let mut j = i;
            while j < t.len() {
                match &t[j] {
                    Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                    Tok::P(")") | Tok::P("]") | Tok::P("}") => {
                        depth -= 1;
                        if depth == 0 {
                            return j + 1 - i;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            t.len() - i
        }
        Some(_) => 1,
        None => 0,
    }
}

// the end of a repetition group `$( ... )` in a pattern or body starting at the `(`
fn rep_group(p: &[Tok], i: usize) -> (Vec<Tok>, usize) {
    let n = tree_len(p, i);
    (p[i + 1..i + n - 1].to_vec(), i + n)
}

// match pattern `p` against input `t`; returns how many input tokens were consumed
fn mmatch(p: &[Tok], t: &[Tok], b: &mut HashMap<String, Bind>) -> Option<usize> {
    let mut i = 0; // pattern
    let mut j = 0; // input
    while i < p.len() {
        if p[i] == Tok::P("$") {
            match p.get(i + 1) {
                Some(Tok::Ident(name)) if p.get(i + 2) == Some(&Tok::P(":")) => {
                    let frag = match p.get(i + 3) {
                        Some(Tok::Ident(f)) => f.clone(),
                        _ => return None,
                    };
                    // what follows this fragment in the pattern (a literal token), if anything
                    let follow = p.get(i + 4).filter(|x| **x != Tok::P("$")).cloned();
                    let n = match frag.as_str() {
                        "vis" => {
                            // possibly empty: pub, pub(crate), pub(in path)
                            if t.get(j) == Some(&Tok::Ident("pub".into())) {
                                if t.get(j + 1) == Some(&Tok::P("(")) && matches!(t.get(j + 2), Some(Tok::Ident(k)) if k == "crate" || k == "self" || k == "super" || k == "in") {
                                    1 + tree_len(t, j + 1)
                                } else {
                                    1
                                }
                            } else {
                                0
                            }
                        }
                        "ident" | "lifetime" => {
                            if matches!(t.get(j), Some(Tok::Ident(_)) | Some(Tok::Lifetime(_))) { 1 } else { return None }
                        }
                        "literal" => {
                            let neg = t.get(j) == Some(&Tok::P("-"));
                            let k = j + neg as usize;
                            match t.get(k) {
                                Some(Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::DocStr(_) | Tok::Char(_)) => 1 + neg as usize,
                                Some(Tok::Ident(x)) if x == "true" || x == "false" => 1,
                                _ => return None,
                            }
                        }
                        "tt" => {
                            if matches!(t.get(j), None | Some(Tok::P(")") | Tok::P("]") | Tok::P("}"))) {
                                return None;
                            }
                            tree_len(t, j)
                        }
                        "block" => {
                            if t.get(j) != Some(&Tok::P("{")) {
                                return None;
                            }
                            tree_len(t, j)
                        }
                        _ => {
                            // expr / ty / pat / path / stmt / item: token trees up to a separator
                            let starts_ok = match (frag.as_str(), t.get(j)) {
                                ("ty", Some(Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::DocStr(_) | Tok::Char(_) | Tok::ByteStr(_))) => false,
                                ("path", Some(Tok::Ident(_) | Tok::P("::") | Tok::P("<"))) => true,
                                ("path", _) => false,
                                (_, None) => false,
                                _ => true,
                            };
                            if !starts_ok {
                                return None;
                            }
                            let mut k = j;
                            let mut angle = 0i32; // inside `<..>` of a type or path
                            let typeish = frag == "ty" || frag == "path";
                            while k < t.len() {
                                if !typeish && (frag == "expr" || frag == "stmt") {
                                    // generic arguments in an expression: `<T as Tr>::f`, `f::<A, B>`
                                    let was = angle;
                                    match &t[k] {
                                        Tok::P("<") if angle > 0 || k == j || t[k - 1] == Tok::P("::") => angle += 1,
                                        Tok::P("<<") if k == j => angle += 2,
                                        Tok::P(">") if angle > 0 => angle -= 1,
                                        Tok::P(">>") if angle > 1 => angle -= 2,
                                        _ => {}
                                    }
                                    if angle > 0 || was > 0 {
                                        k += tree_len(t, k);
                                        continue;
                                    }
                                    // closure parameter list `|a, b|`: commas inside are not expression separators
                                    if t[k] == Tok::P("|") && (k == j || matches!(&t[k - 1], Tok::Ident(w) if matches!(w.as_str(), "move" | "async" | "static" | "return" | "break")) || matches!(&t[k - 1], Tok::P("=" | "+" | "-" | "*" | "/" | "%" | "&" | "^" | "!" | "&&" | "||" | "==" | "!=" | "<" | ">" | "<=" | ">=" | ".." | "..=" | ":" | "=>"))) {
                                        let mut c = k + 1;
                                        let mut ca = 0i32;
                                        let mut closed = None;
                                        while c < t.len() {
                                            match &t[c] {
                                                Tok::P("<") => ca += 1,
                                                Tok::P("<<") => ca += 2,
                                                Tok::P(">") if ca > 0 => ca -= 1,
                                                Tok::P(">>") if ca > 1 => ca -= 2,
                                                Tok::P("|") if ca == 0 => {
                                                    closed = Some(c + 1);
                                                    break;
                                                }
                                                Tok::P(")" | "]" | "}" | ";" | "=>") if ca == 0 => break,
                                                _ => {}
                                            }
                                            c += tree_len(t, c);
                                        }
                                        if let Some(next_k) = closed {
                                            k = next_k;
                                            continue;
                                        }
                                    }
                                }
                                if typeish {
                                    let was = angle;
                                    match &t[k] {
                                        Tok::P("<") => angle += 1,
                                        Tok::P("<<") => angle += 2,
                                        Tok::P(">") if angle > 0 => angle -= 1,
                                        Tok::P(">>") if angle > 1 => angle -= 2,
                                        _ => {}
                                    }
                                    if angle > 0 || was > 0 {
                                        k += tree_len(t, k);
                                        continue;
                                    }
                                }
                                if let Some(f) = &follow {
                                    if &t[k] == f {
                                        break;
                                    }
                                }
                                if matches!(t[k], Tok::P(")") | Tok::P("]") | Tok::P("}")) {
                                    break; // an unbalanced closer ends the fragment
                                }
                                if frag == "expr" || frag == "stmt" {
                                    if matches!(t[k], Tok::P(",") | Tok::P(";") | Tok::P("=>")) {
                                        break;
                                    }
                                } else if matches!(t[k], Tok::P(",") | Tok::P(";") | Tok::P("=>") | Tok::P("=")) && frag != "item" && !(frag == "meta" && t[k] == Tok::P("=")) {
                                    break;
                                }
                                k += tree_len(t, k);
                            }
                            if k == j {
                                return None;
                            }
                            k - j
                        }
                    };
                    b.insert(name.clone(), Bind::One(t[j..j + n].to_vec(), frag == "expr"));
                    j += n;
                    i += 4;
                }
                Some(Tok::P("(")) => {
                    let (inner, after) = rep_group(p, i + 1);
                    // optional separator, then * + ?
                    let (sep, op, next) = match (p.get(after), p.get(after + 1)) {
                        (Some(Tok::P(o)), _) if matches!(*o, "*" | "+" | "?") => (None, *o, after + 1),
                        (Some(s), Some(Tok::P(o))) if matches!(*o, "*" | "+" | "?") => (Some(s.clone()), *o, after + 2),
                        _ => return None,
                    };
                    let mut iters = Vec::new();
                    loop {
                        if op == "?" && iters.len() == 1 {
                            break;
                        }
                        if !iters.is_empty() {
                            if let Some(s) = &sep {
                                if t.get(j) != Some(s) {
                                    break;
                                }
                            }
                        }
                        let jj = if !iters.is_empty() && sep.is_some() { j + 1 } else { j };
                        if jj >= t.len() {
                            break;
                        }
                        let mut bi = HashMap::new();
                        match mmatch(&inner, &t[jj..], &mut bi) {
                            Some(n) if n > 0 => {
                                iters.push(bi);
                                j = jj + n;
                            }
                            _ => break,
                        }
                    }
                    if op == "+" && iters.is_empty() {
                        return None;
                    }
                    // names bound inside the repetition
                    let mut names = Vec::new();
                    let mut k = 0;
                    while k < inner.len() {
                        if inner[k] == Tok::P("$") {
                            if let Some(Tok::Ident(n)) = inner.get(k + 1) {
                                names.push(n.clone());
                            }
                        }
                        k += 1;
                    }
                    for n in names {
                        b.insert(n, Bind::Many(iters.clone()));
                    }
                    i = next;
                }
                _ => return None,
            }
        } else {
            let eq = match (t.get(j), &p[i]) {
                (Some(a), b) if a == b => true,
                (Some(Tok::Ident(a)), Tok::Ident(b)) => a.split_once("__h").map_or(false, |(base, _)| base == b),
                _ => false,
            };
            if !eq {
                return None;
            }
            i += 1;
            j += 1;
        }
    }
    Some(j)
}

// collect scoped token ranges [lo, hi) for each local variable introduced in `body` (by `let`, `for`,
// closures, match arms, or nested macro calls when `include_nested` is true)
fn collect_binding_scopes(body: &[Tok], include_nested: bool) -> (HashMap<String, Vec<(usize, usize)>>, std::collections::HashSet<String>, std::collections::HashSet<usize>) {
    let is = |i: usize, p: &str| body.get(i) == Some(&Tok::P(match p { "|" => "|", "," => ",", ":" => ":", "(" => "(", ")" => ")", "=" => "=", "{" => "{", ";" => ";", _ => "" }));
    let ok_name = |x: &str| x != "_" && x != "self" && x != "mut" && x != "ref" && x.starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
    let enclosing_end = |from: usize| -> usize {
        let mut d = 0i32;
        for q in from..body.len() {
            match &body[q] {
                Tok::P("{") => d += 1,
                Tok::P("}") => {
                    if d == 0 {
                        return q;
                    }
                    d -= 1;
                }
                _ => {}
            }
        }
        body.len()
    };
    let mut scopes: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
    let mut labels: std::collections::HashSet<String> = Default::default();
    let mut closure_params: std::collections::HashSet<usize> = Default::default();
    let mut add = |x: String, lo: usize, hi: usize| {
        if lo < hi {
            scopes.entry(x).or_default().push((lo, hi));
        }
    };
    let mut i = 0;
    while i < body.len() {
        let prev_dollar = i > 0 && body[i - 1] == Tok::P("$");
        match &body[i] {
            Tok::Ident(w) if (w == "let" || w == "for") && !prev_dollar => {
                let is_for = w == "for";
                let is_cond_let = !is_for && i > 0 && matches!(&body[i - 1], Tok::Ident(k) if k == "if" || k == "while");
                let mut bound: Vec<(String, usize)> = Vec::new();
                let mut j = i + 1;
                let mut depth = 0;
                loop {
                    match body.get(j) {
                        Some(Tok::P("(")) | Some(Tok::P("[")) => depth += 1,
                        Some(Tok::P(")")) | Some(Tok::P("]")) => depth -= 1,
                        Some(Tok::P("$")) => j += 1,
                        Some(Tok::Ident(x)) if x == "mut" || x == "ref" => {}
                        Some(Tok::Ident(x)) if ok_name(x) && x != "in" && !is(j + 1, "(") && body.get(j + 1) != Some(&Tok::P("::")) && body.get(j + 1) != Some(&Tok::P("{")) => {
                            bound.push((x.clone(), j));
                        }
                        Some(Tok::P(",")) if depth > 0 => {}
                        _ => break,
                    }
                    j += 1;
                    if depth == 0 && !matches!(body.get(j), Some(Tok::P("(")) | Some(Tok::P("["))) && !matches!(body.get(j - 1), Some(Tok::Ident(x)) if x == "mut" || x == "ref") {
                        break;
                    }
                }
                if is_for || is_cond_let {
                    // scope is the pattern itself plus the `{ ... }` body after `in` / `=`
                    let mut q = j;
                    let mut d = 0i32;
                    while q < body.len() {
                        match &body[q] {
                            Tok::P("(") | Tok::P("[") => d += 1,
                            Tok::P(")") | Tok::P("]") => d -= 1,
                            Tok::P("{") if d == 0 => break,
                            Tok::P("}") | Tok::P(";") if d == 0 => { q = body.len(); break; }
                            _ => {}
                        }
                        q += 1;
                    }
                    let (blo, bhi) = if q < body.len() { (q, (q + tree_len(body, q)).min(body.len())) } else { (body.len(), body.len()) };
                    for (x, idx) in bound {
                        add(x.clone(), idx, idx + 1);
                        add(x, blo, bhi);
                    }
                } else {
                    // plain `let pat [= init];`: scope is the pattern itself plus statements after `;` to end of block
                    let mut q = j;
                    let mut d = 0i32;
                    while q < body.len() {
                        match &body[q] {
                            Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                            Tok::P(")") | Tok::P("]") => d -= 1,
                            Tok::P("}") => {
                                if d == 0 {
                                    break;
                                }
                                d -= 1;
                            }
                            Tok::P(";") if d == 0 => break,
                            _ => {}
                        }
                        q += 1;
                    }
                    let after_semi = if body.get(q) == Some(&Tok::P(";")) { q + 1 } else { q };
                    let end = enclosing_end(after_semi);
                    for (x, idx) in bound {
                        add(x.clone(), idx, idx + 1);
                        add(x, after_semi, end);
                    }
                }
            }
            Tok::P("|") if i == 0 || matches!(&body[i - 1], Tok::P("(") | Tok::P(",") | Tok::P("=") | Tok::P("{") | Tok::P(";") | Tok::P("=>")) || matches!(&body[i - 1], Tok::Ident(x) if x == "move" || x == "return") => {
                // closure parameters up to the closing |
                let mut j = i + 1;
                let mut depth = 0;
                let end = enclosing_end(i);
                while j < body.len() && !(depth == 0 && is(j, "|")) {
                    match &body[j] {
                        Tok::P("(") | Tok::P("[") | Tok::P("<") => depth += 1,
                        Tok::P(")") | Tok::P("]") | Tok::P(">") => depth -= 1,
                        Tok::Ident(x) if ok_name(x) && body[j - 1] != Tok::P("$") && body[j - 1] != Tok::P(":") && body[j - 1] != Tok::P("&") && (is(j + 1, ",") || is(j + 1, "|") || is(j + 1, ":") || is(j + 1, ")")) => {
                            add(x.clone(), j, end);
                            closure_params.insert(j);
                        }
                        _ => {}
                    }
                    j += 1;
                }
                i = j;
            }
            Tok::Lifetime(l) if is(i + 1, ":") && !prev_dollar => {
                labels.insert(l.clone());
            }
            // match-arm bindings: `x =>`, `x @ ..`, `Some(x) =>`
            Tok::Ident(x) if ok_name(x) && !prev_dollar && i > 0 && matches!(&body[i - 1], Tok::P("{") | Tok::P(",") | Tok::P("|") | Tok::P("(")) && (matches!(body.get(i + 1), Some(Tok::P("=>")) | Some(Tok::P("@"))) || (is(i + 1, ")") && matches!(body.get(i + 2), Some(Tok::P("=>"))))) => {
                let mut q = i + 1;
                let mut d = 0i32;
                while q < body.len() {
                    match &body[q] {
                        Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
                        Tok::P(")") | Tok::P("]") | Tok::P("}") => d -= 1,
                        Tok::P("=>") if d <= 0 => break,
                        _ => {}
                    }
                    q += 1;
                }
                let arm_end = if q + 1 < body.len() {
                    if body[q + 1] == Tok::P("{") {
                        (q + 1 + tree_len(body, q + 1)).min(body.len())
                    } else {
                        let mut e = q + 1;
                        while e < body.len() && !matches!(&body[e], Tok::P(",") | Tok::P("}")) {
                            e += tree_len(body, e).max(1);
                        }
                        e
                    }
                } else {
                    body.len()
                };
                add(x.clone(), i, arm_end);
            }
            _ => {}
        }
        i += 1;
    }
    if include_nested {
        // identifiers this body writes inside a nested macro call's arguments (`m!(.., (x, y), ..)`) may become bindings
        // in that macro's expansion: they belong to this expansion too, so separate expansions never collide (an unbound
        // marked name means the plain one, see unhygiene)
        const KW: &[&str] = &["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64", "bool", "char", "str", "box"];
        let mut j = 0;
        while j + 2 < body.len() {
            let is_call = matches!(&body[j], Tok::Ident(_)) && body[j + 1] == Tok::P("!") && matches!(body[j + 2], Tok::P("(") | Tok::P("[") | Tok::P("{")) && !(j > 0 && body[j - 1] == Tok::P("$"));
            let is_builtin = matches!(&body[j], Tok::Ident(m) if matches!(m.as_str(), "println" | "print" | "eprintln" | "eprint" | "format" | "write" | "writeln" | "panic" | "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq" | "debug_assert_ne" | "vec" | "matches" | "unreachable" | "todo" | "unimplemented" | "stringify" | "concat" | "macro_rules" | "format_args" | "dbg" | "cfg" | "include_str" | "env" | "line" | "file" | "column"));
            if !is_call || is_builtin {
                j += 1;
                continue;
            }
            let end = enclosing_end(j);
            let mut depth = 0i32;
            let mut q = j + 2;
            while q < body.len() {
                match &body[q] {
                    Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
                    Tok::P(")") | Tok::P("]") | Tok::P("}") => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    Tok::Ident(x) if ok_name(x) && !KW.contains(&x.as_str()) => {
                        let prev = &body[q - 1];
                        let next = body.get(q + 1);
                        let fragment_kind = q >= 2 && *prev == Tok::P(":") && body.get(q.wrapping_sub(3)) == Some(&Tok::P("$"));
                        if !matches!(prev, Tok::P("$") | Tok::P(".") | Tok::P("::") | Tok::P("@")) && !matches!(next, Some(Tok::P("(")) | Some(Tok::P("!")) | Some(Tok::P("::"))) && !(matches!(prev, Tok::P("{") | Tok::P(",")) && matches!(next, Some(Tok::P(":")))) && !fragment_kind {
                            add(x.clone(), j, end);
                        }
                    }
                    _ => {}
                }
                q += 1;
            }
            j = q.max(j + 1);
        }
    }
    (scopes, labels, closure_params)
}

fn in_ranges(scopes: &HashMap<String, Vec<(usize, usize)>>, name: &str, idx: usize) -> bool {
    scopes.get(name).map_or(false, |rs| rs.iter().any(|&(lo, hi)| idx >= lo && idx < hi))
}

// definition-site lexical capture for a local `macro_rules!`: free references to locals in scope at the
// definition site are bound to their alpha-renamed names, unless shadowed inside the macro body
fn apply_def_scope(body: &[Tok], def_map: &HashMap<String, String>) -> Vec<Tok> {
    let (shadowed, _, _) = collect_binding_scopes(body, false);
    let mut out = Vec::with_capacity(body.len());
    let mut stack: Vec<bool> = Vec::new();
    for i in 0..body.len() {
        let t = &body[i];
        match t {
            Tok::P("{") => stack.push(i > 0 && matches!(&body[i - 1], Tok::Ident(x) if x.starts_with(|c: char| c.is_ascii_uppercase()))),
            Tok::P("(") | Tok::P("[") => stack.push(false),
            Tok::P("}") | Tok::P(")") | Tok::P("]") => {
                stack.pop();
            }
            _ => {}
        }
        match t {
            Tok::Ident(x) if def_map.contains_key(x) && !in_ranges(&shadowed, x, i) => {
                let prev = if i > 0 { Some(&body[i - 1]) } else { None };
                let next = body.get(i + 1);
                let after_macro_rules = i >= 2 && body[i - 1] == Tok::P("!") && body[i - 2] == Tok::Ident("macro_rules".into());
                if after_macro_rules || matches!(prev, Some(Tok::P("$")) | Some(Tok::P(".")) | Some(Tok::P("::"))) || matches!(next, Some(Tok::P("!")) | Some(Tok::P("::"))) {
                    out.push(t.clone());
                    continue;
                }
                let in_struct = stack.last() == Some(&true) && matches!(prev, Some(Tok::P("{")) | Some(Tok::P(",")));
                if in_struct {
                    if matches!(next, Some(Tok::P(":"))) {
                        out.push(t.clone());
                        continue;
                    }
                    if matches!(next, Some(Tok::P("}")) | Some(Tok::P(","))) {
                        out.push(t.clone());
                        out.push(Tok::P(":"));
                        out.push(Tok::Ident(def_map[x].clone()));
                        continue;
                    }
                }
                out.push(Tok::Ident(def_map[x].clone()));
            }
            Tok::Str(sv) if sv.contains('{') => {
                let mut sv2 = sv.clone();
                for (v, mapped) in def_map {
                    if !in_ranges(&shadowed, v, i) {
                        sv2 = sv2.replace(&format!("{{{}}}", v), &format!("{{{}}}", mapped)).replace(&format!("{{{}:", v), &format!("{{{}:", mapped));
                    }
                }
                out.push(Tok::Str(sv2));
            }
            _ => out.push(t.clone()),
        }
    }
    out
}

// macro hygiene: local variables and loop labels a macro body introduces itself get a name of their own for this
// expansion, so they neither capture nor shadow the caller's names that arrive through $fragments
fn hygiene(body: &[Tok], k: usize) -> Vec<Tok> {
    let (scopes, labels, closure_params) = collect_binding_scopes(body, true);
    if scopes.is_empty() && labels.is_empty() {
        return body.to_vec();
    }
    let ren = |x: &str| format!("{}__h{}", x, k);
    let mut out = Vec::with_capacity(body.len());
    // delimiter stack: true for the braces of a struct literal (fields are not variables there)
    let mut stack: Vec<bool> = Vec::new();
    for i in 0..body.len() {
        let t = &body[i];
        match t {
            Tok::P("{") => stack.push(i > 0 && matches!(&body[i - 1], Tok::Ident(x) if x.starts_with(|c: char| c.is_ascii_uppercase()))),
            Tok::P("(") | Tok::P("[") => stack.push(false),
            Tok::P("}") | Tok::P(")") | Tok::P("]") => {
                stack.pop();
            }
            _ => {}
        }
        match t {
            Tok::Ident(x) if in_ranges(&scopes, x, i) => {
                let prev = if i > 0 { Some(&body[i - 1]) } else { None };
                let next = body.get(i + 1);
                if matches!(prev, Some(Tok::P("$")) | Some(Tok::P(".")) | Some(Tok::P("::"))) || matches!(next, Some(Tok::P("!")) | Some(Tok::P("::"))) {
                    out.push(t.clone());
                    continue;
                }
                let in_struct = stack.last() == Some(&true) && matches!(prev, Some(Tok::P("{")) | Some(Tok::P(",")));
                if in_struct && !closure_params.contains(&i) {
                    if matches!(next, Some(Tok::P(":"))) {
                        out.push(t.clone()); // a field name
                        continue;
                    }
                    if matches!(next, Some(Tok::P("}")) | Some(Tok::P(","))) {
                        // shorthand `S { x }` -> `S { x: x__hK }`
                        out.push(t.clone());
                        out.push(Tok::P(":"));
                        out.push(Tok::Ident(ren(x)));
                        continue;
                    }
                }
                out.push(Tok::Ident(ren(x)));
            }
            Tok::Lifetime(l) if labels.contains(l) && !(i > 0 && body[i - 1] == Tok::P("$")) => out.push(Tok::Lifetime(ren(l))),
            Tok::Str(sv) if !scopes.is_empty() && sv.contains('{') => {
                // inline format arguments naming a renamed variable
                let mut sv2 = sv.clone();
                for v in scopes.keys() {
                    if in_ranges(&scopes, v, i) {
                        sv2 = sv2.replace(&format!("{{{}}}", v), &format!("{{{}}}", ren(v))).replace(&format!("{{{}:", v), &format!("{{{}:", ren(v)));
                    }
                }
                out.push(Tok::Str(sv2));
            }
            _ => out.push(t.clone()),
        }
    }
    out
}

// the tokens are exactly one block-like expression: `if c {..} else {..}`, `match x {..}`, `loop {..}`, `{..}`, ..
fn block_like_toks(t: &[Tok]) -> bool {
    if t.is_empty() || t.last() != Some(&Tok::P("}")) {
        return false;
    }
    let starts = match &t[0] {
        Tok::P("{") => true,
        Tok::Ident(k) if matches!(k.as_str(), "if" | "match" | "while" | "loop" | "for") => true,
        Tok::Ident(k) if matches!(k.as_str(), "unsafe" | "const") => matches!(t.get(1), Some(Tok::P("{"))),
        Tok::Ident(k) if k == "async" => matches!(t.get(1), Some(Tok::P("{"))) || (matches!(t.get(1), Some(Tok::Ident(m)) if m == "move") && matches!(t.get(2), Some(Tok::P("{")))),
        Tok::Lifetime(_) => matches!(t.get(1), Some(Tok::P(":"))),
        _ => false,
    };
    if !starts {
        return false;
    }
    let mut depth = 0i32;
    let mut k = 0;
    while k < t.len() {
        match &t[k] {
            Tok::P("(") | Tok::P("[") | Tok::P("{") => depth += 1,
            Tok::P(")") | Tok::P("]") => depth -= 1,
            Tok::P("}") => {
                depth -= 1;
                if depth == 0 && k + 1 < t.len() && t[k + 1] != Tok::Ident("else".into()) {
                    return false;
                }
            }
            _ => {}
        }
        k += 1;
    }
    true
}

fn transcribe(body: &[Tok], b: &HashMap<String, Bind>) -> Result<Vec<Tok>, String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < body.len() {
        if body[i] == Tok::P("$") {
            match body.get(i + 1) {
                Some(Tok::Ident(n)) if b.contains_key(n) => {
                    match &b[n] {
                        Bind::One(toks, is_expr) => {
                            // a block-like expression (`if c {}`, `match x {}`, ..) keeps its statement boundary, as with
                            // rustc's invisible delimiters: `$e |x| x` after it starts a closure, `$e | X` a new arm
                            let postfix = matches!(body.get(i + 2), Some(Tok::P(".") | Tok::P("?")) | Some(Tok::Ident(_)));
                            if *is_expr && toks.len() > 1 && !(block_like_toks(toks) && !postfix) {
                                out.push(Tok::P("("));
                                out.extend(toks.iter().cloned());
                                out.push(Tok::P(")"));
                            } else {
                                out.extend(toks.iter().cloned());
                            }
                        }
                        Bind::Many(_) => return Err(format!("macro variable ${} is still repeating here", n)),
                    }
                    i += 2;
                    continue;
                }
                Some(Tok::P("(")) => {
                    let (inner, after) = rep_group(body, i + 1);
                    let (sep, next) = match (body.get(after), body.get(after + 1)) {
                        (Some(Tok::P(o)), _) if matches!(*o, "*" | "+" | "?") => (None, after + 1),
                        (Some(s), Some(Tok::P(o))) if matches!(*o, "*" | "+" | "?") => (Some(s.clone()), after + 2),
                        _ => return Err("bad repetition in macro body".into()),
                    };
                    // iterate as many times as the repeating variables used inside
                    let mut count = None;
                    let mut k = 0;
                    while k < inner.len() {
                        if inner[k] == Tok::P("$") {
                            if let Some(Tok::Ident(n)) = inner.get(k + 1) {
                                if let Some(Bind::Many(v)) = b.get(n) {
                                    count = Some(v.len());
                                }
                            }
                        }
                        k += 1;
                    }
                    let count = count.ok_or("a macro repetition uses no repeating variable")?;
                    for it in 0..count {
                        if it > 0 {
                            if let Some(s) = &sep {
                                out.push(s.clone());
                            }
                        }
                        let mut bi = b.clone();
                        for (n, v) in b {
                            if let Bind::Many(iters) = v {
                                if let Some(m) = iters.get(it) {
                                    if let Some(x) = m.get(n) {
                                        bi.insert(n.clone(), x.clone());
                                    }
                                    for (n2, v2) in m {
                                        bi.insert(n2.clone(), v2.clone());
                                    }
                                }
                            }
                        }
                        out.extend(transcribe(&inner, &bi)?);
                    }
                    i = next;
                    continue;
                }
                _ => {}
            }
        }
        out.push(body[i].clone());
        i += 1;
    }
    Ok(out)
}

// Box<..> possibly inside Rc/Arc: a receiver type whose methods are filed under the boxed name
fn ptr_nest(t: &Ty) -> bool {
    match t {
        Ty::Boxed(_) => true,
        Ty::Rc(i) => ptr_nest(i),
        _ => false,
    }
}

// the name methods of a type are filed under: Point, i32, str, Vec, ...; `__any` for a blanket impl<T> .. for T
pub fn type_key(t: &Ty) -> String {
    match t {
        Ty::Named(n) | Ty::App(n, _) => n.clone(),
        Ty::Int(n) | Ty::Float(n) => n.to_string(),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Str => "str".into(),
        Ty::String => "String".into(),
        Ty::Unit => "unit".into(),
        Ty::Vec(_) => "Vec".into(),
        Ty::Opt(_) => "Option".into(),
        Ty::Res(..) => "Result".into(),
        Ty::Tuple(ts) => format!("tuple{}", ts.len()),
        Ty::Array(..) | Ty::ArrayN(..) => "array".into(),
        Ty::Slice(_) => "slice".into(),
        Ty::Boxed(i) => format!("Box_{}", type_key(i)),
        Ty::Ref(i, _) | Ty::Rc(i) => type_key(i),
        Ty::Weak(_) => "Weak".into(),
        Ty::Ptr(..) => "ptr".into(),
        Ty::Map(..) => "HashMap".into(),
        Ty::Set(..) => "HashSet".into(),
        Ty::Param(_) => "__any".into(),
        Ty::FnPtr(..) => "fnptr".into(),
        Ty::Dyn(n) => format!("dyn_{}", n),
        _ => "__other".into(),
    }
}

// does a #[cfg(...)] predicate hold for this build (release, unix/macOS, no tests, no features)?
pub fn cfg_true(t: &[Tok]) -> bool {
    fn eval(t: &[Tok], i: &mut usize) -> bool {
        let name = match t.get(*i) {
            Some(Tok::Ident(n)) => n.clone(),
            Some(Tok::P("(")) => {
                // a parenthesized predicate (from a macro's expr fragment)
                *i += 1;
                let v = eval(t, i);
                while t.get(*i).map_or(false, |x| *x != Tok::P(")")) {
                    *i += 1;
                }
                *i += 1;
                return v;
            }
            Some(_) => {
                *i += 1;
                return false;
            }
            None => return false,
        };
        *i += 1;
        if t.get(*i) == Some(&Tok::P("(")) {
            *i += 1;
            let mut vals = Vec::new();
            while t.get(*i).map_or(false, |x| *x != Tok::P(")")) {
                vals.push(eval(t, i));
                if t.get(*i) == Some(&Tok::P(",")) {
                    *i += 1;
                }
            }
            *i += 1;
            return match name.as_str() {
                "not" => !vals.first().copied().unwrap_or(false),
                "all" => vals.iter().all(|v| *v),
                "any" => vals.iter().any(|v| *v),
                _ => false,
            };
        }
        if t.get(*i) == Some(&Tok::P("=")) {
            *i += 1;
            let v = match t.get(*i) {
                Some(Tok::Str(s)) => s.clone(),
                _ => String::new(),
            };
            *i += 1;
            return match name.as_str() {
                "target_os" => v == "macos",
                "target_arch" => v == std::env::consts::ARCH,
                "target_vendor" => v == "apple",
                "target_family" => v == "unix",
                "target_pointer_width" => v == "64",
                "target_endian" => v == "little",
                "target_arch" => v == std::env::consts::ARCH || (v == "aarch64" && std::env::consts::ARCH == "aarch64"),
                "target_vendor" => v == "apple",
                "target_has_atomic" => matches!(v.as_str(), "8" | "16" | "32" | "64" | "ptr"),
                "panic" => v == "unwind",
                _ => false,
            };
        }
        matches!(name.as_str(), "unix" | "true")
    }
    let mut i = 0;
    eval(t, &mut i)
}

// replace generic parameters by name (for generic type aliases)
pub fn subst_params(t: &Ty, m: &HashMap<String, Ty>) -> Ty {
    let r = |x: &Ty| subst_params(x, m);
    match t {
        Ty::Param(n) => m.get(n).cloned().unwrap_or_else(|| t.clone()),
        Ty::Ref(i, mu) => Ty::Ref(Box::new(r(i)), *mu),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(r).collect()),
        Ty::Array(i, n) => Ty::Array(Box::new(r(i)), *n),
        Ty::ArrayN(i, n) => Ty::ArrayN(Box::new(r(i)), Box::new(r(n))),
        Ty::Opt(i) => Ty::Opt(Box::new(r(i))),
        Ty::Res(a, b) => Ty::Res(Box::new(r(a)), Box::new(r(b))),
        Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(r).collect()),
        Ty::Vec(i) => Ty::Vec(Box::new(r(i))),
        Ty::Boxed(i) => Ty::Boxed(Box::new(r(i))),
        Ty::Ptr(i, mu) => Ty::Ptr(Box::new(r(i)), *mu),
        Ty::Slice(i) => Ty::Slice(Box::new(r(i))),
        Ty::Rc(i) => Ty::Rc(Box::new(r(i))),
        Ty::Weak(i) => Ty::Weak(Box::new(r(i))),
        Ty::Map(a, b, so) => Ty::Map(Box::new(r(a)), Box::new(r(b)), *so),
        Ty::Set(a, so) => Ty::Set(Box::new(r(a)), *so),
        Ty::FnPtr(ps, ret, hr) => Ty::FnPtr(ps.iter().map(r).collect(), Box::new(r(ret)), *hr),
        Ty::FnBox(ps, ret, hr) => Ty::FnBox(ps.iter().map(r).collect(), Box::new(r(ret)), *hr),
        Ty::Assoc(b, n) => Ty::Assoc(Box::new(r(b)), n.clone()),
        t => t.clone(),
    }
}

// std::ops range types as ordinary generic structs: `let r = 0..10;`, `r.contains(&x)`, `r.start`, iterating a stored range
const RANGE_PRELUDE: &str = r#"
#[derive(Clone, PartialEq)]
pub struct Range<Idx> { pub start: Idx, pub end: Idx }
impl<Idx> Range<Idx> {
    pub fn contains(&self, item: &Idx) -> bool { *item >= self.start && *item < self.end }
    pub fn is_empty(&self) -> bool { !(self.start < self.end) }
    pub fn len(&self) -> usize { if self.start < self.end { (self.end - self.start) as usize } else { 0 } }
    pub fn size_hint(&self) -> (usize, Option<usize>) { let n = self.len(); (n, Some(n)) }
    pub fn next_back(&mut self) -> Option<Idx> { if self.start < self.end { self.end = self.end - 1; Some(self.end) } else { None } }
}
impl<Idx> Range<Idx> {
    pub fn into_iter(self) -> Range<Idx> { self }
}
impl<Idx> Iterator for Range<Idx> {
    type Item = Idx;
    fn next(&mut self) -> Option<Idx> { if self.start < self.end { let n = self.start; self.start = n + 1; Some(n) } else { None } }
}
impl<Idx: fmt::Debug> fmt::Debug for Range<Idx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{:?}..{:?}", self.start, self.end) }
}
#[derive(Clone, PartialEq)]
pub struct RangeInclusive<Idx> { start: Idx, end: Idx, exhausted: bool }
impl<Idx> RangeInclusive<Idx> {
    pub fn new(start: Idx, end: Idx) -> RangeInclusive<Idx> { RangeInclusive { start: start, end: end, exhausted: false } }
    pub fn start(&self) -> &Idx { &self.start }
    pub fn end(&self) -> &Idx { &self.end }
    pub fn into_inner(self) -> (Idx, Idx) { (self.start, self.end) }
    pub fn contains(&self, item: &Idx) -> bool { *item >= self.start && *item <= self.end }
    pub fn is_empty(&self) -> bool { self.exhausted || !(self.start <= self.end) }
    pub fn len(&self) -> usize { if self.is_empty() { 0 } else { (self.end - self.start) as usize + 1 } }
    pub fn size_hint(&self) -> (usize, Option<usize>) { let n = self.len(); (n, Some(n)) }
    pub fn next_back(&mut self) -> Option<Idx> {
        if self.exhausted || self.start > self.end { return None; }
        let n = self.end;
        if self.start < n { self.end = n - 1; } else { self.exhausted = true; }
        Some(n)
    }
}
impl<Idx> RangeInclusive<Idx> {
    pub fn into_iter(self) -> RangeInclusive<Idx> { self }
}
impl<Idx> Iterator for RangeInclusive<Idx> {
    type Item = Idx;
    fn next(&mut self) -> Option<Idx> {
        if self.exhausted || self.start > self.end { return None; }
        let n = self.start;
        if n < self.end { self.start = n + 1; } else { self.exhausted = true; }
        Some(n)
    }
}
impl<Idx: fmt::Debug> fmt::Debug for RangeInclusive<Idx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{:?}..={:?}", self.start, self.end) }
}
#[derive(Clone, PartialEq)]
pub struct RangeFrom<Idx> { pub start: Idx }
impl<Idx> RangeFrom<Idx> {
    pub fn contains(&self, item: &Idx) -> bool { *item >= self.start }
}
impl<Idx> RangeFrom<Idx> {
    pub fn into_iter(self) -> RangeFrom<Idx> { self }
}
impl<Idx> Iterator for RangeFrom<Idx> {
    type Item = Idx;
    fn next(&mut self) -> Option<Idx> { let n = self.start; self.start = n + 1; Some(n) }
}
impl<Idx: fmt::Debug> fmt::Debug for RangeFrom<Idx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{:?}..", self.start) }
}
#[derive(Clone, Copy, PartialEq)]
pub struct RangeTo<Idx> { pub end: Idx }
impl<Idx> RangeTo<Idx> {
    pub fn contains(&self, item: &Idx) -> bool { *item < self.end }
}
impl<Idx: fmt::Debug> fmt::Debug for RangeTo<Idx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "..{:?}", self.end) }
}
#[derive(Clone, Copy, PartialEq)]
pub struct RangeToInclusive<Idx> { pub end: Idx }
impl<Idx> RangeToInclusive<Idx> {
    pub fn contains(&self, item: &Idx) -> bool { *item <= self.end }
}
impl<Idx: fmt::Debug> fmt::Debug for RangeToInclusive<Idx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "..={:?}", self.end) }
}
#[derive(Clone, Copy, PartialEq)]
pub struct RangeFull;
impl fmt::Debug for RangeFull {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "..") }
}
"#;

// ManuallyDrop<T>: a one-field union, so its value is never dropped implicitly
const MANUALLY_DROP_PRELUDE: &str = r#"
pub union ManuallyDrop<T> { value: T }
impl<T> ManuallyDrop<T> {
    pub fn new(value: T) -> ManuallyDrop<T> { ManuallyDrop { value: value } }
    pub fn into_inner(slot: ManuallyDrop<T>) -> T { unsafe { slot.value } }
    pub unsafe fn take(slot: &mut ManuallyDrop<T>) -> T { std::ptr::read(&slot.value) }
    pub unsafe fn drop(slot: &mut ManuallyDrop<T>) { std::mem::drop(std::ptr::read(&slot.value)) }
}
impl<T> std::ops::Deref for ManuallyDrop<T> {
    type Target = T;
    fn deref(&self) -> &T { unsafe { &self.value } }
}
impl<T> std::ops::DerefMut for ManuallyDrop<T> {
    fn deref_mut(&mut self) -> &mut T { unsafe { &mut self.value } }
}
"#;

// MaybeUninit<T>: a union of the value and nothing (same size and layout as T); uninit is zeroed memory
const MAYBE_UNINIT_PRELUDE: &str = r#"
pub union MaybeUninit<T> { value: T, empty: () }
impl<T> MaybeUninit<T> {
    pub fn new(val: T) -> MaybeUninit<T> { MaybeUninit { value: val } }
    pub fn uninit() -> MaybeUninit<T> { unsafe { std::mem::zeroed() } }
    pub fn zeroed() -> MaybeUninit<T> { unsafe { std::mem::zeroed() } }
    pub unsafe fn assume_init(self) -> T { self.value }
    pub unsafe fn assume_init_read(&self) -> T { std::ptr::read(&self.value) }
    pub unsafe fn assume_init_ref(&self) -> &T { &self.value }
    pub unsafe fn assume_init_mut(&mut self) -> &mut T { &mut self.value }
    pub fn write(&mut self, val: T) -> &mut T { unsafe { self.value = val; &mut self.value } }
    pub fn as_ptr(&self) -> *const T { unsafe { &self.value as *const T } }
    pub fn as_mut_ptr(&mut self) -> *mut T { unsafe { &mut self.value as *mut T } }
    pub unsafe fn assume_init_drop(&mut self) { unsafe { std::ptr::drop_in_place(&mut self.value as *mut T) } }
    pub const fn uninit_array<const N: usize>() -> [MaybeUninit<T>; N] { unsafe { std::mem::zeroed() } }
}
"#;

// std::panic::Location: where a #[track_caller] function was called from
// slice.chunks_exact(n): an iterator object (it keeps its place, and knows its remainder)
const CHUNKS_EXACT_PRELUDE: &str = r#"
struct FlChunksExact<'a, T> { v: &'a [T], n: usize }
impl<'a, T> Iterator for FlChunksExact<'a, T> {
    type Item = &'a [T];
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.n { return None; }
        let (a, b) = self.v.split_at(self.n);
        self.v = b;
        Some(a)
    }
}
impl<'a, T> FlChunksExact<'a, T> {
    fn remainder(&self) -> &'a [T] { &self.v[self.v.len() - self.v.len() % self.n..] }
}
"#;

const LOCATION_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct FlCStr { s: &'static str }
impl FlCStr {
    pub fn count_bytes(&self) -> usize { self.s.len() }
    pub fn as_ptr(&self) -> *const i8 { self.s.as_ptr() as *const i8 }
    pub fn to_str(&self) -> Result<&'static str, ()> { Ok(self.s) }
    pub fn to_bytes(&self) -> &'static [u8] { self.s.as_bytes() }
}
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Location { file: &'static str, line: u32, column: u32 }
impl Location {
    pub fn file(&self) -> &'static str { self.file }
    pub fn file_as_c_str(&self) -> FlCStr { FlCStr { s: self.file } }
    pub fn line(&self) -> u32 { self.line }
    pub fn column(&self) -> u32 { self.column }
}
impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}:{}:{}", self.file, self.line, self.column) }
}
"#;

// std::sync::Once: one-time initialization primitive
// std::convert::Infallible: the error that cannot happen (an enum with no values)
const INFALLIBLE_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Infallible {}
impl std::fmt::Display for Infallible {
    fn fmt(&self, _f: &mut std::fmt::Formatter) -> std::fmt::Result { match *self {} }
}
"#;

// std::marker::PhantomPinned: a zero-sized marker
const PHANTOM_PINNED_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhantomPinned;
"#;

// std::num::FpCategory and the classifier f32/f64::classify calls
const FP_CATEGORY_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FpCategory { Nan, Infinite, Zero, Subnormal, Normal }
fn __fl_classify(x: f64) -> FpCategory {
    if x.is_nan() { FpCategory::Nan } else if x.is_infinite() { FpCategory::Infinite } else if x == 0.0 { FpCategory::Zero } else if x.is_normal() { FpCategory::Normal } else { FpCategory::Subnormal }
}
"#;

// std::alloc::Layout: a size and a power-of-two alignment
const LAYOUT_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Layout { size: usize, align: usize }
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LayoutError;
impl Layout {
    pub fn new<T>() -> Layout { Layout { size: std::mem::size_of::<T>(), align: std::mem::align_of::<T>() } }
    pub fn from_size_align(size: usize, align: usize) -> Result<Layout, LayoutError> {
        if align == 0 || (align & (align - 1)) != 0 || size > (isize::MAX as usize) - (align - 1) { Err(LayoutError) } else { Ok(Layout { size: size, align: align }) }
    }
    pub unsafe fn from_size_align_unchecked(size: usize, align: usize) -> Layout { Layout { size: size, align: align } }
    pub fn size(&self) -> usize { self.size }
    pub fn align(&self) -> usize { self.align }
    pub fn array<T>(n: usize) -> Result<Layout, LayoutError> {
        match std::mem::size_of::<T>().checked_mul(n) { Some(s) => Layout::from_size_align(s, std::mem::align_of::<T>()), None => Err(LayoutError) }
    }
    pub fn pad_to_align(&self) -> Layout { let a = self.align; Layout { size: (self.size + a - 1) & !(a - 1), align: a } }
    pub fn align_to(&self, align: usize) -> Result<Layout, LayoutError> { Layout::from_size_align(self.size, if align > self.align { align } else { self.align }) }
}
impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "invalid parameters to Layout::from_size_align") }
}
"#;

const ONCE_PRELUDE: &str = r#"
pub struct Once { done: bool }
impl Once {
    pub const fn new() -> Once { Once { done: false } }
    pub fn is_completed(&self) -> bool { self.done }
    pub fn call_once<F: FnOnce()>(&self, f: F) {
        if !self.done {
            unsafe { *(&self.done as *const bool as *mut bool) = true; }
            f();
        }
    }
}
"#;

// std::io::Cursor<T>: in-memory reader/writer cursor
const CURSOR_PRELUDE: &str = r#"
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cursor<T> { inner: T, pos: u64 }
impl<T> Cursor<T> {
    pub fn new(inner: T) -> Cursor<T> { Cursor { inner: inner, pos: 0 } }
    pub fn into_inner(self) -> T { self.inner }
    pub fn get_ref(&self) -> &T { &self.inner }
    pub fn get_mut(&mut self) -> &mut T { &mut self.inner }
    pub fn position(&self) -> u64 { self.pos }
    pub fn set_position(&mut self, pos: u64) { self.pos = pos; }
}
impl Cursor<Vec<u8>> {
    pub fn write_str(&mut self, s: &str) -> Result<(), ()> {
        for b in s.as_bytes() {
            self.inner.push(*b);
            self.pos += 1;
        }
        Ok(())
    }
}
"#;

// Minimal async/task prelude: Poll, Waker, Context, Pin
const POLL_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Poll<T> { Ready(T), Pending }
"#;
// std::task::RawWaker / RawWakerVTable: a data pointer and its vtable (flint runs futures directly, so a waker
// built from them is never asked to wake anything)
const RAW_WAKER_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct RawWakerVTable { clone: unsafe fn(*const ()) -> RawWaker, wake: unsafe fn(*const ()), wake_by_ref: unsafe fn(*const ()), drop: unsafe fn(*const ()) }
impl RawWakerVTable {
    pub const fn new(clone: unsafe fn(*const ()) -> RawWaker, wake: unsafe fn(*const ()), wake_by_ref: unsafe fn(*const ()), drop: unsafe fn(*const ())) -> RawWakerVTable {
        RawWakerVTable { clone: clone, wake: wake, wake_by_ref: wake_by_ref, drop: drop }
    }
}
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct RawWaker { data: *const (), vtable: &'static RawWakerVTable }
impl RawWaker {
    pub const fn new(data: *const (), vtable: &'static RawWakerVTable) -> RawWaker { RawWaker { data: data, vtable: vtable } }
    pub fn data(&self) -> *const () { self.data }
    pub fn vtable(&self) -> &'static RawWakerVTable { self.vtable }
}
"#;
const WAKER_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug)]
pub struct Waker { _p: u8 }
impl Waker {
    pub fn noop() -> &'static Waker { Box::leak(Box::new(Waker { _p: 0 })) }
    pub unsafe fn from_raw(_raw: RawWaker) -> Waker { Waker { _p: 0 } }
    pub fn will_wake(&self, _other: &Waker) -> bool { true }
    pub fn from<T>(_w: T) -> Waker { Waker { _p: 0 } }
    pub fn wake(self) {}
    pub fn wake_by_ref(&self) {}
}
"#;
const CONTEXT_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug)]
pub struct Context { _p: u8 }
impl Context {
    pub fn from_waker(_w: &Waker) -> Context { Context { _p: 0 } }
    pub fn waker(&self) -> &Waker { Waker::noop() }
}
"#;
// what pin!(x) expands to: a helper holding the value, and the Pin made from a borrow of it
const PIN_HELPER_PRELUDE: &str = r#"
pub struct PinMacroHelper<T> { pub value: T }
pub fn pin_new_unchecked_in_helper<T>(h: &mut PinMacroHelper<T>) -> Pin<&mut T> { Pin { pointer: &mut h.value } }
"#;
const PIN_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug)]
pub struct Pin<P> { pointer: P }
impl<P> Pin<P> {
    pub fn new(pointer: P) -> Pin<P> { Pin { pointer: pointer } }
    pub unsafe fn new_unchecked(pointer: P) -> Pin<P> { Pin { pointer: pointer } }
    pub fn into_inner(pin: Pin<P>) -> P { pin.pointer }
    pub unsafe fn into_inner_unchecked(pin: Pin<P>) -> P { pin.pointer }
}
"#;

// std::panic::AssertUnwindSafe<T>: wrapper tuple struct
const ASSERT_UNWIND_SAFE_PRELUDE: &str = r#"
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AssertUnwindSafe<T>(pub T);
impl<T> std::ops::Deref for AssertUnwindSafe<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}
impl<T> std::ops::DerefMut for AssertUnwindSafe<T> {
    fn deref_mut(&mut self) -> &mut T { &mut self.0 }
}
"#;

// std::cell::Cell<T>: real struct so Debug (`Cell { value: .. }`), layout, and Cell::from_mut work accurately
const CELL_PRELUDE: &str = r#"
#[derive(Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Cell<T: ?Sized> { value: T }
impl<T> Cell<T> {
    pub const fn new(value: T) -> Cell<T> { Cell { value: value } }
    pub fn get(&self) -> T { unsafe { std::ptr::read(&self.value) } }
    pub fn set(&self, val: T) { unsafe { let old = std::mem::replace(&mut *(&self.value as *const T as *mut T), val); std::mem::drop(old); } }
    pub fn replace(&self, val: T) -> T { unsafe { std::mem::replace(&mut *(&self.value as *const T as *mut T), val) } }
    pub fn swap(&self, other: &Cell<T>) { unsafe { std::mem::swap(&mut *(&self.value as *const T as *mut T), &mut *(&other.value as *const T as *mut T)); } }
    pub fn into_inner(self) -> T { self.value }
    pub fn get_mut(&mut self) -> &mut T { &mut self.value }
    pub fn as_ptr(&self) -> *mut T { &self.value as *const T as *mut T }
    pub fn take(&self) -> T where T: Default { self.replace(Default::default()) }
    pub fn update<F: FnOnce(T) -> T>(&self, f: F) -> T { let new = f(self.get()); self.set(new); new }
}
impl<T> Clone for Cell<T> {
    fn clone(&self) -> Cell<T> { Cell::new(self.get()) }
}
"#;

// UnsafeCell<T>: a struct holding the value; get() hands out a raw pointer to it
const UNSAFE_CELL_PRELUDE: &str = r#"
pub struct UnsafeCell<T> { value: T }
impl<T> UnsafeCell<T> {
    pub const fn new(value: T) -> UnsafeCell<T> { UnsafeCell { value: value } }
    pub fn get(&self) -> *mut T { &self.value as *const T as *mut T }
    pub fn get_mut(&mut self) -> &mut T { &mut self.value }
    pub fn into_inner(self) -> T { self.value }
}
"#;

pub fn add_manually_drop_prelude(prog: &mut Program, src: &str) {
    if src.contains("Location") && !prog.structs.iter().any(|s| s.name == "Location") && !prog.enums.iter().any(|s| s.name == "Location") {
        let tracked = TRACKED_NAMES.with(|t| std::mem::take(&mut *t.borrow_mut()));
        let decls = TRACKED_DECLS.lock().unwrap().clone();
        if let Ok(lx) = lex(LOCATION_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
        TRACKED_NAMES.with(|t| *t.borrow_mut() = tracked);
        *TRACKED_DECLS.lock().unwrap() = decls;
    }
    if src.contains("chunks_exact") && !prog.structs.iter().any(|s| s.name == "FlChunksExact") {
        if let Ok(lx) = lex(CHUNKS_EXACT_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    let need_async = src.contains("Poll") || src.contains("Waker") || src.contains("Context") || src.contains("Pin") || src.contains("pin!") || src.contains("Box::pin");
    if need_async {
        let mut add_if = |name: &str, code: &str| {
            if !prog.structs.iter().any(|s| s.name == name) && !prog.enums.iter().any(|e| e.name == name) {
                if let Ok(lx) = lex(code) {
                    if let Ok(p) = parse(&lx) {
                        prog.funcs.extend(p.funcs);
                        prog.structs.extend(p.structs);
                        prog.enums.extend(p.enums);
                        prog.impls.extend(p.impls);
                        prog.impl_targs.extend(p.impl_targs);
                        prog.assoc.extend(p.assoc);
                    }
                }
            }
        };
        add_if("Poll", POLL_PRELUDE);
        // Waker::from_raw names RawWaker, so the two come together
        add_if("RawWaker", RAW_WAKER_PRELUDE);
        add_if("Waker", WAKER_PRELUDE);
        add_if("Context", CONTEXT_PRELUDE);
        add_if("Pin", PIN_PRELUDE);
        if src.contains("PinMacroHelper") {
            add_if("PinMacroHelper", PIN_HELPER_PRELUDE);
        }
    }
    for (name, code) in [("Infallible", INFALLIBLE_PRELUDE), ("PhantomPinned", PHANTOM_PINNED_PRELUDE), ("FpCategory", FP_CATEGORY_PRELUDE), ("Layout", LAYOUT_PRELUDE)] {
        // FpCategory also comes with f32/f64::classify
        let used = src.contains(name) || (name == "FpCategory" && src.contains("classify"));
        if used && !prog.structs.iter().any(|s| s.name == name) && !prog.enums.iter().any(|e| e.name == name) {
            if let Ok(lx) = lex(code) {
                if let Ok(p) = parse(&lx) {
                    prog.funcs.extend(p.funcs);
                    prog.structs.extend(p.structs);
                    prog.enums.extend(p.enums);
                    prog.impls.extend(p.impls);
                    prog.impl_targs.extend(p.impl_targs);
                    prog.assoc.extend(p.assoc);
                }
            }
        }
    }
    if src.contains("Once") && !prog.structs.iter().any(|s| s.name == "Once") && !prog.enums.iter().any(|s| s.name == "Once") {
        if let Ok(lx) = lex(ONCE_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if src.contains("Cursor") && !prog.structs.iter().any(|s| s.name == "Cursor") && !prog.enums.iter().any(|s| s.name == "Cursor") {
        if let Ok(lx) = lex(CURSOR_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if src.contains("AssertUnwindSafe") && !prog.structs.iter().any(|s| s.name == "AssertUnwindSafe") && !prog.enums.iter().any(|s| s.name == "AssertUnwindSafe") {
        if let Ok(lx) = lex(ASSERT_UNWIND_SAFE_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if src.contains("Cell") && !prog.structs.iter().any(|s| s.name == "Cell") && !prog.enums.iter().any(|e| e.name == "Cell") {
        if let Ok(lx) = lex(CELL_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if src.contains("UnsafeCell") && !prog.structs.iter().any(|s| s.name == "UnsafeCell") {
        if let Ok(lx) = lex(UNSAFE_CELL_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if src.contains("MaybeUninit") && !prog.structs.iter().any(|s| s.name == "MaybeUninit") {
        if let Ok(lx) = lex(MAYBE_UNINIT_PRELUDE) {
            if let Ok(p) = parse(&lx) {
                prog.funcs.extend(p.funcs);
                prog.structs.extend(p.structs);
                prog.impls.extend(p.impls);
                prog.impl_targs.extend(p.impl_targs);
                prog.assoc.extend(p.assoc);
            }
        }
    }
    if !src.contains("ManuallyDrop") || prog.structs.iter().any(|s| s.name == "ManuallyDrop") {
        return;
    }
    let Ok(lx) = lex(MANUALLY_DROP_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
    prog.assoc.extend(p.assoc);
}

// std::process's child-process types, in Rust over libc, for programs that spawn with pipes
const PROCESS_PRELUDE: &str = r#"
pub struct Stdio { pub __mode: i32 }
impl Stdio {
    pub fn piped() -> Stdio { Stdio { __mode: 1 } }
    pub fn null() -> Stdio { Stdio { __mode: 2 } }
    pub fn inherit() -> Stdio { Stdio { __mode: 0 } }
}
fn __fl_read_fd(fd: i32, buf: &mut [u8]) -> std::io::Result<usize> {
    loop {
        let n = __fl_sys_read(fd, buf.as_mut_ptr(), buf.len());
        if n >= 0 { return Ok(n as usize); }
        let e = std::io::Error::last_os_error();
        if e.raw_os_error() != Some(4) { return Err(e); }
    }
}
fn __fl_read_all(fd: i32, out: &mut Vec<u8>) -> std::io::Result<usize> {
    let mut buf = [0u8; 65536];
    let mut total = 0usize;
    loop {
        let n = __fl_read_fd(fd, &mut buf)?;
        if n == 0 { return Ok(total); }
        out.extend_from_slice(&buf[..n]);
        total += n;
    }
}
pub struct ChildStdout { __fd: i32 }
impl ChildStdout {
    pub fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> { __fl_read_fd(self.__fd, buf) }
    pub fn read_to_end(&mut self, out: &mut Vec<u8>) -> std::io::Result<usize> { __fl_read_all(self.__fd, out) }
    pub fn read_to_string(&mut self, out: &mut String) -> std::io::Result<usize> { let mut v = Vec::new(); let n = __fl_read_all(self.__fd, &mut v)?; out.push_str(&String::from_utf8_lossy(&v)); Ok(n) }
}
impl Drop for ChildStdout { fn drop(&mut self) { if self.__fd >= 0 { __fl_sys_close(self.__fd); } } }
pub struct ChildStderr { __fd: i32 }
impl ChildStderr {
    pub fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> { __fl_read_fd(self.__fd, buf) }
    pub fn read_to_end(&mut self, out: &mut Vec<u8>) -> std::io::Result<usize> { __fl_read_all(self.__fd, out) }
    pub fn read_to_string(&mut self, out: &mut String) -> std::io::Result<usize> { let mut v = Vec::new(); let n = __fl_read_all(self.__fd, &mut v)?; out.push_str(&String::from_utf8_lossy(&v)); Ok(n) }
}
impl Drop for ChildStderr { fn drop(&mut self) { if self.__fd >= 0 { __fl_sys_close(self.__fd); } } }
pub struct ChildStdin { __fd: i32 }
impl ChildStdin {
    pub fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let n = __fl_sys_write(self.__fd, buf.as_ptr(), buf.len());
        if n < 0 { Err(std::io::Error::last_os_error()) } else { Ok(n as usize) }
    }
    pub fn write_all(&mut self, buf: &[u8]) -> std::io::Result<()> {
        let mut done = 0usize;
        while done < buf.len() { let n = self.write(&buf[done..])?; done += n; }
        Ok(())
    }
    pub fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
}
impl Drop for ChildStdin { fn drop(&mut self) { if self.__fd >= 0 { __fl_sys_close(self.__fd); } } }
pub struct Child { pub stdin: Option<ChildStdin>, pub stdout: Option<ChildStdout>, pub stderr: Option<ChildStderr>, __pid: i32 }
impl Child {
    pub fn id(&self) -> u32 { self.__pid as u32 }
    pub fn kill(&mut self) -> std::io::Result<()> { __fl_sys_kill(self.__pid, 9); Ok(()) }
    pub fn wait(&mut self) -> std::io::Result<ExitStatus> {
        drop(self.stdin.take());
        let mut st: i32 = 0;
        loop {
            let r = __fl_sys_waitpid(self.__pid, &mut st);
            if r >= 0 { break; }
            let e = std::io::Error::last_os_error();
            if e.raw_os_error() != Some(4) { return Err(e); }
        }
        // the wait status: exited (low 7 bits clear) with its code, or killed by a signal
        let code = if st & 0x7f == 0 { (st >> 8) & 0xff } else { -1 - (st & 0x7f) };
        Ok(__fl_exit_status(code))
    }
}
fn __fl_child_new(err: i32, pid: i32, i: i32, o: i32, e: i32) -> std::io::Result<Child> {
    if err != 0 { return Err(std::io::Error::from_raw_os_error(err)); }
    Ok(Child {
        stdin: if i >= 0 { Some(ChildStdin { __fd: i }) } else { None },
        stdout: if o >= 0 { Some(ChildStdout { __fd: o }) } else { None },
        stderr: if e >= 0 { Some(ChildStderr { __fd: e }) } else { None },
        __pid: pid,
    })
}
"#;

// std::fs's directory types, in Rust over the runtime's opendir / readdir / lstat
const FS_PRELUDE: &str = r#"
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileType { __k: u32 }
impl FileType {
    pub fn is_dir(&self) -> bool { self.__k == 1 }
    pub fn is_file(&self) -> bool { self.__k == 2 }
    pub fn is_symlink(&self) -> bool { self.__k == 3 }
}
fn __fl_file_type(k: u32) -> FileType { FileType { __k: k } }
pub struct DirEntry { __dir: String, __name: String, __k: u32 }
impl DirEntry {
    pub fn path(&self) -> String { std::path::Path::new(&self.__dir).join(&self.__name) }
    pub fn file_name(&self) -> String { self.__name.clone() }
    pub fn file_type(&self) -> std::io::Result<FileType> {
        if self.__k != 0 { return Ok(FileType { __k: self.__k }); }
        let m = std::fs::symlink_metadata(self.path())?;
        Ok(m.file_type())
    }
    pub fn metadata(&self) -> std::io::Result<std::fs::Metadata> { std::fs::symlink_metadata(self.path()) }
}
pub struct ReadDir { __h: u64, __dir: String }
impl Iterator for ReadDir {
    type Item = std::io::Result<DirEntry>;
    fn next(&mut self) -> Option<std::io::Result<DirEntry>> {
        let mut name = String::new();
        let mut k: u32 = 0;
        loop {
            if !__fl_dir_next(self.__h, &mut name, &mut k) { return None; }
            if name != "." && name != ".." { return Some(Ok(DirEntry { __dir: self.__dir.clone(), __name: name, __k: k })); }
        }
    }
}
impl Drop for ReadDir { fn drop(&mut self) { __fl_dir_close(self.__h); } }
fn __fl_read_dir(p: &str) -> std::io::Result<ReadDir> {
    let h = __fl_dir_open(p);
    if h == 0 { return Err(std::io::Error::last_os_error()); }
    Ok(ReadDir { __h: h, __dir: p.to_string() })
}
"#;

pub fn add_fs_prelude(prog: &mut Program, uses: bool) {
    let names = ["FileType", "DirEntry", "ReadDir"];
    if !uses || prog.structs.iter().any(|s| names.contains(&s.name.as_str())) {
        return;
    }
    let Ok(lx) = lex(FS_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
    prog.assoc.extend(p.assoc);
}

// add the process types when the program spawns children with pipes and does not define them itself
pub fn add_process_prelude(prog: &mut Program, uses: bool) {
    let names = ["Child", "Stdio", "ChildStdout", "ChildStderr", "ChildStdin"];
    if !uses || prog.structs.iter().any(|s| names.contains(&s.name.as_str())) {
        return;
    }
    let Ok(lx) = lex(PROCESS_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
    prog.assoc.extend(p.assoc);
    prog.externs.extend(p.externs);
}

// std::num::Wrapping: arithmetic that wraps around
const WRAPPING_PRELUDE: &str = r#"
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Wrapping<T>(pub T);
impl std::ops::Add for Wrapping<u8> { type Output = Wrapping<u8>; fn add(self, o: Wrapping<u8>) -> Wrapping<u8> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<u8> { type Output = Wrapping<u8>; fn sub(self, o: Wrapping<u8>) -> Wrapping<u8> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<u8> { type Output = Wrapping<u8>; fn mul(self, o: Wrapping<u8>) -> Wrapping<u8> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<u16> { type Output = Wrapping<u16>; fn add(self, o: Wrapping<u16>) -> Wrapping<u16> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<u16> { type Output = Wrapping<u16>; fn sub(self, o: Wrapping<u16>) -> Wrapping<u16> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<u16> { type Output = Wrapping<u16>; fn mul(self, o: Wrapping<u16>) -> Wrapping<u16> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<u32> { type Output = Wrapping<u32>; fn add(self, o: Wrapping<u32>) -> Wrapping<u32> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<u32> { type Output = Wrapping<u32>; fn sub(self, o: Wrapping<u32>) -> Wrapping<u32> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<u32> { type Output = Wrapping<u32>; fn mul(self, o: Wrapping<u32>) -> Wrapping<u32> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<u64> { type Output = Wrapping<u64>; fn add(self, o: Wrapping<u64>) -> Wrapping<u64> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<u64> { type Output = Wrapping<u64>; fn sub(self, o: Wrapping<u64>) -> Wrapping<u64> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<u64> { type Output = Wrapping<u64>; fn mul(self, o: Wrapping<u64>) -> Wrapping<u64> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<usize> { type Output = Wrapping<usize>; fn add(self, o: Wrapping<usize>) -> Wrapping<usize> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<usize> { type Output = Wrapping<usize>; fn sub(self, o: Wrapping<usize>) -> Wrapping<usize> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<usize> { type Output = Wrapping<usize>; fn mul(self, o: Wrapping<usize>) -> Wrapping<usize> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<i8> { type Output = Wrapping<i8>; fn add(self, o: Wrapping<i8>) -> Wrapping<i8> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<i8> { type Output = Wrapping<i8>; fn sub(self, o: Wrapping<i8>) -> Wrapping<i8> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<i8> { type Output = Wrapping<i8>; fn mul(self, o: Wrapping<i8>) -> Wrapping<i8> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<i16> { type Output = Wrapping<i16>; fn add(self, o: Wrapping<i16>) -> Wrapping<i16> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<i16> { type Output = Wrapping<i16>; fn sub(self, o: Wrapping<i16>) -> Wrapping<i16> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<i16> { type Output = Wrapping<i16>; fn mul(self, o: Wrapping<i16>) -> Wrapping<i16> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<i32> { type Output = Wrapping<i32>; fn add(self, o: Wrapping<i32>) -> Wrapping<i32> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<i32> { type Output = Wrapping<i32>; fn sub(self, o: Wrapping<i32>) -> Wrapping<i32> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<i32> { type Output = Wrapping<i32>; fn mul(self, o: Wrapping<i32>) -> Wrapping<i32> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<i64> { type Output = Wrapping<i64>; fn add(self, o: Wrapping<i64>) -> Wrapping<i64> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<i64> { type Output = Wrapping<i64>; fn sub(self, o: Wrapping<i64>) -> Wrapping<i64> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<i64> { type Output = Wrapping<i64>; fn mul(self, o: Wrapping<i64>) -> Wrapping<i64> { Wrapping(self.0.wrapping_mul(o.0)) } }
impl std::ops::Add for Wrapping<isize> { type Output = Wrapping<isize>; fn add(self, o: Wrapping<isize>) -> Wrapping<isize> { Wrapping(self.0.wrapping_add(o.0)) } }
impl std::ops::Sub for Wrapping<isize> { type Output = Wrapping<isize>; fn sub(self, o: Wrapping<isize>) -> Wrapping<isize> { Wrapping(self.0.wrapping_sub(o.0)) } }
impl std::ops::Mul for Wrapping<isize> { type Output = Wrapping<isize>; fn mul(self, o: Wrapping<isize>) -> Wrapping<isize> { Wrapping(self.0.wrapping_mul(o.0)) } }
"#;

pub fn add_wrapping_prelude(prog: &mut Program, uses: bool) {
    if !uses || prog.structs.iter().any(|s| s.name == "Wrapping") {
        return;
    }
    let Ok(lx) = lex(WRAPPING_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
    prog.assoc.extend(p.assoc);
}

// std::error::Error as a trait (with a hidden type id each impl gets, so a `dyn Error` can be downcast)
const ERROR_PRELUDE: &str = r#"
pub trait Error: std::fmt::Debug + std::fmt::Display {
    fn source(&self) -> Option<&(dyn Error + 'static)> { None }
    fn description(&self) -> &str { "description() is deprecated; use Display" }
    fn cause(&self) -> Option<&dyn Error> { self.source() }
    fn __fl_type_id(&self) -> std::any::TypeId { std::any::TypeId::of::<Self>() }
    fn __fl_display(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{}", self) }
    fn __fl_debug(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{:?}", self) }
}
// Box<dyn Error> made from a &str / String
pub struct __FlMsgError(String);
impl std::fmt::Display for __FlMsgError { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{}", self.0) } }
impl std::fmt::Debug for __FlMsgError { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{:?}", self.0) } }
impl Error for __FlMsgError {}
impl Error for ParseIntError {}
impl Error for ParseFloatError {}
impl Error for TryFromIntError {}
impl Error for std::io::Error {}
impl Error for std::fmt::Error {}
impl Error for std::str::Utf8Error {}
"#;

pub fn add_error_prelude(prog: &mut Program, uses: bool) {
    if !uses || prog.traits.iter().any(|t| t.name == "Error") {
        return;
    }
    let Ok(lx) = lex(ERROR_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.traits.extend(p.traits);
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
}

// add the range types unless the program defines types of the same names itself
pub fn add_range_prelude(prog: &mut Program) {
    let names = ["Range", "RangeInclusive", "RangeFrom", "RangeTo", "RangeToInclusive", "RangeFull"];
    if prog.structs.iter().any(|s| names.contains(&s.name.as_str())) || prog.enums.iter().any(|e| names.contains(&e.name.as_str())) {
        return;
    }
    let Ok(lx) = lex(RANGE_PRELUDE) else { return };
    let Ok(p) = parse(&lx) else { return };
    prog.funcs.extend(p.funcs);
    prog.structs.extend(p.structs);
    prog.impls.extend(p.impls);
    prog.impl_targs.extend(p.impl_targs);
    prog.assoc.extend(p.assoc);
}

// `let x = it.collect();` whose type only a later `let y: T = x;` states: the collect is annotated with T
fn collect_target_from_later_let(mut b: Block) -> Block {
    for i in 0..b.stmts.len() {
        let Stmt::Let(Pat::Bind(x), None, Some(Expr::MCall(_, cm, cta, ca))) = &b.stmts[i] else { continue };
        if cm != "collect" || !cta.is_empty() || !ca.is_empty() {
            continue;
        }
        let later = b.stmts[i + 1..].iter().find_map(|y| match y {
            Stmt::Let(_, Some(t), Some(Expr::Var(v))) if v == x => Some(t.clone()),
            _ => None,
        });
        if let Some(t) = later {
            if let Stmt::Let(_, ann, _) = &mut b.stmts[i] {
                *ann = Some(t);
            }
        }
    }
    b
}

// ---- core::arch vector types and intrinsics, compiled to the C compiler's own (<immintrin.h> / <arm_neon.h>):
// Rust's intrinsics have the C names, arguments and meaning; a const generic immediate (`_mm_srli_si128::<4>(a)`)
// is the C intrinsic's last argument.
pub fn simd_bytes(n: &str) -> Option<u64> {
    match n {
        "__m128i" | "__m128" | "__m128d" => Some(16),
        "__m256i" | "__m256" | "__m256d" => Some(32),
        _ => None,
    }
}

pub const SIMD_PRELUDE_X86: &str = r#"
#[repr(simd)] pub struct __m128i(i64, i64);
#[repr(simd)] pub struct __m128(f32, f32, f32, f32);
#[repr(simd)] pub struct __m128d(f64, f64);
#[repr(simd)] pub struct __m256i(i64, i64, i64, i64);
#[repr(simd)] pub struct __m256(f32, f32, f32, f32, f32, f32, f32, f32);
#[repr(simd)] pub struct __m256d(f64, f64, f64, f64);
impl Clone for __m128i { fn clone(&self) -> Self { *self } }
impl Copy for __m128i {}
impl Clone for __m128 { fn clone(&self) -> Self { *self } }
impl Copy for __m128 {}
impl Clone for __m128d { fn clone(&self) -> Self { *self } }
impl Copy for __m128d {}
impl Clone for __m256i { fn clone(&self) -> Self { *self } }
impl Copy for __m256i {}
impl Clone for __m256 { fn clone(&self) -> Self { *self } }
impl Copy for __m256 {}
impl Clone for __m256d { fn clone(&self) -> Self { *self } }
impl Copy for __m256d {}
extern "C" {
    fn _mm_add_epi32(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_add_epi64(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_and_si128(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_andnot_si128(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_or_si128(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_xor_si128(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_cmpeq_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_cmpgt_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_cmplt_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_min_epu8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_max_epu8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_madd_epi16(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_maddubs_epi16(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_mul_epu32(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_mulhi_epu16(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_mullo_epi16(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_mullo_epi32(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_sad_epu8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_sub_epi16(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_sub_epi32(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_unpackhi_epi64(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_unpacklo_epi64(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_unpackhi_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_unpacklo_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_shuffle_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_alignr_epi8(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_clmulepi64_si128(a: __m128i, b: __m128i) -> __m128i;
    fn _mm_cvtsi128_si32(a: __m128i) -> i32;
    fn _mm_cvtsi128_si64(a: __m128i) -> i64;
    fn _mm_cvtsi32_si128(a: i32) -> __m128i;
    fn _mm_cvtsi64_si128(a: i64) -> __m128i;
    fn _mm_extract_epi32(a: __m128i) -> i32;
    fn _mm_extract_epi64(a: __m128i) -> i64;
    fn _mm_load_si128(p: *const __m128i) -> __m128i;
    fn _mm_loadu_si128(p: *const __m128i) -> __m128i;
    fn _mm_store_si128(p: *mut __m128i, a: __m128i);
    fn _mm_storeu_si128(p: *mut __m128i, a: __m128i);
    fn _mm_movemask_epi8(a: __m128i) -> i32;
    fn _mm_set1_epi8(a: i8) -> __m128i;
    fn _mm_set1_epi16(a: i16) -> __m128i;
    fn _mm_set1_epi32(a: i32) -> __m128i;
    fn _mm_set1_epi64x(a: i64) -> __m128i;
    fn _mm_set_epi8(e15: i8, e14: i8, e13: i8, e12: i8, e11: i8, e10: i8, e9: i8, e8: i8, e7: i8, e6: i8, e5: i8, e4: i8, e3: i8, e2: i8, e1: i8, e0: i8) -> __m128i;
    fn _mm_setr_epi8(e0: i8, e1: i8, e2: i8, e3: i8, e4: i8, e5: i8, e6: i8, e7: i8, e8: i8, e9: i8, e10: i8, e11: i8, e12: i8, e13: i8, e14: i8, e15: i8) -> __m128i;
    fn _mm_set_epi16(e7: i16, e6: i16, e5: i16, e4: i16, e3: i16, e2: i16, e1: i16, e0: i16) -> __m128i;
    fn _mm_set_epi32(e3: i32, e2: i32, e1: i32, e0: i32) -> __m128i;
    fn _mm_set_epi64x(e1: i64, e0: i64) -> __m128i;
    fn _mm_setzero_si128() -> __m128i;
    fn _mm_shuffle_epi32(a: __m128i) -> __m128i;
    fn _mm_slli_epi16(a: __m128i) -> __m128i;
    fn _mm_slli_epi32(a: __m128i) -> __m128i;
    fn _mm_slli_epi64(a: __m128i) -> __m128i;
    fn _mm_srli_epi16(a: __m128i) -> __m128i;
    fn _mm_srli_epi32(a: __m128i) -> __m128i;
    fn _mm_srli_epi64(a: __m128i) -> __m128i;
    fn _mm_slli_si128(a: __m128i) -> __m128i;
    fn _mm_srli_si128(a: __m128i) -> __m128i;
    fn _mm_testz_si128(a: __m128i, b: __m128i) -> i32;
    fn _mm_cvtph_ps(a: __m128i) -> __m128;
    fn _mm_cvtps_ph(a: __m128) -> __m128i;
    fn _mm256_and_si256(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_andnot_si256(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_or_si256(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_xor_si256(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_cmpeq_epi8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_min_epu8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_max_epu8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_shuffle_epi8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_unpackhi_epi8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_unpacklo_epi8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_alignr_epi8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_add_epi32(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_add_epi64(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_mul_epu32(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_madd_epi16(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_maddubs_epi16(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_sad_epu8(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_shuffle_epi32(a: __m256i) -> __m256i;
    fn _mm256_broadcastsi128_si256(a: __m128i) -> __m256i;
    fn _mm256_castsi256_si128(a: __m256i) -> __m128i;
    fn _mm256_extracti128_si256(a: __m256i) -> __m128i;
    fn _mm256_cvtph_ps(a: __m128i) -> __m256;
    fn _mm256_cvtps_ph(a: __m256) -> __m128i;
    fn _mm256_extract_epi64(a: __m256i) -> i64;
    fn _mm256_extract_epi32(a: __m256i) -> i32;
    fn _mm256_load_si256(p: *const __m256i) -> __m256i;
    fn _mm256_loadu_si256(p: *const __m256i) -> __m256i;
    fn _mm256_store_si256(p: *mut __m256i, a: __m256i);
    fn _mm256_storeu_si256(p: *mut __m256i, a: __m256i);
    fn _mm256_movemask_epi8(a: __m256i) -> i32;
    fn _mm256_permute2x128_si256(a: __m256i, b: __m256i) -> __m256i;
    fn _mm256_permute4x64_epi64(a: __m256i) -> __m256i;
    fn _mm256_set1_epi8(a: i8) -> __m256i;
    fn _mm256_set1_epi32(a: i32) -> __m256i;
    fn _mm256_set1_epi64x(a: i64) -> __m256i;
    fn _mm256_setzero_si256() -> __m256i;
    fn _mm256_srli_epi16(a: __m256i) -> __m256i;
    fn _mm256_slli_epi16(a: __m256i) -> __m256i;
    fn _mm256_srli_epi64(a: __m256i) -> __m256i;
    fn _mm256_slli_epi64(a: __m256i) -> __m256i;
    fn _mm256_testz_si256(a: __m256i, b: __m256i) -> i32;
}
"#;

// the intrinsics the prelude declares: their prototypes come from the C header, not from flint
pub static SIMD_INTRINSICS: std::sync::LazyLock<std::collections::HashSet<String>> = std::sync::LazyLock::new(|| {
    SIMD_PRELUDE_X86.split("fn ").skip(1).filter_map(|r| r.split('(').next()).map(|n| n.trim().to_string()).collect()
});

// a program that names an x86 vector type or intrinsic gets the declarations (on x86_64 hosts)
pub fn add_simd_prelude(prog: &mut Program, src: &str) {
    if !cfg!(target_arch = "x86_64") || !(src.contains("__m128") || src.contains("__m256") || src.contains("_mm_") || src.contains("_mm256_")) {
        return;
    }
    if prog.structs.iter().any(|s| simd_bytes(&s.name).is_some()) {
        return;
    }
    if let Ok(lx) = lex(SIMD_PRELUDE_X86) {
        if let Ok(p) = parse(&lx) {
            prog.structs.extend(p.structs);
            prog.impls.extend(p.impls);
            prog.impl_targs.extend(p.impl_targs);
            prog.funcs.extend(p.funcs);
            prog.externs.extend(p.externs);
        }
    }
}

// type aliases' generic defaults (`type IResult<I, O, E = Error<I>>`), by alias name
pub static ALIAS_DEFAULTS: std::sync::LazyLock<std::sync::Mutex<HashMap<String, Vec<(String, Option<Ty>)>>>> = std::sync::LazyLock::new(Default::default);

fn note_alias_defaults(n: &str, gens: &[(String, Option<Ty>)]) {
    if gens.iter().any(|g| g.1.is_some()) {
        ALIAS_DEFAULTS.lock().unwrap().insert(n.to_string(), gens.to_vec());
    }
}

thread_local! { static TY_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

// `Self::Name` (written against the impl's target) replaced by the impl's own `type Name = T`
fn own_assoc_subst(t: &Ty, target: &Ty, m: &HashMap<String, Ty>) -> Ty {
    let r = |x: &Ty| own_assoc_subst(x, target, m);
    match t {
        Ty::Assoc(b, n) if (**b == *target || matches!(&**b, Ty::Param(s) if s == "Self")) && m.contains_key(n) => m[n].clone(),
        Ty::Ref(i, mu) => Ty::Ref(Box::new(r(i)), *mu),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(r).collect()),
        Ty::Array(i, n) => Ty::Array(Box::new(r(i)), *n),
        Ty::Opt(i) => Ty::Opt(Box::new(r(i))),
        Ty::Res(a, b) => Ty::Res(Box::new(r(a)), Box::new(r(b))),
        Ty::App(n, a) => Ty::App(n.clone(), a.iter().map(r).collect()),
        Ty::Vec(i) => Ty::Vec(Box::new(r(i))),
        Ty::Boxed(i) => Ty::Boxed(Box::new(r(i))),
        Ty::Ptr(i, mu) => Ty::Ptr(Box::new(r(i)), *mu),
        Ty::Slice(i) => Ty::Slice(Box::new(r(i))),
        Ty::Rc(i) => Ty::Rc(Box::new(r(i))),
        t => t.clone(),
    }
}

thread_local! {
    // `struct Name<P, Q = default>` headers from a pre-scan of the tokens: (parameters, each one's default tokens)
    pub static STRUCT_DEFAULTS: std::cell::RefCell<HashMap<String, (Vec<String>, Vec<Option<Vec<Tok>>>)>> = Default::default();
}

pub fn scan_struct_defaults(t: &[Tok]) {
    let mut m: HashMap<String, (Vec<String>, Vec<Option<Vec<Tok>>>)> = HashMap::new();
    let mut i = 0;
    while i + 2 < t.len() {
        if let (Tok::Ident(k), Tok::Ident(n), Tok::P("<")) = (&t[i], &t[i + 1], &t[i + 2]) {
            if k == "struct" || k == "enum" || k == "union" {
                let (mut ps, mut ds): (Vec<String>, Vec<Option<Vec<Tok>>>) = (vec![], vec![]);
                let mut j = i + 3;
                let mut depth = 1i32;
                let mut expect_name = true;
                let mut cur_default: Option<Vec<Tok>> = None;
                let mut any_default = false;
                while j < t.len() && depth > 0 {
                    match &t[j] {
                        Tok::P("<") => depth += 1,
                        Tok::P("<<") => depth += 2,
                        Tok::P(">") => depth -= 1,
                        Tok::P(">>") => depth -= 2,
                        _ => {}
                    }
                    if depth <= 0 {
                        break;
                    }
                    if depth == 1 && matches!(t[j], Tok::P(",")) {
                        if let Some(d) = cur_default.take() { if let Some(l) = ds.last_mut() { *l = Some(d); } }
                        expect_name = true;
                        j += 1;
                        continue;
                    }
                    if let Some(d) = cur_default.as_mut() {
                        d.push(t[j].clone());
                    } else if depth == 1 && matches!(t[j], Tok::P("=")) {
                        cur_default = Some(vec![]);
                        any_default = true;
                    } else if expect_name {
                        match &t[j] {
                            Tok::Lifetime(_) => expect_name = false,
                            Tok::Ident(w) if w == "const" => {}
                            Tok::Ident(w) => { ps.push(w.clone()); ds.push(None); expect_name = false; }
                            _ => {}
                        }
                    }
                    j += 1;
                }
                if let Some(d) = cur_default.take() { if let Some(l) = ds.last_mut() { *l = Some(d); } }
                if any_default {
                    m.insert(n.clone(), (ps, ds));
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    STRUCT_DEFAULTS.with(|s| *s.borrow_mut() = m);
}

thread_local! { pub static REAL_ERROR_TRAIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
