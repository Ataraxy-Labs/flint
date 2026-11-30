// HashMap / HashSet / BTreeMap / BTreeSet, dyn Trait vtables, operator overloading and module path lookup.
//
// Maps are dense arrays of keys and values (insertion order; sorted order for BTree*) plus an open-addressing
// index of positions. Every operation is a static helper generated once per map type.

use crate::emit::*;
use crate::syntax::*;
use std::collections::HashMap;

impl<'a> Fx<'a> {
    // ---- module paths: geometry::shapes::area -> area, if that is what exists
    pub fn norm(&self, name: &str) -> String {
        let exists = |n: &str| {
            self.g.funcs.contains_key(n)
                || self.g.structs.contains_key(n)
                || self.g.enums.contains_key(n)
                || self.g.consts.contains_key(n)
                || self.g.traits.contains(n)
                || self.g.externs.contains_key(n)
                || n.rsplit_once("::").map_or(false, |(e, v)| self.g.enums.get(e).map_or(false, |d| d.variants.iter().any(|x| x.0 == v)))
        };
        if exists(name) {
            return name.to_string();
        }
        // `V::splat` where V is a generic parameter of this instance: resolved through V's impls, never by dropping
        // the `V::` (that finds an unrelated free fn `splat`)
        if let Some((head, _)) = name.split_once("::") {
            if self.sub.contains_key(head) && head != "Self" {
                return name.to_string();
            }
        }
        // `use` declarations: an alias for the first path segment, or a glob that brings names in
        if self.lookup(name.split("::").next().unwrap_or("")).is_none() {
            let (head, rest) = match name.split_once("::") {
                Some((h, r)) => (h, Some(r)),
                None => (name, None),
            };
            for (local, full) in self.g.uses.iter().rev() {
                if local == head && full != name {
                    let cand = match rest {
                        Some(r) => format!("{}::{}", full, r),
                        None => full.clone(),
                    };
                    let std = ["std::", "core::", "alloc::"].iter().any(|p| cand.starts_with(p));
                    if std {
                        // std paths are known by their last two segments (mem::swap, Arc::clone, Cow::Borrowed)
                        let segs: Vec<&str> = cand.split("::").collect();
                        let n = segs.len();
                        return if n >= 2 { format!("{}::{}", segs[n - 2], segs[n - 1]) } else { cand.clone() };
                    }
                    let c = self.norm_plain(&cand);
                    if exists(&c) {
                        return c;
                    }
                }
            }
            if rest.is_none() {
                for (local, full) in &self.g.uses {
                    if local == "*" {
                        let c = self.norm_plain(&format!("{}::{}", full, name));
                        // a glob brings in only what the module lets this code see (its private items stay out)
                        if exists(&c) && self.accessible(&c) {
                            return c;
                        }
                    }
                }
            }
        }
        if name.contains("::") && self.lookup(name.split("::").next().unwrap_or("")).is_none() {
            let segs: Vec<&str> = name.split("::").collect();
            let n = segs.len();
            // a path through a re-export of std (`foo::my_std::io::stdout`, `self::std::mem::swap`)
            for i in 0..n.saturating_sub(1) {
                let via_use = self.g.uses.iter().rev().find(|(l, f)| l == segs[i] && ["std", "core", "alloc"].iter().any(|r| f == r || f.starts_with(&format!("{}::", r)))).map(|(_, f)| f.clone());
                let full = if matches!(segs[i], "std" | "core" | "alloc") && i > 0 { Some(segs[i].to_string()) } else { via_use };
                if let Some(f) = full {
                    let cand: Vec<String> = f.split("::").map(|x| x.to_string()).chain(segs[i + 1..].iter().map(|x| x.to_string())).collect();
                    let k = cand.len();
                    if k >= 2 {
                        return format!("{}::{}", cand[k - 2], cand[k - 1]);
                    }
                }
            }
            if !exists(&self.norm_plain(name)) {
                // a re-export inside a module: `m::Alias` where `pub use path as Alias`
                let last = segs[n - 1];
                for (local, full) in self.g.uses.iter().rev() {
                    if local == last && full != name {
                        let c = self.norm_plain(full);
                        if exists(&c) {
                            return c;
                        }
                    }
                }
            }
        }
        if !name.contains("::") {
            return name.to_string();
        }
        self.norm_plain(name)
    }

    fn norm_plain(&self, name: &str) -> String {
        let exists = |n: &str| {
            self.g.funcs.contains_key(n)
                || self.g.structs.contains_key(n)
                || self.g.enums.contains_key(n)
                || self.g.consts.contains_key(n)
                || self.g.traits.contains(n)
                || self.g.externs.contains_key(n)
                || n.rsplit_once("::").map_or(false, |(e, v)| self.g.enums.get(e).map_or(false, |d| d.variants.iter().any(|x| x.0 == v)))
        };
        if exists(name) || !name.contains("::") {
            return name.to_string();
        }
        let parts: Vec<&str> = name.split("::").collect();
        // `std::ptr::read`: a std path names std, never a crate's free fn `read`; std is known by its last two
        // segments (`ptr::read`)
        if parts.len() >= 3 && matches!(parts[0], "std" | "core" | "alloc") {
            let two = parts[parts.len() - 2..].join("::");
            let last = parts[parts.len() - 1];
            // a std type flint models under its own name (`std::cmp::Reverse` is `Reverse`)
            if !exists(&two) && last.chars().next().map_or(false, |c| c.is_ascii_uppercase()) && exists(last) {
                return last.to_string();
            }
            return two;
        }
        if parts.len() == 3 {
            // Type::Trait::CONST without a trait-specific constant: Type::CONST
            let c = format!("{}::{}", parts[0], parts[2]);
            if self.g.consts.contains_key(&c) && !self.g.consts.contains_key(&format!("{}::{}", parts[1], parts[2])) {
                return c;
            }
        }
        for k in 1..parts.len() {
            // `AtomicPtr::new` never shortens to a free fn `new`: the segment dropped would name a type
            if k == parts.len() - 1 && parts[k - 1].chars().next().map_or(false, |ch| ch.is_ascii_uppercase()) {
                break;
            }
            let c = parts[k..].join("::");
            if k + 1 < parts.len() && self.g.funcs.contains_key(&c) {
                return c;
            }
            // a function named by its module path (m1::m2::f), reached through a shorter path (m2::f)
            if k == 1 {
                let suffix = format!("::{}", name);
                let mut hits = self.g.funcs.keys().filter(|f| f.ends_with(&suffix));
                if let (Some(h), None) = (hits.next(), hits.next()) {
                    return h.clone();
                }
            }
            if exists(&c) {
                return c;
            }
        }
        name.to_string()
    }

    pub fn hash_code(&mut self, c: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        Ok(match &t {
            Ty::Int(_) | Ty::Char | Ty::Bool => format!("fl_mix((uint64_t)({}))", c),
            Ty::Str => format!("({{ fl_str __hs = {}; fl_hash_bytes(__hs.p, __hs.len); }})", c),
            Ty::String => format!("fl_hash_bytes(({0}).p, ({0}).len)", c),
            Ty::Unit => "0".into(),
            Ty::Ptr(..) => format!("((uint64_t)(uintptr_t)({}))", c),
            Ty::Ref(i, _) | Ty::Boxed(i) | Ty::Rc(i) => self.hash_code(&format!("(*{})", c), i)?,
            Ty::Tuple(ts) => {
                let mut s = String::from("({ uint64_t __h = 17; ");
                for (k, x) in ts.iter().enumerate() {
                    s.push_str(&format!("__h = __h * 31 + {}; ", self.hash_code(&format!("{}.m_{}", c, k), x)?));
                }
                s.push_str("__h; })");
                s
            }
            Ty::Array(e, n) => {
                let inner = self.hash_code(&format!("{}.a[__k]", c), e)?;
                format!("({{ uint64_t __h = 17; for (uint64_t __k = 0; __k < {}; __k++) __h = __h * 31 + {}; __h; }})", n, inner)
            }
            Ty::Vec(e) => {
                let inner = self.hash_code(&format!("({}).p[__k]", c), e)?;
                format!("({{ uint64_t __h = 17; for (uint64_t __k = 0; __k < ({}).len; __k++) __h = __h * 31 + {}; __h; }})", c, inner)
            }
            Ty::Opt(i) => {
                let inner = self.hash_code(&crate::emit::opt_val(&cty(&t), c), i)?;
                format!("({0} ? {1} + 1 : 0)", crate::emit::opt_is(&cty(&t), c), inner)
            }
            Ty::Named(_) | Ty::App(..) => {
                let h = self.helper("hash", &t)?;
                format!("{}(&{})", h, c)
            }
            _ => return Err(format!("{} cannot be a map key (no Hash)", show(&t))),
        })
    }

    // body of the per-type hash helper: combine fields
    pub fn hash_fields(&mut self, c: &str, t: &Ty) -> R<String> {
        if let Some((hname, mut gargs)) = self.resolve_method(t, "hash")? {
            if self.g.funcs.get(&hname).map_or(false, |f| f.trait_name.as_deref() == Some("Hash") && f.params.len() == 1) {
                if let Some(last) = gargs.last_mut() {
                    if matches!(self.resolve(last), Ty::Var(_)) {
                        *last = Ty::Named("FlHasher".into());
                    }
                }
                let cname = self.request(&hname, &gargs);
                return Ok(format!("S_FlHasher __hs = {{ .m_state = 0xcbf29ce484222325ULL }}; {}(v, &__hs); return __hs.m_state;", cname));
            }
        }
        let mut s = String::from("uint64_t __h = 17; ");
        if let Some((fs, _)) = struct_fields(self.g, t) {
            for (f, ft) in &fs {
                s.push_str(&format!("__h = __h * 31 + {}; ", self.hash_code(&format!("{}.m_{}", c, f), ft)?));
            }
        } else if let Some(vs) = enum_variants(self.g, t) {
            s.push_str(&format!("__h = {}.tag; ", c));
            for (k, (vn, fs, _)) in vs.iter().enumerate() {
                s.push_str(&format!("if ({}.tag == {}) {{ ", c, crate::emit::enum_tag(self.g, t, k)));
                for (f, ft) in fs {
                    s.push_str(&format!("__h = __h * 31 + {}; ", self.hash_code(&format!("{}.u.v_{}.m_{}", c, vn, f), ft)?));
                }
                s.push_str("} ");
            }
        }
        s.push_str("return __h;");
        Ok(s)
    }

    // generate find / rehash / put / del for a map or set type; returns the helper prefix
    // the helper prefix for a map type; the helpers themselves are generated at the end of the function, once
    // the key type is known (`let mut seen = HashSet::new();` learns its key type later)
    pub fn map_helpers(&mut self, t: &Ty) -> R<String> {
        self.pending_maps.push(t.clone());
        Ok(format!("fl_m_{}", mangle(t)))
    }

    pub fn gen_map_helpers(&mut self, t: &Ty) -> R<String> {
        let t = self.deep(t);
        if has_var(&t) {
            return Err(format!("type annotations needed for {}", show(&t)));
        }
        let (k, v, sorted) = match &t {
            Ty::Map(k, v, s) => ((**k).clone(), Some((**v).clone()), *s),
            Ty::Set(k, s) => ((**k).clone(), None, *s),
            _ => unreachable!(),
        };
        let p = format!("fl_m_{}", mangle(&t));
        if !self.helper_done.insert(p.clone()) {
            return Ok(p);
        }
        let ct = cty(&t);
        let kt = fty(&k);
        let vt = v.as_ref().map(fty).unwrap_or_else(|| "char".into());
        let protos = format!(
            "static int64_t {p}_find({ct}* m, {kt}* key);\nstatic void {p}_rehash({ct}* m, uint64_t icap);\nstatic int64_t {p}_put({ct}* m, {kt} key, {vt} val, int* existed);\nstatic int {p}_del({ct}* m, {kt}* key, {vt}* out);\n"
        );
        self.helper_protos.push(format!("#ifndef HP_{p}\n#define HP_{p}\n{protos}#endif\n"));
        let (hk, hj, hn) = if sorted {
            let (hd, hp, hb) = (self.helper_done.clone(), self.helper_protos.len(), self.helper_bodies.len());
            match self.hash_code("(*key)", &k) {
                Ok(hk) => (hk, self.hash_code("m->k[j]", &k)?, self.hash_code("key", &k)?),
                Err(_) => {
                    // BTreeMap / BTreeSet only require K: Ord, not K: Hash
                    self.helper_done = hd;
                    self.helper_protos.truncate(hp);
                    self.helper_bodies.truncate(hb);
                    ("0ULL".into(), "0ULL".into(), "0ULL".into())
                }
            }
        } else {
            (self.hash_code("(*key)", &k)?, self.hash_code("m->k[j]", &k)?, self.hash_code("key", &k)?)
        };
        let eq = self.eq_code("m->k[e]", "(*key)", &k)?;
        let place = if sorted {
            let c = self.cmp_code("m->k[__p]", "key", &k)?;
            format!(
                "uint64_t __p = 0; while (__p < m->len && ({c}) < 0) __p++; memmove(m->k + __p + 1, m->k + __p, (m->len - __p) * sizeof *m->k); memmove(m->v + __p + 1, m->v + __p, (m->len - __p) * sizeof *m->v); m->k[__p] = key; m->v[__p] = val; m->len++; {p}_rehash(m, m->icap); return __p;"
            )
        } else {
            format!("uint64_t mask = m->icap - 1, i = ({hn}) & mask; while (m->ix[i] != -1) i = (i + 1) & mask; m->k[m->len] = key; m->v[m->len] = val; m->ix[i] = (int64_t)m->len; return (int64_t)m->len++;")
        };
        let bodies = format!(
            "static int64_t {p}_find({ct}* m, {kt}* key) {{ if (!m->icap) return -1; uint64_t mask = m->icap - 1, i = ({hk}) & mask; for (;;) {{ int64_t e = m->ix[i]; if (e == -1) return -1; if ({eq}) return e; i = (i + 1) & mask; }} }}\n\
static void {p}_rehash({ct}* m, uint64_t icap) {{ if (!icap) icap = 16; m->ix = malloc(icap * sizeof *m->ix); memset(m->ix, 0xff, icap * sizeof *m->ix); m->icap = icap; for (uint64_t j = 0; j < m->len; j++) {{ uint64_t i = ({hj}) & (icap - 1); while (m->ix[i] != -1) i = (i + 1) & (icap - 1); m->ix[i] = (int64_t)j; }} }}\n\
static int64_t {p}_put({ct}* m, {kt} key, {vt} val, int* existed) {{ int64_t e = {p}_find(m, &key); if (e >= 0) {{ m->v[e] = val; *existed = 1; return e; }} *existed = 0; if ((m->len + 1) * 2 > m->icap) {p}_rehash(m, m->icap ? m->icap * 2 : 16); uint64_t c1 = m->cap, c2 = m->cap; m->k = fl_grow(m->k, &c1, m->len + 1, sizeof *m->k); m->v = fl_grow(m->v, &c2, m->len + 1, sizeof *m->v); m->cap = c1; {place} }}\n\
static int {p}_del({ct}* m, {kt}* key, {vt}* out) {{ int64_t e = {p}_find(m, key); if (e < 0) return 0; if (out) *out = m->v[e]; m->len--; for (uint64_t j = (uint64_t)e; j < m->len; j++) {{ m->k[j] = m->k[j + 1]; m->v[j] = m->v[j + 1]; }} {p}_rehash(m, m->icap); return 1; }}\n"
        );
        self.helper_bodies.push(format!("#ifndef HB_{p}\n#define HB_{p}\n{bodies}#endif\n"));
        Ok(p)
    }

    // a key argument (`&k`, `k`, or `&str` for String keys) as a C lvalue of the key type, with its setup
    fn key_arg(&mut self, e: &Expr, k: &Ty) -> R<(String, String)> {
        let (c, t) = self.expr(e, None)?;
        let (c, t) = self.deref_code(&c, &t);
        let tmp = self.fresh("key");
        let k = self.resolve(k);
        if k == Ty::String && self.resolve(&t) == Ty::Str {
            return Ok((format!("fl_str {0}__s = {1}; fl_string {0} = fl_str_from({0}__s.p, {0}__s.len); ", tmp, c), tmp));
        }
        self.unify(&k, &t, "map key")?;
        Ok((format!("{} {} = {}; ", fty(&k), tmp, c), tmp))
    }

    pub fn map_method(&mut self, c: &str, t: &Ty, lv: bool, m: &str, args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let t = self.resolve(t);
        let (k, v, is_set) = match &t {
            Ty::Map(k, v, _) => ((**k).clone(), (**v).clone(), false),
            Ty::Set(k, _) => ((**k).clone(), Ty::Unit, true),
            _ => unreachable!(),
        };
        let p = self.map_helpers(&t)?;
        let ct = cty(&t);
        let bind = if lv { format!("{}* __m = &{};", ct, c) } else { format!("{0} __mv = {1}; {0}* __m = &__mv;", ct, c) };
        let _ = expect;
        Ok(match (m, args.len()) {
            ("len", 0) => (format!("({{ {} __m->len; }})", bind), Ty::Int("usize")),
            ("is_empty", 0) => (format!("({{ {} __m->len == 0; }})", bind), Ty::Bool),
            ("clear", 0) => (format!("({{ {} __m->len = 0; if (__m->icap) memset(__m->ix, 0xff, __m->icap * sizeof *__m->ix); }})", bind), Ty::Unit),
            ("insert", 2) if !is_set => {
                let (kc, _) = self.expr_coerce(&args[0], &k)?;
                let kc = self.slot(kc, &k);
                let (vc, _) = self.expr_coerce(&args[1], &v)?;
                let vc = self.slot(vc, &v);
                let ot = Ty::Opt(Box::new(v.clone()));
                self.use_ty(&ot);
                (format!("({{ {b} {kt} __k = {kc}; {vt} __v = {vc}; int64_t __e = {p}_find(__m, &__k); {ot} __o = {{ 0 }}; if (__e >= 0) {{ __o = OJ_{ot}((__m->v[__e])); __m->v[__e] = __v; }} else {{ int __x; {p}_put(__m, __k, __v, &__x); }} __o; }})", b = bind, kt = fty(&k), vt = fty(&v), ot = cty(&ot)), ot)
            }
            ("insert", 1) if is_set => {
                let (kc, _) = self.expr_coerce(&args[0], &k)?;
                (format!("({{ {} {} __k = {}; int __x; {}_put(__m, __k, 0, &__x); !__x; }})", bind, fty(&k), kc, p), Ty::Bool)
            }
            ("get" | "get_mut", 1) if !is_set => {
                let (setup, key) = self.key_arg(&args[0], &k)?;
                let ot = Ty::Opt(Box::new(Ty::Ref(Box::new(v.clone()), m == "get_mut")));
                self.use_ty(&ot);
                (format!("({{ {} {}int64_t __e = {}_find(__m, &{}); __e >= 0 ? OJ_{}((&__m->v[__e])) : ON_{}; }})", bind, setup, p, key, cty(&ot), cty(&ot)), ot)
            }
            ("get", 1) if is_set => {
                let (setup, key) = self.key_arg(&args[0], &k)?;
                let ot = Ty::Opt(Box::new(Ty::Ref(Box::new(k.clone()), false)));
                self.use_ty(&ot);
                (format!("({{ {} {}int64_t __e = {}_find(__m, &{}); __e >= 0 ? OJ_{}((&__m->k[__e])) : ON_{}; }})", bind, setup, p, key, cty(&ot), cty(&ot)), ot)
            }
            ("contains_key" | "contains", 1) => {
                let (setup, key) = self.key_arg(&args[0], &k)?;
                (format!("({{ {} {}{}_find(__m, &{}) >= 0; }})", bind, setup, p, key), Ty::Bool)
            }
            ("remove", 1) => {
                let (setup, key) = self.key_arg(&args[0], &k)?;
                if is_set {
                    (format!("({{ {} {}char __o; {}_del(__m, &{}, &__o); }})", bind, setup, p, key), Ty::Bool)
                } else {
                    let ot = Ty::Opt(Box::new(v.clone()));
                    self.use_ty(&ot);
                    (format!("({{ {} {}{} __dv; memset(&__dv, 0, sizeof __dv); bool __dt = {}_del(__m, &{}, &__dv); {}; }})", bind, setup, fty(&v), p, key, crate::emit::opt_of(&cty(&ot), "__dt", "__dv")), ot)
                }
            }
            ("retain", 1) => {
                // the entries the closure rejects, found first, then removed
                let f = self.callable_pub(&args[0])?;
                let kr = Ty::Ref(Box::new(k.clone()), false);
                let fargs = if is_set { vec![("(&__m->k[__j])".to_string(), kr)] } else { vec![("(&__m->k[__j])".to_string(), kr), ("(&__m->v[__j])".to_string(), Ty::Ref(Box::new(v.clone()), true))] };
                let (keep, _) = self.invoke_pub(&f, fargs)?;
                let del = if is_set { format!("char __o; {}_del(__m, &__gone[__g], &__o);", p) } else { format!("{} __dv; {}_del(__m, &__gone[__g], &__dv);", fty(&v), p) };
                (format!("({{ {bind} {kt}* __gone = malloc((__m->len ? __m->len : 1) * sizeof *__gone); uint64_t __ng = 0; for (uint64_t __j = 0; __j < __m->len; __j++) if (!({keep})) __gone[__ng++] = __m->k[__j]; for (uint64_t __g = 0; __g < __ng; __g++) {{ {del} }} free(__gone); }})", kt = fty(&k)), Ty::Unit)
            }
            ("clone", 0) => (self.clone_code(c, &t)?, t.clone()),
            ("extend", 1) => {
                let (code, _) = self.pipeline_extend_map(&args[0], c, &t)?;
                (code, Ty::Unit)
            }
            ("is_subset" | "is_superset" | "is_disjoint", 1) if is_set => {
                let (o, ot) = self.expr(&args[0], None)?;
                let (o, ot) = self.deref_code(&o, &ot);
                self.unify(&t, &ot, m)?;
                let (a, b) = if m == "is_superset" { ("__o", "__m") } else { ("__m", "__o") };
                let test = if m == "is_disjoint" { "<" } else { ">=" };
                (format!("({{ {} {} __ov = {}; {}* __o = &__ov; bool __r = 1; for (uint64_t __j = 0; __r && __j < {a}->len; __j++) __r = {p}_find({b}, &{a}->k[__j]) {test} 0; __r; }})", bind, ct, o, ct), Ty::Bool)
            }
            ("entry", 1) => return Err("use the entry API as map.entry(k).or_insert(v) / .or_default() / .or_insert_with(f)".into()),
            _ => return Err(format!("no method `{}` with {} argument(s) on {} (not supported yet)", m, args.len(), show(&self.deep(&t)))),
        })
    }

    // map.entry(k).or_insert(v) / .or_insert_with(f) / .or_default(), optionally after .and_modify(f): yields &mut V
    pub fn entry_call(&mut self, map: &Expr, key: &Expr, modify: Option<&Expr>, m: &str, args: &[Expr]) -> R<(String, Ty)> {
        let (mc, mt) = self.expr(map, None)?;
        let lv = is_lvalue(map);
        let (mc, mt) = self.deref_code(&mc, &mt);
        let mt = self.resolve(&mt);
        let Ty::Map(k, v, _) = mt.clone() else {
            return Err(format!(".entry() needs a map, found {}", show(&self.deep(&mt))));
        };
        if !lv && !mc.starts_with("(*") {
            return Err(".entry() needs a map place".into());
        }
        let p = self.map_helpers(&mt)?;
        let (kc, _) = self.expr_coerce(key, &k)?;
        let init = match (m, args.len()) {
            ("or_insert", 1) => self.expr_coerce(&args[0], &v)?.0,
            ("or_insert_with", 1) => {
                let f = self.callable_pub(&args[0])?;
                let (c, t) = self.invoke_pub(&f, vec![])?;
                self.unify(&v, &t, "or_insert_with")?;
                c
            }
            ("or_default", 0) => self.default_code(&v)?,
            _ => return Err(format!("entry(..).{}() is not supported yet", m)),
        };
        let mod_code = match modify {
            Some(f) => {
                let f = self.callable_pub(f)?;
                let (c, _) = self.invoke_pub(&f, vec![("(&__m->v[__e])".into(), Ty::Ref(v.clone(), true))])?;
                format!("else {{ {}; }}", c)
            }
            None => String::new(),
        };
        let rt = Ty::Ref(v.clone(), true);
        Ok((format!("({{ {ct}* __m = &{mc}; {kt} __k = {kc}; int64_t __e = {p}_find(__m, &__k); if (__e < 0) {{ int __x; __e = {p}_put(__m, __k, {init}, &__x); }} {mod_code} &__m->v[__e]; }})", ct = cty(&mt), kt = fty(&k)), rt))
    }

    fn pipeline_extend_map(&mut self, src: &Expr, target: &str, t: &Ty) -> R<(String, Ty)> {
        let p = self.map_helpers(t)?;
        let (code, st) = self.expr(src, None)?;
        let (code, st) = self.deref_code(&code, &st);
        // any other source of items (a map, an iterator object, an Option): its items collected first
        let (code, st) = if matches!(self.resolve(&st), Ty::Vec(_)) {
            (code, st)
        } else {
            let item = match self.resolve(t) {
                Ty::Map(k, v, _) => Ty::Tuple(vec![*k, *v]),
                Ty::Set(k, _) => *k,
                _ => self.new_var(),
            };
            let want = Ty::Vec(Box::new(item));
            let is_iter = crate::ext::is_chain(src) || matches!(self.resolve(&st), Ty::App(ref n, _) if n == "FlIter");
            let items = if is_iter { src.clone() } else { Expr::MCall(Box::new(src.clone()), "into_iter".into(), vec![], vec![]) };
            let e = Expr::MCall(Box::new(items), "collect".into(), vec![want.clone()], vec![]);
            self.expr_coerce(&e, &want)?
        };
        let ct = cty(t);
        match (self.resolve(t), self.resolve(&st)) {
            (Ty::Map(k, v, _), Ty::Vec(e)) => {
                self.unify(&Ty::Tuple(vec![(*k).clone(), (*v).clone()]), &e, "extend")?;
                Ok((format!("({{ {ct}* __m = &{target}; {} __s = {code}; for (uint64_t __j = 0; __j < __s.len; __j++) {{ int __x; {p}_put(__m, __s.p[__j].m_0, __s.p[__j].m_1, &__x); }} }})", cty(&self.resolve(&st))), Ty::Unit))
            }
            (Ty::Set(k, _), Ty::Vec(e)) => {
                self.unify(&k, &e, "extend")?;
                Ok((format!("({{ {ct}* __m = &{target}; {} __s = {code}; for (uint64_t __j = 0; __j < __s.len; __j++) {{ int __x; {p}_put(__m, __s.p[__j], 0, &__x); }} }})", cty(&self.resolve(&st))), Ty::Unit))
            }
            (_, o) => Err(format!("extend with {} is not supported yet", show(&self.deep(&o)))),
        }
    }

    pub fn map_index(&mut self, c: &str, t: &Ty, key: &Expr) -> R<(String, Ty)> {
        let t = self.resolve(t);
        let Ty::Map(k, v, _) = t.clone() else { unreachable!() };
        let p = self.map_helpers(&t)?;
        let (setup, kc) = self.key_arg(key, &k)?;
        Ok((format!("(*({{ {}* __m = &{}; {}int64_t __e = {}_find(__m, &{}); if (__e < 0) fl_panic(\"key not found in map\"); &__m->v[__e]; }}))", cty(&t), c, setup, p, kc), *v))
    }

    pub fn map_debug(&mut self, c: &str, t: &Ty, stream: &str) -> R<String> {
        let lit = |s: &str| format!("fputs(\"{}\", {});", esc_c(s), stream);
        let t = self.deep(t);
        match &t {
            Ty::Map(k, v, _) => {
                let dk = self.debug_code(&format!("({}).k[__j]", c), k, stream)?;
                let dv = self.debug_code(&format!("({}).v[__j]", c), v, stream)?;
                Ok(format!("{} for (uint64_t __j = 0; __j < ({c}).len; __j++) {{ if (__j) {} {} {} {} }} {}", lit("{"), lit(", "), dk, lit(": "), dv, lit("}")))
            }
            Ty::Set(k, _) => {
                let dk = self.debug_code(&format!("({}).k[__j]", c), k, stream)?;
                Ok(format!("{} for (uint64_t __j = 0; __j < ({c}).len; __j++) {{ if (__j) {} {} }} {}", lit("{"), lit(", "), dk, lit("}")))
            }
            _ => unreachable!(),
        }
    }

    pub fn map_clone(&mut self, c: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        let p = self.map_helpers(&t)?;
        let (k, v) = match &t {
            Ty::Map(k, v, _) => ((**k).clone(), Some((**v).clone())),
            Ty::Set(k, _) => ((**k).clone(), None),
            _ => unreachable!(),
        };
        let ck = self.clone_code("__s.k[__j]", &k)?;
        let cv = match &v {
            Some(v) => self.clone_code("__s.v[__j]", v)?,
            None => "0".into(),
        };
        Ok(format!("({{ {0} __s = {1}; {0} __d = {{ 0 }}; __d.len = __d.cap = __s.len; __d.k = malloc((__s.len ? __s.len : 1) * sizeof *__d.k); __d.v = malloc((__s.len ? __s.len : 1) * sizeof *__d.v); for (uint64_t __j = 0; __j < __s.len; __j++) {{ __d.k[__j] = {2}; __d.v[__j] = {3}; }} {4}_rehash(&__d, __s.icap ? __s.icap : 16); __d; }})", cty(&t), c, ck, cv, p))
    }

    // ---- dyn Trait
    pub fn vtable(&mut self, tr: &str, concrete: &Ty) -> R<String> {
        let concrete = self.deep(concrete);
        if matches!(tr, "Send" | "Sync" | "Unpin" | "Any") && !self.g.trait_sigs.contains_key(tr) {
            // marker traits (and Any): no methods; the one entry identifies the concrete type
            let am = crate::emit::mangle_any(&concrete);
            let name = format!("fl_vt_{}_{}", tr, am);
            if self.helper_done.insert(name.clone()) {
                let dropf = self.dyn_drop_fn(&concrete)?;
                self.helper_bodies.push(format!("#ifndef HV_{0}\n#define HV_{0}\nstatic const char {0}_tag = 0;\nstatic const void* {0}[] = {{ (const void*)&{0}_tag, {1} }};\n#endif\n", format!("fl_vt_Any_{}", am), dropf));
            }
            return Ok(format!("fl_vt_Any_{}", am));
        }
        if tr == "PartialEq" && !self.g.trait_sigs.contains_key(tr) {
            // a trait object's PartialEq supertrait: eq against a value of the concrete type
            let name = format!("fl_vt_PartialEq_{}", mangle(&concrete));
            if self.helper_done.insert(name.clone()) {
                self.use_ty(&concrete);
                let eq = self.eq_code("(*__a)", "(*__b)", &concrete)?;
                let dropf = self.dyn_drop_fn(&concrete)?;
                self.helper_bodies.push(format!("#ifndef HV_{0}\n#define HV_{0}\nstatic bool {0}_eq(const void* __pa, const void* __pb) {{ const {1}* __a = (const {1}*)__pa; const {1}* __b = (const {1}*)__pb; return {2}; }}\nstatic const void* {0}[] = {{ (const void*){0}_eq, {3} }};\n#endif\n", name, cty(&concrete), eq, dropf));
            }
            return Ok(name);
        }
        if tr == "Write" && !self.g.trait_sigs.contains_key(tr) {
            // a Vec whose element type nothing decided yet: the byte buffer io::Write is implemented for
            if let Ty::Vec(e) = &concrete {
                if matches!(self.resolve(e), Ty::Var(_)) {
                    let _ = self.unify(&Ty::Int("u8"), e, "dyn Write");
                }
            }
            let concrete = self.deep(&concrete);
            // dyn io::Write: one entry writing n bytes, for the writers flint knows
            let name = format!("fl_vt_Write_{}", mangle(&concrete));
            if self.helper_done.insert(name.clone()) {
                let body = match &concrete {
                    Ty::Named(n) if crate::ext::std_stream(n).is_some() => format!("fwrite(__p, 1, __n, {}); return __n;", crate::ext::std_stream(n).unwrap()),
                    Ty::Vec(e) if matches!(**e, Ty::Int("u8")) => {
                        self.use_ty(&concrete);
                        format!("{0}* __v = ({0}*)__self; __v->p = fl_grow(__v->p, &__v->cap, __v->len + __n, 1); memcpy(__v->p + __v->len, __p, __n); __v->len += __n; return __n;", cty(&concrete))
                    }
                    _ => {
                        self.helper_done.remove(&name);
                        return Err(format!("{} cannot be used as a dyn Write yet", show(&concrete)));
                    }
                };
                let dropf = self.dyn_drop_fn(&concrete)?;
                self.helper_bodies.push(format!("#ifndef HV_{0}\n#define HV_{0}\nstatic size_t {0}_w(void* __self, const uint8_t* __p, size_t __n) {{ (void)__self; {1} }}\nstatic const void* {0}[] = {{ (const void*){0}_w, {2} }};\n#endif\n", name, body, dropf));
            }
            return Ok(name);
        }
        // dyn ToString: the Display printer (to_string formats into a buffer through it)
        if matches!(tr, "Debug" | "Display" | "ToString") && !self.g.trait_sigs.contains_key(tr) {
            // dyn Debug / dyn Display: one entry, a function printing the value to a stream
            let name = format!("fl_vt_{}_{}", tr, mangle(&concrete));
            if self.helper_done.insert(name.clone()) {
                let sp = Spec { debug: tr == "Debug", ..Default::default() };
                self.use_ty(&concrete);
                let body = self.display_code("(*__v)", &concrete, &sp, "__s")?;
                let f = format!("{}_f", name);
                let dropf = self.dyn_drop_fn(&concrete)?;
                self.helper_bodies.push(format!("#ifndef HV_{0}\n#define HV_{0}\nstatic void {1}(const void* __p, FILE* __s) {{ const {2}* __v = (const {2}*)__p; {3} }}\nstatic const void* {0}[] = {{ (const void*){1}, {4} }};\n#endif\n", name, f, cty(&concrete), body, dropf));
            }
            return Ok(name);
        }
        let name = format!("fl_vt_{}_{}", tr, mangle(&concrete));
        if self.helper_done.insert(name.clone()) {
            let sigs = self.sigs_of(tr).ok_or_else(|| format!("unknown trait {}", tr))?;
            let mut entries = Vec::new();
            for f in &sigs {
                let m = f.name.rsplit("::").next().unwrap();
                if crate::syntax::SIZED_SELF.lock().unwrap().contains(&f.name) {
                    // `where Self: Sized`: not callable on the object
                    entries.push("0".to_string());
                    continue;
                }
                let lookup = if tr == "Debug" && m == "fmt" { "fmt_dbg" } else { m };
                let found = self.resolve_method(&concrete, lookup).and_then(|r| r.ok_or_else(|| format!("{} does not implement {}::{}", show(&concrete), tr, m)));
                // `self: Box<Self>` methods live on Box<T>; the object's data pointer is that box
                let found = match found {
                    Err(e) => match self.resolve_method(&Ty::Boxed(Box::new(concrete.clone())), lookup) {
                        Ok(Some(x)) => Ok(x),
                        _ => Err(e),
                    },
                    ok => ok,
                };
                let (fname_, gargs) = match found {
                    Ok(x) => x,
                    Err(e) => {
                        self.helper_done.remove(&name);
                        return Err(e);
                    }
                };
                // the type implements the trait several times (impl Bar<i32> / impl Bar<bool>): this slot is the method
                // of the impl with the arguments of the specialisation it belongs to
                let origin = f.trait_name.clone().filter(|n| n.contains("__dyn")).unwrap_or_else(|| tr.to_string());
                let (fname_, gargs) = match (crate::syntax::dyn_args(&origin), self.g.overloads.get(&fname_).cloned()) {
                    (Some((base, sargs)), Some(list)) => {
                        let by_args = list.iter().find(|c| self.g.funcs.get(*c).map_or(false, |g| g.trait_name.as_deref() == Some(base.as_str()) && g.trait_args == sargs));
                        let by_sig = || list.iter().find(|c| self.g.funcs.get(*c).map_or(false, |g| g.trait_name.as_deref() == Some(base.as_str()) && g.params.len() == f.params.len() && g.params.iter().zip(&f.params).all(|(a, b)| a.1 == b.1)));
                        match by_args.or_else(by_sig).cloned() {
                            Some(c) if c != fname_ => {
                                let g = &self.g.funcs[&c];
                                let mut map: HashMap<String, Ty> = HashMap::new();
                                if let Some(st) = &g.self_ty {
                                    crate::ext::match_ty(st, &concrete, &mut map);
                                }
                                let ga: Vec<Ty> = g.generics.iter().map(|x| map.get(x).cloned().unwrap_or_else(|| self.new_var())).collect();
                                (c, ga)
                            }
                            _ => (fname_, gargs),
                        }
                    }
                    _ => (fname_, gargs),
                };
                // `dyn Getter<(i32,), (i32,)>` over `impl<X> Getter<X, X> for Identity`: the object's trait
                // arguments bind the impl's generics
                if let Some((base, sargs)) = crate::syntax::dyn_args(&origin) {
                    let mut map: HashMap<String, Ty> = HashMap::new();
                    for (itr, target, ig, itargs) in &self.g.trait_impls {
                        if *itr != base || itargs.len() != sargs.len() {
                            continue;
                        }
                        let fresh: HashMap<String, Ty> = ig.iter().map(|g| (g.clone(), self.new_var())).collect();
                        if !self.fits(&subst(target, &fresh), &concrete) {
                            continue;
                        }
                        crate::ext::match_ty(target, &concrete, &mut map);
                        for (p, a) in itargs.iter().zip(&sargs) {
                            crate::ext::match_ty(p, a, &mut map);
                        }
                        break;
                    }
                    if let Some(fd) = self.g.funcs.get(&fname_) {
                        for (gn, ga) in fd.generics.clone().iter().zip(&gargs) {
                            if let Some(t) = map.get(gn) {
                                let _ = self.unify(ga, t, "trait object arguments");
                            }
                        }
                    }
                }
                let cname = self.request(&fname_, &gargs);
                entries.push(format!("(const void*){}", cname));
            }
            // then the supertraits' vtables, so a trait object can be upcast
            for sup in self.supers_of(tr) {
                match self.vtable(&sup, &concrete) {
                    Ok(v) => entries.push(format!("(const void*){}", v)),
                    Err(_) => entries.push("0".into()),
                }
            }
            entries.push(self.dyn_drop_fn(&concrete)?);
            if entries.is_empty() {
                entries.push("0".into());
            }
            self.helper_bodies.push(format!("#ifndef HV_{0}\n#define HV_{0}\nstatic const void* {0}[] = {{ {1} }};\n#endif\n", name, entries.join(", ")));
        }
        Ok(format!("{}", name))
    }

    // a vtable's drop entry: the concrete type's drop glue behind a void*, or 0 when it has none
    pub fn dyn_drop_fn(&mut self, concrete: &Ty) -> R<String> {
        // followed by the concrete type's size and alignment (size_of_val / align_of_val on the object)
        let (sz, al) = match rust_layout(concrete, self.g) {
            Some((sz, al, _)) => (sz.to_string(), al.to_string()),
            None => (format!("sizeof({})", fty(concrete)), format!("_Alignof({})", fty(concrete))),
        };
        let layout = format!(", (const void*)(uintptr_t)({}), (const void*)(uintptr_t)({})", sz, al);
        if !needs_drop_glue(self.g, concrete, 0) {
            return Ok(format!("0{}", layout));
        }
        let name = format!("fl_dropv_{}", mangle(concrete));
        if self.helper_done.insert(name.clone()) {
            self.use_ty(concrete);
            let glue = self.drop_glue("(*__v)", concrete)?;
            self.helper_protos.push(format!("#ifndef HP_{0}\n#define HP_{0}\nstatic void {0}(void* __p);\n#endif\n", name));
            self.helper_bodies.push(format!("#ifndef HB_{0}\n#define HB_{0}\nstatic void {0}(void* __p) {{ {1}* __v = ({1}*)__p; {2} }}\n#endif\n", name, cty(concrete), glue));
        }
        Ok(format!("(const void*){}{}", name, layout))
    }

    pub fn dyn_call(&mut self, c: &str, tr: &str, m: &str, args: &[Expr]) -> R<(String, Ty)> {
        let sigs = self.sigs_of(tr).ok_or_else(|| format!("unknown trait {}", tr))?;
        let k = sigs.iter().position(|f| f.name.rsplit("::").next() == Some(m)).ok_or_else(|| format!("trait {} has no method {}", tr, m))?;
        // the method comes from several supertraits (CompareTo<i64> + CompareTo<u64>): the one the arguments fit
        let same: Vec<usize> = sigs.iter().enumerate().filter(|(_, f)| f.name.rsplit("::").next() == Some(m) && f.params.len() == args.len()).map(|(i, _)| i).collect();
        let k = if same.len() > 1 {
            let ats: Vec<Option<Ty>> = args.iter().map(|a| self.peek_ty(a)).collect();
            same.iter().copied().find(|&i| sigs[i].params.iter().zip(&ats).all(|((_, pt), at)| at.as_ref().map_or(true, |at| !matches!(self.resolve(at), Ty::Int(n) if n.starts_with('?')) && self.fits(&self.src_ty(pt), at))))
                .or_else(|| same.iter().copied().find(|&i| sigs[i].params.iter().zip(&ats).all(|((_, pt), at)| at.as_ref().map_or(true, |at| self.fits(&self.src_ty(pt), at)))))
                .unwrap_or(k)
        } else { k };
        let f = &sigs[k];
        if f.self_kind.is_none() {
            return Err(format!("{}::{} cannot be called on a trait object", tr, m));
        }
        // by-value self on a trait object only type-checks as `self: Box<Self>`: the data pointer is the box
        if f.params.len() != args.len() {
            return Err(format!("{} takes {} arguments, given {}", m, f.params.len(), args.len()));
        }
        let mut ptys = vec!["void*".to_string()];
        let mut acs = vec!["__d.d".to_string()];
        for ((_, pt), a) in f.params.iter().zip(args) {
            let pt = self.src_ty(pt);
            let (ac, _) = self.expr_coerce(a, &pt)?;
            ptys.push(cty(&pt));
            acs.push(ac);
        }
        let ret = self.src_ty(&f.ret);
        // a #[track_caller] impl behind a trait method declared without the attribute sees no caller
        let untrack = {
            let d = crate::syntax::TRACKED_DECLS.lock().unwrap();
            if d.contains("#any") && !d.contains(m) { "fl_caller_loc = 0; " } else { "" }
        };
        Ok((format!("({{ fl_dyn __d = {}; {}(({} (*)({}))__d.vt[{}])({}); }})", c, untrack, cty(&ret), ptys.join(", "), k, acs.join(", ")), ret))
    }

    // ---- operator overloading: a + b on user types calls Add::add (etc.)
    pub fn user_op(&mut self, op: &str, lc: &str, lt: &Ty, rc: &str, rt: &Ty) -> R<Option<(String, Ty)>> {
        let lt = self.resolve(lt);
        // a primitive on the left (`impl Mul<Foo> for f64`) only with a user type on the right
        if !matches!(lt, Ty::Named(_) | Ty::App(..)) && !matches!(self.resolve(rt), Ty::Named(_) | Ty::App(..)) {
            return Ok(None);
        }
        let m = match op {
            "+" => "add",
            "-" => "sub",
            "*" => "mul",
            "/" => "div",
            "%" => "rem",
            "neg" => "neg",
            "!" => "not",
            "&" => "bitand",
            "|" => "bitor",
            "^" => "bitxor",
            "<<" => "shl",
            ">>" => "shr",
            _ => return Ok(None),
        };
        let Some((name0, _)) = self.resolve_method(&lt, m)? else { return Ok(None) };
        let name = self.pick_overload(&name0, if op == "neg" || op == "!" { None } else { Some(rt) });
        let gargs = {
            let f = &self.g.funcs[&name];
            let mut map: std::collections::HashMap<String, Ty> = std::collections::HashMap::new();
            if let Some(st) = &f.self_ty {
                crate::ext::match_ty(st, &lt, &mut map);
            }
            f.generics.iter().map(|g| map.get(g).cloned().unwrap_or_else(|| self.new_var())).collect::<Vec<_>>()
        };
        let mut vals = Vec::new();
        if op != "neg" && op != "!" {
            // `impl Add<&Foo> for &Foo`: the operands were dereferenced for lookup; pass the right one by reference again
            let by_ref = matches!(self.g.funcs[&name].params.first().map(|p| &p.1), Some(Ty::Ref(..)));
            let rtr = self.resolve(rt);
            if by_ref && !matches!(rtr, Ty::Ref(..)) {
                self.use_ty(&rtr);
                vals.push((format!("(&(({}[1]){{ {} }})[0])", cty(&rtr), rc), Ty::Ref(Box::new(rtr), false)));
            } else {
                vals.push((rc.to_string(), rt.clone()));
            }
        }
        Ok(Some(self.call_with_codes(&name, gargs, (lc.to_string(), lt.clone(), false), vals)?))
    }

    // call a user method with arguments already evaluated (bound to temporaries the call can name)
    pub fn call_with_codes(&mut self, name: &str, gargs: Vec<Ty>, recv: (String, Ty, bool), args: Vec<(String, Ty)>) -> R<(String, Ty)> {
        self.scopes.push(vec![]);
        let mut pre = String::new();
        let mut rv = self.fresh("or");
        if recv.2 {
            // a place: the method works on it, not on a copy (index_mut, &mut self)
            pre.push_str(&format!("{}* {} = &({}); ", cty(&recv.1), rv, recv.0));
            rv = format!("(*{})", rv);
        } else {
            pre.push_str(&format!("{}; ", vdecl(&self.resolve(&recv.1), &rv, &recv.0)));
        }
        let mut names = Vec::new();
        for (code, t) in args {
            let cn = self.fresh("oa");
            pre.push_str(&format!("{}; ", vdecl(&self.resolve(&t), &cn, &code)));
            let nm = format!("__op{}", self.n);
            self.scopes.last_mut().unwrap().push((nm.clone(), t, cn));
            names.push(Expr::Var(nm));
        }
        let r = self.call_fn_pub(name, gargs, Some((rv, recv.1, true)), &names);
        self.scopes.pop();
        let (c, t) = r?;
        Ok((format!("({{ {}{}; }})", pre, c), t))
    }
}
