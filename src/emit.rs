// Type checking and C emission, one function at a time. Each function's C text depends only on its own body and
// the program's declarations (header + the prototypes it calls), which is what makes function-level caching sound.

use crate::syntax::*;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub struct Sig {
    pub self_kind: Option<SelfKind>,
    pub owner: Option<String>,
    pub params: Vec<Ty>,
    pub ret: Ty,
}

pub struct Globals {
    pub structs: HashMap<String, (Vec<(String, Ty)>, bool)>,
    pub enums: HashMap<String, Vec<(String, Vec<(String, Ty)>, bool)>>,
    pub sigs: HashMap<String, Sig>,
    pub consts: HashMap<String, Ty>,
}

type R<T> = Result<T, String>;

pub fn globals(p: &Program) -> R<Globals> {
    let mut structs = HashMap::new();
    for s in &p.structs {
        if structs.insert(s.name.clone(), (s.fields.clone(), s.tuple)).is_some() {
            return Err(format!("struct {} defined twice", s.name));
        }
    }
    let mut enums = HashMap::new();
    for e in &p.enums {
        if structs.contains_key(&e.name) || enums.insert(e.name.clone(), e.variants.clone()).is_some() {
            return Err(format!("type {} defined twice", e.name));
        }
    }
    let mut sigs = HashMap::new();
    for f in &p.funcs {
        let sig = Sig { self_kind: f.self_kind, owner: f.owner.clone(), params: f.params.iter().map(|p| p.1.clone()).collect(), ret: f.ret.clone() };
        if sigs.insert(f.name.clone(), sig).is_some() {
            return Err(format!("function {} defined twice", f.name));
        }
    }
    match sigs.get("main") {
        None => return Err("no fn main".into()),
        Some(s) if s.ret != Ty::Unit => return Err("fn main must return ()".into()),
        _ => {}
    }
    let consts = p.consts.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect();
    Ok(Globals { structs, enums, sigs, consts })
}

fn ity(n: &str) -> &'static str {
    match n {
        "i8" => "int8_t",
        "i16" => "int16_t",
        "i32" => "int32_t",
        "i64" | "isize" => "int64_t",
        "u8" => "uint8_t",
        "u16" => "uint16_t",
        "u32" => "uint32_t",
        _ => "uint64_t",
    }
}

// a C-identifier-safe name for a type; for integers it is the C type, so settling a literal's type later
// (a string replace of its placeholder) renames composite types consistently
fn mangle(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => format!("__FLEX{}__", &n[1..]),
        Ty::Int(n) => ity(n).into(),
        Ty::Float(n) => n.to_string(),
        Ty::Bool => "b".into(),
        Ty::Char => "c".into(),
        Ty::Str => "s".into(),
        Ty::Unit | Ty::Never => "u".into(),
        Ty::Named(n) => format!("N{}", n),
        Ty::Ref(t, _) => format!("r{}", mangle(t)),
        Ty::Tuple(ts) => format!("t{}_{}_e", ts.len(), ts.iter().map(mangle).collect::<Vec<_>>().join("_")),
        Ty::Array(t, n) => format!("a{}_{}", n, mangle(t)),
        Ty::Opt(t) => format!("o_{}", mangle(t)),
        Ty::Res(a, b) => format!("R_{}_{}_e", mangle(a), mangle(b)),
    }
}

pub fn cty(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => format!("__FLEX{}__", &n[1..]),
        Ty::Int(n) => ity(n).into(),
        Ty::Float(n) => if *n == "f32" { "float" } else { "double" }.into(),
        Ty::Bool => "bool".into(),
        Ty::Char => "uint32_t".into(),
        Ty::Str => "const char*".into(),
        Ty::Unit | Ty::Never => "void".into(),
        Ty::Named(n) => format!("S_{}", n),
        Ty::Ref(t, _) => format!("{}*", cty(t)),
        Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..) => format!("T_{}", mangle(t)),
    }
}

// the C type of a value stored inside a composite (unit becomes a byte)
fn fty(t: &Ty) -> String {
    if matches!(t, Ty::Unit | Ty::Never) {
        "char".into()
    } else {
        cty(t)
    }
}

pub fn fname(n: &str) -> String {
    format!("f_{}", n.replace("::", "__"))
}

fn signed(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('i') || n.starts_with('?'))
}

fn int_bits(t: &Ty) -> u32 {
    match t {
        Ty::Int(n) => match *n {
            "i8" | "u8" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" | "isize" | "usize" => 64,
            _ => 32,
        },
        _ => 64,
    }
}

// C definitions for composite types (tuples, arrays, Option, Result), dependencies first, guarded so a chunk can
// carry the same definition several times
fn composite_defs(t: &Ty, out: &mut Vec<String>, seen: &mut HashSet<String>) {
    match t {
        Ty::Ref(i, _) => composite_defs(i, out, seen),
        Ty::Tuple(ts) => ts.iter().for_each(|x| composite_defs(x, out, seen)),
        Ty::Array(i, _) | Ty::Opt(i) => composite_defs(i, out, seen),
        Ty::Res(a, b) => {
            composite_defs(a, out, seen);
            composite_defs(b, out, seen);
        }
        _ => return,
    }
    if matches!(t, Ty::Ref(..)) {
        return;
    }
    let name = cty(t);
    if !seen.insert(name.clone()) {
        return;
    }
    let body = match t {
        Ty::Tuple(ts) => ts.iter().enumerate().map(|(i, x)| format!("{} m_{};", fty(x), i)).collect::<Vec<_>>().join(" "),
        Ty::Array(i, n) => format!("{} a[{}];", fty(i), (*n).max(1)),
        Ty::Opt(i) => format!("uint8_t tag; {} val;", fty(i)),
        Ty::Res(a, b) => format!("uint8_t tag; union {{ {} ok; {} err; }} u;", fty(a), fty(b)),
        _ => unreachable!(),
    };
    out.push(format!("#ifndef D_{0}\n#define D_{0}\ntypedef struct {0} {{ {1} }} {0};\n#endif\n", name, body));
}

const RUNTIME: &str = r#"#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
__attribute__((noreturn, cold)) static void fl_panic(const char* m) { fflush(stdout); fprintf(stderr, "thread 'main' panicked:\n%s\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n", m); exit(101); }
static inline uint64_t fl_idx(uint64_t i, uint64_t n) { if (i >= n) { char b[112]; snprintf(b, sizeof b, "index out of bounds: the len is %llu but the index is %llu", (unsigned long long)n, (unsigned long long)i); fl_panic(b); } return i; }
static void fl_f64(char* b, size_t n, double v, int dbg) {
  if (isnan(v)) { snprintf(b, n, "NaN"); return; }
  if (isinf(v)) { snprintf(b, n, v < 0 ? "-inf" : "inf"); return; }
  if (v == floor(v) && fabs(v) < 1e17) { snprintf(b, n, dbg ? "%.0f.0" : "%.0f", v); if (v == 0 && signbit(v)) snprintf(b, n, dbg ? "-0.0" : "-0"); return; }
  for (int p = 1; p <= 17; p++) { snprintf(b, n, "%.*g", p, v); if (strtod(b, 0) == v) break; }
  if (strchr(b, 'e')) { snprintf(b, n, "%.20f", v); char* e = b + strlen(b) - 1; while (*e == '0') *e-- = 0; if (*e == '.') *e = 0; }
}
static int fl_utf8(char* b, uint32_t c) {
  if (c < 0x80) { b[0] = c; b[1] = 0; return 1; }
  if (c < 0x800) { b[0] = 0xC0 | (c >> 6); b[1] = 0x80 | (c & 63); b[2] = 0; return 2; }
  if (c < 0x10000) { b[0] = 0xE0 | (c >> 12); b[1] = 0x80 | ((c >> 6) & 63); b[2] = 0x80 | (c & 63); b[3] = 0; return 3; }
  b[0] = 0xF0 | (c >> 18); b[1] = 0x80 | ((c >> 12) & 63); b[2] = 0x80 | ((c >> 6) & 63); b[3] = 0x80 | (c & 63); b[4] = 0; return 4;
}
static uint32_t fl_utf8_next(const char** p) {
  const unsigned char* s = (const unsigned char*)*p; uint32_t c = s[0]; int n = 1;
  if (c >= 0xF0) { c = ((c & 7) << 18) | ((s[1] & 63) << 12) | ((s[2] & 63) << 6) | (s[3] & 63); n = 4; }
  else if (c >= 0xE0) { c = ((c & 15) << 12) | ((s[1] & 63) << 6) | (s[2] & 63); n = 3; }
  else if (c >= 0xC0) { c = ((c & 31) << 6) | (s[1] & 63); n = 2; }
  *p += n; return c;
}
static size_t fl_chars(const char* s) { size_t n = 0; for (; *s; s++) if ((*s & 0xC0) != 0x80) n++; return n; }
static void fl_out(FILE* f, const char* s, int width, char align, char fill, int numeric) {
  int len = (int)fl_chars(s); int pad = width > len ? width - len : 0;
  if (fill == '0' && numeric) { if (*s == '-' || *s == '+') { fputc(*s, f); s++; } for (int i = 0; i < pad; i++) fputc('0', f); fputs(s, f); return; }
  int left = 0, right = 0;
  if (align == '<' || (align == 0 && !numeric)) right = pad; else if (align == '^') { left = pad / 2; right = pad - left; } else left = pad;
  for (int i = 0; i < left; i++) fputc(fill ? fill : ' ', f); fputs(s, f); for (int i = 0; i < right; i++) fputc(fill ? fill : ' ', f);
}
static void fl_dbg_str(FILE* f, const char* s) { fputc('"', f); for (; *s; s++) { if (*s == '"' || *s == '\\') { fputc('\\', f); fputc(*s, f); } else if (*s == '\n') fputs("\\n", f); else if (*s == '\t') fputs("\\t", f); else fputc(*s, f); } fputc('"', f); }
static void fl_dbg_char(FILE* f, uint32_t c) { char b[8]; fputc('\'', f); if (c == '\'') fputs("\\'", f); else if (c == '\n') fputs("\\n", f); else if (c == '\\') fputs("\\\\", f); else { fl_utf8(b, c); fputs(b, f); } fputc('\'', f); }
#define FL_SAT(T, LO, HI, v) ({ double __v = (v); __v != __v ? (T)0 : __v <= (double)(LO) ? (T)(LO) : __v >= (double)(HI) ? (T)(HI) : (T)__v; })
"#;

pub fn header(p: &Program, g: &Globals) -> R<String> {
    let mut h = String::from(RUNTIME);
    for s in &p.structs {
        h.push_str(&format!("struct S_{};\n", s.name));
    }
    for e in &p.enums {
        h.push_str(&format!("struct S_{};\n", e.name));
    }
    // struct and enum definitions in dependency order (a type holding another by value needs it first)
    let mut done: HashSet<String> = HashSet::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut out = String::new();
    fn named_in(t: &Ty, v: &mut Vec<String>) {
        match t {
            Ty::Named(n) => v.push(n.clone()),
            Ty::Tuple(ts) => ts.iter().for_each(|x| named_in(x, v)),
            Ty::Array(i, _) | Ty::Opt(i) => named_in(i, v),
            Ty::Res(a, b) => {
                named_in(a, v);
                named_in(b, v);
            }
            _ => {} // through a reference no definition is needed
        }
    }
    fn visit(n: &str, g: &Globals, done: &mut HashSet<String>, seen: &mut HashSet<String>, stack: &mut Vec<String>, out: &mut String) -> R<()> {
        if done.contains(n) {
            return Ok(());
        }
        if stack.iter().any(|s| s == n) {
            return Err(format!("type {} contains itself (recursive types need Box, which is not supported yet)", n));
        }
        stack.push(n.into());
        let fields: Vec<Ty> = if let Some((f, _)) = g.structs.get(n) {
            f.iter().map(|x| x.1.clone()).collect()
        } else if let Some(vs) = g.enums.get(n) {
            vs.iter().flat_map(|v| v.1.iter().map(|x| x.1.clone())).collect()
        } else {
            return Err(format!("unknown type {}", n));
        };
        for t in &fields {
            let mut deps = Vec::new();
            named_in(t, &mut deps);
            for d in deps {
                visit(&d, g, done, seen, stack, out)?;
            }
            let mut defs = Vec::new();
            composite_defs(t, &mut defs, seen);
            out.push_str(&defs.concat());
        }
        stack.pop();
        if let Some((f, _)) = g.structs.get(n) {
            out.push_str(&format!("typedef struct S_{} {{", n));
            if f.is_empty() {
                out.push_str(" char _unit;");
            }
            for (fname, t) in f {
                out.push_str(&format!(" {} m_{};", fty(t), fname));
            }
            out.push_str(&format!(" }} S_{};\n", n));
        } else {
            let vs = &g.enums[n];
            out.push_str(&format!("typedef struct S_{} {{ uint32_t tag; union {{", n));
            for (vn, fs, _) in vs {
                out.push_str(" struct {");
                if fs.is_empty() {
                    out.push_str(" char _e;");
                }
                for (f, t) in fs {
                    out.push_str(&format!(" {} m_{};", fty(t), f));
                }
                out.push_str(&format!(" }} v_{};", vn));
            }
            out.push_str(&format!(" }} u; }} S_{};\n", n));
        }
        done.insert(n.into());
        Ok(())
    }
    for s in &p.structs {
        visit(&s.name, g, &mut done, &mut seen, &mut Vec::new(), &mut out)?;
    }
    for e in &p.enums {
        visit(&e.name, g, &mut done, &mut seen, &mut Vec::new(), &mut out)?;
    }
    // composites in signatures and consts
    let mut defs = Vec::new();
    for f in &p.funcs {
        for t in f.params.iter().map(|x| &x.1).chain(std::iter::once(&f.ret)) {
            let mut deps = Vec::new();
            named_in(t, &mut deps);
            for d in deps {
                if !g.structs.contains_key(&d) && !g.enums.contains_key(&d) {
                    return Err(format!("unknown type {} in fn {}", d, f.name));
                }
            }
            composite_defs(t, &mut defs, &mut seen);
        }
    }
    for (_, t, _) in &p.consts {
        composite_defs(t, &mut defs, &mut seen);
    }
    h.push_str(&out);
    h.push_str(&defs.concat());
    // consts as macros (C `static const` values are not constant expressions)
    for (n, t, e) in &p.consts {
        let mut x = Fx::new(g, Ty::Unit);
        let (c, ct) = x.expr(e, Some(t)).map_err(|m| format!("in const {}: {}", n, m))?;
        x.unify(t, &ct, &format!("const {}", n))?;
        let c = x.settle(c);
        h.push_str(&format!("#define c_{} ({})\n", n, c));
    }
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
    let nr = if f.ret == Ty::Never { "__attribute__((noreturn)) " } else { "" };
    format!("{}{} {}({})", nr, cty(&f.ret), fname(&f.name), ps.join(", "))
}

pub struct Fx<'a> {
    g: &'a Globals,
    scopes: Vec<Vec<(String, Ty, String)>>,
    n: usize,
    ret: Ty,
    flex: RefCell<HashMap<String, Ty>>,
    flex_n: RefCell<usize>,
    used: Vec<Ty>, // composite types this function mentions
}

fn is_flex(t: &Ty) -> bool {
    matches!(t, Ty::Int(n) if n.starts_with('?'))
}

pub fn emit_fn(f: &Func, g: &Globals) -> R<String> {
    let mut x = Fx::new(g, f.ret.clone());
    let mut body = String::new();
    if let Some(t) = self_ty(f) {
        x.scopes[0].push(("self".into(), t, "v_self".into()));
    }
    for (i, (p, t)) in f.params.iter().enumerate() {
        let (_, binds) = x.pat_test(p, &format!("a{}", i), t, false, true)?;
        for (n, bt, code) in binds {
            let c = x.fresh(&n);
            body.push_str(&format!("  {} {} = {};\n", cty(&bt), c, code));
            x.scopes[0].push((n, bt, c));
        }
    }
    for s in &f.body.stmts {
        body.push_str(&format!("  {}\n", x.stmt(s)?));
    }
    if let Some(t) = &f.body.tail {
        let (c, ty) = x.expr(t, Some(&f.ret.clone()))?;
        if f.ret != Ty::Unit && f.ret != Ty::Never && ty != Ty::Never && ty != Ty::Unit {
            x.unify(&f.ret, &ty, "return value")?;
            body.push_str(&format!("  return {};\n", c));
        } else {
            if f.ret != Ty::Unit && ty == Ty::Unit && f.ret != Ty::Never {
                return Err(format!("type mismatch in return value: expected {:?}, found ()", f.ret));
            }
            body.push_str(&format!("  {};\n", c));
        }
    } else if f.ret != Ty::Unit && f.ret != Ty::Never && !diverges_block(&f.body) {
        return Err(format!("missing return value of type {:?}", f.ret));
    }
    let mut defs = Vec::new();
    let mut seen = HashSet::new();
    let used = std::mem::take(&mut x.used);
    for t in &used {
        let t = x.deep(t);
        composite_defs(&t, &mut defs, &mut seen);
    }
    let text = format!("{}{} {{\n{}}}\n", defs.concat(), proto(f), body);
    Ok(x.settle(text))
}

fn diverges_block(b: &Block) -> bool {
    b.stmts.iter().any(|s| matches!(s, Stmt::Expr(Expr::Return(_)) | Stmt::Expr(Expr::Macro(..)) | Stmt::Expr(Expr::Loop(_))))
}

fn is_lvalue(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Deref(_) | Expr::Index(..) => true,
        Expr::Field(b, _) => is_lvalue(b) || matches!(**b, Expr::MCall(..) | Expr::Call(..)) && false,
        _ => false,
    }
}

fn breaks(b: &Block) -> bool {
    fn e(x: &Expr) -> bool {
        match x {
            Expr::Break => true,
            Expr::While(..) | Expr::Loop(_) | Expr::For(..) | Expr::WhileLet(..) => false,
            Expr::If(c, t, el) => e(c) || breaks(t) || el.as_deref().map_or(false, e),
            Expr::IfLet(_, c, t, el) => e(c) || breaks(t) || el.as_deref().map_or(false, e),
            Expr::Match(s, arms) => e(s) || arms.iter().any(|a| e(&a.2)),
            Expr::Block(b) => breaks(b),
            Expr::Bin(_, a, b2) | Expr::Assign(_, a, b2) => e(a) || e(b2),
            _ => false,
        }
    }
    b.stmts.iter().any(|s| match s {
        Stmt::Let(_, _, Some(x)) | Stmt::Expr(x) => e(x),
        _ => false,
    }) || b.tail.as_deref().map_or(false, e)
}

fn esc_c(s: &str) -> String {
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
    o
}

struct Spec {
    debug: bool,
    fill: char,
    align: char, // 0 = default
    zero: bool,
    width: Option<usize>,
    prec: Option<usize>,
    plus: bool,
}

fn parse_spec(s: &str) -> R<Spec> {
    let mut sp = Spec { debug: false, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false };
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
    if i < c.len() && c[i] == '0' {
        sp.zero = true;
        i += 1;
    }
    let st = i;
    while i < c.len() && c[i].is_ascii_digit() {
        i += 1;
    }
    if i > st {
        sp.width = Some(c[st..i].iter().collect::<String>().parse().unwrap());
    }
    if i < c.len() && c[i] == '.' {
        i += 1;
        let st = i;
        while i < c.len() && c[i].is_ascii_digit() {
            i += 1;
        }
        sp.prec = Some(c[st..i].iter().collect::<String>().parse().map_err(|_| "bad precision in format string")?);
    }
    if i < c.len() && c[i] == '?' {
        sp.debug = true;
        i += 1;
    }
    if i < c.len() && c[i] == '#' {
        return Err("{:#?} pretty printing is not supported yet".into());
    }
    if i != c.len() {
        return Err(format!("format spec `{}` is not supported yet", s));
    }
    Ok(sp)
}

impl<'a> Fx<'a> {
    pub fn new(g: &'a Globals, ret: Ty) -> Self {
        Fx { g, scopes: vec![vec![]], n: 0, ret, flex: Default::default(), flex_n: RefCell::new(0), used: vec![] }
    }

    fn fresh(&mut self, n: &str) -> String {
        self.n += 1;
        format!("v_{}_{}", n, self.n)
    }

    fn use_ty(&mut self, t: &Ty) {
        if matches!(t, Ty::Tuple(_) | Ty::Array(..) | Ty::Opt(_) | Ty::Res(..)) {
            self.used.push(t.clone());
        }
        if let Ty::Ref(i, _) = t {
            self.use_ty(&i.clone());
        }
    }

    // replace literal-type placeholders with what they resolved to (or i32, like rustc)
    pub fn settle(&self, text: String) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(p) = rest.find("__FLEX") {
            out.push_str(&rest[..p]);
            let after = &rest[p + 6..];
            let end = after.find("__").unwrap();
            let id: &'static str = Box::leak(format!("?{}", &after[..end]).into_boxed_str());
            let t = self.resolve(&Ty::Int(id));
            out.push_str(&cty(&if is_flex(&t) { Ty::Int("i32") } else { t }));
            rest = &after[end + 2..];
        }
        out.push_str(rest);
        out
    }

    fn lookup(&self, n: &str) -> Option<(Ty, String)> {
        for s in self.scopes.iter().rev() {
            for (k, t, c) in s.iter().rev() {
                if k == n {
                    return Some((t.clone(), c.clone()));
                }
            }
        }
        None
    }

    fn resolve(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        loop {
            match &t {
                Ty::Int(n) if n.starts_with('?') => match self.flex.borrow().get(*n) {
                    Some(u) => t = u.clone(),
                    None => return t,
                },
                _ => return t,
            }
        }
    }

    // resolve placeholders everywhere inside a type; unresolved literals become i32
    fn deep(&self, t: &Ty) -> Ty {
        match self.resolve(t) {
            Ty::Int(n) if n.starts_with('?') => Ty::Int("i32"),
            Ty::Ref(i, m) => Ty::Ref(Box::new(self.deep(&i)), m),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|x| self.deep(x)).collect()),
            Ty::Array(i, n) => Ty::Array(Box::new(self.deep(&i)), n),
            Ty::Opt(i) => Ty::Opt(Box::new(self.deep(&i))),
            Ty::Res(a, b) => Ty::Res(Box::new(self.deep(&a)), Box::new(self.deep(&b))),
            t => t,
        }
    }

    fn new_flex(&self) -> Ty {
        let mut n = self.flex_n.borrow_mut();
        *n += 1;
        Ty::Int(Box::leak(format!("?{}", *n).into_boxed_str()))
    }

    pub fn unify(&self, want: &Ty, got: &Ty, what: &str) -> R<()> {
        let (want, got) = (self.resolve(want), self.resolve(got));
        if want == got || got == Ty::Never || want == Ty::Never {
            return Ok(());
        }
        match (&want, &got) {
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
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b) {
                    self.unify(x, y, what)?;
                }
                Ok(())
            }
            (Ty::Array(a, n), Ty::Array(b, m)) if n == m => self.unify(a, b, what),
            (Ty::Opt(a), Ty::Opt(b)) => self.unify(a, b, what),
            (Ty::Res(a, b), Ty::Res(c, d)) => {
                self.unify(a, c, what)?;
                self.unify(b, d, what)
            }
            _ => Err(format!("type mismatch in {}: expected {}, found {}", what, show(&self.deep(&want)), show(&self.deep(&got)))),
        }
    }

    fn stmt(&mut self, s: &Stmt) -> R<String> {
        match s {
            Stmt::Let(p, t, init) => {
                let Some(e) = init else {
                    // `let x: T;` assigned later
                    let (Pat::Bind(n), Some(t)) = (p, t) else {
                        return Err("`let` without a value needs a plain name and a type".into());
                    };
                    self.use_ty(t);
                    let cn = self.fresh(n);
                    self.scopes.last_mut().unwrap().push((n.clone(), t.clone(), cn.clone()));
                    return Ok(format!("{} {};", cty(t), cn));
                };
                let (c, ty) = self.expr(e, t.as_ref())?;
                let ty = match t {
                    Some(t) => {
                        self.unify(t, &ty, "let")?;
                        t.clone()
                    }
                    None => ty,
                };
                if ty == Ty::Unit || ty == Ty::Never {
                    if let Pat::Bind(n) = p {
                        self.scopes.last_mut().unwrap().push((n.clone(), Ty::Unit, "0".into()));
                    }
                    return Ok(format!("{};", c));
                }
                self.use_ty(&ty);
                if let Pat::Bind(n) = p {
                    let cn = self.fresh(n);
                    let line = format!("{} {} = {};", cty(&ty), cn, c);
                    self.scopes.last_mut().unwrap().push((n.clone(), ty, cn));
                    return Ok(line);
                }
                let tmp = self.fresh("let");
                let mut line = format!("{} {} = {};", cty(&ty), tmp, c);
                let (_, binds) = self.pat_test(p, &tmp, &ty, false, true)?;
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    line.push_str(&format!(" {} {} = {};", cty(&bt), cn, code));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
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
            if let Stmt::Expr(Expr::Macro(m, _)) = st {
                if matches!(m.as_str(), "panic" | "unreachable" | "todo" | "unimplemented") {
                    diverges = true;
                }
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

    fn int_lit(&self, s: &str, expect: Option<&Ty>) -> R<(String, Ty)> {
        const SUF: &[&str] = &["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize"];
        let hex = s.starts_with("0x") || s.starts_with("0b") || s.starts_with("0o");
        let suf = SUF.iter().find(|x| s.ends_with(**x) && !(hex && s.starts_with("0x") && x.len() <= 3 && false));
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
        Ok((format!("(({}){}ULL)", cty(&ty), v), ty))
    }

    fn expr(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        let r = self.expr_inner(e, expect)?;
        self.use_ty(&r.1.clone());
        Ok(r)
    }

    fn expr_inner(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        Ok(match e {
            Expr::Int(s) => self.int_lit(s, expect)?,
            Expr::Float(s) => {
                let f32_ = s.ends_with("f32") || matches!(expect, Some(Ty::Float("f32")));
                let d = s.trim_end_matches("f64").trim_end_matches("f32");
                let d = if d.contains('.') || d.contains('e') || d.contains('E') { d.to_string() } else { format!("{}.0", d) };
                if f32_ {
                    (format!("{}f", d), Ty::Float("f32"))
                } else {
                    (d, Ty::Float("f64"))
                }
            }
            Expr::Bool(b) => ((if *b { "true" } else { "false" }).into(), Ty::Bool),
            Expr::Char(c) => (format!("((uint32_t){})", c), Ty::Char),
            Expr::Str(s) => (format!("\"{}\"", esc_c(s)), Ty::Str),
            Expr::Var(n) => self.var(n, expect)?,
            Expr::Bin(op, l, r) => self.binop(op, l, r, expect)?,
            Expr::Un(op, x) => {
                let (c, t) = self.expr(x, expect)?;
                let t = self.resolve(&t);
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
                    _ => return Err(format!("bad operand for unary {}: {}", op, show(&t))),
                }
            }
            Expr::Call(name, args) => self.call(name, args, expect)?,
            Expr::MCall(recv, m, args) => self.method(recv, m, args, expect)?,
            Expr::Field(x, f) => {
                let (mut c, t) = self.expr(x, None)?;
                let mut t = self.resolve(&t);
                while let Ty::Ref(i, _) = t {
                    c = format!("(*{})", c);
                    t = *i;
                }
                let ft = match &t {
                    Ty::Named(sn) => {
                        let (fs, _) = self.g.structs.get(sn).ok_or_else(|| format!("no field {} on {}", f, sn))?;
                        fs.iter().find(|(n, _)| n == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, sn))?
                    }
                    Ty::Tuple(ts) => {
                        let k: usize = f.parse().map_err(|_| format!("no field {} on a tuple", f))?;
                        ts.get(k).cloned().ok_or_else(|| format!("tuple has no field {}", k))?
                    }
                    _ => return Err(format!("no field {} on {}", f, show(&t))),
                };
                (format!("{}.m_{}", c, f), ft)
            }
            Expr::Index(a, i) => {
                let (mut c, t) = self.expr(a, None)?;
                let mut t = self.resolve(&t);
                while let Ty::Ref(inner, _) = t {
                    c = format!("(*{})", c);
                    t = *inner;
                }
                let Ty::Array(el, n) = t else {
                    if let Ty::Str = t {
                        return Err("strings cannot be indexed (use .as_bytes() or .chars())".into());
                    }
                    return Err(format!("cannot index into {}", show(&t)));
                };
                if let Expr::Range(..) = **i {
                    return Err("slicing is not supported yet".into());
                }
                let (ic, it) = self.expr(i, Some(&Ty::Int("usize")))?;
                self.unify(&Ty::Int("usize"), &it, "array index")?;
                if !is_lvalue(a) {
                    // indexing a temporary: bind it first
                    let tmp = self.fresh("arr");
                    let at = Ty::Array(el.clone(), n);
                    return Ok((format!("({{ {} {} = {}; {}.a[fl_idx({}, {})]; }})", cty(&at), tmp, c, tmp, ic, n), *el));
                }
                (format!("{}.a[fl_idx({}, {})]", c, ic, n), *el)
            }
            Expr::StructLit(n, fs) => self.struct_lit(n, fs)?,
            Expr::Tuple(xs) => {
                let hints: Vec<Option<Ty>> = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Tuple(ts)) if ts.len() == xs.len() => ts.into_iter().map(Some).collect(),
                    _ => vec![None; xs.len()],
                };
                let mut parts = Vec::new();
                let mut tys = Vec::new();
                for (k, (x, h)) in xs.iter().zip(hints).enumerate() {
                    let (c, t) = self.expr(x, h.as_ref())?;
                    parts.push(format!(".m_{} = {}", k, if matches!(t, Ty::Unit) { "0".to_string() } else { c }));
                    tys.push(t);
                }
                let t = Ty::Tuple(tys);
                self.use_ty(&t);
                (format!("(({}){{ {} }})", cty(&t), parts.join(", ")), t)
            }
            Expr::Array(xs) => {
                let hint = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Array(el, _)) => Some(*el),
                    _ => None,
                };
                if xs.is_empty() {
                    let el = hint.ok_or("cannot infer the element type of an empty array")?;
                    let t = Ty::Array(Box::new(el), 0);
                    self.use_ty(&t);
                    return Ok((format!("(({}){{ 0 }})", cty(&t)), t));
                }
                let (c0, t0) = self.expr(&xs[0], hint.as_ref())?;
                let mut parts = vec![c0];
                for x in &xs[1..] {
                    let (c, t) = self.expr(x, Some(&t0))?;
                    self.unify(&t0, &t, "array element")?;
                    parts.push(c);
                }
                let t = Ty::Array(Box::new(t0), xs.len());
                self.use_ty(&t);
                (format!("(({}){{ .a = {{ {} }} }})", cty(&t), parts.join(", ")), t)
            }
            Expr::Repeat(x, n) => {
                let hint = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Array(el, _)) => Some(*el),
                    _ => None,
                };
                let (c, t0) = self.expr(x, hint.as_ref())?;
                let t = Ty::Array(Box::new(t0.clone()), *n);
                self.use_ty(&t);
                let v = self.fresh("rep");
                let k = self.fresh("k");
                (format!("({{ {0} {1}; {2} {3}__x = {4}; for (uint64_t {5} = 0; {5} < {6}; {5}++) {1}.a[{5}] = {3}__x; {1}; }})", cty(&t), v, fty(&t0), v, c, k, n), t)
            }
            Expr::Range(..) => return Err("ranges can only be used in `for` loops and patterns for now".into()),
            Expr::Assign(op, l, r) => {
                if !is_lvalue(l) {
                    if let Expr::Field(..) = **l {
                    } else {
                        return Err("can only assign to a variable, field, index or *reference".into());
                    }
                }
                let (lc, lt) = self.expr(l, None)?;
                let (rc, rt) = self.expr(r, Some(&lt))?;
                if *op == "=" {
                    self.unify(&lt, &rt, "assignment")?;
                    (format!("({} = {})", lc, rc), Ty::Unit)
                } else {
                    let bop: &'static str = Box::leak(op[..op.len() - 1].to_string().into_boxed_str());
                    let code = self.arith(bop, &lc, &lt, &rc, &rt)?;
                    (format!("({} = {})", lc, code), Ty::Unit)
                }
            }
            Expr::If(c, t, el) => {
                let (cc, ct) = self.expr(c, Some(&Ty::Bool))?;
                self.unify(&Ty::Bool, &ct, "if condition")?;
                self.if_tail(cc, t, el.as_deref(), expect)?
            }
            Expr::IfLet(p, scrut, t, el) => {
                let (sc, st) = self.expr(scrut, None)?;
                let tmp = self.fresh("iflet");
                self.scopes.push(vec![]);
                let (conds, binds) = self.pat_test(p, &tmp, &st, false, false)?;
                let mut pre = String::new();
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    pre.push_str(&format!("{} {} = {}; ", cty(&bt), cn, code));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                let (tc, tt) = self.block(t, expect)?;
                self.scopes.pop();
                let (ec, et) = match el {
                    Some(x) => {
                        let hint = if tt == Ty::Never { expect.cloned() } else { Some(tt.clone()) };
                        self.expr(x, hint.as_ref())?
                    }
                    None => ("({ })".into(), Ty::Unit),
                };
                let ty = self.join(&tt, &et, "if let branches")?;
                let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
                if matches!(ty, Ty::Unit | Ty::Never) {
                    (format!("({{ {} {} = {}; if ({}) {{ {}{}; }} else {{ {}; }} }})", cty(&st), tmp, sc, cond, pre, tc, ec), ty)
                } else {
                    let v = self.fresh("r");
                    let set = |c: &str, t: &Ty| if *t == Ty::Never { format!("{};", c) } else { format!("{} = {};", v, c) };
                    (format!("({{ {} {} = {}; {} {}; if ({}) {{ {}{} }} else {{ {} }} {}; }})", cty(&st), tmp, sc, cty(&ty), v, cond, pre, set(&tc, &tt), set(&ec, &et), v), ty)
                }
            }
            Expr::While(c, b) => {
                let (cc, ct) = self.expr(c, Some(&Ty::Bool))?;
                self.unify(&Ty::Bool, &ct, "while condition")?;
                let (bc, _) = self.block(b, None)?;
                (format!("({{ while ({}) {{ {}; }} }})", cc, bc), Ty::Unit)
            }
            Expr::WhileLet(p, scrut, b) => {
                let tmp = self.fresh("wl");
                let (sc, st) = self.expr(scrut, None)?;
                self.scopes.push(vec![]);
                let (conds, binds) = self.pat_test(p, &tmp, &st, false, false)?;
                let mut pre = String::new();
                for (n, bt, code) in binds {
                    let cn = self.fresh(&n);
                    pre.push_str(&format!("{} {} = {}; ", cty(&bt), cn, code));
                    self.scopes.last_mut().unwrap().push((n, bt, cn));
                }
                let (bc, _) = self.block(b, None)?;
                self.scopes.pop();
                let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
                (format!("({{ for (;;) {{ {} {} = {}; if (!({})) break; {}{}; }} }})", cty(&st), tmp, sc, cond, pre, bc), Ty::Unit)
            }
            Expr::For(p, it, b) => self.for_loop(p, it, b)?,
            Expr::Loop(b) => {
                let (bc, _) = self.block(b, None)?;
                (format!("({{ for (;;) {{ {}; }} }})", bc), if breaks(b) { Ty::Unit } else { Ty::Never })
            }
            Expr::Match(scrut, arms) => self.match_expr(scrut, arms, expect)?,
            Expr::Block(b) => self.block(b, expect)?,
            Expr::Break => ("({ break; })".into(), Ty::Never),
            Expr::Continue => ("({ continue; })".into(), Ty::Never),
            Expr::Return(x) => {
                let ret = self.ret.clone();
                match x {
                    Some(x) => {
                        let (c, t) = self.expr(x, Some(&ret))?;
                        self.unify(&ret, &t, "return")?;
                        if ret == Ty::Unit {
                            (format!("({{ {}; return; }})", c), Ty::Never)
                        } else {
                            (format!("({{ return {}; }})", c), Ty::Never)
                        }
                    }
                    None => {
                        if ret != Ty::Unit {
                            return Err(format!("`return;` in a function returning {}", show(&ret)));
                        }
                        ("({ return; })".into(), Ty::Never)
                    }
                }
            }
            Expr::Try(x) => {
                let (c, t) = self.expr(x, None)?;
                let t = self.resolve(&t);
                let ret = self.ret.clone();
                let tmp = self.fresh("try");
                match (&t, &ret) {
                    (Ty::Opt(i), Ty::Opt(_)) => (format!("({{ {} {} = {}; if (!{}.tag) return (({}){{ .tag = 0 }}); {}.val; }})", cty(&t), tmp, c, tmp, cty(&ret), tmp), (**i).clone()),
                    (Ty::Res(ok, err), Ty::Res(_, rerr)) => {
                        self.unify(rerr, err, "the error type of `?` (From conversions are not supported yet)")?;
                        (format!("({{ {} {} = {}; if ({}.tag) return (({}){{ .tag = 1, .u.err = {}.u.err }}); {}.u.ok; }})", cty(&t), tmp, c, tmp, cty(&ret), tmp, tmp), (**ok).clone())
                    }
                    _ => return Err(format!("`?` needs an Option or Result inside a function returning the same, found {}", show(&t))),
                }
            }
            Expr::Ref(m, x) => {
                let inner = match expect.map(|t| self.resolve(t)) {
                    Some(Ty::Ref(i, _)) => Some((*i).clone()),
                    _ => None,
                };
                let (c, t) = self.expr(x, inner.as_ref())?;
                let code = if is_lvalue(x) || matches!(**x, Expr::Field(..)) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) };
                (code, Ty::Ref(Box::new(t), *m))
            }
            Expr::Deref(x) => {
                let (c, t) = self.expr(x, None)?;
                match self.resolve(&t) {
                    Ty::Ref(i, _) => (format!("(*{})", c), *i),
                    t => return Err(format!("cannot dereference {}", show(&t))),
                }
            }
            Expr::Cast(x, t) => {
                let (c, from) = self.expr(x, None)?;
                let from = self.resolve(&from);
                let from = if is_flex(&from) {
                    self.unify(&Ty::Int("i32"), &from, "cast")?;
                    Ty::Int("i32")
                } else {
                    from
                };
                match (&from, t) {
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
                    (Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char, Ty::Int(_) | Ty::Float(_)) => (format!("(({})({}))", cty(t), c), t.clone()),
                    (Ty::Int("u8"), Ty::Char) => (format!("((uint32_t)({}))", c), Ty::Char),
                    (Ty::Named(n), Ty::Int(_)) if self.g.enums.get(n).map_or(false, |v| v.iter().all(|x| x.1.is_empty())) => (format!("(({})({}).tag)", cty(t), c), t.clone()),
                    _ => return Err(format!("cannot cast {} as {}", show(&from), show(t))),
                }
            }
            Expr::Print(kind, fmt, args) => self.print(*kind, fmt, args)?,
            Expr::Macro(name, args) => self.mac(name, args)?,
        })
    }

    fn join(&self, a: &Ty, b: &Ty, what: &str) -> R<Ty> {
        if *a == Ty::Never {
            return Ok(b.clone());
        }
        if *b != Ty::Never {
            self.unify(a, b, what)?;
        }
        Ok(a.clone())
    }

    fn if_tail(&mut self, cc: String, t: &Block, el: Option<&Expr>, expect: Option<&Ty>) -> R<(String, Ty)> {
        let (tc, tt) = self.block(t, expect)?;
        let (ec, et) = match el {
            Some(x) => {
                let hint = if tt == Ty::Never { expect.cloned() } else { Some(tt.clone()) };
                self.expr(x, hint.as_ref())?
            }
            None => ("({ })".into(), Ty::Unit),
        };
        if el.is_none() && !matches!(tt, Ty::Unit | Ty::Never) {
            return Err(format!("`if` without `else` must have type (), found {}", show(&self.deep(&tt))));
        }
        let ty = self.join(&tt, &et, "if/else branches")?;
        Ok(if matches!(ty, Ty::Unit | Ty::Never) {
            (format!("({{ if ({}) {{ {}; }} else {{ {}; }} }})", cc, tc, ec), ty)
        } else {
            let v = self.fresh("if");
            let set = |c: &str, t: &Ty| if *t == Ty::Never { format!("{};", c) } else { format!("{} = {};", v, c) };
            (format!("({{ {} {}; if ({}) {{ {} }} else {{ {} }} {}; }})", cty(&ty), v, cc, set(&tc, &tt), set(&ec, &et), v), ty)
        })
    }

    fn var(&mut self, n: &str, expect: Option<&Ty>) -> R<(String, Ty)> {
        if let Some((t, c)) = self.lookup(n) {
            return Ok((c, t));
        }
        if let Some(t) = self.g.consts.get(n) {
            return Ok((format!("c_{}", n), t.clone()));
        }
        // integer limits: i32::MAX, u8::MIN, usize::MAX ..
        if let Some((tn, k)) = n.split_once("::") {
            const INTS: &[&str] = &["i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize"];
            if let Some(tn) = INTS.iter().find(|x| **x == tn) {
                let t = Ty::Int(tn);
                let bits = int_bits(&t);
                let c = cty(&t);
                let v = match (k, signed(&t)) {
                    ("MAX", true) => format!("(({0})(~(({0})1 << {1})))", c, bits - 1),
                    ("MIN", true) => format!("(({0})(({0})1 << {1}))", c, bits - 1),
                    ("MAX", false) => format!("(({})~0ULL)", c),
                    ("MIN", false) => format!("(({})0)", c),
                    ("BITS", _) => return Ok((format!("((uint32_t){})", bits), Ty::Int("u32"))),
                    _ => return Err(format!("unknown constant {}", n)),
                };
                return Ok((v, t));
            }
            if matches!(tn, "f64" | "f32") {
                let v = match k {
                    "MAX" => "1.7976931348623157e308",
                    "MIN" => "-1.7976931348623157e308",
                    "INFINITY" => "(1.0/0.0)",
                    "NEG_INFINITY" => "(-1.0/0.0)",
                    "EPSILON" => "2.220446049250313e-16",
                    "NAN" => "(0.0/0.0)",
                    _ => return Err(format!("unknown constant {}", n)),
                };
                return Ok((v.into(), Ty::Float(if tn == "f32" { "f32" } else { "f64" })));
            }
            if n == "std::f64::consts::PI" || n == "f64::consts::PI" {
                return Ok(("3.141592653589793".into(), Ty::Float("f64")));
            }
        }
        // None, unit variants, unit structs
        if n == "None" || n == "Option::None" {
            let t = match expect.map(|t| self.resolve(t)) {
                Some(t @ Ty::Opt(_)) => t,
                _ => return Err("cannot infer the type of `None` here (add a type annotation)".into()),
            };
            self.use_ty(&t);
            return Ok((format!("(({}){{ .tag = 0 }})", cty(&t)), t));
        }
        if let Some((en, k, fs)) = self.variant(n) {
            if !fs.is_empty() {
                return Err(format!("variant {} needs arguments", n));
            }
            return Ok((format!("((S_{}){{ .tag = {} }})", en, k), Ty::Named(en)));
        }
        if let Some((fs, _)) = self.g.structs.get(n) {
            if fs.is_empty() {
                return Ok((format!("((S_{}){{ ._unit = 0 }})", n), Ty::Named(n.into())));
            }
        }
        if self.g.sigs.contains_key(n) {
            return Err(format!("function `{}` used as a value (function pointers are not supported yet)", n));
        }
        Err(format!("unknown variable `{}`", n))
    }

    // "Enum::Variant" -> (enum, tag, fields)
    fn variant(&self, path: &str) -> Option<(String, usize, Vec<(String, Ty)>)> {
        let (en, vn) = path.rsplit_once("::")?;
        let vs = self.g.enums.get(en)?;
        let k = vs.iter().position(|v| v.0 == vn)?;
        Some((en.to_string(), k, vs[k].1.clone()))
    }

    fn arith(&mut self, op: &'static str, lc: &str, lt: &Ty, rc: &str, rt: &Ty) -> R<String> {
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
            return Err(format!("operator {} needs numbers, found {}", op, show(&self.deep(&lt))));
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
            // wrapping arithmetic in the type's own width (rustc -O semantics), done unsigned to avoid C's UB
            "+" | "-" | "*" if signed(&lt) => format!("(({0})((uint64_t)({1}) {2} (uint64_t)({3})))", c, lc, op, rc),
            _ => format!("(({})({} {} {}))", c, lc, op, rc),
        })
    }

    fn binop(&mut self, op: &'static str, l: &Expr, r: &Expr, expect: Option<&Ty>) -> R<(String, Ty)> {
        let cmp = matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=");
        let logic = matches!(op, "&&" | "||");
        let shift = matches!(op, "<<" | ">>");
        if logic {
            let (lc, lt) = self.expr(l, Some(&Ty::Bool))?;
            let (rc, rt) = self.expr(r, Some(&Ty::Bool))?;
            self.unify(&Ty::Bool, &lt, op)?;
            self.unify(&Ty::Bool, &rt, op)?;
            return Ok((format!("({} {} {})", lc, op, rc), Ty::Bool));
        }
        let lexp = if cmp { None } else { expect.cloned() };
        let lit = |e: &Expr| matches!(e, Expr::Int(_) | Expr::Float(_)) || matches!(e, Expr::Un("-", x) if matches!(**x, Expr::Int(_) | Expr::Float(_)));
        let (lc, lt, rc, rt) = if lit(l) && !shift {
            let (rc, rt) = self.expr(r, lexp.as_ref())?;
            let (lc, lt) = self.expr(l, Some(&rt))?;
            (lc, lt, rc, rt)
        } else {
            let (lc, lt) = self.expr(l, lexp.as_ref())?;
            let rexp = if shift { None } else { Some(lt.clone()) };
            let (rc, rt) = self.expr(r, rexp.as_ref())?;
            (lc, lt, rc, rt)
        };
        if cmp {
            // compare through references
            let peel = |mut c: String, t: &Ty| -> (String, Ty) {
                let mut t = t.clone();
                while let Ty::Ref(i, _) = t {
                    c = format!("(*{})", c);
                    t = *i;
                }
                (c, t)
            };
            let (lc, lt) = peel(lc, &self.resolve(&lt));
            let (rc, rt) = peel(rc, &self.resolve(&rt));
            self.unify(&lt, &rt, op)?;
            let t = self.resolve(&lt);
            return Ok(match &t {
                Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool => (format!("({} {} {})", lc, op, rc), Ty::Bool),
                Ty::Str => (format!("(strcmp({}, {}) {} 0)", lc, rc, op), Ty::Bool),
                _ if matches!(op, "==" | "!=") => {
                    let (a, b) = (self.fresh("ea"), self.fresh("eb"));
                    let eq = self.eq_code(&a, &b, &t)?;
                    let neg = if op == "!=" { "!" } else { "" };
                    (format!("({{ {0} {1} = {2}; {0} {3} = {4}; {5}({6}); }})", cty(&t), a, lc, b, rc, neg, eq), Ty::Bool)
                }
                _ if matches!(t, Ty::Tuple(_)) || matches!(t, Ty::Named(_)) => return Err(format!("ordering comparisons on {} are not supported yet", show(&t))),
                _ => return Err(format!("cannot compare {}", show(&t))),
            });
        }
        // arithmetic looks through references (`x * r` with r: &f64)
        let peel = |x: &Self, mut c: String, t: &Ty| -> (String, Ty) {
            let mut t = x.resolve(t);
            while let Ty::Ref(i, _) = t {
                c = format!("(*{})", c);
                t = x.resolve(&i);
            }
            (c, t)
        };
        let (lc, lt) = peel(self, lc, &lt);
        let (rc, rt) = peel(self, rc, &rt);
        let code = self.arith(op, &lc, &lt, &rc, &rt)?;
        Ok((code, lt))
    }

    // structural equality, as #[derive(PartialEq)] would give
    fn eq_code(&mut self, a: &str, b: &str, t: &Ty) -> R<String> {
        let t = self.deep(t);
        Ok(match &t {
            Ty::Int(_) | Ty::Float(_) | Ty::Char | Ty::Bool => format!("({} == {})", a, b),
            Ty::Str => format!("(strcmp({}, {}) == 0)", a, b),
            Ty::Unit => "1".into(),
            Ty::Ref(i, _) => self.eq_code(&format!("(*{})", a), &format!("(*{})", b), i)?,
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
                let inner = self.eq_code(&format!("{}.val", a), &format!("{}.val", b), i)?;
                format!("({0}.tag == {1}.tag && (!{0}.tag || {2}))", a, b, inner)
            }
            Ty::Res(o, e) => {
                let io = self.eq_code(&format!("{}.u.ok", a), &format!("{}.u.ok", b), o)?;
                let ie = self.eq_code(&format!("{}.u.err", a), &format!("{}.u.err", b), e)?;
                format!("({0}.tag == {1}.tag && ({0}.tag ? {3} : {2}))", a, b, io, ie)
            }
            Ty::Named(n) => {
                if let Some((fs, _)) = self.g.structs.get(n).cloned() {
                    let mut v = vec!["1".to_string()];
                    for (f, ft) in &fs {
                        v.push(self.eq_code(&format!("{}.m_{}", a, f), &format!("{}.m_{}", b, f), ft)?);
                    }
                    format!("({})", v.join(" && "))
                } else {
                    let vs = self.g.enums[n].clone();
                    let mut arms = String::from("0");
                    for (k, (vn, fs, _)) in vs.iter().enumerate().rev() {
                        let mut v = vec!["1".to_string()];
                        for (f, ft) in fs {
                            v.push(self.eq_code(&format!("{}.u.v_{}.m_{}", a, vn, f), &format!("{}.u.v_{}.m_{}", b, vn, f), ft)?);
                        }
                        arms = format!("({}.tag == {} ? ({}) : {})", a, k, v.join(" && "), arms);
                    }
                    format!("({}.tag == {}.tag && {})", a, b, arms)
                }
            }
            _ => return Err(format!("cannot compare {}", show(&t))),
        })
    }

    fn struct_lit(&mut self, n: &str, fs: &[(String, Expr)]) -> R<(String, Ty)> {
        let (fields, target, ty) = if let Some((en, k, vf)) = self.variant(n) {
            let vn = n.rsplit("::").next().unwrap().to_string();
            (vf, Some((k, vn)), Ty::Named(en))
        } else if let Some((f, _)) = self.g.structs.get(n) {
            (f.clone(), None, Ty::Named(n.to_string()))
        } else {
            return Err(format!("unknown struct {}", n));
        };
        let mut parts = Vec::new();
        for (f, v) in fs {
            let ft = fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} on {}", f, n))?;
            let (c, t) = self.expr(v, Some(&ft))?;
            self.unify(&ft, &t, &format!("field {}.{}", n, f))?;
            parts.push(match &target {
                Some((_, vn)) => format!(".u.v_{}.m_{} = {}", vn, f, c),
                None => format!(".m_{} = {}", f, c),
            });
        }
        if fs.len() != fields.len() {
            return Err(format!("{} literal needs all {} fields", n, fields.len()));
        }
        if let Some((k, _)) = &target {
            parts.insert(0, format!(".tag = {}", k));
        }
        if parts.is_empty() {
            parts.push("._unit = 0".into());
        }
        Ok((format!("(({}){{ {} }})", cty(&ty), parts.join(", ")), ty))
    }

    fn call(&mut self, name: &str, args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        // constructors first: Some / Ok / Err, enum tuple variants, tuple structs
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
                    let (c, t) = self.expr(&args[0], hint.as_ref())?;
                    let ot = Ty::Opt(Box::new(t.clone()));
                    if let Some(e) = &exp {
                        self.unify(e, &ot, "Some(..)")?;
                    }
                    self.use_ty(&ot);
                    let v = if t == Ty::Unit { "0".to_string() } else { c };
                    (format!("(({}){{ .tag = 1, .val = {} }})", cty(&ot), v), ot)
                }
                _ => {
                    let Some(Ty::Res(ok, err)) = exp else {
                        return Err(format!("cannot infer the Result type of `{}(..)` here (add a type annotation or return type)", name));
                    };
                    let (want, field, tag) = if kind == 1 { (*ok.clone(), "ok", 0) } else { (*err.clone(), "err", 1) };
                    let (c, t) = self.expr(&args[0], Some(&want))?;
                    self.unify(&want, &t, name)?;
                    let rt = Ty::Res(ok, err);
                    self.use_ty(&rt);
                    let v = if t == Ty::Unit { "0".to_string() } else { c };
                    (format!("(({}){{ .tag = {}, .u.{} = {} }})", cty(&rt), tag, field, v), rt)
                }
            });
        }
        if let Some((en, k, fs)) = self.variant(name) {
            if fs.len() != args.len() {
                return Err(format!("{} takes {} values, given {}", name, fs.len(), args.len()));
            }
            let vn = name.rsplit("::").next().unwrap();
            let mut parts = vec![format!(".tag = {}", k)];
            for ((f, ft), a) in fs.iter().zip(args) {
                let (c, t) = self.expr(a, Some(ft))?;
                self.unify(ft, &t, name)?;
                parts.push(format!(".u.v_{}.m_{} = {}", vn, f, c));
            }
            return Ok((format!("((S_{}){{ {} }})", en, parts.join(", ")), Ty::Named(en)));
        }
        if let Some((fs, true)) = self.g.structs.get(name).cloned() {
            if fs.len() != args.len() {
                return Err(format!("{} takes {} values, given {}", name, fs.len(), args.len()));
            }
            let mut parts = Vec::new();
            for ((f, ft), a) in fs.iter().zip(args) {
                let (c, t) = self.expr(a, Some(ft))?;
                self.unify(ft, &t, name)?;
                parts.push(format!(".m_{} = {}", f, c));
            }
            return Ok((format!("((S_{}){{ {} }})", name, parts.join(", ")), Ty::Named(name.into())));
        }
        // a few std free functions
        match name {
            "std::process::exit" | "process::exit" => {
                let (c, t) = self.expr(&args[0], Some(&Ty::Int("i32")))?;
                self.unify(&Ty::Int("i32"), &t, "exit code")?;
                return Ok((format!("({{ fflush(stdout); exit({}); }})", c), Ty::Never));
            }
            "std::cmp::max" | "std::cmp::min" | "max" | "min" if args.len() == 2 => {
                let m = if name.ends_with("max") { "max" } else { "min" };
                return self.method(&args[0], m, &args[1..], expect);
            }
            _ => {}
        }
        let sig = self.g.sigs.get(name).ok_or_else(|| format!("unknown function `{}`", name))?;
        let (params, ret, sk) = (sig.params.clone(), sig.ret.clone(), sig.self_kind);
        let mut cs = Vec::new();
        let mut rest = args;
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
        Ok((format!("{}({})", fname(name), cs.join(", ")), ret))
    }

    fn peek_ty(&mut self, e: &Expr) -> R<Ty> {
        // type of an expression without keeping its code; restore counters so names stay stable
        let (n, used) = (self.n, self.used.len());
        let r = self.expr(e, None);
        self.n = n;
        self.used.truncate(used);
        Ok(self.resolve(&r?.1))
    }

    fn method(&mut self, recv: &Expr, m: &str, args: &[Expr], expect: Option<&Ty>) -> R<(String, Ty)> {
        let rt = self.peek_ty(recv)?;
        let base = rt.deref_all().clone();
        let base = self.resolve(&base);
        // user methods win
        if let Ty::Named(owner) = &base {
            let name = format!("{}::{}", owner, m);
            if let Some(s) = self.g.sigs.get(&name) {
                if s.self_kind.is_none() {
                    return Err(format!("{} is an associated function, call it as {}(..)", m, name));
                }
                let mut all = vec![recv.clone()];
                all.extend(args.iter().cloned());
                return self.call(&name, &all, expect);
            }
            if m == "clone" && args.is_empty() {
                let (mut c, mut t) = self.expr(recv, None)?;
                while let Ty::Ref(i, _) = self.resolve(&t) {
                    c = format!("(*{})", c);
                    t = *i;
                }
                return Ok((c, t));
            }
            return Err(format!("no method `{}` on {}", m, owner));
        }
        let (rc, rt0) = self.expr(recv, None)?;
        let (mut c, mut t) = (rc, self.resolve(&rt0));
        while let Ty::Ref(i, _) = t.clone() {
            c = format!("(*{})", c);
            t = self.resolve(&i);
        }
        let arg = |x: &mut Self, k: usize, hint: Option<&Ty>| -> R<(String, Ty)> {
            let a = args.get(k).ok_or_else(|| format!("{} needs more arguments", m))?;
            x.expr(a, hint)
        };
        let nargs = args.len();
        if is_flex(&t) && matches!(m, "pow" | "abs" | "min" | "max" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "rem_euclid" | "signum" | "count_ones" | "checked_add" | "checked_sub" | "checked_mul" | "saturating_add" | "saturating_sub") {
            // like rustc, a bare literal's type here comes from context; default it
            let want = match expect.map(|e| self.resolve(e)) {
                Some(e @ Ty::Int(_)) if !is_flex(&e) => e,
                _ => Ty::Int("i32"),
            };
            self.unify(&want, &t, m)?;
            t = want;
        }
        let ct = cty(&t);
        Ok(match (&t, m, nargs) {
            (_, "clone", 0) | (_, "to_owned", 0) if !matches!(t, Ty::Str) => (c, t.clone()),
            (Ty::Int(_), "abs", 0) => (format!("({{ {0} __a = {1}; ({0})(__a < 0 ? -(uint64_t)__a : (uint64_t)__a); }})", ct, c), t.clone()),
            (Ty::Int(_), "pow", 1) => {
                let (e, et) = arg(self, 0, Some(&Ty::Int("u32")))?;
                self.unify(&Ty::Int("u32"), &et, "pow exponent")?;
                (format!("({{ {0} __b = {1}; uint32_t __e = {2}; {0} __r = 1; while (__e) {{ if (__e & 1) __r = ({0})((uint64_t)__r * (uint64_t)__b); __b = ({0})((uint64_t)__b * (uint64_t)__b); __e >>= 1; }} __r; }})", ct, c, e), t.clone())
            }
            (Ty::Int(_) | Ty::Float(_) | Ty::Char, "min" | "max", 1) => {
                let (o, ot) = arg(self, 0, Some(&t))?;
                self.unify(&t, &ot, m)?;
                let op = if m == "min" { "<" } else { ">" };
                if let Ty::Float(_) = t {
                    (format!("f{}({}, {})", if m == "min" { "min" } else { "max" }, c, o), t.clone())
                } else {
                    (format!("({{ {0} __x = {1}, __y = {2}; __y {3} __x ? __y : __x; }})", ct, c, o, op), t.clone())
                }
            }
            (Ty::Int(_), "wrapping_add" | "wrapping_sub" | "wrapping_mul", 1) => {
                let (o, ot) = arg(self, 0, Some(&t))?;
                self.unify(&t, &ot, m)?;
                let op = match m {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    _ => "*",
                };
                (format!("(({})((uint64_t)({}) {} (uint64_t)({})))", ct, c, op, o), t.clone())
            }
            (Ty::Int(_), "checked_add" | "checked_sub" | "checked_mul", 1) => {
                let (o, ot) = arg(self, 0, Some(&t))?;
                self.unify(&t, &ot, m)?;
                let b = match m {
                    "checked_add" => "__builtin_add_overflow",
                    "checked_sub" => "__builtin_sub_overflow",
                    _ => "__builtin_mul_overflow",
                };
                let rt = Ty::Opt(Box::new(t.clone()));
                self.use_ty(&rt);
                (format!("({{ {0} __r; bool __o = {1}({2}, {3}, &__r); ({4}){{ .tag = !__o, .val = __r }}; }})", ct, b, c, o, cty(&rt)), rt)
            }
            (Ty::Int(_), "saturating_add" | "saturating_sub", 1) => {
                let (o, ot) = arg(self, 0, Some(&t))?;
                self.unify(&t, &ot, m)?;
                let b = if m == "saturating_add" { "__builtin_add_overflow" } else { "__builtin_sub_overflow" };
                let (lo, hi) = if signed(&t) {
                    let bits = int_bits(&t);
                    (format!("(({})1 << {})", ct, bits - 1), format!("(({0})~(({0})1 << {1}))", ct, bits - 1))
                } else {
                    ("0".to_string(), format!("(({})~0ULL)", ct))
                };
                (format!("({{ {0} __x = {1}, __y = {2}, __r; {3}(__x, __y, &__r) ? ((__y > 0) == ({4}) ? {5} : {6}) : __r; }})", ct, c, o, b, if m == "saturating_add" { "1" } else { "0" }, hi, lo), t.clone())
            }
            (Ty::Int(_), "rem_euclid", 1) => {
                let (o, ot) = arg(self, 0, Some(&t))?;
                self.unify(&t, &ot, m)?;
                (format!("({{ {0} __m = {2}; if (__m == 0) fl_panic(\"attempt to calculate the remainder with a divisor of zero\"); {0} __r = {1} % __m; if (__r < 0) __r = __m < 0 ? __r - __m : __r + __m; __r; }})", ct, c, o), t.clone())
            }
            (Ty::Int(_), "signum", 0) => (format!("({{ {0} __s = {1}; ({0})((__s > 0) - (__s < 0)); }})", ct, c), t.clone()),
            (Ty::Int(_), "count_ones", 0) => (format!("((uint32_t)__builtin_popcountll((uint64_t)({}) & (~0ULL >> (64 - {}))))", c, int_bits(&t)), Ty::Int("u32")),
            (Ty::Int(_), "is_positive", 0) => (format!("({} > 0)", c), Ty::Bool),
            (Ty::Int(_), "is_negative", 0) => (format!("({} < 0)", c), Ty::Bool),
            (Ty::Float(_), "sqrt" | "abs" | "floor" | "ceil" | "round" | "trunc" | "sin" | "cos" | "tan" | "exp" | "ln" | "log10" | "log2", 0) => {
                let f = match m {
                    "abs" => "fabs",
                    "ln" => "log",
                    o => o,
                };
                (format!("{}({})", f, c), t.clone())
            }
            (Ty::Float(_), "powi", 1) => {
                let (e, _) = arg(self, 0, Some(&Ty::Int("i32")))?;
                (format!("pow({}, (double)({}))", c, e), t.clone())
            }
            (Ty::Float(_), "powf" | "atan2" | "hypot", 1) => {
                let (e, _) = arg(self, 0, Some(&t))?;
                let f = if m == "powf" { "pow" } else { m };
                (format!("{}({}, {})", f, c, e), t.clone())
            }
            (Ty::Float(_), "is_nan", 0) => (format!("isnan({})", c), Ty::Bool),
            (Ty::Char, "is_ascii_digit", 0) => (format!("({0} >= '0' && {0} <= '9')", c), Ty::Bool),
            (Ty::Char, "is_ascii_alphabetic" | "is_alphabetic", 0) => (format!("(({0} | 32) >= 'a' && ({0} | 32) <= 'z')", c), Ty::Bool),
            (Ty::Char, "is_ascii_alphanumeric" | "is_alphanumeric", 0) => (format!("((({0} | 32) >= 'a' && ({0} | 32) <= 'z') || ({0} >= '0' && {0} <= '9'))", c), Ty::Bool),
            (Ty::Char, "is_ascii_uppercase" | "is_uppercase", 0) => (format!("({0} >= 'A' && {0} <= 'Z')", c), Ty::Bool),
            (Ty::Char, "is_ascii_lowercase" | "is_lowercase", 0) => (format!("({0} >= 'a' && {0} <= 'z')", c), Ty::Bool),
            (Ty::Char, "is_whitespace" | "is_ascii_whitespace", 0) => (format!("({0} == ' ' || ({0} >= 9 && {0} <= 13))", c), Ty::Bool),
            (Ty::Char, "to_ascii_uppercase", 0) => (format!("({{ uint32_t __c = {}; (__c >= 'a' && __c <= 'z') ? __c - 32 : __c; }})", c), Ty::Char),
            (Ty::Char, "to_ascii_lowercase", 0) => (format!("({{ uint32_t __c = {}; (__c >= 'A' && __c <= 'Z') ? __c + 32 : __c; }})", c), Ty::Char),
            (Ty::Char, "to_digit", 1) => {
                let (r, _) = arg(self, 0, Some(&Ty::Int("u32")))?;
                let rt = Ty::Opt(Box::new(Ty::Int("u32")));
                self.use_ty(&rt);
                (format!("({{ uint32_t __c = {}, __r = {}, __d = __c >= '0' && __c <= '9' ? __c - '0' : (__c | 32) >= 'a' && (__c | 32) <= 'z' ? (__c | 32) - 'a' + 10 : 99; ({}){{ .tag = __d < __r, .val = __d }}; }})", c, r, cty(&rt)), rt)
            }
            (Ty::Str, "len", 0) => (format!("((uint64_t)strlen({}))", c), Ty::Int("usize")),
            (Ty::Str, "is_empty", 0) => (format!("({}[0] == 0)", c), Ty::Bool),
            (Ty::Str, "starts_with" | "ends_with" | "contains", 1) => {
                let (o, ot) = arg(self, 0, Some(&Ty::Str))?;
                self.unify(&Ty::Str, &ot, m)?;
                (match m {
                    "starts_with" => format!("({{ const char* __s = {}; const char* __p = {}; strncmp(__s, __p, strlen(__p)) == 0; }})", c, o),
                    "ends_with" => format!("({{ const char* __s = {}; const char* __p = {}; size_t __a = strlen(__s), __b = strlen(__p); __a >= __b && strcmp(__s + __a - __b, __p) == 0; }})", c, o),
                    _ => format!("(strstr({}, {}) != 0)", c, o),
                }, Ty::Bool)
            }
            (Ty::Array(_, n), "len", 0) => (format!("((uint64_t){})", n), Ty::Int("usize")),
            (Ty::Array(_, n), "is_empty", 0) => ((if *n == 0 { "true" } else { "false" }).into(), Ty::Bool),
            (Ty::Array(el, n), "contains", 1) => {
                let el = (**el).clone();
                let (o, ot) = arg(self, 0, Some(&Ty::Ref(Box::new(el.clone()), false)))?;
                self.unify(&Ty::Ref(Box::new(el.clone()), false), &ot, "contains")?;
                let tmp = self.fresh("arr");
                let at = Ty::Array(Box::new(el.clone()), *n);
                let eq = self.eq_code(&format!("{}.a[__k]", tmp), "(*__p)", &el)?;
                (format!("({{ {} {} = {}; {}* __p = {}; bool __f = 0; for (uint64_t __k = 0; __k < {} && !__f; __k++) __f = {}; __f; }})", cty(&at), tmp, c, fty(&el), o, n, eq), Ty::Bool)
            }
            (Ty::Opt(i), "is_some" | "is_none", 0) => {
                let _ = i;
                (format!("({}{}.tag)", if m == "is_none" { "!" } else { "" }, c), Ty::Bool)
            }
            (Ty::Opt(i), "unwrap" | "expect", _) => {
                let msg = if m == "expect" { self.str_arg(args.first())? } else { "\"called `Option::unwrap()` on a `None` value\"".into() };
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; if (!{}.tag) fl_panic({}); {}.val; }})", ct, tmp, c, tmp, msg, tmp), (**i).clone())
            }
            (Ty::Opt(i), "unwrap_or", 1) => {
                let (d, dt) = arg(self, 0, Some(i))?;
                self.unify(i, &dt, "unwrap_or")?;
                let tmp = self.fresh("o");
                (format!("({{ {} {} = {}; {}.tag ? {}.val : ({}); }})", ct, tmp, c, tmp, tmp, d), (**i).clone())
            }
            (Ty::Res(o, e), "is_ok" | "is_err", 0) => {
                let _ = (o, e);
                (format!("({}{}.tag)", if m == "is_ok" { "!" } else { "" }, c), Ty::Bool)
            }
            (Ty::Res(o, _), "unwrap" | "expect", _) => {
                let msg = if m == "expect" { self.str_arg(args.first())? } else { "\"called `Result::unwrap()` on an `Err` value\"".into() };
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; if ({}.tag) fl_panic({}); {}.u.ok; }})", ct, tmp, c, tmp, msg, tmp), (**o).clone())
            }
            (Ty::Res(_, e), "unwrap_err", 0) => {
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; if (!{}.tag) fl_panic(\"called `Result::unwrap_err()` on an `Ok` value\"); {}.u.err; }})", ct, tmp, c, tmp, tmp), (**e).clone())
            }
            (Ty::Res(o, _), "unwrap_or", 1) => {
                let (d, dt) = arg(self, 0, Some(o))?;
                self.unify(o, &dt, "unwrap_or")?;
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; !{}.tag ? {}.u.ok : ({}); }})", ct, tmp, c, tmp, tmp, d), (**o).clone())
            }
            (Ty::Res(o, _), "ok", 0) => {
                let ot = Ty::Opt(o.clone());
                self.use_ty(&ot);
                let tmp = self.fresh("r");
                (format!("({{ {} {} = {}; ({}){{ .tag = !{}.tag, .val = {}.u.ok }}; }})", ct, tmp, c, cty(&ot), tmp, tmp), ot)
            }
            _ => return Err(format!("no method `{}` with {} argument(s) on {} (not supported yet)", m, nargs, show(&self.deep(&t)))),
        })
    }

    fn str_arg(&mut self, a: Option<&Expr>) -> R<String> {
        let a = a.ok_or("expected a message")?;
        let (c, t) = self.expr(a, Some(&Ty::Str))?;
        self.unify(&Ty::Str, &t, "message")?;
        Ok(c)
    }

    fn receiver(&mut self, recv: &Expr, sk: SelfKind, owner: &str) -> R<String> {
        let (mut c, t) = self.expr(recv, None)?;
        let mut t = self.resolve(&t);
        let want = Ty::Named(owner.to_string());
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
                Ok(if is_lvalue(recv) || matches!(recv, Expr::Field(..)) { format!("(&{})", c) } else { format!("(&(({}[1]){{ {} }})[0])", cty(&t), c) })
            }
            (Ty::Ref(i, _), _) => {
                self.unify(&want, i, "method receiver")?;
                Ok(c)
            }
            _ => Err(format!("bad receiver {} for {}", show(&t), owner)),
        }
    }

    // ---- patterns: conditions to test and names to bind, against a side-effect-free C lvalue `code`
    fn pat_test(&mut self, p: &Pat, code: &str, ty: &Ty, by_ref: bool, irrefutable: bool) -> R<(Vec<String>, Vec<(String, Ty, String)>)> {
        let ty = self.resolve(ty);
        let mut conds = Vec::new();
        let mut binds = Vec::new();
        // default binding modes: a non-reference pattern against a reference looks through it and binds by reference
        if let Ty::Ref(inner, _) = &ty {
            match p {
                Pat::Bind(n) => {
                    binds.push((n.clone(), if by_ref { Ty::Ref(Box::new(ty.clone()), false) } else { ty.clone() }, if by_ref { format!("(&{})", code) } else { code.to_string() }));
                    return Ok((conds, binds));
                }
                Pat::Wild => return Ok((conds, binds)),
                Pat::Ref(q) => return self.pat_test(q, &format!("(*{})", code), inner, false, irrefutable),
                _ => return self.pat_test(p, &format!("(*{})", code), inner, true, irrefutable),
            }
        }
        match p {
            Pat::Wild => {}
            Pat::Bind(n) => {
                if by_ref {
                    binds.push((n.clone(), Ty::Ref(Box::new(ty.clone()), false), format!("(&{})", code)));
                } else {
                    binds.push((n.clone(), ty.clone(), code.to_string()));
                }
            }
            Pat::Ref(_) => return Err(format!("`&` pattern against a non-reference {}", show(&ty))),
            Pat::Lit(e) => {
                let (c, t) = self.expr(e, Some(&ty))?;
                self.unify(&ty, &t, "pattern")?;
                conds.push(if ty == Ty::Str { format!("(strcmp({}, {}) == 0)", code, c) } else { format!("({} == {})", code, c) });
            }
            Pat::Range(lo, hi, incl) => {
                let (a, at) = self.expr(lo, Some(&ty))?;
                let (b, bt) = self.expr(hi, Some(&ty))?;
                self.unify(&ty, &at, "range pattern")?;
                self.unify(&ty, &bt, "range pattern")?;
                conds.push(format!("({} >= {} && {} {} {})", code, a, code, if *incl { "<=" } else { "<" }, b));
            }
            Pat::Or(ps) => {
                let mut alts = Vec::new();
                for q in ps {
                    let (c, b) = self.pat_test(q, code, &ty, by_ref, false)?;
                    if !b.is_empty() {
                        return Err("or-patterns that bind names are not supported yet".into());
                    }
                    alts.push(if c.is_empty() { "1".to_string() } else { format!("({})", c.join(" && ")) });
                }
                conds.push(format!("({})", alts.join(" || ")));
            }
            Pat::Tuple(ps) => {
                let Ty::Tuple(ts) = &ty else {
                    return Err(format!("tuple pattern against {}", show(&ty)));
                };
                if ts.len() != ps.len() {
                    return Err(format!("tuple pattern has {} parts, the value has {}", ps.len(), ts.len()));
                }
                for (k, (q, t)) in ps.iter().zip(ts).enumerate() {
                    let (c, b) = self.pat_test(q, &format!("{}.m_{}", code, k), t, by_ref, irrefutable)?;
                    conds.extend(c);
                    binds.extend(b);
                }
            }
            Pat::Variant(name, ps) => {
                let last = name.rsplit("::").next().unwrap();
                match &ty {
                    Ty::Opt(i) if matches!(last, "Some" | "None") => {
                        if last == "None" {
                            conds.push(format!("(!{}.tag)", code));
                        } else {
                            conds.push(format!("({}.tag)", code));
                            let q = ps.first().ok_or("Some(..) pattern needs one part")?;
                            let (c, b) = self.pat_test(q, &format!("{}.val", code), i, by_ref, false)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    Ty::Res(o, e) if matches!(last, "Ok" | "Err") => {
                        let (tag, field, t) = if last == "Ok" { (0, "ok", o) } else { (1, "err", e) };
                        conds.push(format!("({}.tag == {})", code, tag));
                        let q = ps.first().ok_or("Ok/Err pattern needs one part")?;
                        let (c, b) = self.pat_test(q, &format!("{}.u.{}", code, field), t, by_ref, false)?;
                        conds.extend(c);
                        binds.extend(b);
                    }
                    Ty::Named(tn) if self.g.enums.contains_key(tn) => {
                        let vs = self.g.enums[tn].clone();
                        let k = vs.iter().position(|v| v.0 == last).ok_or_else(|| format!("no variant {} in enum {}", last, tn))?;
                        let (vn, fs, _) = &vs[k];
                        if !ps.is_empty() && ps.len() != fs.len() {
                            return Err(format!("pattern {} has {} parts, the variant has {}", name, ps.len(), fs.len()));
                        }
                        conds.push(format!("({}.tag == {})", code, k));
                        for (q, (f, ft)) in ps.iter().zip(fs) {
                            let (c, b) = self.pat_test(q, &format!("{}.u.v_{}.m_{}", code, vn, f), ft, by_ref, false)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    Ty::Named(tn) if self.g.structs.get(tn).map_or(false, |s| s.1) && tn == last => {
                        let fs = self.g.structs[tn].0.clone();
                        for (q, (f, ft)) in ps.iter().zip(&fs) {
                            let (c, b) = self.pat_test(q, &format!("{}.m_{}", code, f), ft, by_ref, irrefutable)?;
                            conds.extend(c);
                            binds.extend(b);
                        }
                    }
                    _ if ps.is_empty() && self.g.consts.contains_key(name.as_str()) => {
                        let (c, t) = self.var(name, Some(&ty))?;
                        self.unify(&ty, &t, "pattern")?;
                        conds.push(if ty == Ty::Str { format!("(strcmp({}, {}) == 0)", code, c) } else { format!("({} == {})", code, c) });
                    }
                    _ if ps.is_empty() && !name.contains("::") => {
                        // an uppercase name that is not a variant: a binding after all
                        binds.push((name.clone(), ty.clone(), code.to_string()));
                    }
                    _ => return Err(format!("pattern {} does not match type {}", name, show(&ty))),
                }
            }
            Pat::Struct(name, fs, rest) => {
                let (fields, prefix, cond) = if let Some((en, k, vf)) = self.variant(name) {
                    if ty != Ty::Named(en.clone()) {
                        return Err(format!("pattern {} does not match type {}", name, show(&ty)));
                    }
                    let vn = name.rsplit("::").next().unwrap();
                    (vf, format!("{}.u.v_{}.", code, vn), Some(format!("({}.tag == {})", code, k)))
                } else if let Some((f, _)) = self.g.structs.get(name) {
                    (f.clone(), format!("{}.", code), None)
                } else {
                    return Err(format!("unknown struct pattern {}", name));
                };
                conds.extend(cond);
                if !rest && fs.len() != fields.len() {
                    return Err(format!("pattern {} must list every field or end with `..`", name));
                }
                for (f, q) in fs {
                    let ft = fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone()).ok_or_else(|| format!("no field {} in {}", f, name))?;
                    let (c, b) = self.pat_test(q, &format!("{}m_{}", prefix, f), &ft, by_ref, false)?;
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

    fn match_expr(&mut self, scrut: &Expr, arms: &[(Pat, Option<Expr>, Expr)], expect: Option<&Ty>) -> R<(String, Ty)> {
        let (sc, st) = self.expr(scrut, None)?;
        let st = self.resolve(&st);
        let m = self.fresh("m");
        let end = self.fresh("mend");
        let r = self.fresh("mr");
        let mut ty = Ty::Never;
        let mut parts = Vec::new();
        let mut hint = expect.cloned();
        for (p, guard, body) in arms {
            self.scopes.push(vec![]);
            let (conds, binds) = self.pat_test(p, &m, &st, false, false)?;
            let mut pre = String::new();
            for (n, bt, code) in binds {
                let cn = self.fresh(&n);
                pre.push_str(&format!("{} {} = {}; ", cty(&bt), cn, code));
                self.scopes.last_mut().unwrap().push((n, bt, cn));
            }
            let g = match guard {
                Some(gx) => {
                    let (gc, gt) = self.expr(gx, Some(&Ty::Bool))?;
                    self.unify(&Ty::Bool, &gt, "match guard")?;
                    gc
                }
                None => "1".into(),
            };
            let (bc, bt) = self.expr(body, hint.as_ref())?;
            self.scopes.pop();
            ty = self.join(&ty, &bt, "match arms")?;
            if bt != Ty::Never && hint.is_none() {
                hint = Some(bt.clone());
            }
            let cond = if conds.is_empty() { "1".to_string() } else { conds.join(" && ") };
            parts.push((cond, pre, g, bc, bt));
        }
        let valued = !matches!(ty, Ty::Unit | Ty::Never);
        let mut s = format!("({{ {} {} = {}; ", cty(&st), m, sc);
        if valued {
            s.push_str(&format!("{} {}; ", cty(&ty), r));
        }
        for (cond, pre, g, bc, bt) in parts {
            let set = if valued && bt != Ty::Never { format!("{} = {};", r, bc) } else { format!("{};", bc) };
            s.push_str(&format!("if ({}) {{ {}if ({}) {{ {} goto {}; }} }} ", cond, pre, g, set, end));
        }
        s.push_str(&format!("fl_panic(\"internal error: entered unreachable code: no match arm matched\"); {}: ; ", end));
        if valued {
            s.push_str(&format!("{}; ", r));
        }
        s.push_str("})");
        Ok((s, ty))
    }

    fn for_loop(&mut self, p: &Pat, it: &Expr, b: &Block) -> R<(String, Ty)> {
        // peel adapters: .rev(), .step_by(n), .enumerate(), .iter(), .iter_mut(), .into_iter(), .chars(), .bytes()
        let mut it = it.clone();
        let mut rev = false;
        let mut enumerate = false;
        let mut step: Option<Expr> = None;
        let mut mode = 0; // 0 by value, 1 by ref, 2 by mut ref
        let mut strmode = 0; // 1 chars, 2 bytes
        loop {
            match it {
                Expr::MCall(r, m, a) if m == "rev" && a.is_empty() => {
                    rev = true;
                    it = *r;
                }
                Expr::MCall(r, m, a) if m == "enumerate" && a.is_empty() => {
                    enumerate = true;
                    it = *r;
                }
                Expr::MCall(r, m, a) if m == "step_by" && a.len() == 1 => {
                    step = Some(a[0].clone());
                    it = *r;
                }
                Expr::MCall(r, m, a) if (m == "iter" || m == "iter_mut" || m == "into_iter") && a.is_empty() => {
                    if m == "iter" {
                        mode = 1;
                    } else if m == "iter_mut" {
                        mode = 2;
                    }
                    it = *r;
                }
                Expr::MCall(r, m, a) if (m == "chars" || m == "bytes") && a.is_empty() => {
                    strmode = if m == "chars" { 1 } else { 2 };
                    it = *r;
                }
                Expr::Ref(mt, r) => {
                    mode = if mt { 2 } else { 1 };
                    it = *r;
                }
                _ => break,
            }
        }
        let i = self.fresh("i");
        let e = self.fresh("e");
        let k = self.fresh("k");
        let (head, elem_ty, elem_code): (String, Ty, String) = match &it {
            Expr::Range(lo, hi, incl) => {
                let (lc, lt) = self.expr(lo, None)?;
                let (hc, ht) = self.expr(hi, Some(&lt))?;
                self.unify(&lt, &ht, "range")?;
                let t = self.resolve(&lt);
                if !t.is_int() && t != Ty::Char {
                    return Err(format!("cannot iterate a range of {}", show(&t)));
                }
                let c = cty(&t);
                let head = match (rev, incl, &step) {
                    (false, false, None) => format!("{c} {e} = {hc}; for ({c} {i} = {lc}; {i} < {e}; {i}++)"),
                    (false, true, None) => format!("{c} {e} = {hc}; {c} {k} = {lc}; for ({c} {i} = {k}, __d = ({k} > {e}); !__d; __d = ({i} == {e}), {i}++)"),
                    (true, false, None) => format!("{c} {e} = {lc}; for ({c} {k} = {hc}; {k} > {e}; ) for ({c} {i} = --{k}, __o = 1; __o; __o = 0)"),
                    (true, true, None) => format!("{c} {e} = {lc}; for ({c} {k} = {hc}, __d = ({e} > {k}); !__d; __d = ({k} == {e}), {k}--) for ({c} {i} = {k}, __o = 1; __o; __o = 0)"),
                    (false, false, Some(s)) => {
                        let (sc, _) = self.expr(s, Some(&Ty::Int("usize")))?;
                        format!("{c} {e} = {hc}; for ({c} {i} = {lc}; {i} < {e}; {i} = ({c})({i} + {sc}))")
                    }
                    (false, true, Some(s)) => {
                        let (sc, _) = self.expr(s, Some(&Ty::Int("usize")))?;
                        format!("{c} {e} = {hc}; for ({c} {i} = {lc}; {i} <= {e}; {i} = ({c})({i} + {sc}))")
                    }
                    _ => return Err("this range adapter combination is not supported yet".into()),
                };
                // `for (..; ..) for (..one iteration..)` makes `continue` skip to the outer step correctly only for
                // the reverse forms; there the inner loop runs once, so `break` must leave both: handled by __o.
                if rev {
                    return Err("`.rev()` on ranges is not supported yet".into()).or_else(|_: String| {
                        // reverse loops: emit a single loop with the element computed up front
                        let body_head = match incl {
                            false => format!("{c} {e} = {lc}; for ({c} {k} = {hc}; {k} > {e}; )"),
                            true => format!("{c} {e} = {lc}; {c} {k}__h = {hc}; if ({e} <= {k}__h) for ({c} {k} = ({c})({k}__h + 1); {k} != {e}; )"),
                        };
                        self.loop_body(p, b, &body_head, &t, &format!("--{}", k), enumerate)
                    });
                }
                (head, t, i.clone())
            }
            _ => {
                let (ac, at) = self.expr(&it, None)?;
                let at = self.resolve(&at);
                let mut base = at.clone();
                let mut code = ac.clone();
                while let Ty::Ref(inner, m) = base.clone() {
                    code = format!("(*{})", code);
                    base = *inner;
                    if mode == 0 {
                        mode = if m { 2 } else { 1 };
                    }
                }
                match (&base, strmode) {
                    (Ty::Str, 1) => {
                        let head = format!("const char* {k} = {code}; for (uint32_t {i}; *{k} && (({i} = fl_utf8_next(&{k})), 1); )");
                        return self.loop_body(p, b, &head, &Ty::Char, &i, enumerate);
                    }
                    (Ty::Str, 2) => {
                        let head = format!("const unsigned char* {k} = (const unsigned char*)({code}); for (uint8_t {i}; *{k} && (({i} = *{k}++), 1); )");
                        return self.loop_body(p, b, &head, &Ty::Int("u8"), &i, enumerate);
                    }
                    (Ty::Array(el, n), 0) => {
                        let el = (**el).clone();
                        let arr = self.fresh("a");
                        let at2 = Ty::Array(Box::new(el.clone()), *n);
                        let bind_arr = if is_lvalue(&it) || matches!(it, Expr::Field(..)) {
                            format!("{}* {} = &{};", cty(&at2), arr, code)
                        } else {
                            format!("{0} {1}__v = {2}; {0}* {1} = &{1}__v;", cty(&at2), arr, code)
                        };
                        let (ety, ecode) = match mode {
                            0 => (el.clone(), format!("{}->a[{}]", arr, k)),
                            m => (Ty::Ref(Box::new(el.clone()), m == 2), format!("(&{}->a[{}])", arr, k)),
                        };
                        let head = if rev {
                            format!("{bind_arr} for (uint64_t {k} = {n}; {k}-- > 0; )")
                        } else {
                            format!("{bind_arr} for (uint64_t {k} = 0; {k} < {n}; {k}++)")
                        };
                        return self.loop_body(p, b, &head, &ety, &ecode, enumerate);
                    }
                    _ => return Err(format!("cannot iterate over {} yet", show(&at))),
                }
            }
        };
        let _ = (elem_code.clone(), &elem_ty);
        self.loop_body(p, b, &head, &elem_ty, &elem_code, enumerate)
    }

    fn loop_body(&mut self, p: &Pat, b: &Block, head: &str, ety: &Ty, ecode: &str, enumerate: bool) -> R<(String, Ty)> {
        self.scopes.push(vec![]);
        let cnt = self.fresh("n");
        let (bt, bcode) = if enumerate {
            let t = Ty::Tuple(vec![Ty::Int("usize"), ety.clone()]);
            self.use_ty(&t);
            (t.clone(), format!("(({}){{ .m_0 = {}++, .m_1 = {} }})", cty(&t), cnt, ecode))
        } else {
            (ety.clone(), ecode.to_string())
        };
        let item = self.fresh("item");
        let (_, binds) = self.pat_test(p, &item, &bt, false, true)?;
        let mut pre = format!("{} {} = {}; ", cty(&bt), item, bcode);
        for (n, t, code) in binds {
            let cn = self.fresh(&n);
            pre.push_str(&format!("{} {} = {}; ", cty(&t), cn, code));
            self.scopes.last_mut().unwrap().push((n, t, cn));
        }
        let (bc, _) = self.block(b, None)?;
        self.scopes.pop();
        let counter = if enumerate { format!("uint64_t {} = 0; ", cnt) } else { String::new() };
        Ok((format!("({{ {}{} {{ {}{}; }} }})", counter, head, pre, bc), Ty::Unit))
    }

    // ---- printing
    fn display_code(&mut self, c: &str, t: &Ty, sp: &Spec, stream: &str) -> R<String> {
        let t = self.deep(t);
        let (w, al, fill) = (sp.width.map_or(0, |w| w as i64), if sp.align == '\0' { "0".to_string() } else { format!("'{}'", sp.align) }, if sp.zero { "'0'".to_string() } else { format!("'{}'", sp.fill) });
        Ok(match &t {
            Ty::Int(_) => {
                let (f, cast) = if signed(&t) { (if sp.plus { "%+lld" } else { "%lld" }, "(long long)") } else { ("%llu", "(unsigned long long)") };
                format!("{{ char __b[48]; snprintf(__b, sizeof __b, \"{}\", {}({})); fl_out({}, __b, {}, {}, {}, 1); }}", f, cast, c, stream, w, al, fill)
            }
            Ty::Float(_) => match sp.prec {
                Some(p) => format!("{{ char __b[400]; snprintf(__b, sizeof __b, \"{}%.{}f\", (double)({})); fl_out({}, __b, {}, {}, {}, 1); }}", if sp.plus { "%+" } else { "" }.trim_end_matches('%'), p, c, stream, w, al, fill).replace("\"%+%.", "\"%+."),
                None => format!("{{ char __b[400]; fl_f64(__b, sizeof __b, (double)({}), {}); fl_out({}, __b, {}, {}, {}, 1); }}", c, sp.debug as u8, stream, w, al, fill),
            },
            Ty::Bool => format!("fl_out({}, ({}) ? \"true\" : \"false\", {}, {}, {}, 0);", stream, c, w, al, fill),
            Ty::Char if sp.debug => format!("fl_dbg_char({}, {});", stream, c),
            Ty::Char => format!("{{ char __b[8]; fl_utf8(__b, {}); fl_out({}, __b, {}, {}, {}, 0); }}", c, stream, w, al, fill),
            Ty::Str if sp.debug => format!("fl_dbg_str({}, {});", stream, c),
            Ty::Str => match sp.prec {
                Some(p) => format!("{{ char __b[{0}]; snprintf(__b, sizeof __b, \"%s\", {1}); fl_out({2}, __b, {3}, {4}, {5}, 0); }}", p * 4 + 1, c, stream, w, al, fill),
                None => format!("fl_out({}, {}, {}, {}, {}, 0);", stream, c, w, al, fill),
            },
            Ty::Ref(i, _) => self.display_code(&format!("(*{})", c), i, sp, stream)?,
            Ty::Unit if sp.debug => format!("fputs(\"()\", {});", stream),
            _ if sp.debug => {
                if sp.width.is_some() {
                    return Err("width on compound {:?} values is not supported yet".into());
                }
                let tmp = self.fresh("dv");
                let inner = self.debug_code(&tmp, &t, stream)?;
                format!("{{ {} {} = {}; {} }}", cty(&t), tmp, c, inner)
            }
            _ => return Err(format!("{} cannot be formatted with {{}} (impl Display is not supported yet; use {{:?}})", show(&t))),
        })
    }

    // Debug output like #[derive(Debug)]; `c` must be a side-effect-free lvalue
    fn debug_code(&mut self, c: &str, t: &Ty, stream: &str) -> R<String> {
        let t = self.deep(t);
        let sp = Spec { debug: true, fill: ' ', align: '\0', zero: false, width: None, prec: None, plus: false };
        let lit = |s: &str| format!("fputs(\"{}\", {});", esc_c(s), stream);
        Ok(match &t {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Unit => self.display_code(c, &t, &sp, stream)?,
            Ty::Ref(i, _) => self.debug_code(&format!("(*{})", c), i, stream)?,
            Ty::Tuple(ts) => {
                let mut s = lit("(");
                for (k, x) in ts.iter().enumerate() {
                    if k > 0 {
                        s.push_str(&lit(", "));
                    }
                    s.push_str(&self.debug_code(&format!("{}.m_{}", c, k), x, stream)?);
                }
                if ts.len() == 1 {
                    s.push_str(&lit(","));
                }
                s.push_str(&lit(")"));
                s
            }
            Ty::Array(el, n) => {
                let k = self.fresh("k");
                let inner = self.debug_code(&format!("{}.a[{}]", c, k), el, stream)?;
                format!("{} for (uint64_t {k} = 0; {k} < {n}; {k}++) {{ if ({k}) {} {} }} {}", lit("["), lit(", "), inner, lit("]"))
            }
            Ty::Opt(i) => {
                let inner = self.debug_code(&format!("{}.val", c), i, stream)?;
                format!("if ({}.tag) {{ {} {} {} }} else {{ {} }}", c, lit("Some("), inner, lit(")"), lit("None"))
            }
            Ty::Res(o, e) => {
                let io = self.debug_code(&format!("{}.u.ok", c), o, stream)?;
                let ie = self.debug_code(&format!("{}.u.err", c), e, stream)?;
                format!("if (!{}.tag) {{ {} {} {} }} else {{ {} {} {} }}", c, lit("Ok("), io, lit(")"), lit("Err("), ie, lit(")"))
            }
            Ty::Named(n) => {
                if let Some((fs, tuple)) = self.g.structs.get(n).cloned() {
                    self.debug_fields(n, &format!("{}.", c), &fs, tuple, stream)?
                } else {
                    let vs = self.g.enums[n].clone();
                    let mut s = String::new();
                    for (k, (vn, fs, is_struct)) in vs.iter().enumerate() {
                        let body = if fs.is_empty() { lit(vn) } else { self.debug_fields(vn, &format!("{}.u.v_{}.", c, vn), fs, !is_struct, stream)? };
                        s.push_str(&format!("if ({}.tag == {}) {{ {} }} ", c, k, body));
                    }
                    s
                }
            }
            Ty::Never => String::new(),
        })
    }

    fn debug_fields(&mut self, name: &str, prefix: &str, fs: &[(String, Ty)], tuple: bool, stream: &str) -> R<String> {
        let lit = |s: &str| format!("fputs(\"{}\", {});", esc_c(s), stream);
        if fs.is_empty() {
            return Ok(lit(name));
        }
        let mut s = lit(&format!("{}{}", name, if tuple { "(" } else { " { " }));
        for (k, (f, t)) in fs.iter().enumerate() {
            if k > 0 {
                s.push_str(&lit(", "));
            }
            if !tuple {
                s.push_str(&lit(&format!("{}: ", f)));
            }
            s.push_str(&self.debug_code(&format!("{}m_{}", prefix, f), t, stream)?);
        }
        s.push_str(&lit(if tuple { ")" } else { " }" }));
        Ok(s)
    }

    fn format(&mut self, fmt: &str, args: &[Expr], stream: &str) -> R<Vec<String>> {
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
                let sp = parse_spec(&spec)?;
                let e = if arg.is_empty() {
                    let a = args.get(ai).ok_or("missing format argument")?.clone();
                    ai += 1;
                    a
                } else if let Ok(k) = arg.parse::<usize>() {
                    args.get(k).ok_or("format argument index out of range")?.clone()
                } else {
                    Expr::Var(arg.clone())
                };
                let (c, t) = self.expr(&e, None)?;
                let t = self.resolve(&t);
                let t = if is_flex(&t) { Ty::Int("i32") } else { t };
                let tmp = self.fresh("fa");
                let code = self.display_code(&tmp, &t, &sp, stream)?;
                out.push(format!("{{ {} {} = {}; {} }}", cty(&t), tmp, c, code));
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

    fn panic_with(&mut self, args: &[Expr], default: &str) -> R<String> {
        // panic!("fmt", args..) -> format into a buffer via a temporary stream
        if args.is_empty() {
            return Ok(format!("fl_panic(\"{}\");", esc_c(default)));
        }
        let Expr::Str(fmt) = &args[0] else {
            return Err("panic message must be a string literal".into());
        };
        let parts = self.format(fmt, &args[1..], "__ms")?;
        Ok(format!("{{ char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); {} fclose(__ms); fl_panic(__mb); }}", parts.join(" ")))
    }

    fn mac(&mut self, name: &str, args: &[Expr]) -> R<(String, Ty)> {
        Ok(match name {
            "panic" => (format!("({{ {} }})", self.panic_with(args, "explicit panic")?), Ty::Never),
            "unreachable" => {
                let msg = self.panic_with(args, "internal error: entered unreachable code")?;
                (format!("({{ {} }})", msg), Ty::Never)
            }
            "todo" => (format!("({{ {} }})", self.panic_with(args, "not yet implemented")?), Ty::Never),
            "unimplemented" => (format!("({{ {} }})", self.panic_with(args, "not implemented")?), Ty::Never),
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
                let lit_first = matches!(args[0], Expr::Int(_) | Expr::Float(_));
                let (a, at, b, bt) = if lit_first {
                    let (b, bt) = self.expr(&args[1], None)?;
                    let (a, at) = self.expr(&args[0], Some(&bt))?;
                    (a, at, b, bt)
                } else {
                    let (a, at) = self.expr(&args[0], None)?;
                    let (b, bt) = self.expr(&args[1], Some(&at))?;
                    (a, at, b, bt)
                };
                self.unify(&at, &bt, name)?;
                let t = self.deep(&at);
                let (x, y) = (self.fresh("l"), self.fresh("r"));
                let eq = self.eq_code(&x, &y, &t)?;
                let dx = self.debug_code(&x, &t, "__ms")?;
                let dy = self.debug_code(&y, &t, "__ms")?;
                let op = if name == "assert_eq" { "==" } else { "!=" };
                let extra = if args.len() > 2 {
                    let Expr::Str(f) = &args[2] else { return Err("assert message must be a string literal".into()) };
                    let parts = self.format(f, &args[3..], "__ms")?;
                    format!("fputs(\": \", __ms); {}", parts.join(" "))
                } else {
                    String::new()
                };
                (format!("({{ {0} {1} = {2}; {0} {3} = {4}; if ({5}({6})) {{ char* __mb = 0; size_t __ml = 0; FILE* __ms = open_memstream(&__mb, &__ml); fputs(\"assertion `left {7} right` failed\", __ms); {8} fputs(\"\\n  left: \", __ms); {9} fputs(\"\\n right: \", __ms); {10} fclose(__ms); fl_panic(__mb); }} }})",
                    cty(&t), x, a, y, b, if name == "assert_eq" { "!" } else { "" }, eq, op, extra, dx, dy), Ty::Unit)
            }
            _ => return Err(format!("macro {}! is not supported yet", name)),
        })
    }
}

pub fn show(t: &Ty) -> String {
    match t {
        Ty::Int(n) if n.starts_with('?') => "{integer}".into(),
        Ty::Int(n) | Ty::Float(n) => n.to_string(),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Str => "&str".into(),
        Ty::Unit => "()".into(),
        Ty::Never => "!".into(),
        Ty::Named(n) => n.clone(),
        Ty::Ref(i, m) => format!("&{}{}", if *m { "mut " } else { "" }, show(i)),
        Ty::Tuple(ts) => format!("({})", ts.iter().map(show).collect::<Vec<_>>().join(", ")),
        Ty::Array(i, n) => format!("[{}; {}]", show(i), n),
        Ty::Opt(i) => format!("Option<{}>", show(i)),
        Ty::Res(a, b) => format!("Result<{}, {}>", show(a), show(b)),
    }
}
