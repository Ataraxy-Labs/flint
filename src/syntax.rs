// Lexer, AST and parser for flint's Rust subset.

use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Ident(String),
    Int(String),
    Float(String),
    Str(String),
    Char(u32),
    P(&'static str),
    Eof,
}

const PUNCT: &[&str] = &[
    "<<=", ">>=", "...", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "<<", ">>", "..", "+", "-", "*", "/", "%", "=", "<", ">", "!", "&", "|", "^", "(", ")", "{",
    "}", "[", "]", ",", ";", ":", ".", "#", "?", "@", "'",
];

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
            let v = u32::from_str_radix(std::str::from_utf8(&b[*i + 1..*i + close]).unwrap_or("0"), 16).unwrap_or(0);
            *i += close + 1;
            v
        }
        o => o as u32,
    }
}

pub fn lex(src: &str) -> Result<Lexed, String> {
    let b = src.as_bytes();
    let (mut i, mut toks, mut pos) = (0usize, Vec::new(), Vec::new());
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i += 2;
            continue;
        }
        pos.push(i);
        if c.is_ascii_alphabetic() || c == b'_' {
            let s = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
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
            let t = src[s..i].replace('_', "");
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
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                pos.pop(); // lifetimes vanish
            }
        } else {
            let p = PUNCT.iter().find(|p| src[i..].starts_with(**p)).ok_or_else(|| format!("unexpected character '{}' at byte {}", c as char, i))?;
            i += p.len();
            toks.push(Tok::P(p));
        }
    }
    pos.push(b.len());
    toks.push(Tok::Eof);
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
    Call(String, Vec<Expr>),
    MCall(Box<Expr>, String, Vec<Expr>),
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
    While(Box<Expr>, Block),
    WhileLet(Pat, Box<Expr>, Block),
    For(Pat, Box<Expr>, Block),
    Loop(Block),
    Match(Box<Expr>, Vec<(Pat, Option<Expr>, Expr)>),
    Block(Block),
    Break,
    Continue,
    Return(Option<Box<Expr>>),
    Try(Box<Expr>),
    Ref(bool, Box<Expr>),
    Deref(Box<Expr>),
    Cast(Box<Expr>, Ty),
    Print(u8, String, Vec<Expr>), // 0 print, 1 println, 2 eprint, 3 eprintln
    Macro(String, Vec<Expr>),     // panic!, assert!, assert_eq!, assert_ne!, unreachable!, todo!
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let(Pat, Option<Ty>, Option<Expr>),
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
}

#[derive(Debug, Clone)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
    pub tuple: bool,
}

#[derive(Debug, Clone)]
pub struct Enum {
    pub name: String,
    // variant name, payload fields (names are "0", "1".. for tuple variants), is_struct_variant
    pub variants: Vec<(String, Vec<(String, Ty)>, bool)>,
}

pub struct Program {
    pub funcs: Vec<Func>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub consts: Vec<(String, Ty, Expr)>,
}

pub struct Parser<'a> {
    t: &'a [Tok],
    pos: &'a [usize],
    i: usize,
    self_ty: Option<String>,
    no_struct: bool,
    consts: HashMap<String, usize>,
    gt: bool, // a `>` left over from splitting `>>`
}

type R<T> = Result<T, String>;

pub fn parse(lx: &Lexed) -> R<Program> {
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
    let mut p = Parser { t: &lx.toks, pos: &lx.pos, i: 0, self_ty: None, no_struct: false, consts, gt: false };
    let mut prog = Program { funcs: vec![], structs: vec![], enums: vec![], consts: vec![] };
    while p.peek() != &Tok::Eof {
        p.skip_attrs()?;
        p.vis();
        if p.is_kw("fn") {
            prog.funcs.push(p.func(None)?);
        } else if p.is_kw("struct") {
            prog.structs.push(p.strukt()?);
        } else if p.is_kw("enum") {
            prog.enums.push(p.enm()?);
        } else if p.is_kw("const") || p.is_kw("static") {
            p.i += 1;
            p.eat_kw("mut");
            let n = p.ident()?;
            p.expect(":")?;
            let t = p.ty()?;
            p.expect("=")?;
            let e = p.expr()?;
            p.expect(";")?;
            prog.consts.push((n, t, e));
        } else if p.is_kw("impl") {
            p.i += 1;
            let ty = p.ident()?;
            if p.is_kw("for") {
                return Err(p.err("trait impls are not supported yet"));
            }
            p.expect("{")?;
            p.self_ty = Some(ty.clone());
            while !p.eat("}") {
                p.skip_attrs()?;
                p.vis();
                if p.is_kw("const") {
                    return Err(p.err("associated consts are not supported yet"));
                }
                prog.funcs.push(p.func(Some(ty.clone()))?);
            }
            p.self_ty = None;
        } else if p.is_kw("use") {
            while !p.eat(";") {
                p.i += 1;
            }
        } else if p.is_kw("trait") || p.is_kw("mod") || p.is_kw("type") || p.is_kw("macro_rules") {
            return Err(p.err(&format!("`{:?}` items are not supported yet", p.peek())));
        } else {
            return Err(p.err("expected an item (fn, struct, enum, impl, const)"));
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
        format!("{} at byte {} (found {:?})", m, self.pos[self.i], self.peek())
    }
    fn is(&self, p: &str) -> bool {
        matches!(self.peek(), Tok::P(x) if *x == p)
    }
    fn eat(&mut self, p: &str) -> bool {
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
    fn vis(&mut self) {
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

    pub fn ty(&mut self) -> R<Ty> {
        if self.eat("&") {
            let m = self.eat_kw("mut");
            if self.is_kw("str") {
                self.i += 1;
                return Ok(Ty::Str);
            }
            return Ok(Ty::Ref(Box::new(self.ty()?), m));
        }
        if self.eat("&&") {
            let m = self.eat_kw("mut");
            return Ok(Ty::Ref(Box::new(Ty::Ref(Box::new(self.ty()?), m)), false));
        }
        if self.eat("(") {
            let mut ts = Vec::new();
            while !self.eat(")") {
                ts.push(self.ty()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            return Ok(if ts.is_empty() { Ty::Unit } else { Ty::Tuple(ts) });
        }
        if self.eat("[") {
            let t = self.ty()?;
            self.expect(";")?;
            let n = match self.peek().clone() {
                Tok::Int(s) => {
                    self.i += 1;
                    s.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().map_err(|_| self.err("bad array length"))?
                }
                Tok::Ident(s) => {
                    self.i += 1;
                    *self.consts.get(&s).ok_or_else(|| self.err("array length must be a literal or a const"))?
                }
                _ => return Err(self.err("expected array length")),
            };
            self.expect("]")?;
            return Ok(Ty::Array(Box::new(t), n));
        }
        if self.eat("!") {
            return Ok(Ty::Never);
        }
        let n = self.ident()?;
        let generic = |p: &mut Self| -> R<Vec<Ty>> {
            p.expect("<")?;
            let mut v = vec![p.ty()?];
            while p.eat(",") {
                v.push(p.ty()?);
            }
            if p.gt {
                p.gt = false;
            } else if p.is(">>") {
                // `>>` closes this list and the enclosing one
                p.i += 1;
                p.gt = true;
            } else {
                p.expect(">")?;
            }
            Ok(v)
        };
        Ok(match n.as_str() {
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
            "f32" => Ty::Float("f32"),
            "f64" => Ty::Float("f64"),
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "Self" => Ty::Named(self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))?),
            "Option" => {
                let g = generic(self)?;
                Ty::Opt(Box::new(g[0].clone()))
            }
            "Result" => {
                let g = generic(self)?;
                if g.len() != 2 {
                    return Err(self.err("Result needs two type arguments"));
                }
                Ty::Res(Box::new(g[0].clone()), Box::new(g[1].clone()))
            }
            _ => {
                if self.is("<") {
                    return Err(self.err("generic types are not supported yet"));
                }
                Ty::Named(n)
            }
        })
    }

    fn strukt(&mut self) -> R<Struct> {
        self.i += 1;
        let name = self.ident()?;
        let mut fields = Vec::new();
        if self.is("<") {
            return Err(self.err("generic structs are not supported yet"));
        }
        if self.eat(";") {
            return Ok(Struct { name, fields, tuple: false });
        }
        if self.eat("(") {
            let mut k = 0;
            while !self.eat(")") {
                self.vis();
                fields.push((k.to_string(), self.ty()?));
                k += 1;
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            self.expect(";")?;
            return Ok(Struct { name, fields, tuple: true });
        }
        self.expect("{")?;
        while !self.eat("}") {
            self.skip_attrs()?;
            self.vis();
            let f = self.ident()?;
            self.expect(":")?;
            fields.push((f, self.ty()?));
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        Ok(Struct { name, fields, tuple: false })
    }

    fn enm(&mut self) -> R<Enum> {
        self.i += 1;
        let name = self.ident()?;
        if self.is("<") {
            return Err(self.err("generic enums are not supported yet"));
        }
        self.expect("{")?;
        let mut variants = Vec::new();
        while !self.eat("}") {
            self.skip_attrs()?;
            let v = self.ident()?;
            let mut fields = Vec::new();
            let mut is_struct = false;
            if self.eat("(") {
                let mut k = 0;
                while !self.eat(")") {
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
                    let f = self.ident()?;
                    self.expect(":")?;
                    fields.push((f, self.ty()?));
                    if !self.eat(",") {
                        self.expect("}")?;
                        break;
                    }
                }
            } else if self.eat("=") {
                return Err(self.err("explicit enum discriminants are not supported yet"));
            }
            variants.push((v, fields, is_struct));
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        Ok(Enum { name, variants })
    }

    fn func(&mut self, owner: Option<String>) -> R<Func> {
        if !self.eat_kw("fn") {
            return Err(self.err("expected fn"));
        }
        let base = self.ident()?;
        if self.is("<") {
            return Err(self.err("generic functions are not supported yet"));
        }
        self.expect("(")?;
        let mut params = Vec::new();
        let mut self_kind = None;
        while !self.eat(")") {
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
            } else {
                let p = self.pat()?;
                self.expect(":")?;
                params.push((p, self.ty()?));
            }
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        let ret = if self.eat("->") { self.ty()? } else { Ty::Unit };
        if self.is_kw("where") {
            return Err(self.err("where clauses are not supported yet"));
        }
        let body = self.block()?;
        let name = match &owner {
            Some(o) => format!("{}::{}", o, base),
            None => base,
        };
        Ok(Func { name, self_kind, owner, params, ret, body })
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

    fn lit_pat_expr(&mut self) -> R<Option<Expr>> {
        let neg = self.is("-") && matches!(self.peek_at(1), Tok::Int(_) | Tok::Float(_));
        if neg {
            self.i += 1;
        }
        let e = match self.peek().clone() {
            Tok::Int(s) => Expr::Int(s),
            Tok::Float(s) => Expr::Float(s),
            Tok::Char(c) => Expr::Char(c),
            Tok::Str(s) => Expr::Str(s),
            Tok::Ident(s) if s == "true" => Expr::Bool(true),
            Tok::Ident(s) if s == "false" => Expr::Bool(false),
            _ => return Ok(None),
        };
        self.i += 1;
        Ok(Some(if neg { Expr::Un("-", Box::new(e)) } else { e }))
    }

    fn pat1(&mut self) -> R<Pat> {
        if self.eat("&") {
            self.eat_kw("mut");
            return Ok(Pat::Ref(Box::new(self.pat1()?)));
        }
        if let Some(lo) = self.lit_pat_expr()? {
            if self.is("..=") || self.is("...") || self.is("..") {
                let incl = !self.is("..");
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
                return Ok(Pat::Range(Box::new(lo), Box::new(hi), incl));
            }
            return Ok(Pat::Lit(Box::new(lo)));
        }
        if self.eat("(") {
            let mut v = Vec::new();
            while !self.eat(")") {
                v.push(self.pat()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            return Ok(if v.len() == 1 { v.pop().unwrap() } else { Pat::Tuple(v) });
        }
        if self.eat("[") {
            return Err(self.err("slice patterns are not supported yet"));
        }
        let mut name = self.ident()?;
        if name == "_" {
            return Ok(Pat::Wild);
        }
        if name == "ref" {
            self.eat_kw("mut");
            name = self.ident()?;
        }
        if name == "mut" {
            name = self.ident()?;
            return Ok(Pat::Bind(name));
        }
        if name == "Self" {
            name = self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))?;
        }
        while self.eat("::") {
            name = format!("{}::{}", name, self.ident()?);
        }
        if self.is("..=") || self.is("...") || (self.is("..") && !matches!(self.peek_at(1), Tok::P(")") | Tok::P(",") | Tok::P("]"))) {
            // CONST..=hi / i32::MIN..=-1
            let incl = !self.is("..");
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
            return Ok(Pat::Range(Box::new(Expr::Var(name)), Box::new(hi), incl));
        }
        if self.eat("(") {
            let mut v = Vec::new();
            while !self.eat(")") {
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
                self.eat_kw("ref");
                self.eat_kw("mut");
                let f = self.ident()?;
                let p = if self.eat(":") { self.pat()? } else { Pat::Bind(f.clone()) };
                fs.push((f, p));
                if !self.eat(",") {
                    self.expect("}")?;
                    break;
                }
            }
            return Ok(Pat::Struct(name, fs, rest));
        }
        if self.eat("@") {
            return Err(self.err("@ bindings are not supported yet"));
        }
        // a bare path or an uppercase name is a unit variant / const (None, Color::Red), else a binding
        if name.contains("::") || name.chars().next().map_or(false, |c| c.is_ascii_uppercase()) {
            return Ok(Pat::Variant(name, vec![]));
        }
        Ok(Pat::Bind(name))
    }

    fn block(&mut self) -> R<Block> {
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
            if self.eat_kw("let") {
                let pat = self.pat()?;
                let t = if self.eat(":") { Some(self.ty()?) } else { None };
                let init = if self.eat("=") { Some(self.expr()?) } else { None };
                if self.is_kw("else") {
                    return Err(self.err("let-else is not supported yet"));
                }
                self.expect(";")?;
                stmts.push(Stmt::Let(pat, t, init));
                continue;
            }
            if self.is_kw("fn") || self.is_kw("struct") || self.is_kw("enum") {
                return Err(self.err("items inside functions are not supported yet"));
            }
            let block_like = self.is_kw("if") || self.is_kw("while") || self.is_kw("loop") || self.is_kw("for") || self.is_kw("match") || self.is("{");
            let e = self.expr()?;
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
        Ok(Block { stmts, tail })
    }

    pub fn expr(&mut self) -> R<Expr> {
        self.assign()
    }

    fn assign(&mut self) -> R<Expr> {
        let l = self.range()?;
        for op in ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="] {
            if self.is(op) {
                self.i += 1;
                let r = self.assign()?;
                let op: &'static str = PUNCT.iter().find(|p| **p == op).unwrap();
                return Ok(Expr::Assign(op, Box::new(l), Box::new(r)));
            }
        }
        Ok(l)
    }

    fn range(&mut self) -> R<Expr> {
        let l = self.binary(0)?;
        if self.is("..") || self.is("..=") {
            let incl = self.is("..=");
            self.i += 1;
            let r = self.binary(0)?;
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
            let m = self.eat_kw("mut");
            return Ok(Expr::Ref(m, Box::new(self.unary()?)));
        }
        if self.eat("&&") {
            let m = self.eat_kw("mut");
            return Ok(Expr::Ref(false, Box::new(Expr::Ref(m, Box::new(self.unary()?)))));
        }
        self.postfix()
    }

    fn postfix(&mut self) -> R<Expr> {
        let mut e = self.primary()?;
        loop {
            if self.eat(".") {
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
                if self.is("::") {
                    return Err(self.err("turbofish is not supported yet"));
                }
                if self.is("(") {
                    let a = self.args()?;
                    e = Expr::MCall(Box::new(e), n, a);
                } else {
                    e = Expr::Field(Box::new(e), n);
                }
            } else if self.is("[") {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let ix = self.expr()?;
                self.no_struct = saved;
                self.expect("]")?;
                e = Expr::Index(Box::new(e), Box::new(ix));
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
            a.push(self.expr()?);
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        self.no_struct = saved;
        Ok(a)
    }

    fn cond(&mut self) -> R<Expr> {
        let saved = self.no_struct;
        self.no_struct = true;
        let e = self.expr();
        self.no_struct = saved;
        e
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
            Tok::Str(s) => {
                self.i += 1;
                Ok(Expr::Str(s))
            }
            Tok::P("(") => {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let mut v = Vec::new();
                let mut trailing = false;
                while !self.eat(")") {
                    v.push(self.expr()?);
                    trailing = false;
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                    trailing = true;
                }
                self.no_struct = saved;
                Ok(match v.len() {
                    0 => Expr::Block(Block { stmts: vec![], tail: None }),
                    1 if !trailing => v.pop().unwrap(),
                    _ => Expr::Tuple(v),
                })
            }
            Tok::P("[") => {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let first = if self.is("]") { None } else { Some(self.expr()?) };
                if let Some(f) = &first {
                    if self.eat(";") {
                        let n = match self.peek().clone() {
                            Tok::Int(s) => s.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().map_err(|_| self.err("bad length"))?,
                            Tok::Ident(s) => *self.consts.get(&s).ok_or_else(|| self.err("repeat length must be a literal or a const"))?,
                            _ => return Err(self.err("expected repeat length")),
                        };
                        self.i += 1;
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
                    v.push(self.expr()?);
                    if !self.eat(",") {
                        self.expect("]")?;
                        break;
                    }
                }
                self.no_struct = saved;
                Ok(Expr::Array(v))
            }
            Tok::P("{") => Ok(Expr::Block(self.block()?)),
            Tok::P("|") | Tok::P("||") => Err(self.err("closures are not supported yet")),
            Tok::Ident(s) => {
                self.i += 1;
                match s.as_str() {
                    "true" => return Ok(Expr::Bool(true)),
                    "false" => return Ok(Expr::Bool(false)),
                    "if" => {
                        if self.eat_kw("let") {
                            let p = self.pat()?;
                            self.expect("=")?;
                            let e = self.cond()?;
                            let t = self.block()?;
                            let el = self.else_part()?;
                            return Ok(Expr::IfLet(p, Box::new(e), t, el));
                        }
                        let c = self.cond()?;
                        let t = self.block()?;
                        let e = self.else_part()?;
                        return Ok(Expr::If(Box::new(c), t, e));
                    }
                    "while" => {
                        if self.eat_kw("let") {
                            let p = self.pat()?;
                            self.expect("=")?;
                            let e = self.cond()?;
                            return Ok(Expr::WhileLet(p, Box::new(e), self.block()?));
                        }
                        let c = self.cond()?;
                        return Ok(Expr::While(Box::new(c), self.block()?));
                    }
                    "for" => {
                        let p = self.pat()?;
                        if !self.eat_kw("in") {
                            return Err(self.err("expected `in`"));
                        }
                        let it = self.cond()?;
                        return Ok(Expr::For(p, Box::new(it), self.block()?));
                    }
                    "loop" => return Ok(Expr::Loop(self.block()?)),
                    "match" => {
                        let scrut = self.cond()?;
                        self.expect("{")?;
                        let mut arms = Vec::new();
                        while !self.eat("}") {
                            let p = self.pat()?;
                            let guard = if self.eat_kw("if") { Some(self.expr()?) } else { None };
                            self.expect("=>")?;
                            let body = self.expr()?;
                            let blocky = matches!(body, Expr::Block(_) | Expr::If(..) | Expr::Match(..) | Expr::Loop(_) | Expr::While(..) | Expr::For(..) | Expr::IfLet(..));
                            arms.push((p, guard, body));
                            if !self.eat(",") && !blocky && !self.is("}") {
                                return Err(self.err("expected ',' after match arm"));
                            }
                        }
                        return Ok(Expr::Match(Box::new(scrut), arms));
                    }
                    "break" => {
                        if !(self.is(";") || self.is("}") || self.is(",")) {
                            return Err(self.err("break with a value or label is not supported yet"));
                        }
                        return Ok(Expr::Break);
                    }
                    "continue" => return Ok(Expr::Continue),
                    "return" => {
                        if self.is(";") || self.is("}") || self.is(",") {
                            return Ok(Expr::Return(None));
                        }
                        return Ok(Expr::Return(Some(Box::new(self.expr()?))));
                    }
                    "move" | "async" | "unsafe" => return Err(self.err(&format!("`{}` is not supported yet", s))),
                    _ => {}
                }
                if self.is("!") {
                    self.i += 1;
                    let (fmt, a) = self.macro_args()?;
                    return Ok(match s.as_str() {
                        "println" => Expr::Print(1, fmt.unwrap_or_default(), a),
                        "print" => Expr::Print(0, fmt.unwrap_or_default(), a),
                        "eprint" => Expr::Print(2, fmt.unwrap_or_default(), a),
                        "eprintln" => Expr::Print(3, fmt.unwrap_or_default(), a),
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
                let mut name = if s == "Self" { self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))? } else { s };
                while self.eat("::") {
                    if self.is("<") {
                        return Err(self.err("turbofish is not supported yet"));
                    }
                    let m = self.ident()?;
                    name = format!("{}::{}", name, m);
                }
                if self.is("(") {
                    let a = self.args()?;
                    return Ok(Expr::Call(name, a));
                }
                if self.is("{") && !self.no_struct && name.rsplit("::").next().unwrap().chars().next().map_or(false, |c| c.is_ascii_uppercase()) {
                    self.i += 1;
                    let mut fs = Vec::new();
                    while !self.eat("}") {
                        if self.is("..") {
                            return Err(self.err("struct update syntax is not supported yet"));
                        }
                        let f = match self.peek().clone() {
                            Tok::Int(k) => {
                                self.i += 1;
                                k
                            }
                            _ => self.ident()?,
                        };
                        let v = if self.eat(":") { self.expr()? } else { Expr::Var(f.clone()) };
                        fs.push((f, v));
                        if !self.eat(",") {
                            self.expect("}")?;
                            break;
                        }
                    }
                    return Ok(Expr::StructLit(name, fs));
                }
                Ok(Expr::Var(name))
            }
            _ => Err(self.err("expected an expression")),
        }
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
