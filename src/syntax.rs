// Lexer, AST and parser for flint's Rust subset.

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Ident(String),
    Int(String),
    Float(String),
    Str(String),
    P(&'static str),
    Eof,
}

const PUNCT: &[&str] = &[
    "<<=", ">>=", "...", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "<<", ">>", "..", "+", "-", "*", "/", "%", "=", "<", ">", "!", "&", "|", "^", "(", ")", "{",
    "}", "[", "]", ",", ";", ":", ".", "#", "?", "@",
];

pub struct Lexed {
    pub toks: Vec<Tok>,
    pub pos: Vec<usize>, // byte offset of each token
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
            let mut float = false;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || (b[i] == b'.' && !float && i + 1 < b.len() && b[i + 1].is_ascii_digit())) {
                if b[i] == b'.' {
                    float = true;
                }
                i += 1;
            }
            let t = src[s..i].replace('_', "");
            if float || t.ends_with("f64") || t.ends_with("f32") {
                toks.push(Tok::Float(t));
            } else {
                toks.push(Tok::Int(t));
            }
        } else if c == b'"' {
            i += 1;
            let mut s = String::new();
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 1;
                    s.push(match b[i] {
                        b'n' => '\n',
                        b't' => '\t',
                        b'\\' => '\\',
                        b'"' => '"',
                        b'0' => '\0',
                        o => o as char,
                    });
                } else {
                    s.push(b[i] as char);
                }
                i += 1;
            }
            i += 1;
            toks.push(Tok::Str(s));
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
    Int(&'static str), // i8 .. u64, isize, usize
    Float(&'static str),
    Bool,
    Unit,
    Named(String),
    Ref(Box<Ty>, bool),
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
pub enum Expr {
    Int(String),
    Float(String),
    Bool(bool),
    Var(String),
    Bin(&'static str, Box<Expr>, Box<Expr>),
    Un(&'static str, Box<Expr>),
    Call(String, Vec<Expr>),
    MCall(Box<Expr>, String, Vec<Expr>),
    Field(Box<Expr>, String),
    StructLit(String, Vec<(String, Expr)>),
    Assign(&'static str, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    While(Box<Expr>, Block),
    Loop(Block),
    Block(Block),
    Break,
    Continue,
    Return(Option<Box<Expr>>),
    Ref(bool, Box<Expr>),
    Deref(Box<Expr>),
    Cast(Box<Expr>, Ty),
    Print(bool, String, Vec<Expr>),
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let(String, Option<Ty>, Expr),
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
    pub name: String,          // "main", or "Point::len" for methods
    pub self_kind: Option<SelfKind>,
    pub owner: Option<String>, // impl type
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Block,
    pub src: (usize, usize), // byte range in the source, for fingerprinting
}

#[derive(Debug, Clone)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
}

pub struct Program {
    pub funcs: Vec<Func>,
    pub structs: Vec<Struct>,
}

pub struct Parser<'a> {
    t: &'a [Tok],
    pos: &'a [usize],
    i: usize,
    self_ty: Option<String>,
    no_struct: bool,
}

type R<T> = Result<T, String>;

pub fn parse(lx: &Lexed) -> R<Program> {
    let mut p = Parser { t: &lx.toks, pos: &lx.pos, i: 0, self_ty: None, no_struct: false };
    let (mut funcs, mut structs) = (Vec::new(), Vec::new());
    while p.peek() != &Tok::Eof {
        p.skip_attrs()?;
        p.eat_kw("pub");
        if p.is_kw("fn") {
            funcs.push(p.func(None)?);
        } else if p.is_kw("struct") {
            structs.push(p.strukt()?);
        } else if p.is_kw("impl") {
            p.i += 1;
            let ty = p.ident()?;
            p.expect("{")?;
            p.self_ty = Some(ty.clone());
            while !p.eat("}") {
                p.skip_attrs()?;
                p.eat_kw("pub");
                funcs.push(p.func(Some(ty.clone()))?);
            }
            p.self_ty = None;
        } else if p.is_kw("use") {
            while !p.eat(";") {
                p.i += 1;
            }
        } else {
            return Err(p.err("expected an item (fn, struct, impl)"));
        }
    }
    Ok(Program { funcs, structs })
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

    fn ty(&mut self) -> R<Ty> {
        if self.eat("&") {
            let m = self.eat_kw("mut");
            return Ok(Ty::Ref(Box::new(self.ty()?), m));
        }
        if self.eat("(") {
            self.expect(")")?;
            return Ok(Ty::Unit);
        }
        if self.eat("!") {
            return Ok(Ty::Never);
        }
        let n = self.ident()?;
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
            "Self" => Ty::Named(self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))?),
            _ => Ty::Named(n),
        })
    }

    fn strukt(&mut self) -> R<Struct> {
        self.i += 1;
        let name = self.ident()?;
        let mut fields = Vec::new();
        if self.eat(";") {
            return Ok(Struct { name, fields });
        }
        self.expect("{")?;
        while !self.eat("}") {
            self.skip_attrs()?;
            self.eat_kw("pub");
            let f = self.ident()?;
            self.expect(":")?;
            fields.push((f, self.ty()?));
            if !self.eat(",") {
                self.expect("}")?;
                break;
            }
        }
        Ok(Struct { name, fields })
    }

    fn func(&mut self, owner: Option<String>) -> R<Func> {
        let start = self.pos[self.i];
        if !self.eat_kw("fn") {
            return Err(self.err("expected fn"));
        }
        let base = self.ident()?;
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
            } else if self.is_kw("self") {
                self.i += 1;
                self_kind = Some(SelfKind::Value);
            } else {
                self.eat_kw("mut");
                let n = self.ident()?;
                self.expect(":")?;
                params.push((n, self.ty()?));
            }
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        let ret = if self.eat("->") { self.ty()? } else { Ty::Unit };
        let body = self.block()?;
        let end = self.pos[self.i];
        let name = match &owner {
            Some(o) => format!("{}::{}", o, base),
            None => base,
        };
        Ok(Func { name, self_kind, owner, params, ret, body, src: (start, end) })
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
            if self.eat_kw("let") {
                self.eat_kw("mut");
                let n = self.ident()?;
                let t = if self.eat(":") { Some(self.ty()?) } else { None };
                self.expect("=")?;
                let e = self.expr()?;
                self.expect(";")?;
                stmts.push(Stmt::Let(n, t, e));
                continue;
            }
            let block_like = self.is_kw("if") || self.is_kw("while") || self.is_kw("loop") || self.is("{");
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
        let l = self.binary(0)?;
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
            // `&&x` lexes as one token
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
                    _ => self.ident()?,
                };
                if self.is("(") {
                    let a = self.args()?;
                    e = Expr::MCall(Box::new(e), n, a);
                } else {
                    e = Expr::Field(Box::new(e), n);
                }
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
            Tok::P("(") => {
                self.i += 1;
                if self.eat(")") {
                    return Ok(Expr::Block(Block { stmts: vec![], tail: None }));
                }
                let saved = self.no_struct;
                self.no_struct = false;
                let e = self.expr()?;
                self.no_struct = saved;
                self.expect(")")?;
                Ok(e)
            }
            Tok::P("{") => Ok(Expr::Block(self.block()?)),
            Tok::Ident(s) => {
                self.i += 1;
                match s.as_str() {
                    "true" => return Ok(Expr::Bool(true)),
                    "false" => return Ok(Expr::Bool(false)),
                    "if" => {
                        let c = self.cond()?;
                        let t = self.block()?;
                        let e = if self.eat_kw("else") {
                            if self.is_kw("if") {
                                Some(Box::new(self.primary()?))
                            } else {
                                Some(Box::new(Expr::Block(self.block()?)))
                            }
                        } else {
                            None
                        };
                        return Ok(Expr::If(Box::new(c), t, e));
                    }
                    "while" => {
                        let c = self.cond()?;
                        return Ok(Expr::While(Box::new(c), self.block()?));
                    }
                    "loop" => return Ok(Expr::Loop(self.block()?)),
                    "break" => return Ok(Expr::Break),
                    "continue" => return Ok(Expr::Continue),
                    "return" => {
                        if self.is(";") || self.is("}") {
                            return Ok(Expr::Return(None));
                        }
                        return Ok(Expr::Return(Some(Box::new(self.expr()?))));
                    }
                    _ => {}
                }
                if (s == "println" || s == "print") && self.is("!") {
                    self.i += 1;
                    self.expect("(")?;
                    let fmt = match self.peek().clone() {
                        Tok::Str(f) => {
                            self.i += 1;
                            f
                        }
                        _ => String::new(),
                    };
                    let mut a = Vec::new();
                    while self.eat(",") {
                        if self.is(")") {
                            break;
                        }
                        a.push(self.expr()?);
                    }
                    self.expect(")")?;
                    return Ok(Expr::Print(s == "println", fmt, a));
                }
                let mut name = if s == "Self" { self.self_ty.clone().ok_or_else(|| self.err("Self outside impl"))? } else { s };
                if self.eat("::") {
                    let m = self.ident()?;
                    name = format!("{}::{}", name, m);
                }
                if self.is("(") {
                    let a = self.args()?;
                    return Ok(Expr::Call(name, a));
                }
                if self.is("{") && !self.no_struct && name.chars().next().map_or(false, |c| c.is_ascii_uppercase()) {
                    self.i += 1;
                    let mut fs = Vec::new();
                    while !self.eat("}") {
                        let f = self.ident()?;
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
}
