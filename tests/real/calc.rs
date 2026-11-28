// A tokenizer and recursive-descent calculator.
#[derive(Debug, Clone, PartialEq)]
enum Token { Num(f64), Plus, Minus, Star, Slash, LParen, RParen }

#[derive(Debug)]
enum Expr {
    Num(f64),
    Neg(Box<Expr>),
    Bin(Box<Expr>, char, Box<Expr>),
}

fn tokenize(s: &str) -> Result<Vec<Token>, String> {
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < chars.len() {
        let c = chars[i];
        match c {
            ' ' => { i += 1; }
            '+' => { out.push(Token::Plus); i += 1; }
            '-' => { out.push(Token::Minus); i += 1; }
            '*' => { out.push(Token::Star); i += 1; }
            '/' => { out.push(Token::Slash); i += 1; }
            '(' => { out.push(Token::LParen); i += 1; }
            ')' => { out.push(Token::RParen); i += 1; }
            d if d.is_ascii_digit() || d == '.' => {
                let start = i;
                while i < chars.len() && (chars[i].is_ascii_digit() || chars[i] == '.') { i += 1; }
                let text: String = chars[start..i].iter().collect();
                out.push(Token::Num(text.parse().map_err(|_| format!("bad number {}", text))?));
            }
            other => return Err(format!("unexpected {:?}", other)),
        }
    }
    Ok(out)
}

struct Parser { toks: Vec<Token>, pos: usize }

impl Parser {
    fn peek(&self) -> Option<&Token> { self.toks.get(self.pos) }
    fn next(&mut self) -> Option<Token> { let t = self.toks.get(self.pos).cloned(); self.pos += 1; t }
    fn expr(&mut self) -> Result<Expr, String> {
        let mut lhs = self.term()?;
        while let Some(t) = self.peek() {
            let op = match t { Token::Plus => '+', Token::Minus => '-', _ => break };
            self.next();
            let rhs = self.term()?;
            lhs = Expr::Bin(Box::new(lhs), op, Box::new(rhs));
        }
        Ok(lhs)
    }
    fn term(&mut self) -> Result<Expr, String> {
        let mut lhs = self.factor()?;
        loop {
            let op = match self.peek() { Some(Token::Star) => '*', Some(Token::Slash) => '/', _ => break };
            self.next();
            let rhs = self.factor()?;
            lhs = Expr::Bin(Box::new(lhs), op, Box::new(rhs));
        }
        Ok(lhs)
    }
    fn factor(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Token::Num(n)) => Ok(Expr::Num(n)),
            Some(Token::Minus) => Ok(Expr::Neg(Box::new(self.factor()?))),
            Some(Token::LParen) => {
                let e = self.expr()?;
                match self.next() { Some(Token::RParen) => Ok(e), _ => Err("expected )".to_string()) }
            }
            t => Err(format!("unexpected token {:?}", t)),
        }
    }
}

fn eval(e: &Expr) -> f64 {
    match e {
        Expr::Num(n) => *n,
        Expr::Neg(x) => -eval(x),
        Expr::Bin(a, op, b) => {
            let (x, y) = (eval(a), eval(b));
            match op { '+' => x + y, '-' => x - y, '*' => x * y, '/' => x / y, _ => unreachable!() }
        }
    }
}

fn run(src: &str) -> Result<f64, String> {
    let toks = tokenize(src)?;
    let mut p = Parser { toks, pos: 0 };
    let e = p.expr()?;
    if p.pos != p.toks.len() { return Err(String::from("trailing input")); }
    Ok(eval(&e))
}

fn main() {
    for src in ["1 + 2 * 3", "(1 + 2) * 3", "-4 / (2 - 0.5)", "2 * (3 + 4) * 5 - 1", "1 +", "3 $ 4", "10 / 4"] {
        match run(src) {
            Ok(v) => println!("{:<22} = {}", src, v),
            Err(e) => println!("{:<22} ! {}", src, e),
        }
    }
}
