use std::error::Error;
use std::fmt;

struct Fib { a: u64, b: u64 }
impl Iterator for Fib {
    type Item = u64;
    fn next(&mut self) -> Option<u64> { let r = self.a; self.a = self.b; self.b += r; Some(r) }
}
struct Countdown(u32);
impl Iterator for Countdown {
    type Item = u32;
    fn next(&mut self) -> Option<u32> { if self.0 == 0 { None } else { self.0 -= 1; Some(self.0 + 1) } }
}
fn fib() -> Fib { Fib { a: 0, b: 1 } }

#[derive(Debug)]
struct Celsius(f64);
#[derive(Debug)]
struct Fahrenheit(f64);
impl From<Celsius> for Fahrenheit { fn from(c: Celsius) -> Self { Fahrenheit(c.0 * 9.0 / 5.0 + 32.0) } }

#[derive(Debug)]
enum AppError { Parse(String), Negative(i64) }
impl fmt::Display for AppError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self { AppError::Parse(s) => write!(f, "cannot parse {:?}", s), AppError::Negative(n) => write!(f, "{} is negative", n) }
    }
}
impl Error for AppError {}
impl From<std::num::ParseIntError> for AppError { fn from(_: std::num::ParseIntError) -> Self { AppError::Parse(String::from("input")) } }

fn parse_pos(s: &str) -> Result<i64, AppError> {
    let n: i64 = s.trim().parse()?;
    if n < 0 { return Err(AppError::Negative(n)); }
    Ok(n)
}

fn total(xs: &[&str]) -> Result<i64, Box<dyn Error>> {
    let mut t = 0;
    for x in xs { t += parse_pos(x)?; }
    if t > 100 { return Err("total too large".into()); }
    Ok(t)
}

fn main() -> Result<(), Box<dyn Error>> {
    for x in Countdown(3) { print!("{} ", x); }
    println!("liftoff");
    let small: Vec<u64> = fib().take(10).collect();
    let even_sum: u64 = fib().take(30).filter(|x| x % 2 == 0).sum();
    println!("{:?} {}", small, even_sum);
    let f: Fahrenheit = Celsius(100.0).into();
    println!("{:?} {:?}", f, Fahrenheit::from(Celsius(-40.0)));
    println!("{:?} {:?}", parse_pos("42"), parse_pos("-3").map_err(|e| e.to_string()));
    match parse_pos("x1") { Err(e) => println!("error: {}", e), Ok(v) => println!("{}", v) }
    println!("{}", total(&["1", "2", "3"])?);
    match total(&["60", "70"]) { Err(e) => println!("failed: {}", e), Ok(v) => println!("{}", v) }
    match total(&["5", "-1"]) { Err(e) => println!("failed: {}", e), Ok(v) => println!("{}", v) }
    let last = total(&["7", "oops"])?;
    println!("unreachable {}", last);
    Ok(())
}
