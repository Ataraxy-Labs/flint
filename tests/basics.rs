#![allow(dead_code)]
struct Point { x: i64, y: i64 }
struct Rect { a: Point, b: Point }

impl Point {
    fn new(x: i64, y: i64) -> Self { Point { x, y } }
    fn len2(&self) -> i64 { self.x * self.x + self.y * self.y }
    fn shift(&mut self, d: i64) { self.x += d; self.y -= d; }
    fn add(self, o: Point) -> Point { Point { x: self.x + o.x, y: self.y + o.y } }
}

impl Rect {
    fn area(&self) -> i64 { (self.b.x - self.a.x) * (self.b.y - self.a.y) }
}

fn fib(n: u32) -> u64 { if n < 2 { n as u64 } else { fib(n - 1) + fib(n - 2) } }

fn collatz(mut n: u64) -> u32 {
    let mut steps = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        steps += 1;
    }
    steps
}

fn bump(v: &mut i32) { *v += 10; }

fn first_square_over(limit: i64) -> i64 {
    let mut i = 0;
    loop {
        if i * i > limit { return i; }
        i += 1;
    }
}

fn main() {
    let mut p = Point::new(3, 4);
    println!("len2 = {}", p.len2());
    p.shift(2);
    println!("shifted = ({}, {})", p.x, p.y);
    let q = p.add(Point::new(1, 1));
    println!("q = {} {}", q.x, q.y);
    let r = Rect { a: Point::new(0, 0), b: Point { x: 5, y: 7 } };
    println!("area {}", r.area());
    println!("fib(30) = {}", fib(30));
    println!("collatz(27) = {}", collatz(27));
    let mut v = 5;
    bump(&mut v);
    bump(&mut v);
    println!("v = {}", v);
    println!("sq {}", first_square_over(1000));
    let big: i64 = 1 << 40;
    let neg = -7 % 3;
    println!("big {} neg {} div {}", big, neg, -7 / 2);
    let f = 2.5 * 4.0;
    println!("f = {} half = {} bool = {}", f, 0.1 + 0.2, f > 9.0 && !false);
    let mut total: u64 = 0;
    let mut i = 0;
    while i < 1000 { if i % 3 == 0 || i % 5 == 0 { total += i as u64; } i += 1; }
    println!("euler1 {}", total);
    let x = { let a = 3; a * a };
    println!("block {} {{braces}}", x);
}
