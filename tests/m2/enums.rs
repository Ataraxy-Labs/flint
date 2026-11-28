#[derive(Debug, Clone, Copy, PartialEq)]
enum Shape { Circle(f64), Rect { w: f64, h: f64 }, Empty }

#[derive(Debug, Clone, Copy, PartialEq)]
enum Dir { North, East, South, West }

impl Dir {
    fn turn(self) -> Dir {
        match self { Dir::North => Dir::East, Dir::East => Dir::South, Dir::South => Dir::West, Dir::West => Dir::North }
    }
}

impl Shape {
    fn area(&self) -> f64 {
        match self {
            Shape::Circle(r) => 3.0 * r * r,
            Shape::Rect { w, h } => w * h,
            Shape::Empty => 0.0,
        }
    }
}

fn classify(n: i32) -> &'static str {
    match n {
        i32::MIN..=-1 => "negative",
        0 => "zero",
        1 | 2 | 3 => "small",
        4..=9 => "medium",
        x if x % 2 == 0 => "big even",
        _ => "big odd",
    }
}

fn div(a: i64, b: i64) -> Result<i64, &'static str> {
    if b == 0 { return Err("division by zero"); }
    Ok(a / b)
}

fn calc(a: i64, b: i64, c: i64) -> Result<i64, &'static str> {
    let x = div(a, b)?;
    let y = div(x, c)?;
    Ok(x + y)
}

fn find(xs: [i32; 6], want: i32) -> Option<usize> {
    for (i, x) in xs.iter().enumerate() {
        if *x == want { return Some(i); }
    }
    None
}

fn main() {
    let shapes = [Shape::Circle(2.0), Shape::Rect { w: 3.0, h: 4.5 }, Shape::Empty];
    for s in shapes.iter() {
        println!("{:?} has area {:.2}", s, s.area());
    }
    let mut d = Dir::North;
    for _ in 0..5 { d = d.turn(); }
    println!("after 5 turns: {:?}, is east: {}", d, d == Dir::East);
    for n in [-5, 0, 2, 7, 12, 13] { println!("{} is {}", n, classify(n)); }
    println!("{:?} {:?} {:?}", calc(100, 5, 2), calc(1, 0, 2), calc(9, 3, 0));
    let xs = [4, 8, 15, 16, 23, 42];
    match find(xs, 16) { Some(i) => println!("found at {}", i), None => println!("missing") }
    if let Some(i) = find(xs, 99) { println!("found {}", i); } else { println!("99 missing"); }
    println!("{:?} {:?}", find(xs, 42), find(xs, 7).is_none());
    let pair = (3, "three");
    let (num, word) = pair;
    println!("{num} is spelled {word}, tuple {:?}", pair);
    let mut stack = [0i32; 4];
    let mut top = 0usize;
    for v in 1..=4 { stack[top] = v * v; top += 1; }
    let mut total = 0;
    while let Some(v) = if top > 0 { top -= 1; Some(stack[top]) } else { None } { total += v; }
    println!("stack total {}", total);
}
