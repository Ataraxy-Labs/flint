use std::fmt;
use std::ops::{Add, Mul, Neg, Sub, AddAssign, Index};

#[derive(Debug, Clone, Copy, PartialEq)]
struct V2 { x: f64, y: f64 }

impl Add for V2 { type Output = V2; fn add(self, o: V2) -> V2 { V2 { x: self.x + o.x, y: self.y + o.y } } }
impl Sub for V2 { type Output = V2; fn sub(self, o: V2) -> V2 { V2 { x: self.x - o.x, y: self.y - o.y } } }
impl Mul<f64> for V2 { type Output = V2; fn mul(self, k: f64) -> V2 { V2 { x: self.x * k, y: self.y * k } } }
impl Neg for V2 { type Output = V2; fn neg(self) -> V2 { V2 { x: -self.x, y: -self.y } } }
impl AddAssign for V2 { fn add_assign(&mut self, o: V2) { self.x += o.x; self.y += o.y; } }
impl fmt::Display for V2 { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "<{}, {}>", self.x, self.y) } }

trait Animal {
    fn name(&self) -> String;
    fn sound(&self) -> String;
    fn speak(&self) -> String { format!("{} says {}", self.name(), self.sound()) }
}
struct Dog;
struct Cat { lives: u8 }
impl Animal for Dog { fn name(&self) -> String { "Dog".to_string() } fn sound(&self) -> String { "woof".into() } }
impl Animal for Cat {
    fn name(&self) -> String { format!("Cat({})", self.lives) }
    fn sound(&self) -> String { "meow".into() }
    fn speak(&self) -> String { format!("{} purrs", self.name()) }
}

struct Matrix { rows: usize, cols: usize, data: Vec<i32> }
impl Index<(usize, usize)> for Matrix {
    type Output = i32;
    fn index(&self, (r, c): (usize, usize)) -> &i32 { &self.data[r * self.cols + c] }
}

fn loudest(zoo: &[Box<dyn Animal>]) -> String {
    zoo.iter().map(|a| a.speak()).max_by_key(|s| s.len()).unwrap_or_default()
}

fn show_all(items: &[impl fmt::Display]) -> String {
    items.iter().map(|i| i.to_string()).collect::<Vec<String>>().join(" ")
}

fn describe(a: &dyn Animal) -> String { a.speak() }

fn main() {
    let a = V2 { x: 1.0, y: 2.0 };
    let b = V2 { x: 0.5, y: -1.0 };
    let mut c = a + b * 2.0 - -a;
    c += V2 { x: 10.0, y: 10.0 };
    println!("{} {} {:?} {}", a + b, c, -b, a == V2 { x: 1.0, y: 2.0 });
    let zoo: Vec<Box<dyn Animal>> = vec![Box::new(Dog), Box::new(Cat { lives: 9 }), Box::new(Dog)];
    for an in zoo.iter() { println!("{}", an.speak()); }
    println!("loudest: {}", loudest(&zoo));
    let cat = Cat { lives: 3 };
    println!("{} | {}", describe(&cat), describe(&Dog));
    let m = Matrix { rows: 2, cols: 3, data: vec![1, 2, 3, 4, 5, 6] };
    println!("m[1,2]={} m[0,1]={} rows {}", m[(1, 2)], m[(0, 1)], m.rows);
    println!("{}", show_all(&[a, b]));
}
