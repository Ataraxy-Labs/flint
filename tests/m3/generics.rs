use std::fmt;

#[derive(Debug, Clone, PartialEq)]
struct Stack<T> { items: Vec<T> }

impl<T: Clone + std::fmt::Debug> Stack<T> {
    fn new() -> Self { Stack { items: Vec::new() } }
    fn push(&mut self, x: T) { self.items.push(x); }
    fn pop(&mut self) -> Option<T> { self.items.pop() }
    fn peek(&self) -> Option<&T> { self.items.last() }
    fn len(&self) -> usize { self.items.len() }
    fn is_empty(&self) -> bool { self.items.is_empty() }
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Pair<A, B> { a: A, b: B }

impl<A: Copy, B: Copy> Pair<A, B> {
    fn swap(&self) -> Pair<B, A> { Pair { a: self.b, b: self.a } }
}

fn largest<T: PartialOrd + Copy>(xs: &[T]) -> T {
    let mut m = xs[0];
    for &x in xs { if x > m { m = x; } }
    m
}

fn first_or<T: Clone>(xs: &Vec<T>, d: T) -> T {
    match xs.first() { Some(x) => x.clone(), None => d }
}

trait Shape {
    fn area(&self) -> f64;
    fn name(&self) -> String { String::from("shape") }
    fn describe(&self) -> String { format!("{} with area {:.2}", self.name(), self.area()) }
}

struct Circle { r: f64 }
struct Square { s: f64 }

impl Shape for Circle {
    fn area(&self) -> f64 { 3.14159 * self.r * self.r }
    fn name(&self) -> String { String::from("circle") }
}
impl Shape for Square {
    fn area(&self) -> f64 { self.s * self.s }
}

fn total_area<T: Shape>(shapes: &[T]) -> f64 {
    shapes.iter().map(|s| s.area()).sum()
}

struct Point { x: i32, y: i32 }
impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "({}, {})", self.x, self.y) }
}

#[derive(Debug)]
enum Tree { Leaf(i32), Node(Box<Tree>, Box<Tree>) }

fn sum_tree(t: &Tree) -> i32 {
    match t { Tree::Leaf(v) => *v, Tree::Node(l, r) => sum_tree(l) + sum_tree(r) }
}

fn depth(t: &Tree) -> usize {
    match t { Tree::Leaf(_) => 1, Tree::Node(l, r) => 1 + depth(l).max(depth(r)) }
}

fn main() {
    let mut s: Stack<i32> = Stack::new();
    for i in 1..=5 { s.push(i * 10); }
    println!("len {} peek {:?}", s.len(), s.peek());
    let top = s.pop();
    println!("pop {:?} empty {}", top, s.is_empty());
    let mut names = Stack::new();
    names.push(String::from("a"));
    names.push(String::from("b"));
    println!("{:?}", names);
    let p = Pair { a: 1, b: 'x' };
    println!("{:?} -> {:?}", p, p.swap());
    println!("{} {} {}", largest(&[3, 9, 2]), largest(&[1.5, 0.5]), largest(&['q', 'z', 'a']));
    println!("{} {}", first_or(&vec![7, 8], 0), first_or(&Vec::new(), 42));
    let cs = vec![Circle { r: 1.0 }, Circle { r: 2.0 }];
    let sq = Square { s: 3.0 };
    println!("{:.3} | {} | {}", total_area(&cs), sq.describe(), cs[0].describe());
    let pt = Point { x: 3, y: -4 };
    println!("point {} and {:>10}|", pt, pt.to_string());
    let t = Tree::Node(Box::new(Tree::Leaf(1)), Box::new(Tree::Node(Box::new(Tree::Leaf(2)), Box::new(Tree::Leaf(3)))));
    println!("sum {} depth {} {:?}", sum_tree(&t), depth(&t), t);
}
