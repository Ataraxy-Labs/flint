use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
struct Point { x: i32, y: i32 }

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Shape { Unit, Circle(u32), Rect { w: u32, h: u32 } }

#[derive(Debug, Clone, PartialEq, Default)]
struct Wrap(String, Vec<u8>);

#[derive(Debug, Clone, Default, PartialEq)]
struct Gen<T> { v: T, n: Option<T> }

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Color { Red, Green, Blue }

#[derive(Debug)]
struct Many { a: u8, b: u8, c: u8, d: u8, e: u8, f: u8 }

struct Disp(i32);
impl fmt::Display for Disp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "<{}>", self.0) }
}

fn main() {
    let p = Point { x: 1, y: 2 };
    let q = p;
    println!("{:?} {} {}", p, p == q, p < Point { x: 1, y: 3 });
    println!("{:?}", p.cmp(&Point { x: 0, y: 9 }));
    let s = vec![Shape::Rect { w: 2, h: 3 }, Shape::Unit, Shape::Circle(4)];
    let mut t = s.clone();
    t.sort();
    println!("{:?} {:?}", s, t);
    println!("{}", s[0] == Shape::Rect { w: 2, h: 3 });
    println!("{:?} {:?}", Wrap::default(), Wrap("a".to_string(), vec![1]).clone());
    let g: Gen<i32> = Gen::default();
    println!("{:?} {}", g, g == Gen { v: 0, n: None });
    let mut m = HashMap::new();
    m.insert(Color::Green, 3);
    m.insert(Color::Red, 1);
    println!("{:?} {:?}", m.get(&Color::Green), m.get(&Color::Blue));
    println!("{:?}", Many { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6 });
    println!("{} {}", Disp(5), format!("{:>6}|{:<4}|{:08.3}", "ab", 7, 3.14159));
    assert_eq!(p.x + 1, p.y, "math {}", 1);
    assert_ne!(Color::Red, Color::Blue);
    assert!(matches!(s[2], Shape::Circle(n) if n > 3));
    let r: Result<i32, String> = "12".parse::<i32>().map_err(|e| format!("{:?}", e));
    println!("{:?} {:#?}", r, Color::Blue);
    eprintln!("done");
}
