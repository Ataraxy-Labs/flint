fn double(x: i32) -> i32 { x * 2 }
fn square(x: i32) -> i32 { x * x }
fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
fn make_adder(n: i32) -> impl Fn(i32) -> i32 { move |x| x + n }
fn make_counter() -> Box<dyn FnMut() -> u32> { let mut c = 0; Box::new(move || { c += 1; c }) }
fn compose(f: Box<dyn Fn(i32) -> i32>, g: Box<dyn Fn(i32) -> i32>) -> Box<dyn Fn(i32) -> i32> { Box::new(move |x| g(f(x))) }
struct Button { label: String, on_click: Box<dyn Fn(&str) -> String> }
#[derive(Debug, Clone, Copy, PartialEq)]
enum Color { Red = 1, Green = 4, Blue }
trait Doubled { fn doubled(&self) -> Self; }
impl Doubled for i32 { fn doubled(&self) -> i32 { self * 2 } }
impl Doubled for String { fn doubled(&self) -> String { format!("{}{}", self, self) } }
trait Describe { fn describe(&self) -> String; }
impl<T: std::fmt::Debug> Describe for Vec<T> { fn describe(&self) -> String { format!("{} items: {:?}", self.len(), self) } }
fn run(op: &dyn Fn(i32, i32) -> i32) -> i32 { op(6, 7) }
fn main() {
    let ops: Vec<fn(i32) -> i32> = vec![double, square, double];
    let results: Vec<i32> = ops.iter().map(|f| f(5)).collect();
    println!("{:?} {} {}", results, apply(square, 9), apply(|x| x - 1, 9));
    let add5 = make_adder(5);
    println!("{} {}", add5(10), make_adder(-3)(3));
    let mut next = make_counter();
    next(); next();
    println!("counter {}", next());
    let both = compose(Box::new(double), Box::new(move |x| x + 100));
    println!("{}", both(4));
    let b = Button { label: "ok".to_string(), on_click: Box::new(|who| format!("clicked by {}", who)) };
    println!("{}: {}", b.label, (b.on_click)("ann"));
    let table: Vec<Box<dyn Fn(i32) -> i32>> = vec![Box::new(|x| x + 1), Box::new(double), Box::new(make_adder(10))];
    println!("{:?}", table.iter().map(|f| f(1)).collect::<Vec<i32>>());
    println!("{}", run(&|a, b| a * b));
    println!("{} {} {} {:?}", Color::Red as i32, Color::Green as i32, Color::Blue as i32, Color::Blue);
    println!("{} {} {}", 21.doubled(), String::from("ab").doubled(), vec![1, 2].describe());
    fn helper(x: i32) -> i32 { x + 1000 }
    struct Local { v: i32 }
    let l = Local { v: helper(1) };
    println!("{}", l.v);
}
