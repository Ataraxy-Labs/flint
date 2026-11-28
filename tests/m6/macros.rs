macro_rules! square { ($x:expr) => { $x * $x }; }
macro_rules! max_of {
    ($x:expr) => { $x };
    ($x:expr, $($rest:expr),+) => { { let a = $x; let b = max_of!($($rest),+); if a > b { a } else { b } } };
}
macro_rules! hashmap {
    ($($k:expr => $v:expr),* $(,)?) => {{
        let mut m = std::collections::BTreeMap::new();
        $( m.insert($k, $v); )*
        m
    }};
}
macro_rules! make_point {
    ($name:ident, $t:ty) => {
        #[derive(Debug)]
        struct $name { x: $t, y: $t }
        impl $name { fn sum(&self) -> $t { self.x + self.y } }
    };
}
make_point!(PointI, i64);
make_point!(PointF, f64);
macro_rules! count { () => { 0usize }; ($head:tt $($tail:tt)*) => { 1usize + count!($($tail)*) }; }
fn main() {
    println!("{} {}", square!(7), square!(2 + 3));
    println!("{}", max_of!(3, 9, 4, 1));
    let m = hashmap! { "one" => 1, "two" => 2, "three" => 3, };
    println!("{:?}", m);
    let p = PointI { x: 2, y: 5 };
    let q = PointF { x: 1.5, y: 2.25 };
    println!("{:?} {} {:?} {}", p, p.sum(), q, q.sum());
    println!("{}", count!(a b c d e));
}
