mod geo;
mod util {
    pub fn double(x: i32) -> i32 { x * 2 }
    pub mod deep { pub fn triple(x: i32) -> i32 { super::double(x) + x } }
}
use geo::shapes::{Shape, area};
fn main() {
    let s = vec![geo::shapes::Shape::Circle(geo::unit()), Shape::Rect(2.0, 3.0)];
    for x in &s { println!("{:?} -> {}", x, area(x)); }
    println!("{} {}", util::double(4), util::deep::triple(5));
    println!("{}", crate::util::double(10));
}
