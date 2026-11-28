use std::ops::Mul;
#[derive(Debug, Clone, Copy, PartialEq)]
struct V(f64, f64);
impl Mul<f64> for V { type Output = V; fn mul(self, k: f64) -> V { V(self.0 * k, self.1 * k) } }
impl Mul<V> for V { type Output = f64; fn mul(self, o: V) -> f64 { self.0 * o.0 + self.1 * o.1 } }
trait Convert<T> { fn convert(&self) -> T; fn twice(&self) -> (T, T) { (self.convert(), self.convert()) } }
struct Meters(f64);
impl Convert<f64> for Meters { fn convert(&self) -> f64 { self.0 * 3.28 } }
impl Convert<String> for Meters { fn convert(&self) -> String { format!("{}m", self.0) } }
trait Container<T> { fn get(&self, i: usize) -> Option<&T>; fn first(&self) -> Option<&T> { self.get(0) } }
struct Stack<T> { items: Vec<T> }
impl<T> Container<T> for Stack<T> { fn get(&self, i: usize) -> Option<&T> { self.items.get(i) } }
fn main() {
    let v = V(1.0, 2.0);
    println!("{:?} {}", v * 3.0, v * V(3.0, 4.0));
    let m = Meters(10.0);
    let f: f64 = m.convert();
    let s: String = m.convert();
    println!("{} {}", f, s);
    let st = Stack { items: vec!['a', 'b'] };
    println!("{:?} {:?}", st.first(), st.get(5));
}
