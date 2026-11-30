#[derive(Debug, Clone, Copy)]
struct V(i32, i32);
impl std::ops::AddAssign<Self> for V {
    fn add_assign(&mut self, o: Self) { self.0 += o.0; self.1 += o.1; }
}
impl PartialEq<Self> for V {
    fn eq(&self, o: &Self) -> bool { self.0 == o.0 && self.1 == o.1 }
}
fn main() {
    let mut a = V(1, 2);
    a += V(3, 4);
    println!("{:?} {}", a, a == V(4, 6));
}
