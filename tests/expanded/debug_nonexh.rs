use std::fmt;
struct A { x: i32 }
struct B;
impl fmt::Debug for A {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.debug_struct("A").field("x", &self.x).finish_non_exhaustive() }
}
impl fmt::Debug for B {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.debug_struct("B").finish_non_exhaustive() }
}
fn main() { println!("{:?} {:?}", A { x: 3 }, B); }
