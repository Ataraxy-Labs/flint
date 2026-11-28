use std::marker::PhantomData;
struct Buf<const N: usize> { data: [u8; N] }
impl<const N: usize> Buf<N> {
    fn new() -> Self { Buf { data: [0; N] } }
    fn cap(&self) -> usize { N }
}
fn sum<const N: usize>(a: [i32; N]) -> i32 { let mut s = 0; for x in a { s += x; } s * N as i32 }
trait Shape { const SIDES: u32; const NAME: &'static str = "shape"; fn sides(&self) -> u32 { Self::SIDES } }
struct Tri; struct Sq;
impl Shape for Tri { const SIDES: u32 = 3; }
impl Shape for Sq { const SIDES: u32 = 4; const NAME: &'static str = "square"; }
fn total<T: Shape>(_x: &T) -> u32 { T::SIDES * 10 }
type Pair<T> = (T, T);
struct Tagged<T> { v: i32, _m: PhantomData<T> }
fn main() {
    let b: Buf<8> = Buf::new();
    println!("{} {}", b.cap(), b.data.len());
    println!("{} {}", sum([1, 2, 3]), sum([10, 20]));
    println!("{} {} {} {}", Tri.sides(), Sq.sides(), total(&Tri), Sq::NAME);
    let p: Pair<u8> = (1, 2);
    let t: Tagged<String> = Tagged { v: 5, _m: PhantomData };
    let big: i64 = 7i32.into();
    println!("{:?} {} {}", p, t.v, big);
}
