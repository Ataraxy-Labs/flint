trait Integer { const MAX_STR_LEN: usize; }
trait Sealed { type Buffer; fn zero() -> Self::Buffer; }
impl Integer for u128 { const MAX_STR_LEN: usize = u128::MAX.ilog10() as usize + 1; }
impl Integer for i8 { const MAX_STR_LEN: usize = i8::MAX.ilog10() as usize + 2; }
impl Sealed for u128 {
    type Buffer = [u8; Self::MAX_STR_LEN];
    fn zero() -> Self::Buffer { [0; Self::MAX_STR_LEN] }
}
struct B { bytes: [u8; i8::MAX_STR_LEN] }
fn main() {
    let b = B { bytes: [1; i8::MAX_STR_LEN] };
    println!("{} {} {}", <u128 as Sealed>::zero().len(), b.bytes.len(), u128::MAX_STR_LEN);
}
