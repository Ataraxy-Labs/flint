const STRUCT_VARIANT_ID: i128 = -1;
const fn id() -> i128 { 7 }
trait HasField<F, const V: i128, const N: u128> { fn n() -> u32; }
struct A;
impl HasField<(), { STRUCT_VARIANT_ID }, { 0 }> for (A,) { fn n() -> u32 { 1 } }
impl HasField<u8, { id() }, { 1 }> for A { fn n() -> u32 { 2 } }
fn main() { println!("{} {}", <(A,) as HasField<(), { STRUCT_VARIANT_ID }, { 0 }>>::n(), <A as HasField<u8, 7, 1>>::n()); }
