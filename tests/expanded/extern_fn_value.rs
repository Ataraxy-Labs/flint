extern "C" {
    fn abs(x: i32) -> i32;
}
fn twice(x: i32) -> i32 { x * 2 }
struct F(unsafe extern "C" fn(i32) -> i32);
impl F {
    const unsafe fn from_raw(f: unsafe extern "C" fn(i32) -> i32) -> Self { Self(f) }
    fn into_raw(self) -> unsafe extern "C" fn(i32) -> i32 { self.0 }
}
const G: F = unsafe { F::from_raw(abs) };
static H: fn(i32) -> i32 = twice;
fn main() {
    let f = G.into_raw();
    println!("{} {}", unsafe { f(-5) }, H(4));
    let p: unsafe extern "C" fn(i32) -> i32 = abs;
    println!("{}", unsafe { p(-7) });
}
