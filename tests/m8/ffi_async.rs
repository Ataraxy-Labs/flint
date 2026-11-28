use std::ffi::CString;
use std::os::raw::{c_char, c_int};
extern "C" {
    fn abs(x: c_int) -> c_int;
    fn strlen(s: *const c_char) -> usize;
    fn atoi(s: *const c_char) -> c_int;
}
async fn compute(x: i32) -> i32 { x * 2 }
async fn run() -> i32 { let a = compute(20).await; let b = compute(1).await; a + b }
fn main() {
    let s = CString::new("12345").unwrap();
    unsafe { println!("{} {} {}", abs(-42), strlen(s.as_ptr()), atoi(s.as_ptr()) + 1); }
    let r = futures_like(run());
    println!("async {}", r);
}
fn futures_like(x: i32) -> i32 { x }
