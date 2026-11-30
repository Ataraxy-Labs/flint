use std::sync::atomic::{AtomicPtr, AtomicU8, AtomicUsize, Ordering};
static N: AtomicUsize = AtomicUsize::new(5);
fn main() {
    let mut x = 7i32;
    let p = AtomicPtr::new(&mut x as *mut i32);
    let q = p.load(Ordering::Relaxed);
    let a = AtomicU8::new(3);
    let r1 = a.compare_exchange(3, 9, Ordering::SeqCst, Ordering::Relaxed);
    let r2 = a.compare_exchange(3, 1, Ordering::SeqCst, Ordering::Relaxed);
    N.fetch_max(11, Ordering::SeqCst);
    let mut buf = [0u8; 6];
    let src = [1u8, 2, 3];
    unsafe {
        std::ptr::copy_nonoverlapping(src.as_ptr(), buf.as_mut_ptr().add(1), 3);
        std::ptr::write_bytes(buf.as_mut_ptr().add(4), 9, 2);
    }
    std::sync::atomic::compiler_fence(Ordering::SeqCst);
    println!("{} {:?} {:?} {} {:?}", unsafe { *q }, r1, r2, N.load(Ordering::SeqCst), buf);
}
