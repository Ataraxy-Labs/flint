#[cfg(target_arch = "x86_64")]
fn add(a: u64, b: u64) -> u64 {
    let mut x = a;
    unsafe { std::arch::asm!("add {0}, {1}", inout(reg) x, in(reg) b, options(nostack, nomem)); }
    x
}
#[cfg(target_arch = "x86_64")]
fn low32(a: u64) -> u32 {
    let r: u32;
    unsafe { std::arch::asm!("mov {0:e}, {1:e}", out(reg) r, in(reg) a, options(pure, nomem, nostack)); }
    r
}
#[cfg(target_arch = "aarch64")]
fn add(a: u64, b: u64) -> u64 {
    let mut x = a;
    unsafe { std::arch::asm!("add {0}, {0}, {1}", inout(reg) x, in(reg) b, options(nostack, nomem)); }
    x
}
#[cfg(target_arch = "aarch64")]
fn low32(a: u64) -> u32 { a as u32 }
fn barrier<T>(v: &T) {
    unsafe { std::arch::asm!("/* {0} */", in(reg) v as *const T, options(readonly, preserves_flags, nostack)); }
}
fn main() {
    let v = 5u8;
    barrier(&v);
    println!("{} {}", add(40, 2), low32(0x1_0000_0007));
}
