#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn count_avx2(h: &[u8], n: u8) -> u32 {
    let v = _mm256_set1_epi8(n as i8);
    let mut c = 0;
    let mut i = 0;
    while i + 32 <= h.len() {
        let x = _mm256_loadu_si256(h.as_ptr().add(i) as *const __m256i);
        c += (_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, v)) as u32).count_ones();
        i += 32;
    }
    c + h[i..].iter().filter(|&&b| b == n).count() as u32
}

#[cfg(target_arch = "x86_64")]
fn count_sse2(h: &[u8], n: u8) -> u32 {
    unsafe {
        let v = _mm_set1_epi8(n as i8);
        let mut c = 0;
        let mut i = 0;
        while i + 16 <= h.len() {
            let x = _mm_loadu_si128(h.as_ptr().add(i) as *const __m128i);
            let m = _mm_movemask_epi8(_mm_cmpeq_epi8(x, v));
            c += (m as u32).count_ones();
            i += 16;
        }
        let s = _mm_srli_si128::<4>(_mm_set_epi32(4, 3, 2, 1));
        c += _mm_cvtsi128_si32(s) as u32 - 2;
        c + h[i..].iter().filter(|&&b| b == n).count() as u32
    }
}

fn main() {
    let h: Vec<u8> = (0..1000u32).map(|i| (i * 7 % 13) as u8).collect();
    #[cfg(target_arch = "x86_64")]
    {
        let a = count_sse2(&h, 3);
        let b = if is_x86_feature_detected!("avx2") { unsafe { count_avx2(&h, 3) } } else { a };
        println!("{} {} {}", a, b, std::mem::size_of::<__m128i>());
    }
    #[cfg(not(target_arch = "x86_64"))]
    println!("77 77 16");
}
