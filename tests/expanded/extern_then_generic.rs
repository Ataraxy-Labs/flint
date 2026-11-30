#[allow(non_camel_case_types)]
type size_t = usize;
extern "C" {
    pub fn labs(x: i64) -> i64;
}
fn binary_search<T, F>(xs: &[T], mut pred: F) -> usize where F: FnMut(&T) -> bool {
    let (mut left, mut right) = (0, xs.len());
    while left < right {
        let mid = (left + right) / 2;
        if pred(&xs[mid]) { right = mid; } else { left = mid + 1; }
    }
    left
}
fn main() { println!("{} {}", binary_search(&[1, 3, 5, 7], |&x| x >= 5), unsafe { labs(-3) } as size_t); }
