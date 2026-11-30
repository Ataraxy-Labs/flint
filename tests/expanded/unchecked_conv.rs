fn main() {
    let b = [104u8, 105, 33];
    let s = unsafe { std::str::from_utf8_unchecked(&b) };
    let c = unsafe { char::from_u32_unchecked(0x41) };
    println!("{} {} {}", s, s.len(), c);
}
