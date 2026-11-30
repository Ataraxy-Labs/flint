pub struct AsciiSet { mask: [u32; 4] }
impl AsciiSet {
    pub const fn contains(&self, byte: u8) -> bool {
        let chunk = self.mask[byte as usize / 32];
        let mask = 1 << (byte as usize % 32);
        (chunk & mask) != 0
    }
}
pub const CONTROLS: &AsciiSet = &AsciiSet { mask: [!0_u32, 0, 0, 1 << (0x7F_u32 % 32)] };
fn main() {
    let a = [0u8; CONTROLS.contains(0x00) as usize];
    let b = [0u8; !CONTROLS.contains(0x20) as usize + 1];
    println!("{} {} {}", a.len(), b.len(), CONTROLS.contains(0x7F));
}
