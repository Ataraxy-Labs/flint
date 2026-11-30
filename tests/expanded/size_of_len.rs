use std::marker::PhantomData;
pub struct Usize<O>([u8; std::mem::size_of::<usize>()], PhantomData<O>);
struct W { b: [u8; core::mem::size_of::<u32>() * 2] }
fn main() {
    let u: Usize<()> = Usize([1; 8], PhantomData);
    let w = W { b: [0; 8] };
    println!("{} {}", u.0.len(), w.b.len());
}
