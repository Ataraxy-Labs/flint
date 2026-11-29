// lazy iterator objects: infinite sources, items computed on demand and in order, user iterators under adapters
fn evens() -> impl Iterator<Item = u64> {
    (0..).filter(|x| x % 2 == 0)
}
fn scaled(k: i32) -> Box<dyn Iterator<Item = i32>> {
    Box::new((1..).map(move |x| x * k))
}
fn sum_first(it: &mut dyn Iterator<Item = i32>, n: usize) -> i32 {
    let mut s = 0;
    for _ in 0..n { s += it.next().unwrap(); }
    s
}
struct Nat(u32);
impl Iterator for Nat { type Item = u32; fn next(&mut self) -> Option<u32> { self.0 += 1; Some(self.0) } }
fn sq() -> impl Iterator<Item = u32> { Nat(0).map(|x| x * x) }
fn main() {
    let mut q = sq();
    println!("{:?} {:?}", q.next(), q.next());
    let v2: Vec<u32> = sq().take_while(|&x| x < 30).collect();
    println!("{:?}", v2);
    let mut e = evens();
    println!("{:?} {:?} {:?}", e.next(), e.next(), e.next());
    let v: Vec<u64> = evens().skip(2).take(3).collect();
    println!("{:?}", v);
    let mut s = scaled(3);
    println!("{}", sum_first(&mut *s, 4));
    let it = vec![1, 2, 3].into_iter().map(|x| { println!("map {}", x); x * 10 });
    println!("built");
    for x in it { println!("got {}", x); }
    let mut fib = std::iter::successors(Some((0u64, 1u64)), |&(a, b)| Some((b, a + b))).map(|p| p.0);
    let f: Vec<u64> = fib.by_ref().take(10).collect();
    println!("{:?}", f);
    let mut c = 0;
    let mut g = std::iter::from_fn(move || { c += 1; if c < 4 { Some(c) } else { None } });
    println!("{:?} {:?}", g.next(), g.next());
    let z: Vec<(usize, char)> = "abc".chars().cycle().enumerate().take(5).collect();
    println!("{:?}", z);
    let w = std::iter::repeat(7).zip(1..4);
    let w: Vec<(i32, i32)> = w.collect();
    println!("{:?}", w);
}
