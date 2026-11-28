fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 { f(x) }
fn twice(f: impl Fn(i32) -> i32, x: i32) -> i32 { f(f(x)) }
fn compose_sum<F, G>(f: F, g: G, xs: &[i32]) -> i32 where F: Fn(i32) -> i32, G: Fn(i32) -> bool {
    xs.iter().map(|&x| f(x)).filter(|&y| g(y)).sum()
}
fn repeat_mut<F: FnMut()>(mut f: F, n: usize) { for _ in 0..n { f(); } }
fn find_first<T: Copy, P: Fn(&T) -> bool>(xs: &[T], p: P) -> Option<T> {
    for x in xs { if p(x) { return Some(*x); } }
    None
}
fn main() {
    let k = 10;
    println!("{} {}", apply(|x| x + k, 5), twice(|x| x * 3, 2));
    println!("{}", compose_sum(|x| x * x, |y| y % 2 == 1, &[1, 2, 3, 4, 5]));
    let mut count = 0;
    repeat_mut(|| count += 2, 5);
    println!("count {}", count);
    let names = vec!["ann", "bob", "carla"];
    println!("{:?} {:?}", find_first(&names, |n| n.len() > 3), find_first(&[1, 3, 5], |x| *x % 2 == 0));
    let mut log: Vec<String> = Vec::new();
    repeat_mut(|| log.push(format!("tick {}", log.len())), 3);
    println!("{:?}", log);
}
