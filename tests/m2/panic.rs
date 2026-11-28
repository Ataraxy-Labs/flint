fn get(xs: [i32; 3], i: usize) -> i32 { xs[i] }
fn main() {
    let xs = [1, 2, 3];
    println!("ok {}", get(xs, 2));
    let i = xs.len() + 1;
    println!("about to fail");
    println!("{}", get(xs, i));
}
