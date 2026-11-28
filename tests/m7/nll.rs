fn main() {
    let mut v = vec![1, 2, 3];
    let first = &v[0];
    println!("first {}", first);
    v.push(4);
    let r = &mut v;
    r.push(5);
    println!("{:?} {}", v, v.len());
    let mut s = String::from("hi");
    let len = s.len();
    s.push_str(" there");
    let view = s.as_str();
    println!("{} {}", view, len);
}
