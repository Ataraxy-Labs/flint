#[derive(Debug, Clone, Default)]
struct Config { name: String, retries: u32, verbose: bool, ratio: f64 }
struct Limits;
impl Limits { const MAX: u32 = 5; const LABEL: &'static str = "limit"; }
fn describe(xs: &[i32]) -> String {
    match xs {
        [] => "empty".to_string(),
        [x] => format!("one: {}", x),
        [first, second] => format!("two: {} {}", first, second),
        [first, .., last] if first == last => format!("bookends {}", first),
        [first, rest @ ..] => format!("starts {} then {} more", first, rest.len()),
    }
}
fn classify(n: i32) -> &'static str {
    match n {
        x @ 1..=9 if x % 2 == 0 => "small even",
        1..=9 => "small odd",
        n @ (10 | 20 | 30) => { let _ = n; "round" }
        _ => "other",
    }
}
fn first_word(s: &str) -> Option<&str> {
    let Some(w) = s.split_whitespace().next() else { return None; };
    Some(w)
}
fn main() {
    for v in [Vec::<i32>::new(), vec![7], vec![1, 2], vec![4, 5, 4], vec![1, 2, 3, 9]] { println!("{}", describe(&v)); }
    for n in [4, 7, 20, 99] { println!("{} {}", n, classify(n)); }
    let pair = (3, 0);
    match pair { (x, 0) | (0, x) => println!("axis {}", x), _ => println!("off axis") }
    println!("{:?} {:?}", first_word("  hello world"), first_word("   "));
    let base = Config { name: "base".into(), retries: 3, ..Default::default() };
    let custom = Config { verbose: true, ratio: 0.5, ..base.clone() };
    println!("{:?}\n{:#?}", base, custom);
    println!("{} {} {}", Limits::MAX, Limits::LABEL, matches!(custom.retries, 1..=3));
    let n = 255u32;
    let w = 12;
    println!("[{:x}] [{:#X}] [{:o}] [{:#b}] [{:08b}] [{:#010x}] [{:e}] [{:.2e}]", n, n, n, 5, 5, 42, 1234.5, 0.000123);
    println!("[{:>w$}] [{:<width$}|] [{:^6}] [{:.prec$}]", "right", "left", 9, 3.14159, width = 7, prec = 3);
    println!("{:#?}", (1, "two", [3, 4]));
    let raw = r#"C:\path "quoted""#;
    let bytes = b"hi!";
    println!("{} {:?} {}", raw, bytes, b'A');
    let mut data = vec![10, 20, 30];
    let p = data.as_mut_ptr();
    unsafe { *p.add(1) = 99; println!("{} {}", *p, *p.add(2)); }
    println!("{:?}", data);
    let mut v = vec![(1, "b"), (3, "a"), (2, "c")];
    v.sort_by_key(|x| std::cmp::Reverse(x.0));
    println!("{:?}", v);
}
