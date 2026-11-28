const LIMIT: usize = 5;
const GREETING: &str = "héllo wörld";

struct Pt(i32, i32);

fn count_vowels(s: &str) -> u32 {
    let mut n = 0;
    for c in s.chars() {
        match c { 'a' | 'e' | 'i' | 'o' | 'u' => n += 1, _ => {} }
    }
    n
}

fn main() {
    println!("{} has {} bytes, {} vowels", GREETING, GREETING.len(), count_vowels(GREETING));
    let mut grid = [[0u8; LIMIT]; 3];
    for r in 0..3 { for c in 0..LIMIT { grid[r][c] = (r * LIMIT + c) as u8; } }
    println!("grid {:?}", grid);
    let p = Pt(3, -4);
    let Pt(x, y) = p;
    println!("pt {} {} sum {}", x, y, p.0 + p.1);
    println!("[{:>6}] [{:<6}] [{:^7}] [{:06}] [{:+}] [{:.3}] [{:8.2}]", 42, "ab", "mid", -42, 7, 3.14159, 2.5);
    let c = 'Z';
    println!("{} {:?} lower {} digit {:?} {:?}", c, c, c.to_ascii_lowercase(), '7'.to_digit(10), 'x'.to_digit(10));
    let words = ["apple", "banana", "cherry"];
    for (i, w) in words.iter().enumerate() {
        if w.starts_with("b") { println!("{} starts with b at {}", w, i); }
    }
    println!("{}", if words.contains(&"cherry") { "has cherry" } else { "no cherry" });
    let n: u8 = 250;
    println!("wrap {} checked {:?} {:?} sat {}", n.wrapping_add(10), n.checked_add(10), n.checked_add(5), n.saturating_add(10));
    println!("pow {} abs {} min {} max {} rem {}", 3i64.pow(4), (-9i32).abs(), 4.min(9), 2.5f64.max(1.5), (-7i32).rem_euclid(3));
    println!("float casts {} {} {} {}", 3.99 as i32, -1.5 as u8, 300.0 as u8, (0.1 + 0.2) * 10.0);
    println!("{:?} {:?}", (1, (2.5, true), 'c'), [Some(1), None]);
    let t = (1, 2);
    assert_eq!(t, (1, 2));
    assert!(t.0 < t.1, "ordering broke");
    println!("done");
}
