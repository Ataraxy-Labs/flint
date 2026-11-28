fn main() {
    let add = |a: i32, b: i32| a + b;
    let double = |x| x * 2;
    println!("{} {}", add(2, 3), double(21));
    let mut counter = 0;
    let mut bump = |n: i32| counter += n;
    bump(5);
    bump(7);
    println!("counter {}", counter);
    let threshold = 10;
    let big: Vec<i32> = vec![4, 12, 9, 30].into_iter().filter(|&x| x > threshold).collect();
    println!("{:?}", big);
    let mut v = vec![(2, "b"), (1, "a"), (3, "c")];
    v.sort_by(|x, y| x.0.cmp(&y.0));
    println!("{:?}", v);
    let label = 'outer: loop {
        for i in 0.. {
            if i == 7 { break 'outer i * 3; }
        }
    };
    println!("label {}", label);
    let mut n = 0;
    'a: for i in 0..5 {
        for j in 0..5 {
            if j > i { continue 'a; }
            if i == 4 { break 'a; }
            n += 1;
        }
    }
    println!("n {}", n);
    let found = loop { n += 1; if n % 7 == 0 { break n; } };
    println!("found {}", found);
    let s = String::from("héllo");
    let r: Option<i32> = Some(4);
    println!("{:?} {:?} {}", r.map(|x| x + 1), r.and_then(|x| if x > 5 { Some(x) } else { None }), r.unwrap_or_else(|| 0));
    let e: Result<i32, String> = Err(String::from("bad"));
    println!("{:?} {}", e.clone().map_err(|m| m.len()), e.unwrap_or(-1));
    let text = format!("{}-{}", s, s.len());
    println!("{} {}", text, text.to_uppercase());
    let mut owned = String::new();
    for (i, w) in ["a", "b", "c"].iter().enumerate() {
        if i > 0 { owned.push_str(", "); }
        owned.push_str(w);
    }
    owned.push('!');
    println!("{} {} {:?}", owned, owned.contains("b, c"), owned.find('c'));
    let t = "  padded  ";
    println!("[{}] [{}] {}", t.trim(), t.trim_start(), "abc".repeat(3));
    let n: i64 = "-42".parse().unwrap();
    let bad = "4x".parse::<i32>();
    println!("{} {:?} {}", n, bad, bad.is_err());
}
