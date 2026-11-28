fn total(xs: &[i64]) -> i64 {
    let mut s = 0;
    for x in xs { s += x; }
    s
}

fn evens(n: u32) -> Vec<u32> {
    let mut v = Vec::new();
    for i in 0..n { if i % 2 == 0 { v.push(i); } }
    v
}

fn main() {
    let mut v: Vec<i64> = vec![5, 3, 8, 1, 9, 2];
    v.push(7);
    println!("len {} total {} first {:?} last {:?}", v.len(), total(&v), v.first(), v.last());
    v.sort();
    println!("sorted {:?}", v);
    v.reverse();
    println!("reversed {:?} contains 8: {}", v, v.contains(&8));
    let popped = v.pop();
    println!("popped {:?}, now {:?}", popped, v);
    v.insert(1, 100);
    let r = v.remove(0);
    println!("removed {} -> {:?}", r, v);
    println!("slice sum {}", total(&v[1..4]));
    println!("evens {:?}", evens(10));
    let mut grid = vec![vec![0; 4]; 3];
    grid[1][2] = 5;
    grid[2][3] = 7;
    println!("grid {:?}", grid);
    let words = vec!["pear", "apple", "fig"];
    let mut sorted = words.clone();
    sorted.sort();
    println!("{} | {}", words.join(", "), sorted.join("-"));
    let mut nums = vec![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5];
    nums.sort_by(|a, b| b.cmp(a));
    println!("desc {:?}", nums);
    nums.dedup();
    nums.retain(|&x| x != 5);
    println!("dedup+retain {:?}", nums);
    let mut people = vec![("bob", 30), ("alice", 25), ("carol", 35)];
    people.sort_by_key(|p| p.1);
    println!("{:?}", people);
    let mut e: Vec<String> = Vec::new();
    e.push(String::from("x"));
    e.extend(vec![String::from("y"), String::from("z")]);
    println!("{:?} {}", e, e.len());
    let a = [10, 20, 30];
    let s: &[i32] = &a;
    println!("{} {:?} {:?}", s.len(), s.get(1), s.get(5));
    let mut stack = vec![1];
    while let Some(top) = stack.pop() {
        if top < 4 { stack.push(top + 1); stack.push(top + 2); }
        print!("{} ", top);
    }
    println!();
}
