use std::collections::{HashMap, HashSet, BTreeMap};

fn word_freq(text: &str) -> BTreeMap<String, usize> {
    let mut m = BTreeMap::new();
    for w in text.split_whitespace() {
        let w = w.to_lowercase();
        *m.entry(w).or_insert(0) += 1;
    }
    m
}

fn main() {
    let mut ages: HashMap<String, u32> = HashMap::new();
    ages.insert(String::from("alice"), 30);
    ages.insert("bob".to_string(), 25);
    let old = ages.insert("alice".to_string(), 31);
    println!("old {:?} len {} alice {:?} carol {:?}", old, ages.len(), ages.get("alice"), ages.get("carol"));
    println!("has bob {} removed {:?} has bob {}", ages.contains_key("bob"), ages.remove("bob"), ages.contains_key("bob"));
    if let Some(a) = ages.get_mut("alice") { *a += 1; }
    println!("alice now {}", ages["alice"]);

    let freq = word_freq("the cat and the hat and the bat");
    for (w, n) in &freq { print!("{}:{} ", w, n); }
    println!();
    println!("{:?}", freq);

    let mut groups: HashMap<usize, Vec<&str>> = HashMap::new();
    for w in ["hi", "yo", "hey", "sup", "hello"] {
        groups.entry(w.len()).or_insert_with(Vec::new).push(w);
    }
    let mut keys: Vec<&usize> = groups.keys().collect();
    keys.sort();
    for k in keys { println!("{} -> {:?}", k, groups[k]); }

    let a: HashSet<i32> = [1, 2, 3, 4].iter().cloned().collect();
    let b: HashSet<i32> = vec![3, 4, 5].into_iter().collect();
    let mut inter: Vec<i32> = a.intersection(&b).cloned().collect();
    inter.sort();
    let mut uni: Vec<&i32> = a.union(&b).collect();
    uni.sort();
    let mut diff: Vec<i32> = a.difference(&b).copied().collect();
    diff.sort();
    println!("{:?} {:?} {:?} {}", inter, uni, diff, a.contains(&2));
    let mut seen = HashSet::new();
    let dups: Vec<i32> = vec![1, 2, 1, 3, 2, 4].into_iter().filter(|x| !seen.insert(*x)).collect();
    println!("dups {:?}", dups);

    let mut counts: HashMap<char, i32> = HashMap::new();
    for c in "mississippi".chars() { counts.entry(c).and_modify(|n| *n += 1).or_insert(1); }
    let mut cv: Vec<(char, i32)> = counts.into_iter().collect();
    cv.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(&y.0)));
    println!("{:?}", cv);
    let squares: BTreeMap<i32, i32> = (1..=5).map(|i| (i, i * i)).collect();
    println!("{:?} total {}", squares, squares.values().sum::<i32>());
    let pts: HashMap<(i32, i32), &str> = vec![((0, 0), "origin"), ((1, 2), "p")].into_iter().collect();
    println!("{:?} {:?}", pts.get(&(1, 2)), pts.get(&(9, 9)));
}
