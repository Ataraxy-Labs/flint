fn summarize(line: &str) -> usize {
    let words: Vec<String> = line.split_whitespace().map(|w| w.to_uppercase()).collect();
    let joined = words.join("-");
    joined.len() + words.len()
}
fn main() {
    let mut total = 0usize;
    for i in 0..300000 {
        let line = format!("item {} has some words in it number {}", i, i * 7);
        total += summarize(&line);
    }
    println!("{}", total);
}
