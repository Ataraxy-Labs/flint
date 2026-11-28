use std::io::{self, BufRead, Read, Write};
use std::env;
use std::fs;
fn main() {
    let args: Vec<String> = env::args().collect();
    println!("args: {:?}", &args[1..]);
    let mut first = String::new();
    io::stdin().read_line(&mut first).unwrap();
    let n: usize = first.trim().parse().expect("a count");
    let mut total = 0i64;
    let stdin = io::stdin();
    for line in stdin.lock().lines().take(n) {
        let line = line.unwrap();
        let nums: Vec<i64> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
        total += nums.iter().sum::<i64>();
        println!("{} -> {}", line, nums.iter().max().unwrap());
    }
    println!("total {}", total);
    fs::write("flint_io_test.txt", "hello file\nline two\n").unwrap();
    let back = fs::read_to_string("flint_io_test.txt").unwrap();
    println!("read {} lines: {:?}", back.lines().count(), back.lines().last());
    match fs::read_to_string("/definitely/missing.txt") { Ok(_) => println!("??"), Err(e) => println!("error: {}", e) }
    print!("no newline yet...");
    io::stdout().flush().unwrap();
    println!(" done {}", env::var("FLINT_TEST_UNSET_VAR").is_err());
}
