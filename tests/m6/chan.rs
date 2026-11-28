use std::sync::mpsc;
use std::thread;
use std::time::Duration;
fn main() {
    let (tx, rx) = mpsc::channel();
    for id in 0..3 {
        let tx = tx.clone();
        thread::spawn(move || {
            for j in 0..4 {
                tx.send(id * 100 + j).unwrap();
                thread::sleep(Duration::from_millis(10));
            }
        });
    }
    drop(tx);
    let mut got: Vec<i32> = Vec::new();
    for v in rx { got.push(v); }
    got.sort();
    println!("{} messages: {:?}", got.len(), got);
}
