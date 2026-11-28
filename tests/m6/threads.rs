use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::Duration;
fn main() {
    let counter = Arc::new(Mutex::new(0));
    let mut handles = vec![];
    for i in 0..4 {
        let c = Arc::clone(&counter);
        handles.push(thread::spawn(move || {
            let mut n = c.lock().unwrap();
            *n += i * 10;
            i * i
        }));
    }
    let squares: Vec<i32> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    println!("counter {} squares {:?}", *counter.lock().unwrap(), squares);
    let (tx, rx) = mpsc::channel();
    let tx2 = tx.clone();
    let producer = thread::spawn(move || {
        for w in ["alpha", "beta", "gamma"] { tx.send(w.to_string()).unwrap(); }
    });
    thread::spawn(move || { tx2.send(String::from("delta")).unwrap(); }).join().unwrap();
    producer.join().unwrap();
    thread::sleep(Duration::from_millis(5));
    let mut got: Vec<String> = Vec::new();
    while let Ok(m) = rx.try_recv() { got.push(m); }
    got.sort();
    println!("{:?}", got);
}
