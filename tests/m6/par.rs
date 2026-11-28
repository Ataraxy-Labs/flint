use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
fn main() {
    let hits = Arc::new(AtomicUsize::new(0));
    let total = Arc::new(Mutex::new(0u64));
    let mut hs = Vec::new();
    for t in 0..4u64 {
        let hits = Arc::clone(&hits);
        let total = Arc::clone(&total);
        hs.push(thread::spawn(move || {
            thread::sleep(Duration::from_millis(300));
            let mut local = 0u64;
            for i in 0..200000u64 {
                hits.fetch_add(1, Ordering::SeqCst);
                if i % 1000 == 0 { *total.lock().unwrap() += 1; }
                local += i % 7;
            }
            let mut g = total.lock().unwrap();
            *g += t;
            local
        }));
    }
    let locals: Vec<u64> = hs.into_iter().map(|h| h.join().unwrap()).collect();
    println!("hits {} total {} locals {:?}", hits.load(Ordering::SeqCst), *total.lock().unwrap(), locals);
}
