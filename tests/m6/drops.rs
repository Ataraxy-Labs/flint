struct Noisy { name: String }
impl Drop for Noisy { fn drop(&mut self) { println!("drop {}", self.name); } }
fn make(n: &str) -> Noisy { Noisy { name: n.to_string() } }
fn consume(n: Noisy) { println!("consuming {}", n.name); }
fn main() {
    let _a = make("a");
    {
        let _b = make("b");
        let _c = make("c");
        println!("inner scope ends");
    }
    let d = make("d");
    consume(d);
    let e = make("e");
    drop(e);
    println!("main ends");
}
