fn main() { let mut s = String::from("a"); let r = &mut s; println!("{}", s); r.push('b'); }
