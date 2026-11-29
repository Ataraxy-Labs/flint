fn main() {
    let r = 0..10;
    println!("{:?} {} {} {}", r, r.contains(&3), r.start, r.len());
    let mut s = 0;
    for i in r.clone() { s += i; }
    let mut it = 1..=3;
    println!("{} {:?} {:?}", s, it.next(), it);
    let q = 2usize..;
    println!("{:?} {:?} {:?}", q, ..5, ..=7u8);
    assert_eq!(0..=1023, 0..=1023);
    let v: Vec<i32> = (1..4).collect();
    println!("{:?}", v);
    extra();
}

fn sum_of(r: std::ops::Range<u32>) -> u32 {
    let mut s = 0;
    for x in r { s += x; }
    s
}

fn extra() { println!("{}", sum_of(1..5)); }
