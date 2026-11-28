use std::rc::Rc;
use std::cell::{Cell, RefCell};

#[derive(Debug)]
struct Node { val: i32, children: Vec<Rc<RefCell<Node>>> }

fn sum(n: &Rc<RefCell<Node>>) -> i32 {
    let node = n.borrow();
    node.val + node.children.iter().map(|c| sum(c)).sum::<i32>()
}

struct Counter { hits: Cell<u32> }
impl Counter { fn hit(&self) { self.hits.set(self.hits.get() + 1); } }

fn main() {
    let leaf = Rc::new(RefCell::new(Node { val: 3, children: vec![] }));
    let root = Rc::new(RefCell::new(Node { val: 1, children: vec![Rc::clone(&leaf)] }));
    root.borrow_mut().children.push(Rc::new(RefCell::new(Node { val: 10, children: vec![] })));
    println!("sum {}", sum(&root));
    leaf.borrow_mut().val = 100;
    println!("sum after shared edit {}", sum(&root));
    let shared = Rc::new(RefCell::new(vec![1, 2]));
    let other = shared.clone();
    other.borrow_mut().push(3);
    println!("{:?} same {}", shared.borrow(), Rc::ptr_eq(&shared, &other));
    let c = Counter { hits: Cell::new(0) };
    c.hit(); c.hit(); c.hit();
    println!("hits {}", c.hits.get());
}
