#[derive(Debug, Clone)]
struct Item { name: String, qty: u32, price_cents: u64, tags: Vec<String> }

impl Item {
    fn new(name: &str, qty: u32, price_cents: u64, tags: &[&str]) -> Item {
        Item { name: name.to_string(), qty, price_cents, tags: tags.iter().map(|t| t.to_string()).collect() }
    }
    fn value(&self) -> u64 { self.qty as u64 * self.price_cents }
}

fn dollars(c: u64) -> String { format!("${}.{:02}", c / 100, c % 100) }

fn main() {
    let mut inv = vec![
        Item::new("widget", 12, 250, &["tools", "small"]),
        Item::new("gadget", 3, 1999, &["electronics"]),
        Item::new("gizmo", 0, 999, &["electronics", "small"]),
        Item::new("doohickey", 40, 75, &["small"]),
    ];
    let total: u64 = inv.iter().map(|i| i.value()).sum();
    println!("total value {}", dollars(total));
    let in_stock: Vec<&str> = inv.iter().filter(|i| i.qty > 0).map(|i| i.name.as_str()).collect();
    println!("in stock: {}", in_stock.join(", "));
    inv.sort_by(|a, b| b.value().cmp(&a.value()).then(a.name.cmp(&b.name)));
    for (rank, it) in inv.iter().enumerate() {
        println!("{}. {:<10} x{:>3} @ {:>7} = {:>8}  [{}]", rank + 1, it.name, it.qty, dollars(it.price_cents), dollars(it.value()), it.tags.join("/"));
    }
    let small = inv.iter().filter(|i| i.tags.iter().any(|t| t == "small")).count();
    println!("{} small items", small);
    if let Some(cheapest) = inv.iter().min_by_key(|i| i.price_cents) {
        println!("cheapest: {} ({})", cheapest.name, dollars(cheapest.price_cents));
    }
    let mut restock = inv.clone();
    for it in restock.iter_mut() { if it.qty < 5 { it.qty += 10; } }
    let names: Vec<String> = restock.iter().map(|i| format!("{}={}", i.name, i.qty)).collect();
    println!("{:?}", names);
    println!("original gizmo qty still {}", inv.iter().find(|i| i.name == "gizmo").map(|i| i.qty).unwrap_or(99));
}
