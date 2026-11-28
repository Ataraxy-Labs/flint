const W: usize = 10;
const H: usize = 8;

fn step(g: &Vec<Vec<bool>>) -> Vec<Vec<bool>> {
    let mut next = vec![vec![false; W]; H];
    for y in 0..H {
        for x in 0..W {
            let mut n = 0;
            for dy in [-1i32, 0, 1] {
                for dx in [-1i32, 0, 1] {
                    if dx == 0 && dy == 0 { continue; }
                    let (nx, ny) = (x as i32 + dx, y as i32 + dy);
                    if nx >= 0 && ny >= 0 && (nx as usize) < W && (ny as usize) < H && g[ny as usize][nx as usize] { n += 1; }
                }
            }
            next[y][x] = matches_rule(g[y][x], n);
        }
    }
    next
}

fn matches_rule(alive: bool, n: u32) -> bool {
    match (alive, n) { (true, 2) | (true, 3) => true, (false, 3) => true, _ => false }
}

fn show(g: &Vec<Vec<bool>>) -> String {
    g.iter().map(|row| row.iter().map(|&c| if c { '#' } else { '.' }).collect::<String>()).collect::<Vec<String>>().join("\n")
}

fn main() {
    let mut g = vec![vec![false; W]; H];
    for (x, y) in [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)] { g[y][x] = true; }
    for gen in 0..4 {
        let alive: usize = g.iter().map(|r| r.iter().filter(|&&c| c).count()).sum();
        println!("gen {} alive {}\n{}\n", gen, alive, show(&g));
        g = step(&g);
    }
}
