// grow.stn in Rust: a Vec that starts empty and is pushed onto, dropped after each number
use std::io::Read;
use std::time::Instant;

fn path_score(start: i64) -> i64 {
    let mut path: Vec<i64> = Vec::new();
    let mut n = start;
    while n != 1 {
        path.push(n);
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
    }
    let mut top = 0;
    for &x in &path {
        if x > top { top = x; }
    }
    top % 1000 + path.len() as i64
}

fn main() {
    let mut s = String::new();
    std::io::stdin().read_to_string(&mut s).unwrap();
    let count: i64 = s.trim().parse().unwrap();
    let start = Instant::now();
    let mut total = 0i64;
    for i in 1..=count { total += path_score(i); }
    println!("{} {}", start.elapsed().as_nanos(), total);
}
