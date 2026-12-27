// The same as region.stn in Rust: the label is formatted into a String, the widths go in a Vec and
// the steps in a list of boxes, all dropped at the end of each number.
use std::io::BufRead;
use std::time::Instant;

enum Path { End, Step(i64, Box<Path>) }

fn path_score(start: i64) -> i64 {
    let mut widths: Vec<i64> = Vec::new();
    let mut path = Path::End;
    let mut n = start;
    while n != 1 {
        let label = format!("step {} of {}", n, start);
        widths.push(label.len() as i64);
        path = Path::Step(n, Box::new(path));
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
    }
    let w: i64 = widths.iter().sum();
    let mut top = 0i64;
    let mut p = &path;
    while let Path::Step(v, rest) = p { if *v > top { top = *v; } p = rest; }
    let score = top % 1000 + w % 1000 + widths.len() as i64;
    let mut cur = path;
    while let Path::Step(_, rest) = cur { cur = *rest; }
    score
}

fn main() {
    let count: i64 = std::io::stdin().lock().lines().next().unwrap().unwrap().trim().parse().unwrap();
    let start = Instant::now();
    let mut total = 0i64;
    for i in 1..=count { total += path_score(i); }
    println!("{} {}", start.elapsed().as_nanos(), total);
}
