// The same as build.stn in Rust: a list of boxes, each allocated on its own and dropped when the
// list is let go (iteratively, so that a long list does not recurse).
use std::io::BufRead;
use std::time::Instant;

enum Path { End, Step(i64, Box<Path>) }

fn path_score(start: i64) -> i64 {
    let mut path = Path::End;
    let mut n = start;
    while n != 1 {
        path = Path::Step(n, Box::new(path));
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
    }
    let (mut top, mut len) = (0i64, 0i64);
    let mut p = &path;
    while let Path::Step(v, rest) = p { if *v > top { top = *v; } len += 1; p = rest; }
    let score = top % 1000 + len;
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
