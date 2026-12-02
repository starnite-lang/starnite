// SPDX-License-Identifier: GPL-3.0-or-later
// The same work as stdlib.stn with the Rust standard library, built with overflow checks on, and
// timed the same way: the checksum, the nanoseconds the work took, and how many units it was.
use std::collections::VecDeque;
use std::io::Read;
use std::time::Instant;

struct Person { name: String, age: i64 }

fn next_seed(s: i64) -> i64 { (s * 1103515245 + 12345) % 2147483648 }
fn text(n: usize) -> String { "Hello, World of words ".repeat(n / 22) }
fn people(n: i64) -> Vec<Person> {
    let mut out = Vec::new();
    let mut seed = 7;
    for i in 0..n { seed = next_seed(seed); out.push(Person { name: format!("p{}", i), age: seed % 100 }); }
    out
}

fn main() {
    let mut case = String::new();
    std::io::stdin().read_to_string(&mut case).unwrap();
    let mut acc: i64 = 0;
    let spent: u128;
    let units: i64;
    match case.trim() {
        "upper" => {
            let s = text(1000000); units = 200 * s.len() as i64;
            let t0 = Instant::now();
            for r in 0..200 { let u = s.to_ascii_uppercase(); acc += u.len() as i64 + u.as_bytes()[r] as i64; }
            spent = t0.elapsed().as_nanos();
        }
        "replace" => {
            let s = text(1000000); units = 100 * s.len() as i64;
            let t0 = Instant::now();
            for _ in 0..100 { let u = s.replace("World", "Starnite"); acc += u.len() as i64; }
            spent = t0.elapsed().as_nanos();
        }
        "count" => {
            let s = text(1000000); units = 100 * s.len() as i64;
            let t0 = Instant::now();
            for _ in 0..100 { acc += s.matches("o").count() as i64; }
            spent = t0.elapsed().as_nanos();
        }
        "sort_by_key" => {
            let mut ps = people(1000000); units = ps.len() as i64;
            let t0 = Instant::now();
            ps.sort_by_key(|p| p.age);
            spent = t0.elapsed().as_nanos();
            for (i, p) in ps.iter().enumerate() { acc = (acc * 31 + p.age + p.name.len() as i64 + i as i64) % 1000000007; }
        }
        "sort_by" => {
            let mut ps = people(1000000); units = ps.len() as i64;
            let t0 = Instant::now();
            ps.sort_by(|a, b| b.age.cmp(&a.age));
            spent = t0.elapsed().as_nanos();
            for p in &ps { acc = (acc * 31 + p.age + p.name.len() as i64) % 1000000007; }
        }
        "binary_search" => {
            let xs: Vec<i64> = (0..1000000).map(|i| i * 3).collect();
            units = 4000000;
            let t0 = Instant::now();
            let mut seed = 11;
            for _ in 0..units {
                seed = next_seed(seed);
                match xs.binary_search(&(seed % 3000000)) { Ok(at) => acc += at as i64, Err(_) => acc += 1 }
            }
            spent = t0.elapsed().as_nanos();
        }
        "deque" => {
            units = 20000000;
            let t0 = Instant::now();
            let mut q: VecDeque<i64> = VecDeque::new();
            for i in 0..1000 { q.push_back(i); }
            for i in 1000..units { q.push_back(i); acc += q.pop_front().unwrap_or(0); }
            spent = t0.elapsed().as_nanos();
        }
        "radix" => {
            units = 2000000;
            let t0 = Instant::now();
            for i in 0..units {
                let s = format!("{:x}", i * 7919);
                acc += s.len() as i64 + i64::from_str_radix(&s, 16).unwrap_or(0) % 1000;
            }
            spent = t0.elapsed().as_nanos();
        }
        "fixed" => {
            units = 2000000;
            let t0 = Instant::now();
            for i in 0..units {
                let s = format!("{:.3}", i as f64 / 8.0);
                acc += s.len() as i64 + *s.as_bytes().last().unwrap() as i64;
            }
            spent = t0.elapsed().as_nanos();
        }
        c => { println!("unknown case {}", c); return; }
    }
    println!("{} {} {}", acc, spent, units);
}
