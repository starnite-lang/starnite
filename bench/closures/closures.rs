// SPDX-License-Identifier: GPL-3.0-or-later
// The cases of closures.stn in Rust: a closure passed as a generic (static), behind &dyn Fn, and
// in a Box made at each call.
use std::io::Read;

#[inline(never)]
fn apply_static<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { f(x) }
#[inline(never)]
fn apply_dyn(f: &dyn Fn(i64) -> i64, x: i64) -> i64 { f(x) }
#[inline(never)]
fn apply_box(f: Box<dyn Fn(i64) -> i64>, x: i64) -> i64 { f(x) }
fn each_static<F: Fn(i64) -> i64>(xs: &[i64], f: F) -> i64 { let mut t = 0; for &x in xs { t += f(x); } t }
fn each_dyn(xs: &[i64], f: &dyn Fn(i64) -> i64) -> i64 { let mut t = 0; for &x in xs { t += f(x); } t }

trait Shape { fn area(&self) -> i64; }
struct Rect { w: i64, h: i64 }
impl Shape for Rect { fn area(&self) -> i64 { self.w * self.h + 1 } }
#[inline(never)]
fn area_dyn(s: &dyn Shape) -> i64 { s.area() }
#[inline(never)]
fn area_box(s: Box<dyn Shape>) -> i64 { s.area() }

fn main() {
    let mut which = String::new();
    std::io::stdin().read_to_string(&mut which).unwrap();
    let which = which.trim();
    let n: i64 = 100_000_000;
    let mut sum: i64 = 0;
    match which {
        "arg-static" => for i in 0..n { let k = i % 7; sum += apply_static(|x| x + k, i); },
        "arg-dyn" => for i in 0..n { let k = i % 7; sum += apply_dyn(&|x| x + k, i); },
        "arg-box" => for i in 0..n { let k = i % 7; sum += apply_box(Box::new(move |x| x + k), i); },
        "each-static" => {
            let xs: Vec<i64> = (0..1000).collect();
            for r in 0..100_000i64 { let k = r % 7; sum += each_static(std::hint::black_box(&xs), |x| x + k); }
        }
        "each-dyn" => {
            let xs: Vec<i64> = (0..1000).collect();
            for r in 0..100_000i64 { let k = r % 7; sum += each_dyn(std::hint::black_box(&xs), &|x| x + k); }
        }
        "boxed-dyn" => for i in 0..n { sum += area_dyn(&Rect { w: i % 7, h: 3 }); },
        "boxed-box" => for i in 0..n { sum += area_box(Box::new(Rect { w: i % 7, h: 3 })); },
        _ => panic!("unknown case"),
    }
    println!("{}", sum);
}
