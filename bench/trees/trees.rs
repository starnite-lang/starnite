// SPDX-License-Identifier: GPL-3.0-or-later
// Binary trees in Rust, as trees.stn: each node a Box, the tree dropped node by node.
use std::io::Read;
use std::time::Instant;

enum Tree { Leaf, Node(Box<Tree>, i64, Box<Tree>) }

fn build(depth: i64, v: i64) -> Tree {
    if depth == 0 { return Tree::Leaf; }
    Tree::Node(Box::new(build(depth - 1, v * 2)), v, Box::new(build(depth - 1, v * 2 + 1)))
}

fn sum_tree(t: &Tree) -> i64 {
    match t { Tree::Leaf => 0, Tree::Node(l, v, r) => sum_tree(l) + 1 + (v % 3) + sum_tree(r) }
}

fn round(depth: i64, times: i64) -> i64 {
    let mut total = 0;
    for i in 0..times { let t = build(depth, i); total += sum_tree(&t); }
    total
}

fn main() {
    let mut s = String::new();
    std::io::stdin().read_to_string(&mut s).unwrap();
    let depth: i64 = s.trim().parse().unwrap();
    let start = Instant::now();
    let mut total = 0;
    let mut d = 4;
    while d <= depth { total += round(d, 1i64 << (depth - d + 4)); d += 2; }
    println!("{} {}", start.elapsed().as_nanos(), total);
}
