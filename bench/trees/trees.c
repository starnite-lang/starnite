// SPDX-License-Identifier: GPL-3.0-or-later
// Binary trees in C, as trees.stn: each node from malloc, the tree freed node by node.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct Node { struct Node* l; int64_t v; struct Node* r; } Node;

static Node* build(int64_t depth, int64_t v) {
    if (depth == 0) return NULL;
    Node* n = malloc(sizeof(Node));
    n->l = build(depth - 1, v * 2);
    n->v = v;
    n->r = build(depth - 1, v * 2 + 1);
    return n;
}

static int64_t sum_tree(const Node* t) {
    if (!t) return 0;
    return sum_tree(t->l) + 1 + (t->v % 3) + sum_tree(t->r);
}

static void release(Node* t) {
    if (!t) return;
    release(t->l); release(t->r); free(t);
}

static int64_t round_(int64_t depth, int64_t times) {
    int64_t total = 0;
    for (int64_t i = 0; i < times; i++) {
        Node* t = build(depth, i);
        total += sum_tree(t);
        release(t);
    }
    return total;
}

int main(void) {
    long long depth;
    if (scanf("%lld", &depth) != 1) return 1;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    int64_t total = 0;
    for (int64_t d = 4; d <= depth; d += 2) total += round_(d, (int64_t)1 << (depth - d + 4));
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%lld %lld\n", (long long)((b.tv_sec - a.tv_sec) * 1000000000LL + (b.tv_nsec - a.tv_nsec)), (long long)total);
    return 0;
}
