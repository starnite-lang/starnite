// SPDX-License-Identifier: GPL-3.0-or-later
// The search of bfs.stn in C: the nodes in one array, each with an array of the indexes of its
// neighbours, the distances and the queue in arrays of their own. Nothing is checked.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct { uint32_t *edges; int64_t nedges; int64_t tag; } node;

static node *build(int64_t n, int64_t k) {
    node *g = malloc((size_t)n * sizeof(node));
    for (int64_t i = 0; i < n; i++) { g[i].edges = NULL; g[i].nedges = 0; g[i].tag = i; }
    int64_t seed = 42;
    for (int64_t i = 0; i < n; i++) {
        uint32_t *es = malloc((size_t)k * sizeof(uint32_t));
        for (int64_t j = 0; j < k; j++) {
            seed = (seed * 1103515245 + 12345) % 2147483648;
            es[j] = (uint32_t)((seed / 8) % n);
        }
        g[i].edges = es; g[i].nedges = k;
    }
    return g;
}

__attribute__((noinline))
static int64_t bfs(const node *g, int64_t n, uint32_t start, int64_t *dist, uint32_t *queue) {
    for (int64_t i = 0; i < n; i++) dist[i] = -1;
    int64_t head = 0, tail = 0, total = 0;
    queue[tail++] = start;
    dist[start] = 0;
    while (head < tail) {
        uint32_t u = queue[head++];
        const uint32_t *es = g[u].edges;
        int64_t ne = g[u].nedges;
        for (int64_t j = 0; j < ne; j++) {
            uint32_t v = es[j];
            if (dist[v] < 0) {
                int64_t d = dist[u] + 1;
                dist[v] = d;
                total += d;
                queue[tail++] = v;
            }
        }
    }
    return total;
}

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(void) {
    long long in = 262144;
    if (scanf("%lld", &in) != 1 || in <= 0) return 1;
    int64_t n = in, k = 8, rounds = 5242880 / n;
    node *g = build(n, k);
    int64_t *dist = malloc((size_t)n * sizeof(int64_t));
    uint32_t *queue = malloc((size_t)n * sizeof(uint32_t));
    int64_t t0 = now_ns(), sum = 0;
    for (int64_t round = 0; round < rounds; round++) sum += bfs(g, n, 0, dist, queue) + round;
    int64_t t1 = now_ns();
    printf("%lld %lld\n", (long long)(t1 - t0), (long long)sum);
    return 0;
}
