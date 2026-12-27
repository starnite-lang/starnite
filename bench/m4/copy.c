/* SPDX-License-Identifier: GPL-3.0-or-later */
/* copy.stn in C: getline and fwrite, a line at a time. */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    FILE* src = fopen(argv[1], "r");
    if (!src) { puts("the copy failed"); return 0; }
    FILE* dst = fopen(argv[2], "w");
    if (!dst) { fclose(src); puts("the copy failed"); return 0; }
    char* line = 0; size_t cap = 0; long long lines = 0; ssize_t n;
    while ((n = getline(&line, &cap, src)) >= 0) {
        if (fwrite(line, (size_t)n, 1, dst) != 1 && n > 0) { puts("the copy failed"); break; }
        lines++;
    }
    free(line); fclose(dst); fclose(src);
    printf("%lld lines\n", lines);
    return 0;
}
