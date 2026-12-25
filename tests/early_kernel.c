/* SPDX-License-Identifier: Apache-2.0 */
/* include/trjitt_early.h against the definitions of Trjitt/Decompile/EarlyRun.lean: the cases and what is to become of them
 * are written by tests/EarlyKernel.lean.
 *   early_kernel CASES */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "trjitt_early.h"

static FILE *in;
static uint64_t number(void) {
    uint64_t v;
    if (fscanf(in, "%" SCNu64, &v) != 1) { fprintf(stderr, "a case ends too early\n"); exit(1); }
    return v;
}

int main(int argc, char **argv) {
    if (argc != 2 || !(in = fopen(argv[1], "r"))) return fprintf(stderr, "usage: early_kernel CASES\n"), 1;
    uint64_t taken = 0, refused = 0, no_most = 0, no_least = 0, old_balance = 0, tables = 0, answers[3] = {0}, wrong = 0;
    char kind;
    while (fscanf(in, " %c", &kind) == 1) {
        if (kind == 'N') {
            uint64_t a[2][16];
            const uint64_t n = number();
            for (int t = 0; t < 2; t++) for (uint64_t i = 0; i < n; i++) a[t][i] = number();
            const uint64_t want = number(), got = trjitt_early_changed(a[0], a[1], n);
            tables++, answers[want == UINT64_MAX ? 0 : want == 0 ? 1 : 2]++, wrong += got != want;
            continue;
        }
        if (kind == 'O') {
            uint64_t a[3][16];
            const uint64_t n = number();
            for (int t = 0; t < 3; t++) for (uint64_t i = 0; i < n; i++) a[t][i] = number();
            const uint64_t want = number(), got = trjitt_early_changed_ov(a[0], a[1], a[2], n);
            tables++, answers[want == UINT64_MAX ? 0 : want == 0 ? 1 : 2]++, wrong += got != want;
            continue;
        }
        const uint64_t start = number(), steps = number();
        uint64_t now = start, least = 0, most = UINT64_MAX;
        for (uint64_t i = 0; i <= steps; i++) { /* the last question is for 0 */
            const uint64_t what = i < steps ? number() : 0, v = i < steps ? number() : 0;
            if (what == 1) now += v;
            else if (what == 2) now -= v;
            else {
                least = trjitt_early_least(least, start, now, v);
                most = trjitt_early_most(most, start, now, v);
            }
        }
        if (number()) least = most = start; /* the run saw the balance itself */
        const uint8_t same = (uint8_t)number();
        for (uint64_t k = number(); k; k--) {
            const uint64_t balance = number(), want = number(), stored = number();
            const uint8_t got = trjitt_early_payer(same, least, most, balance);
            wrong += got != want;
            if (want) wrong += trjitt_early_balance(start, now, balance) != stored;
            want ? taken++ : refused++;
            /* What a rule without one of the bounds, or without the difference, would get wrong. */
            no_most += trjitt_early_payer(same, least, UINT64_MAX, balance) != want;
            no_least += trjitt_early_payer(same, 0, most, balance) != want;
            old_balance += want && now != stored;
        }
    }
    printf("balances: %" PRIu64 " taken, %" PRIu64 " refused; tables: %" PRIu64 " (%" PRIu64 " alike, %" PRIu64 " only the first, %" PRIu64 " others)\n", taken, refused, tables,
           answers[0], answers[1], answers[2]);
    printf("wrong: %" PRIu64 "; without the most %" PRIu64 ", without the least %" PRIu64 ", with the balance that the run left %" PRIu64 "\n", wrong, no_most, no_least, old_balance);
    return wrong || !taken || !refused || !answers[0] || !answers[1] || !answers[2] || !no_most || !no_least || !old_balance;
}
