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
    uint64_t tiers[4] = {0}, merges = 0, tok_ok = 0, tok_refused = 0, memo[2] = {0};
    uint64_t rests[2] = {0};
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
        if (kind == 'G') {
            uint64_t a[7];
            for (int i = 0; i < 7; i++) a[i] = number();
            const uint64_t want = number(), got = trjitt_early_guard_memo_ok(a[0], a[1], a[2], a[3], a[4], a[5], (uint8_t)a[6]);
            memo[want != 0]++, wrong += got != want;
            continue;
        }
        if (kind == 'W') {
            uint64_t was[12], cur[12], mask[12] = {0};
            const uint64_t n = number();
            for (uint64_t i = 0; i < n; i++) was[i] = number(), cur[i] = number();
            for (uint64_t k = number(); k; k--) {
                const uint64_t off = number();
                for (uint64_t i = 0; i < n; i++) mask[i] |= trjitt_early_window_mask(off, i);
            }
            const uint64_t want = number(), got = trjitt_early_differ_rest(was, cur, mask, n, 0);
            rests[want == UINT64_MAX]++, wrong += got != want;
            continue;
        }
        if (kind == 'M') {
            const uint64_t start = number(), steps = number();
            uint64_t now = start, least = 0, most = UINT64_MAX;
            for (uint64_t i = 0; i <= steps; i++) {
                const uint64_t what = i < steps ? number() : 0, v = i < steps ? number() : 0;
                if (what == 1) now += v;
                else if (what == 2) now -= v;
                else {
                    least = trjitt_early_least(least, start, now, v);
                    most = trjitt_early_most(most, start, now, v);
                }
            }
            if (number()) least = most = start;
            const uint64_t seen_ver = number(), ver = number();
            const uint8_t ov_eq = (uint8_t)number(), hdr_same = (uint8_t)number(), data_touched = (uint8_t)number();
            uint64_t read_chunks = 0, dirty_chunks = 0, written_chunks = 0;
            const uint64_t shift = 3;
            for (uint64_t nr = number(); nr; nr--) read_chunks = trjitt_early_chunk_mark(read_chunks, number(), shift);
            for (uint64_t nd = number(); nd; nd--) dirty_chunks = trjitt_early_chunk_mark(dirty_chunks, number(), shift);
            for (uint64_t nw = number(); nw; nw--) written_chunks = trjitt_early_chunk_mark(written_chunks, number(), shift);
            const uint64_t full_mask = number(), cur_lam = number(), stands = number(), want_lam = number();
            const uint8_t tier = trjitt_early_account_tier(
                seen_ver, ver, ov_eq, hdr_same, data_touched, least, most, cur_lam, read_chunks, dirty_chunks);
            if (tier < 4) tiers[tier]++; else wrong++;
            /* Soundness: any non-zero tier (1, 2, or 3) implies EarlyRun.Stands and exact shifted lamports. */
            if (tier != 0) {
                wrong += !stands;
                const uint64_t got_lam = (tier == 1) ? now : trjitt_early_balance(start, now, cur_lam);
                wrong += got_lam != want_lam;
            }
            const uint8_t merge_ok = trjitt_early_chunk_merge_ok(written_chunks, full_mask, dirty_chunks);
            for (uint64_t ch = 0; ch < 8; ch++) {
                const uint64_t post_w = number(), cur_w = number(), want_w = number();
                if (tier == 1) {
                    wrong += post_w != want_w;
                } else if (tier != 0 && merge_ok) {
                    const uint64_t bit = trjitt_early_chunk_bit(ch * 8ULL, shift);
                    const uint64_t got_w = trjitt_early_chunk_select(written_chunks, bit, post_w, cur_w);
                    wrong += got_w != want_w;
                    merges++;
                }
            }
            /* Tier 2 generalized u64 accumulator shift & overflow/underflow bounds check. */
            const uint64_t seen_tok = number(), post_tok = number(), cur_tok = number();
            const uint64_t lo_tok = trjitt_early_least_end(0ULL, seen_tok, post_tok);
            const uint64_t hi_tok = trjitt_early_most_end(UINT64_MAX, seen_tok, post_tok);
            const uint8_t got_tok_ok = trjitt_early_room_ok(lo_tok, hi_tok, cur_tok);
            const __int128 exact_tok = (__int128)cur_tok + ((__int128)post_tok - (__int128)seen_tok);
            const uint8_t want_tok_ok = (uint8_t)(exact_tok >= 0 && exact_tok <= (__int128)UINT64_MAX);
            wrong += got_tok_ok != want_tok_ok;
            if (want_tok_ok) {
                wrong += trjitt_early_balance(seen_tok, post_tok, cur_tok) != (uint64_t)exact_tok;
                tok_ok++;
            } else {
                tok_refused++;
            }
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
    printf("multi-tier: tier0=%" PRIu64 " tier1_unread=%" PRIu64 " tier3_chunks=%" PRIu64 " stale=%" PRIu64 " chunk_merges=%" PRIu64 " tok_shift_ok=%" PRIu64 " tok_overflow_refused=%" PRIu64 "\n",
           tiers[1], tiers[2], tiers[3], tiers[0], merges, tok_ok, tok_refused);
    printf("stamped guards: %" PRIu64 " still hold, %" PRIu64 " to evaluate\n", memo[1], memo[0]);
    printf("words left out: %" PRIu64 " with the rest alike, %" PRIu64 " not\n", rests[1], rests[0]);
    printf("wrong: %" PRIu64 "; without the most %" PRIu64 ", without the least %" PRIu64 ", with the balance that the run left %" PRIu64 "\n", wrong, no_most, no_least, old_balance);
    return wrong || !taken || !refused || !answers[0] || !answers[1] || !answers[2] || !no_most || !no_least || !old_balance ||
           !tiers[0] || !tiers[1] || !tiers[2] || !tiers[3] || !merges || !tok_ok || !tok_refused || !memo[0] || !memo[1] || !rests[0] || !rests[1];
}
