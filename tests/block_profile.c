/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* Orders of small profiles worked out by hand, the byte form, and damaged byte forms.
 *   cc -Iinclude tests/block_profile.c ffi/block_profile.c -o /tmp/block_profile && /tmp/block_profile */
#include "trjitt_host.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)
#define RUN(p, k, ...) do { uint32_t v_[] = { __VA_ARGS__ }; CHECK(!trjitt_profile_add_run(p, k, v_, sizeof v_ / 4U)); } while (0)
#define ORDER(p, ...) do { uint32_t w_[] = { __VA_ARGS__ }, g_[64]; int64_t n_ = trjitt_profile_order(p, g_, 64); \
    if (n_ != (int64_t)(sizeof w_ / 4U) || memcmp(w_, g_, sizeof w_)) { for (int64_t i_ = 0; i_ < n_; i_++) fprintf(stderr, "%u ", g_[i_]); CHECK(!"order"); } } while (0)

int main(void) {
    TrjittBlockProfile *p = trjitt_profile_new();
    uint32_t none[1]; CHECK(p && trjitt_profile_order(p, none, 1) == 0);
    /* 0 -> 50 is shared; kind 7 runs more often than kind 3; 90 ran once in ten runs of kind 7 */
    for (int i = 0; i < 4; i++) RUN(p, 3, 0, 50, 10, 11);
    for (int i = 0; i < 9; i++) RUN(p, 7, 0, 50, 80, 20, 70);
    RUN(p, 7, 0, 50, 90, 70);
    ORDER(p, 0, 50, 80, 20, 70, 10, 11, 90);
    /* the way most runs take comes next, not the way seen first */
    TrjittBlockProfile *q = trjitt_profile_new();
    RUN(q, 1, 5, 6, 9); RUN(q, 1, 5, 6, 9);
    for (int i = 0; i < 3; i++) RUN(q, 1, 5, 7, 9);
    ORDER(q, 5, 7, 9, 6);
    /* too small a buffer: the size, nothing written */
    uint32_t two[2] = { 1, 2 }; CHECK(trjitt_profile_order(q, two, 2) == 4 && two[0] == 1 && two[1] == 2);

    uint64_t n = trjitt_profile_write(p, NULL, 0); uint32_t *w = malloc(4 * n + 4), *w2 = malloc(4 * n);
    CHECK(trjitt_profile_write(p, w, n) == n);
    TrjittBlockProfile *r = trjitt_profile_read(w, n);
    CHECK(r && trjitt_profile_runs(r) == 14 && trjitt_profile_runs(p) == 14);
    ORDER(r, 0, 50, 80, 20, 70, 10, 11, 90);
    RUN(r, 3, 0, 12);                                   /* it can grow again */
    for (uint64_t m = 0; m < n; m++) CHECK(!trjitt_profile_read(w, m));
    w[n] = 0; CHECK(!trjitt_profile_read(w, n + 1));
    /* any single damaged word: refused, or some profile with an order that names each start once */
    for (uint64_t i = 0; i < n; i++) for (uint32_t x = 0; x < 33; x++) {
        memcpy(w2, w, 4 * n); w2[i] ^= x == 32 ? 0xffffffffU : 1U << x;
        TrjittBlockProfile *d = trjitt_profile_read(w2, n); if (!d) continue;
        uint32_t o[64]; int64_t c = trjitt_profile_order(d, o, 64); CHECK(c == 8);
        for (int64_t a = 0; a < c; a++) for (int64_t b = 0; b < a; b++) CHECK(o[a] != o[b]);
        trjitt_profile_free(d);
    }
    /* more kinds than columns, more blocks than the first tables hold */
    TrjittBlockProfile *b = trjitt_profile_new(); uint32_t *s = malloc(4 * 5000), *o = malloc(4 * 5000);
    for (uint32_t k = 0; k < 100; k++) { for (uint32_t i = 0; i < 5000; i++) s[i] = 7U * i + (i ? k % 2U : 0U); CHECK(!trjitt_profile_add_run(b, k, s, 5000)); }
    CHECK(trjitt_profile_runs(b) == 100 && trjitt_profile_order(b, NULL, 0) == 9999 && trjitt_profile_order(b, o, 5000) == 9999);
    trjitt_profile_free(p); trjitt_profile_free(q); trjitt_profile_free(r); trjitt_profile_free(b); trjitt_profile_free(NULL);
    free(w); free(w2); free(s); free(o);
    puts("block_profile: ok");
    return 0;
}
