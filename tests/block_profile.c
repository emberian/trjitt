/* SPDX-License-Identifier: Apache-2.0 */
/* Orders of small profiles worked out by hand, the byte form, and damaged byte forms.
 *   cc -Iinclude tests/block_profile.c ffi/block_profile.c -o /tmp/block_profile && /tmp/block_profile */
#include "trjitt_host.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)
#define RUN(p, k, ...) do { uint32_t v_[] = { __VA_ARGS__ }; CHECK(!trjitt_profile_add_run(p, k, v_, sizeof v_ / 4U)); } while (0)
#define RUNS_REFUSED(p) do { uint32_t v_[] = { 0 }; const uint32_t n_ = trjitt_profile_runs(p); CHECK(trjitt_profile_add_run(p, 1, v_, 1U) == -1 && trjitt_profile_runs(p) == n_); } while (0)
#define ORDER(p, ...) do { uint32_t w_[] = { __VA_ARGS__ }, g_[64]; int64_t n_ = trjitt_profile_order(p, g_, 64); \
    if (n_ != (int64_t)(sizeof w_ / 4U) || memcmp(w_, g_, sizeof w_)) { for (int64_t i_ = 0; i_ < n_; i_++) fprintf(stderr, "%u ", g_[i_]); CHECK(!"order"); } } while (0)

/* Text for the orders worked out below: every slot ends a block, so a run is just what is noted. */
static TrjittBlockProfile *plain(TrjittBlockProfile *p) {
    static uint8_t text[8 * 40000]; for (size_t i = 0; i < sizeof text; i += 8) text[i] = 0x95;
    CHECK(p && !trjitt_profile_program(p, text, sizeof text, 0, NULL, 0));
    return p;
}

/* A run lists where jumps, calls and returns led it. What it fell into from there belongs to it. */
static uint64_t put(uint8_t op, uint8_t regs, int16_t off, int32_t imm) { return op | (uint64_t)regs << 8 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32; }
static void falling(void) {
    uint64_t t[24];
    for (int i = 0; i < 24; i++) t[i] = put(0x07, 1, 0, 1);         /* add64 r1, 1 */
    t[4]  = put(0x15, 1, 5, 0);                                      /* 4: if r1 == 0 goto 10 */
    t[12] = put(0x18, 1, 0, 0); t[13] = put(0x1d, 0, 7, 0);          /* 12: lddw; its second slot looks like a jump and is none */
    t[16] = put(0x15, 1, -9, 0);                                     /* 16: if r1 == 0 goto 8 */
    t[17] = put(0x85, 0x10, 0, 3);                                   /* 17: call 21 */
    t[18] = put(0x05, 0, -4, 0);                                     /* 18: goto 15 */
    t[23] = put(0x95, 0, 0, 0);
    /* starts: 5 8 10 15 17 18 19 21; and 0, where a run begins */
    TrjittBlockProfile *p = trjitt_profile_new();
    RUNS_REFUSED(p);
    CHECK(!trjitt_profile_program(p, (const uint8_t *)t, sizeof t, 3, NULL, 0));
    RUN(p, 1, 0, 5, 17, 21);                                         /* 5 falls into 8, 10 and 15 */
    ORDER(p, 0, 5, 8, 10, 15, 17, 21);
    CHECK(trjitt_profile_runs(p) == 1);
    /* 15 is noted late and was fallen into before: once, where it came first. What is no slot is left out. */
    TrjittBlockProfile *q = trjitt_profile_new(); CHECK(!trjitt_profile_program(q, (const uint8_t *)t, sizeof t, 3, NULL, 0));
    RUN(q, 1, 0, 10, 17, 21, 18, 15, 24, 4000000000U);
    ORDER(q, 0, 10, 15, 17, 21, 18);
    /* Often fallen into and once jumped to is usual, and stays behind the code that falls into it */
    TrjittBlockProfile *r = trjitt_profile_new(); CHECK(!trjitt_profile_program(r, (const uint8_t *)t, sizeof t, 3, NULL, 0));
    for (int i = 0; i < 9; i++) RUN(r, 1, 0, 5, 17);
    RUN(r, 1, 0, 10, 8);
    ORDER(r, 0, 5, 8, 10, 15, 17);
    /* What was written is read with all of it, and needs the program only for more runs */
    uint32_t w[256]; const uint64_t n = trjitt_profile_write(r, w, 256); CHECK(n <= 256);
    TrjittBlockProfile *s = trjitt_profile_read(w, n); ORDER(s, 0, 5, 8, 10, 15, 17); RUNS_REFUSED(s);
    CHECK(!trjitt_profile_program(s, (const uint8_t *)t, sizeof t, 3, NULL, 0)); RUN(s, 1, 0, 5, 17); CHECK(trjitt_profile_runs(s) == 11);
    w[0] = 0x3150424aU; CHECK(!trjitt_profile_read(w, n));           /* from before: its runs lack blocks */
    /* Class 6 is a jump from version 3 on and a product in version 2; functions come from the registry when there is one */
    uint64_t u[8]; for (int i = 0; i < 8; i++) u[i] = put(0x07, 1, 0, 1);
    u[2] = put(0x16, 1, 2, 0); u[7] = put(0x95, 0, 0, 0);
    const uint32_t registry[2] = { 0x12345678U, 6 };
    for (uint32_t v = 2; v < 4; v++) {
        TrjittBlockProfile *x = trjitt_profile_new(); CHECK(!trjitt_profile_program(x, (const uint8_t *)u, sizeof u, v, registry, 1));
        RUN(x, 1, 0);
        if (v == 2) ORDER(x, 0, 6); else ORDER(x, 0);
        trjitt_profile_free(x);
    }
    trjitt_profile_free(p); trjitt_profile_free(q); trjitt_profile_free(r); trjitt_profile_free(s);
}

int main(void) {
    falling();
    TrjittBlockProfile *p = plain(trjitt_profile_new());
    uint32_t none[1]; CHECK(p && trjitt_profile_order(p, none, 1) == 0);
    /* 0 -> 50 is shared; kind 7 runs more often than kind 3; 90 ran once in ten runs of kind 7 */
    for (int i = 0; i < 4; i++) RUN(p, 3, 0, 50, 10, 11);
    for (int i = 0; i < 9; i++) RUN(p, 7, 0, 50, 80, 20, 70);
    RUN(p, 7, 0, 50, 90, 70);
    ORDER(p, 0, 50, 80, 20, 70, 10, 11, 90);
    /* the way most runs take comes next, not the way seen first */
    TrjittBlockProfile *q = plain(trjitt_profile_new());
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
    plain(r); RUN(r, 3, 0, 12);                                   /* it can grow again */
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
    TrjittBlockProfile *b = plain(trjitt_profile_new()); uint32_t *s = malloc(4 * 5000), *o = malloc(4 * 5000);
    for (uint32_t k = 0; k < 100; k++) { for (uint32_t i = 0; i < 5000; i++) s[i] = 7U * i + (i ? k % 2U : 0U); CHECK(!trjitt_profile_add_run(b, k, s, 5000)); }
    CHECK(trjitt_profile_runs(b) == 100 && trjitt_profile_order(b, NULL, 0) == 9999 && trjitt_profile_order(b, o, 5000) == 9999);
    trjitt_profile_free(p); trjitt_profile_free(q); trjitt_profile_free(r); trjitt_profile_free(b); trjitt_profile_free(NULL);
    free(w); free(w2); free(s); free(o);
    puts("block_profile: ok");
    return 0;
}
