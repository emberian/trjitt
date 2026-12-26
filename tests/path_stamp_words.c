/* SPDX-License-Identifier: Apache-2.0 */
/*
 * path_stamp_words.c
 * The stamped entry of a kept path (`Trjitt/Decompile/TapeStamped.lean`) leaves out guards that a version of an account answers. It must not be
 * taken when a word that such a guard reads is among those that the host says were written since (`TrjittPathStamp.dirty`, bit i % 64 for word i),
 * wherever in the account the word is. One path is lowered here from its tape and run by `fx_proved_run`, as a store does it:
 *
 *     the word at `off` of account 2 is below 200, and the counter in account 1 is below 200: the counter goes up by one
 *
 * For several places of the word: the stamped entry is taken at the same version; not when the word has changed and the host says so; and still when it
 * says that the word next to it has. As a control the word changes and the host does not say so: then the path holds, or else it was not
 * the stamped entry that ran and this test would see nothing.
 */
#include "../sim/pool_fission_internal.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DATA 4096U
static uint8_t mem[3][8U + DATA] __attribute__((aligned(16)));
static void *take(void *user, size_t n) { (void)user; return calloc(1U, n + 64U); }
static uint64_t word(uint32_t a, uint32_t off) { uint64_t v; memcpy(&v, mem[a] + off, 8U); return v; }
static void set(uint32_t a, uint32_t off, uint64_t v) { memcpy(mem[a] + off, &v, 8U); }

static uint32_t bad;
static void check(int ok, uint32_t off, const char *what) { if (!ok) { bad++; printf("WRONG at %u: %s\n", off, what); } }

static uint64_t known(void) { uint64_t asked, k; fx_pre_counts(&asked, &k); return k; }

static void one(FxProver *v, FxCode *code, uint32_t off) {
    const uint64_t consts[3] = { 200ULL, 1ULL, 6ULL };
    const TrjittFissionOp ops[] = {
        { .op = TRJITT_FX_LOAD, .aux = 8U, .imm = FX_AT(2U, off) },     /* 3 */
        { .op = TRJITT_FX_LTU, .a = 3U, .b = 0U },
        { .op = TRJITT_FX_GUARD, .a = 4U, .aux = 1U },
        { .op = TRJITT_FX_LOAD, .aux = 8U, .imm = FX_AT(1U, 8U) },      /* 6 */
        { .op = TRJITT_FX_LTU, .a = 6U, .b = 0U },
        { .op = TRJITT_FX_GUARD, .a = 7U, .aux = 1U },
        { .op = TRJITT_FX_ADD, .a = 6U, .b = 1U },                      /* 9 */
        { .op = TRJITT_FX_STORE, .a = 9U, .aux = 8U, .imm = FX_AT(1U, 8U) },
        { .op = TRJITT_FX_OUT, .a = 2U, .imm = 0U },
    };
    FxTapeX t;
    memset(&t, 0, sizeof(t));
    t.kind = FX_TAPE_PATH; t.n_consts = 3U; t.consts = consts; t.n_ops = sizeof(ops) / sizeof(*ops); t.ops = ops;
    t.log = fx_log_of(ops, t.n_ops, 0U, take, NULL);
    const FxTapeX *const x[1] = { &t };
    const uint8_t (*const ro[1])[32] = { NULL };
    char why[128];
    uint64_t words = 0ULL, len[FX_SLOTS] = { 0 };
    uint32_t joined = 0U;
    for (uint32_t a = 0U; a < 3U; a++) len[a] = sizeof(mem[a]);
    len[FX_SLOT_KEYS] = 96ULL; len[FX_SLOT_CLOCK] = sizeof(FxEnv);
    uint64_t *w = fx_lower_paths(v, x, ro, 1U, NULL, 0U, &words, why, NULL);
    const FxProved *p = w && t.log ? fx_proved_load(code, w, words, x, 1U, len, &joined, take, NULL) : NULL;
    free(w);
    if (!p) { check(0, off, w ? "the code does not load" : why); return; }

    static uint8_t keys[96];
    static FxEnv env;
    FxSlots s;
    memset(&s, 0, sizeof(s));
    for (uint32_t a = 0U; a < 3U; a++) s.at[a] = mem[a];
    s.at[FX_SLOT_KEYS] = keys; s.at[FX_SLOT_CLOCK] = (const uint8_t *)&env;
    uint64_t *left = (uint64_t *)calloc(t.log->words + 8U, 8U);
    memset(mem, 0, sizeof(mem));
    set(1U, 8U, 10ULL); set(2U, off, 5ULL);
    TrjittPathStamp st[3] = { { 11ULL, 0ULL }, { 12ULL, 0ULL }, { 13ULL, 0ULL } };
    const uint64_t bit = 1ULL << (off / 8U % 64U), next = 1ULL << ((off / 8U + 1U) % 64U);
    #define RUN() fx_proved_run(p, &s, st, NULL, left, 0)
    #define PUT(what) __extension__ ({ uint64_t to_; memcpy(&to_, (const uint8_t *)left + FX_LOG_AT, 8U); check(left[0] == 6ULL && to_ == word(1U, 8U) + 1ULL, off, what); })

    check(RUN(), off, "the path does not hold");
    PUT("another result");
    uint64_t k = known();
    check(RUN() && known() == k + 1ULL, off, "the stamped entry is not taken at the same version");
    PUT("another result of the stamped entry");

    st[2].dirty |= next & ~bit;
    k = known();
    check(RUN() && known() == k + 1ULL, off, "the stamped entry is not taken although only another word was written");

    if (bit == 1ULL) {      /* the lamports have the same bit: when they are written, the stamp says nothing of the word */
        TrjittPathStamp paid[3] = { st[0], st[1], { 13ULL, 1ULL } };
        k = known();
        check(fx_proved_run(p, &s, paid, NULL, left, 0) && known() == k, off, "the stamp spoke for a word whose bit is set");
    }

    set(2U, off, 300ULL);
    check(RUN(), off, "nobody said that the word changed, and the path does not hold: the guard was asked, and this test sees nothing");
    st[2].dirty |= bit;
    k = known();
    check(!RUN(), off, "the word changed, the host said so, and the path holds");
    check(known() == k, off, "the stamp spoke for a word that was written");

    set(2U, off, 7ULL);
    check(RUN() && known() == k, off, "the word was written, the guard holds, and the path does not");
    #undef PUT
    #undef RUN
    free(left);
}

int main(void) {
    FxProver *v = fx_prover_new();
    FxCode *code = fx_code_new();
    if (!v || !code) { printf("no memory\n"); return 2; }
    fx_proved_warm();
    /* the last word before 512 bytes, the first behind, and further away */
    const uint32_t offs[] = { 16U, 496U, 504U, 512U, 520U, 560U, 1016U, 1024U, 2048U, 4088U };
    for (uint32_t i = 0U; i < sizeof(offs) / sizeof(*offs); i++) one(v, code, offs[i]);
    fx_code_free(code);
    fx_prover_free(v);
    printf("path_stamp_words: %s\n", bad ? "FAILED" : "PASS");
    return bad != 0U;
}
