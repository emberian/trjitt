/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * `trjitt_token_transfer` and its twin in include/trjitt_token.h against the deployed SPL Token program.
 *
 * Random Transfer and TransferChecked instructions run on the program, compiled by this library.
 * Whenever `trjitt_token_transfer` answers, the program must have succeeded, spent exactly the
 * answer, and left exactly the bytes the header describes. What `transfer_instr` and
 * `checked_instr` prove of the decision, this checks of the C around it: which word goes where.
 * Keys agree in some of their words, lengths and flags are off by a little, accounts are frozen
 * or native or have a delegate. Each of the twelve paths must be accepted at least once.
 *
 *   cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/token_fast_path.c -L.lake/build/lib \
 *      -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o token_fast_path && ./token_fast_path
 *
 * Arguments: number of cases (default 400000), seed.
 */
#define _POSIX_C_SOURCE 200809L
#include "elf_image.h"
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_token.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define FAIL(...) do { fprintf(stderr, "FAIL: " __VA_ARGS__); fputc('\n', stderr); exit(1); } while (0)

static uint64_t rng = 1U;
static uint64_t rnd(void) { /* splitmix64 */
    uint64_t z = (rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static int one_in(uint64_t n) { return rnd() % n == 0U; }

static const uint8_t token_program[32] = {
    0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
    0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9};

typedef struct { uint8_t key[32], owner[32], data[512]; uint64_t len, lamports; uint8_t signer, writable; size_t at; } Acct;

static uint8_t made[8][32];
static unsigned n_made;
/* A random key; one in eight agrees with an earlier one in some of its words. */
static void new_key(uint8_t *k) {
    for (int w = 0; w < 4; w++) { const uint64_t v = rnd(); memcpy(k + 8 * w, &v, 8); }
    if (n_made != 0U && one_in(8)) {
        const uint8_t *like = made[rnd() % n_made];
        const uint64_t mask = 1U + rnd() % 14U;
        for (int w = 0; w < 4; w++) if ((mask >> w) & 1U) memcpy(k + 8 * w, like + 8 * w, 8);
    }
    memcpy(made[n_made++ % 8U], k, 32);
    if (n_made > 8U) n_made = 8U;
}

static uint64_t rd(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void wr(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static size_t serialize(Acct *const *a, unsigned n, const uint8_t *ix, uint64_t ix_len, uint8_t *b) {
    size_t p = 0;
    wr(b, n); p = 8;
    for (unsigned i = 0; i < n; i++) {
        a[i]->at = p;
        memset(b + p, 0, 88 + a[i]->len + 10240 + 16);
        b[p] = 0xff; b[p + 1] = a[i]->signer; b[p + 2] = a[i]->writable;
        memcpy(b + p + 8, a[i]->key, 32); memcpy(b + p + 40, a[i]->owner, 32);
        wr(b + p + 72, a[i]->lamports); wr(b + p + 80, a[i]->len);
        memcpy(b + p + 88, a[i]->data, a[i]->len);
        p = (p + 88 + a[i]->len + 10240 + 7) & ~(size_t)7;
        wr(b + p, UINT64_MAX); p += 8;
    }
    wr(b + p, ix_len); p += 8;
    memcpy(b + p, ix, ix_len); p += ix_len;
    memcpy(b + p, token_program, 32);
    return p + 32;
}

static uint8_t input[65536], want[65536], stack[524288], heap[32768];

int main(int argc, char **argv) {
    const uint64_t cases = argc > 1 ? strtoull(argv[1], NULL, 10) : 400000U;
    rng = argc > 2 ? strtoull(argv[2], NULL, 10) : 1U;

    uint64_t elf_len = 0U;
    uint8_t *elf = read_entire_file("corpus/mainnet/spl_token.so", &elf_len);
    if (elf == NULL) FAIL("run it from the repository root, with corpus/mainnet");
    LoadedProgram image;
    memset(&image, 0, sizeof image);
    const char *why = load_program(elf, elf_len, &image);
    if (why != NULL) FAIL("cannot load the program: %s", why);
    /* With frames side by side, as validators run it, and with a gap behind each, as before `virtual_address_space_adjustments` */
    TrjittHostProgram *prog[2] = {NULL, NULL};
    for (uint32_t gaps = 0; gaps < 2U; gaps++) {
        const TrjittHostConfig cfg = {.text_vaddr = image.text_vaddr, .max_call_depth = 64U, .stack_frame_size = 4096U,
                                      .enable_stack_frame_gaps = gaps};
        const int64_t rc = trjitt_host_compile_with_config(image.text, image.text_len, image.entry_pc, image.sbpf_ver, &cfg, &prog[gaps]);
        if (rc != 0) FAIL("compile: %" PRId64, rc);
    }

    uint64_t taken[2][2][2][2] = {{{{0}}}}, ok = 0U, accepted = 0U;
    for (uint64_t c = 0; c < cases; c++) {
        n_made = 0U;
        const int checked = (int)(rnd() & 1U), native = one_in(3), del = one_in(3);
        uint64_t amount = one_in(4) ? 0U : rnd() >> (rnd() % 63U);
        Acct s, m, d, u, *a[4];
        memset(&s, 0, sizeof s); m = d = u = s;
        new_key(m.key); new_key(s.key); new_key(d.key); new_key(u.key);
        memcpy(s.owner, token_program, 32); memcpy(m.owner, token_program, 32); memcpy(d.owner, token_program, 32);
        if (one_in(60)) new_key(s.owner);
        if (one_in(60)) new_key(d.owner);
        s.len = d.len = 165U; m.len = 82U; u.len = one_in(12) ? 355U : rnd() % 400U;
        if (one_in(100)) s.len = 164U + 2U * (rnd() & 1U);
        if (one_in(100)) d.len = 166U;
        if (one_in(100)) m.len = 83U;
        for (uint64_t i = 0; i < u.len; i++) u.data[i] = (uint8_t)rnd();
        memcpy(s.data, m.key, 32); memcpy(d.data, m.key, 32);
        if (one_in(40)) new_key(s.data);
        if (one_in(40)) new_key(d.data);
        memcpy(s.data + 32, u.key, 32); new_key(d.data + 32);
        if (one_in(40)) new_key(s.data + 32);
        const uint64_t have = one_in(30) ? amount - 1U : amount + (one_in(2) ? 0U : rnd() >> 20);
        wr(s.data + 64, have); wr(d.data + 64, one_in(4) ? rnd() : rnd() >> 24);
        s.data[108] = one_in(40) ? (uint8_t)(rnd() % 4U) : 1U; d.data[108] = one_in(40) ? (uint8_t)(rnd() % 4U) : 1U;
        if (del) { s.data[72] = 1U; new_key(s.data + 76); if (one_in(10)) memcpy(s.data + 76, u.key, 32); wr(s.data + 121, rnd()); }
        if (native) { s.data[109] = d.data[109] = 1U; wr(s.data + 113, 2039280U); wr(d.data + 113, 2039280U); }
        s.lamports = one_in(20) ? amount / 2U : amount + 2039280U; d.lamports = one_in(20) ? rnd() : rnd() >> 24; m.lamports = u.lamports = 1U;
        wr(m.data + 36, rnd()); m.data[44] = (uint8_t)rnd(); m.data[45] = one_in(60) ? 0U : 1U;
        s.writable = !one_in(60); d.writable = !one_in(60); m.writable = (uint8_t)one_in(4); u.writable = (uint8_t)one_in(2);
        u.signer = !one_in(40); s.signer = (uint8_t)one_in(10); d.signer = (uint8_t)one_in(10);
        uint8_t ix[16]; ix[0] = one_in(100) ? (uint8_t)(rnd() % 26U) : checked ? 12U : 3U;
        wr(ix + 1, amount); ix[9] = one_in(40) ? (uint8_t)rnd() : m.data[44];
        const uint64_t ix_len = (checked ? 10U : 9U) + (one_in(30) ? 1U : 0U) - (one_in(60) ? 1U : 0U);
        ix[10] = (uint8_t)rnd();
        unsigned n = 0U;
        a[n++] = &s; if (checked) a[n++] = &m;
        a[n++] = &d; a[n++] = &u;

        TrjittTokenAccount t[4];
        for (unsigned i = 0; i < n; i++)
            t[i] = (TrjittTokenAccount){.key = a[i]->key, .owner = a[i]->owner, .data = a[i]->data, .data_len = a[i]->len,
                                        .lamports = a[i]->lamports, .is_signer = a[i]->signer, .is_writable = a[i]->writable};
        const uint64_t cost = trjitt_token_transfer(t, n, ix, ix_len);
        if (trjitt_token_answer(t, n, ix, ix_len) != cost) FAIL("case %" PRIu64 ": the header and the library differ", c);

        for (int gaps = 0; gaps < 2; gaps++) {
        const size_t len = serialize(a, n, ix, ix_len, input);
        memcpy(want, input, len);
        static TrjittNativeCtx ctx;
        memset(ctx.regs, 0, sizeof ctx.regs);
        ctx.regs[1] = 0x400000000ULL; ctx.regs[10] = 0x200001000ULL;
        ctx.cu = 200000; ctx.exit_code = 0U;
        ctx.rodata_ptr = image.rodata; ctx.rodata_len = image.rodata_len; ctx.rodata_vaddr = image.rodata_vaddr;
        ctx.stack_ptr = ctx.stack_wptr = stack; ctx.stack_len = ctx.stack_wlen = sizeof stack;
        ctx.heap_ptr = ctx.heap_wptr = heap; ctx.heap_len = ctx.heap_wlen = sizeof heap;
        ctx.input_ptr = ctx.input_wptr = input; ctx.input_len = ctx.input_wlen = len;
        const int64_t code = trjitt_host_exec(prog[gaps], &ctx);
        const int fine = code == 0 && ctx.regs[0] == 0U;
        ok += (uint64_t)fine;
        if (cost == 0U) continue;
        accepted++;
        /* What the runtime asks of an instruction after it ran, and the program does not check */
        if (!s.writable || !d.writable) FAIL("case %" PRIu64 ": writes an account that is not writable", c);
        if (memcmp(s.owner, token_program, 32) != 0 || memcmp(d.owner, token_program, 32) != 0) FAIL("case %" PRIu64 ": writes an account of another program", c);
        if (s.data[109] == 1U && (amount > s.lamports || d.lamports > UINT64_MAX - amount)) FAIL("case %" PRIu64 ": the lamports do not balance", c);
        taken[checked][native][del][amount == 0U]++;
        if (!fine) FAIL("case %" PRIu64 ": answered %" PRIu64 ", the program ends with %" PRId64 " and r0 = %" PRIx64, c, cost, code, ctx.regs[0]);
        if ((uint64_t)(200000 - ctx.cu) != cost) FAIL("case %" PRIu64 ": answered %" PRIu64 ", the program spends %" PRId64, c, cost, 200000 - ctx.cu);
        wr(want + s.at + 152, have - amount); wr(want + d.at + 152, rd(d.data + 64) + amount);
        if (s.data[109] == 1U) { wr(want + s.at + 72, s.lamports - amount); wr(want + d.at + 72, d.lamports + amount); }
        if (memcmp(want, input, len) != 0) FAIL("case %" PRIu64 ": the program leaves other accounts", c);
        }
    }
    for (int i = 0; i < 16; i++)
        if (taken[i >> 3][(i >> 2) & 1][(i >> 1) & 1][i & 1] == 0U) FAIL("path %d never accepted", i);
    printf("%" PRIu64 " instructions in two stack layouts, %" PRIu64 " succeed in the program, %" PRIu64 " answered, all as the program does\n", cases, ok, accepted);

    /* What an answer costs */
    Acct s, m, d, u;
    memset(&s, 0, sizeof s); m = d = u = s;
    n_made = 0U; memset(m.key, 0x11, 32); memset(s.key, 0x55, 32); memset(d.key, 0x66, 32); memset(u.key, 0x22, 32);
    memcpy(s.owner, token_program, 32); memcpy(d.owner, token_program, 32);
    memcpy(s.data, m.key, 32); memcpy(d.data, m.key, 32); memcpy(s.data + 32, u.key, 32);
    wr(s.data + 64, 1000U); s.data[108] = d.data[108] = 1U; m.data[45] = 1U; m.data[44] = 6U;
    uint8_t ix[10] = {12U, 7U, 0, 0, 0, 0, 0, 0, 0, 6U};
    TrjittTokenAccount t[4] = {
        {.key = s.key, .owner = s.owner, .data = s.data, .data_len = 165U, .lamports = 1U, .is_writable = 1U},
        {.key = m.key, .owner = m.owner, .data = m.data, .data_len = 82U, .lamports = 1U},
        {.key = d.key, .owner = d.owner, .data = d.data, .data_len = 165U, .lamports = 1U, .is_writable = 1U},
        {.key = u.key, .owner = u.owner, .data = u.data, .data_len = 0U, .lamports = 1U, .is_signer = 1U}};
    double best = 1e9;
    uint64_t sum = 0U;
    for (int r = 0; r < 7; r++) {
        struct timespec x, y;
        clock_gettime(CLOCK_MONOTONIC, &x);
        for (int i = 0; i < 1000000; i++) {
            wr(ix + 1, (uint64_t)(i % 900) + 1U);
            __asm__ volatile("" ::: "memory");
            sum += trjitt_token_answer(t, 4U, ix, 10U);
        }
        clock_gettime(CLOCK_MONOTONIC, &y);
        const double ns = ((double)(y.tv_sec - x.tv_sec) * 1e9 + (double)(y.tv_nsec - x.tv_nsec)) / 1e6;
        if (ns < best) best = ns;
    }
    if (sum != 7U * 1000000U * 105U) FAIL("timed calls declined");
    printf("TransferChecked: %.1f ns an answer, best of 7\n", best);
    trjitt_host_free(prog[0]);
    trjitt_host_free(prog[1]);
    free_program(&image);
    free(elf);
    return 0;
}
