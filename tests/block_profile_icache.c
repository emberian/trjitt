/* SPDX-License-Identifier: Apache-2.0 */
/* What a layout learned from noted runs is worth in code lines, and that the profile and the compiler mean the same blocks.
 *   block_profile_icache LEADERS    (a file of tests/BlockLeaders.lean)
 * 1. The block starts of `trjitt_profile_program` are those of the compiler, for every opcode in every version and for whole programs.
 * 2. A chain of checks that are not taken, each over an error block: the way through is one stretch, and nothing of it is missing.
 * 3. Made-up runs of the programs in the file, noted as an interpreter notes them (behind every jump, call and return, taken or
 *    not): every block entered is in the order, and other runs touch no more lines than in program order. Sizes are modelled. */
#include "../ffi/block_profile.c"

#include <stdio.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)

static uint64_t put(uint8_t op, uint8_t regs, int16_t off, int32_t imm) { return op | (uint64_t)regs << 8 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32; }

static void untaken_chain(void) {
    enum { N = 40 };                                                /* check i at 5i: load, jne error; behind it: work, ja over the error; error */
    uint64_t t[5 * N + 1]; uint32_t starts[2 * N + 1], cnt = 0, order[4 * N];
    for (int i = 0; i < N; i++) {
        t[5 * i] = put(0x79, 0x10, 0, 0); t[5 * i + 1] = put(0x55, 0, 2, 0); t[5 * i + 2] = put(0x07, 0, 0, 1);
        t[5 * i + 3] = put(0x05, 0, 1, 0); t[5 * i + 4] = put(0x95, 0, 0, 0);
    }
    t[5 * N] = put(0x95, 0, 0, 0);
    starts[cnt++] = 0;
    for (int i = 0; i < N; i++) { starts[cnt++] = 5U * i + 2U; starts[cnt++] = 5U * i + 5U; }
    TrjittBlockProfile *p = trjitt_profile_new();
    CHECK(!trjitt_profile_program(p, (const uint8_t *)t, sizeof t, 0, NULL, 0));
    for (int r = 0; r < 9; r++) CHECK(!trjitt_profile_add_run(p, 1, starts, cnt));
    uint32_t fail[4] = { 0, 2, 5, 9 };                              /* one run fails in its second check */
    CHECK(!trjitt_profile_add_run(p, 1, fail, 4));
    CHECK(trjitt_profile_order(p, order, 4 * N) == cnt + 1 && !memcmp(order, starts, 4U * cnt) && order[cnt] == 9);
    trjitt_profile_free(p);
}

typedef struct { const uint8_t *text; uint32_t ver, slots, entry, *next, *at; uint64_t *seen; uint32_t seed; } Prog;      /* next: end of the block that starts here, 0: none does */
static uint32_t rnd(uint32_t *s) { *s = *s * 1664525U + 1013904223U; return *s >> 8; }

/* A run: blocks entered, in *blocks (with repeats), and what the interpreter notes, in *noted. */
static uint32_t walk(const Prog *g, uint32_t from, uint32_t seed, uint32_t *blocks, uint32_t max, uint32_t *noted, uint32_t *noted_cnt) {
    uint32_t stack[64], depth = 0, n = 0, m = 0, pc = from; int jumped = 1;
    memset(g->seen, 0, 8U * (size_t)g->slots);                      /* times entered; bit 63: noted */
    while (n < max && pc < g->slots && g->next[pc]) {
        if (jumped && !(g->seen[pc] >> 63)) { g->seen[pc] |= 1ULL << 63; noted[m++] = pc; }
        blocks[n++] = pc; g->seen[pc]++;
        const uint32_t end = g->next[pc], j = end - 1U; const uint8_t *w = g->text + 8U * (size_t)j, op = w[0];
        const int ends = ((op & 7U) == 5U || ((op & 7U) == 6U && g->ver >= 3U)) && !(end >= 2U && g->text[8U * (size_t)(end - 2U)] == 0x18U && end - 2U >= pc && op == 0U);
        jumped = ends; int16_t off; int32_t imm; memcpy(&off, w + 2, 2U); memcpy(&imm, w + 4, 4U);
        if (!ends || op == 0x8dU) pc = end;
        else if (op == 0x85U) { if (w[1] >> 4 == 1U && depth < 64U) { stack[depth++] = end; pc = end + (uint32_t)imm; } else pc = end; }
        else if (op == 0x95U || op == 0x9dU) { if (!depth) break; pc = stack[--depth]; }
        else if (op == 5U) pc = end + (uint32_t)(int32_t)off;
        else {                                                      /* each jump has a usual way; a loop is left after a few rounds */
            uint32_t usual = mix32(j + 1U) % 10U < 2U, odd = rnd(&seed) % 100U < 4U;
            int taken = (int)(usual ^ odd); if ((g->seen[pc] & 0xffffU) > 6U) taken = (int)(rnd(&seed) & 1U);
            pc = taken ? end + (uint32_t)(int32_t)off : end;
        }
    }
    *noted_cnt = m;
    return n;
}

enum { MAX = 60000, KINDS = 6, RUNS = 32 };
typedef struct { double lines, jumps; } Cost;
static Cost cost(const Prog *g, const uint32_t *order, uint32_t cnt, const uint32_t *from, uint32_t *blocks, uint32_t *noted) {
    uint32_t a = 0, m; size_t lines = 0, jumps = 0; const uint32_t none = UINT32_MAX;
    for (uint32_t i = 0; i < g->slots; i++) g->at[i] = none;
    for (uint32_t i = 0; i < cnt; i++) if (g->next[order[i]] && g->at[order[i]] == none) { g->at[order[i]] = a; a += 10U + 11U * (g->next[order[i]] - order[i]); }
    for (uint32_t i = 0; i < g->slots; i++) if (g->next[i] && g->at[i] == none) { g->at[i] = a; a += 10U + 11U * (g->next[i] - i); }
    uint32_t *line = calloc(a / 64U + 2U, 4U); CHECK(line);
    for (uint32_t r = 1; r <= RUNS; r++) {
        uint32_t n = walk(g, from[r % KINDS], g->seed + 1000U + r, blocks, MAX, noted, &m);
        for (uint32_t i = 0; i < n; i++) {
            const uint32_t b = g->at[blocks[i]], e = b + 10U + 11U * (g->next[blocks[i]] - blocks[i]);
            for (uint32_t l = b / 64U; l <= (e - 1U) / 64U; l++) if (line[l] != r) { line[l] = r; lines++; }
            jumps += i + 1U < n && g->at[blocks[i + 1U]] != e;
        }
    }
    free(line);
    return (Cost){ (double)lines / RUNS, (double)jumps / RUNS };
}

static void runs_of(const Prog *g) {
    uint32_t *blocks = malloc(4U * MAX), *noted = malloc(4U * MAX), *order = malloc(4U * ((size_t)g->slots + 1U)), from[KINDS], k = 0, m, s = g->seed; CHECK(blocks && noted && order);
    for (uint32_t tries = 0; k < KINDS && tries < 5000U; tries++) { /* where calls go to and a run is long */
        uint32_t f = rnd(&s) % g->slots; const uint8_t *w = g->text + 8U * (size_t)f; int32_t imm; memcpy(&imm, w + 4, 4U);
        if (w[0] != 0x85U || w[1] >> 4 != 1U || !g->next[f + 1U]) continue;
        if (walk(g, f + 1U + (uint32_t)imm, g->seed, blocks, MAX, noted, &m) > 200U || tries > 4000U) from[k++] = f + 1U + (uint32_t)imm;
    }
    if (k < KINDS) { free(blocks); free(noted); free(order); return; }
    TrjittBlockProfile *p = trjitt_profile_new(); CHECK(p && !trjitt_profile_program(p, g->text, 8ULL * g->slots, g->ver, NULL, 0));
    uint8_t *in = calloc(g->slots, 1U); CHECK(in);
    for (uint32_t r = 1; r <= RUNS; r++) {
        const uint32_t n = walk(g, from[r % KINDS], g->seed + r, blocks, MAX, noted, &m);
        for (uint32_t i = 0; i < n; i++) in[blocks[i]] = 1U;
        CHECK(!trjitt_profile_add_run(p, r % KINDS, noted, m));
    }
    const int64_t c = trjitt_profile_order(p, order, g->slots); CHECK(c > 0 && c <= g->slots);
    for (int64_t i = 0; i < c; i++) in[order[i]] |= 2U;
    for (uint32_t i = 0; i < g->slots; i++) CHECK(!(in[i] & 1U) || in[i] & 2U);      /* entered: in the order */
    const Cost was = cost(g, NULL, 0, from, blocks, noted), is = cost(g, order, (uint32_t)c, from, blocks, noted);
    printf("  %7u slots, %5ld blocks learned: %7.0f lines a run in program order, %7.0f learned (%+.0f%%); %7.0f jumps away, %7.0f\n", g->slots, (long)c, was.lines, is.lines, 100. * (is.lines / was.lines - 1.), was.jumps, is.jumps);
    CHECK(is.lines <= was.lines && is.jumps <= was.jumps);
    trjitt_profile_free(p); free(in); free(blocks); free(noted); free(order);
}

int main(int argc, char **argv) {
    untaken_chain();
    CHECK(argc == 2); FILE *h = fopen(argv[1], "rb"); CHECK(h); fseek(h, 0, SEEK_END); const size_t words = (size_t)ftell(h) / 4U; rewind(h);
    uint32_t *f = malloc(4U * words); CHECK(f && fread(f, 4U, words, h) == words); fclose(h);
    size_t at = 0; uint32_t programs = 0, by[4] = { 0 }, registry = 0;
    while (at < words) {
        const uint32_t ver = f[at], entry = f[at + 1], funcs = f[at + 2], slots = f[at + 3]; at += 4;
        const uint32_t *reg = f + at; at += 2U * (size_t)funcs; const uint8_t *text = (const uint8_t *)(f + at); at += 2U * (size_t)slots; const uint32_t *leader = f + at; at += (slots + 31U) / 32U; CHECK(at <= words && ver < 4U);
        TrjittBlockProfile *p = trjitt_profile_new(); CHECK(p && !trjitt_profile_program(p, text, 8ULL * slots, ver, reg, funcs));
        for (uint32_t i = 0; i < slots; i++) {
            const int ours = !!(p->at[i] & START), theirs = leader[i / 32U] >> (i % 32U) & 1U; int named = i == 0U || i == entry;
            for (uint32_t j = 0; ver < 3U && j < funcs; j++) named |= reg[2U * j + 1U] == i;
            if (ours != theirs && !named) { fprintf(stderr, "FAIL version %u, %u slots, %u functions, slot 1 is %016llx: slot %u is a start for the %s only\n", ver, slots, funcs, (unsigned long long)*(const uint64_t *)(const void *)(text + 8), i, ours ? "profile" : "compiler"); return 1; }
        }
        programs++; by[ver]++; registry += funcs != 0U;
        if (slots > 1000U) {
            Prog g = { .text = text, .ver = ver, .slots = slots, .entry = entry, .next = calloc(slots + 1U, 4U), .at = malloc(4U * (size_t)slots), .seen = malloc(8U * (size_t)slots), .seed = slots }; CHECK(g.next && g.at && g.seen);
            for (uint32_t i = slots, e = slots; i-- > 0U;) if (i == 0U || leader[i / 32U] >> (i % 32U) & 1U) { g.next[i] = e; e = i; }
            runs_of(&g); free(g.next); free(g.at); free(g.seen);
        }
        trjitt_profile_free(p);
    }
    CHECK(by[0] && by[1] && by[2] && by[3] && registry);
    printf("block_profile_icache: ok, starts agree for %u programs (%u, %u, %u, %u by version, %u with a registry)\n", programs, by[0], by[1], by[2], by[3], registry);
    free(f);
    return 0;
}
