/* cc -std=c11 -O2 -Iinclude tests/overlap_cow.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o overlap_cow && ./overlap_cow [SCRIPTS [SEED]]
 *
 * Accounts of which a host tracks the 4 KiB chunks a program writes, shown to native code in
 * pieces that overlap (Trjitt/OverlapRegionLookup.lean, `glue`). A run of marked chunks is an entry
 * that is stored to directly. The rest calls the host on a store, goes on to the end of its
 * account, and starts 7 bytes before the end of the run in front of it. On a store fault the host
 * marks the chunks of the store and of the 7 bytes after it, and publishes a new table.
 *
 * What must hold for every load and store of up to 8 bytes inside an account:
 *   - it completes, wherever it lies: loads never reach the host;
 *   - a store calls the host at most once, and only if the last entry that starts at or below its
 *     address is not direct. (In the last 7 bytes of a run a guess or a window may name the direct
 *     entry, which holds the store: then there is no call.)
 *   - no byte changes in a chunk that is not marked.
 * A lookup that serves a store by the first entry that holds it reports an access violation at the
 * first store of `figure`.
 *
 * The guest walks a script in its flat input region. Loads are folded into r0 and stores write r0.
 * The guess table is left alone, filled by the host, or filled with one index, which is often that
 * of an entry that holds the access but calls the host. */
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define INPUT 0x400000000ULL
#define CHUNK 4096ULL
#define OVER  7ULL
enum { ACCTS = 3, CHUNKS = 6, STEPS = 160, ENTRIES = ACCTS * (CHUNKS + 2) };
enum { OP_END = 0, OP_LOAD2 = 32, OP_MIXED = 33 };          /* a load of W is W, a store of W is 16 + W */

typedef struct { uint64_t base, len; int writable; uint8_t marked[CHUNKS]; uint8_t *mem; } Account;
typedef struct {
    Account a[ACCTS]; int n;
    TrjittExtRegion t[ENTRIES]; uint64_t cnt;
    unsigned calls, needless; uint64_t r0; int guess;
} World;

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7; rng_state ^= rng_state >> 9;
    return rng_state * 0x2545F4914F6CDD1DULL;
}
static uint64_t below(uint64_t n) { return rnd() % n; }
static uint64_t least(uint64_t a, uint64_t b) { return a < b ? a : b; }

/* ---- the host ---- */
static void put(World *w, const Account *a, uint64_t lo, uint64_t hi, uint32_t flags) {
    w->t[w->cnt++] = (TrjittExtRegion){ a->base + lo, hi - lo, a->mem + lo, flags, (uint32_t)(a - w->a) };
}
static void publish(World *w) {
    w->cnt = 0;
    for (int i = 0; i < w->n; i++) {
        const Account *a = &w->a[i];
        uint32_t rest = a->writable ? TRJITT_EXT_REGION_COW : 0;
        uint64_t at = 0;
        for (uint64_t c = 0; c < CHUNKS && c * CHUNK < a->len; c++) {
            if (!a->marked[c]) continue;
            uint64_t lo = c * CHUNK;
            while (c < CHUNKS && a->marked[c]) c++;
            uint64_t hi = least(c * CHUNK, a->len);
            if (lo > at) put(w, a, at, a->len, rest);
            put(w, a, lo, hi, TRJITT_EXT_REGION_WRITABLE);
            at = hi == a->len ? hi : hi - OVER;
        }
        if (at < a->len) put(w, a, at, a->len, rest);
    }
}
static Account *owner(World *w, uint64_t addr, uint64_t width) {
    for (int i = 0; i < w->n; i++)
        if (addr >= w->a[i].base && addr - w->a[i].base + width <= w->a[i].len) return &w->a[i];
    return NULL;
}
static int mark(World *w, uint64_t addr, uint64_t width) {
    Account *a = owner(w, addr, width);
    w->calls++;
    if (!a || !a->writable) return 0;
    uint64_t lo = addr - a->base, hi = least(lo + width + OVER, a->len);
    for (uint64_t c = lo / CHUNK; c * CHUNK < hi; c++) a->marked[c] = 1;
    publish(w);
    return 1;
}
static void guess(World *w, TrjittNativeCtx *c) {
    if (w->guess == 1) trjitt_host_guess_regions(c);
    if (w->guess >= 2) for (unsigned i = 0; i < TRJITT_REGION_GUESS_COUNT; i++) c->region_guess[i] = (uint32_t)(w->guess - 2) % (uint32_t)w->cnt;
}
/* The entry that decides a store: the last one that starts at or below its address. */
static int direct(const World *w, uint64_t addr) {
    uint64_t i = w->cnt;
    while (i-- > 0) if (w->t[i].vm_addr <= addr) return (w->t[i].flags & 3U) == 1U;
    return 0;
}
static int64_t host(TrjittNativeCtx *c) {
    World *w = c->user_data;
    w->needless += c->fault_kind == TRJITT_FAULT_STORE_AV && direct(w, c->fault_vaddr);
    if (c->fault_kind != TRJITT_FAULT_STORE_AV || !mark(w, c->fault_vaddr, c->fault_len))
        return c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
    c->fault_kind = TRJITT_FAULT_NONE;
    c->ext_regions_ptr = w->t; c->ext_regions_count = w->cnt;
    guess(w, c);
    return 0;
}

/* ---- the model ---- */
static uint64_t mix(uint64_t r0, uint64_t v) { return ((r0 << 7) | (r0 >> 57)) + v; }
static uint64_t load(World *w, uint64_t addr, uint64_t width) {
    Account *a = owner(w, addr, width); uint64_t v = 0;
    memcpy(&v, a->mem + (addr - a->base), width);
    return v;
}
static int store(World *w, uint64_t addr, uint64_t width) {     /* 0 for a store to a read-only account */
    Account *a = owner(w, addr, width);
    if (!a->writable) return 0;
    if (!direct(w, addr)) mark(w, addr, width);
    if (!direct(w, addr)) { fprintf(stderr, "the model's store is not direct after a call\n"); exit(1); }
    memcpy(a->mem + (addr - a->base), &w->r0, width);
    return 1;
}
static int model(World *w, const uint64_t *s) {
    for (; s[1] != OP_END; s += 2) {
        if (s[1] < 16) w->r0 = mix(w->r0, load(w, s[0], s[1]));
        else if (s[1] < 32) { if (!store(w, s[0], s[1] - 16)) return 0; }
        else {
            uint64_t v = load(w, s[0], 8), u;
            if (s[1] == OP_MIXED && !store(w, s[0] + 8, 8)) return 0;
            u = load(w, s[0] + (s[1] == OP_MIXED ? 16 : 8), 8);
            w->r0 = mix(mix(w->r0, v), u);
        }
    }
    return 1;
}

/* ---- the guest ---- */
static uint8_t code[8 * 160];
static size_t len;
static void insn(uint8_t op, int dst, int src, int off, int32_t imm) {
    uint8_t b[4] = { op, (uint8_t)(src << 4 | dst), (uint8_t)off, (uint8_t)(off >> 8) };
    memcpy(code + 8 * len, b, 4); memcpy(code + 8 * len++ + 4, &imm, 4);
}
static void aim(size_t at, size_t to) { int16_t o = (int16_t)((int)to - (int)at - 1); memcpy(code + 8 * at + 2, &o, 2); }
static void fold(int src) {                                 /* r0 := rotl(r0, 7) + src */
    insn(0xbf, 5, 0, 0, 0); insn(0x67, 0, 0, 0, 7); insn(0x77, 5, 0, 0, 57); insn(0x4f, 0, 5, 0, 0); insn(0x0f, 0, src, 0, 0);
}
static void build(void) {
    static const int32_t ops[] = { OP_END, 1, 2, 4, 8, 17, 18, 20, 24, OP_LOAD2, OP_MIXED };
    static const uint8_t ld[9] = { 0, 0x71, 0x69, 0, 0x61, 0, 0, 0, 0x79 }, st[9] = { 0, 0x73, 0x6b, 0, 0x63, 0, 0, 0, 0x7b };
    enum { N = sizeof ops / sizeof *ops };
    size_t jump[N];
    insn(0xbf, 6, 1, 0, 0); insn(0xbf, 0, 2, 0, 0);         /* r6 = script, r0 = its start value */
    size_t top = len;
    insn(0x79, 2, 6, 0, 0); insn(0x79, 3, 6, 8, 0); insn(0x07, 6, 0, 0, 16);
    for (int i = 0; i < N; i++) { jump[i] = len; insn(0x15, 3, 0, 0, ops[i]); }
    insn(0x95, 0, 0, 0, 0);
    for (int i = 0; i < N; i++) {
        aim(jump[i], len);
        if (ops[i] == OP_END) { insn(0x95, 0, 0, 0, 0); continue; }
        if (ops[i] < 16) { insn(ld[ops[i]], 4, 2, 0, 0); fold(4); }
        else if (ops[i] < 32) insn(st[ops[i] - 16], 2, 0, 0, 0);
        else {
            insn(0x79, 4, 2, 0, 0);
            if (ops[i] == OP_MIXED) insn(0x7b, 2, 0, 8, 0);
            insn(0x79, 8, 2, ops[i] == OP_MIXED ? 16 : 8, 0);
            fold(4); fold(8);
        }
        insn(0x05, 0, 0, 0, 0); aim(len - 1, top);
    }
}

/* ---- running ---- */
static const uint32_t flags[4] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_COMPACT, TRJITT_HOST_FLAG_LAZY };
static const char *names[4] = { "full", "quick", "compact", "on-the-fly" };
#if defined(__x86_64__)
enum { MODES = 4 };
#else
enum { MODES = 2 };                                         /* compact and on-the-fly are x86-64 only */
#endif
static TrjittHostProgram *prog[MODES];
static uint8_t start_mem[ACCTS][CHUNKS * CHUNK], want_mem[ACCTS][CHUNKS * CHUNK], got_mem[ACCTS][CHUNKS * CHUNK];

/* Runs a script from `w` in every mode. Returns the most host calls it takes, or -1 when a mode is wrong. */
static int run(const char *name, const World *w, const uint64_t *script, size_t steps) {
    World want = *w;
    memcpy(want_mem, start_mem, sizeof want_mem);
    for (int i = 0; i < w->n; i++) want.a[i].mem = want_mem[i];
    publish(&want);
    int completes = model(&want, script), most = 0;
    for (int m = 0; m < MODES; m++) {
        World got = *w;
        memcpy(got_mem, start_mem, sizeof got_mem);
        for (int i = 0; i < w->n; i++) got.a[i].mem = got_mem[i];
        publish(&got);
        TrjittNativeCtx c = { .cu = 1000000, .syscall_trampoline = host, .user_data = &got,
            .input_ptr = (uint8_t *)script, .input_len = 16 * (steps + 1), .input_wptr = (uint8_t *)script,
            .ext_regions_ptr = got.t, .ext_regions_count = got.cnt };
        c.regs[1] = INPUT; c.regs[2] = w->r0;
        guess(&got, &c);
        int64_t rc = trjitt_host_exec(prog[m], &c);
        const char *bad = rc != (completes ? TRJITT_HOST_EXIT_OK : TRJITT_HOST_EXIT_ACCESS_VIOL) ? "exit code"
            : completes && c.regs[0] != want.r0 ? "r0" 
            : got.needless ? "a host call for a store that is direct"
            : memcmp(got_mem, want_mem, sizeof got_mem) ? "memory" : NULL;
        for (int i = 0; i < w->n && !bad; i++) {
            for (uint64_t k = 0; k < CHUNKS && !bad; k++)
                if (!got.a[i].marked[k] && memcmp(got_mem[i] + k * CHUNK, start_mem[i] + k * CHUNK, CHUNK)) bad = "a chunk that is not marked";
        }
        if (bad) {
            fprintf(stderr, "%s, %s: %s is wrong: exit %" PRId64 " at %#" PRIx64 " (%u bytes) after %u host calls, expected %s\n", name, names[m],
                    bad, rc, c.fault_vaddr, c.fault_len, got.calls, completes ? "success" : "a fault");
            return -1;
        }
        if ((int)got.calls > most) most = (int)got.calls;
    }
    return most;
}

/* The account of three chunks, the middle one marked, that the paper draws. */
static int figure(void) {
    static const struct { const char *name; uint64_t off, op; int calls; } one[] = {
        { "store at the start of the marked chunk", 4096, 24, 0 }, { "store in the marked chunk", 6000, 20, 0 },
        { "last direct store of the run", 8184, 17, 0 }, { "one byte in the last 7 of the run", 8186, 17, 1 },
        { "store across the end of the run", 8188, 24, 1 }, { "store across its start", 4092, 24, 1 },
        { "store before it", 100, 18, 1 }, { "store after it", 9000, 24, 1 }, { "last byte of the account", 12287, 17, 1 },
        { "load across the start of the run", 4095, 8, 0 }, { "load across its end", 8185, 8, 0 }, { "load over its last byte", 8191, 2, 0 } };
    int bad = 0;
    for (size_t i = 0; i < sizeof one / sizeof *one; i++)
        for (int g = 0; g < 5; g++) {
            World w = { .n = 1, .r0 = 0x1122334455667788ULL, .guess = g, .a = { { .base = INPUT + 0x100000, .len = 3 * CHUNK, .writable = 1, .marked = { 0, 1 } } } };
            /* the access twice: the second time it never calls the host */
            uint64_t s[6] = { w.a[0].base + one[i].off, one[i].op, w.a[0].base + one[i].off, one[i].op, 0, OP_END };
            int calls = run(one[i].name, &w, s, 2);
            int guessed = one[i].off == 8186 && calls == 0;
            if (calls != one[i].calls && !guessed) { fprintf(stderr, "%s, guesses %d: %d host calls, expected %d\n", one[i].name, g, calls, one[i].calls); bad++; }
        }
    return bad;
}

int main(int argc, char **argv) {
    unsigned scripts = argc > 1 ? (unsigned)atoi(argv[1]) : 3000, calls = 0;
    if (argc > 2) rng_state ^= strtoull(argv[2], NULL, 0) * 0xBF58476D1CE4E5B9ULL;
    build();
    for (int m = 0; m < MODES; m++) {
        TrjittHostConfig cfg = { .max_call_depth = 64, .stack_frame_size = 4096, .flags = flags[m] };
        int64_t rc = trjitt_host_compile_with_config(code, 8 * len, 0, 3, &cfg, &prog[m]);
        if (rc) { fprintf(stderr, "compile %s failed %" PRId64 "\n", names[m], rc); return 1; }
    }
    for (size_t i = 0; i < sizeof start_mem; i += 8) { uint64_t v = rnd(); memcpy((uint8_t *)start_mem + i, &v, 8); }
    if (figure()) return 1;
    static const uint64_t widths[4] = { 1, 2, 4, 8 };
    static uint64_t s[2 * (STEPS + 1)];
    for (unsigned n = 0; n < scripts; n++) {
        World w = { .n = 1 + (int)below(ACCTS), .r0 = rnd(), .guess = (int)below(8) };
        uint64_t at = INPUT + 0x100000 + below(4096);
        for (int i = 0; i < w.n; i++) {
            Account *a = &w.a[i];
            a->base = at; a->writable = below(5) != 0;
            a->len = below(3) ? CHUNK * (1 + below(CHUNKS)) : 32 + below(CHUNKS * CHUNK - 32);
            for (uint64_t c = 0; c * CHUNK < a->len; c++) a->marked[c] = a->writable && below(3) == 0;
            at += a->len + (below(2) ? 0 : below(20000));
        }
        size_t steps = 1 + below(STEPS);
        for (size_t k = 0; k < steps; k++) {
            uint64_t width = widths[below(4)], kind = below(10), op = kind < 4 ? width : kind < 8 ? 16 + width : kind == 8 ? OP_LOAD2 : OP_MIXED;
            uint64_t reach = op == OP_LOAD2 ? 16 : op == OP_MIXED ? 24 : width;
            Account *a = &w.a[below((uint64_t)w.n)];
            for (int try = 0; try < 40 && !a->writable && (op == OP_MIXED || (op >= 16 && op < 32)); try++) a = &w.a[below((uint64_t)w.n)];
            if (!a->writable && op >= 16 && op != OP_LOAD2 && below(50)) { op = 8; reach = 8; }
            uint64_t off = below(a->len - reach + 1), edge = CHUNK * (1 + below(CHUNKS)) - below(reach + 9);
            if (below(3) && edge <= a->len - reach) off = edge;
            s[2 * k] = a->base + off; s[2 * k + 1] = op;
        }
        s[2 * steps] = 0; s[2 * steps + 1] = OP_END;
        char name[32]; snprintf(name, sizeof name, "script %u", n);
        int c = run(name, &w, s, steps);
        if (c < 0) return 1;
        calls += (unsigned)c;
    }
    printf("overlap_cow: %u scripts in %d modes, %u host calls\n", scripts, MODES, calls);
    return 0;
}
