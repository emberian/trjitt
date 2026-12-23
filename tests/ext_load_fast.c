/* cc -std=c11 -O2 -Iinclude tests/ext_load_fast.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o ext_load_fast && ./ext_load_fast [SCRIPTS [SEED]]
 *
 * Loads and stores through the multi-region table (`TrjittNativeCtx.ext_regions_ptr`), checked
 * against an interpreter written here and across code generators.
 *
 * A guest program walks a script in its flat input region. A step loads or stores 1, 2, 4 or 8
 * bytes at an arbitrary 64-bit address, makes two loads or a load, a store and a load off one
 * base (the shape that gets a shared window check), or makes a syscall on which the host
 * replaces the whole region table. Loaded values are folded into r0 and stores write r0, so a
 * wrong pointer shows in r0 or in memory. Entries are read-only, writable, pending copy-on-write
 * or growable; on a store fault the host copies or extends the entry and lets the store retry.
 *
 * The scripts aim at what a lookup that tries a guessed entry first can get wrong: the first and
 * last byte of an entry, a range that starts inside an entry and ends past it, the gap between
 * two entries, entries of length zero, adjacent entries, addresses below the first and above
 * the last entry, ranges that wrap past 2^64, a store right after a load that remembered a
 * read-only or copy-on-write entry, an entry whose backing just moved, and a table swapped for a
 * shorter or shifted one while an index into the old table is still remembered. Entries share a
 * page of the guess table, lie on different pages, or lie on pages that share a word (4 MiB
 * apart), and whenever the host is called it leaves the guesses, fills them for the table or
 * writes garbage over them.
 *
 * Every script runs under the full, quick, compact and on-the-fly generators. Each must agree
 * with the interpreter on exit code, r0, fault fields, all memory, the final tables and the
 * number of store-fault callbacks, and all must agree on the remaining compute units. */
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define INPUT 0x400000000ULL
#define HEAP  0x300000000ULL
#define HEAP_LEN 256
enum { MAX_REGIONS = 40, MAX_STEPS = 96, SLOT = 336 };
/* Script operations: a load of W is W, a store of W is 16 + W. */
enum { OP_END = 0, OP_SWAP = 9, OP_LOAD2 = 32, OP_MIXED = 33 };

typedef struct { TrjittExtRegion r[MAX_REGIONS]; uint64_t n; } Table;
typedef struct {
    uint64_t script[2 * (MAX_STEPS + 1)];
    Table    tables[2];
    int      active;
    uint32_t faults;                                /* store-fault callbacks */
    uint8_t  heap[HEAP_LEN];
    uint8_t  mem[2][2][MAX_REGIONS][SLOT];          /* table, original or private copy, entry */
} World;
static size_t steps;
static World start, want, got;

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return rng_state * 0x2545F4914F6CDD1DULL;
}
static uint64_t below(uint64_t n) { return rnd() % n; }

/* ---- the guest program ---- */
static uint8_t code[8 * 128];
static size_t code_len;
static void insn(uint8_t op, int dst, int src, int off, int32_t imm) {
    uint8_t b[4] = { op, (uint8_t)(src << 4 | dst), (uint8_t)off, (uint8_t)(off >> 8) };
    memcpy(code + 8 * code_len, b, 4);
    memcpy(code + 8 * code_len++ + 4, &imm, 4);
}
static void aim(size_t at, size_t target) {         /* branch at `at` goes to `target` */
    int16_t off = (int16_t)((int)target - (int)at - 1);
    memcpy(code + 8 * at + 2, &off, 2);
}
static void fold(int src) {                         /* r0 := rotl(r0, 7) + src */
    insn(0xbf, 5, 0, 0, 0); insn(0x67, 0, 0, 0, 7); insn(0x77, 5, 0, 0, 57);
    insn(0x4f, 0, 5, 0, 0); insn(0x0f, 0, src, 0, 0);
}
static void build_program(void) {
    static const int32_t ops[] = { OP_END, OP_SWAP, 1, 2, 4, 8, 17, 18, 20, 24, OP_LOAD2, OP_MIXED };
    enum { N = sizeof ops / sizeof *ops };
    size_t jump[N];
    insn(0xbf, 6, 1, 0, 0);                         /* r6 = script cursor */
    insn(0xb7, 0, 0, 0, 0);
    size_t top = code_len;
    insn(0x79, 2, 6, 0, 0);                         /* r2 = address, r3 = operation */
    insn(0x79, 3, 6, 8, 0);
    insn(0x07, 6, 0, 0, 16);
    for (int i = 0; i < N; i++) { jump[i] = code_len; insn(0x15, 3, 0, 0, ops[i]); }
    insn(0x95, 0, 0, 0, 0);
    for (int i = 0; i < N; i++) {
        aim(jump[i], code_len);
        switch (ops[i]) {
        case OP_END:   insn(0x95, 0, 0, 0, 0); continue;
        case OP_SWAP:  insn(0x85, 0, 0, 0, 7); insn(0xbf, 0, 7, 0, 0); break;
        case 1:        insn(0x71, 4, 2, 0, 0); fold(4); break;
        case 2:        insn(0x69, 4, 2, 0, 0); fold(4); break;
        case 4:        insn(0x61, 4, 2, 0, 0); fold(4); break;
        case 8:        insn(0x79, 4, 2, 0, 0); fold(4); break;
        case 17:       insn(0x73, 2, 0, 0, 0); break;
        case 18:       insn(0x6b, 2, 0, 0, 0); break;
        case 20:       insn(0x63, 2, 0, 0, 0); break;
        case 24:       insn(0x7b, 2, 0, 0, 0); break;
        case OP_LOAD2: insn(0x79, 4, 2, 0, 0); insn(0x79, 8, 2, 8, 0); fold(4); fold(8); break;
        case OP_MIXED: insn(0x79, 4, 2, 0, 0); insn(0x7b, 2, 0, 8, 0); insn(0x79, 8, 2, 16, 0); fold(4); fold(8); break;
        }
        insn(0xbf, 7, 0, 0, 0);                     /* r7 keeps r0 across the syscall */
        insn(0x05, 0, 0, 0, 0);
        aim(code_len - 1, top);
    }
}

/* ---- tables ---- */
/* Sorted, pairwise disjoint entries above the script; lengths and gaps may be zero. */
static void make_table(World *w, int t, uint64_t base) {
    static const uint32_t kinds[] = { 0, 0, 1, 1, 1, 1, 2, 2, 5, 6, 3 };
    Table *tb = &w->tables[t];
    tb->n = 1 + below(MAX_REGIONS);
    uint64_t at = base + below(64), spread = below(3);
    for (uint64_t i = 0; i < tb->n; i++) {
        uint64_t len = below(8) == 0 ? 0 : 1 + below(300);
        tb->r[i] = (TrjittExtRegion){ .vm_addr = at, .len = len, .flags = kinds[below(11)],
                                      .region_index = (uint32_t)(MAX_REGIONS * t + i) };
        at += len + (below(3) == 0 ? 0 : below(64));
        if (spread && below(3) == 0) at += spread == 1 ? 8192 * below(3) : (8192ULL * TRJITT_REGION_GUESS_COUNT) - below(2) * len;
    }
}
/* Point every entry of `w` at `w`'s own memory. */
static void bind(World *w) {
    for (int t = 0; t < 2; t++)
        for (uint64_t i = 0; i < w->tables[t].n; i++) w->tables[t].r[i].host_ptr = w->mem[t][0][i] + 8;
}
/* The host's answer to a store fault: 1 when the store may be retried. Any range that starts at
 * or after an entry and before the next one belongs to it. */
static int repair(World *w, uint64_t addr, uint64_t width) {
    Table *tb = &w->tables[w->active];
    w->faults++;
    int64_t i = (int64_t)tb->n - 1;
    while (i >= 0 && tb->r[i].vm_addr > addr) i--;
    if (i < 0) return 0;
    TrjittExtRegion *r = &tb->r[i];
    if ((r->flags & 3U) == 2U) {
        uint8_t *copy = w->mem[w->active][1][i] + 8;
        memcpy(copy, r->host_ptr, SLOT - 8);
        r->host_ptr = copy;
        r->flags = (r->flags & ~2U) | 1U;
        if (addr - r->vm_addr <= r->len && width <= r->len - (addr - r->vm_addr)) return 1;
    }
    uint64_t end = addr - r->vm_addr + width;
    if (!(r->flags & 4U) || end > SLOT - 16) return 0;
    if (i + 1 < (int64_t)tb->n && r->vm_addr + end > tb->r[i + 1].vm_addr) return 0;
    if (end > r->len) r->len = end;
    return 1;
}

/* ---- the interpreter ---- */
/* Host pointer for an access, or NULL when it must fault. Linear on purpose. */
static uint8_t *model(World *w, uint64_t addr, uint64_t width, int store) {
    uint64_t script_len = 16 * (steps + 1);
    if (addr + (width - 1) < addr) return NULL;
    if (!store && addr >= INPUT && addr - INPUT <= script_len && width <= script_len - (addr - INPUT))
        return (uint8_t *)w->script + (addr - INPUT);
    if (addr >= HEAP && addr - HEAP <= HEAP_LEN && width <= HEAP_LEN - (addr - HEAP)) return w->heap + (addr - HEAP);
    for (int again = 0; again < 3; again++) {
        Table *tb = &w->tables[w->active];
        int64_t i = (int64_t)tb->n - 1;
        while (i >= 0 && tb->r[i].vm_addr > addr) i--;
        if (i < 0) return NULL;
        TrjittExtRegion *r = &tb->r[i];
        int inside = addr - r->vm_addr <= r->len && width <= r->len - (addr - r->vm_addr);
        if (inside && (!store || (r->flags & 3U) == 1U)) return r->host_ptr + (addr - r->vm_addr);
        if (!store || !(inside ? (r->flags & 3U) == 2U : r->flags & 6U) || !repair(w, addr, width)) return NULL;
    }
    return NULL;
}
typedef struct { int fault, store; uint64_t r0, addr, width; } Result;
static uint64_t get(const uint8_t *p, uint64_t width) { uint64_t v = 0; memcpy(&v, p, width); return v; }
static uint64_t mix(uint64_t r0, uint64_t v) { return ((r0 << 7) | (r0 >> 57)) + v; }

static Result interpret(World *w) {
    Result o = { 0 };
    for (size_t s = 0; s < steps; s++) {
        uint64_t addr = w->script[2 * s], op = w->script[2 * s + 1];
        if (op == OP_SWAP) { w->active ^= 1; continue; }
        struct { uint64_t off, width; int store; } acc[3] = { { 0, op & 15U, op >= 16 }, { 8, 8, op == OP_MIXED }, { 16, 8, 0 } };
        int n = op == OP_LOAD2 ? 2 : op == OP_MIXED ? 3 : 1;
        if (n > 1) { acc[0].width = 8; acc[0].store = 0; }
        uint64_t v[3] = { 0 };
        for (int k = 0; k < n; k++) {
            uint64_t at = addr + acc[k].off;
            uint8_t *p = model(w, at, acc[k].width, acc[k].store);
            if (!p) { o.fault = 1; o.store = acc[k].store; o.addr = at; o.width = acc[k].width; return o; }
            if (acc[k].store) memcpy(p, &o.r0, acc[k].width);
            else v[k] = get(p, acc[k].width);
        }
        if (n == 1 && !acc[0].store) o.r0 = mix(o.r0, v[0]);
        if (n == 2) o.r0 = mix(mix(o.r0, v[0]), v[1]);
        if (n == 3) o.r0 = mix(mix(o.r0, v[0]), v[2]);
    }
    return o;
}

static uint64_t pick_address(const World *w, const Table *tb, uint64_t width, int store, int tame) {
    for (int tries = 0;; tries++) {
        const TrjittExtRegion *r = &tb->r[below(tb->n)];
        /* A store that should succeed needs an entry that is, or can become, writable. */
        if (tame && store && tries < 50 && (r->flags & 3U) != 1U && (r->flags & 3U) != 2U) continue;
        switch (below(tame ? 5 : 13)) {
            case 0: if (tame && r->len < width) continue; return r->vm_addr;                /* first byte */
            case 1: if (tame && r->len < width) continue; return r->vm_addr + r->len - width; /* last bytes */
            case 2: case 3:                                                                  /* inside */
                if (tame && r->len < width) continue;
                return r->vm_addr + (r->len >= width ? below(r->len - width + 1) : 0);
            case 4: return !store && below(2) ? INPUT + below(16 * steps + 1) : HEAP + below(HEAP_LEN - 24);
            case 5: return r->vm_addr + r->len - width + 1 + below(width);                   /* crosses the end */
            case 6: return r->vm_addr - 1 - below(8);                                        /* before the entry */
            case 7: return r->vm_addr + r->len + below(8);                                   /* after the entry */
            case 8: return tb->r[0].vm_addr - 1 - below(64);                                 /* below the table */
            case 9: return tb->r[tb->n - 1].vm_addr + tb->r[tb->n - 1].len + below(4096);
            case 10: return UINT64_MAX - below(width + 2);                                   /* wraps */
            case 11: return rnd();
            default: return 0x200000000ULL - 1 - below(16);                                  /* below the stack */
        }
    }
    (void)w;
}

static uint64_t mess_state = 0xD1B54A32D192ED03ULL; /* apart from `rnd`, which draws the scripts */
static void mess(TrjittNativeCtx *ctx) {
    mess_state = mess_state * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t v = mess_state >> 33;
    if (v % 4 == 0) return;
    if (v % 4 == 1) { trjitt_host_guess_regions(ctx); return; }
    for (unsigned i = 0; i < TRJITT_REGION_GUESS_COUNT; i++, v = v * 2654435761U + 7U)
        ctx->region_guess[i] = v & 0x8000U ? (uint32_t)(v % (MAX_REGIONS + 2)) : (uint32_t)(v * 0x9E3779B9U);
}

static int64_t host(TrjittNativeCtx *ctx) {
    World *w = ctx->user_data;
    if (ctx->fault_kind == TRJITT_FAULT_STORE_AV) {
        if (!repair(w, ctx->fault_vaddr, ctx->fault_len)) return ctx->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
        ctx->fault_kind = TRJITT_FAULT_NONE;
    } else {
        w->active ^= 1;
    }
    ctx->ext_regions_ptr = w->tables[w->active].r;
    ctx->ext_regions_count = w->tables[w->active].n;
    mess(ctx);
    return 0;
}

int main(int argc, char **argv) {
    static const uint32_t flags[4] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_COMPACT, TRJITT_HOST_FLAG_LAZY };
    static const char *names[4] = { "full", "quick", "compact", "on-the-fly" };
    unsigned scripts = argc > 1 ? (unsigned)atoi(argv[1]) : 4000;
    if (argc > 2) rng_state ^= strtoull(argv[2], NULL, 0) * 0xBF58476D1CE4E5B9ULL;
    TrjittHostProgram *prog[4];
    build_program();
    int modes = 4;
#if !defined(__x86_64__)
    modes = 2;                                      /* compact and on-the-fly are x86-64 only */
#endif
    for (int m = 0; m < modes; m++) {
        TrjittHostConfig cfg = { .max_call_depth = 64, .stack_frame_size = 4096, .flags = flags[m] };
        int64_t rc = trjitt_host_compile_with_config(code, 8 * code_len, 0, 3, &cfg, &prog[m]);
        if (rc) { fprintf(stderr, "compile %s failed %" PRId64 "\n", names[m], rc); return 1; }
    }

    unsigned completed = 0, load_faults = 0, store_faults = 0, accesses = 0, stores = 0, swaps = 0, repairs = 0;
    static const uint64_t widths[4] = { 1, 2, 4, 8 };
    for (unsigned n = 0; n < scripts; n++) {
        memset(&start, 0, offsetof(World, mem));
        for (size_t i = 0; i < sizeof start.mem; i += 8) { uint64_t v = rnd(); memcpy((uint8_t *)start.mem + i, &v, 8); }
        steps = 1 + below(MAX_STEPS);
        make_table(&start, 0, INPUT + 0x10000);
        make_table(&start, 1, INPUT + 0x10000 + below(3) * 0x400);
        int tame = below(3) != 0;
        int active = 0;
        for (size_t s = 0; s < steps; s++) {
            if (below(6) == 0) { start.script[2 * s + 1] = OP_SWAP; active ^= 1; continue; }
            uint64_t kind = below(10), width = widths[below(4)], op;
            int store = kind >= 4 && kind < 8;
            op = kind < 4 ? width : kind < 8 ? 16 + width : kind == 8 ? OP_LOAD2 : OP_MIXED;
            uint64_t reach = op == OP_LOAD2 ? 16 : op == OP_MIXED ? 24 : width;
            start.script[2 * s] = pick_address(&start, &start.tables[active], reach, store || op == OP_MIXED, tame);
            start.script[2 * s + 1] = op;
            accesses++; stores += store || op == OP_MIXED;
        }
        for (size_t s = 0; s < steps; s++) swaps += start.script[2 * s + 1] == OP_SWAP;

        memcpy(&want, &start, sizeof want);
        bind(&want);
        Result e = interpret(&want);
        repairs += want.faults;
        if (!e.fault) completed++; else if (e.store) store_faults++; else load_faults++;

        int64_t cu0 = 0; uint64_t pc0 = 0;
        for (int m = 0; m < modes; m++) {
            memcpy(&got, &start, sizeof got);
            bind(&got);
            TrjittNativeCtx c = {
                .cu = 100000, .syscall_trampoline = host, .user_data = &got,
                .heap_ptr = got.heap, .heap_len = HEAP_LEN, .heap_wptr = got.heap, .heap_wlen = HEAP_LEN,
                .input_ptr = (uint8_t *)got.script, .input_len = 16 * (steps + 1),
                .input_wptr = (uint8_t *)got.script, .input_wlen = 0,
                .ext_regions_ptr = got.tables[0].r, .ext_regions_count = got.tables[0].n,
            };
            c.regs[1] = INPUT;
            int64_t rc = trjitt_host_exec(prog[m], &c);
            if (m == 0) { cu0 = c.cu; pc0 = c.halt_pc; }
            int ok = e.fault
                ? rc == TRJITT_HOST_EXIT_ACCESS_VIOL && c.fault_vaddr == e.addr && c.fault_len == e.width &&
                  c.fault_kind == (e.store ? TRJITT_FAULT_STORE_AV : TRJITT_FAULT_LOAD_AV)
                : rc == TRJITT_HOST_EXIT_OK && c.regs[0] == e.r0 && c.fault_kind == TRJITT_FAULT_NONE;
            const char *what = !ok ? "result" : c.cu != cu0 || c.halt_pc != pc0 ? "compute units or halt pc"
                : got.faults != want.faults ? "store-fault callbacks" : got.active != want.active ? "active table"
                : memcmp(got.heap, want.heap, HEAP_LEN) || memcmp(got.mem, want.mem, sizeof got.mem) ||
                  memcmp(got.script, want.script, sizeof got.script) ? "memory" : NULL;
            for (int t = 0; t < 2 && !what; t++)
                for (uint64_t i = 0; i < want.tables[t].n && !what; i++) {
                    const TrjittExtRegion *a = &got.tables[t].r[i], *b = &want.tables[t].r[i];
                    if (a->len != b->len || a->flags != b->flags) what = "region table";
                }
            if (what) {
                fprintf(stderr, "script %u under %s: %s differs: rc %" PRId64 " r0 %#" PRIx64 " cu %" PRId64
                        " fault %#" PRIx64 " kind %u len %u, %u callbacks; expected %s r0 %#" PRIx64 " fault %#" PRIx64
                        " (width %" PRIu64 ", %s), %u callbacks\n", n, names[m], what, rc, c.regs[0], c.cu,
                        c.fault_vaddr, c.fault_kind, c.fault_len, got.faults, e.fault ? "a fault" : "success", e.r0,
                        e.addr, e.width, e.store ? "store" : "load", want.faults);
                return 1;
            }
        }
    }
    for (int m = 0; m < modes; m++) trjitt_host_free(prog[m]);
    printf("ext_load_fast: %u scripts (%u ran to completion, %u load and %u store faults as predicted), %u accesses, "
           "%u with a store, %u store-fault callbacks, %u table swaps, %d code generators agree\n", scripts, completed,
           load_faults, store_faults, accesses, stores, repairs, swaps, modes);
    unsigned some = scripts / 20;
    return completed > some && load_faults > some && store_faults > some && repairs > some ? 0 : 1;
}
