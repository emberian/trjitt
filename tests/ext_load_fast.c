/* cc -std=c11 -O2 -Iinclude tests/ext_load_fast.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o ext_load_fast && ./ext_load_fast
 *
 * Loads through the multi-region table (`TrjittNativeCtx.ext_regions_ptr`), checked against a
 * model written here and across code generators.
 *
 * A guest program walks a script in its flat input region. Each step loads 1, 2, 4 or 8 bytes
 * from an arbitrary 64-bit address and folds the value into r0, or makes a syscall on which
 * the host replaces the whole region table. The model resolves every address by a linear scan
 * of the table in force and predicts either the final r0 or the address of the first load
 * that must fault.
 *
 * The scripts aim at what a lookup that remembers its last answer can get wrong: the first and
 * last byte of an entry, a range that starts inside an entry and ends past it, the gap between
 * two entries, entries of length zero, adjacent entries, addresses below the first and above
 * the last entry, ranges that wrap past 2^64, and a table swapped for a shorter or shifted
 * one while an index into the old table is still remembered.
 *
 * Every script runs under the full, quick, compact and on-the-fly generators. All four must
 * agree with the model and with each other on exit code, r0, remaining compute units and the
 * fault fields. */
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Insn;
_Static_assert(sizeof(Insn) == 8, "unexpected sBPF instruction size");
#define I(op, dst, src, off, imm) { (op), (uint8_t)(((src) << 4) | (dst)), (off), (imm) }

#define INPUT 0x400000000ULL
#define MAX_REGIONS 40
#define MAX_STEPS 96
enum { OP_END = 0, OP_SWAP = 9 };

static const Insn CODE[] = {
    /*  0 */ I(0xbf, 6, 1, 0, 0),    /* mov64 r6, r1            script cursor */
    /*  1 */ I(0xb7, 0, 0, 0, 0),    /* mov64 r0, 0 */
    /*  2 */ I(0x79, 2, 6, 0, 0),    /* ldxdw r2, [r6+0]        address */
    /*  3 */ I(0x79, 3, 6, 8, 0),    /* ldxdw r3, [r6+8]        operation */
    /*  4 */ I(0x07, 6, 0, 0, 16),   /* add64 r6, 16 */
    /*  5 */ I(0x15, 3, 0, 19, 0),   /* jeq r3, 0, -> 25 */
    /*  6 */ I(0x15, 3, 0, 16, 9),   /* jeq r3, 9, -> 23 */
    /*  7 */ I(0x15, 3, 0, 4, 1),    /* jeq r3, 1, -> 12 */
    /*  8 */ I(0x15, 3, 0, 5, 2),    /* jeq r3, 2, -> 14 */
    /*  9 */ I(0x15, 3, 0, 6, 4),    /* jeq r3, 4, -> 16 */
    /* 10 */ I(0x79, 4, 2, 0, 0),    /* ldxdw r4, [r2+0] */
    /* 11 */ I(0x05, 0, 0, 5, 0),    /* ja -> 17 */
    /* 12 */ I(0x71, 4, 2, 0, 0),    /* ldxb r4, [r2+0] */
    /* 13 */ I(0x05, 0, 0, 3, 0),    /* ja -> 17 */
    /* 14 */ I(0x69, 4, 2, 0, 0),    /* ldxh r4, [r2+0] */
    /* 15 */ I(0x05, 0, 0, 1, 0),    /* ja -> 17 */
    /* 16 */ I(0x61, 4, 2, 0, 0),    /* ldxw r4, [r2+0] */
    /* 17 */ I(0xbf, 5, 0, 0, 0),    /* mov64 r5, r0            r0 := rotl(r0, 7) + r4 */
    /* 18 */ I(0x67, 0, 0, 0, 7),    /* lsh64 r0, 7 */
    /* 19 */ I(0x77, 5, 0, 0, 57),   /* rsh64 r5, 57 */
    /* 20 */ I(0x4f, 0, 5, 0, 0),    /* or64  r0, r5 */
    /* 21 */ I(0x0f, 0, 4, 0, 0),    /* add64 r0, r4 */
    /* 22 */ I(0x05, 0, 0, -21, 0),  /* ja -> 2 */
    /* 23 */ I(0x85, 0, 0, 0, 7),    /* call 7                  host swaps the region table */
    /* 24 */ I(0x05, 0, 0, -23, 0),  /* ja -> 2 */
    /* 25 */ I(0x95, 0, 0, 0, 0),    /* exit */
};

typedef struct { TrjittExtRegion r[MAX_REGIONS]; uint64_t n; } Table;

typedef struct {
    uint64_t script[2 * (MAX_STEPS + 1)];
    size_t   steps;
    Table    tables[2];
    uint8_t *backing[2][MAX_REGIONS];
} Case;

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return rng_state * 0x2545F4914F6CDD1DULL;
}
static uint64_t below(uint64_t n) { return rnd() % n; }

/* Sorted, pairwise disjoint entries above the script; lengths and gaps may be zero. */
static void make_table(Case *c, int t, uint64_t base) {
    Table *tb = &c->tables[t];
    tb->n = 1 + below(MAX_REGIONS);
    uint64_t at = base + below(64);
    for (uint64_t i = 0; i < tb->n; i++) {
        uint64_t len = below(8) == 0 ? 0 : 1 + below(300);
        uint8_t *mem = malloc(len + 16);
        for (uint64_t k = 0; k < len + 16; k++) mem[k] = (uint8_t)rnd();
        c->backing[t][i] = mem;
        tb->r[i] = (TrjittExtRegion){ .vm_addr = at, .len = len, .host_ptr = mem + 8, .flags = 0,
                                      .region_index = (uint32_t)i };
        at += len + (below(3) == 0 ? 0 : below(64));
    }
}

/* Host pointer for a load of `width` bytes at `addr`, or NULL when it must fault. */
static const uint8_t *model(const Case *c, const Table *tb, uint64_t addr, uint64_t width) {
    if (addr + width < addr) return NULL;
    uint64_t script_len = 16 * (c->steps + 1);
    if (addr >= INPUT && addr - INPUT <= script_len && width <= script_len - (addr - INPUT)) {
        return (const uint8_t *)c->script + (addr - INPUT);
    }
    for (uint64_t i = 0; i < tb->n; i++) {
        const TrjittExtRegion *r = &tb->r[i];
        if (addr >= r->vm_addr && addr - r->vm_addr <= r->len && width <= r->len - (addr - r->vm_addr)) {
            return r->host_ptr + (addr - r->vm_addr);
        }
    }
    return NULL;
}

static uint64_t pick_address(const Case *c, const Table *tb, uint64_t width, int valid_only) {
    for (;;) {
        const TrjittExtRegion *r = &tb->r[below(tb->n)];
        uint64_t a;
        switch (below(valid_only ? 4 : 12)) {
            case 0: a = r->vm_addr; break;                                      /* first byte */
            case 1: a = r->vm_addr + r->len - width; break;                     /* last bytes */
            case 2: a = r->vm_addr + (r->len ? below(r->len) : 0); break;       /* inside */
            case 3: a = INPUT + below(16 * (c->steps + 1)); break;              /* flat input */
            case 4: a = r->vm_addr + r->len - width + 1 + below(width); break;  /* crosses the end */
            case 5: a = r->vm_addr - 1 - below(8); break;                       /* before the entry */
            case 6: a = r->vm_addr + r->len + below(8); break;                  /* after the entry */
            case 7: a = tb->r[0].vm_addr - 1 - below(64); break;                /* below the table */
            case 8: a = tb->r[tb->n - 1].vm_addr + tb->r[tb->n - 1].len + below(4096); break;
            case 9: a = UINT64_MAX - below(width + 2); break;                   /* wraps */
            case 10: a = rnd(); break;
            default: a = 0x200000000ULL - 1 - below(16); break;                 /* below the stack */
        }
        if (!valid_only || model(c, tb, a, width)) return a;
    }
}

typedef struct { const Case *c; int active; TrjittNativeCtx *ctx; } Host;

static int64_t swap_table(TrjittNativeCtx *ctx) {
    Host *h = ctx->user_data;
    h->active ^= 1;
    ctx->ext_regions_ptr = h->c->tables[h->active].r;
    ctx->ext_regions_count = h->c->tables[h->active].n;
    return 0;
}

typedef struct { int64_t rc; uint64_t r0, fault_vaddr, halt_pc; int64_t cu; uint32_t fault_kind, fault_len; } Outcome;

static Outcome run(const TrjittHostProgram *prog, const Case *c) {
    Host h = { c, 0, NULL };
    uint64_t script_len = 16 * (c->steps + 1);
    TrjittNativeCtx ctx = {
        .cu = 100000, .syscall_trampoline = swap_table, .user_data = &h,
        .input_ptr = (uint8_t *)c->script, .input_len = script_len,
        .input_wptr = (uint8_t *)c->script, .input_wlen = 0,
        .ext_regions_ptr = c->tables[0].r, .ext_regions_count = c->tables[0].n,
    };
    ctx.regs[1] = INPUT;
    Outcome o;
    o.rc = trjitt_host_exec(prog, &ctx);
    o.r0 = ctx.regs[0];
    o.cu = ctx.cu;
    o.fault_vaddr = ctx.fault_vaddr;
    o.fault_kind = ctx.fault_kind;
    o.fault_len = ctx.fault_len;
    o.halt_pc = ctx.halt_pc;
    return o;
}

int main(void) {
    static const uint32_t flags[4] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_COMPACT,
                                       TRJITT_HOST_FLAG_LAZY };
    static const char *names[4] = { "full", "quick", "compact", "on-the-fly" };
    TrjittHostProgram *prog[4];
    for (int m = 0; m < 4; m++) {
        TrjittHostConfig cfg = { .max_call_depth = 64, .stack_frame_size = 4096, .flags = flags[m] };
        int64_t rc = trjitt_host_compile_with_config((const uint8_t *)CODE, sizeof(CODE), 0, 3, &cfg, &prog[m]);
        if (rc) { fprintf(stderr, "compile %s failed %" PRId64 "\n", names[m], rc); return 1; }
    }

    unsigned cases = 0, completed = 0, faulted = 0, loads = 0, swaps = 0;
    static const uint64_t widths[4] = { 1, 2, 4, 8 };
    for (unsigned n = 0; n < 4000; n++) {
        Case *c = calloc(1, sizeof(*c));
        c->steps = 1 + below(MAX_STEPS);
        make_table(c, 0, INPUT + 0x10000);
        make_table(c, 1, INPUT + 0x10000 + below(3) * 0x400);
        int valid_only = below(3) != 0;   /* two in three scripts run to completion */
        /* Write the script. Whether an address is valid depends on the table in force and on
         * the script's length, not on its contents, so addresses can be picked as it grows. */
        int active = 0;
        for (size_t s = 0; s < c->steps; s++) {
            if (below(6) == 0) {
                c->script[2 * s + 1] = OP_SWAP;
                active ^= 1;
                continue;
            }
            uint64_t width = widths[below(4)];
            c->script[2 * s] = pick_address(c, &c->tables[active], width, valid_only);
            c->script[2 * s + 1] = width;
        }
        /* Run the model over the finished script (loads may read the script itself). */
        uint64_t r0 = 0, fault_at = 0, fault_width = 0;
        int fault = 0;
        active = 0;
        for (size_t s = 0; s < c->steps; s++) {
            uint64_t addr = c->script[2 * s], op = c->script[2 * s + 1];
            if (op == OP_SWAP) { active ^= 1; swaps++; continue; }
            const uint8_t *p = model(c, &c->tables[active], addr, op);
            if (!p) { fault = 1; fault_at = addr; fault_width = op; break; }
            uint64_t v = 0;
            memcpy(&v, p, (size_t)op);
            r0 = ((r0 << 7) | (r0 >> 57)) + v;
            loads++;
        }

        Outcome first = {0};
        for (int m = 0; m < 4; m++) {
            Outcome o = run(prog[m], c);
            int ok = fault
                ? (o.rc == TRJITT_HOST_EXIT_ACCESS_VIOL && o.fault_vaddr == fault_at &&
                   o.fault_kind == TRJITT_FAULT_LOAD_AV)
                : (o.rc == TRJITT_HOST_EXIT_OK && o.r0 == r0 && o.fault_kind == TRJITT_FAULT_NONE);
            if (m == 0) first = o;
            int same = o.rc == first.rc && o.r0 == first.r0 && o.cu == first.cu &&
                       o.fault_vaddr == first.fault_vaddr && o.fault_kind == first.fault_kind &&
                       o.fault_len == first.fault_len && o.halt_pc == first.halt_pc;
            if (!ok || !same) {
                fprintf(stderr, "case %u under %s: rc %" PRId64 " r0 %#" PRIx64 " cu %" PRId64
                        " fault %#" PRIx64 " kind %u; model %s %#" PRIx64 " (width %" PRIu64
                        "); full gave rc %" PRId64 " r0 %#" PRIx64 " cu %" PRId64 "\n",
                        n, names[m], o.rc, o.r0, o.cu, o.fault_vaddr, o.fault_kind,
                        fault ? "faults at" : "returns", fault ? fault_at : r0, fault_width,
                        first.rc, first.r0, first.cu);
                return 1;
            }
        }
        cases++;
        if (fault) faulted++; else completed++;
        for (int t = 0; t < 2; t++) {
            for (uint64_t i = 0; i < c->tables[t].n; i++) free(c->backing[t][i]);
        }
        free(c);
    }
    for (int m = 0; m < 4; m++) trjitt_host_free(prog[m]);
    printf("ext_load_fast: %u scripts (%u ran to completion, %u faulted where the model says), "
           "%u loads, %u table swaps, 4 code generators agree\n", cases, completed, faulted, loads, swaps);
    return completed > 500 && faulted > 500 ? 0 : 1;
}
