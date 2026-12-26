/* SPDX-License-Identifier: Apache-2.0 */
/*
 * One prefix, a tree of paths, and the program for the rest (`trjitt_hybrid_*` in include/trjitt_host.h): the run-time side of
 * `Trjitt/Decompile/SlotSpecFissionBridge.lean`.
 *
 * The recorder runs the instructions behind the prefix on a copy and keeps what depends on a varying byte. It reads sBPF v0 to v3, with
 * and without gaps between the stack frames, follows internal and indirect calls, and has words for the memory system calls and the sysvar
 * getters. A log of a message in the read-only data is made by the host, on the way to the leaf. Where the recorder meets something else (an
 * invocation, another log, an address derivation, a fault) the path ends in a place that goes to the native code. A subtree without a leaf is
 * not evaluated.
 *
 * The theorem is about the plan of the Lean module, not about this C; `tests/slotspec_fission_tree.c` compares this C with `Sbpf.runFuel`.
 */
#include "trjitt_host.h"

#include <stdlib.h>
#include <string.h>

/* The tree as x86-64 code; elsewhere, and with TRJITT_HYBRID_NO_CODE, it is interpreted. */
#if defined(__x86_64__) && !defined(TRJITT_HYBRID_NO_CODE)
#define HYBRID_CODE 1
#include "pool_fission_asm.h"
#include <sys/mman.h>
#include <unistd.h>
#endif

#define MM_STACK 0x200000000ULL
#define TAG_STACK 0xFFFFFFFDU
#define TAG_HEAP  0xFFFFFFFEU
#define TAG_INPUT 0xFFFFFFFFU
#define SOL_LOG   0x207559bdU
#define G_RODATA  UINT32_MAX    /* the read-only data, as a region of the recorder */

#define MAX_EXT    256U
#define MAX_VALUES (1U << 16)
#define MAX_STEPS  200000U
#define MAX_FRAMES 64U

/* ---- values ---------------------------------------------------------------------------------- */

/* An operation on values. The constants are values too: they are written when they are made and never again. */
enum {
    V_CONST, V_REG, V_LOAD1, V_LOAD2, V_LOAD4, V_LOAD8,
    V_ADD, V_SUB, V_MUL, V_DIV, V_MOD, V_OR, V_AND, V_XOR, V_LSH, V_RSH, V_ARSH,
    V_ADD32, V_SUB32, V_MUL32, V_DIV32, V_MOD32, V_LSH32, V_RSH32, V_ARSH32, V_ZEXT32,
    V_BSWAP16, V_BSWAP32, V_BSWAP64,
    V_SDIV, V_SMOD, V_SDIV32, V_SMOD32, V_UMULH, V_SMULH,
    V_EQ, V_LTU, V_LTS
};

typedef struct Value {
    uint8_t  op;
    uint8_t  bits;  /* the value is below 2^bits */
    uint32_t a, b;  /* values; a load: region and offset; V_REG: the register */
} Value;

/* A value as a run computes it: `v[to] = op(v[a], v[b])`. */
typedef struct Step { uint32_t op, to, a, b; } Step;

typedef struct Store {
    uint32_t region, off, value;
    uint32_t width;
} Store;

/* A `sol_log_` of the path, and the units used when it is made. */
typedef struct Log { uint64_t va, len; uint32_t units; } Log;

enum { N_OPEN, N_COLD, N_BRANCH, N_LEAF };

typedef struct Node {
    uint8_t  kind;
    uint8_t  live;         /* a leaf is here or below: worth evaluating */
    uint32_t first, n;     /* what to compute on arriving: `step[first .. first + n)` */
    uint32_t cond;         /* N_BRANCH: `yes` when this value is not zero */
    uint32_t yes, no;
    uint32_t store0, n_stores, log0, n_logs, r0, units, halt_pc;  /* N_LEAF */
} Node;

typedef struct Run { uint32_t region, off, len, at; } Run;   /* `len` bytes that every call has, at `guard + at` */

/* The regions by number: the table's, then input, stack, heap. */
typedef struct Mem {
    uint8_t *ptr;
    uint64_t va, len;
    uint8_t  writable;
} Mem;

/* What a sysvar getter writes. */
typedef struct Getter { uint32_t hash, len; uint8_t image[40]; } Getter;

struct TrjittHybridTree {
    const TrjittHostProgram *whole;
    const uint8_t *text;
    uint64_t       slots;
    uint32_t       ver;
    uint64_t       frame;      /* bytes of a stack frame */
    Getter         getter[4];  uint32_t n_getter;
    TrjittHostConfig cfg;
    uint32_t       spec_flags;
    TrjittFastPrefix *fp;
    TrjittFastPrefixInfo pinfo;
    trjitt_fn_t    fn;
    const uint8_t *leader;  /* borrowed with whole; NULL for a private residual */
    int32_t        phi;
    uint64_t       code_len;

    /* the kind of call */
    TrjittNativeCtx shape;     /* the template's context; its pointers are compared where the caller promises the bytes behind them */
    TrjittExtRegion ext[MAX_EXT];
    uint32_t n_ext, n_mem;
    Run     *runs;   uint32_t n_runs;
    uint8_t *guard;  uint32_t guard_len;
    uint8_t *known[MAX_EXT + 3]; /* behind the prefix: 1 where a byte is the same in every call */

    /* the prefix */
    uint64_t base[11];
    const TrjittFastRegPatch *rp; uint32_t n_rp;
    struct { uint32_t reg, region, off; } word[11];   /* registers that are eight bytes in a row */
    uint32_t n_word, words;                            /* `words`: those registers, as bits */
    const TrjittFastMemPatch *mp; uint32_t n_mp;
    const uint8_t *pool;
    uint8_t *stage;  uint32_t stage_len;

    /* the paths */
    Value    *val;   uint32_t n_val;
    uint64_t *v;
    uint32_t *hash;
    Node     *node;  uint32_t n_node, cap_node;
    Store    *store; uint32_t n_store, cap_store;
    Log      *log;   uint32_t n_log, cap_log;
    Step     *step;  uint32_t n_step, cap_step;
    uint32_t *stamp, epoch;     /* scratch of `seal` */
    uint32_t  path_values;

    /* `code(v, regions, registers)`: every value on the way, and the node the call ends at; or NULL */
    uint32_t (*code)(uint64_t *v, uint8_t *const *ptr, const uint64_t *regs);
    size_t    code_map;
    /* `put(regions)`: the patches of stack and heap; or NULL */
    void    (*put)(uint8_t *const *ptr);
    size_t    put_map;
};

static uint64_t mask_of(uint32_t w) { return w >= 8U ? ~0ULL : (1ULL << (8U * w)) - 1ULL; }

static inline uint64_t rd(const uint8_t *p, uint32_t w) {
    switch (w) {
        case 1: return *p;
        case 2: { uint16_t x; memcpy(&x, p, 2); return x; }
        case 4: { uint32_t x; memcpy(&x, p, 4); return x; }
        default: { uint64_t x; memcpy(&x, p, 8); return x; }
    }
}

static inline void wr(uint8_t *p, uint32_t w, uint64_t x) {
    switch (w) {
        case 1: *p = (uint8_t)x; break;
        case 2: { uint16_t y = (uint16_t)x; memcpy(p, &y, 2); break; }
        case 4: { uint32_t y = (uint32_t)x; memcpy(p, &y, 4); break; }
        default: memcpy(p, &x, 8);
    }
}

static uint64_t sx32(uint32_t x) { return (uint64_t)(int64_t)(int32_t)x; }

/* The operations on two words, for the run and for the recorder. A division is made only where it is known not to stop the program. */
#define WORD_OPS(a, b, give)                                              \
    case V_ADD: give(a + b);                                              \
    case V_SUB: give(a - b);                                              \
    case V_MUL: give(a * b);                                              \
    case V_DIV: give(a / b);                                              \
    case V_MOD: give(a % b);                                              \
    case V_OR:  give(a | b);                                              \
    case V_AND: give(a & b);                                              \
    case V_XOR: give(a ^ b);                                              \
    case V_LSH: give(a << (b & 63U));                                     \
    case V_RSH: give(a >> (b & 63U));                                     \
    case V_ARSH: give((uint64_t)((int64_t)a >> (b & 63U)));               \
    case V_ADD32: give(sx32((uint32_t)a + (uint32_t)b));                  \
    case V_SUB32: give(sx32((uint32_t)a - (uint32_t)b));                  \
    case V_MUL32: give(sx32((uint32_t)a * (uint32_t)b));                  \
    case V_DIV32: give((uint32_t)a / (uint32_t)b);                        \
    case V_MOD32: give((uint32_t)a % (uint32_t)b);                        \
    case V_LSH32: give((uint32_t)((uint32_t)a << (b & 31U)));             \
    case V_RSH32: give((uint32_t)a >> (b & 31U));                         \
    case V_ARSH32: give((uint32_t)((int32_t)(uint32_t)a >> (b & 31U)));   \
    case V_ZEXT32: give((uint32_t)a);                                     \
    case V_BSWAP16: give(__builtin_bswap16((uint16_t)a));                 \
    case V_BSWAP32: give(__builtin_bswap32((uint32_t)a));                 \
    case V_BSWAP64: give(__builtin_bswap64(a));                           \
    case V_SDIV: give((uint64_t)((int64_t)a / (int64_t)b));               \
    case V_SMOD: give((uint64_t)((int64_t)a % (int64_t)b));               \
    case V_SDIV32: give((uint32_t)((int32_t)(uint32_t)a / (int32_t)(uint32_t)b)); \
    case V_SMOD32: give((uint32_t)((int32_t)(uint32_t)a % (int32_t)(uint32_t)b)); \
    case V_UMULH: give((uint64_t)((unsigned __int128)a * b >> 64));       \
    case V_SMULH: give((uint64_t)((__int128)(int64_t)a * (int64_t)b >> 64)); \
    case V_EQ:  give(a == b);                                             \
    case V_LTU: give(a < b);                                              \
    case V_LTS: give((int64_t)a < (int64_t)b);

static uint64_t apply(uint8_t op, uint64_t a, uint64_t b) {
#define GIVE(x) return (x)
    switch (op) { WORD_OPS(a, b, GIVE) default: return 0U; }
#undef GIVE
}

static uint32_t value(TrjittHybridTree *t, uint8_t op, uint8_t bits, uint32_t a, uint32_t b, uint64_t k) {
    uint64_t h = ((uint64_t)op * 0x9E3779B97F4A7C15ULL) ^ (((uint64_t)a << 32 | b) * 0xC2B2AE3D27D4EB4FULL) ^ (k * 0x165667B19E3779F9ULL);
    h ^= h >> 29;
    for (uint32_t i = (uint32_t)h & (2U * MAX_VALUES - 1U);; i = (i + 1U) & (2U * MAX_VALUES - 1U)) {
        uint32_t at = t->hash[i];
        if (at == 0U) {
            if (t->n_val == MAX_VALUES) return 0U;
            at = t->n_val++;
            t->val[at] = (Value){ .op = op, .bits = bits, .a = a, .b = b };
            t->v[at] = op == V_CONST ? k : 0ULL;
            t->hash[i] = at;
            return at;
        }
        const Value *q = &t->val[at];
        if (q->op == op && q->a == a && q->b == b && (op != V_CONST || t->v[at] == k)) return at;
    }
}

/* ---- the call's regions ---------------------------------------------------------------------- */

static uint32_t region_of_tag(const TrjittHybridTree *t, uint32_t tag) {
    return tag == TAG_INPUT ? t->n_ext : tag == TAG_STACK ? t->n_ext + 1U : tag == TAG_HEAP ? t->n_ext + 2U : tag;
}

static inline void mem_table(const TrjittHybridTree *t, const TrjittNativeCtx *c, uint8_t *ptr[]) {
    for (uint32_t i = 0; i < t->n_ext; i++) ptr[i] = c->ext_regions_ptr[i].host_ptr;
    ptr[t->n_ext] = c->input_ptr;
    ptr[t->n_ext + 1U] = c->stack_ptr;
    ptr[t->n_ext + 2U] = c->heap_ptr;
}

static inline int low(const void *p) { return ((uint64_t)(uintptr_t)p >> 47) == 0U; }

/* **The guards**: the shape of the call, its registers, that no two regions of the table share memory, and the bytes that all calls
 * have. Nothing is written before they hold. */
static int guards(const TrjittHybridTree *t, const TrjittNativeCtx *c) {
    const TrjittNativeCtx *s = &t->shape;
    if (c->ext_regions_count != t->n_ext || c->input_len != s->input_len || c->stack_len != s->stack_len || c->heap_len != s->heap_len ||
        c->rodata_ptr != s->rodata_ptr || c->rodata_len != s->rodata_len || c->rodata_vaddr != s->rodata_vaddr ||
        c->input_wlen != s->input_wlen || c->stack_wlen != s->stack_wlen || c->heap_wlen != s->heap_wlen ||
        c->stack_wptr != c->stack_ptr || c->heap_wptr != c->heap_ptr || (c->input_wlen != 0U && c->input_wptr != c->input_ptr) ||
        memcmp(c->regs, s->regs, sizeof(c->regs)) != 0 || !low(c) || !low(c->input_ptr) || !low(c->stack_ptr) || !low(c->heap_ptr) ||
        !low(c->ext_regions_ptr)) return 0;
    const TrjittExtRegion *r = c->ext_regions_ptr;
    uintptr_t end = 0;
    int ordered = 1;
    for (uint32_t i = 0; i < t->n_ext; i++) {
        if (r[i].vm_addr != t->ext[i].vm_addr || r[i].len != t->ext[i].len || r[i].flags != t->ext[i].flags || !low(r[i].host_ptr)) return 0;
        if (r[i].len == 0U) continue;
        ordered &= (uintptr_t)r[i].host_ptr >= end;
        end = (uintptr_t)r[i].host_ptr + (uintptr_t)r[i].len;
    }
    if (!ordered) {
        for (uint32_t i = 0; i < t->n_ext; i++) {
            for (uint32_t j = i + 1U; j < t->n_ext; j++) {
                uintptr_t a = (uintptr_t)r[i].host_ptr, b = (uintptr_t)r[j].host_ptr;
                if (r[i].len != 0U && r[j].len != 0U && a < b + r[j].len && b < a + r[i].len) return 0;
            }
        }
    }
    for (uint32_t i = 0; i < t->n_runs; i++) {
        const Run *q = &t->runs[i];
        const uint8_t *p = q->region == t->n_ext ? c->input_ptr : r[q->region].host_ptr;
        if (memcmp(p + q->off, t->guard + q->at, q->len) != 0) return 0;
    }
    return 1;
}

/* The state behind the prefix. The sources are the call's bytes as they came: those that land in accounts are taken first. */
static void patch(const TrjittHybridTree *t, uint8_t *const ptr[], uint64_t regs[11]) {
    memcpy(regs, t->base, sizeof(t->base));
    for (uint32_t i = 0; i < t->n_word; i++) regs[t->word[i].reg] = rd(ptr[t->word[i].region] + t->word[i].off, 8U);
    for (uint32_t i = 0; i < t->n_rp; i++) {
        const TrjittFastRegPatch *q = &t->rp[i];
        if ((t->words >> q->reg & 1U) != 0U) { i += 7U; continue; }
        uint32_t sh = 8U * q->byte;
        regs[q->reg] = (regs[q->reg] & ~(0xFFULL << sh)) | ((uint64_t)ptr[region_of_tag(t, q->src_tag)][q->src_off] << sh);
    }
    uint32_t at = 0;
    for (uint32_t i = 0; i < t->n_mp && t->stage_len != 0U; i++) {
        const TrjittFastMemPatch *q = &t->mp[i];
        if (q->kind == 1U || q->dst_tag == TAG_STACK || q->dst_tag == TAG_HEAP) continue;
        memcpy(t->stage + at, ptr[region_of_tag(t, q->src_tag)] + q->src_or_const_off, q->len);
        at += q->len;
    }
    /* Two rounds, because a copy to the stack may read what a patch to an account overwrites. */
    if (t->put != NULL) t->put(ptr);
    else for (uint32_t i = 0; i < t->n_mp; i++) {
        const TrjittFastMemPatch *q = &t->mp[i];
        if (q->dst_tag != TAG_STACK && q->dst_tag != TAG_HEAP) continue;
        const uint8_t *s = q->kind == 1U ? t->pool + q->src_or_const_off : ptr[region_of_tag(t, q->src_tag)] + q->src_or_const_off;
        memcpy(ptr[region_of_tag(t, q->dst_tag)] + q->dst_off, s, q->len);
    }
    at = 0;
    for (uint32_t i = 0; i < t->n_mp; i++) {
        const TrjittFastMemPatch *q = &t->mp[i];
        if (q->dst_tag == TAG_STACK || q->dst_tag == TAG_HEAP) continue;
        const uint8_t *s = q->kind == 1U ? t->pool + q->src_or_const_off : t->stage + at;
        if (q->kind != 1U) at += q->len;
        memcpy(ptr[region_of_tag(t, q->dst_tag)] + q->dst_off, s, q->len);
    }
}

/* ---- the run --------------------------------------------------------------------------------- */

int64_t trjitt_hybrid_exec(TrjittHybridTree *t, TrjittNativeCtx *c, TrjittHybridRoute *route) {
    if (t == NULL || c == NULL) return -1;
    if (c->cu < (int64_t)t->pinfo.cu_cost || !guards(t, c)) {
        if (route != NULL) *route = TRJITT_HYBRID_WHOLE;
        return trjitt_host_exec(t->whole, c);
    }
    uint8_t *ptr[MAX_EXT + 3];
    mem_table(t, c, ptr);
    patch(t, ptr, c->regs);
    c->cu -= (int64_t)t->pinfo.cu_cost;
    c->exit_code = 0U;
    c->fault_vaddr = 0ULL;
    c->fault_len = 0U;
    c->fault_kind = TRJITT_FAULT_NONE;

    uint64_t *v = t->v;
    const Node *n = &t->node[0];
    if (n->live == 0U) {}
    else if (t->code != NULL) n = &t->node[t->code(v, ptr, c->regs)];
    else while (n->live != 0U) {
#define GIVE(x) v[q->to] = (x); continue
        for (const Step *q = t->step + n->first, *e = q + n->n; q != e; q++) {
            switch (q->op) {
                case V_REG:   GIVE(c->regs[q->a]);
                case V_LOAD1: GIVE(rd(ptr[q->a] + q->b, 1U));
                case V_LOAD2: GIVE(rd(ptr[q->a] + q->b, 2U));
                case V_LOAD4: GIVE(rd(ptr[q->a] + q->b, 4U));
                case V_LOAD8: GIVE(rd(ptr[q->a] + q->b, 8U));
                WORD_OPS(v[q->a], v[q->b], GIVE)
                default: __builtin_unreachable();
            }
        }
#undef GIVE
        if (n->kind != N_BRANCH) break;
        n = &t->node[v[n->cond] != 0U ? n->yes : n->no];
    }
    if (n->kind == N_LEAF && c->cu >= (int64_t)n->units) {
        const int64_t have = c->cu;
        for (const Log *l = t->log + n->log0, *e = l + n->n_logs; l != e; l++) {
            c->regs[1] = l->va; c->regs[2] = l->len;
            c->cu = have - (int64_t)l->units;
            c->syscall_id = SOL_LOG;
            (void)c->syscall_trampoline(c);
            c->fault_kind = TRJITT_FAULT_NONE;
        }
        for (const Store *s = t->store + n->store0, *e = s + n->n_stores; s != e; s++) wr(ptr[s->region] + s->off, s->width, v[s->value]);
        c->regs[0] = v[n->r0];
        c->cu = have - (int64_t)n->units;
        c->halt_pc = n->halt_pc;
        if (route != NULL) *route = TRJITT_HYBRID_LEAF;
        return 0;
    }
    if (route != NULL) *route = TRJITT_HYBRID_HANDOVER;
    if (t->n_ext != 0U) trjitt_host_guess_regions(c);
    if (t->leader) {
        c->cu = (int64_t)((uint64_t)c->cu + (uint64_t)(int64_t)t->phi);
        c->fault_vaddr = (uintptr_t)t->leader;
    }
    t->fn(c);
    return (int64_t)c->exit_code;
}

/* ---- the recorder ---------------------------------------------------------------------------- */

/* A word the recorder holds: its number in this call, and its value (always a value; a constant is one). 0 is no value. */
typedef struct Word { uint64_t x; uint32_t id; } Word;

typedef struct Rec {
    TrjittHybridTree *t;
    Mem       mem[MAX_EXT + 3];
    const uint8_t *ro;
    uint32_t *src[MAX_EXT + 3];   /* the value a written byte is of, or 0 */
    uint8_t  *idx[MAX_EXT + 3];   /* and which of its bytes */
    Store    *store; uint32_t n_store, cap_store;
    Log      *log;   uint32_t n_log, cap_log;
    uint32_t *fact;  uint32_t n_fact, cap_fact;   /* decided on the way here: value << 1 | nonzero */
    uint32_t  at;                 /* node */
    int       full;               /* no memory, or too many values */
} Rec;

static int is_k(const Rec *r, Word w) { return r->t->val[w.id].op == V_CONST; }

static Word konst(Rec *r, uint64_t k) {
    uint32_t bits = k == 0U ? 0U : 64U - (uint32_t)__builtin_clzll(k);
    Word w = { k, value(r->t, V_CONST, (uint8_t)bits, 0U, 0U, k) };
    if (w.id == 0U) r->full = 1;
    return w;
}

static Word op2(Rec *r, uint8_t op, Word a, Word b) {
    uint64_t x = apply(op, a.x, b.x);
    if (is_k(r, a) && is_k(r, b)) return konst(r, x);
    const Value *p = &r->t->val[a.id], *q = &r->t->val[b.id];
    if (is_k(r, b)) {
        if (b.x == 0U && (op == V_ADD || op == V_SUB || op == V_OR || op == V_XOR || op == V_LSH || op == V_RSH || op == V_ARSH)) return a;
        if (op == V_AND && (b.x & (b.x + 1U)) == 0U && p->bits <= q->bits) return a;
        if (op == V_ZEXT32 && p->bits <= 32U) return a;
        if (op == V_AND && b.x == 0U) return b;
    }
    if (is_k(r, a) && a.x == 0U && (op == V_ADD || op == V_OR || op == V_XOR)) return b;
    uint32_t bits = 64U;
    if (op == V_AND) bits = p->bits < q->bits ? p->bits : q->bits;
    else if (op == V_OR || op == V_XOR) bits = p->bits > q->bits ? p->bits : q->bits;
    else if (op == V_RSH && is_k(r, b)) bits = p->bits > (b.x & 63U) ? p->bits - (uint32_t)(b.x & 63U) : 0U;
    else if (op == V_EQ || op == V_LTU || op == V_LTS) bits = 1U;
    else if (op == V_DIV) bits = p->bits;
    else if (op == V_ZEXT32 || (op >= V_DIV32 && op <= V_ARSH32) || op == V_BSWAP32 || op == V_SDIV32 || op == V_SMOD32) bits = 32U;
    else if (op == V_BSWAP16) bits = 16U;
    if ((op == V_ADD || op == V_MUL || op == V_OR || op == V_AND || op == V_XOR || op == V_EQ || op == V_UMULH || op == V_SMULH) && a.id > b.id) { Word s = a; a = b; b = s; }
    Word w = { x, value(r->t, op, (uint8_t)bits, a.id, b.id, 0U) };
    if (w.id == 0U) { r->full = 1; return a; }
    return w;
}

/* `len` bytes at `va`, as `GuestMem.loadWithCfg` and `storeWithCfg` look them up. With gaps a stack range lies in one frame, and its place is that of
 * native code, whose stack has the gaps in it. */
static int find(const Rec *r, uint64_t va, uint64_t len, int store, uint32_t *region, uint32_t *off) {
    const TrjittHybridTree *t = r->t;
    const uint32_t e = t->n_ext, first[3] = { e + 1U, e, e + 2U };
    if (len > UINT32_MAX) return 0;
    for (uint32_t k = 0; k < e + 4U; k++) {
        if (k == 3U) {
            if (va < t->shape.rodata_vaddr || va - t->shape.rodata_vaddr > t->shape.rodata_len ||
                len > t->shape.rodata_len - (va - t->shape.rodata_vaddr) || va - t->shape.rodata_vaddr > UINT32_MAX) continue;
            *region = G_RODATA; *off = (uint32_t)(va - t->shape.rodata_vaddr);
            return !store;
        }
        const uint32_t i = k < 3U ? first[k] : k - 4U;
        const Mem *m = &r->mem[i];
        if (va < m->va) continue;
        const uint64_t o = va - m->va;
        if (k == 0U && t->cfg.enable_stack_frame_gaps != 0U && o < 2U * m->len &&
            (o >= m->len || (o / t->frame) % 2U != 0U || len > t->frame - o % t->frame)) return 0;
        if (o <= m->len && len <= m->len - o) {
            *region = i; *off = (uint32_t)o;
            return !store || m->writable;
        }
    }
    return 0;
}

static Word byte_at(Rec *r, uint32_t g, uint32_t o) {
    uint8_t x = r->mem[g].ptr[o];
    if (r->src[g][o] != 0U) {
        const TrjittHybridTree *t = r->t;
        uint32_t id = r->src[g][o];
        Word whole = { 0U, id };
        if (t->val[id].op == V_CONST) return konst(r, x);
        whole.x = t->v[id];                       /* the recorder keeps the call's words in `v` */
        Word b = op2(r, V_AND, op2(r, V_RSH, whole, konst(r, 8U * r->idx[g][o])), konst(r, 255U));
        return b;
    }
    if (r->t->known[g][o]) return konst(r, x);
    Word w = { x, value(r->t, V_LOAD1, 8U, g, o, 0U) };
    if (w.id == 0U) r->full = 1; else r->t->v[w.id] = x;
    return w;
}

static Word load(Rec *r, uint32_t g, uint32_t o, uint32_t w) {
    if (g == G_RODATA) return konst(r, rd(r->ro + o, w));
    uint64_t x = rd(r->mem[g].ptr + o, w);
    uint32_t written = 0, known = 0, same = 0;
    for (uint32_t i = 0; i < w; i++) {
        uint32_t s = r->src[g][o + i];
        written += s != 0U;
        known += s == 0U ? r->t->known[g][o + i] : r->t->val[s].op == V_CONST;
        same += s != 0U && s == r->src[g][o] && r->idx[g][o + i] == r->idx[g][o] + i;
    }
    if (known == w) return konst(r, x);
    if (same == w) {
        Word whole = { r->t->v[r->src[g][o]], r->src[g][o] };
        return op2(r, V_AND, op2(r, V_RSH, whole, konst(r, 8U * r->idx[g][o])), konst(r, mask_of(w)));
    }
    if (written == 0U) {
        Word q = { x, value(r->t, w == 1U ? V_LOAD1 : w == 2U ? V_LOAD2 : w == 4U ? V_LOAD4 : V_LOAD8, (uint8_t)(8U * w), g, o, 0U) };
        if (q.id == 0U) r->full = 1; else r->t->v[q.id] = x;
        return q;
    }
    Word a = konst(r, 0U);
    for (uint32_t i = 0; i < w; i++) a = op2(r, V_OR, a, op2(r, V_LSH, byte_at(r, g, o + i), konst(r, 8U * i)));
    return a;
}

static void *grow(void *p, uint32_t n, uint32_t *cap, size_t size) {
    if (n < *cap) return p;
    uint32_t c = *cap == 0U ? 64U : 2U * *cap;
    void *q = realloc(p, (size_t)c * size);
    if (q != NULL) *cap = c;
    return q;
}

static void put(Rec *r, uint32_t g, uint32_t o, uint32_t w, Word x) {
    Store *s = grow(r->store, r->n_store, &r->cap_store, sizeof(Store));
    if (s == NULL) { r->full = 1; return; }
    r->store = s;
    s[r->n_store++] = (Store){ .region = g, .off = o, .value = x.id, .width = w };
    wr(r->mem[g].ptr + o, w, x.x);
    if (!is_k(r, x)) r->t->v[x.id] = x.x;
    for (uint32_t i = 0; i < w; i++) { r->src[g][o + i] = x.id; r->idx[g][o + i] = (uint8_t)i; }
}

static uint32_t new_node(Rec *r) {
    TrjittHybridTree *t = r->t;
    Node *p = grow(t->node, t->n_node, &t->cap_node, sizeof(Node));
    if (p == NULL) { r->full = 1; return 0U; }
    t->node = p;
    p[t->n_node] = (Node){ .kind = N_OPEN };
    return t->n_node++;
}

/* The path goes where `c` is not zero, or where it is. Returns 0 when the tree cannot take it. */
static int decide(Rec *r, Word c) {
    TrjittHybridTree *t = r->t;
    if (is_k(r, c)) return 1;
    int yes = c.x != 0U;
    for (uint32_t i = 0; i < r->n_fact; i++) if (r->fact[i] >> 1 == c.id) return 1;
    if (t->node[r->at].kind == N_OPEN) {
        uint32_t a = new_node(r), b = new_node(r);
        if (r->full) return 0;
        t->node[r->at].cond = c.id; t->node[r->at].yes = a; t->node[r->at].no = b;
        t->node[r->at].kind = N_BRANCH;
    }
    if (t->node[r->at].kind != N_BRANCH || t->node[r->at].cond != c.id) return 0;
    uint32_t *f = grow(r->fact, r->n_fact, &r->cap_fact, sizeof(uint32_t));
    if (f == NULL) { r->full = 1; return 0; }
    r->fact = f;
    f[r->n_fact++] = c.id << 1 | (uint32_t)yes;
    r->at = yes ? t->node[r->at].yes : t->node[r->at].no;
    return 1;
}

/* An address or a length has the value it has in this call, on this path. */
static int pin(Rec *r, Word *w) {
    if (is_k(r, *w)) return 1;
    Word k = konst(r, w->x);
    if (r->full || !decide(r, op2(r, V_EQ, *w, k))) return 0;
    *w = k;
    return 1;
}

/* `n` bytes for a system call's result: a stack or heap address, aligned as every host asks. */
static int out_ptr(Rec *r, Word *w, uint32_t n, uint32_t align, uint32_t *g, uint32_t *o) {
    return pin(r, w) && w->x % align == 0U && find(r, w->x, n, 1, g, o) && *g > r->t->n_ext && *g != G_RODATA;
}

static int sys_call(Rec *r, uint32_t hash, Word reg[11], uint32_t *units) {
    const TrjittHybridTree *t = r->t;
    const int copy = hash == 0x717cc4a3U, move = hash == 0x434371f8U, set = hash == 0x3770fb22U, cmp = hash == 0x5fdcde31U;
    if (hash == SOL_LOG) {
        uint32_t g, o;
        if ((t->spec_flags & TRJITT_SLOT_SPEC_SKIP_SYSCALLS) == 0U || !pin(r, &reg[1]) || !pin(r, &reg[2])) return 0;
        const uint64_t n = reg[2].x;
        if (n > 65536U || !find(r, reg[1].x, n, 0, &g, &o) || g != G_RODATA) return 0;
        for (uint64_t i = 0; i < n; i++) if (r->ro[o + i] >= 0x80U) return 0;       /* text of another kind might be refused */
        Log *l = grow(r->log, r->n_log, &r->cap_log, sizeof(Log));
        if (l == NULL) { r->full = 1; return 0; }
        r->log = l;
        l[r->n_log++] = (Log){ .va = reg[1].x, .len = n, .units = *units };
        *units += (uint32_t)(n > 100U ? n : 100U);
        reg[0] = konst(r, 0U);
        return 1;
    }
    if (!copy && !move && !set && !cmp) {
        const Getter *q = t->getter, *e = q + t->n_getter;
        while (q != e && q->hash != hash) q++;
        uint32_t g, o;
        if (q == e || !out_ptr(r, &reg[1], q->len, 8U, &g, &o)) return 0;
        *units += 100U + q->len;
        for (uint32_t i = 0; i < q->len; i += 8U) put(r, g, o + i, 8U, konst(r, rd(q->image + i, 8U)));
        reg[0] = konst(r, 0U);
        return 1;
    }
    if ((t->spec_flags & (TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS | TRJITT_SLOT_SPEC_STD_SYSCALLS)) == 0U) return 0;
    if (!pin(r, &reg[1]) || !pin(r, &reg[3]) || (!set && !pin(r, &reg[2]))) return 0;
    uint64_t dst = reg[1].x, src = reg[2].x, n = reg[3].x;
    if (n > 65536U) return 0;
    *units += (uint32_t)(n / 250U > 10U ? n / 250U : 10U);
    if (cmp) {
        uint32_t rg, ro, ag = 0, a = 0, bg = 0, b = 0;
        if (!out_ptr(r, &reg[4], 4U, 4U, &rg, &ro)) return 0;
        if (n != 0U && (!find(r, dst, n, 0, &ag, &a) || !find(r, src, n, 0, &bg, &b))) return 0;
        Word diff = konst(r, 0U);
        for (uint32_t i = 0, w = 8U; i < n && !r->full;) {     /* by words, and by bytes in the word that differs */
            while (w > n - i) w >>= 1;
            const Word x = load(r, ag, a + i, w), y = load(r, bg, b + i, w), same = op2(r, V_EQ, x, y);
            if (r->full || !decide(r, same)) return 0;
            if (same.x != 0U) { i += w; continue; }
            if (w == 1U) { diff = op2(r, V_SUB, x, y); break; }
            w = 1U;
        }
        put(r, rg, ro, 4U, diff);
        reg[0] = konst(r, 0U);
        return 1;
    }
    if (n != 0U) {
        uint32_t dg, d, sg = 0, s = 0;
        if (!find(r, dst, n, 1, &dg, &d) || (!set && !find(r, src, n, 0, &sg, &s))) return 0;
        if (copy && (dst > src ? dst - src : src - dst) < n) return 0;
        Word b = set ? op2(r, V_AND, reg[2], konst(r, 255U)) : (Word){ 0U, 0U };
        /* word by word, from the end where the ranges overlap that way; a word is read whole before it is written */
        const int back = !set && dst > src;
        for (uint64_t done = 0; done < n && !r->full;) {
            uint32_t w = 8U;
            while (w > n - done) w >>= 1;
            if (!set && move && (dst > src ? dst - src : src - dst) < w) w = 1U;
            if (set && !is_k(r, b)) w = 1U;
            const uint32_t o = (uint32_t)(back ? n - done - w : done);
            Word x = set ? (is_k(r, b) ? konst(r, (b.x * 0x0101010101010101ULL) & mask_of(w)) : b) : load(r, sg, s + o, w);
            put(r, dg, d + o, w, x);
            done += w;
        }
    }
    reg[0] = konst(r, 0U);
    return 1;
}

/* ---- instructions ---- */

enum { I_BAD, I_ALU, I_SWAP, I_LDDW, I_LOAD, I_STORE, I_STORE_IMM, I_JUMP, I_BRANCH, I_SYSCALL, I_CALL, I_CALLX, I_EXIT };
/* The first thirteen, and the conditions of branches, are the upper four bits of the opcode. */
enum { A_ADD, A_SUB, A_MUL, A_DIV, A_OR, A_AND, A_LSH, A_RSH, A_NEG, A_MOD, A_XOR, A_MOV, A_ARSH, A_UHMUL, A_SHMUL, A_SDIV, A_SMOD, A_HOR };

typedef struct Insn {
    uint8_t kind;
    uint8_t what;     /* the operation, the condition, or the register of an indirect call */
    uint8_t width;    /* bytes of an access */
    uint8_t small;    /* on 32 bits */
    uint8_t reg;      /* the second operand is a register */
} Insn;

/* A slot of verified text, as `Trjitt.Sbpf.decodeAt` reads it for that version. */
static Insn decode(uint32_t ver, const uint8_t *q) {
    const uint8_t op = q[0], cls = op & 7U, hi = op >> 4, src = q[1] >> 4;
    const uint8_t reg = (op & 8U) != 0U;
    const Insn bad = { .kind = I_BAD };
    switch (op) {
        case 0x95: return (Insn){ .kind = I_EXIT };
        case 0x05: return (Insn){ .kind = I_JUMP };
        case 0x85: return (Insn){ .kind = src == 1U ? I_CALL : src == 0U ? I_SYSCALL : I_BAD };
        case 0x8d: {
            const uint64_t w = ver == 3U ? q[1] & 15U : ver == 2U ? src : rd(q + 4, 4U);
            return w < 10U ? (Insn){ .kind = I_CALLX, .what = (uint8_t)w } : bad;
        }
        case 0x18: return ver == 2U ? bad : (Insn){ .kind = I_LDDW };
        case 0xd4: return ver == 2U ? bad : (Insn){ .kind = I_SWAP, .what = 0U };
        case 0xdc: return (Insn){ .kind = I_SWAP, .what = 1U };
        case 0xf7: return ver == 2U ? (Insn){ .kind = I_ALU, .what = A_HOR } : bad;
        default: break;
    }
    if (ver == 2U) {        /* loads and stores have the codes of multiplication, division, negation and remainder */
        const uint8_t w = hi == 2U ? 1U : hi == 3U ? 2U : hi == 8U ? 4U : hi == 9U ? 8U : 0U;
        if (w != 0U && (cls == 4U || cls == 7U)) {
            if (cls == 4U) return reg ? (Insn){ .kind = I_LOAD, .width = w } : bad;
            return (Insn){ .kind = reg ? I_STORE : I_STORE_IMM, .width = w };
        }
        if (cls == 6U) {
            static const uint8_t what[16] = { [3] = A_UHMUL, [4] = A_DIV, [5] = A_DIV, [6] = A_MOD, [7] = A_MOD, [8] = A_MUL, [9] = A_MUL,
                                              [11] = A_SHMUL, [12] = A_SDIV, [13] = A_SDIV, [14] = A_SMOD, [15] = A_SMOD };
            return what[hi] == 0U ? bad : (Insn){ .kind = I_ALU, .what = what[hi], .small = (hi & 1U) == 0U, .reg = reg };
        }
        if (cls >= 1U && cls <= 3U) return bad;
    }
    if (cls == 4U || cls == 7U) return hi > 12U || (hi == A_NEG && reg) ? bad : (Insn){ .kind = I_ALU, .what = hi, .small = cls == 4U, .reg = reg };
    if (cls >= 1U && cls <= 3U) {
        static const uint8_t wide[4] = { 4U, 2U, 1U, 8U };
        if ((op & 0xe0U) != 0x60U) return bad;
        return (Insn){ .kind = cls == 1U ? I_LOAD : cls == 2U ? I_STORE_IMM : I_STORE, .width = wide[(op >> 3) & 3U] };
    }
    if ((cls == 5U || (cls == 6U && ver == 3U)) && hi != 0U && hi != 8U && hi != 9U && hi < 14U)
        return (Insn){ .kind = I_BRANCH, .what = hi, .small = cls == 6U, .reg = reg };
    return bad;
}

static Word zext(Rec *r, Word a) { return op2(r, V_ZEXT32, a, konst(r, 0U)); }
static Word sext(Rec *r, Word a) { return op2(r, V_ADD32, a, konst(r, 0U)); }

/* `a = a op b` as `evalAlu64` and `evalAlu32` have it. 0 where the program stops. */
static int alu(Rec *r, Insn i, Word *d, Word b) {
    static const uint8_t w64[17] = { V_ADD, V_SUB, V_MUL, V_DIV, V_OR, V_AND, V_LSH, V_RSH, 0, V_MOD, V_XOR, 0, V_ARSH, V_UMULH, V_SMULH, V_SDIV, V_SMOD };
    static const uint8_t w32[17] = { V_ADD32, V_SUB32, V_MUL32, V_DIV32, V_OR, V_AND, V_LSH32, V_RSH32, 0, V_MOD32, V_XOR, 0, V_ARSH32, 0, 0, V_SDIV32, V_SMOD32 };
    const int v2 = r->t->ver == 2U, small = i.small != 0U;
    const Word a = *d, z = konst(r, 0U);
    if (i.what == A_MOV) { *d = !small ? b : v2 && i.reg != 0U ? sext(r, b) : zext(r, b); return 1; }
    if (i.what == A_NEG) { const Word x = op2(r, V_SUB, z, a); *d = small ? zext(r, x) : x; return 1; }
    if (i.what == A_HOR) { *d = op2(r, V_OR, a, konst(r, b.x << 32)); return 1; }
    if (v2 && i.reg == 0U && !small && (i.what == A_DIV || i.what == A_MOD || i.what == A_UHMUL)) b = zext(r, b);
    if (i.what == A_DIV || i.what == A_MOD || i.what == A_SDIV || i.what == A_SMOD) {
        /* a divisor that varies is not zero on this path; and the one quotient that does not fit is not asked for */
        const Word y = small ? zext(r, b) : b;
        if (r->full || !decide(r, op2(r, V_EQ, y, z)) || y.x == 0U) return 0;
        if (i.what == A_SDIV || i.what == A_SMOD) {
            const Word m = konst(r, small ? 0xFFFFFFFFULL : ~0ULL), least = konst(r, small ? 0x80000000ULL : 1ULL << 63);
            if (r->full || !decide(r, op2(r, V_EQ, y, m))) return 0;
            if (y.x == m.x) {
                const Word x = small ? zext(r, a) : a;
                if (r->full || !decide(r, op2(r, V_EQ, x, least)) || x.x == least.x) return 0;
            }
        }
    }
    const int swap = v2 && i.reg == 0U && i.what == A_SUB;
    if (small && v2 && i.what <= A_MUL) {      /* v2 does not extend the sign */
        *d = zext(r, swap ? op2(r, V_SUB, b, a) : op2(r, w64[i.what], a, b));
        return 1;
    }
    const Word x = op2(r, small ? w32[i.what] : w64[i.what], swap ? b : a, swap ? a : b);
    *d = small && (i.what == A_OR || i.what == A_AND || i.what == A_XOR) ? zext(r, x) : x;
    return 1;
}

typedef struct Frame { Word s[5]; uint32_t ret; } Frame;

/* From `resume_pc`, which is at depth 0, to the exit. 1: the path ends at `*halt` with `reg[0]`, for `*units`. 0: it has no words from here on. */
static int follow(Rec *r, Word reg[11], uint32_t *units, uint32_t *halt) {
    const TrjittHybridTree *t = r->t;
    Frame frame[MAX_FRAMES];
    uint32_t depth = 0, max_depth = t->cfg.max_call_depth < MAX_FRAMES ? t->cfg.max_call_depth : MAX_FRAMES;
    const uint64_t bump = t->ver == 1U || t->ver == 2U ? 0U : t->cfg.enable_stack_frame_gaps != 0U ? 2U * t->frame : t->frame;
    uint64_t pc = t->pinfo.resume_pc;
    for (uint32_t step = 0; step < MAX_STEPS && !r->full; step++) {
        if (pc >= t->slots) return 0;
        const uint8_t *q = t->text + 8U * pc;
        const uint8_t d = q[1] & 15U, s = q[1] >> 4;
        const int16_t off = (int16_t)rd(q + 2, 2U);
        const int32_t imm = (int32_t)rd(q + 4, 4U);
        if (d > 10U || s > 10U) return 0;
        uint64_t next = pc + 1U;
        const Insn i = decode(t->ver, q);
        const Word b = i.reg != 0U ? reg[s] : konst(r, sx32((uint32_t)imm));
        *units += 1U;
        switch (i.kind) {
            case I_ALU:
                if (!alu(r, i, &reg[d], b)) return 0;
                break;
            case I_SWAP:
                if (imm != 16 && imm != 32 && imm != 64) return 0;
                if (i.what == 0U) reg[d] = op2(r, V_AND, reg[d], konst(r, mask_of((uint32_t)imm / 8U)));
                else reg[d] = op2(r, imm == 16 ? V_BSWAP16 : imm == 32 ? V_BSWAP32 : V_BSWAP64, reg[d], konst(r, 0U));
                break;
            case I_LDDW:
                if (pc + 1U >= t->slots) return 0;
                reg[d] = konst(r, (uint64_t)(uint32_t)imm | rd(q + 12, 4U) << 32);
                next = pc + 2U;
                break;
            case I_LOAD: case I_STORE: case I_STORE_IMM: {
                const uint32_t at = i.kind == I_LOAD ? s : d;
                uint32_t g, o;
                if (!pin(r, &reg[at]) || !find(r, reg[at].x + (uint64_t)(int64_t)off, i.width, i.kind != I_LOAD, &g, &o)) return 0;
                if (i.kind == I_LOAD) reg[d] = load(r, g, o, i.width);
                else put(r, g, o, i.width, i.kind == I_STORE ? reg[s] : b);
                break;
            }
            case I_JUMP:
                next = pc + 1U + (uint64_t)(int64_t)off;
                break;
            case I_BRANCH: {
                /* on 32 bits both sides are extended first, as the comparison takes them */
                const int sign = i.what == 0x6U || i.what == 0x7U || i.what == 0xcU || i.what == 0xdU;
                const Word x = i.small == 0U ? reg[d] : sign ? sext(r, reg[d]) : zext(r, reg[d]);
                const Word y = i.small == 0U ? b : sign ? sext(r, b) : zext(r, b);
                const uint8_t less = sign ? V_LTS : V_LTU;
                Word c;
                int neg = 0;
                switch (i.what) {
                    case 0x1: c = op2(r, V_EQ, x, y); break;
                    case 0x5: c = op2(r, V_EQ, x, y); neg = 1; break;
                    case 0x4: c = op2(r, V_AND, x, y); break;
                    case 0x2: case 0x6: c = op2(r, less, y, x); break;
                    case 0x3: case 0x7: c = op2(r, less, x, y); neg = 1; break;
                    case 0xa: case 0xc: c = op2(r, less, x, y); break;
                    default: c = op2(r, less, y, x); neg = 1; break;       /* 0xb, 0xd */
                }
                if (r->full || !decide(r, c)) return 0;
                if ((c.x != 0U) != neg) next = pc + 1U + (uint64_t)(int64_t)off;
                break;
            }
            case I_SYSCALL:
                if (!sys_call(r, (uint32_t)imm, reg, units)) return 0;
                break;
            case I_CALL: case I_CALLX: {
                if (depth + 1U >= max_depth) return 0;
                uint64_t to = pc + 1U + (uint64_t)(int64_t)imm;
                if (i.kind == I_CALLX) {
                    if (!pin(r, &reg[i.what]) || reg[i.what].x < t->cfg.text_vaddr) return 0;
                    to = (reg[i.what].x - t->cfg.text_vaddr) / 8U;
                }
                Frame *f = &frame[depth++];
                memcpy(f->s, reg + 6, sizeof(f->s));
                f->ret = (uint32_t)next;
                reg[10] = op2(r, V_ADD, reg[10], konst(r, bump));
                next = to;
                break;
            }
            case I_EXIT: {
                if (depth == 0U) { *halt = (uint32_t)pc; return !r->full; }
                const Frame *f = &frame[--depth];
                memcpy(reg + 6, f->s, sizeof(f->s));
                next = f->ret;
                break;
            }
            default: return 0;
        }
        /* the call's own words, for the bytes of a stored value that are read again */
        for (uint32_t k = 0; k < 11U; k++) if (!is_k(r, reg[k])) r->t->v[reg[k].id] = reg[k].x;
        pc = next;
    }
    return 0;
}

/* What a node needs and nobody above it has computed, operands first. */
static int want(TrjittHybridTree *t, uint32_t id) {
    if (t->val[id].op == V_CONST || t->stamp[id] != 0U) return 1;
    const Value q = t->val[id];
    if (q.op > V_LOAD8 && (!want(t, q.a) || !want(t, q.b))) return 0;
    Step *p = grow(t->step, t->n_step, &t->cap_step, sizeof(Step));
    if (p == NULL) return 0;
    t->step = p;
    p[t->n_step++] = (Step){ .op = q.op, .to = id, .a = q.a, .b = q.b };
    t->stamp[id] = 1U;
    return 1;
}

static uint8_t mark_live(TrjittHybridTree *t, uint32_t at) {
    Node *n = &t->node[at];
    n->live = n->kind == N_LEAF;
    if (n->kind == N_BRANCH) { const uint8_t a = mark_live(t, n->yes), b = mark_live(t, n->no); n->live = a | b; }
    return n->live;
}

static int seal_at(TrjittHybridTree *t, uint32_t at, uint32_t above) {
    Node *n = &t->node[at];
    n->first = t->n_step;
    n->n = 0U;
    if (n->live == 0U) return 1;
    int ok = 1;
    if (n->kind == N_BRANCH) ok = want(t, n->cond);
    if (n->kind == N_LEAF) {
        ok = want(t, n->r0);
        for (uint32_t i = 0; i < n->n_stores && ok; i++) ok = want(t, t->store[n->store0 + i].value);
    }
    n->n = t->n_step - n->first;
    const uint32_t first = n->first, k = n->n;
    if (n->kind == N_LEAF) t->path_values += above + k;
    if (n->kind == N_BRANCH) ok = ok && seal_at(t, n->yes, above + k) && seal_at(t, n->no, above + k);
    for (uint32_t i = 0; i < k; i++) t->stamp[t->step[first + i].to] = 0U;
    return ok;
}

static int seal(TrjittHybridTree *t) {
    t->n_step = 0U;
    t->path_values = 0U;
    memset(t->stamp, 0, MAX_VALUES * sizeof(uint32_t));
    (void)mark_live(t, 0U);
    return seal_at(t, 0U, 0U);
}

#ifdef HYBRID_CODE
/* rdi: the values, rsi: the regions, r8: the registers. Each value goes through rax to its place; a constant is an operand where it fits. */
static FxX operand(const TrjittHybridTree *t, uint32_t id) {
    return t->val[id].op == V_CONST && x_s32(t->v[id]) ? x_imm(t->v[id]) : x_mem(RDI, (int32_t)(8U * id));
}

/* A comparison that only a branch reads (`used` is 0) leaves the flags: its condition is returned. Else 0. */
static int code_step(const TrjittHybridTree *t, FxAsm *a, const Step *q, uint32_t *held, const uint8_t *used) {
    static const uint8_t alu[8] = { [V_ADD - V_ADD] = X_ADD, [V_SUB - V_ADD] = X_SUB, [V_OR - V_ADD] = X_OR, [V_AND - V_ADD] = X_AND, [V_XOR - V_ADD] = X_XOR };
    const FxX to = x_mem(RDI, (int32_t)(8U * q->to));
    int cc = 0;
    if (q->op == V_REG) a_mov(a, RAX, x_mem(R8, (int32_t)(8U * q->a)));
    else if (q->op >= V_LOAD1 && q->op <= V_LOAD8) {
        a_mov(a, RCX, x_mem(RSI, (int32_t)(8U * q->a)));
        const FxX m = x_mem(RCX, (int32_t)q->b);
        if (q->op == V_LOAD8) a_mov(a, RAX, m);
        else if (q->op == V_LOAD4) a_mov32(a, RAX, m);
        else a_op(a, 0, 0, 0, 1, q->op == V_LOAD1 ? 0xB6U : 0xB7U, RAX, m);
    } else {
        const FxX y = operand(t, q->b);
        if (*held != q->a) a_mov(a, RAX, operand(t, q->a));
        switch (q->op) {
            case V_ADD: case V_SUB: case V_OR: case V_AND: case V_XOR: a_alu(a, 1, alu[q->op - V_ADD], RAX, y, RCX); break;
            case V_ADD32: case V_SUB32: a_alu(a, 0, q->op == V_ADD32 ? X_ADD : X_SUB, RAX, y, RCX); break;
            case V_MUL: case V_MUL32: a_mov(a, RCX, y); a_op(a, 0, q->op == V_MUL, 0, 1, 0xAFU, RAX, x_reg(RCX)); break;
            case V_DIV: case V_MOD: case V_DIV32: case V_MOD32: {
                const int w = q->op == V_DIV || q->op == V_MOD;
                a_mov(a, RCX, y);
                a_movi(a, RDX, 0U);
                a_op(a, 0, w, 0, 0, 0xF7U, 6U, x_reg(RCX));
                if (q->op == V_MOD || q->op == V_MOD32) a_mov(a, RAX, x_reg(RDX));
                break;
            }
            case V_LSH: case V_RSH: case V_ARSH: case V_LSH32: case V_RSH32: case V_ARSH32: {
                const int w = q->op <= V_ARSH;
                const uint8_t ext = q->op == V_LSH || q->op == V_LSH32 ? 4U : q->op == V_RSH || q->op == V_RSH32 ? 5U : 7U;
                if (y.kind == X_IMM) a_shifti(a, w, ext, RAX, (uint8_t)(y.c & (w ? 63U : 31U)));
                else { a_mov(a, RCX, y); a_shiftcl(a, w, ext, RAX); }
                if (!w) a_mov32(a, RAX, x_reg(RAX));     /* a count of zero leaves the upper half */
                break;
            }
            case V_SDIV: case V_SMOD: case V_SDIV32: case V_SMOD32: {
                const int w = q->op == V_SDIV || q->op == V_SMOD, mod = q->op == V_SMOD || q->op == V_SMOD32;
                a_mov(a, RCX, y);
                if (w) a_b(a, 0x48U);
                a_b(a, 0x99U);                                          /* cqo, cdq */
                a_op(a, 0, w, 0, 0, 0xF7U, 7U, x_reg(RCX));
                if (mod) a_op(a, 0, w, 0, 0, 0x8BU, RAX, x_reg(RDX));   /* 32 bits: the upper half is zero */
                break;
            }
            case V_UMULH: case V_SMULH:
                a_mov(a, RCX, y);
                a_op(a, 0, 1, 0, 0, 0xF7U, q->op == V_UMULH ? 4U : 5U, x_reg(RCX));
                a_mov(a, RAX, x_reg(RDX));
                break;
            case V_ZEXT32: a_mov32(a, RAX, x_reg(RAX)); break;
            case V_BSWAP16: a_b(a, 0x66U); a_op(a, 0, 0, 0, 0, 0xC1U, 0U, x_reg(RAX)); a_b(a, 8U); a_op(a, 0, 0, 0, 1, 0xB7U, RAX, x_reg(RAX)); break;
            case V_BSWAP32: a_b(a, 0x0FU); a_b(a, 0xC8U); break;
            case V_BSWAP64: a_b(a, 0x48U); a_b(a, 0x0FU); a_b(a, 0xC8U); break;
            default:
                cc = q->op == V_EQ ? CC_E : q->op == V_LTU ? CC_B : CC_L;
                a_alu(a, 1, X_CMP, RAX, y, RCX);
                if (used[q->to] == 0U) { *held = 0U; return cc; }
                a_setcc(a, cc, RAX);
        }
        if (q->op >= V_ADD32 && q->op <= V_MUL32) a_op(a, 0, 1, 0, 0, 0x63U, RAX, x_reg(RAX));   /* movsxd */
    }
    a_store(a, to, RAX);
    *held = q->to;
    return 0;
}

static void code_node(const TrjittHybridTree *t, FxAsm *a, uint32_t at, uint32_t held, const uint8_t *used) {
    const Node *n = &t->node[at];
    int cc = 0;
    for (uint32_t i = 0; i < n->n; i++) cc = code_step(t, a, &t->step[n->first + i], &held, used);
    if (n->kind != N_BRANCH || n->live == 0U) { a_movi(a, RAX, at); a_b(a, 0xC3U); return; }
    if (cc == 0) {
        a_mov(a, RAX, x_mem(RDI, (int32_t)(8U * n->cond)));
        a_test(a, 1, RAX, RAX);
        cc = CC_NE;
        held = n->cond;
    }
    const size_t no = a_jcc(a, cc ^ 1);
    code_node(t, a, n->yes, held, used);
    a_here(a, no);
    code_node(t, a, n->no, held, used);
}

/* The code in memory of its own, or NULL. Frees what it was written in. */
static void *publish(FxAsm *a, size_t *map) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE), len = (a->n + page - 1U) / page * page;
    void *p = a->bad || a->n == 0U ? MAP_FAILED : mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p != MAP_FAILED) {
        memcpy(p, a->p, a->n);
        if (mprotect(p, len, PROT_READ | PROT_EXEC) != 0) { munmap(p, len); p = MAP_FAILED; }
    }
    free(a->p);
    *map = len;
    return p == MAP_FAILED ? NULL : p;
}

static void drop_code(TrjittHybridTree *t) {
    if (t->code != NULL) munmap((void *)(uintptr_t)t->code, t->code_map);
    t->code = NULL;
}

static void drop_put(TrjittHybridTree *t) {
    if (t->put != NULL) munmap((void *)(uintptr_t)t->put, t->put_map);
    t->put = NULL;
}

/* rdi: the regions, rcx: where the patch goes, rdx: where a copy comes from. */
static void make_put(TrjittHybridTree *t) {
    FxAsm a = { 0 };
    uint32_t to = UINT32_MAX, from = UINT32_MAX;
    uint64_t bytes = 0;
    for (uint32_t i = 0; i < t->n_mp; i++) {
        const TrjittFastMemPatch *q = &t->mp[i];
        if (q->dst_tag != TAG_STACK && q->dst_tag != TAG_HEAP) continue;
        const uint32_t g = region_of_tag(t, q->dst_tag);
        bytes += q->len;
        if (bytes > 65536U || q->dst_off + q->len > INT32_MAX || q->src_or_const_off + q->len > INT32_MAX) { free(a.p); return; }
        if (g != to) a_mov(&a, RCX, x_mem(RDI, (int32_t)(8U * g)));
        to = g;
        if (q->kind != 1U) {
            const uint32_t s = region_of_tag(t, q->src_tag);
            if (s != from) a_mov(&a, RDX, x_mem(RDI, (int32_t)(8U * s)));
            from = s;
        }
        for (uint32_t k = 0, w = 8U; k < q->len; k += w) {
            while (w > q->len - k) w >>= 1;
            const FxX d = x_mem(RCX, (int32_t)(q->dst_off + k)), s = x_mem(RDX, (int32_t)(q->src_or_const_off + k));
            if (q->kind == 1U) {
                const uint64_t x = rd(t->pool + q->src_or_const_off + k, w);
                if (w == 8U && x_s32(x)) { a_op(&a, 0, 1, 0, 0, 0xC7U, 0U, d); a_32(&a, (uint32_t)x); continue; }
                a_movi(&a, RAX, x);
            } else if (w == 8U) a_mov(&a, RAX, s);
            else if (w == 4U) a_mov32(&a, RAX, s);
            else a_op(&a, 0, 0, 0, 1, w == 1U ? 0xB6U : 0xB7U, RAX, s);
            a_op(&a, w == 2U ? 0x66 : 0, w == 8U, 0, 0, w == 1U ? 0x88U : 0x89U, RAX, d);
        }
    }
    a_b(&a, 0xC3U);
    void *p = publish(&a, &t->put_map);
    memcpy(&t->put, &p, sizeof(p));
}

/* Without it the tree is interpreted: no memory is no error. */
static void make_code(TrjittHybridTree *t) {
    drop_code(t);
    uint8_t *used = calloc(MAX_VALUES, 1U);       /* the values something else than a branch reads */
    if (used == NULL) return;
    for (uint32_t i = 0; i < t->n_step; i++) if (t->step[i].op > V_LOAD8) used[t->step[i].a] = used[t->step[i].b] = 1U;
    for (uint32_t i = 0; i < t->n_node; i++) {
        const Node *n = &t->node[i];
        if (n->kind == N_LEAF) { used[n->r0] = 1U; for (uint32_t k = 0; k < n->n_stores; k++) used[t->store[n->store0 + k].value] = 1U; }
        if (n->kind == N_BRANCH && n->live != 0U && (n->n == 0U || t->step[n->first + n->n - 1U].to != n->cond)) used[n->cond] = 1U;
    }
    FxAsm a = { 0 };
    a_mov(&a, R8, x_reg(RDX));
    code_node(t, &a, 0U, 0U, used);
    free(used);
    void *p = publish(&a, &t->code_map);
    memcpy(&t->code, &p, sizeof(p));
}
#else
static void drop_code(TrjittHybridTree *t) { (void)t; }
static void drop_put(TrjittHybridTree *t) { (void)t; }
static void make_put(TrjittHybridTree *t) { (void)t; }
static void make_code(TrjittHybridTree *t) { (void)t; }
#endif

/* The path's stores without those that later ones cover. `src` is all zero here and is used as marks. */
static int keep_stores(Rec *r, Node *leaf) {
    TrjittHybridTree *t = r->t;
    uint32_t first = t->n_store, n = 0;
    for (uint32_t g = 0; g < t->n_mem; g++) if (r->mem[g].len != 0U) memset(r->src[g], 0, r->mem[g].len * sizeof(uint32_t));
    for (uint32_t i = r->n_store; i-- > 0U;) {
        const Store *s = &r->store[i];
        uint32_t fresh = 0;
        for (uint32_t k = 0; k < s->width; k++) { fresh += r->src[s->region][s->off + k] == 0U; r->src[s->region][s->off + k] = 1U; }
        if (fresh == 0U) continue;
        Store *p = grow(t->store, t->n_store, &t->cap_store, sizeof(Store));
        if (p == NULL) return 0;
        t->store = p;
        p[t->n_store++] = *s;
        n++;
    }
    for (uint32_t i = 0; i < n / 2U; i++) { Store x = t->store[first + i]; t->store[first + i] = t->store[first + n - 1U - i]; t->store[first + n - 1U - i] = x; }
    leaf->store0 = first;
    leaf->n_stores = n;
    return 1;
}

static int keep_logs(const Rec *r, Node *leaf) {
    TrjittHybridTree *t = r->t;
    leaf->log0 = t->n_log;
    leaf->n_logs = r->n_log;
    for (uint32_t i = 0; i < r->n_log; i++) {
        Log *p = grow(t->log, t->n_log, &t->cap_log, sizeof(Log));
        if (p == NULL) return 0;
        t->log = p;
        p[t->n_log++] = r->log[i];
    }
    return 1;
}

int64_t trjitt_hybrid_record(TrjittHybridTree *t, const TrjittNativeCtx *c) {
    if (t == NULL || c == NULL || !guards(t, c)) return -1;
    Rec r = { .t = t, .ro = c->rodata_ptr };
    int64_t rc = -10;
    uint8_t *ptr[MAX_EXT + 3], *copy[MAX_EXT + 3] = { 0 };
    mem_table(t, c, ptr);
    int ok = 1;
    for (uint32_t g = 0; g < t->n_mem; g++) {
        Mem *m = &r.mem[g];
        if (g < t->n_ext) *m = (Mem){ .va = t->ext[g].vm_addr, .len = t->ext[g].len, .writable = (t->ext[g].flags & TRJITT_EXT_REGION_WRITABLE) != 0U };
        else if (g == t->n_ext) *m = (Mem){ .va = 0x400000000ULL, .len = c->input_len, .writable = c->input_wlen != 0U };
        else if (g == t->n_ext + 1U) *m = (Mem){ .va = MM_STACK, .len = c->stack_len, .writable = c->stack_wlen != 0U };
        else *m = (Mem){ .va = 0x300000000ULL, .len = c->heap_len, .writable = c->heap_wlen != 0U };
        copy[g] = m->ptr = malloc(m->len + 1U);
        r.src[g] = calloc(m->len + 1U, sizeof(uint32_t));
        r.idx[g] = calloc(m->len + 1U, 1U);
        ok = ok && m->ptr != NULL && r.src[g] != NULL && r.idx[g] != NULL;
        if (ok && m->len != 0U) memcpy(m->ptr, ptr[g], m->len);
    }
    if (ok) {
        uint64_t regs[11];
        Word reg[11];
        patch(t, copy, regs);
        uint32_t varies = 0;
        for (uint32_t i = 0; i < t->n_rp; i++) varies |= 1U << t->rp[i].reg;
        for (uint32_t i = 0; i < 11U; i++) {
            if ((varies >> i & 1U) == 0U) reg[i] = konst(&r, regs[i]);
            else {
                reg[i] = (Word){ regs[i], value(t, V_REG, 64U, i, 0U, 0U) };
                if (reg[i].id == 0U) r.full = 1; else t->v[reg[i].id] = regs[i];
            }
        }
        uint32_t units = 0, halt = 0;
        int whole = !r.full && follow(&r, reg, &units, &halt);
        rc = r.full ? -10 : 0;
        if (t->node[r.at].kind == N_OPEN) {
            Node leaf = { .kind = N_LEAF, .r0 = reg[0].id, .units = units, .halt_pc = halt };
            if (whole && keep_stores(&r, &leaf) && keep_logs(&r, &leaf)) { t->node[r.at] = leaf; rc = 1; }
            else if (!r.full) t->node[r.at].kind = N_COLD;
        }
        if (seal(t)) make_code(t); else rc = -10;
    }
    for (uint32_t g = 0; g < t->n_mem; g++) { free(copy[g]); free(r.src[g]); free(r.idx[g]); }
    free(r.store);
    free(r.log);
    free(r.fact);
    return rc;
}

/* ---- making one ------------------------------------------------------------------------------ */

static int by_len(const void *a, const void *b) {
    const Run *x = a, *y = b;
    return x->len != y->len ? (x->len < y->len ? -1 : 1) : (x->at < y->at ? -1 : x->at > y->at);
}

static int add_runs(TrjittHybridTree *t, uint32_t g, const uint8_t *p, const uint8_t *mark, uint64_t len, uint32_t *cap) {
    for (uint64_t i = 0; i < len;) {
        if (mark != NULL && mark[i] != 0U) { i++; continue; }
        uint64_t j = i;
        while (j < len && (mark == NULL || mark[j] == 0U)) j++;
        Run *q = grow(t->runs, t->n_runs, cap, sizeof(Run));
        uint8_t *b = realloc(t->guard, t->guard_len + (size_t)(j - i));
        if (q != NULL) t->runs = q;
        if (b != NULL) t->guard = b;
        if (q == NULL || b == NULL) return 0;
        memcpy(b + t->guard_len, p + i, (size_t)(j - i));
        q[t->n_runs++] = (Run){ .region = g, .off = (uint32_t)i, .len = (uint32_t)(j - i), .at = t->guard_len };
        t->guard_len += (uint32_t)(j - i);
        i = j;
    }
    return 1;
}

void trjitt_hybrid_free(TrjittHybridTree *t) {
    if (t == NULL) return;
    trjitt_fast_prefix_free(t->fp);
    drop_code(t);
    drop_put(t);
    for (uint32_t g = 0; g < t->n_mem; g++) free(t->known[g]);
    free(t->runs); free(t->guard); free(t->stage); free(t->val); free(t->v); free(t->hash);
    free(t->node); free(t->store); free(t->log); free(t->step); free(t->stamp);
    free(t);
}

/* The images `Trjitt.Ir.SlotSpec.sysvarImage` gives, for the getters whose sysvar the slot has. */
static void getters(TrjittHybridTree *t, const TrjittSlotSpecConfig *spec) {
    static const struct { uint32_t hash, size, len; uint8_t id[8]; } G[4] = {
        { 0xd56b5fe9U, 40U, 40U, { 0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9 } },     /* clock */
        { 0xbf7188f6U, 17U, 24U, { 0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51 } },     /* rent */
        { 0x23a29a61U, 33U, 40U, { 0x06, 0xa7, 0xd5, 0x17, 0x18, 0xdc, 0x3f, 0xee } },     /* epoch schedule: seven bytes of padding behind the flag */
        { 0x188a0031U,  8U,  8U, { 0x06, 0xa7, 0xd5, 0x17, 0x19, 0x06, 0xdd, 0xe1 } },     /* last restart slot */
    };
    if ((spec->flags & TRJITT_SLOT_SPEC_SKIP_SYSCALLS) == 0U) return;
    for (uint32_t k = 0; k < 4U; k++) {
        for (uint32_t i = 0; i < spec->n_sysvars; i++) {
            const TrjittSlotSysvar *v = &spec->sysvars[i];
            if (memcmp(v->id, G[k].id, 8U) != 0 || v->data_len != G[k].size) continue;
            Getter *g = &t->getter[t->n_getter++];
            g->hash = G[k].hash; g->len = G[k].len;
            if (k == 2U) { memcpy(g->image, v->data, 17U); memcpy(g->image + 24, v->data + 17, 16U); }
            else memcpy(g->image, v->data, G[k].size);
            break;
        }
    }
}

int64_t trjitt_hybrid_new(const TrjittSlotProg *prog, const TrjittHostProgram *whole, const uint8_t *text, uint64_t text_len,
                          uint32_t sbpf_ver, const TrjittHostConfig *cfg, const TrjittNativeCtx *c, const uint8_t *unknown_input_mask,
                          const uint8_t *const *unknown_ext_masks, const TrjittSlotSpecConfig *spec, TrjittHybridTree **out) {
    if (out != NULL) *out = NULL;
    if (prog == NULL || whole == NULL || text == NULL || cfg == NULL || c == NULL || spec == NULL || out == NULL || text_len % 8U != 0U ||
        sbpf_ver > 3U || c->syscall_trampoline == NULL || (spec->n_sysvars != 0U && spec->sysvars == NULL) || c->ext_regions_count > MAX_EXT || (c->ext_regions_count != 0U && unknown_ext_masks == NULL) ||
        (c->input_len != 0U && unknown_input_mask == NULL) || c->input_len > UINT32_MAX || c->heap_len > UINT32_MAX) return -1;
    const uint64_t frame = cfg->stack_frame_size != 0U ? cfg->stack_frame_size : 4096U;
    const uint64_t deep = cfg->max_call_depth > 1U ? (cfg->max_call_depth - 1U) * frame * (cfg->enable_stack_frame_gaps != 0U ? 2U : 1U) : 0U;
    if (c->stack_len > UINT32_MAX || c->stack_wptr != c->stack_ptr) return -1;
    /* v1 and v2 move r10 themselves, and all their accesses are checked */
    if ((sbpf_ver == 0U || sbpf_ver == 3U) && (c->regs[10] < MM_STACK + frame || c->regs[10] + deep > MM_STACK + c->stack_len)) return -1;
    /* With gaps the reference and native code place all frames but the first differently: nothing may be there yet. */
    for (uint64_t i = frame; cfg->enable_stack_frame_gaps != 0U && i < c->stack_len; i++) if (c->stack_ptr[i] != 0U) return -1;
    TrjittHybridTree *t = calloc(1, sizeof(*t));
    if (t == NULL) return -10;
    t->whole = whole; t->text = text; t->slots = text_len / 8U; t->cfg = *cfg; t->spec_flags = spec->flags;
    t->ver = sbpf_ver; t->frame = frame;
    t->shape = *c;
    t->n_ext = (uint32_t)c->ext_regions_count;
    t->n_mem = t->n_ext + 3U;
    TrjittSlotSpecConfig patches = *spec;
    patches.flags |= TRJITT_SLOT_SPEC_PATCHES_ONLY;
    int64_t rc = trjitt_slot_prog_fast_prefix(prog, c, unknown_input_mask, unknown_ext_masks, &patches, &t->pinfo, &t->fp);
    if (rc == 0 && t->pinfo.ok != 1U) rc = -7;
    if (rc == 0 && t->pinfo.skipped_log_len >= TRJITT_SLOT_MAX_LOG) rc = -7;    /* cut off, perhaps */
    if (rc == 0) {
        /* A tree borrows a specific immutable whole, unlike an executor
         * whose program can be laid out again between calls. */
        const uint8_t *base = (const uint8_t *)trjitt_host_fn_ptr(whole);
        const uint32_t idx = base ? trjitt_host_resume_index(base, trjitt_host_code_len(whole), t->pinfo.resume_pc) : 0;
        if (idx) {
            uint32_t h[4], row[3];
            memcpy(h, base, sizeof(h));
            memcpy(row, base + h[2] + 12ULL * (idx - 1U), sizeof(row));
            t->fn = (trjitt_fn_t)(base + h[1]);
            t->leader = base + row[1];
            t->phi = (int32_t)row[2];
        } else if (!trjitt_fast_prefix_compile_resume(prog, t->fp, 0U, &t->code_len) ||
                   !(t->fn = trjitt_fast_prefix_fn_ptr(t->fp))) rc = -7;
    }
    uint64_t pool_len = 0;
    if (rc == 0 && trjitt_fast_prefix_export_patches(t->fp, t->base, &t->rp, &t->n_rp, &t->mp, &t->n_mp, &t->pool, &pool_len) != 0) rc = -7;
    if (rc != 0) { t->n_mem = 0U; trjitt_hybrid_free(t); return rc; }

    getters(t, spec);
    uint32_t cap = 0;
    int ok = 1;
    for (uint32_t g = 0; g < t->n_mem && ok; g++) {
        const uint64_t len = g < t->n_ext ? c->ext_regions_ptr[g].len : g == t->n_ext ? c->input_len : g == t->n_ext + 1U ? c->stack_len : c->heap_len;
        const uint8_t *mark = g < t->n_ext ? unknown_ext_masks[g] : g == t->n_ext ? unknown_input_mask : NULL;
        if (len > UINT32_MAX) { ok = 0; break; }
        t->known[g] = malloc((size_t)len + 1U);
        ok = t->known[g] != NULL;
        for (uint64_t i = 0; i < len && ok; i++) t->known[g][i] = mark == NULL || mark[i] == 0U;
        if (g < t->n_ext) t->ext[g] = c->ext_regions_ptr[g];
        if (g <= t->n_ext && ok) ok = add_runs(t, g, g < t->n_ext ? c->ext_regions_ptr[g].host_ptr : c->input_ptr, mark, len, &cap);
    }
    if (ok && t->n_runs > 1U) qsort(t->runs, t->n_runs, sizeof(Run), by_len);
    /* Behind the prefix a byte is known where it was and nobody wrote it, or where the prefix wrote a constant. */
    for (uint32_t i = 0; i < t->n_mp && ok; i++) {
        const TrjittFastMemPatch *q = &t->mp[i];
        memset(t->known[region_of_tag(t, q->dst_tag)] + q->dst_off, q->kind == 1U, q->len);
        if (q->kind != 1U && q->dst_tag != TAG_STACK && q->dst_tag != TAG_HEAP) t->stage_len += q->len;
    }
    for (uint32_t i = 0; i + 8U <= t->n_rp && ok; i++) {
        const TrjittFastRegPatch *q = &t->rp[i];
        uint32_t k = 0;
        while (k < 8U && q[k].reg == q->reg && q[k].byte == k && q[k].src_tag == q->src_tag && q[k].src_off == q->src_off + k) k++;
        if (k != 8U) continue;
        t->word[t->n_word].reg = q->reg; t->word[t->n_word].region = region_of_tag(t, q->src_tag); t->word[t->n_word++].off = (uint32_t)q->src_off;
        t->words |= 1U << q->reg;
        i += 7U;
    }
    t->stage = malloc(t->stage_len + 1U);
    t->val = malloc(MAX_VALUES * sizeof(Value));
    t->v = malloc(MAX_VALUES * sizeof(uint64_t));
    t->hash = calloc(2U * (size_t)MAX_VALUES, sizeof(uint32_t));
    t->stamp = malloc(MAX_VALUES * sizeof(uint32_t));
    t->node = malloc(64U * sizeof(Node));
    t->cap_node = 64U;
    if (!ok || t->stage == NULL || t->val == NULL || t->v == NULL || t->hash == NULL || t->stamp == NULL || t->node == NULL) {
        trjitt_hybrid_free(t);
        return -10;
    }
    make_put(t);
    t->n_val = 1U;                      /* 0 is no value */
    t->val[0] = (Value){ .op = V_CONST };
    t->v[0] = 0U;
    t->node[0] = (Node){ .kind = N_OPEN };
    t->n_node = 1U;
    *out = t;
    return 0;
}

void trjitt_hybrid_info(const TrjittHybridTree *t, TrjittHybridInfo *out) {
    if (t == NULL || out == NULL) return;
    memset(out, 0, sizeof(*out));
    out->prefix = t->pinfo;
    out->resume_code_len = t->code_len;
    out->guard_bytes = t->guard_len;
    out->path_values = t->path_values;
    uint8_t *seen = calloc(MAX_VALUES, 1U);
    for (uint32_t i = 0; i < t->n_step && seen != NULL; i++) { out->values += seen[t->step[i].to] == 0U; seen[t->step[i].to] = 1U; }
    free(seen);
    for (uint32_t i = 0; i < t->n_node; i++) {
        out->branches += t->node[i].kind == N_BRANCH;
        out->leaves += t->node[i].kind == N_LEAF;
        out->cold += t->node[i].kind == N_COLD;
    }
}
