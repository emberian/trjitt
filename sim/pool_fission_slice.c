/*
 * pool_fission_slice.c
 * The slicer of `pool_fission.h`: one transaction is executed by the simulation engine with this
 * file's interpreter in place of native code for every call frame that can see a shared byte.
 * The interpreter is the lockstep interpreter's scalar semantics (`ffi/trjitt_simd_batch.c`,
 * `simd_run_chunk_portable`, `simd_guest_load`, `simd_guest_store`) with a shadow beside every
 * register and every byte of stack, heap, instruction data, account data and lamports.
 *
 * A shadow entry says where a byte's value comes from: nowhere (it is what it is whatever the
 * shared accounts hold), byte k of a recorded expression, or a byte of a shared account as it
 * was before the transaction. An instruction whose operands have no shadow runs as it would
 * anywhere. One that has records an expression node; a branch on one records a guard; and a use
 * the slicer does not follow symbolically (an address, a length, the input of a hash, the
 * metadata of a CPI) records the guard "this value is what it was here" and continues with the
 * constant.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"

#include <pthread.h>
#include <stdio.h>

#define FX_MM_STACK 0x200000000ULL
#define FX_MM_HEAP  0x300000000ULL
#define FX_MM_INPUT 0x400000000ULL

#define FX_MAX_NODES  (1U << 16)
#define FX_MAX_GUARDS (1U << 14)
#define FX_MAX_SINKS  2048U
#define FX_MAX_CALLS  128U
#define FX_MAX_SUMS   96U
#define FX_SUM_POOL   4096U
#define FX_MAX_CAND   6U
#define FX_CALL_STEPS 6000U
#define FX_CAND_OWN   160U
/* node 1: a value that nobody knows, for it was left in a summarized call's own frames or registers. Copies of it and what is
 * computed from it are not known either, as in the checker (`Cell.unk`, a register that is `none`); a path that uses one (an
 * address, a branch, something stored to an account) is given up. */
#define FX_POISON     1U
#define FX_STACK_BYTES 262144U
#define FX_HEAP_BYTES  262144U
#define FX_IX_BYTES    1536U
#define FX_MAX_IDENT   1024U

/* syscall hashes (`sim/trjitt_sim_engine.c`) */
#define SYS_LOG 0x207559bdU
#define SYS_LOG_64 0x5c2a3178U
#define SYS_LOG_PUBKEY 0x7ef088caU
#define SYS_LOG_CU 0x52ba5096U
#define SYS_LOG_DATA 0x7317b434U
#define SYS_MEMCPY 0x717cc4a3U
#define SYS_MEMMOVE 0x434371f8U
#define SYS_MEMSET 0x3770fb22U
#define SYS_MEMCMP 0x5fdcde31U
#define SYS_ALLOC_FREE 0x83f00e8fU
#define SYS_SHA256 0x11f49d86U
#define SYS_KECCAK256 0xd7793abbU
#define SYS_BLAKE3 0x174c5122U
#define SYS_SHA512 0x9229cdccU
#define SYS_CREATE_PDA 0x9377323cU
#define SYS_TRY_FIND_PDA 0x48504a38U
#define SYS_GET_CLOCK 0xd56b5fe9U
#define SYS_GET_RENT 0xbf7188f6U
#define SYS_GET_EPOCH_SCHEDULE 0x0729f1aaU
#define SYS_GET_SYSVAR 0x13c1b505U
#define SYS_SET_RETURN_DATA 0xa226d3ebU
#define SYS_GET_RETURN_DATA 0x5d2245e4U
#define SYS_GET_STACK_HEIGHT 0x85532d94U
#define SYS_GET_LAST_RESTART_SLOT 0x188a0031U
#define SYS_CURVE_MSM 0x60a40880U
#define SYS_CURVE_VALIDATE 0xaa2607caU
#define SYS_INVOKE_C 0xa22b9c85U
#define SYS_INVOKE_RUST 0xd7449092U

/* ---- shadow memory --------------------------------------------------------------------------- */

/* entry: 0 = no dependence; bit 31 clear = byte (e & 7) of node (e >> 3); bit 31 set = byte
 * (e & 0xFFFFFF) of the account at index ((e >> 24) & 127) of the transaction's accounts, as it was
 * before the transaction (FX_LAM_OFF + k is byte k of its lamports, FX_KEY_OFF + k of its address):
 * a shared account's, or a parameter (`FxSym`). FX_PARAM_ACCT and FX_PDA_ACCT stand for the
 * instruction data and for the answers of program-address queries. */
#define SH_NODE(n, k)   (((uint32_t)(n) << 3) | (uint32_t)(k))
#define SH_SRC(h, off)  (0x80000000U | ((uint32_t)(h) << 24) | (uint32_t)(off))
#define SH_IS_SRC(e)    (((e) >> 31) != 0U)
#define SH_SRC_HOT(e)   (((e) >> 24) & 0x7FU)
#define SH_SRC_OFF(e)   ((e) & 0xFFFFFFU)

typedef struct FxShadow {
    uint32_t *e;            /* one entry per byte, valid on lines whose bit is set */
    uint64_t *bits;
    uint32_t  n;            /* bytes */
    uint32_t  cap;          /* bytes allocated */
    uint32_t  src;          /* shared account index + 1: an unset line below `src_len` is that account's bytes */
    uint32_t  src_base;     /* offset of byte 0 in the account (FX_LAM_OFF for lamports) */
    uint32_t  src_len;
    uint32_t *touched;
    uint32_t  n_touched, cap_touched;
    uint32_t  fixed;        /* an address: nothing may change it */
} FxShadow;

static int sh_reserve(FxShadow *s, uint32_t n) {
    if (n > s->cap) {
        uint32_t cap = (n + 4095U) & ~4095U;
        uint32_t *e = (uint32_t *)realloc(s->e, (size_t)cap * 4U);
        size_t nb = ((size_t)cap / 64U + 63U) / 64U + 1U;
        uint64_t *bits = (uint64_t *)calloc(nb, 8U);
        if (!e || !bits) { free(bits); if (e) s->e = e; return -1; }
        if (s->bits) { memcpy(bits, s->bits, (((size_t)s->cap / 64U + 63U) / 64U + 1U) * 8U); free(s->bits); }
        s->e = e; s->bits = bits; s->cap = cap;
    }
    s->n = n;
    return 0;
}

static inline int sh_live(const FxShadow *s, uint32_t line) {
    return (int)((s->bits[line >> 6] >> (line & 63U)) & 1ULL);
}

static void sh_materialize(FxShadow *s, uint32_t line) {
    uint32_t base = line * 64U;
    for (uint32_t k = 0U; k < 64U && base + k < s->cap; k++) {
        s->e[base + k] = (s->src && base + k < s->src_len) ? SH_SRC(s->src - 1U, s->src_base + base + k) : 0U;
    }
    s->bits[line >> 6] |= 1ULL << (line & 63U);
    if (s->n_touched == s->cap_touched) {
        s->cap_touched = s->cap_touched ? s->cap_touched * 2U : 64U;
        s->touched = (uint32_t *)realloc(s->touched, (size_t)s->cap_touched * 4U);
    }
    s->touched[s->n_touched++] = line;
}

static inline uint32_t sh_get(const FxShadow *s, uint32_t off) {
    if (!sh_live(s, off >> 6)) return (s->src && off < s->src_len) ? SH_SRC(s->src - 1U, s->src_base + off) : 0U;
    return s->e[off];
}

static inline void sh_put(FxShadow *s, uint32_t off, uint32_t entry) {
    uint32_t line = off >> 6;
    if (!sh_live(s, line)) {
        if (entry == 0U && !(s->src && line * 64U < s->src_len)) return;
        sh_materialize(s, line);
    }
    s->e[off] = entry;
}

/* 1 when `[off, off + len)` (len <= 8) lies in lines that hold no entry at all. */
static inline int sh_clean(const FxShadow *s, uint32_t off, uint32_t len) {
    const uint32_t l0 = off >> 6, l1 = (off + len - 1U) >> 6;
    if (s->src && off < s->src_len) return 0;
    return !sh_live(s, l0) && (l1 == l0 || !sh_live(s, l1));
}

static int sh_any(const FxShadow *s, uint32_t off, uint32_t len) {
    if (!s || len == 0U) return 0;
    uint32_t l0 = off >> 6, l1 = (off + len - 1U) >> 6;
    for (uint32_t l = l0; l <= l1; l++) {
        uint32_t lo = (l * 64U > off) ? l * 64U : off;
        uint32_t hi = (l * 64U + 64U < off + len) ? l * 64U + 64U : off + len;
        if (!sh_live(s, l)) {
            if (s->src && lo < s->src_len) return 1;
            continue;
        }
        for (uint32_t i = lo; i < hi; i++) if (s->e[i]) return 1;
    }
    return 0;
}

static void sh_reset(FxShadow *s) {
    for (uint32_t i = 0U; i < s->n_touched; i++) s->bits[s->touched[i] >> 6] &= ~(1ULL << (s->touched[i] & 63U));
    s->n_touched = 0U;
    s->src = 0U; s->src_len = 0U; s->src_base = 0U;
}

static void sh_free(FxShadow *s) { free(s->e); free(s->bits); free(s->touched); memset(s, 0, sizeof(*s)); }

/* ---- the slicer -------------------------------------------------------------------------------- */

typedef struct FxLam { uint32_t e[8]; uint64_t val; } FxLam;
/* Seeds and program of a derivation: bytes and shadow entries. */
typedef struct FxDerive { uint32_t kind, n, e[FX_CALL_MAX_IN * 8U]; uint8_t b[FX_CALL_MAX_IN * 8U]; } FxDerive;

typedef struct FxAcct {
    FxShadow data, lam, key;
    uint64_t epoch;
    int32_t  hot;
    uint32_t sym;           /* some part of it is a parameter */
    /* who has touched a byte of the data (keep mode): 0 nobody, 1 an access at a fixed place, 2 + w window w */
    uint8_t *own;
    uint32_t own_cap, own_lo, own_hi;   /* bytes outside [own_lo, own_hi) are 0 */
    uint32_t fix_lo, fix_hi;            /* extent of the 1s */
} FxAcct;

/* Bytes of an account's data reached through one computed address (`FX_MAX_WIN`). */
typedef struct FxWin {
    uint32_t acct;          /* index in the transaction */
    uint32_t root;          /* node: the address but for a constant */
    uint32_t range;         /* its RANGE node */
    uint32_t lo, hi;        /* extent of what it reached, as recorded */
    uint32_t like;          /* window + 1 that it was found to move with */
    uint8_t  wrote, pinned; /* pinned: guards keep it where it was recorded */
} FxWin;

/* An address as the engine sees it: bytes and where they come from. */
typedef struct FxKey { uint32_t e[32]; uint8_t b[32]; } FxKey;

typedef struct FxCandCell { uint64_t va; uint32_t width; uint32_t e[8]; uint64_t val; } FxCandCell;

typedef struct FxCand {
    uint32_t   node_mark, guard_mark, sum_mark, sumpool_mark, call_mark;
    uint32_t   seq0, frame_idx;
    uint64_t   own_va_lo, own_va_hi;
    uint64_t   entry_pc, r10, reg[5], steps0;
    uint32_t   rs[5];
    uint32_t   n_in, n_out, impure;
    uint32_t   skip_node;   /* the slicer's skipped-instruction sum when the callee was entered */
    uint64_t   skip_rec;
    uint32_t   inner;       /* a call inside it was summarized: it stays a sequence of operations */
    uint32_t   n_own;       /* stores to its own frames, or UINT32_MAX when there were too many to list */
    FxCandCell in[FX_CAND_MAX_IN];
    FxCandCell out[FX_CAND_MAX_OUT];
    struct { uint32_t phys, width; } own[FX_CAND_OWN];
} FxCand;

typedef struct FxCallFrame {
    uint64_t r6, r7, r8, r9, r10;
    uint32_t s6, s7, s8, s9;
    uint32_t return_pc;
} FxCallFrame;

typedef struct FxFrame {
    TrjittSimFrameInfo      *fi;
    const TrjittSimdProgram *prog;
    TrjittNativeCtx         *c;
    FxShadow                 stack, heap, ix;
    uint32_t                *stamp;          /* per stack byte: sequence number of the last store */
    uint32_t                 rs[11];
    uint32_t                 stack_hi, heap_hi;
    /* the input segment last resolved: guest range, its shadow (or NULL) and the shadow offset of `in_lo` */
    uint64_t                 in_lo, in_hi;
    FxShadow                *in_sh;
    uint32_t                 in_off;
    FxLam                    snap[TRJITT_SIM_MAX_IX_ACCOUNTS];
    FxLam                    pre[TRJITT_SIM_MAX_IX_ACCOUNTS];
    FxCallFrame              calls[TRJITT_SIMD_MAX_CALL_DEPTH];
} FxFrame;

/* What `fx_reads` found. */
#define FX_READS 1024U
#define FX_AVOID 512U
typedef struct FxReads { const TrjittSimdProgram *prog; uint64_t entry; uint32_t mask; } FxReads;

struct FxSlicer {
    FxReads reads[FX_READS];
    struct { uint8_t elf_sha256[32]; uint64_t entry_pc; } avoid[FX_AVOID];     /* functions that are followed wherever they are called; the oldest make room */
    uint32_t n_avoid;
    TrjittSimWorker *w;
    const TrjittSimSnapshot *snap;
    FxHotSet         hot;
    uint32_t        *hot_hash;      /* open addressing: hot index + 1 */
    uint32_t         hot_mask;
    int      division;          /* ask whether callees divide */
    uint64_t         epoch;
    uint32_t         summarize_guards;
    int              keep_rent;

    FxNode  *nodes;   uint32_t n_nodes;
    FxGuard *guards;  uint32_t n_guards;
    FxSink  *sinks;   uint32_t n_sinks;
    FxCall  *calls;   uint32_t n_calls;
    FxSumEq *sums;    uint32_t n_sums;
    const TrjittSimdProgram *ro[8];    uint32_t n_ro;
    FxOpnd  *sum_pool; uint32_t n_sum_pool;
    uint32_t *memo;   /* LOAD nodes by (account, offset, width) */

    FxAcct   acct[TRJITT_SIM_MAX_TX_ACCOUNTS];
    FxFrame *fr[TRJITT_SIM_MAX_CPI_DEPTH + 1U];
    FxCand   cand[FX_MAX_CAND];
    uint32_t n_cand;
    uint32_t cand_lo;       /* candidates below this belong to a calling frame (all impure by now) */
    uint32_t n_live;        /* candidates that can still become one operation */
    uint32_t seq;

    uint32_t pend_ix[FX_IX_BYTES];
    uint32_t pend_ix_len, pend_ix_any;
    uint32_t ret_sh[TRJITT_SIM_MAX_RETURN_DATA];
    uint32_t ret_len, ret_any;
    uint64_t len_ref[TRJITT_SIM_MAX_IX_ACCOUNTS];

    uint32_t bail;
    uint32_t fee_done;
    uint64_t cu_limit;
    uint32_t root;          /* stack height of the message's own instructions */
    uint32_t skip_node;     /* sum, over branches recorded as choices, of the instructions each skipped */
    uint64_t skip_rec;      /* that sum on this run */
    uint64_t insns, tainted, sliced_frames, native_frames, summarized;
    const TrjittSimTx *tx;
    const uint8_t *const *pmask;    /* per top-level instruction: its parameter bytes, or NULL */
    const FxSymAcct *sym;           /* per account: which parts of it are parameters, or NULL */
    FxPda    *pda;    uint32_t n_pda;
    uint32_t  pda_uses[FX_MAX_PDA];
    FxPda    *pda_cur;              /* the query of the syscall being delivered */
    FxDerive  derive;               /* the same of a kept path */
    uint32_t  pda_live;
    uint32_t  cmp_node, cmp_live;   /* the result of the `sol_memcmp_` being delivered */
    FxIdent  *ident;  uint32_t n_ident;
    uint8_t   touched[TRJITT_SIM_MAX_TX_ACCOUNTS], lam_ident[TRJITT_SIM_MAX_TX_ACCOUNTS];
    FxKey     signer[16];
    int       keep;
    FxWin     win[FX_MAX_WIN]; uint32_t n_win;
    FxCertRun cert;                 /* the frames of the run, for `trjitt_certify_fission_tape` (keep mode) */
    /* guest ranges the instruction or syscall at hand reaches through a window */
    struct { uint64_t va, len; uint32_t w; } through[2]; uint32_t n_through;
    TrjittSimResult res;
};

static int fx_debug;         /* TRJITT_FISSION_DEBUG=1: say why a sliced frame halted or a path was given up */

static pthread_once_t fx_debug_once = PTHREAD_ONCE_INIT;
static void fx_debug_read(void) { const char *v = getenv("TRJITT_FISSION_DEBUG"); fx_debug = v ? atoi(v) : 0; }

static inline void fx_bail(FxSlicer *S, uint32_t why) {
    if (!S->bail) {
        S->bail = why;
        if (fx_debug) fprintf(stderr, "fission: no path (reason %u) after %llu instructions\n", why, (unsigned long long)S->insns);
    }
}

static uint64_t fx_key_hash(const uint8_t k[32]) {
    uint64_t h; memcpy(&h, k + 8, 8);
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32;
    return h;
}

static int32_t fx_hot_lookup(const FxSlicer *S, const uint8_t key[32]) {
    if (S->hot.n == 0U) return -1;
    uint32_t i = (uint32_t)fx_key_hash(key) & S->hot_mask;
    while (S->hot_hash[i]) {
        uint32_t h = S->hot_hash[i] - 1U;
        if (memcmp(S->hot.keys[h], key, 32U) == 0) return (int32_t)h;
        i = (i + 1U) & S->hot_mask;
    }
    return -1;
}

/* ---- nodes -------------------------------------------------------------------------------------- */

static uint32_t fx_node(FxSlicer *S, uint8_t op, uint8_t aux, FxOpnd a, FxOpnd b, uint32_t x, uint64_t val) {
    if (a.node == FX_POISON || b.node == FX_POISON) { fx_bail(S, TRJITT_FISSION_BAIL_POISON); return FX_POISON; }
    if (S->n_nodes + 1U >= FX_MAX_NODES) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return FX_POISON; }
    uint32_t id = ++S->n_nodes;
    FxNode *n = &S->nodes[id];
    n->op = op; n->aux = aux; n->a = a.node; n->b = b.node; n->x = x; n->val = val;
    n->fl = 0U; n->imm = 0ULL;
    if (fx_op_is_binary(op)) {
        if (!a.node) { n->fl |= FX_A_IMM; n->imm = a.val; }
        if (!b.node) { n->fl |= FX_B_IMM; n->imm = b.val; }
    }
    return id;
}

static inline FxOpnd fx_c(uint64_t v) { FxOpnd o = { 0U, v }; return o; }
static inline FxOpnd fx_n(const FxSlicer *S, uint32_t id) { FxOpnd o = { id, S->nodes[id].val }; return o; }

static uint32_t fx_bin(FxSlicer *S, uint8_t op, FxOpnd a, FxOpnd b) {
    return fx_node(S, op, 0U, a, b, 0U, fx_eval_op(op, a.val, b.val));
}
static uint32_t fx_un(FxSlicer *S, uint8_t op, FxOpnd a) {
    return fx_node(S, op, 0U, a, fx_c(0ULL), 0U, fx_eval_op(op, a.val, 0ULL));
}

static void fx_guard(FxSlicer *S, uint32_t node, uint32_t expect) {
    if (!node) return;
    if (node == FX_POISON) { fx_bail(S, TRJITT_FISSION_BAIL_POISON); return; }
    if (S->n_guards >= FX_MAX_GUARDS) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
    S->guards[S->n_guards].node = node;
    S->guards[S->n_guards].expect = expect;
    S->n_guards++;
}

/* Is one of these bytes not known? */
static inline int fx_unknown(const uint32_t *e, uint32_t w) {
    for (uint32_t k = 0U; k < w; k++) if (e[k] >> 3 == FX_POISON) return 1;
    return 0;
}

/* The value of a compare node is 0 or 1; `expect` is what it was on this run. */
static void fx_guard_cmp(FxSlicer *S, uint8_t op, FxOpnd a, FxOpnd b) {
    if (!a.node && !b.node) return;
    uint32_t n = fx_bin(S, op, a, b);
    fx_guard(S, n, (uint32_t)S->nodes[n].val);
}

/* The window byte `off` of an account belongs to, + 1; 0 when it stays where it is. */
static inline uint32_t fx_win_of(const FxSlicer *S, uint32_t acct, uint32_t off) {
    if (!S->n_win || acct >= FX_CLOCK_ACCT) return 0U;
    const FxAcct *fa = &S->acct[acct];
    return (off >= fa->own_lo && off < fa->own_hi && fa->own[off] >= 2U) ? fa->own[off] - 1U : 0U;
}

static uint32_t fx_load_node(FxSlicer *S, uint32_t hot, uint32_t off, uint32_t w, uint64_t val) {
    const uint32_t wi = fx_win_of(S, hot, off), range = wi ? S->win[wi - 1U].range : 0U;
    uint32_t h = (hot * 0x9E3779B1U ^ off * 0x85EBCA77U ^ w) & 4095U;
    for (uint32_t probe = 0U; probe < 8U; probe++, h = (h + 1U) & 4095U) {
        uint32_t id = S->memo[h];
        if (id && id <= S->n_nodes) {
            const FxNode *n = &S->nodes[id];
            if (n->op == TRJITT_FX_LOAD && n->a == hot && n->x == off && n->aux == w) return id;
            continue;
        }
        uint32_t nid = fx_node(S, TRJITT_FX_LOAD, (uint8_t)w, fx_c(0), fx_c(0), off, val);
        if (nid != FX_POISON) { S->nodes[nid].a = hot; S->nodes[nid].b = range; S->memo[h] = nid; }
        return nid;
    }
    uint32_t nid = fx_node(S, TRJITT_FX_LOAD, (uint8_t)w, fx_c(0), fx_c(0), off, val);
    if (nid != FX_POISON) { S->nodes[nid].a = hot; S->nodes[nid].b = range; }
    return nid;
}

#define FX_BYTE_UNKNOWN 0xFFFFFFFFU

/* Where byte `k` of node `n` comes from, when shifts, masks and ORs only moved it there: a
 * shadow entry naming a byte of a shared account, 0 for a byte that is always zero, or
 * FX_BYTE_UNKNOWN. Compilers read and write packed fields through such moves; seeing through
 * them keeps a field that is copied back from looking like a field that was computed. */
static uint32_t fx_byte_of(const FxSlicer *S, uint32_t n, uint32_t k, uint32_t depth) {
    if (k >= 8U) return 0U;
    if (n <= FX_POISON || depth > 10U) return FX_BYTE_UNKNOWN;
    const FxNode *x = &S->nodes[n];
    switch (x->op) {
        case TRJITT_FX_LOAD:
            if (k >= x->aux) return 0U;
            return SH_SRC(x->a, fx_x_to_off(x->x) + k);
        case TRJITT_FX_SHR:
            if (!(x->fl & FX_B_IMM) || (x->imm & 7ULL) || x->imm > 56ULL) return FX_BYTE_UNKNOWN;
            return fx_byte_of(S, x->a, k + (uint32_t)(x->imm >> 3), depth + 1U);
        case TRJITT_FX_SHL:
            if (!(x->fl & FX_B_IMM) || (x->imm & 7ULL) || x->imm > 56ULL) return FX_BYTE_UNKNOWN;
            return (k < (uint32_t)(x->imm >> 3)) ? 0U : fx_byte_of(S, x->a, k - (uint32_t)(x->imm >> 3), depth + 1U);
        case TRJITT_FX_AND: {
            if (!(x->fl & (FX_A_IMM | FX_B_IMM))) return FX_BYTE_UNKNOWN;
            const uint32_t m = (uint32_t)(x->imm >> (8U * k)) & 0xFFU;
            if (m == 0U) return 0U;
            return (m == 0xFFU) ? fx_byte_of(S, (x->fl & FX_A_IMM) ? x->b : x->a, k, depth + 1U) : FX_BYTE_UNKNOWN;
        }
        case TRJITT_FX_OR: {
            if (x->fl & (FX_A_IMM | FX_B_IMM)) {
                return ((x->imm >> (8U * k)) & 0xFFULL) ? FX_BYTE_UNKNOWN : fx_byte_of(S, (x->fl & FX_A_IMM) ? x->b : x->a, k, depth + 1U);
            }
            const uint32_t p = fx_byte_of(S, x->a, k, depth + 1U);
            if (p == FX_BYTE_UNKNOWN) return p;
            const uint32_t q = fx_byte_of(S, x->b, k, depth + 1U);
            return (p == 0U) ? q : (q == 0U) ? p : FX_BYTE_UNKNOWN;
        }
        case TRJITT_FX_ZEXT32:
            return (k >= 4U) ? 0U : fx_byte_of(S, x->a, k, depth + 1U);
        default:
            return FX_BYTE_UNKNOWN;
    }
}

/* The shadow entry for byte `k` of a stored node. A byte that is always zero keeps the node as
 * its entry: only a store of a constant may clear a shadow. */
static inline uint32_t fx_store_entry(const FxSlicer *S, uint32_t n, uint32_t k) {
    const uint32_t p = fx_byte_of(S, n, k, 0U);
    return (p == FX_BYTE_UNKNOWN || p == 0U) ? SH_NODE(n, k) : p;
}

/* The expression of `w` bytes with shadow entries `e` and value `val`; 0 when none has a shadow. */
static uint32_t fx_entries_node(FxSlicer *S, const uint32_t *e, uint32_t w, uint64_t val) {
    uint32_t any = 0U;
    for (uint32_t k = 0U; k < w; k++) any |= e[k];
    if (!any) return 0U;
    const uint64_t wmask = (w == 8U) ? UINT64_MAX : ((1ULL << (8U * w)) - 1ULL);
    /* one node, whole or its low bytes */
    if (!SH_IS_SRC(e[0]) && (e[0] & 7U) == 0U) {
        uint32_t n = e[0] >> 3, ok = 1U;
        for (uint32_t k = 1U; k < w; k++) ok &= (e[k] == SH_NODE(n, k));
        if (ok) {
            if (n == FX_POISON) { fx_bail(S, TRJITT_FISSION_BAIL_POISON); return FX_POISON; }
            if (w == 8U) return n;
            return fx_bin(S, TRJITT_FX_AND, fx_n(S, n), fx_c(wmask));
        }
    }
    /* general: OR of shifted pieces over the constant bytes */
    uint64_t cpart = 0ULL;
    uint32_t acc = 0U;
    for (uint32_t k = 0U; k < w;) {
        if (e[k] == 0U) { cpart |= ((val >> (8U * k)) & 0xFFULL) << (8U * k); k++; continue; }
        uint32_t piece = 0U, m = 1U;
        if (SH_IS_SRC(e[k])) {
            uint32_t hot = SH_SRC_HOT(e[k]), off = SH_SRC_OFF(e[k]);
            while (k + m < w && e[k + m] == SH_SRC(hot, off + m) && fx_win_of(S, hot, off + m) == fx_win_of(S, hot, off)) m++;
            m = (m >= 8U) ? 8U : (m >= 4U) ? 4U : (m >= 2U) ? 2U : 1U;
            const uint64_t pv = (val >> (8U * k)) & ((m == 8U) ? UINT64_MAX : ((1ULL << (8U * m)) - 1ULL));
            piece = fx_load_node(S, hot, fx_off_to_x(off), m, pv);
        } else {
            uint32_t n = e[k] >> 3, b0 = e[k] & 7U;
            if (n == FX_POISON) { fx_bail(S, TRJITT_FISSION_BAIL_POISON); return FX_POISON; }
            while (k + m < w && b0 + m < 8U && e[k + m] == SH_NODE(n, b0 + m)) m++;     /* byte 8 would be the next node's first */
            piece = n;
            if (b0) piece = fx_bin(S, TRJITT_FX_SHR, fx_n(S, piece), fx_c(8ULL * b0));
            if (b0 + m < 8U) piece = fx_bin(S, TRJITT_FX_AND, fx_n(S, piece), fx_c((1ULL << (8U * m)) - 1ULL));
        }
        if (k) piece = fx_bin(S, TRJITT_FX_SHL, fx_n(S, piece), fx_c(8ULL * k));
        acc = acc ? fx_bin(S, TRJITT_FX_OR, fx_n(S, acc), fx_n(S, piece)) : piece;
        k += m;
    }
    if (cpart) acc = fx_bin(S, TRJITT_FX_OR, fx_n(S, acc), fx_c(cpart));
    return acc;
}

/* ---- guest memory: `simd_guest_load` / `simd_guest_store` of ffi/trjitt_simd_batch.c ---------- */

static inline int fxg_has_ext(const TrjittNativeCtx *ctx) {
    return ctx->ext_regions_count > 0ULL && ctx->ext_regions_ptr != NULL &&
           (uintptr_t)ctx->ext_regions_ptr != UINTPTR_MAX;
}

static const TrjittExtRegion *fxg_ext(const TrjittNativeCtx *ctx, uint64_t vaddr, uint32_t width, int *grow_or_cow) {
    *grow_or_cow = 0;
    if (!fxg_has_ext(ctx)) return NULL;
    const TrjittExtRegion *tbl = ctx->ext_regions_ptr;
    uint64_t lo = 0ULL, hi = ctx->ext_regions_count;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        if (tbl[mid].vm_addr <= vaddr) lo = mid + 1ULL; else hi = mid;
    }
    if (lo > 0ULL) {
        const TrjittExtRegion *r = &tbl[lo - 1ULL];
        uint64_t off = vaddr - r->vm_addr;
        if (off <= r->len && (uint64_t)width <= r->len - off) return r;
        if ((r->flags & (TRJITT_EXT_REGION_COW | TRJITT_EXT_REGION_GROWABLE)) != 0U && off < r->len + 10240ULL) *grow_or_cow = 1;
    }
    return NULL;
}

static inline uint64_t fxg_rd(const uint8_t *p, uint32_t w) {
    uint64_t v = 0ULL; memcpy(&v, p, w); return v;
}
static inline void fxg_wr(uint8_t *p, uint32_t w, uint64_t v) { memcpy(p, &v, w); }

/* Physical stack offset of `[vaddr, vaddr + width)`, or UINT64_MAX (`*gap` set for a frame gap). */
static inline uint64_t fxg_stack_phys(const TrjittSimdProgram *prog, uint64_t stack_len, uint64_t vaddr,
                                      uint32_t width, int *gap) {
    uint64_t off = vaddr - FX_MM_STACK;
    *gap = 0;
    if (!prog->enable_stack_frame_gaps || prog->stack_frame_size == 0U) {
        return (off <= stack_len && (uint64_t)width <= stack_len - off) ? off : UINT64_MAX;
    }
    uint64_t fsz = (uint64_t)prog->stack_frame_size;
    if (off >= 2ULL * stack_len) return UINT64_MAX;
    uint64_t fidx = off / fsz, in_f = off % fsz;
    if ((fidx & 1ULL) != 0ULL || in_f + (uint64_t)width > fsz) { *gap = 1; return UINT64_MAX; }
    uint64_t phys = (fidx >> 1) * fsz + in_f;
    return (phys + (uint64_t)width <= stack_len) ? phys : UINT64_MAX;
}

static int fxg_load(const TrjittSimdProgram *prog, const TrjittNativeCtx *ctx, uint64_t vaddr, uint32_t width,
                    uint64_t *out, uint8_t *fk) {
    if (vaddr >= FX_MM_STACK) {
        int gap = 0;
        uint64_t phys = fxg_stack_phys(prog, ctx->stack_len, vaddr, width, &gap);
        if (gap) { *fk = (uint8_t)TRJITT_FAULT_STACK_GAP_AV; return 0; }
        if (phys != UINT64_MAX && ctx->stack_ptr) { *out = fxg_rd(ctx->stack_ptr + phys, width); return 1; }
    }
    if (vaddr >= FX_MM_INPUT && ctx->input_ptr != NULL) {
        uint64_t off = vaddr - FX_MM_INPUT;
        if (off <= ctx->input_len && (uint64_t)width <= ctx->input_len - off) { *out = fxg_rd(ctx->input_ptr + off, width); return 1; }
    }
    if (vaddr >= FX_MM_HEAP && ctx->heap_ptr != NULL) {
        uint64_t off = vaddr - FX_MM_HEAP;
        if (off <= ctx->heap_len && (uint64_t)width <= ctx->heap_len - off) { *out = fxg_rd(ctx->heap_ptr + off, width); return 1; }
    }
    uint64_t ro_base = (prog->sbpf_ver == 3U) ? 0ULL : ctx->rodata_vaddr;
    if (ctx->rodata_ptr != NULL && vaddr >= ro_base) {
        uint64_t off = vaddr - ro_base;
        if (off <= ctx->rodata_len && (uint64_t)width <= ctx->rodata_len - off) { *out = fxg_rd(ctx->rodata_ptr + off, width); return 1; }
    }
    int gc = 0;
    const TrjittExtRegion *er = fxg_ext(ctx, vaddr, width, &gc);
    if (er != NULL && er->host_ptr != NULL) { *out = fxg_rd(er->host_ptr + (vaddr - er->vm_addr), width); return 1; }
    if (width > 1U && fxg_has_ext(ctx)) {
        const TrjittExtRegion *er0 = fxg_ext(ctx, vaddr, 1U, &gc);
        if (er0 != NULL && er0->host_ptr != NULL) {
            uint64_t acc = 0ULL;
            for (uint32_t b = 0U; b < width; b++) {
                const TrjittExtRegion *erb = fxg_ext(ctx, vaddr + b, 1U, &gc);
                if (erb == NULL || erb->host_ptr == NULL) { *fk = (uint8_t)TRJITT_FAULT_LOAD_AV; return 0; }
                acc |= (uint64_t)erb->host_ptr[(vaddr + b) - erb->vm_addr] << (8U * b);
            }
            *out = acc;
            return 1;
        }
    }
    *fk = (uint8_t)TRJITT_FAULT_LOAD_AV;
    return 0;
}

static int fxg_cow_trap(TrjittNativeCtx *ctx, const uint64_t regs[11], int64_t *cu, uint64_t va, uint32_t len) {
    memcpy(ctx->regs, regs, 11U * sizeof(uint64_t));
    ctx->cu = *cu;
    ctx->fault_vaddr = va; ctx->fault_len = len; ctx->fault_kind = TRJITT_FAULT_STORE_AV; ctx->exit_code = 0U;
    (void)ctx->syscall_trampoline(ctx);
    *cu = ctx->cu;
    return ctx->exit_code == 0U;
}

static int fxg_store(const TrjittSimdProgram *prog, TrjittNativeCtx *ctx, const uint64_t regs[11], int64_t *cu,
                     uint64_t vaddr, uint32_t width, uint64_t val, uint8_t *fk) {
    if (vaddr >= FX_MM_STACK) {
        uint64_t off = vaddr - FX_MM_STACK;
        if (!prog->enable_stack_frame_gaps || prog->stack_frame_size == 0U) {
            if (ctx->stack_wptr && off <= ctx->stack_wlen && (uint64_t)width <= ctx->stack_wlen - off) {
                fxg_wr(ctx->stack_wptr + off, width, val);
                return 1;
            }
            if (ctx->stack_ptr && off <= ctx->stack_len && (uint64_t)width <= ctx->stack_len - off) {
                *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0;
            }
        } else {
            uint64_t fsz = (uint64_t)prog->stack_frame_size;
            if (off < 2ULL * ctx->stack_len) {
                uint64_t fidx = off / fsz, in_f = off % fsz;
                if ((fidx & 1ULL) != 0ULL || in_f + (uint64_t)width > fsz) { *fk = (uint8_t)TRJITT_FAULT_STACK_GAP_AV; return 0; }
                uint64_t phys = (fidx >> 1) * fsz + in_f;
                if (ctx->stack_wptr && phys + (uint64_t)width <= ctx->stack_wlen) { fxg_wr(ctx->stack_wptr + phys, width, val); return 1; }
                *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0;
            }
        }
    }
    /* The engine gives native code a writable prefix of the input (`input_wlen`) and a region
     * table for the rest; only the prefix is decided here. */
    if (vaddr >= FX_MM_INPUT && ctx->input_wptr != NULL) {
        uint64_t off = vaddr - FX_MM_INPUT;
        if (off <= ctx->input_wlen && (uint64_t)width <= ctx->input_wlen - off) {
            fxg_wr(ctx->input_wptr + off, width, val);
            return 1;
        }
        if (!fxg_has_ext(ctx) && off <= ctx->input_len && (uint64_t)width <= ctx->input_len - off) {
            *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
            return 0;
        }
    }
    if (vaddr >= FX_MM_HEAP && vaddr < FX_MM_INPUT && ctx->heap_ptr != NULL) {
        uint64_t off = vaddr - FX_MM_HEAP;
        if (off <= ctx->heap_len && (uint64_t)width <= ctx->heap_len - off) {
            if (ctx->heap_wptr != NULL && off <= ctx->heap_wlen && (uint64_t)width <= ctx->heap_wlen - off) {
                fxg_wr(ctx->heap_wptr + off, width, val);
                return 1;
            }
            *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
            return 0;
        }
    }
    uint64_t ro_base = (prog->sbpf_ver == 3U) ? 0ULL : ctx->rodata_vaddr;
    if (ctx->rodata_ptr != NULL && vaddr >= ro_base) {
        uint64_t off = vaddr - ro_base;
        if (off <= ctx->rodata_len && (uint64_t)width <= ctx->rodata_len - off) { *fk = (uint8_t)TRJITT_FAULT_STORE_AV; return 0; }
    }
    for (int attempt = 0; attempt < 2; attempt++) {
        int grow_or_cow = 0;
        const TrjittExtRegion *er = fxg_ext(ctx, vaddr, width, &grow_or_cow);
        if (er != NULL) {
            if ((er->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) == TRJITT_EXT_REGION_WRITABLE &&
                er->host_ptr != NULL) {
                fxg_wr(er->host_ptr + (vaddr - er->vm_addr), width, val);
                return 1;
            }
            if (attempt == 0 && (er->flags & TRJITT_EXT_REGION_COW) != 0U && ctx->syscall_trampoline != NULL) grow_or_cow = 1;
            else break;
        }
        if (attempt == 0 && grow_or_cow && ctx->syscall_trampoline != NULL) {
            if (!fxg_cow_trap(ctx, regs, cu, vaddr, width)) { *fk = (uint8_t)TRJITT_FAULT_STORE_AV; return 0; }
            if (vaddr >= FX_MM_INPUT && ctx->input_wptr != NULL) {
                uint64_t off = vaddr - FX_MM_INPUT;
                if (off <= ctx->input_wlen && (uint64_t)width <= ctx->input_wlen - off) { fxg_wr(ctx->input_wptr + off, width, val); return 1; }
            }
            continue;
        }
        break;
    }
    if (width > 1U && fxg_has_ext(ctx)) {
        int gc0 = 0;
        const TrjittExtRegion *er0 = fxg_ext(ctx, vaddr, 1U, &gc0);
        if (er0 != NULL || gc0) {
            uint8_t *ptrs[8];
            for (uint32_t b = 0U; b < width; b++) {
                uint64_t bva = vaddr + b;
                int ok_b = 0;
                for (int att = 0; att < 2; att++) {
                    int gcb = 0;
                    const TrjittExtRegion *erb = fxg_ext(ctx, bva, 1U, &gcb);
                    if (erb != NULL && (erb->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) == TRJITT_EXT_REGION_WRITABLE &&
                        erb->host_ptr != NULL) { ok_b = 1; break; }
                    if (att == 0 && ((erb != NULL && (erb->flags & TRJITT_EXT_REGION_COW) != 0U) || gcb) &&
                        ctx->syscall_trampoline != NULL) {
                        if (!fxg_cow_trap(ctx, regs, cu, bva, 1U)) { *fk = (uint8_t)TRJITT_FAULT_STORE_AV; return 0; }
                        continue;
                    }
                    break;
                }
                if (!ok_b) { *fk = (uint8_t)TRJITT_FAULT_STORE_AV; return 0; }
            }
            for (uint32_t b = 0U; b < width; b++) {
                int gcb = 0;
                uint64_t bva = vaddr + b;
                const TrjittExtRegion *erb = fxg_ext(ctx, bva, 1U, &gcb);
                if (erb == NULL || erb->host_ptr == NULL ||
                    (erb->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) != TRJITT_EXT_REGION_WRITABLE) {
                    *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
                    return 0;
                }
                ptrs[b] = erb->host_ptr + (bva - erb->vm_addr);
            }
            for (uint32_t b = 0U; b < width; b++) *ptrs[b] = (uint8_t)(val >> (8U * b));
            return 1;
        }
    }
    *fk = (uint8_t)TRJITT_FAULT_STORE_AV;
    return 0;
}

/* Read guest bytes without effect (for constants the slicer needs). Unreadable bytes read 0. */
static void fx_peek(const FxFrame *F, uint64_t va, uint8_t *dst, uint64_t len) {
    for (uint64_t i = 0ULL; i < len; i++) {
        uint64_t v = 0ULL; uint8_t fk = 0U;
        (void)fxg_load(F->prog, F->c, va + i, 1U, &v, &fk);
        dst[i] = (uint8_t)v;
    }
}
static uint64_t fx_peek64(const FxFrame *F, uint64_t va) { uint8_t b[8]; fx_peek(F, va, b, 8U); uint64_t v; memcpy(&v, b, 8U); return v; }

/* ---- where a guest address is shadowed ------------------------------------------------------------ */

static FxAcct *fx_acct(FxSlicer *S, const TrjittSimFrameInfo *fi, uint32_t i);
static void fx_conc_slices(FxSlicer *S, FxFrame *F, uint64_t arr, uint64_t cnt);
static void fx_cand_impure(FxSlicer *S);

/* The shadow holding guest byte `va` and its offset there; NULL when the byte has none. `*seg`
 * is how many bytes from `va` share that answer. */
static FxShadow *fx_resolve(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t *off, uint64_t *seg) {
    *seg = 1ULL;
    if (va >= FX_MM_INPUT) {
        const TrjittSimFrameInfo *fi = F->fi;
        uint32_t lo = 0U, hi = fi->n_accts;
        while (lo < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1);
            if (fi->accts[mid].hdr_va <= va) lo = mid + 1U; else hi = mid;
        }
        if (lo > 0U) {
            const TrjittSimFrameAcct *a = &fi->accts[lo - 1U];
            uint64_t rel = va - a->hdr_va;
            if (a->is_dup) { if (rel < 8ULL) { *seg = 8ULL - rel; return NULL; } }
            else if (rel < 72ULL) {
                if (S->sym && S->sym[a->tx_index & (TRJITT_SIM_MAX_TX_ACCOUNTS - 1U)].key) {
                    if (rel < 8ULL) { *seg = 8ULL - rel; return NULL; }
                    if (rel < 40ULL) { *seg = 40ULL - rel; *off = (uint32_t)(rel - 8ULL); return &fx_acct(S, fi, lo - 1U)->key; }
                }
                *seg = 72ULL - rel;
                return NULL;
            }
            else if (rel < 80ULL) { *seg = 80ULL - rel; *off = (uint32_t)(rel - 72ULL); return &fx_acct(S, fi, lo - 1U)->lam; }
            else if (rel < 88ULL) { *seg = 88ULL - rel; return NULL; }
            else if (rel < 88ULL + a->data_cap) {
                FxAcct *fa = fx_acct(S, fi, lo - 1U);
                *seg = 88ULL + a->data_cap - rel;
                *off = (uint32_t)(rel - 88ULL);
                if (*off >= fa->data.n) return NULL;
                if (*seg > fa->data.n - *off) *seg = fa->data.n - *off;
                return &fa->data;
            } else if (rel < 96ULL + a->data_cap) { *seg = 96ULL + a->data_cap - rel; return NULL; }
        }
        if (va >= fi->ix_data_va && va < fi->ix_data_va + fi->ix_len) {
            *off = (uint32_t)(va - fi->ix_data_va);
            *seg = fi->ix_data_va + fi->ix_len - va;
            return &F->ix;
        }
        /* the account count before the first record, or the data length before the instruction data */
        if (lo == 0U && fi->n_accts) { if (va < fi->accts[0].hdr_va) *seg = fi->accts[0].hdr_va - va; }
        else if (va < fi->ix_data_va) *seg = fi->ix_data_va - va;
        return NULL;
    }
    if (va >= FX_MM_HEAP) {
        uint64_t o = va - FX_MM_HEAP;
        if (o < F->heap.n) { *off = (uint32_t)o; *seg = F->heap.n - o; return &F->heap; }
        return NULL;
    }
    if (va >= FX_MM_STACK) {
        int gap = 0;
        uint64_t phys = fxg_stack_phys(F->prog, F->c->stack_len, va, 1U, &gap);
        if (phys == UINT64_MAX || phys >= F->stack.n) return NULL;
        *off = (uint32_t)phys;
        if (!F->prog->enable_stack_frame_gaps || F->prog->stack_frame_size == 0U) *seg = F->stack.n - phys;
        else *seg = (uint64_t)F->prog->stack_frame_size - (phys % F->prog->stack_frame_size);
        return &F->stack;
    }
    *seg = (FX_MM_STACK - va < 4096ULL) ? FX_MM_STACK - va : 4096ULL;
    return NULL;
}

/* ---- accesses at computed places (keep mode) ------------------------------------------------------- */

/* Are two nodes the same expression? */
static int fx_same(const FxSlicer *S, uint32_t x, uint32_t y, uint32_t depth) {
    if (x == y) return 1;
    if (!x || !y || depth > 24U) return 0;
    const FxNode *a = &S->nodes[x], *b = &S->nodes[y];
    if (a->op != b->op || a->aux != b->aux || a->x != b->x || a->fl != b->fl || a->imm != b->imm || a->val != b->val) return 0;
    if (a->op == TRJITT_FX_LOAD) return a->a == b->a && a->b == b->b;
    if (a->op == TRJITT_FX_CALLF || a->op == TRJITT_FX_ACCEQ || a->op == TRJITT_FX_RANGE) return 0;
    if (a->op == TRJITT_FX_CALLOUT) return a->a == b->a;
    return fx_same(S, a->a, b->a, depth + 1U) && fx_same(S, a->b, b->b, depth + 1U);
}

/* From here on window `w` is where it was recorded. */
static void fx_win_pin(FxSlicer *S, uint32_t w) {
    FxWin *q = &S->win[w];
    if (q->pinned) return;
    q->pinned = 1U;
    fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, q->root), fx_c(S->nodes[q->root].val));
    if (fx_debug) fprintf(stderr, "fission: window %u of account %u is fixed at %u\n", w, q->acct, q->lo);
}

static uint32_t fx_win_rep(const FxSlicer *S, uint32_t w) { while (S->win[w].like) w = S->win[w].like - 1U; return w; }

/* Two windows reached the same byte: they move together in every run that takes the path. */
static void fx_win_tie(FxSlicer *S, uint32_t v, uint32_t w) {
    v = fx_win_rep(S, v); w = fx_win_rep(S, w);
    if (v == w || (S->win[v].pinned && S->win[w].pinned)) return;
    const FxOpnd a = fx_n(S, S->win[v].root), b = fx_n(S, S->win[w].root);
    fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, fx_bin(S, TRJITT_FX_SUB, a, b)), fx_c(a.val - b.val));
    if (v < w) S->win[w].like = v + 1U; else S->win[v].like = w + 1U;
}

/* `[off, off + len)` of account `a`'s data is accessed by `who` (1 or 2 + window). */
static void fx_touch(FxSlicer *S, uint32_t a, uint32_t off, uint32_t len, uint32_t who) {
    FxAcct *fa = &S->acct[a];
    if (fa->hot < 0 || len == 0U || off >= fa->data.src_len) return;
    if (len > fa->data.src_len - off) len = fa->data.src_len - off;
    if (fa->own_cap < fa->data.src_len) {
        uint8_t *p = (uint8_t *)realloc(fa->own, fa->data.src_len);
        if (!p) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
        memset(p + fa->own_cap, 0, fa->data.src_len - fa->own_cap);
        fa->own = p; fa->own_cap = fa->data.src_len;
    }
    for (uint32_t k = off; k < off + len; k++) {
        const uint32_t was = fa->own[k];
        if (was == who) continue;
        if (was == 0U) { fa->own[k] = (uint8_t)who; continue; }
        if (was == 1U) fx_win_pin(S, who - 2U);
        else if (who == 1U) fx_win_pin(S, was - 2U);
        else fx_win_tie(S, was - 2U, who - 2U);
        while (k + 1U < off + len && fa->own[k + 1U] == was) k++;
    }
    if (off < fa->own_lo) fa->own_lo = off;
    if (off + len > fa->own_hi) fa->own_hi = off + len;
    if (who == 1U) {
        if (off < fa->fix_lo) fa->fix_lo = off;
        if (off + len > fa->fix_hi) fa->fix_hi = off + len;
    } else {
        FxWin *q = &S->win[who - 2U];
        if (off < q->lo) q->lo = off;
        if (off + len > q->hi) q->hi = off + len;
    }
}

/* The frame's account whose data holds guest bytes `[va, va + len)`, or NULL. */
static const TrjittSimFrameAcct *fx_data_acct(const FxFrame *F, uint64_t va, uint64_t len) {
    const TrjittSimFrameInfo *fi = F->fi;
    if (va < FX_MM_INPUT) return NULL;
    uint32_t lo = 0U, hi = fi->n_accts;
    while (lo < hi) { const uint32_t mid = lo + ((hi - lo) >> 1); if (fi->accts[mid].hdr_va <= va) lo = mid + 1U; else hi = mid; }
    const TrjittSimFrameAcct *a = lo ? &fi->accts[lo - 1U] : NULL;
    return (a && !a->is_dup && va >= a->data_va && va - a->data_va <= a->entry_len && len <= a->entry_len - (va - a->data_va)) ? a : NULL;
}

/* An access at guest address `va`, which node `n` computes (but for a constant): 1 when it goes
 * through a window, 0 when the address has to be what it was. */
static int fx_win_use(FxSlicer *S, FxFrame *F, uint32_t n, uint64_t va, uint64_t len, int write) {
    if (!S->keep || n == FX_POISON || len == 0ULL) return 0;
    const TrjittSimFrameAcct *a = fx_data_acct(F, va, len);
    if (!a) return 0;
    const uint32_t ai = a->tx_index;
    (void)fx_acct(S, F->fi, (uint32_t)(a - F->fi->accts));
    if (S->acct[ai].hot < 0 || (va - a->data_va) + len > S->acct[ai].data.src_len) return 0;
    if (write && !(a->is_writable && a->owned && !a->executable)) return 0;
    for (;;) {      /* the address but for a constant */
        const FxNode *x = &S->nodes[n];
        if (x->op == TRJITT_FX_ADD && (x->fl & FX_B_IMM) && x->a) n = x->a;
        else if (x->op == TRJITT_FX_ADD && (x->fl & FX_A_IMM) && x->b) n = x->b;
        else if (x->op == TRJITT_FX_SUB && (x->fl & FX_B_IMM) && x->a) n = x->a;
        else break;
    }
    uint32_t w = 0U;
    while (w < S->n_win && !(S->win[w].acct == ai && fx_same(S, S->win[w].root, n, 0U))) w++;
    if (w == S->n_win) {
        if (w == FX_MAX_WIN) return 0;
        const uint32_t r = fx_node(S, TRJITT_FX_RANGE, 0U, fx_n(S, n), fx_c(0ULL), w, 0ULL);
        if (r == FX_POISON) return 0;
        S->nodes[r].imm = S->nodes[n].val;
        S->win[w] = (FxWin){ .acct = ai, .root = n, .range = r, .lo = UINT32_MAX };
        S->n_win++;
    }
    S->win[w].wrote |= (uint8_t)write;
    if (S->n_cand > S->cand_lo) fx_cand_impure(S);
    fx_touch(S, ai, (uint32_t)(va - a->data_va), (uint32_t)len, 2U + w);
    if (S->n_through < 2U) { S->through[S->n_through].va = va; S->through[S->n_through].len = len; S->through[S->n_through++].w = w; }
    return 1;
}

/* Guest bytes accessed at an address that is a constant of the path, unless the access goes through a window. */
static void fx_fixed_use(FxSlicer *S, FxFrame *F, uint64_t va, uint64_t len) {
    if (!S->keep || va + len <= FX_MM_INPUT || len == 0ULL) return;
    for (uint32_t k = 0U; k < S->n_through; k++) if (va >= S->through[k].va && va + len <= S->through[k].va + S->through[k].len) return;
    const TrjittSimFrameInfo *fi = F->fi;
    uint32_t lo = 0U, hi = fi->n_accts;
    while (lo < hi) { const uint32_t mid = lo + ((hi - lo) >> 1); if (fi->accts[mid].hdr_va <= va) lo = mid + 1U; else hi = mid; }
    for (uint32_t i = lo ? lo - 1U : 0U; i < fi->n_accts && fi->accts[i].hdr_va < va + len; i++) {
        const TrjittSimFrameAcct *a = &fi->accts[i];
        if (a->is_dup) continue;
        const uint64_t from = (va > a->data_va) ? va : a->data_va, to = (va + len < a->data_va + a->entry_len) ? va + len : a->data_va + a->entry_len;
        if (from >= to) continue;
        (void)fx_acct(S, fi, i);
        fx_touch(S, a->tx_index, (uint32_t)(from - a->data_va), (uint32_t)(to - from), 1U);
    }
}

/* The run is over: say how far each window may move, and that windows stay apart from each other
 * where one of them is written. */
static void fx_win_finish(FxSlicer *S) {
    for (uint32_t w = 0U; w < S->n_win && !S->bail; w++) {
        FxWin *q = &S->win[w];
        const FxAcct *fa = &S->acct[q->acct];
        if (q->lo >= q->hi) { q->lo = q->hi = 0U; S->nodes[q->range].val = FX_RANGE_VAL(0U, 0U); fx_win_pin(S, w); continue; }
        uint32_t from = 0U, to = fa->data.src_len;
        for (uint32_t k = q->lo; k < q->hi && !q->pinned; k++) if (fa->own[k] == 1U) fx_win_pin(S, w);
        if (fa->fix_lo < fa->fix_hi) {
            if (fa->fix_hi <= q->lo) from = fa->fix_hi;
            else if (fa->fix_lo >= q->hi) to = fa->fix_lo;
            else {
                uint32_t k = q->lo;
                while (k > fa->own_lo && fa->own[k - 1U] != 1U) k--;
                from = (k > fa->own_lo) ? k : 0U;
                k = q->hi;
                while (k < fa->own_hi && fa->own[k] != 1U) k++;
                if (k < fa->own_hi) to = k;
            }
        }
        if (q->pinned) { from = q->lo; to = q->hi; }
        S->nodes[q->range].val = FX_RANGE_VAL(from - q->lo, (to - q->hi) - (from - q->lo));
        if (fx_debug) fprintf(stderr, "fission: window %u: account %u, bytes %u to %u, may lie in %u to %u%s%s\n", w, q->acct, q->lo, q->hi, from, to,
                              q->wrote ? ", written" : "", q->pinned ? ", fixed" : "");
        for (uint32_t v = 0U; v < w && !S->bail; v++) {
            const FxWin *p = &S->win[v];
            if (p->acct != q->acct || !(p->wrote | q->wrote) || (p->pinned && q->pinned) || fx_win_rep(S, v) == fx_win_rep(S, w) || p->lo >= p->hi) continue;
            /* (q + Dq) - (p + Dp) - (length of p) is not in the last `length of p + length of q` below zero */
            const FxOpnd a = fx_n(S, q->root), b = fx_n(S, p->root);
            const uint64_t lp = p->hi - p->lo, lq = q->hi - q->lo;
            const uint64_t k = ((uint64_t)q->lo - a.val) - ((uint64_t)p->lo - b.val) - lp;
            const FxOpnd d = fx_n(S, fx_bin(S, TRJITT_FX_ADD, fx_n(S, fx_bin(S, TRJITT_FX_SUB, a, b)), fx_c(k)));
            const uint32_t apart = fx_bin(S, TRJITT_FX_LEU, d, fx_c(0ULL - lp - lq));
            if (S->nodes[apart].val == 0ULL) { fx_win_pin(S, v); fx_win_pin(S, w); continue; }     /* their extents interlock */
            fx_guard(S, apart, 1U);
        }
    }
}

static int fx_any(FxSlicer *S, FxFrame *F, uint64_t va, uint64_t len) {
    while (len > 0ULL) {
        uint32_t off = 0U; uint64_t seg = 1ULL;
        FxShadow *sh = fx_resolve(S, F, va, &off, &seg);
        if (seg > len) seg = len;
        if (sh && sh_any(sh, off, (uint32_t)seg)) return 1;
        va += seg; len -= seg;
    }
    return 0;
}

static void fx_get_entries(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t *e, uint64_t len) {
    uint64_t done = 0ULL;
    fx_fixed_use(S, F, va, len);
    while (done < len) {
        uint32_t off = 0U; uint64_t seg = 1ULL;
        FxShadow *sh = fx_resolve(S, F, va + done, &off, &seg);
        if (seg > len - done) seg = len - done;
        if (sh && sh_any(sh, off, (uint32_t)seg)) { for (uint64_t i = 0ULL; i < seg; i++) e[done + i] = sh_get(sh, off + (uint32_t)i); }
        else memset(e + done, 0, (size_t)seg * 4U);
        done += seg;
    }
}

static void fx_note_write(FxFrame *F, uint64_t va, uint64_t len) {
    if (va >= FX_MM_INPUT || len == 0ULL) return;
    if (va >= FX_MM_HEAP) {
        uint64_t hi = va - FX_MM_HEAP + len;
        if (hi > F->heap_hi) F->heap_hi = (hi > FX_HEAP_BYTES) ? FX_HEAP_BYTES : (uint32_t)hi;
    } else if (va >= FX_MM_STACK) {
        int gap = 0;
        uint64_t phys = fxg_stack_phys(F->prog, F->c->stack_len, va, 1U, &gap);
        uint64_t hi = (phys == UINT64_MAX) ? FX_STACK_BYTES : phys + len;
        if (hi > F->stack_hi) F->stack_hi = (hi > FX_STACK_BYTES) ? FX_STACK_BYTES : (uint32_t)hi;
    }
}

/* Set the shadow of `[va, va + len)`: `e == NULL` clears it. */
static void fx_put_entries(FxSlicer *S, FxFrame *F, uint64_t va, const uint32_t *e, uint64_t len) {
    uint64_t done = 0ULL;
    fx_note_write(F, va, len);
    fx_fixed_use(S, F, va, len);
    while (done < len) {
        uint32_t off = 0U; uint64_t seg = 1ULL;
        FxShadow *sh = fx_resolve(S, F, va + done, &off, &seg);
        if (seg > len - done) seg = len - done;
        if (sh && sh->fixed) {
            for (uint64_t i = 0ULL; i < seg; i++) if ((e ? e[done + i] : 0U) != sh_get(sh, off + (uint32_t)i)) { fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE); break; }
        } else if (sh) {
            if (e) { for (uint64_t i = 0ULL; i < seg; i++) sh_put(sh, off + (uint32_t)i, e[done + i]); }
            else if (sh_any(sh, off, (uint32_t)seg)) { for (uint64_t i = 0ULL; i < seg; i++) sh_put(sh, off + (uint32_t)i, 0U); }
        } else if (e) {
            for (uint64_t i = 0ULL; i < seg; i++) if (e[done + i]) { fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE); break; }
        }
        done += seg;
    }
}

/* Fix `[va, va + len)` to the values it has: one guard per run of shadowed bytes. The shadows
 * stay: a byte of a shared account is still that byte, and a later store of it elsewhere must not
 * read as a store of a constant. */
static void fx_conc_range(FxSlicer *S, FxFrame *F, uint64_t va, uint64_t len) {
    if (len == 0ULL || len > 262144ULL || !fx_any(S, F, va, len)) return;
    for (uint64_t i = 0ULL; i < len; i += 8ULL) {
        uint32_t w = (len - i >= 8ULL) ? 8U : (uint32_t)(len - i);
        uint32_t e[8];
        fx_get_entries(S, F, va + i, e, w);
        uint32_t any = 0U;
        for (uint32_t k = 0U; k < w; k++) any |= e[k];
        if (!any) continue;
        uint8_t b[8] = { 0 };
        fx_peek(F, va + i, b, w);
        uint64_t v; memcpy(&v, b, 8U);
        uint32_t n = fx_entries_node(S, e, w, v);
        if (n) fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, n), fx_c(v));
    }
}

/* `sol_log_` stops a program at bytes that are not UTF-8. ASCII stays ASCII by a guard on the high
 * bits of each word; a message with other characters is fixed. */
static void fx_text(FxSlicer *S, FxFrame *F, uint64_t va, uint64_t len) {
    if (len == 0ULL || len > 262144ULL || !fx_any(S, F, va, len)) return;
    const uint64_t high = 0x8080808080808080ULL;
    for (int pass = 0; pass < 2; pass++) for (uint64_t i = 0ULL; i < len; i += 8ULL) {
        const uint32_t w = (len - i >= 8ULL) ? 8U : (uint32_t)(len - i);
        uint8_t b[8] = { 0 };
        uint32_t e[8], n;
        uint64_t v;
        fx_peek(F, va + i, b, w);
        memcpy(&v, b, 8U);
        if (!pass) { if (v & high) { fx_conc_range(S, F, va, len); return; } continue; }
        fx_get_entries(S, F, va + i, e, w);
        if (!(n = fx_entries_node(S, e, w, v))) continue;
        fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, fx_bin(S, TRJITT_FX_AND, fx_n(S, n), fx_c(high))), fx_c(0ULL));
    }
}

static inline void fx_conc_reg(FxSlicer *S, FxFrame *F, const uint64_t *r, uint32_t reg) {
    if (!F->rs[reg]) return;
    fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, F->rs[reg]), fx_c(r[reg]));
    F->rs[reg] = 0U;
}

/* ---- accounts ----------------------------------------------------------------------------------------- */

static FxAcct *fx_acct(FxSlicer *S, const TrjittSimFrameInfo *fi, uint32_t i) {
    const TrjittSimFrameAcct *a = &fi->accts[i];
    if (a->is_dup) a = &fi->accts[a->dup_of];
    FxAcct *fa = &S->acct[a->tx_index & (TRJITT_SIM_MAX_TX_ACCOUNTS - 1U)];
    const uint32_t want = (uint32_t)a->data_cap;
    if (fa->epoch != S->epoch) {
        fa->epoch = S->epoch;
        if (fa->own_lo < fa->own_hi) memset(fa->own + fa->own_lo, 0, fa->own_hi - fa->own_lo);
        fa->own_lo = fa->fix_lo = UINT32_MAX; fa->own_hi = fa->fix_hi = 0U;
        sh_reset(&fa->data);
        sh_reset(&fa->lam);
        sh_reset(&fa->key);
        const uint32_t ti = a->tx_index & (TRJITT_SIM_MAX_TX_ACCOUNTS - 1U);
        const FxSymAcct *sy = S->sym ? &S->sym[ti] : NULL;
        fa->hot = fx_hot_lookup(S, a->hdr + 8U);
        fa->sym = 0U;
        if (sh_reserve(&fa->data, want) != 0 || sh_reserve(&fa->lam, 8U) != 0 || sh_reserve(&fa->key, 32U) != 0) {
            fx_bail(S, TRJITT_FISSION_BAIL_TAPE);
            return fa;
        }
        fa->key.fixed = 1U;
        if (sy && sy->key) { fa->key.src = ti + 1U; fa->key.src_base = FX_KEY_OFF; fa->key.src_len = 32U; fa->sym = 1U; }
        if (sy && fa->hot < 0) {
            if (sy->lam) { fa->lam.src = ti + 1U; fa->lam.src_base = FX_LAM_OFF; fa->lam.src_len = 8U; fa->sym = 1U; }
            if (sy->dmask) {
                if (sy->dlen != a->entry_len) fx_bail(S, TRJITT_FISSION_BAIL_TAPE);
                else for (uint32_t j = 0U; j < sy->dlen; j++) if (sy->dmask[j]) sh_put(&fa->data, j, SH_SRC(ti, j));
                fa->sym = 1U;
            }
        }
        if (fa->hot >= 0) {
            fa->data.src = ti + 1U; fa->data.src_base = 0U; fa->data.src_len = (uint32_t)a->entry_len;
            fa->lam.src  = ti + 1U; fa->lam.src_base = FX_LAM_OFF; fa->lam.src_len = 8U;
        }
        if (fa->hot >= 0 || (sy && sy->lam)) {
            /* the fee was taken from the payer before the first instruction */
            if (a->tx_index == 0U && fi->fee_lamports > 0ULL && !S->fee_done) {
                S->fee_done = 1U;
                uint64_t now; memcpy(&now, a->hdr + 72U, 8U);
                uint32_t l = fx_load_node(S, 0U, FX_LOAD_LAMPORTS, 8U, now + fi->fee_lamports);
                fx_guard_cmp(S, TRJITT_FX_LEU, fx_c(fi->fee_lamports), fx_n(S, l));
                uint32_t n = fx_bin(S, TRJITT_FX_SUB, fx_n(S, l), fx_c(fi->fee_lamports));
                for (uint32_t k = 0U; k < 8U; k++) sh_put(&fa->lam, k, SH_NODE(n, k));
            }
        }
    } else if (want > fa->data.n) {
        if (sh_reserve(&fa->data, want) != 0) fx_bail(S, TRJITT_FISSION_BAIL_TAPE);
    }
    return fa;
}

static void fx_lam_now(FxSlicer *S, const TrjittSimFrameInfo *fi, uint32_t i, FxLam *out) {
    FxAcct *fa = fx_acct(S, fi, i);
    for (uint32_t k = 0U; k < 8U; k++) out->e[k] = sh_get(&fa->lam, k);
    memcpy(&out->val, fi->accts[i].hdr + 72U, 8U);
}
static inline int fx_lam_same(const FxLam *a, const FxLam *b) { return a->val == b->val && memcmp(a->e, b->e, sizeof(a->e)) == 0; }
static FxOpnd fx_lam_opnd(FxSlicer *S, const FxLam *l) {
    uint32_t n = fx_entries_node(S, l->e, 8U, l->val);
    FxOpnd o = { n, l->val };
    return o;
}

/* What the engine checks of a frame's lamports before a CPI and at a successful exit
 * (`sim_verify_frame_changes`), for the accounts whose lamports are not a plain number. */
static void fx_lam_verify(FxSlicer *S, FxFrame *F) {
    const TrjittSimFrameInfo *fi = F->fi;
    FxOpnd a[TRJITT_SIM_MAX_IX_ACCOUNTS], b[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint32_t n = 0U, tainted = 0U;
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        if (fi->accts[i].is_dup) continue;
        FxLam cur;
        fx_lam_now(S, fi, i, &cur);
        if (fx_lam_same(&cur, &F->snap[i])) continue;
        FxOpnd oc = fx_lam_opnd(S, &cur), os = fx_lam_opnd(S, &F->snap[i]);
        if (!oc.node && !os.node) { a[n] = oc; b[n] = os; n++; continue; }
        tainted = 1U;
        if (!fi->accts[i].is_writable || fi->accts[i].executable) { fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE); return; }
        if (!fi->accts[i].owned) fx_guard_cmp(S, TRJITT_FX_LEU, os, oc);
        a[n] = oc; b[n] = os; n++;
    }
    if (!tainted) return;
    if (S->n_sums >= FX_MAX_SUMS || S->n_sum_pool + 2U * n > FX_SUM_POOL) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
    FxSumEq *se = &S->sums[S->n_sums];
    se->n_a = n; se->n_b = n;
    se->a = &S->sum_pool[S->n_sum_pool]; S->n_sum_pool += n;
    se->b = &S->sum_pool[S->n_sum_pool]; S->n_sum_pool += n;
    __uint128_t sa = 0, sb = 0;
    for (uint32_t i = 0U; i < n; i++) { se->a[i] = a[i]; se->b[i] = b[i]; sa += a[i].val; sb += b[i].val; }
    uint32_t node = fx_node(S, TRJITT_FX_ACCEQ, 0U, fx_c(0), fx_c(0), S->n_sums, sa == sb);
    S->n_sums++;
    fx_guard(S, node, sa == sb);
}

/* A callee returned: what it did to an account's lamports is not this frame's own change. */
static void fx_lam_after_child(FxSlicer *S, FxFrame *F) {
    const TrjittSimFrameInfo *fi = F->fi;
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        if (fi->accts[i].is_dup) continue;
        FxLam post;
        fx_lam_now(S, fi, i, &post);
        if (fx_lam_same(&post, &F->pre[i])) continue;
        if (fx_lam_same(&F->snap[i], &F->pre[i])) { F->snap[i] = post; continue; }
        FxOpnd os = fx_lam_opnd(S, &F->snap[i]), op = fx_lam_opnd(S, &post), oe = fx_lam_opnd(S, &F->pre[i]);
        const uint64_t v = os.val + (op.val - oe.val);
        memset(F->snap[i].e, 0, sizeof(F->snap[i].e));
        F->snap[i].val = v;
        if (os.node || op.node || oe.node) {
            uint32_t d = (op.node || oe.node) ? fx_bin(S, TRJITT_FX_SUB, op, oe) : 0U;
            uint32_t s = fx_bin(S, TRJITT_FX_ADD, os, d ? fx_n(S, d) : fx_c(op.val - oe.val));
            for (uint32_t k = 0U; k < 8U; k++) F->snap[i].e[k] = SH_NODE(s, k);
        }
    }
}

/* ---- addresses and program-address derivations --------------------------------------------------------- */

static void fx_key_of(FxSlicer *S, const TrjittSimFrameInfo *fi, uint32_t i, FxKey *k) {
    const TrjittSimFrameAcct *a = &fi->accts[i];
    if (a->is_dup) a = &fi->accts[a->dup_of];
    const FxAcct *fa = fx_acct(S, fi, i);
    memcpy(k->b, a->hdr + 8U, 32U);
    if (fa->key.src) for (uint32_t j = 0U; j < 32U; j++) k->e[j] = SH_SRC(fa->key.src - 1U, FX_KEY_OFF + j);
    else memset(k->e, 0, sizeof(k->e));
}

static void fx_key_read(FxSlicer *S, FxFrame *F, uint64_t va, FxKey *k) {
    fx_peek(F, va, k->b, 32U);
    fx_get_entries(S, F, va, k->e, 32U);
}

static inline int fx_key_sym(const FxSlicer *S, uint32_t a) { return S->sym != NULL && S->sym[a].key; }

/* The account of the transaction whose address `k` is, whatever the parameters are; or -1. */
static int fx_key_acct(const FxSlicer *S, const FxKey *k) {
    if (k->e[0]) {
        if (!SH_IS_SRC(k->e[0]) || SH_SRC_OFF(k->e[0]) != FX_KEY_OFF) return -1;
        for (uint32_t j = 1U; j < 32U; j++) if (k->e[j] != k->e[0] + j) return -1;
        return (int)SH_SRC_HOT(k->e[0]);
    }
    for (uint32_t j = 1U; j < 32U; j++) if (k->e[j]) return -1;
    for (uint32_t a = 0U; a < S->tx->static_accounts_len; a++) {
        if (!fx_key_sym(S, a) && memcmp(S->tx->static_accounts[a], k->b, 32U) == 0) return (int)a;
    }
    return -1;
}

/* Whether two addresses are equal on this run, with guards that keep the answer. The addresses of
 * a transaction's accounts differ from each other in every member of a family. */
static int fx_key_same(FxSlicer *S, const FxKey *a, const FxKey *b) {
    const int eq = memcmp(a->b, b->b, 32U) == 0;
    uint32_t any = 0U, ident = 1U;
    for (uint32_t j = 0U; j < 32U; j++) {
        any |= a->e[j] | b->e[j];
        ident &= (a->e[j] == b->e[j]) && (a->e[j] != 0U || a->b[j] == b->b[j]);
    }
    if (!any || ident) return eq;
    const int x = fx_key_acct(S, a), y = fx_key_acct(S, b);
    if (x >= 0 && y >= 0 && x != y) return eq;
    uint32_t all = 0U;
    for (uint32_t w = 0U; w < 4U; w++) {
        uint64_t va, vb;
        memcpy(&va, a->b + 8U * w, 8U); memcpy(&vb, b->b + 8U * w, 8U);
        FxOpnd oa = { fx_entries_node(S, a->e + 8U * w, 8U, va), va }, ob = { fx_entries_node(S, b->e + 8U * w, 8U, vb), vb };
        if (!oa.node && !ob.node) { if (va != vb) return 0; continue; }     /* never equal */
        if (eq) { fx_guard_cmp(S, TRJITT_FX_EQ, oa, ob); continue; }
        const uint32_t n = fx_bin(S, TRJITT_FX_EQ, oa, ob);
        all = all ? fx_bin(S, TRJITT_FX_AND, fx_n(S, all), fx_n(S, n)) : n;
    }
    if (!eq && all) fx_guard(S, all, 0U);
    return eq;
}

/* The frame's account with address `k`, found as the engine finds it: its unique index, or -1. */
static int fx_key_find(FxSlicer *S, const TrjittSimFrameInfo *fi, const FxKey *k) {
    FxKey c;
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        const TrjittSimFrameAcct *a = fi->accts[i].is_dup ? &fi->accts[fi->accts[i].dup_of] : &fi->accts[i];
        if (memcmp(a->hdr + 8U, k->b, 32U) != 0) continue;
        fx_key_of(S, fi, i, &c);
        (void)fx_key_same(S, &c, k);        /* equal here means different from the others */
        return (int)(fi->accts[i].is_dup ? fi->accts[i].dup_of : i);
    }
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        if (fi->accts[i].is_dup) continue;
        fx_key_of(S, fi, i, &c);
        (void)fx_key_same(S, &c, k);
    }
    return -1;
}

/* A shadow entry that is a parameter as it stands: not a computed value, not a shared byte. */
static inline int fx_is_param(const FxSlicer *S, uint32_t e) {
    if (!SH_IS_SRC(e)) return 0;
    const uint32_t a = SH_SRC_HOT(e), off = SH_SRC_OFF(e);
    return a >= FX_CLOCK_ACCT || S->acct[a].hot < 0 || (off >= FX_KEY_OFF && off < FX_KEY_OFF + 32U);
}

/* `len` bytes at `va` as query bytes: a parameter stays one, any other shadowed byte is fixed. */
static void fx_pda_bytes(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t len, uint32_t *e, uint8_t *lit) {
    fx_peek(F, va, lit, len);
    fx_get_entries(S, F, va, e, len);
    for (uint32_t k = 0U; k < len; k++) {
        if (e[k] == 0U || fx_is_param(S, e[k])) continue;
        fx_conc_range(S, F, va, len);
        memset(e, 0, (size_t)len * 4U);
        return;
    }
}

/* A derivation of a kept path, on whatever its seeds hold: the seeds `(ptr, len)[0 .. cnt)` at `arr` and the program
 * at `pid` (NULL: `self`). 1 when a value enters it. Where the seeds are laid is a constant of the path; what they
 * hold is, too, when they are too long for a call of the tape. */
static int fx_derive_gather(FxSlicer *S, FxFrame *F, uint64_t arr, uint64_t cnt, uint8_t kind, uint64_t pid, const uint8_t *self) {
    FxDerive *q = &S->derive;
    uint32_t n = 0U, any = 0U;
    fx_conc_range(S, F, arr, cnt * 16ULL);
    for (uint64_t i = 0ULL; i < cnt; i++) {
        const uint64_t p = fx_peek64(F, arr + i * 16ULL), l = fx_peek64(F, arr + i * 16ULL + 8ULL);
        if (l > 32ULL || n + l + 32ULL > FX_CALL_MAX_IN * 8U) { fx_conc_slices(S, F, arr, cnt); if (!self) fx_conc_range(S, F, pid, 32ULL); return 0; }
        fx_peek(F, p, q->b + n, l);
        fx_get_entries(S, F, p, q->e + n, l);
        n += (uint32_t)l;
    }
    if (self) { memcpy(q->b + n, self, 32U); memset(q->e + n, 0, 128U); }
    else { fx_peek(F, pid, q->b + n, 32U); fx_get_entries(S, F, pid, q->e + n, 32U); }
    q->kind = kind; q->n = n;
    for (uint32_t k = 0U; k < n + 32U; k++) any |= q->e[k];
    return any != 0U;
}
/* That derivation as a call of the tape, with its answer on this run. `out` is the address as the path knows it; the
 * node of the bump, or 0 after `fx_bail`. */
static uint32_t fx_derive_record(FxSlicer *S, const uint8_t addr[32], uint8_t bump, FxKey *out) {
    const FxDerive *q = &S->derive;
    if (S->n_calls >= FX_MAX_CALLS) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return 0U; }
    const uint32_t ki = S->n_calls++, len = q->n + 32U;
    FxCall *k = &S->calls[ki];
    memset(k, 0, sizeof(*k));
    k->derive = q->kind; k->seed_len = q->n;
    k->r0 = (q->kind == FX_PDA_FIND) ? bump : 0ULL;
    k->steps = (uint32_t)((q->kind == FX_PDA_FIND) ? FX_PDA_UNITS * (256ULL - bump) : FX_PDA_UNITS);
    for (uint32_t at = 0U; at < len; at += 8U) {
        const uint32_t w = (len - at < 8U) ? len - at : 8U;
        FxCallCell *c = &k->in[k->n_in++];
        c->va = at; c->width = 8U;
        memcpy(&c->v.val, q->b + at, w);
        c->v.node = fx_entries_node(S, q->e + at, w, c->v.val);
    }
    k->n_out = 4U;
    const uint32_t callf = fx_node(S, TRJITT_FX_CALLF, 0U, fx_c(0), fx_c(0), ki, k->r0);
    memcpy(out->b, addr, 32U);
    for (uint32_t j = 0U; j < 4U; j++) {
        k->out[j].va = 8U * j; k->out[j].width = 8U;
        memcpy(&k->out[j].v.val, addr + 8U * j, 8U);
        const uint32_t on = fx_node(S, TRJITT_FX_CALLOUT, (uint8_t)j, fx_n(S, callf), fx_c(0), ki, k->out[j].v.val);
        k->out[j].v.node = on;
        for (uint32_t b = 0U; b < 8U; b++) out->e[8U * j + b] = SH_NODE(on, b);
    }
    (void)fx_node(S, TRJITT_FX_CALLOUT, 0xFFU, fx_n(S, callf), fx_c(0), ki, k->steps);
    return S->bail ? 0U : callf;
}

/* The derivation over the slices `(ptr, len)[0 .. cnt)` at `arr`, for a batch. 1 when a parameter enters it, 0
 * when it is a constant of the path. */
static int fx_pda_gather(FxSlicer *S, FxFrame *F, uint64_t arr, uint64_t cnt, uint8_t kind, FxPda *q) {
    if (cnt > 16ULL) return 0;
    fx_conc_range(S, F, arr, cnt * 16ULL);
    uint32_t n = 0U, any = 0U;
    for (uint64_t i = 0ULL; i < cnt; i++) {
        const uint64_t p = fx_peek64(F, arr + i * 16ULL), l = fx_peek64(F, arr + i * 16ULL + 8ULL);
        if (l > 32ULL || n + l > FX_PDA_BYTES) { fx_conc_slices(S, F, arr, cnt); return 0; }
        fx_pda_bytes(S, F, p, (uint32_t)l, q->e + n, q->lit + n);
        n += (uint32_t)l;
    }
    q->kind = kind; q->n = n; q->expect = 0U; q->bump = 0U; q->pad = 0U;
    for (uint32_t k = 0U; k < n; k++) { any |= q->e[k]; if (q->e[k]) q->lit[k] = 0U; }
    return any != 0U;
}

/* Record the query `q` (its program at `e`/`lit`[n..]) with its answer on this run, address `addr`
 * and `bump`. `out` is the address as the path knows it. Returns the query's index, or -1. */
static int fx_pda_record(FxSlicer *S, FxPda *q, const uint8_t addr[32], uint8_t bump, FxKey *out) {
    const uint32_t len = q->n + 32U;
    q->bump = bump;
    memcpy(out->b, addr, 32U);
    memset(out->e, 0, sizeof(out->e));
    int known = 0;
    for (uint32_t a = 0U; a < S->tx->static_accounts_len && !known; a++) {
        if (memcmp(S->tx->static_accounts[a], addr, 32U) != 0) continue;
        known = 1;
        if (fx_key_sym(S, a)) for (uint32_t k = 0U; k < 32U; k++) out->e[k] = SH_SRC(a, FX_KEY_OFF + k);
    }
    int at = -1;
    if (q->kind == FX_PDA_CREATE && q->n > 0U) {
        /* the seeds of an earlier search with the bump it found: the same address */
        for (uint32_t j = 0U; j < S->n_pda && at < 0; j++) {
            const FxPda *p = &S->pda[j];
            if (p->kind == FX_PDA_FIND && p->n + 1U == q->n && q->e[p->n] == SH_SRC(FX_PDA_ACCT, j * 64U + 32U) &&
                memcmp(p->e, q->e, (size_t)p->n * 4U) == 0 && memcmp(p->lit, q->lit, p->n) == 0 &&
                memcmp(p->e + p->n, q->e + q->n, 128U) == 0 && memcmp(p->lit + p->n, q->lit + q->n, 32U) == 0) at = (int)j;
        }
    }
    for (uint32_t j = 0U; j < S->n_pda && at < 0; j++) {
        const FxPda *p = &S->pda[j];
        if (p->kind == q->kind && p->n == q->n && memcmp(p->e, q->e, (size_t)len * 4U) == 0 && memcmp(p->lit, q->lit, len) == 0) at = (int)j;
    }
    if (at < 0) {
        if (S->n_pda == FX_MAX_PDA) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return -1; }
        at = (int)S->n_pda++;
        FxPda *p = &S->pda[at];
        memcpy(p, q, sizeof(*p));
        p->expect = (uint8_t)known;
        for (uint32_t k = 0U; k < 32U; k++) { p->xe[k] = known ? out->e[k] : 0U; p->xlit[k] = (known && !out->e[k]) ? addr[k] : 0U; }
        S->pda_uses[at] = 0U;
    }
    if (!known) for (uint32_t k = 0U; k < 32U; k++) out->e[k] = SH_SRC(FX_PDA_ACCT, (uint32_t)at * 64U + k);
    return at;
}

/* ---- calls recorded as one operation ----------------------------------------------------------------- */

static inline int fx_cand_ok(const TrjittSimdProgram *p) {
    return p->frame_bump != 0ULL && p->stack_frame_size != 0U;
}

static inline void fx_cand_drop(FxSlicer *S, FxCand *c) { if (!c->impure) { c->impure = 1U; S->n_live--; } }
static void fx_cand_impure(FxSlicer *S) { for (uint32_t i = S->cand_lo; i < S->n_cand; i++) fx_cand_drop(S, &S->cand[i]); }
/* A callee that has run this long will not be summarized: stop tracking it. */
static inline int fx_cand_spent(FxSlicer *S, FxCand *c) {
    if (c->impure) return 1;
    if (S->insns - c->steps0 > FX_CALL_STEPS) { fx_cand_drop(S, c); return 1; }
    return 0;
}

static void fx_cand_load(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t w, uint64_t val) {
    if (va >= FX_MM_HEAP) { fx_cand_impure(S); return; }
    if (va < FX_MM_STACK) return;                               /* read-only data */
    int gap = 0;
    uint64_t phys = fxg_stack_phys(F->prog, F->c->stack_len, va, w, &gap);
    if (phys == UINT64_MAX) { fx_cand_impure(S); return; }
    for (uint32_t ci = S->cand_lo; ci < S->n_cand; ci++) {
        FxCand *c = &S->cand[ci];
        if (fx_cand_spent(S, c)) continue;
        uint32_t fresh = 0U;
        for (uint32_t k = 0U; k < w; k++) fresh += (F->stamp[phys + k] >= c->seq0);
        if (fresh == w) continue;                               /* its own store */
        if (va >= c->own_va_lo || fresh != 0U) { fx_cand_drop(S, c); continue; }
        uint32_t j = 0U;
        for (; j < c->n_in; j++) {
            if (c->in[j].va == va && c->in[j].width == w) break;
            if (va < c->in[j].va + c->in[j].width && c->in[j].va < va + w) { fx_cand_drop(S, c); break; }
        }
        if (c->impure || j < c->n_in) continue;
        if (c->n_in == FX_CAND_MAX_IN) { fx_cand_drop(S, c); continue; }
        c->in[j].va = va; c->in[j].width = w; c->in[j].val = val;
        memset(c->in[j].e, 0, sizeof(c->in[j].e));
        for (uint32_t k = 0U; k < w; k++) c->in[j].e[k] = sh_get(&F->stack, (uint32_t)phys + k);
        c->n_in++;
    }
}

static void fx_cand_store(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t w) {
    if (va >= FX_MM_HEAP || va < FX_MM_STACK) { fx_cand_impure(S); return; }
    int gap = 0;
    uint64_t phys = fxg_stack_phys(F->prog, F->c->stack_len, va, w, &gap);
    if (phys == UINT64_MAX) { fx_cand_impure(S); return; }
    if (++S->seq == 0U) { fx_cand_impure(S); S->seq = 1U; }
    for (uint32_t k = 0U; k < w; k++) F->stamp[phys + k] = S->seq;
    for (uint32_t ci = S->cand_lo; ci < S->n_cand; ci++) {
        FxCand *c = &S->cand[ci];
        if (fx_cand_spent(S, c)) continue;
        if (va >= c->own_va_lo) {
            if (va + w > c->own_va_hi) c->own_va_hi = va + w;
            if (c->n_own < FX_CAND_OWN) { c->own[c->n_own].phys = (uint32_t)phys; c->own[c->n_own].width = w; c->n_own++; }
            else c->n_own = UINT32_MAX;
            continue;
        }
        uint32_t j = 0U;
        for (; j < c->n_out; j++) {
            if (c->out[j].va == va && c->out[j].width == w) break;
            if (va < c->out[j].va + c->out[j].width && c->out[j].va < va + w) { fx_cand_drop(S, c); break; }
        }
        if (c->impure || j < c->n_out) continue;
        if (c->n_out == FX_CAND_MAX_OUT) { fx_cand_drop(S, c); continue; }
        c->out[j].va = va; c->out[j].width = w;
        c->n_out++;
    }
}

/* The registers r1 .. r5 that the function at `entry` may read before it writes them: a mask. A guess that costs nothing when it is
 * wrong: a value that is not known and is used after all ends the recording. */
static uint32_t fx_reads(FxSlicer *S, const TrjittSimdProgram *p, uint64_t entry, uint32_t deep) {
    enum { PCS = 1024 };
    if (deep > 3U || entry >= p->num_slots) return 31U;
    FxReads *m = &S->reads[(entry * 0x9E3779B1ULL ^ (uint64_t)(uintptr_t)p >> 6) % FX_READS];
    if (m->prog == p && m->entry == entry) return m->mask;
    uint32_t pc[PCS], n = 0U, todo = 0U, mask = 0U;
    uint8_t wrote[PCS];                         /* on every way here */
    pc[n] = (uint32_t)entry; wrote[n++] = 0U;
    uint8_t open[PCS] = { 1U };
    while (todo < n && mask != 31U) {
        if (!open[todo]) { todo++; continue; }
        open[todo] = 0U;
        const uint32_t at = pc[todo];
        const TrjittSimdInsn *q = &p->insns[at];
        uint32_t w = wrote[todo], rd = 0U, wr = 0U, to[2] = { at + 1U, UINT32_MAX };
        #define R(x) ((x) >= 1U && (x) <= 5U ? 1U << ((x) - 1U) : 0U)
        switch ((TrjittSimdKind)q->kind) {
            case SIMD_OP_ALU64_IMM: case SIMD_OP_ALU32_IMM: if (q->subop != SIMD_ALU_MOV) rd = R(q->dst); wr = R(q->dst); break;
            case SIMD_OP_ALU64_REG: case SIMD_OP_ALU32_REG: rd = R(q->src) | (q->subop != SIMD_ALU_MOV ? R(q->dst) : 0U); wr = R(q->dst); break;
            case SIMD_OP_ENDIAN: rd = wr = R(q->dst); break;
            case SIMD_OP_LDDW: wr = R(q->dst); to[0] = at + 2U; break;
            case SIMD_OP_LDX: rd = R(q->src); wr = R(q->dst); break;
            case SIMD_OP_STX: rd = R(q->src) | R(q->dst); break;
            case SIMD_OP_ST_IMM: rd = R(q->dst); break;
            case SIMD_OP_JA: to[0] = (uint32_t)((int64_t)at + 1 + q->off); break;
            case SIMD_OP_JCC64_IMM: case SIMD_OP_JCC32_IMM: rd = R(q->dst); to[1] = (uint32_t)((int64_t)at + 1 + q->off); break;
            case SIMD_OP_JCC64_REG: case SIMD_OP_JCC32_REG: rd = R(q->dst) | R(q->src); to[1] = (uint32_t)((int64_t)at + 1 + q->off); break;
            case SIMD_OP_CALL_IMM: rd = fx_reads(S, p, q->hash, deep + 1U); break;
            case SIMD_OP_EXIT: to[0] = UINT32_MAX; break;
            default: rd = 31U; break;
        }
        #undef R
        mask |= rd & ~w;
        w |= wr;
        for (uint32_t k = 0U; k < 2U; k++) {
            if (to[k] == UINT32_MAX || to[k] >= p->num_slots) continue;
            uint32_t j = 0U;
            while (j < n && pc[j] != to[k]) j++;
            if (j == n) {
                if (n == PCS) { mask = 31U; break; }
                pc[n] = to[k]; wrote[n] = (uint8_t)w; open[n++] = 1U;
            } else if ((wrote[j] & w) != wrote[j]) { wrote[j] &= (uint8_t)w; open[j] = 1U; if (j < todo) todo = j; }
        }
    }
    *m = (FxReads){ p, entry, mask };
    return mask;
}

static int fx_avoided(const FxSlicer *S, const uint8_t *sha, uint64_t entry) {
    for (uint32_t i = 0U; sha && i < S->n_avoid && i < FX_AVOID; i++) if (S->avoid[i].entry_pc == entry && memcmp(S->avoid[i].elf_sha256, sha, 32U) == 0) return 1;
    return 0;
}
int fx_slicer_avoid(FxSlicer *S, const uint8_t elf_sha256[32], uint64_t entry_pc) {
    if (fx_avoided(S, elf_sha256, entry_pc)) return 0;
    const uint32_t at = S->n_avoid++ % FX_AVOID;
    memcpy(S->avoid[at].elf_sha256, elf_sha256, 32U);
    S->avoid[at].entry_pc = entry_pc;
    return 1;
}

static void fx_cand_push(FxSlicer *S, FxFrame *F, const uint64_t *r, uint64_t entry_pc, uint32_t frame_idx) {
    if (S->bail || S->n_cand == FX_MAX_CAND || !fx_cand_ok(F->prog) || fx_debug == 2) return;
    const uint32_t reads = fx_reads(S, F->prog, entry_pc, 0U);
    uint32_t any = 0U;
    for (uint32_t i = 0U; i < 5U; i++) if ((reads >> i) & 1U) any |= F->rs[1U + i];
    if (!any || fx_avoided(S, F->fi->elf_sha256, entry_pc)) return;
    /* what lies in the other registers does not enter, and is not anything when it comes back */
    for (uint32_t i = 0U; i < 5U; i++) if (!((reads >> i) & 1U)) F->rs[1U + i] = FX_POISON;
    if (!F->stamp) {
        F->stamp = (uint32_t *)calloc(FX_STACK_BYTES, 4U);
        if (!F->stamp) return;
    }
    FxCand *c = &S->cand[S->n_cand++];
    c->node_mark = S->n_nodes; c->guard_mark = S->n_guards; c->sum_mark = S->n_sums;
    c->sumpool_mark = S->n_sum_pool; c->call_mark = S->n_calls;
    if (++S->seq == 0U) S->seq = 1U;
    c->seq0 = S->seq; c->frame_idx = frame_idx;
    c->r10 = r[10];
    c->own_va_lo = r[10] - (uint64_t)F->prog->stack_frame_size;
    c->own_va_hi = c->own_va_lo;
    c->entry_pc = entry_pc; c->steps0 = S->insns;
    for (uint32_t i = 0U; i < 5U; i++) { c->reg[i] = r[1U + i]; c->rs[i] = F->rs[1U + i]; }
    c->n_in = 0U; c->n_out = 0U; c->impure = 0U; c->inner = 0U; c->n_own = 0U;
    S->n_live++;
    c->skip_node = S->skip_node; c->skip_rec = S->skip_rec;
}

/* The innermost candidate's callee has returned (its `exit` executed). */
static void fx_cand_pop(FxSlicer *S, FxFrame *F, uint64_t *r) {
    FxCand *c = &S->cand[--S->n_cand];
    const uint64_t steps = S->insns - c->steps0;
    if (!c->impure) S->n_live--;
    if (c->impure || c->inner || S->bail || S->n_guards - c->guard_mark < S->summarize_guards || steps > FX_CALL_STEPS ||
        c->call_mark >= FX_MAX_CALLS) return;
    for (uint32_t i = S->cand_lo; i < S->n_cand; i++) S->cand[i].inner = 1U;
    uint32_t unread = 0U;
    for (uint32_t i = 0U; i < 5U; i++) if (c->rs[i] == FX_POISON) unread |= 1U << i;
    for (uint32_t i = 0U; i < c->n_in; i++) if (fx_unknown(c->in[i].e, c->in[i].width)) return;
    for (uint32_t i = 0U; i < c->n_out; i++) {
        uint32_t e[8];
        fx_get_entries(S, F, c->out[i].va, e, c->out[i].width);
        if (fx_unknown(e, c->out[i].width)) return;
    }

    S->n_nodes = c->node_mark; S->n_guards = c->guard_mark; S->n_sums = c->sum_mark;
    S->n_sum_pool = c->sumpool_mark; S->n_calls = c->call_mark;
    /* what its choice-branches skipped is part of the compute units the call is re-run for */
    S->skip_node = c->skip_node; S->skip_rec = c->skip_rec;
    const uint32_t ki = S->n_calls++;
    FxCall *k = &S->calls[ki];
    memset(k, 0, sizeof(*k));
    k->prog = F->prog; k->entry_pc = c->entry_pc; k->r10 = c->r10; k->own_lo = c->own_va_lo;
    if (F->fi->elf_sha256) memcpy(k->elf_sha256, F->fi->elf_sha256, 32U);
    k->r0 = r[0]; memcpy(k->left, r + 1, sizeof(k->left)); k->steps = (uint32_t)steps; k->unread = unread;
    for (uint32_t i = 0U; i < 5U; i++) if (!((unread >> i) & 1U)) { k->reg[i].node = c->rs[i]; k->reg[i].val = c->reg[i]; }
    k->n_in = c->n_in; k->n_out = c->n_out;
    for (uint32_t i = 0U; i < c->n_in; i++) {
        k->in[i].va = c->in[i].va; k->in[i].width = c->in[i].width;
        k->in[i].v.node = fx_entries_node(S, c->in[i].e, c->in[i].width, c->in[i].val);
        k->in[i].v.val  = c->in[i].val;
    }
    if (S->division && c->n_in == 0U && c->n_out == 4U && !c->rs[0]) {
        uint32_t seen = 0U;
        for (uint32_t j = 0U; j < 4U; j++) {
            const uint64_t d = c->out[j].va - c->reg[0];
            if (c->out[j].width == 8U && d < 32ULL && (d & 7ULL) == 0ULL) seen |= 1U << (d >> 3);
        }
        if (seen == 15U && fx_divides(F->fi->image, c->entry_pc, &k->exact)) k->intrinsic = TRJITT_FX_UDIVMOD128;
    }
    uint32_t callf = fx_node(S, TRJITT_FX_CALLF, 0U, fx_c(0), fx_c(0), ki, r[0]);
    /* what the callee stored in its own frames is not this run's value under other arguments */
    if (c->n_own != UINT32_MAX) {
        for (uint32_t i = 0U; i < c->n_own; i++) {
            for (uint32_t b2 = 0U; b2 < c->own[i].width; b2++) {
                const uint32_t p = c->own[i].phys + b2;
                if (p < F->stack.n && F->stamp[p] >= c->seq0) sh_put(&F->stack, p, SH_NODE(FX_POISON, 0U));
            }
        }
    } else {
        int gap = 0;
        uint64_t lo = fxg_stack_phys(F->prog, F->c->stack_len, c->own_va_lo, 1U, &gap);
        uint64_t hi = (c->own_va_hi > c->own_va_lo) ? fxg_stack_phys(F->prog, F->c->stack_len, c->own_va_hi - 1ULL, 1U, &gap) : lo;
        if (lo != UINT64_MAX && hi != UINT64_MAX) {
            for (uint64_t p = lo; p <= hi && p < F->stack.n; p++) {
                if (F->stamp[p] >= c->seq0) sh_put(&F->stack, (uint32_t)p, SH_NODE(FX_POISON, 0U));
            }
        } else fx_bail(S, TRJITT_FISSION_BAIL_POISON);
    }
    if (fx_debug) fprintf(stderr, "fission: call at pc %llu is one operation: %llu steps, %u inputs, %u outputs\n",
                          (unsigned long long)c->entry_pc, (unsigned long long)steps, c->n_in, c->n_out);
    for (uint32_t i = 0U; i < c->n_out; i++) {
        uint8_t b[8] = { 0 };
        fx_peek(F, c->out[i].va, b, c->out[i].width);
        uint64_t v; memcpy(&v, b, 8U);
        k->out[i].va = c->out[i].va; k->out[i].width = c->out[i].width; k->out[i].v.val = v;
        uint32_t on = fx_node(S, TRJITT_FX_CALLOUT, (uint8_t)i, fx_n(S, callf), fx_c(0), ki, v);
        k->out[i].v.node = on;
        uint32_t e[8];
        for (uint32_t b2 = 0U; b2 < c->out[i].width; b2++) e[b2] = SH_NODE(on, b2);
        fx_put_entries(S, F, c->out[i].va, e, c->out[i].width);
    }
    /* the compute units the callee took are a value of the path too */
    (void)fx_node(S, TRJITT_FX_CALLOUT, 0xFFU, fx_n(S, callf), fx_c(0), ki, steps);
    if (F->rs[0] != FX_POISON) F->rs[0] = callf;
    for (uint32_t i = 1U; i <= 5U; i++) if (F->rs[i] != FX_POISON) F->rs[i] = fx_node(S, TRJITT_FX_CALLOUT, (uint8_t)(FX_OUT_REG + i), fx_n(S, callf), fx_c(0), ki, r[i]);
    S->summarized++;
}

/* ---- syscalls ------------------------------------------------------------------------------------------- */

static void fx_shadow_copy(FxSlicer *S, FxFrame *F, uint64_t dst, uint64_t src, uint64_t n) {
    if (n == 0ULL) return;
    fx_note_write(F, dst, n);
    if (!fx_any(S, F, src, n)) { if (fx_any(S, F, dst, n)) fx_put_entries(S, F, dst, NULL, n); return; }
    uint32_t stack_e[512];
    uint32_t *e = (n <= 512ULL) ? stack_e : (uint32_t *)malloc((size_t)n * 4U);
    if (!e) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
    fx_get_entries(S, F, src, e, n);
    fx_put_entries(S, F, dst, e, n);
    if (e != stack_e) free(e);
}

/* Fix the slices `(ptr, len)[0 .. cnt)` at `arr` and their contents. */
static void fx_conc_slices(FxSlicer *S, FxFrame *F, uint64_t arr, uint64_t cnt) {
    if (cnt > 64ULL) return;
    fx_conc_range(S, F, arr, cnt * 16ULL);
    for (uint64_t i = 0ULL; i < cnt; i++) {
        uint64_t p = fx_peek64(F, arr + i * 16ULL), l = fx_peek64(F, arr + i * 16ULL + 8ULL);
        fx_conc_range(S, F, p, l);
    }
}

typedef struct FxCpi { uint32_t n_len_ref; uint32_t is_cpi; } FxCpi;

static void fx_cpi_pre(FxSlicer *S, FxFrame *F, const uint64_t *r, int is_rust, FxCpi *cpi) {
    const uint64_t ix_va = r[1], infos_va = r[2], infos_n = r[3], seeds_va = r[4], seeds_n = r[5];
    cpi->is_cpi = 1U; cpi->n_len_ref = 0U;
    uint64_t metas_va, metas_n, data_va, data_len;
    /* the addresses the engine derives from the signer seeds */
    uint32_t n_sig = 0U;
    if (seeds_n <= 16ULL) {
        fx_conc_range(S, F, seeds_va, seeds_n * 16ULL);
        for (uint64_t s = 0ULL; s < seeds_n; s++) {
            FxPda *q = S->pda_cur;
            const uint64_t s_arr = fx_peek64(F, seeds_va + s * 16ULL), s_cnt = fx_peek64(F, seeds_va + s * 16ULL + 8ULL);
            const int sym = (s_cnt > 16ULL) ? 0 : S->keep ? fx_derive_gather(S, F, s_arr, s_cnt, FX_PDA_CREATE, 0ULL, F->fi->program_id)
                                                          : fx_pda_gather(S, F, s_arr, s_cnt, FX_PDA_CREATE, q);
            FxKey *k = &S->signer[n_sig++];
            memset(k, 0, sizeof(*k));
            if (S->bail) continue;
            uint8_t msg[FX_PDA_BYTES];
            uint32_t n = 0U;
            const uint64_t arr = fx_peek64(F, seeds_va + s * 16ULL), cnt = fx_peek64(F, seeds_va + s * 16ULL + 8ULL);
            for (uint64_t i = 0ULL; i < cnt && cnt <= 16ULL; i++) {
                const uint64_t l = fx_peek64(F, arr + i * 16ULL + 8ULL);
                if (l > 32ULL || n + l > FX_PDA_BYTES) break;
                fx_peek(F, fx_peek64(F, arr + i * 16ULL), msg + n, l);
                n += (uint32_t)l;
            }
            const int off_curve = fx_pda_derive(msg, n, NULL, F->fi->program_id, k->b);
            if (!sym) continue;
            if (!off_curve) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); continue; }
            uint8_t addr[32];
            memcpy(addr, k->b, 32U);
            if (S->keep) { (void)fx_derive_record(S, addr, 1U, k); continue; }
            memcpy(q->lit + q->n, F->fi->program_id, 32U);
            memset(q->e + q->n, 0, 128U);
            (void)fx_pda_record(S, q, addr, 1U, k);
        }
    }
    FxKey pid;
    if (is_rust) {
        fx_conc_range(S, F, ix_va, 48ULL);
        metas_va = fx_peek64(F, ix_va); metas_n = fx_peek64(F, ix_va + 16ULL);
        data_va = fx_peek64(F, ix_va + 24ULL); data_len = fx_peek64(F, ix_va + 40ULL);
        fx_key_read(S, F, ix_va + 48ULL, &pid);
    } else {
        fx_conc_range(S, F, ix_va, 40ULL);
        fx_key_read(S, F, fx_peek64(F, ix_va), &pid);
        metas_va = fx_peek64(F, ix_va + 8ULL); metas_n = fx_peek64(F, ix_va + 16ULL);
        data_va = fx_peek64(F, ix_va + 24ULL); data_len = fx_peek64(F, ix_va + 32ULL);
    }
    (void)fx_key_find(S, F->fi, &pid);
    if (metas_n <= TRJITT_SIM_MAX_IX_ACCOUNTS) {
        const uint64_t msz = is_rust ? 34ULL : 16ULL;
        for (uint64_t i = 0ULL; i < metas_n && !S->bail; i++) {
            const uint64_t m = metas_va + i * msz;
            uint8_t fl[2];                  /* signer, writable */
            FxKey k;
            if (is_rust) {
                fx_conc_range(S, F, m + 32ULL, 2ULL);
                fx_peek(F, m + 32ULL, fl, 2U);
                fx_key_read(S, F, m, &k);
            } else {
                fx_conc_range(S, F, m, 16ULL);
                fx_peek(F, m + 9ULL, fl, 1U);
                fx_key_read(S, F, fx_peek64(F, m), &k);
            }
            const int at = fx_key_find(S, F->fi, &k);
            if (at < 0 || !fl[0]) continue;
            int signs = 0;
            for (uint32_t j = 0U; j < F->fi->n_accts; j++) {
                const TrjittSimFrameAcct *a = &F->fi->accts[j];
                signs |= ((a->is_dup ? a->dup_of : j) == (uint32_t)at) && a->is_signer;
            }
            if (signs) continue;
            uint32_t p = 0U;
            for (; p < n_sig; p++) if (memcmp(S->signer[p].b, k.b, 32U) == 0) break;
            if (p < n_sig) (void)fx_key_same(S, &S->signer[p], &k);
            else for (p = 0U; p < n_sig; p++) (void)fx_key_same(S, &S->signer[p], &k);
        }
    }
    if (infos_n <= TRJITT_SIM_MAX_IX_ACCOUNTS) {
        const uint64_t isz = is_rust ? 48ULL : 56ULL;
        for (uint64_t j = 0ULL; j < infos_n; j++) {
            const uint64_t q = infos_va + j * isz;
            fx_conc_range(S, F, q, 40ULL);      /* after its five words flags that nobody looks at (`parseIx`), and nothing */
            if (is_rust) {
                const uint64_t lam_rc = fx_peek64(F, q + 8ULL), slice_rc = fx_peek64(F, q + 16ULL);
                fx_conc_range(S, F, lam_rc + 24ULL, 8ULL);
                fx_conc_range(S, F, slice_rc + 24ULL, 16ULL);
                S->len_ref[cpi->n_len_ref++] = slice_rc + 32ULL;
            } else {
                S->len_ref[cpi->n_len_ref++] = q + 16ULL;
            }
        }
    }
    S->pend_ix_len = 0U; S->pend_ix_any = 0U;
    if (data_len <= 1024ULL) {
        S->pend_ix_len = (uint32_t)data_len;
        if (fx_any(S, F, data_va, data_len)) {
            fx_get_entries(S, F, data_va, S->pend_ix, data_len);
            S->pend_ix_any = 1U;
        }
    }
    fx_lam_verify(S, F);
    for (uint32_t i = 0U; i < F->fi->n_accts; i++) if (!F->fi->accts[i].is_dup) fx_lam_now(S, F->fi, i, &F->pre[i]);
    S->ret_len = 0U; S->ret_any = 0U;
}

/* `sol_memcmp_` of `n` bytes at `p` and `q` as an expression: 0 (and `*ok`) when it is a constant. */
static uint32_t fx_memcmp_node(FxSlicer *S, FxFrame *F, uint64_t p, uint64_t q, uint32_t n) {
    uint32_t e1[64], e2[64];
    uint8_t b1[64], b2[64];
    fx_get_entries(S, F, p, e1, n); fx_get_entries(S, F, q, e2, n);
    fx_peek(F, p, b1, n); fx_peek(F, q, b2, n);
    FxOpnd acc = fx_c(0ULL);
    for (uint32_t w = (n + 7U) / 8U; w-- > 0U;) {
        const uint32_t at = 8U * w, len = (n - at < 8U) ? n - at : 8U;
        uint64_t va = 0ULL, vb = 0ULL;
        uint32_t same = 1U;
        memcpy(&va, b1 + at, len); memcpy(&vb, b2 + at, len);
        for (uint32_t k = 0U; k < len; k++) same &= (e1[at + k] == e2[at + k]) && (e1[at + k] != 0U || b1[at + k] == b2[at + k]);
        if (same) continue;
        FxOpnd a = { fx_entries_node(S, e1 + at, len, va), va }, b = { fx_entries_node(S, e2 + at, len, vb), vb };
        if (!a.node && !b.node) { acc = fx_c(fx_cmp8(va, vb)); continue; }      /* they differ: what follows does not matter */
        const FxOpnd c = fx_n(S, fx_bin(S, TRJITT_FX_CMP8, a, b));
        if (!acc.node && acc.val == 0ULL) { acc = c; continue; }
        const FxOpnd z = fx_n(S, fx_bin(S, TRJITT_FX_EQ, c, fx_c(0ULL)));
        acc = fx_n(S, fx_bin(S, TRJITT_FX_ADD, c, fx_n(S, fx_bin(S, TRJITT_FX_MUL, z, acc))));
    }
    return acc.node;
}

static int fx_any_param(FxSlicer *S, FxFrame *F, uint64_t va, uint32_t n) {
    uint32_t e[64];
    fx_get_entries(S, F, va, e, n);
    /* a kept path does not have the shared bytes compared to be the same ones */
    for (uint32_t k = 0U; k < n; k++) if (e[k] && (S->keep || fx_is_param(S, e[k]))) return 1;
    return 0;
}

/* Shadow work before a syscall is delivered. */
static void fx_sys_pre(FxSlicer *S, FxFrame *F, uint32_t id, const uint64_t *r, FxCpi *cpi) {
    cpi->is_cpi = 0U;
    if (S->n_cand > S->cand_lo) fx_cand_impure(S);
    switch (id) {
        case SYS_LOG_64: case SYS_LOG_CU: case SYS_GET_STACK_HEIGHT:
            return;
        default: break;
    }
    uint32_t nargs = 0U;
    switch (id) {
        case SYS_LOG_PUBKEY: case SYS_GET_CLOCK: case SYS_GET_RENT: case SYS_GET_EPOCH_SCHEDULE:
        case SYS_GET_LAST_RESTART_SLOT: nargs = 1U; break;
        case SYS_LOG: case SYS_LOG_DATA: case SYS_ALLOC_FREE: case SYS_SET_RETURN_DATA: case SYS_CURVE_VALIDATE: nargs = 2U; break;
        case SYS_MEMCPY: case SYS_MEMMOVE: case SYS_MEMSET: case SYS_SHA256: case SYS_SHA512: case SYS_KECCAK256:
        case SYS_BLAKE3: case SYS_GET_RETURN_DATA: nargs = 3U; break;
        case SYS_MEMCMP: case SYS_CREATE_PDA: case SYS_GET_SYSVAR: nargs = 4U; break;
        case SYS_TRY_FIND_PDA: case SYS_CURVE_MSM: case SYS_INVOKE_RUST: case SYS_INVOKE_C: nargs = 5U; break;
        default: break;
    }
    /* an argument is used as an address, a length or a count; the byte `sol_memset_` fills with
     * is the one that is followed as a value */
    S->n_through = 0U;
    if (S->keep && (id == SYS_MEMCPY || id == SYS_MEMMOVE || id == SYS_MEMSET || id == SYS_MEMCMP)) {
        fx_conc_reg(S, F, r, 3U);
        if (F->rs[1] && fx_win_use(S, F, F->rs[1], r[1], r[3], id != SYS_MEMCMP)) F->rs[1] = 0U;
        if (id != SYS_MEMSET && F->rs[2] && fx_win_use(S, F, F->rs[2], r[2], r[3], 0)) F->rs[2] = 0U;
        if (id != SYS_MEMSET) fx_fixed_use(S, F, r[2], r[3]);
        fx_fixed_use(S, F, r[1], r[3]);
    }
    for (uint32_t i = 1U; i <= nargs; i++) if (!(id == SYS_MEMSET && i == 2U)) fx_conc_reg(S, F, r, i);
    if (S->keep && id == SYS_GET_SYSVAR) fx_fixed_use(S, F, r[1], 32ULL);
    switch (id) {
        case SYS_MEMCMP:
            S->cmp_live = 0U;
            if (r[3] > 0ULL && r[3] <= 64ULL && (fx_any_param(S, F, r[1], (uint32_t)r[3]) || fx_any_param(S, F, r[2], (uint32_t)r[3]))) {
                S->cmp_node = fx_memcmp_node(S, F, r[1], r[2], (uint32_t)r[3]);
                S->cmp_live = 1U;
                break;
            }
            if (r[3] <= 262144ULL && (fx_any(S, F, r[1], r[3]) || fx_any(S, F, r[2], r[3]))) {
                /* equal shadows on equal bytes compare equal whatever the shared bytes hold */
                int same = 0;
                if (r[3] <= 64ULL) {
                    uint32_t e1[64], e2[64]; uint8_t b1[64], b2[64];
                    fx_get_entries(S, F, r[1], e1, r[3]); fx_get_entries(S, F, r[2], e2, r[3]);
                    fx_peek(F, r[1], b1, r[3]); fx_peek(F, r[2], b2, r[3]);
                    same = memcmp(e1, e2, (size_t)r[3] * 4U) == 0 && memcmp(b1, b2, (size_t)r[3]) == 0;
                    if (same) for (uint64_t i = 0ULL; i < r[3]; i++) if (e1[i] == 0U && b1[i] != b2[i]) same = 0;
                }
                if (!same) { fx_conc_range(S, F, r[1], r[3]); fx_conc_range(S, F, r[2], r[3]); }
            }
            break;
        case SYS_LOG: fx_text(S, F, r[1], r[2]); break;
        case SYS_LOG_DATA:
            if (r[2] <= 64ULL) fx_conc_range(S, F, r[1], r[2] * 16ULL);
            break;
        case SYS_GET_SYSVAR:
            fx_conc_range(S, F, r[1], 32ULL);
            break;
        case SYS_SHA256: case SYS_SHA512: case SYS_KECCAK256: case SYS_BLAKE3:
            fx_conc_slices(S, F, r[1], r[2]);
            break;
        case SYS_CREATE_PDA: case SYS_TRY_FIND_PDA: {
            FxPda *q = S->pda_cur;
            const uint8_t kind = (id == SYS_CREATE_PDA) ? FX_PDA_CREATE : FX_PDA_FIND;
            q->n = 0U;
            if (S->keep) { S->pda_live = (r[2] > 16ULL) ? 0U : (uint32_t)fx_derive_gather(S, F, r[1], r[2], kind, r[3], NULL); break; }
            S->pda_live = (uint32_t)fx_pda_gather(S, F, r[1], r[2], kind, q);
            fx_pda_bytes(S, F, r[3], 32U, q->e + q->n, q->lit + q->n);
            for (uint32_t k = q->n; k < q->n + 32U; k++) if (q->e[k]) { q->lit[k] = 0U; S->pda_live = 1U; }
            if (r[2] > 16ULL) S->pda_live = 0U;
            break;
        }
        case SYS_CURVE_VALIDATE:
            fx_conc_range(S, F, r[2], 32ULL);
            break;
        case SYS_CURVE_MSM:
            if (r[4] <= 512ULL) { fx_conc_range(S, F, r[2], r[4] * 32ULL); fx_conc_range(S, F, r[3], r[4] * 32ULL); }
            break;
        case SYS_SET_RETURN_DATA:
            S->ret_len = 0U; S->ret_any = 0U;
            if (r[2] <= TRJITT_SIM_MAX_RETURN_DATA) {
                S->ret_len = (uint32_t)r[2];
                if (fx_any(S, F, r[1], r[2])) { fx_get_entries(S, F, r[1], S->ret_sh, r[2]); S->ret_any = 1U; }
            }
            break;
        case SYS_INVOKE_RUST: fx_cpi_pre(S, F, r, 1, cpi); break;
        case SYS_INVOKE_C:    fx_cpi_pre(S, F, r, 0, cpi); break;
        default: break;
    }
}

static const uint8_t FX_CLOCK_KEY[32] = { 6, 167, 213, 23, 24, 199, 116, 201, 40, 86, 99, 152, 105, 29, 94, 182,
                                          139, 94, 184, 163, 155, 75, 109, 92, 115, 85, 91, 33, 0, 0, 0, 0 };

/* Shadow work after a syscall returned without stopping the program. `a` are its arguments. */
static void fx_sys_post(FxSlicer *S, FxFrame *F, uint32_t id, const uint64_t *a, uint64_t r0, const FxCpi *cpi) {
    switch (id) {
        case SYS_MEMCPY: case SYS_MEMMOVE: fx_shadow_copy(S, F, a[1], a[2], a[3]); break;
        case SYS_MEMSET:
            if (a[3]) {
                if (F->rs[2] == FX_POISON) {
                    const uint32_t e[1] = { SH_NODE(FX_POISON, 0U) };
                    for (uint64_t i = 0ULL; i < a[3]; i++) fx_put_entries(S, F, a[1] + i, e, 1ULL);
                } else if (F->rs[2]) {
                    uint32_t byte = fx_bin(S, TRJITT_FX_AND, fx_n(S, F->rs[2]), fx_c(0xFFULL));
                    if (a[3] <= 4096ULL) {
                        uint32_t e[1] = { SH_NODE(byte, 0U) };
                        for (uint64_t i = 0ULL; i < a[3]; i++) fx_put_entries(S, F, a[1] + i, e, 1ULL);
                    } else fx_bail(S, TRJITT_FISSION_BAIL_TAPE);
                } else fx_put_entries(S, F, a[1], NULL, a[3]);
            }
            break;
        case SYS_MEMCMP:
            if (S->cmp_live && S->cmp_node) {
                const uint32_t n = S->cmp_node, e[4] = { SH_NODE(n, 0U), SH_NODE(n, 1U), SH_NODE(n, 2U), SH_NODE(n, 3U) };
                fx_put_entries(S, F, a[4], e, 4ULL);
            } else fx_put_entries(S, F, a[4], NULL, 4ULL);
            S->cmp_live = 0U;
            break;
        case SYS_GET_CLOCK: case SYS_GET_EPOCH_SCHEDULE:
            if (S->keep && id == SYS_GET_CLOCK && r0 == 0ULL) {
                uint32_t e[40];
                for (uint32_t k = 0U; k < 40U; k++) e[k] = SH_SRC(FX_CLOCK_ACCT, k);
                fx_put_entries(S, F, a[1], e, 40ULL);
            } else fx_put_entries(S, F, a[1], NULL, 40ULL);
            break;
        case SYS_GET_RENT: fx_put_entries(S, F, a[1], NULL, 24ULL); break;
        case SYS_GET_LAST_RESTART_SLOT: fx_put_entries(S, F, a[1], NULL, 8ULL); break;
        case SYS_GET_SYSVAR:
            if (r0 == 0ULL) {
                uint8_t name[32];
                fx_peek(F, a[1], name, 32U);
                if (S->keep && memcmp(name, FX_CLOCK_KEY, 32U) == 0 && a[4] <= 40ULL) {
                    uint32_t e[40];
                    for (uint32_t k = 0U; k < (uint32_t)a[4]; k++) e[k] = SH_SRC(FX_CLOCK_ACCT, (uint32_t)a[3] + k);
                    fx_put_entries(S, F, a[2], e, a[4]);
                } else fx_put_entries(S, F, a[2], NULL, a[4]);
            }
            break;
        case SYS_GET_RETURN_DATA: {
            uint64_t n = (a[2] < r0) ? a[2] : r0;
            if (n > S->ret_len) n = S->ret_len;
            if (n > 0ULL) {
                fx_put_entries(S, F, a[1], S->ret_any ? S->ret_sh : NULL, n);
                fx_put_entries(S, F, a[3], NULL, 32ULL);
            }
            break;
        }
        case SYS_SHA256: case SYS_KECCAK256: case SYS_BLAKE3: fx_put_entries(S, F, a[3], NULL, 32ULL); break;
        case SYS_SHA512: fx_put_entries(S, F, a[3], NULL, 64ULL); break;
        case SYS_CREATE_PDA: case SYS_TRY_FIND_PDA: {
            const int find = (id == SYS_TRY_FIND_PDA);
            if (S->pda_live) {
                S->pda_live = 0U;
                if (r0 != 0ULL) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); break; }    /* no address: not followed for other parameters */
                uint8_t addr[32], bump = 1U;
                FxKey k;
                fx_peek(F, a[4], addr, 32U);
                if (find) fx_peek(F, a[5], &bump, 1U);
                if (S->keep) {
                    const uint32_t bn = fx_derive_record(S, addr, bump, &k);
                    if (!bn) break;
                    fx_put_entries(S, F, a[4], k.e, 32ULL);
                    const uint32_t be = SH_NODE(bn, 0U);
                    if (find) fx_put_entries(S, F, a[5], &be, 1ULL);
                    break;
                }
                const int at = fx_pda_record(S, S->pda_cur, addr, bump, &k);
                if (at < 0) break;
                fx_put_entries(S, F, a[4], k.e, 32ULL);
                if (find) {
                    const uint32_t be = SH_SRC(FX_PDA_ACCT, (uint32_t)at * 64U + 32U);
                    fx_put_entries(S, F, a[5], &be, 1ULL);
                    S->pda_uses[at]++;
                }
                break;
            }
            if (r0 == 0ULL) { fx_put_entries(S, F, a[4], NULL, 32ULL); if (find) fx_put_entries(S, F, a[5], NULL, 1ULL); }
            break;
        }
        case SYS_CURVE_MSM: if (r0 == 0ULL) fx_put_entries(S, F, a[5], NULL, 32ULL); break;
        default: break;
    }
    if (cpi->is_cpi) {
        for (uint32_t i = 0U; i < cpi->n_len_ref; i++) fx_put_entries(S, F, S->len_ref[i], NULL, 8ULL);
        fx_lam_after_child(S, F);
        S->pend_ix_any = 0U; S->pend_ix_len = 0U;
    }
    F->rs[0] = 0U;
}

/* ---- the interpreter ---------------------------------------------------------------------------------------- */

/* Shadow of a 64-bit ALU result. `res` is the concrete result. */
static uint32_t fx_alu64(FxSlicer *S, uint8_t subop, int swap, FxOpnd a, FxOpnd b, uint64_t res) {
    uint8_t op;
    switch (subop) {
        case SIMD_ALU_ADD: op = TRJITT_FX_ADD; break;
        case SIMD_ALU_SUB: op = TRJITT_FX_SUB; if (swap) { FxOpnd t = a; a = b; b = t; } break;
        case SIMD_ALU_MUL: op = TRJITT_FX_MUL; break;
        case SIMD_ALU_OR: case SIMD_ALU_HOR64: op = TRJITT_FX_OR; break;
        case SIMD_ALU_AND: op = TRJITT_FX_AND; break;
        case SIMD_ALU_XOR: op = TRJITT_FX_XOR; break;
        case SIMD_ALU_MOV: return b.node;
        case SIMD_ALU_NEG: return a.node ? fx_un(S, TRJITT_FX_NEG, a) : 0U;
        case SIMD_ALU_LSH: op = TRJITT_FX_SHL; break;
        case SIMD_ALU_RSH: op = TRJITT_FX_SHR; break;
        case SIMD_ALU_ARSH: op = TRJITT_FX_SAR; break;
        case SIMD_ALU_DIV: op = TRJITT_FX_DIV; break;
        case SIMD_ALU_MOD: op = TRJITT_FX_MOD; break;
        case SIMD_ALU_SDIV: op = TRJITT_FX_SDIV; break;
        case SIMD_ALU_SMOD: op = TRJITT_FX_SMOD; break;
        case SIMD_ALU_UHMUL: op = TRJITT_FX_UMULH; break;
        case SIMD_ALU_SHMUL: op = TRJITT_FX_SMULH; break;
        default: fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return 0U;
    }
    if (!a.node && !b.node) return 0U;
    uint32_t n = fx_node(S, op, 0U, a, b, 0U, res);
    return n;
}

/* Guards a division records: the divisor is not zero, and a signed one does not overflow. `ok`
 * is whether this run's division was defined. */
static void fx_div_guards(FxSlicer *S, int is32, int is_signed, FxOpnd a, FxOpnd b) {
    if (is32) {
        if (b.node) b = fx_n(S, fx_un(S, TRJITT_FX_ZEXT32, b));
        else b.val = (uint32_t)b.val;
        if (a.node) a = fx_n(S, fx_un(S, TRJITT_FX_ZEXT32, a));
        else a.val = (uint32_t)a.val;
    }
    if (b.node) fx_guard_cmp(S, TRJITT_FX_NE, b, fx_c(0ULL));
    if (is_signed && (a.node || b.node) && b.val != 0ULL) {
        const uint64_t mn = is32 ? 0x80000000ULL : 0x8000000000000000ULL, m1 = is32 ? 0xFFFFFFFFULL : UINT64_MAX;
        uint32_t x = a.node ? fx_bin(S, TRJITT_FX_EQ, a, fx_c(mn)) : 0U;
        uint32_t y = b.node ? fx_bin(S, TRJITT_FX_EQ, b, fx_c(m1)) : 0U;
        FxOpnd ox = x ? fx_n(S, x) : fx_c(a.val == mn), oy = y ? fx_n(S, y) : fx_c(b.val == m1);
        fx_guard_cmp(S, TRJITT_FX_NE, fx_n(S, fx_bin(S, TRJITT_FX_AND, ox, oy)), fx_c(0ULL));
    }
}

/* One ALU instruction on registers `r` and their shadows `rs`. Returns 0, or the fault
 * (TRJITT_FAULT_*) with the registers as they were. `v2` selects sBPF v2's arithmetic. */
static inline int fx_alu(FxSlicer *S, const TrjittSimdInsn *ins, uint64_t *r, uint32_t *rs, int v2) {
    const uint32_t dst = ins->dst, src = ins->src;
    const int swap_sub = v2, explicit_sext = v2, pqr = v2;
    if (ins->kind == SIMD_OP_ALU64_IMM || ins->kind == SIMD_OP_ALU64_REG) {
        const int is_imm = (ins->kind == SIMD_OP_ALU64_IMM);
        const uint64_t a = r[dst], b = is_imm ? ins->imm64 : r[src];
        const uint32_t sa = rs[dst], sb = is_imm ? 0U : rs[src];
        uint64_t res;
        switch ((TrjittSimdAluOp)ins->subop) {
            case SIMD_ALU_ADD:   res = a + b; break;
            case SIMD_ALU_SUB:   res = (is_imm && swap_sub) ? (b - a) : (a - b); break;
            case SIMD_ALU_MUL:   res = a * b; break;
            case SIMD_ALU_OR:
            case SIMD_ALU_HOR64: res = a | b; break;
            case SIMD_ALU_AND:   res = a & b; break;
            case SIMD_ALU_XOR:   res = a ^ b; break;
            case SIMD_ALU_MOV:   res = b; break;
            case SIMD_ALU_NEG:   res = 0ULL - a; break;
            case SIMD_ALU_LSH:   res = a << (b & 63ULL); break;
            case SIMD_ALU_RSH:   res = a >> (b & 63ULL); break;
            case SIMD_ALU_ARSH:  res = (uint64_t)((int64_t)a >> (b & 63ULL)); break;
            default: {
                const int sgn = (ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD);
                const int isdiv = (ins->subop == SIMD_ALU_DIV || ins->subop == SIMD_ALU_MOD || sgn);
                if (ins->subop != SIMD_ALU_UHMUL && ins->subop != SIMD_ALU_SHMUL && !isdiv) return TRJITT_FAULT_UNSUPPORTED_INSN;
                if (isdiv && (sa | sb)) {
                    FxOpnd oa = { sa, a }, ob = { sb, b };
                    fx_div_guards(S, 0, sgn, oa, ob);
                }
                if (isdiv && b == 0ULL) return TRJITT_FAULT_DIV_BY_ZERO;
                if (sgn && a == 0x8000000000000000ULL && b == UINT64_MAX) return TRJITT_FAULT_DIV_OVERFLOW;
                switch ((TrjittSimdAluOp)ins->subop) {
                    case SIMD_ALU_DIV:   res = a / b; break;
                    case SIMD_ALU_MOD:   res = a % b; break;
                    case SIMD_ALU_SDIV:  res = (uint64_t)((int64_t)a / (int64_t)b); break;
                    case SIMD_ALU_SMOD:  res = (uint64_t)((int64_t)a % (int64_t)b); break;
                    case SIMD_ALU_UHMUL: res = (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64); break;
                    default:             res = (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64); break;
                }
                break;
            }
        }
        if (sb == FX_POISON || (sa == FX_POISON && ins->subop != SIMD_ALU_MOV)) rs[dst] = FX_POISON;     /* a division has bailed */
        else if (sa | sb) {
            FxOpnd oa = { sa, a }, ob = { sb, b };
            rs[dst] = fx_alu64(S, ins->subop, is_imm && swap_sub, oa, ob, res);
            S->tainted++;
        } else if (ins->subop == SIMD_ALU_MOV) rs[dst] = 0U;
        r[dst] = res;
        return 0;
    }
    const int is_imm = (ins->kind == SIMD_OP_ALU32_IMM);
    const uint32_t a32 = (uint32_t)r[dst], b32 = is_imm ? (uint32_t)ins->imm32 : (uint32_t)r[src];
    const uint32_t sa = rs[dst], sb = is_imm ? 0U : rs[src];
    FxOpnd oa = { sa, r[dst] }, ob = { sb, is_imm ? (uint64_t)(uint32_t)ins->imm32 : r[src] };
    uint64_t res;
    uint32_t sh = 0U;
    const int unknown = sb == FX_POISON || (sa == FX_POISON && ins->subop != SIMD_ALU_MOV);
    const int is_div = ins->subop == SIMD_ALU_DIV || ins->subop == SIMD_ALU_MOD || ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD;
    if (unknown && !is_div) { oa.node = ob.node = 0U; sh = FX_POISON; }
    const int t = (oa.node | ob.node) != 0U;
    switch ((TrjittSimdAluOp)ins->subop) {
        case SIMD_ALU_ADD: {
            uint32_t v = a32 + b32;
            res = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
            if (t) sh = fx_un(S, explicit_sext ? TRJITT_FX_ZEXT32 : TRJITT_FX_SEXT32, fx_n(S, fx_bin(S, TRJITT_FX_ADD, oa, ob)));
            break;
        }
        case SIMD_ALU_SUB: {
            const int sw = (is_imm && swap_sub);
            uint32_t v = sw ? (b32 - a32) : (a32 - b32);
            res = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
            if (t) sh = fx_un(S, explicit_sext ? TRJITT_FX_ZEXT32 : TRJITT_FX_SEXT32,
                              fx_n(S, sw ? fx_bin(S, TRJITT_FX_SUB, ob, oa) : fx_bin(S, TRJITT_FX_SUB, oa, ob)));
            break;
        }
        case SIMD_ALU_MUL: {
            uint32_t v = a32 * b32;
            res = pqr ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
            if (t) sh = fx_un(S, pqr ? TRJITT_FX_ZEXT32 : TRJITT_FX_SEXT32, fx_n(S, fx_bin(S, TRJITT_FX_MUL, oa, ob)));
            break;
        }
        case SIMD_ALU_OR:  res = (uint64_t)(a32 | b32); if (t) sh = fx_un(S, TRJITT_FX_ZEXT32, fx_n(S, fx_bin(S, TRJITT_FX_OR, oa, ob))); break;
        case SIMD_ALU_AND: res = (uint64_t)(a32 & b32); if (t) sh = fx_un(S, TRJITT_FX_ZEXT32, fx_n(S, fx_bin(S, TRJITT_FX_AND, oa, ob))); break;
        case SIMD_ALU_XOR: res = (uint64_t)(a32 ^ b32); if (t) sh = fx_un(S, TRJITT_FX_ZEXT32, fx_n(S, fx_bin(S, TRJITT_FX_XOR, oa, ob))); break;
        case SIMD_ALU_MOV:
            res = (!is_imm && explicit_sext) ? (uint64_t)(int64_t)(int32_t)b32 : (uint64_t)b32;
            if (ob.node) sh = fx_un(S, (!is_imm && explicit_sext) ? TRJITT_FX_SEXT32 : TRJITT_FX_ZEXT32, ob);
            break;
        case SIMD_ALU_NEG:  res = (uint64_t)(uint32_t)(0U - a32); if (oa.node) sh = fx_un(S, TRJITT_FX_ZEXT32, fx_n(S, fx_un(S, TRJITT_FX_NEG, oa))); break;
        case SIMD_ALU_LSH:  res = (uint64_t)(a32 << (b32 & 31U)); if (t) sh = fx_bin(S, TRJITT_FX_SHL32, oa, ob); break;
        case SIMD_ALU_RSH:  res = (uint64_t)(a32 >> (b32 & 31U)); if (t) sh = fx_bin(S, TRJITT_FX_SHR32, oa, ob); break;
        case SIMD_ALU_ARSH: res = (uint64_t)(uint32_t)((int32_t)a32 >> (b32 & 31U)); if (t) sh = fx_bin(S, TRJITT_FX_SAR32, oa, ob); break;
        case SIMD_ALU_DIV: case SIMD_ALU_MOD: case SIMD_ALU_SDIV: case SIMD_ALU_SMOD: {
            const int sgn = (ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD);
            if (t) fx_div_guards(S, 1, sgn, oa, ob);
            if (b32 == 0U) return TRJITT_FAULT_DIV_BY_ZERO;
            if (sgn && a32 == 0x80000000U && b32 == 0xFFFFFFFFU) return TRJITT_FAULT_DIV_OVERFLOW;
            const uint8_t op = (ins->subop == SIMD_ALU_DIV) ? TRJITT_FX_DIV32 : (ins->subop == SIMD_ALU_MOD) ? TRJITT_FX_MOD32
                             : (ins->subop == SIMD_ALU_SDIV) ? TRJITT_FX_SDIV32 : TRJITT_FX_SMOD32;
            res = fx_eval_op(op, a32, b32);
            if (t) sh = fx_bin(S, op, oa, ob);
            break;
        }
        default:
            return TRJITT_FAULT_UNSUPPORTED_INSN;
    }
    if (t) S->tainted++;
    r[dst] = res; rs[dst] = sh;
    return 0;
}

/* How many instructions a conditional branch at `pc` skips when it is one of the short forward
 * hops compilers emit for a carry or a select (taken: skip k register-only instructions that
 * cannot fault; not taken: run them; both meet right after): 0 when it is not. Such a branch on a
 * shared value is recorded as a choice between two values instead of a fork of the path. */
static inline uint32_t fx_hop(const TrjittSimdInsn *insns, uint64_t num_slots, uint64_t pc, const TrjittSimdInsn *ins) {
    if (ins->off < 1 || ins->off > 4 || pc + (uint64_t)ins->off >= num_slots) return 0U;
    for (int k = 1; k <= ins->off; k++) {
        const TrjittSimdInsn *q = &insns[pc + (uint64_t)k];
        if (q->kind != SIMD_OP_ALU64_IMM && q->kind != SIMD_OP_ALU64_REG && q->kind != SIMD_OP_ALU32_IMM && q->kind != SIMD_OP_ALU32_REG) return 0U;
        if (q->subop == SIMD_ALU_DIV || q->subop == SIMD_ALU_MOD || q->subop == SIMD_ALU_SDIV || q->subop == SIMD_ALU_SMOD ||
            q->subop > SIMD_ALU_HOR64 || q->dst >= 10U) return 0U;
    }
    return (uint32_t)ins->off;
}

static void fx_halt(FxFrame *F, uint32_t code, uint8_t fk, uint64_t pc, uint64_t va, uint32_t len) {
    TrjittNativeCtx *c = F->c;
    c->exit_code = code; c->fault_kind = fk; c->halt_pc = pc; c->fault_vaddr = va; c->fault_len = len;
}

static void fx_exec(FxSlicer *S, FxFrame *F) {
    const TrjittSimdProgram *prog = F->prog;
    const TrjittSimdInsn *const insns = prog->insns;
    const uint64_t num_slots = prog->num_slots;
    const uint32_t ver = prog->sbpf_ver;
    TrjittNativeCtx *c = F->c;
    uint64_t r[11];
    uint32_t *rs = F->rs;
    int64_t cu = c->cu;
    uint64_t pc = prog->entry_pc;
    uint32_t depth = 0U;

    c->exit_code = 0U; c->fault_vaddr = 0ULL; c->fault_len = 0U; c->fault_kind = TRJITT_FAULT_NONE;
    c->halt_pc = prog->entry_pc;
    memcpy(r, c->regs, sizeof(r));
    memset(rs, 0, 11U * sizeof(uint32_t));
    /* bounds of the fast paths below: the whole stack when it has no frame gaps; v2 swaps `sub imm` */
    const uint64_t stack_fast = (prog->enable_stack_frame_gaps && prog->stack_frame_size) ? 0ULL
                              : ((c->stack_len < F->stack.n) ? c->stack_len : F->stack.n);
    const uint64_t ro_base = (ver == 3U) ? 0ULL : c->rodata_vaddr;
    const int swap_sub_v2 = (ver == 2U);
    F->in_lo = 1ULL; F->in_hi = 0ULL; F->in_sh = NULL; F->in_off = 0U;
    const uint32_t cand_base = S->n_cand, cand_lo_saved = S->cand_lo;
    S->cand_lo = cand_base;

    for (;;) {
        if (cu <= 0) { fx_halt(F, TRJITT_HOST_EXIT_OOC, 0U, pc, 0ULL, 0U); break; }
        if (pc >= num_slots) { cu -= 1; fx_halt(F, TRJITT_HOST_EXIT_OVERRUN, 0U, pc, 0ULL, 0U); break; }
        const TrjittSimdInsn *ins = &insns[pc];
        cu -= 1;
        S->insns++;
        const uint32_t dst = ins->dst, src = ins->src;

        switch ((TrjittSimdKind)ins->kind) {
            case SIMD_OP_ALU64_IMM:
                if (!rs[dst] && !swap_sub_v2 && !(fx_debug & 16)) {
                    const uint64_t b = ins->imm64;
                    int done = 1;
                    switch (ins->subop) {
                        case SIMD_ALU_ADD: r[dst] += b; break;
                        case SIMD_ALU_SUB: r[dst] -= b; break;
                        case SIMD_ALU_MUL: r[dst] *= b; break;
                        case SIMD_ALU_OR: case SIMD_ALU_HOR64: r[dst] |= b; break;
                        case SIMD_ALU_AND: r[dst] &= b; break;
                        case SIMD_ALU_XOR: r[dst] ^= b; break;
                        case SIMD_ALU_MOV: r[dst] = b; break;
                        case SIMD_ALU_LSH: r[dst] <<= (b & 63ULL); break;
                        case SIMD_ALU_RSH: r[dst] >>= (b & 63ULL); break;
                        case SIMD_ALU_ARSH: r[dst] = (uint64_t)((int64_t)r[dst] >> (b & 63ULL)); break;
                        default: done = 0; break;
                    }
                    if (done) { pc += 1ULL; break; }
                }
                goto alu_general;
            case SIMD_OP_ALU64_REG:
                if (!(rs[dst] | rs[src]) && !(fx_debug & 16)) {
                    const uint64_t b = r[src];
                    int done = 1;
                    switch (ins->subop) {
                        case SIMD_ALU_ADD: r[dst] += b; break;
                        case SIMD_ALU_SUB: r[dst] -= b; break;
                        case SIMD_ALU_MUL: r[dst] *= b; break;
                        case SIMD_ALU_OR: r[dst] |= b; break;
                        case SIMD_ALU_AND: r[dst] &= b; break;
                        case SIMD_ALU_XOR: r[dst] ^= b; break;
                        case SIMD_ALU_MOV: r[dst] = b; break;
                        case SIMD_ALU_LSH: r[dst] <<= (b & 63ULL); break;
                        case SIMD_ALU_RSH: r[dst] >>= (b & 63ULL); break;
                        case SIMD_ALU_ARSH: r[dst] = (uint64_t)((int64_t)r[dst] >> (b & 63ULL)); break;
                        default: done = 0; break;
                    }
                    if (done) { pc += 1ULL; break; }
                }
                goto alu_general;
            case SIMD_OP_ALU32_IMM:
            case SIMD_OP_ALU32_REG:
            alu_general: {
                const int fk = fx_alu(S, ins, r, rs, ver == 2U);
                if (fk) {
                    if (fk == TRJITT_FAULT_UNSUPPORTED_INSN) fx_halt(F, TRJITT_HOST_EXIT_INVALID_CALL, (uint8_t)fk, pc, 0ULL, 0U);
                    else fx_halt(F, TRJITT_HOST_EXIT_DIV_ZERO, (uint8_t)fk, pc, 0ULL, 0U);
                    goto halted;
                }
                pc += 1ULL;
                break;
            }

            case SIMD_OP_LDDW:
                r[dst] = ins->imm64; rs[dst] = 0U;
                pc += 2ULL;
                break;

            case SIMD_OP_ENDIAN: {
                const uint64_t x = r[dst];
                uint64_t res; uint8_t op = 0U;
                switch (ins->subop) {
                    case SIMD_END_LE16: res = x & 0xFFFFULL; break;
                    case SIMD_END_LE32: res = x & 0xFFFFFFFFULL; op = TRJITT_FX_ZEXT32; break;
                    case SIMD_END_LE64: res = x; break;
                    case SIMD_END_BE16: res = (uint64_t)__builtin_bswap16((uint16_t)x); op = TRJITT_FX_BSWAP16; break;
                    case SIMD_END_BE32: res = (uint64_t)__builtin_bswap32((uint32_t)x); op = TRJITT_FX_BSWAP32; break;
                    case SIMD_END_BE64: res = __builtin_bswap64(x); op = TRJITT_FX_BSWAP64; break;
                    default: res = x; break;
                }
                if (rs[dst] && rs[dst] != FX_POISON) {
                    FxOpnd o = { rs[dst], x };
                    if (ins->subop == SIMD_END_LE16) rs[dst] = fx_bin(S, TRJITT_FX_AND, o, fx_c(0xFFFFULL));
                    else if (op) rs[dst] = fx_un(S, op, o);
                    S->tainted++;
                }
                r[dst] = res;
                pc += 1ULL;
                break;
            }

            case SIMD_OP_LDX: {
                const uint32_t width = ins->subop;
                if (rs[src] && rs[src] != FX_POISON && prog->rodata_owned) {
                    /* a table in read-only data indexed by a shared value: the value read is a
                     * function of the address, which only has to stay inside the data */
                    const uint64_t ta = r[src] + (uint64_t)(int64_t)ins->off;
                    if (ta < FX_MM_STACK && ta >= ro_base && ta - ro_base + width <= prog->rodata_len && c->rodata_ptr == prog->rodata_owned) {
                        uint32_t ri = 0U;
                        for (; ri < S->n_ro; ri++) if (S->ro[ri] == prog) break;
                        if (ri < 8U) {
                            if (ri == S->n_ro) S->ro[S->n_ro++] = prog;
                            FxOpnd oa = { rs[src], r[src] };
                            if (ins->off) oa = fx_n(S, fx_bin(S, TRJITT_FX_ADD, oa, fx_c((uint64_t)(int64_t)ins->off)));
                            fx_guard_cmp(S, TRJITT_FX_LEU, fx_c(ro_base), oa);
                            fx_guard_cmp(S, TRJITT_FX_LEU, oa, fx_c(ro_base + prog->rodata_len - width));
                            const uint64_t tv = fxg_rd(prog->rodata_owned + (ta - ro_base), width);
                            rs[dst] = fx_node(S, TRJITT_FX_ROLOAD, (uint8_t)width, oa, fx_c(0ULL), ri, tv);
                            r[dst] = tv;
                            S->tainted++;
                            pc += 1ULL;
                            break;
                        }
                    }
                }
                const uint64_t va = r[src] + (uint64_t)(int64_t)ins->off;
                S->n_through = 0U;
                const int moves = rs[src] && fx_win_use(S, F, rs[src], va, width, 0);
                if (rs[src] && !moves) fx_conc_reg(S, F, r, src);
                if (!S->n_live && !moves && !(fx_debug & 4)) {
                    /* the common loads: a plain value from the stack, the heap, read-only data or the
                     * part of the input the engine keeps contiguous */
                    const uint64_t so = va - FX_MM_STACK, ho = va - FX_MM_HEAP, io = va - FX_MM_INPUT;
                    if (so < stack_fast && so + width <= stack_fast) {
                        if (sh_clean(&F->stack, (uint32_t)so, width)) { r[dst] = fxg_rd(c->stack_ptr + so, width); rs[dst] = 0U; pc += 1ULL; break; }
                    } else if (va >= FX_MM_INPUT) {
                        if (io + width <= c->input_len && c->input_ptr) {
                            if (!(va >= F->in_lo && va + width <= F->in_hi)) {
                                uint32_t o2 = 0U; uint64_t sg = 1ULL;
                                FxShadow *s2 = fx_resolve(S, F, va, &o2, &sg);
                                if (sg >= width) { F->in_lo = va; F->in_hi = va + sg; F->in_sh = s2; F->in_off = o2; }
                                else { F->in_lo = 1ULL; F->in_hi = 0ULL; }
                            }
                            if (va >= F->in_lo && va + width <= F->in_hi &&
                                (!F->in_sh || sh_clean(F->in_sh, F->in_off + (uint32_t)(va - F->in_lo), width))) {
                                r[dst] = fxg_rd(c->input_ptr + io, width); rs[dst] = 0U; pc += 1ULL; break;
                            }
                        }
                    } else if (va >= FX_MM_HEAP) {
                        if (ho + width <= c->heap_len && ho + width <= F->heap.n && c->heap_ptr && sh_clean(&F->heap, (uint32_t)ho, width)) {
                            r[dst] = fxg_rd(c->heap_ptr + ho, width); rs[dst] = 0U; pc += 1ULL; break;
                        }
                    } else if (va < FX_MM_STACK) {
                        const uint64_t ro = va - ro_base;
                        if (va >= ro_base && ro + width <= c->rodata_len && c->rodata_ptr) {
                            r[dst] = fxg_rd(c->rodata_ptr + ro, width); rs[dst] = 0U; pc += 1ULL; break;
                        }
                    }
                }
                uint64_t val = 0ULL; uint8_t fk = 0U;
                if (!fxg_load(prog, c, va, width, &val, &fk)) {
                    fx_halt(F, TRJITT_HOST_EXIT_ACCESS_VIOL, fk, pc, va, width);
                    goto halted;
                }
                if (S->n_live) fx_cand_load(S, F, va, width, val);
                fx_fixed_use(S, F, va, width);
                uint32_t off = 0U; uint64_t seg = 1ULL, sh_node = 0U;
                FxShadow *sh = fx_resolve(S, F, va, &off, &seg);
                if (seg >= width) {
                    if (sh && sh_any(sh, off, width)) {
                        uint32_t e[8];
                        for (uint32_t k = 0U; k < width; k++) e[k] = sh_get(sh, off + k);
                        sh_node = fx_unknown(e, width) ? FX_POISON : fx_entries_node(S, e, width, val);
                    }
                } else if (fx_any(S, F, va, width)) {
                    uint32_t e[8];
                    fx_get_entries(S, F, va, e, width);
                    sh_node = fx_unknown(e, width) ? FX_POISON : fx_entries_node(S, e, width, val);
                }
                if (sh_node) S->tainted++;
                r[dst] = val; rs[dst] = (uint32_t)sh_node;
                pc += 1ULL;
                break;
            }

            case SIMD_OP_STX:
            case SIMD_OP_ST_IMM: {
                const uint32_t width = ins->subop;
                const int is_imm = (ins->kind == SIMD_OP_ST_IMM);
                const uint64_t va = r[dst] + (uint64_t)(int64_t)ins->off;
                S->n_through = 0U;
                if (rs[dst] && !fx_win_use(S, F, rs[dst], va, width, 1)) fx_conc_reg(S, F, r, dst);
                const uint64_t vv = is_imm ? ins->imm64 : r[src];
                const uint32_t sv = is_imm ? 0U : rs[src];
                if (!S->n_live && !sv && !(fx_debug & 8)) {
                    /* a plain value to plain stack or heap bytes */
                    const uint64_t so = va - FX_MM_STACK, ho = va - FX_MM_HEAP;
                    if (so < stack_fast && so + width <= stack_fast && so + width <= c->stack_wlen) {
                        if (sh_clean(&F->stack, (uint32_t)so, width)) {
                            fxg_wr(c->stack_wptr + so, width, vv);
                            if (so + width > F->stack_hi) F->stack_hi = (uint32_t)(so + width);
                            pc += 1ULL;
                            break;
                        }
                    } else if (va >= FX_MM_HEAP && va < FX_MM_INPUT) {
                        if (ho + width <= c->heap_wlen && ho + width <= F->heap.n && c->heap_wptr && sh_clean(&F->heap, (uint32_t)ho, width)) {
                            fxg_wr(c->heap_wptr + ho, width, vv);
                            if (ho + width > F->heap_hi) F->heap_hi = (uint32_t)(ho + width);
                            pc += 1ULL;
                            break;
                        }
                    }
                }
                uint8_t fk = 0U;
                if (!fxg_store(prog, c, r, &cu, va, width, vv, &fk)) {
                    if (c->exit_code == 0U) c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    c->fault_vaddr = va; c->fault_len = width; c->fault_kind = fk; c->halt_pc = pc;
                    goto halted;
                }
                if (S->n_live) fx_cand_store(S, F, va, width);
                fx_fixed_use(S, F, va, width);
                uint32_t off = 0U; uint64_t seg = 1ULL;
                FxShadow *sh = fx_resolve(S, F, va, &off, &seg);
                if (va >= FX_MM_INPUT) {
                    /* a store to an account the frame may not write is legal only while it changes nothing */
                    const int shadowed = sv || (seg >= width ? (sh && sh_any(sh, off, width)) : fx_any(S, F, va, width));
                    if (shadowed) {
                        const TrjittSimFrameInfo *fi = F->fi;
                        uint32_t lo = 0U, hi = fi->n_accts;
                        while (lo < hi) { uint32_t mid = lo + ((hi - lo) >> 1); if (fi->accts[mid].hdr_va <= va) lo = mid + 1U; else hi = mid; }
                        const TrjittSimFrameAcct *a = lo ? &fi->accts[lo - 1U] : NULL;
                        const int in_data = a && !a->is_dup && va >= a->data_va && va < a->data_va + a->data_cap;
                        const int in_lam  = a && !a->is_dup && va >= a->hdr_va + 72ULL && va < a->hdr_va + 80ULL;
                        if (in_data && !(a->is_writable && a->owned && !a->executable)) fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE);
                        if (!in_data && !in_lam && sh != &F->ix) fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE);
                    }
                } else fx_note_write(F, va, width);
                if (seg >= width) {
                    if (sh) {
                        if (sv) { for (uint32_t k = 0U; k < width; k++) sh_put(sh, off + k, fx_store_entry(S, sv, k)); S->tainted++; }
                        else if (sh_any(sh, off, width)) for (uint32_t k = 0U; k < width; k++) sh_put(sh, off + k, 0U);
                    } else if (sv) fx_bail(S, TRJITT_FISSION_BAIL_FOREIGN_WRITE);
                } else {
                    uint32_t e[8];
                    for (uint32_t k = 0U; k < width; k++) e[k] = sv ? fx_store_entry(S, sv, k) : 0U;
                    fx_put_entries(S, F, va, sv ? e : NULL, width);
                }
                pc += 1ULL;
                break;
            }

            case SIMD_OP_JA:
                pc = (uint64_t)((int64_t)pc + 1LL + (int64_t)ins->off);
                break;

            case SIMD_OP_JCC64_IMM:
            case SIMD_OP_JCC64_REG:
            case SIMD_OP_JCC32_IMM:
            case SIMD_OP_JCC32_REG: {
                const int is_64  = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG);
                const int is_imm = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC32_IMM);
                const uint64_t a = r[dst], b = is_imm ? ins->imm64 : r[src];
                const uint32_t sa = rs[dst], sb = is_imm ? 0U : rs[src];
                int tk;
                if (is_64) {
                    switch (ins->subop) {
                        case SIMD_COND_EQ: tk = a == b; break;  case SIMD_COND_GT: tk = a > b; break;
                        case SIMD_COND_GE: tk = a >= b; break;  case SIMD_COND_SET: tk = (a & b) != 0ULL; break;
                        case SIMD_COND_NE: tk = a != b; break;  case SIMD_COND_SGT: tk = (int64_t)a > (int64_t)b; break;
                        case SIMD_COND_SGE: tk = (int64_t)a >= (int64_t)b; break; case SIMD_COND_LT: tk = a < b; break;
                        case SIMD_COND_LE: tk = a <= b; break;  case SIMD_COND_SLT: tk = (int64_t)a < (int64_t)b; break;
                        case SIMD_COND_SLE: tk = (int64_t)a <= (int64_t)b; break; default: tk = 0; break;
                    }
                } else {
                    const uint32_t x = (uint32_t)a, y = (uint32_t)b;
                    switch (ins->subop) {
                        case SIMD_COND_EQ: tk = x == y; break;  case SIMD_COND_GT: tk = x > y; break;
                        case SIMD_COND_GE: tk = x >= y; break;  case SIMD_COND_SET: tk = (x & y) != 0U; break;
                        case SIMD_COND_NE: tk = x != y; break;  case SIMD_COND_SGT: tk = (int32_t)x > (int32_t)y; break;
                        case SIMD_COND_SGE: tk = (int32_t)x >= (int32_t)y; break; case SIMD_COND_LT: tk = x < y; break;
                        case SIMD_COND_LE: tk = x <= y; break;  case SIMD_COND_SLT: tk = (int32_t)x < (int32_t)y; break;
                        case SIMD_COND_SLE: tk = (int32_t)x <= (int32_t)y; break; default: tk = 0; break;
                    }
                }
                if (tk && S->n_cand > S->cand_lo && fx_skips_division(F->prog, pc)) fx_cand_impure(S);
                if (sa | sb) {
                    FxOpnd oa = { sa, a }, ob = { sb, b };
                    const int sgn = (ins->subop == SIMD_COND_SGT || ins->subop == SIMD_COND_SGE ||
                                     ins->subop == SIMD_COND_SLT || ins->subop == SIMD_COND_SLE);
                    if (!is_64) {
                        const uint8_t ext = sgn ? TRJITT_FX_SEXT32 : TRJITT_FX_ZEXT32;
                        if (oa.node) oa = fx_n(S, fx_un(S, ext, oa)); else oa.val = fx_eval_op(ext, oa.val, 0ULL);
                        if (ob.node) ob = fx_n(S, fx_un(S, ext, ob)); else ob.val = fx_eval_op(ext, ob.val, 0ULL);
                    }
                    uint8_t op; int sw = 0;
                    switch (ins->subop) {
                        case SIMD_COND_EQ: op = TRJITT_FX_EQ; break;   case SIMD_COND_NE: op = TRJITT_FX_NE; break;
                        case SIMD_COND_SET: op = TRJITT_FX_SET; break;
                        case SIMD_COND_GT: op = TRJITT_FX_LTU; sw = 1; break; case SIMD_COND_GE: op = TRJITT_FX_LEU; sw = 1; break;
                        case SIMD_COND_LT: op = TRJITT_FX_LTU; break;  case SIMD_COND_LE: op = TRJITT_FX_LEU; break;
                        case SIMD_COND_SGT: op = TRJITT_FX_LTS; sw = 1; break; case SIMD_COND_SGE: op = TRJITT_FX_LES; sw = 1; break;
                        case SIMD_COND_SLT: op = TRJITT_FX_LTS; break; default: op = TRJITT_FX_LES; break;
                    }
                    uint32_t n = sw ? fx_bin(S, op, ob, oa) : fx_bin(S, op, oa, ob);
                    S->tainted++;
                    const uint32_t hop = fx_hop(insns, num_slots, pc, ins);
                    if (hop && cu > (int64_t)hop && !S->bail) {
                        /* run the skipped instructions on a copy, then choose per register */
                        uint64_t fr[11];
                        uint32_t fs[11];
                        memcpy(fr, r, sizeof(fr)); memcpy(fs, rs, sizeof(fs));
                        for (uint32_t k = 1U; k <= hop; k++) (void)fx_alu(S, &insns[pc + k], fr, fs, ver == 2U);
                        for (uint32_t g = 0U; g < 10U; g++) {
                            if (fr[g] == r[g] && fs[g] == rs[g]) continue;
                            if (fs[g] == FX_POISON || rs[g] == FX_POISON) { rs[g] = FX_POISON; r[g] = tk ? r[g] : fr[g]; continue; }
                            /* taken ? r : fr  ==  fr + taken * (r - fr) */
                            FxOpnd ot = { rs[g], r[g] }, of = { fs[g], fr[g] };
                            FxOpnd d = (ot.node || of.node) ? fx_n(S, fx_bin(S, TRJITT_FX_SUB, ot, of)) : fx_c(ot.val - of.val);
                            uint32_t m = fx_bin(S, TRJITT_FX_MUL, fx_n(S, n), d);
                            rs[g] = fx_bin(S, TRJITT_FX_ADD, of, fx_n(S, m));
                            r[g] = tk ? ot.val : of.val;
                        }
                        /* instructions skipped when taken: compute units that depend on the choice */
                        uint32_t sk = (hop == 1U) ? n : fx_bin(S, TRJITT_FX_MUL, fx_n(S, n), fx_c(hop));
                        S->skip_node = S->skip_node ? fx_bin(S, TRJITT_FX_ADD, fx_n(S, S->skip_node), fx_n(S, sk)) : sk;
                        if (tk) S->skip_rec += hop;
                        else { cu -= (int64_t)hop; S->insns += hop; }
                        pc += 1ULL + hop;
                        break;
                    }
                    fx_guard(S, n, (uint32_t)tk);
                }
                pc = tk ? (uint64_t)((int64_t)pc + 1LL + (int64_t)ins->off) : pc + 1ULL;
                break;
            }

            case SIMD_OP_CALL_IMM:
            case SIMD_OP_CALL_REG: {
                uint64_t tgt;
                if (ins->kind == SIMD_OP_CALL_IMM) {
                    tgt = (uint64_t)ins->hash;
                    if (tgt >= num_slots || insns[tgt].kind == SIMD_OP_LDDW_HI) {
                        fx_halt(F, TRJITT_HOST_EXIT_INVALID_CALL, TRJITT_FAULT_UNSUPPORTED_INSN, pc, 0ULL, 0U);
                        goto halted;
                    }
                    if (depth + 1U >= prog->max_call_depth || depth >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        fx_halt(F, TRJITT_HOST_EXIT_CALL_DEPTH, 0U, pc, 0ULL, 0U);
                        goto halted;
                    }
                } else {
                    if (depth + 1U >= prog->max_call_depth || depth >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        fx_halt(F, TRJITT_HOST_EXIT_CALL_DEPTH, 0U, pc, 0ULL, 0U);
                        goto halted;
                    }
                    if (rs[src]) fx_conc_reg(S, F, r, src);
                    const uint64_t vaddr = r[src];
                    if (vaddr < prog->text_vaddr || ((vaddr - prog->text_vaddr) / 8ULL) >= num_slots) {
                        fx_halt(F, TRJITT_HOST_EXIT_INVALID_CALL, 0U, pc, 0ULL, 0U);
                        goto halted;
                    }
                    tgt = (vaddr - prog->text_vaddr) / 8ULL;
                    if (S->n_cand > S->cand_lo) fx_cand_impure(S);
                }
                FxCallFrame *f = &F->calls[depth++];
                f->r6 = r[6]; f->r7 = r[7]; f->r8 = r[8]; f->r9 = r[9]; f->r10 = r[10];
                f->s6 = rs[6]; f->s7 = rs[7]; f->s8 = rs[8]; f->s9 = rs[9];
                f->return_pc = (uint32_t)(pc + 1ULL);
                r[10] += prog->frame_bump;
                fx_cand_push(S, F, r, tgt, depth);
                pc = tgt;
                break;
            }

            case SIMD_OP_CALL_SYS: {
                if (!c->syscall_trampoline) { fx_halt(F, TRJITT_HOST_EXIT_SYSCALL_ABORT, 0U, pc, 0ULL, 0U); goto halted; }
                FxCpi cpi;
                uint64_t args[6];
                fx_sys_pre(S, F, ins->hash, r, &cpi);
                memcpy(args, r, sizeof(args));
                memcpy(c->regs, r, sizeof(r));
                c->cu = cu; c->syscall_id = ins->hash;
                c->exit_code = 0U; c->fault_vaddr = 0ULL; c->fault_len = 0U; c->fault_kind = 0U;
                (void)c->syscall_trampoline(c);
                if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) c->fault_kind = 0U;
                memcpy(r, c->regs, sizeof(r));
                cu = c->cu;
                if (c->exit_code != 0U) { c->halt_pc = pc; goto halted; }
                fx_sys_post(S, F, ins->hash, args, r[0], &cpi);
                pc += 1ULL;
                break;
            }

            case SIMD_OP_EXIT:
                if (depth > 0U) {
                    if (S->n_cand > cand_base && S->cand[S->n_cand - 1U].frame_idx == depth) fx_cand_pop(S, F, r);
                    FxCallFrame *f = &F->calls[--depth];
                    r[6] = f->r6; r[7] = f->r7; r[8] = f->r8; r[9] = f->r9; r[10] = f->r10;
                    rs[6] = f->s6; rs[7] = f->s7; rs[8] = f->s8; rs[9] = f->s9;
                    pc = f->return_pc;
                } else {
                    fx_halt(F, TRJITT_HOST_EXIT_OK, 0U, pc, 0ULL, 0U);
                    goto halted;
                }
                break;

            default:
                fx_halt(F, TRJITT_HOST_EXIT_INVALID_CALL, TRJITT_FAULT_UNSUPPORTED_INSN, pc, 0ULL, 0U);
                goto halted;
        }
    }
halted:
    while (S->n_cand > cand_base) { --S->n_cand; if (!S->cand[S->n_cand].impure) S->n_live--; }
    S->cand_lo = cand_lo_saved;
    /* the engine reads r0 as the program's result */
    if (c->exit_code == TRJITT_HOST_EXIT_OK && rs[0]) {
        if (rs[0] == FX_POISON) fx_bail(S, TRJITT_FISSION_BAIL_POISON);
        else fx_conc_reg(S, F, r, 0U);
    }
    memcpy(c->regs, r, sizeof(r));
    c->cu = cu;
}

/* ---- executor hooks -------------------------------------------------------------------------------------------- */

static FxFrame *fx_frame(FxSlicer *S, uint32_t depth) {
    if (depth > TRJITT_SIM_MAX_CPI_DEPTH) return NULL;
    if (!S->fr[depth]) {
        FxFrame *F = (FxFrame *)calloc(1U, sizeof(FxFrame));
        if (!F || sh_reserve(&F->stack, FX_STACK_BYTES) != 0 || sh_reserve(&F->heap, FX_HEAP_BYTES) != 0 ||
            sh_reserve(&F->ix, FX_IX_BYTES) != 0) { free(F); return NULL; }
        S->fr[depth] = F;
    }
    return S->fr[depth];
}

/* Can anything this frame sees depend on shared bytes? */
static inline const uint8_t *fx_pmask(const FxSlicer *S, const TrjittSimFrameInfo *fi) {
    return (S->pmask && fi->depth == S->root && fi->outer_ix_index < S->tx->instructions_len) ? S->pmask[fi->outer_ix_index] : NULL;
}

static int fx_frame_tainted(FxSlicer *S, const TrjittSimFrameInfo *fi) {
    int t = (S->pend_ix_any != 0U) || (fx_pmask(S, fi) != NULL);
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        if (fi->accts[i].is_dup) continue;
        const FxAcct *fa = fx_acct(S, fi, i);
        t |= (fa->hot >= 0) | (fa->sym != 0U) | (fa->data.n_touched != 0U) | (fa->lam.n_touched != 0U);
    }
    return t;
}

/* ---- the run as the certificate checker takes it ----------------------------------------------------------------- */

/* What the shape of the transaction does not say about a frame: its program's ELF, and what the accounts' records hold
 * as their rent epochs. */
static void fx_cert_enter(FxSlicer *S, const FxFrame *F, const TrjittSimFrameInfo *fi) {
    FxCertRun *c = &S->cert;
    if (!fi->program || !fi->elf_sha256 || fi->ctx->stack_len != FX_STACK_BYTES) { c->bad = 1U; return; }
    uint32_t p = 0U;
    while (p < c->n_progs && c->prog[p] != fi->program) p++;
    if (p == FX_CERT_PROGS) { c->bad = 1U; return; }
    if (p == c->n_progs) { memcpy(c->elf_sha256[p], fi->elf_sha256, 32U); c->prog[c->n_progs++] = fi->program; }
    c->heap = fi->ctx->heap_len;
    for (uint32_t i = 0U; i < fi->n_accts; i++) {
        const TrjittSimFrameAcct *a = &fi->accts[i];
        if (!a->is_dup) c->rent[a->tx_index] = fx_peek64(F, a->data_va + a->data_cap);
    }
}

static int fx_hook_run(void *user, TrjittSimFrameInfo *fi) {
    FxSlicer *S = (FxSlicer *)user;
    if (S->bail || (!fi->no_native && ((fx_debug & 32) || !fx_frame_tainted(S, fi)))) { S->native_frames++; S->cert.bad = 1U; S->pend_ix_any = 0U; return -1; }
    FxFrame *F = fx_frame(S, fi->depth);
    if (!F) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return -1; }
    S->cu_limit = fi->cu_limit;
    F->fi = fi; F->prog = fi->program; F->c = fi->ctx;
    F->stack_hi = 0U; F->heap_hi = 0U;
    F->heap.n = (uint32_t)((fi->ctx->heap_len < FX_HEAP_BYTES) ? fi->ctx->heap_len : FX_HEAP_BYTES);
    F->ix.n = (fi->ix_len < FX_IX_BYTES) ? fi->ix_len : FX_IX_BYTES;
    if (S->pend_ix_any && fi->depth > S->root) {
        for (uint32_t k = 0U; k < S->pend_ix_len && k < F->ix.n; k++) if (S->pend_ix[k]) sh_put(&F->ix, k, S->pend_ix[k]);
    }
    S->pend_ix_any = 0U;
    if (fi->depth == S->root) {
        S->ret_len = 0U; S->ret_any = 0U;
        const uint8_t *pm = fx_pmask(S, fi);
        if (pm) for (uint32_t k = 0U; k < F->ix.n; k++) if (pm[k]) sh_put(&F->ix, k, SH_SRC(FX_PARAM_ACCT, (fi->outer_ix_index << 12) | k));
    }
    for (uint32_t i = 0U; i < fi->n_accts; i++) if (!fi->accts[i].is_dup) fx_lam_now(S, fi, i, &F->snap[i]);
    S->sliced_frames++;

    if (S->keep) fx_cert_enter(S, F, fi);

    /* syscalls read the program's read-only data through the context, as under native code */
    TrjittNativeCtx *c = fi->ctx;
    uint8_t *const ro_ptr = c->rodata_ptr;
    const uint64_t ro_len = c->rodata_len, ro_va = c->rodata_vaddr;
    if (!c->rodata_ptr && F->prog->rodata_owned) {
        c->rodata_ptr = F->prog->rodata_owned; c->rodata_len = F->prog->rodata_len; c->rodata_vaddr = F->prog->rodata_vaddr;
    }
    fx_exec(S, F);
    c->rodata_ptr = ro_ptr; c->rodata_len = ro_len; c->rodata_vaddr = ro_va;
    if (fx_debug && c->exit_code != 0U) {
        fprintf(stderr, "fission: depth %u halted: exit %u fault %u at pc %llu, address %#llx len %u, syscall %#x, cu %lld\n",
                fi->depth, c->exit_code, c->fault_kind, (unsigned long long)c->halt_pc,
                (unsigned long long)c->fault_vaddr, c->fault_len, c->syscall_id, (long long)c->cu);
    }

    /* a program whose call fails ends there, with the error of the program it called: that one is noted already */
    if (fi->ctx->exit_code == TRJITT_HOST_EXIT_OK) S->cert.r0 = fi->ctx->regs[0];
    if (fi->ctx->exit_code == TRJITT_HOST_EXIT_OK && fi->ctx->regs[0] == 0ULL) fx_lam_verify(S, F);
    fi->stack_dirty = F->stack_hi;
    fi->heap_dirty  = F->heap_hi;
    sh_reset(&F->stack); sh_reset(&F->heap); sh_reset(&F->ix);
    return 0;
}

/* The System program's transfer and account creation on lamports that are not plain numbers. */
static void fx_hook_builtin(void *user, const TrjittSimFrameInfo *fi, int done, int ok) {
    FxSlicer *S = (FxSlicer *)user;
    if (S->bail) return;
    FxFrame *F = fx_frame(S, fi->depth);
    if (!F) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
    if (!done) {
        /* remember what the instruction saw */
        for (uint32_t i = 0U; i < fi->n_accts && i < 2U; i++) {
            uint32_t u = fi->accts[i].is_dup ? fi->accts[i].dup_of : i;
            fx_lam_now(S, fi, u, &F->pre[i]);
        }
        memset(F->rs, 0, sizeof(F->rs));
        const uint8_t *pm = fx_pmask(S, fi);
        if (pm) {
            /* a top-level instruction whose data bytes are parameters */
            S->pend_ix_len = (fi->ix_len < FX_IX_BYTES) ? fi->ix_len : FX_IX_BYTES;
            S->pend_ix_any = 0U;
            for (uint32_t k = 0U; k < S->pend_ix_len; k++) {
                S->pend_ix[k] = pm[k] ? SH_SRC(FX_PARAM_ACCT, (fi->outer_ix_index << 12) | k) : 0U;
                S->pend_ix_any |= pm[k];
            }
        }
        F->rs[0] = S->pend_ix_any;
        if (S->pend_ix_any) memcpy(F->snap[0].e, S->pend_ix + 4U, 8U * sizeof(uint32_t));   /* the amount, bytes 4..12 */
        else memset(F->snap[0].e, 0, sizeof(F->snap[0].e));
        /* the amount stays a value; which instruction it is, and what it says of an account's form, is fixed */
        if (S->pend_ix_any) for (uint32_t k = 0U; k < S->pend_ix_len;) {
            const uint32_t w = (k < 4U) ? 4U : 8U, m = (S->pend_ix_len - k < w) ? S->pend_ix_len - k : w;
            uint32_t any = 0U;
            uint64_t v = 0ULL;
            for (uint32_t q = 0U; q < m; q++) any |= S->pend_ix[k + q];
            memcpy(&v, fi->ix_data + k, m);
            if (any && k != 4U) {
                const uint32_t n = fx_entries_node(S, S->pend_ix + k, m, v);
                if (n) fx_guard_cmp(S, TRJITT_FX_EQ, fx_n(S, n), fx_c(v));
            }
            k += m;
        }
        S->pend_ix_any = 0U;
        for (uint32_t i = 2U; i < fi->n_accts; i++) (void)fx_acct(S, fi, i);
        return;
    }
    if (fi->ix_len < 4U || fi->n_accts < 1U) return;
    uint32_t op; memcpy(&op, fi->ix_data, 4U);
    FxLam *l0 = &F->pre[0], *l1 = &F->pre[1];
    if (!ok && op == 2U) S->cert.r0 = 1ULL;         /* what a transfer of more than there is gives; the checker sees to it that it is one */
    if (op == 3U || op == 4U || (op >= 9U && op <= 11U)) {
        /* addresses hashed from seeds, a nonce account rewritten: not modelled */
        for (uint32_t i = 0U; i < fi->n_accts; i++) {
            const FxAcct *fa = fx_acct(S, fi, i);
            if (fa->hot >= 0 || fa->sym) { fx_bail(S, TRJITT_FISSION_BAIL_BUILTIN); return; }
        }
    }
    uint32_t t = F->rs[0];
    if (!t && (op == 1U || op == 8U)) return;       /* assign, allocate: lamports do not enter */
    for (uint32_t k = 0U; k < 8U; k++) t |= l0->e[k] | ((fi->n_accts > 1U) ? l1->e[k] : 0U);
    if (!t) return;
    if ((op != 0U && op != 2U) || fi->n_accts < 2U || fi->ix_len < 12U) { fx_bail(S, TRJITT_FISSION_BAIL_BUILTIN); return; }
    uint64_t amount; memcpy(&amount, fi->ix_data + 4U, 8U);
    FxOpnd oa = { fx_entries_node(S, F->snap[0].e, 8U, amount), amount };
    FxOpnd o0 = fx_lam_opnd(S, l0), o1 = fx_lam_opnd(S, l1);
    const uint32_t u0 = fi->accts[0].is_dup ? fi->accts[0].dup_of : 0U;
    const uint32_t u1 = fi->accts[1].is_dup ? fi->accts[1].dup_of : 1U;
    if (op == 0U) {
        if (o1.node) fx_guard_cmp(S, TRJITT_FX_EQ, o1, fx_c(0ULL));
        if (o1.val != 0ULL) return;
    }
    fx_guard_cmp(S, TRJITT_FX_LEU, oa, o0);
    if (amount > o0.val) return;
    if (oa.node || o1.node) {
        uint32_t sum = fx_bin(S, TRJITT_FX_ADD, o1, oa);
        fx_guard_cmp(S, TRJITT_FX_LEU, o1, fx_n(S, sum));
    }
    if (!ok || u0 == u1) return;
    FxAcct *a0 = fx_acct(S, fi, u0), *a1 = fx_acct(S, fi, u1);
    uint32_t n0 = (oa.node || o0.node) ? fx_bin(S, TRJITT_FX_SUB, o0, oa) : 0U;
    uint32_t n1 = (oa.node || o1.node) ? fx_bin(S, TRJITT_FX_ADD, o1, oa) : 0U;
    for (uint32_t k = 0U; k < 8U; k++) {
        sh_put(&a0->lam, k, n0 ? SH_NODE(n0, k) : 0U);
        sh_put(&a1->lam, k, n1 ? SH_NODE(n1, k) : 0U);
    }
}

/* ---- one transaction ----------------------------------------------------------------------------------------------- */

int fx_slicer_set_hot(FxSlicer *S, const FxHotSet *hot) {
    uint32_t cap = 16U;
    while (cap < hot->n * 4U) cap <<= 1;
    free(S->hot_hash);
    S->hot = *hot;
    S->hot_mask = cap - 1U;
    S->hot_hash = (uint32_t *)calloc(cap, 4U);
    if (!S->hot_hash) return -1;
    for (uint32_t h = 0U; h < hot->n; h++) {
        uint32_t i = (uint32_t)fx_key_hash(hot->keys[h]) & S->hot_mask;
        while (S->hot_hash[i]) i = (i + 1U) & S->hot_mask;
        S->hot_hash[i] = h + 1U;
    }
    return 0;
}

FxSlicer *fx_slicer_new(const TrjittSimSnapshot *snap) {
    FxSlicer *S = (FxSlicer *)calloc(1U, sizeof(FxSlicer));
    if (!S) return NULL;
    S->snap = snap;
    S->w = trjitt_sim_worker_new(snap);
    S->nodes = (FxNode *)malloc((size_t)FX_MAX_NODES * sizeof(FxNode));
    S->guards = (FxGuard *)malloc((size_t)FX_MAX_GUARDS * sizeof(FxGuard));
    S->sinks = (FxSink *)malloc((size_t)FX_MAX_SINKS * sizeof(FxSink));
    S->calls = (FxCall *)malloc((size_t)FX_MAX_CALLS * sizeof(FxCall));
    S->sums = (FxSumEq *)malloc((size_t)FX_MAX_SUMS * sizeof(FxSumEq));
    S->sum_pool = (FxOpnd *)malloc((size_t)FX_SUM_POOL * sizeof(FxOpnd));
    S->memo = (uint32_t *)calloc(4096U, 4U);
    S->pda = (FxPda *)malloc((size_t)FX_MAX_PDA * sizeof(FxPda));
    S->pda_cur = (FxPda *)calloc(1U, sizeof(FxPda));
    S->ident = (FxIdent *)malloc((size_t)FX_MAX_IDENT * sizeof(FxIdent));
    const FxHotSet none = { 0U, NULL };
    (void)fx_slicer_set_hot(S, &none);
    if (!S->w || !S->nodes || !S->guards || !S->sinks || !S->calls || !S->sums || !S->sum_pool || !S->memo || !S->hot_hash || !S->pda || !S->pda_cur || !S->ident) {
        fx_slicer_free(S);
        return NULL;
    }
    S->summarize_guards = 3U;
    S->epoch = 1ULL;
    (void)pthread_once(&fx_debug_once, fx_debug_read);
    memset(&S->nodes[0], 0, 2U * sizeof(FxNode));
    TrjittSimExecHooks hooks = { S, fx_hook_run, fx_hook_builtin };
    trjitt_sim_worker_set_exec_hooks(S->w, &hooks);
    return S;
}

int fx_slicer_bind(FxSlicer *S, const TrjittSimSnapshot *snap) {
    trjitt_sim_result_clear(&S->res);
    S->snap = snap;
    return trjitt_sim_worker_bind_snapshot(S->w, snap);
}

void fx_slicer_free(FxSlicer *S) {
    if (!S) return;
    if (S->w) trjitt_sim_worker_free(S->w);
    trjitt_sim_result_clear(&S->res);
    for (uint32_t i = 0U; i < TRJITT_SIM_MAX_TX_ACCOUNTS; i++) { sh_free(&S->acct[i].data); sh_free(&S->acct[i].lam); sh_free(&S->acct[i].key); free(S->acct[i].own); }
    for (uint32_t d = 0U; d <= TRJITT_SIM_MAX_CPI_DEPTH; d++) {
        if (!S->fr[d]) continue;
        sh_free(&S->fr[d]->stack); sh_free(&S->fr[d]->heap); sh_free(&S->fr[d]->ix);
        free(S->fr[d]->stamp);
        free(S->fr[d]);
    }
    free(S->nodes); free(S->guards); free(S->sinks); free(S->calls); free(S->sums); free(S->sum_pool);
    free(S->memo); free(S->hot_hash); free(S->pda); free(S->pda_cur); free(S->ident);
    free(S);
}

TrjittSimWorker *fx_slicer_worker(FxSlicer *S) { return S->w; }
void fx_slicer_set_division(FxSlicer *S, int on) { S->division = on; }
void fx_slicer_set_summarize(FxSlicer *S, uint32_t guards) { S->summarize_guards = guards ? guards : 3U; }
void fx_slicer_set_rent(FxSlicer *S, int on) { S->keep_rent = on; }
void fx_slicer_set_keep(FxSlicer *S, int on) { S->keep = on; }

static void fx_sink(FxSlicer *S, uint32_t hot, uint32_t acct, uint32_t off, uint32_t width, FxOpnd v) {
    if (v.node == FX_POISON) { fx_bail(S, TRJITT_FISSION_BAIL_POISON); return; }
    if (S->n_sinks == FX_MAX_SINKS) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
    FxSink *s = &S->sinks[S->n_sinks++];
    s->hot = hot; s->acct = acct; s->off = off; s->width = (uint8_t)width; s->shift = 0U; s->pad = 0U; s->v = v;
    const uint32_t w = (hot && off < FX_LOAD_KEY) ? fx_win_of(S, acct, off) : 0U;
    s->win = w ? S->win[w - 1U].range : 0U;
}

/* What the path stores: for a shared account every byte that is not still its own old self, for
 * one of the transaction's own accounts every byte with a shadow. */
static void fx_collect_acct(FxSlicer *S, uint32_t tx_idx, const TrjittSimAccountPost *post) {
    FxAcct *fa = &S->acct[tx_idx];
    const int hot = (fa->hot >= 0);
    const uint32_t h = tx_idx;
    uint32_t le[8]; uint32_t lany = 0U, lident = 1U;
    for (uint32_t k = 0U; k < 8U; k++) {
        le[k] = sh_get(&fa->lam, k);
        if (hot && le[k] && !SH_IS_SRC(le[k])) {
            const FxNode *ld = &S->nodes[le[k] >> 3];
            if (ld->op == TRJITT_FX_LOAD && ld->a == h && ld->x == FX_LOAD_LAMPORTS && (le[k] & 7U) == k) le[k] = SH_SRC(h, FX_LAM_OFF + k);
        }
        lany |= le[k];
        lident &= (le[k] == SH_SRC(h, FX_LAM_OFF + k));
    }
    S->touched[tx_idx] = 1U;
    if (!post || !post->exists) {
        if (hot) {
            /* closed (or never opened) at the end: no data, and lamports that must be plainly zero */
            if (!lident) {
                if (lany) fx_bail(S, TRJITT_FISSION_BAIL_HOT_META);
                else fx_sink(S, 1U, tx_idx, FX_LOAD_LAMPORTS, 8U, fx_c(0ULL));
            }
        }
        else if (lany || fa->data.n_touched) {
            /* a closed account keeps nothing, but only if no shadowed value decided that */
            for (uint32_t k = 0U; k < 8U; k++) if (le[k]) { fx_bail(S, TRJITT_FISSION_BAIL_HOT_META); break; }
        }
        return;
    }
    if (!hot && lident) S->lam_ident[tx_idx] = 1U;
    if (hot ? !lident : (lany != 0U && !lident)) {
        FxOpnd v = { fx_entries_node(S, le, 8U, post->lamports), post->lamports };
        fx_sink(S, (uint32_t)hot, tx_idx, FX_LOAD_LAMPORTS, 8U, v);
    }
    if (hot && post->data_len != fa->data.src_len) { fx_bail(S, TRJITT_FISSION_BAIL_HOT_META); return; }
    const uint32_t len = (uint32_t)((post->data_len < fa->data.n) ? post->data_len : fa->data.n);
    for (uint32_t t = 0U; t < fa->data.n_touched; t++) {
        const uint32_t base = fa->data.touched[t] * 64U;
        /* a byte loaded from this very place and stored back is still its old self */
        if (hot || fa->sym) {
            for (uint32_t j = base; j < base + 64U && j < len; j++) {
                const uint32_t ek = fa->data.e[j];
                if (ek == 0U || SH_IS_SRC(ek)) continue;
                const FxNode *ld = &S->nodes[ek >> 3];
                if (ld->op == TRJITT_FX_LOAD && ld->a == h && ld->x < FX_LOAD_KEY && ld->x + (ek & 7U) == j && (ek & 7U) < ld->aux) {
                    fa->data.e[j] = SH_SRC(h, j);
                }
            }
        }
        for (uint32_t j = base; j < base + 64U && j < len;) {
            uint32_t e0 = fa->data.e[j];
            if (!hot && e0 == SH_SRC(h, j)) {
                /* its own byte as it was */
                FxIdent *id = S->n_ident ? &S->ident[S->n_ident - 1U] : NULL;
                if (id && id->acct == tx_idx && id->off + id->len == j) id->len++;
                else if (S->n_ident == FX_MAX_IDENT) { fx_bail(S, TRJITT_FISSION_BAIL_TAPE); return; }
                else S->ident[S->n_ident++] = (FxIdent){ tx_idx, j, 1U };
                j++;
                continue;
            }
            if (hot ? (e0 == SH_SRC(h, j)) : (e0 == 0U)) { j++; continue; }
            uint32_t e[8], m = 0U;
            while (m < 8U && j + m < base + 64U && j + m < len) {
                uint32_t ek = fa->data.e[j + m];
                if (ek == SH_SRC(h, j + m) || (!hot && ek == 0U) || fx_win_of(S, h, j + m) != fx_win_of(S, h, j)) break;
                e[m++] = ek;
            }
            m = (m >= 8U) ? 8U : (m >= 4U) ? 4U : (m >= 2U) ? 2U : 1U;
            uint64_t v = 0ULL;
            memcpy(&v, post->data + j, m);
            FxOpnd o = { fx_entries_node(S, e, m, v), v };
            fx_sink(S, (uint32_t)hot, tx_idx, j, m, o);
            j += m;
        }
    }
}

/* What a call leaves for its caller to read, as stores to `FxEnv.ret`. */
static void fx_collect_return(FxSlicer *S, const TrjittSimResult *res, FxRawPath *out) {
    const uint32_t len = res->return_data.present ? res->return_data.len : 0U;
    if (!len) return;
    if (len != S->ret_len) { fx_bail(S, TRJITT_FISSION_BAIL_ENGINE); return; }
    out->ret_len = len;
    memcpy(out->ret_program, res->return_data.program_id, 32U);
    for (uint32_t j = 0U; j < len;) {
        const uint32_t m = (len - j >= 8U) ? 8U : (len - j >= 4U) ? 4U : (len - j >= 2U) ? 2U : 1U;
        uint64_t v = 0ULL;
        memcpy(&v, res->return_data.data + j, m);
        const FxOpnd o = { S->ret_any ? fx_entries_node(S, S->ret_sh + j, m, v) : 0U, v };
        fx_sink(S, 1U, FX_SLOT_CLOCK, (uint32_t)offsetof(FxEnv, ret) - 8U + j, m, o);       /* a sink's offsets are those of account data */
        j += m;
    }
}

/* Every balance the path computes has to stay at or above the rent-exempt minimum: then the account
 * is rent exempt after the transaction whatever it was before. Balances that are not computed are
 * the same in every transaction on the path. */
static void fx_guard_rent(FxSlicer *S, const TrjittSimTx *tx, const TrjittSimResult *res) {
    TrjittSimRent rent;
    if (trjitt_sim_snapshot_get_rent(S->snap, &rent) != 0) { fx_bail(S, TRJITT_FISSION_BAIL_ENGINE); return; }
    const uint32_t n = S->n_sinks;
    for (uint32_t s = 0U; s < n && !S->bail; s++) {
        const FxSink *k = &S->sinks[s];
        if (k->off != FX_LOAD_LAMPORTS) continue;
        uint64_t len = 0ULL;
        for (uint32_t q = 0U; q < res->post_account_count; q++) {
            if (memcmp(res->post_accounts[q].pubkey, tx->static_accounts[k->acct], 32U) == 0) { len = res->post_accounts[q].data_len; break; }
        }
        const uint64_t least = (uint64_t)((double)((128ULL + len) * rent.lamports_per_byte_year) * rent.exemption_threshold);
        const FxOpnd v = k->v;
        if (v.val == 0ULL && k->width == 8U && !k->shift) { fx_guard_cmp(S, TRJITT_FX_EQ, v, fx_c(0ULL)); continue; }     /* an account that is gone pays no rent */
        if (k->width != 8U || k->shift || v.val < least) { fx_bail(S, TRJITT_FISSION_BAIL_RENT); return; }
        fx_guard_cmp(S, TRJITT_FX_LEU, fx_c(least), v);
    }
}

int fx_slice_tx(FxSlicer *S, const TrjittSimTx *tx, const TrjittSimOptions *opts,
                const TrjittSimAccountUpdate *state, size_t n_state,
                const uint8_t (*req)[32], uint32_t n_req, const FxSym *sym, FxRawPath *out) {
    memset(out, 0, sizeof(*out));
    S->pmask = (sym && tx->static_accounts_len <= FX_PDA_ACCT) ? sym->pmask : NULL;
    S->sym = (sym && tx->static_accounts_len <= FX_PDA_ACCT) ? sym->acct : NULL;
    S->n_pda = 0U; S->pda_live = 0U; S->cmp_live = 0U; S->n_ident = 0U;
    memset(S->touched, 0, sizeof(S->touched)); memset(S->lam_ident, 0, sizeof(S->lam_ident));
    S->epoch++;
    S->n_nodes = 1U;                 /* node 1 is FX_POISON */
    S->n_guards = 0U; S->n_sinks = 0U; S->n_calls = 0U; S->n_sums = 0U; S->n_sum_pool = 0U;
    S->n_cand = 0U; S->cand_lo = 0U; S->n_live = 0U; S->bail = 0U; S->fee_done = 0U; S->cu_limit = 0ULL; S->skip_node = 0U; S->skip_rec = 0ULL; S->n_ro = 0U;
    S->pend_ix_any = 0U; S->pend_ix_len = 0U; S->ret_len = 0U; S->ret_any = 0U; S->n_win = 0U; S->n_through = 0U;
    S->cert.n_progs = 0U; S->cert.bad = 0U; S->cert.n_wins = 0U; S->cert.r0 = 0ULL; S->cert.heap = 32768ULL;
    for (uint32_t a = 0U; a < TRJITT_SIM_MAX_TX_ACCOUNTS; a++) S->cert.rent[a] = UINT64_MAX;
    TrjittSimRent rent;
    if (trjitt_sim_snapshot_get_rent(S->snap, &rent) != 0) S->cert.bad = 1U;
    else {
        memcpy(S->cert.rent_sysvar, &rent.lamports_per_byte_year, 8U);
        memcpy(S->cert.rent_sysvar + 8, &rent.exemption_threshold, 8U);
        S->cert.rent_sysvar[16] = rent.burn_percent;
    }
    const uint32_t call = TRJITT_SIM_HOST_CALL_OF(tx->host_rules);
    S->root = call ? call : 1U;
    S->insns = 0ULL; S->tainted = 0ULL; S->sliced_frames = 0ULL; S->native_frames = 0ULL; S->summarized = 0ULL;
    S->tx = tx;
    memset(S->memo, 0, 4096U * 4U);
    trjitt_sim_result_clear(&S->res);

    if (tx->address_table_lookups_len != 0U) S->bail = TRJITT_FISSION_BAIL_LOOKUP_TABLE;
    if (sym && tx->static_accounts_len > FX_PDA_ACCT) S->bail = TRJITT_FISSION_BAIL_TAPE;

    TrjittSimOptions o = *opts;
    o.collect_logs = 0U; o.collect_inner_ixs = call != 0U; o.collect_return_data = call != 0U;
    o.requested_accounts = req; o.requested_accounts_len = n_req;
    if (trjitt_sim_transaction_with_state(S->w, tx, &o, state, n_state, &S->res) != 0) return -1;

    const TrjittSimResult *res = &S->res;
    if (res->err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY || res->err.kind == TRJITT_SIM_ERR_ENGINE) fx_bail(S, TRJITT_FISSION_BAIL_ENGINE);
    /* a transaction the engine turned away before its first instruction: with a shared fee payer
     * that verdict can depend on the payer's lamports */
    const int32_t payer_hot = fx_hot_lookup(S, tx->static_accounts[0]);
    const int payer_sym = (payer_hot >= 0) || (S->sym && S->sym[0].lam);
    const int executed = (res->err.kind == TRJITT_SIM_OK || res->err.kind >= TRJITT_SIM_IX_ERR_CUSTOM);
    if (!executed && payer_sym &&
        (res->err.kind == TRJITT_SIM_ERR_ACCOUNT_NOT_FOUND || res->err.kind == TRJITT_SIM_ERR_INSUFFICIENT_FUNDS_FOR_FEE)) {
        fx_bail(S, TRJITT_FISSION_BAIL_BUILTIN);
    }
    /* out of budget, or charged all of it for a fault, on a path whose length is itself a value (it
     * depends on what callees, short branches or searches for addresses take): what is charged is
     * then not the recorded number corrected by the differences */
    int varies = S->n_calls != 0U || S->skip_node != 0U;
    for (uint32_t k = 0U; k < S->n_pda; k++) varies |= S->pda_uses[k] != 0U;
    if (varies && res->err.kind != TRJITT_SIM_OK &&
        (res->err.kind == TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET || res->err.kind == TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE ||
         (S->cu_limit && res->units_consumed >= S->cu_limit))) fx_bail(S, TRJITT_FISSION_BAIL_TAPE);

    if (!S->bail && executed && res->post_accounts) {
        if (res->err.kind == TRJITT_SIM_OK) {
            for (uint32_t i = 0U; i < tx->static_accounts_len; i++) {
                FxAcct *fa = &S->acct[i];
                if (fa->epoch != S->epoch) continue;
                if (fa->hot < 0 && !fa->sym && !fa->data.n_touched && !fa->lam.n_touched) { S->touched[i] = 1U; continue; }
                const TrjittSimAccountPost *post = NULL;
                for (uint32_t q = 0U; q < res->post_account_count; q++) {
                    if (memcmp(res->post_accounts[q].pubkey, tx->static_accounts[i], 32U) == 0) { post = &res->post_accounts[q]; break; }
                }
                if (!post) {
                    /* not one of the accounts the transaction may write: nothing of it can have changed */
                    if (fa->hot < 0 && fa->sym) continue;
                    if (fa->data.n_touched || fa->lam.n_touched) { fx_bail(S, TRJITT_FISSION_BAIL_HOT_META); break; }
                    continue;
                }
                fx_collect_acct(S, i, post);
            }
            if (call && !S->bail) fx_collect_return(S, res, out);
        }
        /* the fee is kept whether the instructions succeed or not */
        if (payer_sym && res->fee_lamports > 0ULL) {
            int have = 0;
            for (uint32_t s = 0U; s < S->n_sinks; s++) {
                have |= (S->sinks[s].acct == 0U && S->sinks[s].off == FX_LOAD_LAMPORTS);
            }
            if (!have) {
                uint64_t post_lam = 0ULL;
                for (uint32_t q = 0U; q < res->post_account_count; q++) {
                    if (memcmp(res->post_accounts[q].pubkey, tx->static_accounts[0], 32U) == 0) post_lam = res->post_accounts[q].lamports;
                }
                uint32_t l = fx_load_node(S, 0U, FX_LOAD_LAMPORTS, 8U, post_lam + res->fee_lamports);
                if (!S->fee_done) fx_guard_cmp(S, TRJITT_FX_LEU, fx_c(res->fee_lamports), fx_n(S, l));
                FxOpnd v = fx_n(S, fx_bin(S, TRJITT_FX_SUB, fx_n(S, l), fx_c(res->fee_lamports)));
                fx_sink(S, payer_hot >= 0, 0U, FX_LOAD_LAMPORTS, 8U, v);
            }
        }
    }

    /* an account that is not rent exempt in the middle of a transaction may be at its end */
    if (S->keep_rent && !call && !S->bail && executed) fx_guard_rent(S, tx, res);
    fx_win_finish(S);

    for (uint32_t w = 0U; w < S->n_win; w++) {
        const FxWin *q = &S->win[w];
        S->cert.win[S->cert.n_wins++] = (FxCertWin){ q->root ? S->nodes[q->root].val : 0ULL, S->nodes[q->range].val,
                                                     FX_AT(q->acct, 8U + q->lo), FX_AT(q->acct, 8U + q->hi), q->wrote, q->root };
    }
    out->cert = &S->cert;
    out->bail = S->bail;
    out->err = res->err;
    out->units = res->units_consumed;
    out->fee = res->fee_lamports;
    out->cu_limit = S->cu_limit;
    out->skip_node = S->skip_node; out->skip_rec = S->skip_rec;
    out->nodes = S->nodes; out->n_nodes = S->n_nodes;
    out->guards = S->guards; out->n_guards = S->n_guards;
    out->sinks = S->sinks; out->n_sinks = S->n_sinks;
    out->calls = S->calls; out->n_calls = S->n_calls;
    out->sums = S->sums; out->n_sums = S->n_sums;
    out->ro = S->ro; out->n_ro = S->n_ro;
    out->pda = S->pda; out->pda_uses = S->pda_uses; out->n_pda = S->n_pda;
    out->ident = S->ident; out->n_ident = S->n_ident;
    out->touched = S->touched; out->lam_ident = S->lam_ident;
    out->res = res;
    out->insns = S->insns; out->tainted_insns = S->tainted;
    out->n_win = S->n_win;
    out->n_inner = res->inner_ix_count;
    out->native_frames = S->native_frames; out->sliced_frames = S->sliced_frames;
    return 0;
}

/* ---- re-running a recorded call ------------------------------------------------------------------------------------- */

#define FX_REPLAY_BYTES 65536U

typedef struct FxReplay {
    uint8_t  mem[FX_REPLAY_BYTES];
    uint32_t gen[FX_REPLAY_BYTES];
    uint32_t cur;
} FxReplay;

static __thread FxReplay *fx_replay_tls;

/* `[va, va + w)` starts in the gap between two frames, or leaves its frame: the machine faults there. */
static inline int fx_leaves_frame(const TrjittSimdProgram *p, uint64_t va, uint32_t w) {
    const uint64_t o = va - FX_MM_STACK;
    return ((o / p->stack_frame_size) & 1ULL) || o % p->stack_frame_size + w > p->stack_frame_size;
}

int fx_call_replay(const FxCall *k, const uint64_t reg[5], const uint64_t *in, uint64_t *r0, uint64_t *out) {
    FxReplay *R = fx_replay_tls;
    if (!R) {
        R = (FxReplay *)calloc(1U, sizeof(FxReplay));
        if (!R) return -1;
        fx_replay_tls = R;
    }
    if (++R->cur == 0U) { memset(R->gen, 0, sizeof(R->gen)); R->cur = 1U; }
    const uint32_t gen = R->cur;
    const TrjittSimdProgram *prog = k->prog;
    const TrjittSimdInsn *const insns = prog->insns;
    const uint32_t ver = prog->sbpf_ver;
    const int swap_sub = (ver == 2U), explicit_sext = (ver == 2U), pqr = (ver == 2U);
    const uint64_t ro_base = (ver == 3U) ? 0ULL : prog->rodata_vaddr;
    uint64_t r[11] = { 0 };
    for (uint32_t i = 0U; i < 5U; i++) r[1U + i] = reg[i];
    r[10] = k->r10;
    uint64_t pc = k->entry_pc;
    uint32_t depth = 0U, steps = 0U, wrote = 0U;
    struct { uint64_t r6, r7, r8, r9, r10; uint32_t ret; } fr[24];

    for (;;) {
        if (pc >= prog->num_slots || ++steps > 4U * FX_CALL_STEPS) return -1;
        const TrjittSimdInsn *ins = &insns[pc];
        const uint32_t dst = ins->dst, src = ins->src;
        switch ((TrjittSimdKind)ins->kind) {
            case SIMD_OP_ALU64_IMM:
            case SIMD_OP_ALU64_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU64_IMM);
                const uint64_t a = r[dst], b = is_imm ? ins->imm64 : r[src];
                switch ((TrjittSimdAluOp)ins->subop) {
                    case SIMD_ALU_ADD:   r[dst] = a + b; break;
                    case SIMD_ALU_SUB:   r[dst] = (is_imm && swap_sub) ? (b - a) : (a - b); break;
                    case SIMD_ALU_MUL:   r[dst] = a * b; break;
                    case SIMD_ALU_OR: case SIMD_ALU_HOR64: r[dst] = a | b; break;
                    case SIMD_ALU_AND:   r[dst] = a & b; break;
                    case SIMD_ALU_XOR:   r[dst] = a ^ b; break;
                    case SIMD_ALU_MOV:   r[dst] = b; break;
                    case SIMD_ALU_NEG:   r[dst] = 0ULL - a; break;
                    case SIMD_ALU_LSH:   r[dst] = a << (b & 63ULL); break;
                    case SIMD_ALU_RSH:   r[dst] = a >> (b & 63ULL); break;
                    case SIMD_ALU_ARSH:  r[dst] = (uint64_t)((int64_t)a >> (b & 63ULL)); break;
                    case SIMD_ALU_DIV:   if (!b) return -1; r[dst] = a / b; break;
                    case SIMD_ALU_MOD:   if (!b) return -1; r[dst] = a % b; break;
                    case SIMD_ALU_SDIV:  if (!b || (a == 0x8000000000000000ULL && b == UINT64_MAX)) return -1; r[dst] = (uint64_t)((int64_t)a / (int64_t)b); break;
                    case SIMD_ALU_SMOD:  if (!b || (a == 0x8000000000000000ULL && b == UINT64_MAX)) return -1; r[dst] = (uint64_t)((int64_t)a % (int64_t)b); break;
                    case SIMD_ALU_UHMUL: r[dst] = (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64); break;
                    case SIMD_ALU_SHMUL: r[dst] = (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64); break;
                    default: return -1;
                }
                pc += 1ULL;
                break;
            }
            case SIMD_OP_ALU32_IMM:
            case SIMD_OP_ALU32_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU32_IMM);
                const uint32_t a32 = (uint32_t)r[dst], b32 = is_imm ? (uint32_t)ins->imm32 : (uint32_t)r[src];
                switch ((TrjittSimdAluOp)ins->subop) {
                    case SIMD_ALU_ADD: { uint32_t v = a32 + b32; r[dst] = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v; break; }
                    case SIMD_ALU_SUB: { uint32_t v = (is_imm && swap_sub) ? (b32 - a32) : (a32 - b32); r[dst] = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v; break; }
                    case SIMD_ALU_MUL: { uint32_t v = a32 * b32; r[dst] = pqr ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v; break; }
                    case SIMD_ALU_OR:   r[dst] = (uint64_t)(a32 | b32); break;
                    case SIMD_ALU_AND:  r[dst] = (uint64_t)(a32 & b32); break;
                    case SIMD_ALU_XOR:  r[dst] = (uint64_t)(a32 ^ b32); break;
                    case SIMD_ALU_MOV:  r[dst] = (!is_imm && explicit_sext) ? (uint64_t)(int64_t)(int32_t)b32 : (uint64_t)b32; break;
                    case SIMD_ALU_NEG:  r[dst] = (uint64_t)(uint32_t)(0U - a32); break;
                    case SIMD_ALU_LSH:  r[dst] = (uint64_t)(a32 << (b32 & 31U)); break;
                    case SIMD_ALU_RSH:  r[dst] = (uint64_t)(a32 >> (b32 & 31U)); break;
                    case SIMD_ALU_ARSH: r[dst] = (uint64_t)(uint32_t)((int32_t)a32 >> (b32 & 31U)); break;
                    case SIMD_ALU_DIV:  if (!b32) return -1; r[dst] = (uint64_t)(a32 / b32); break;
                    case SIMD_ALU_MOD:  if (!b32) return -1; r[dst] = (uint64_t)(a32 % b32); break;
                    case SIMD_ALU_SDIV: if (!b32 || (a32 == 0x80000000U && b32 == UINT32_MAX)) return -1; r[dst] = (uint64_t)(uint32_t)((int32_t)a32 / (int32_t)b32); break;
                    case SIMD_ALU_SMOD: if (!b32 || (a32 == 0x80000000U && b32 == UINT32_MAX)) return -1; r[dst] = (uint64_t)(uint32_t)((int32_t)a32 % (int32_t)b32); break;
                    default: return -1;
                }
                pc += 1ULL;
                break;
            }
            case SIMD_OP_LDDW: r[dst] = ins->imm64; pc += 2ULL; break;
            case SIMD_OP_ENDIAN: {
                const uint64_t x = r[dst];
                switch (ins->subop) {
                    case SIMD_END_LE16: r[dst] = x & 0xFFFFULL; break;
                    case SIMD_END_LE32: r[dst] = x & 0xFFFFFFFFULL; break;
                    case SIMD_END_LE64: break;
                    case SIMD_END_BE16: r[dst] = (uint64_t)__builtin_bswap16((uint16_t)x); break;
                    case SIMD_END_BE32: r[dst] = (uint64_t)__builtin_bswap32((uint32_t)x); break;
                    case SIMD_END_BE64: r[dst] = __builtin_bswap64(x); break;
                    default: break;
                }
                pc += 1ULL;
                break;
            }
            case SIMD_OP_LDX: {
                const uint32_t w = ins->subop;
                const uint64_t va = r[src] + (uint64_t)(int64_t)ins->off;
                uint64_t v = 0ULL;
                if (va >= k->own_lo && va < FX_MM_HEAP) {
                    const uint64_t o = va - k->own_lo;
                    if (o + w > FX_REPLAY_BYTES) return -1;
                    if (prog->enable_stack_frame_gaps && fx_leaves_frame(prog, va, w)) return -1;
                    for (uint32_t b = 0U; b < w; b++) if (R->gen[o + b] != gen) return -1;
                    memcpy(&v, R->mem + o, w);
                } else if (va >= FX_MM_STACK) {
                    uint32_t j = 0U;
                    /* a cell the callee stored itself reads back; otherwise it is a recorded input */
                    for (; j < k->n_out; j++) if (k->out[j].va == va && k->out[j].width == w && (wrote >> j) & 1U) break;
                    if (j < k->n_out) v = out[j];
                    else {
                        for (j = 0U; j < k->n_in; j++) if (k->in[j].va == va && k->in[j].width == w) break;
                        if (j == k->n_in) return -1;
                        v = in[j];
                    }
                } else {
                    if (va < ro_base || va - ro_base + w > prog->rodata_len || !prog->rodata_owned) return -1;
                    memcpy(&v, prog->rodata_owned + (va - ro_base), w);
                }
                r[dst] = v;
                pc += 1ULL;
                break;
            }
            case SIMD_OP_STX:
            case SIMD_OP_ST_IMM: {
                const uint32_t w = ins->subop;
                const uint64_t va = r[dst] + (uint64_t)(int64_t)ins->off;
                const uint64_t v = (ins->kind == SIMD_OP_ST_IMM) ? ins->imm64 : r[src];
                if (va >= k->own_lo && va < FX_MM_HEAP) {
                    const uint64_t o = va - k->own_lo;
                    if (o + w > FX_REPLAY_BYTES) return -1;
                    if (prog->enable_stack_frame_gaps && fx_leaves_frame(prog, va, w)) return -1;
                    memcpy(R->mem + o, &v, w);
                    for (uint32_t b = 0U; b < w; b++) R->gen[o + b] = gen;
                } else {
                    uint32_t j = 0U;
                    if (va < FX_MM_STACK) return -1;
                    for (; j < k->n_out; j++) if (k->out[j].va == va && k->out[j].width == w) break;
                    if (j == k->n_out) return -1;
                    out[j] = (w == 8U) ? v : (v & ((1ULL << (8U * w)) - 1ULL));
                    wrote |= 1U << j;
                }
                pc += 1ULL;
                break;
            }
            case SIMD_OP_JA: pc = (uint64_t)((int64_t)pc + 1LL + (int64_t)ins->off); break;
            case SIMD_OP_JCC64_IMM: case SIMD_OP_JCC64_REG: case SIMD_OP_JCC32_IMM: case SIMD_OP_JCC32_REG: {
                const int is_64  = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG);
                const int is_imm = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC32_IMM);
                const uint64_t a = r[dst], b = is_imm ? ins->imm64 : r[src];
                int tk;
                if (is_64) {
                    switch (ins->subop) {
                        case SIMD_COND_EQ: tk = a == b; break;  case SIMD_COND_GT: tk = a > b; break;
                        case SIMD_COND_GE: tk = a >= b; break;  case SIMD_COND_SET: tk = (a & b) != 0ULL; break;
                        case SIMD_COND_NE: tk = a != b; break;  case SIMD_COND_SGT: tk = (int64_t)a > (int64_t)b; break;
                        case SIMD_COND_SGE: tk = (int64_t)a >= (int64_t)b; break; case SIMD_COND_LT: tk = a < b; break;
                        case SIMD_COND_LE: tk = a <= b; break;  case SIMD_COND_SLT: tk = (int64_t)a < (int64_t)b; break;
                        case SIMD_COND_SLE: tk = (int64_t)a <= (int64_t)b; break; default: tk = 0; break;
                    }
                } else {
                    const uint32_t x = (uint32_t)a, y = (uint32_t)b;
                    switch (ins->subop) {
                        case SIMD_COND_EQ: tk = x == y; break;  case SIMD_COND_GT: tk = x > y; break;
                        case SIMD_COND_GE: tk = x >= y; break;  case SIMD_COND_SET: tk = (x & y) != 0U; break;
                        case SIMD_COND_NE: tk = x != y; break;  case SIMD_COND_SGT: tk = (int32_t)x > (int32_t)y; break;
                        case SIMD_COND_SGE: tk = (int32_t)x >= (int32_t)y; break; case SIMD_COND_LT: tk = x < y; break;
                        case SIMD_COND_LE: tk = x <= y; break;  case SIMD_COND_SLT: tk = (int32_t)x < (int32_t)y; break;
                        case SIMD_COND_SLE: tk = (int32_t)x <= (int32_t)y; break; default: tk = 0; break;
                    }
                }
                if (tk && fx_skips_division(prog, pc)) return -1;
                pc = tk ? (uint64_t)((int64_t)pc + 1LL + (int64_t)ins->off) : pc + 1ULL;
                break;
            }
            case SIMD_OP_CALL_IMM: {
                const uint64_t tgt = (uint64_t)ins->hash;
                if (tgt >= prog->num_slots || insns[tgt].kind == SIMD_OP_LDDW_HI || depth >= 23U) return -1;
                fr[depth].r6 = r[6]; fr[depth].r7 = r[7]; fr[depth].r8 = r[8]; fr[depth].r9 = r[9]; fr[depth].r10 = r[10];
                fr[depth].ret = (uint32_t)(pc + 1ULL);
                depth++;
                r[10] += prog->frame_bump;
                pc = tgt;
                break;
            }
            case SIMD_OP_EXIT:
                if (depth == 0U) {
                    for (uint32_t j = k->n_out; j-- > 0U && k->out[j].va <= 5ULL;) { out[j] = r[k->out[j].va]; wrote |= 1U << j; }
                    if (wrote != ((k->n_out >= 32U) ? UINT32_MAX : ((1U << k->n_out) - 1U))) return -1;
                    *r0 = r[0];
                    return (int)steps;
                }
                depth--;
                r[6] = fr[depth].r6; r[7] = fr[depth].r7; r[8] = fr[depth].r8; r[9] = fr[depth].r9; r[10] = fr[depth].r10;
                pc = fr[depth].ret;
                break;
            default:
                return -1;
        }
    }
}
