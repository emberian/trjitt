/*
 * pool_fission.c
 * The batch engine of `pool_fission.h`: which accounts are shared, the fold from recorded paths to
 * shapes and digests, the three phases, and the fallback to full execution.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"

#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <time.h>

#define FX_MAX_PATHS   32U
#define FX_PICKS       4U
#define FX_TAPE_OPS    16384U
#define FX_TAPE_PARAMS 2048U
#define FX_TAPE_CALLS  16U
#define FX_SHAPE_NOOP  TRJITT_FISSION_NOOP
#define FX_SHAPE_NONE  TRJITT_FISSION_FALLBACK
#define FX_PARAM       0x8000U          /* operand of a tape under construction: a parameter */

static uint64_t fx_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* ---- memory that lives as long as the batch ------------------------------------------------ */

typedef struct FxChunk { struct FxChunk *next; size_t used, cap; } FxChunk;
typedef struct FxPool { FxChunk *head; } FxPool;

static void *fx_alloc(FxPool *p, size_t n) {
    n = (n + 15U) & ~(size_t)15U;
    if (!p->head || p->head->used + n > p->head->cap) {
        size_t cap = (n > (1U << 20)) ? n : (1U << 20);
        FxChunk *c = (FxChunk *)malloc(sizeof(FxChunk) + cap);
        if (!c) return NULL;
        c->next = p->head; c->used = 0U; c->cap = cap;
        p->head = c;
    }
    void *r = (uint8_t *)(p->head + 1) + p->head->used;
    p->head->used += n;
    return r;
}
static void *fx_dup(FxPool *p, const void *src, size_t n) {
    void *r = fx_alloc(p, n ? n : 1U);
    if (r && n) memcpy(r, src, n);
    return r;
}
static void fx_pool_free(FxPool *p) {
    while (p->head) { FxChunk *n = p->head->next; free(p->head); p->head = n; }
}

/* ---- batch state ---------------------------------------------------------------------------- */

typedef struct FxHot {
    uint8_t  key[32];
    uint8_t  owner[32];
    uint64_t rent_epoch;
    uint32_t lam_off, data_off, data_len;
    uint8_t  executable;
    uint8_t  detached;      /* a full execution resized, reassigned or closed it: `cur` holds it */
    TrjittSimAccountUpdate cur;
    uint8_t *cur_data;
    uint8_t  cur_owner[32];
} FxHot;

typedef struct FxPriv {
    uint8_t  key[32], owner[32];
    uint64_t lamports, data_len, rent_epoch;
    uint8_t  executable, exists;
    uint8_t *data;
} FxPriv;

typedef struct FxPatch { uint32_t priv, off, width; } FxPatch;

typedef struct FxRaw {
    uint32_t n_nodes, n_guards, n_sinks, n_calls, n_sums;
    uint32_t skip_node;
    uint64_t skip_rec;
    uint32_t n_ro;
    const TrjittSimdProgram *ro[8];
    FxNode  *nodes;
    FxGuard *guards;
    FxSink  *sinks;
    FxCall  *calls;
    FxSumEq *sums;
} FxRaw;

typedef struct FxPath {
    uint32_t     bail;
    TrjittSimErr err;
    uint64_t     units, fee, cu_room;
    FxRaw        raw;
    uint32_t     n_priv;
    FxPriv      *priv;
    /* after the fold */
    struct FxShape *sp;         /* NULL: no tape (nothing depends on shared bytes) or no usable path */
    uint32_t     usable;
    uint32_t     n_params, n_patch, n_rec;
    uint64_t    *params;
    FxPatch     *patch;
    uint32_t    *rec;           /* compute units each of the tape's calls took when recorded */
    uint32_t    *psrc;          /* per parameter: the instruction-data bytes it is (FX_PSRC), or UINT32_MAX */
    uint32_t     from;          /* the transaction it was sliced from */
    uint8_t      has_psrc;
    uint64_t     skip_rec;      /* instructions its choice-branches skipped when recorded */
    uint8_t      has_skip;      /* the tape computes that number (output 255) */
    uint32_t     hits;          /* members it held for in trial reductions: the order paths are tried in */
    uint8_t      folded;
} FxPath;

/* Transactions that name the same accounts in the same instructions and differ at most in
 * instruction-data bytes share their recorded paths: those bytes are parameters of the tapes. */
#define FX_PSRC(w, ix, off) (((uint32_t)(w) << 28) | ((uint32_t)(ix) << 12) | (uint32_t)(off))
typedef struct FxClass {
    uint32_t  rep, n_members;
    uint32_t  n_paths;
    FxPath   *path;         /* room for the batch's `max_paths` */
    uint8_t **pmask;        /* per top-level instruction: which data bytes vary among the members (NULL: none) */
    uint32_t  pick[FX_PICKS];   /* members to slice further paths from, this round */
    uint32_t  n_pick;
    uint64_t  hash;
    uint32_t  chain;
} FxClass;

typedef struct FxTx {
    uint32_t  cls;
    uint32_t  n_req;
    uint8_t (*req)[32];
    int32_t  *gid;          /* per static account: shared account index, or -1 */
    FxPath   *full;         /* result of a full execution in Phase 2 */
    uint8_t  *witness;      /* its shared accounts (lamports, data; in account order) as a trial reduction
                               showed them to it when no recorded path held */
    uint8_t   force_full;   /* Phase 3 found its compute budget exceeded on the path taken */
} FxTx;

typedef struct FxShapeCall {
    FxCall   c;             /* callee, frame, cell addresses */
    uint16_t reg[5];
    uint16_t in[FX_CALL_MAX_IN];
    uint16_t at;            /* op index of its CALLF */
    uint16_t rreg[5];       /* the same operands as values of the reduce tape */
    uint16_t rin[FX_CALL_MAX_IN];
} FxShapeCall;

typedef struct FxShape {
    uint64_t           hash;
    uint32_t           n_ops, n_params, n_calls, n_loads, n_pouts;
    TrjittFissionOp   *ops;         /* full tape; values: [params | ops] */
    FxShapeCall       *calls;
    uint32_t           members;
    uint32_t           n_ro;
    const TrjittSimdProgram *ro[8]; /* programs whose read-only data its ROLOADs read */
    const uint64_t    *first;       /* parameters of one member */
    uint8_t           *varies;
    /* the reduce tape */
    TrjittFissionShape pub;
    TrjittFissionOp   *rops;
    uint64_t          *rconsts;
    uint16_t           rsrc[TRJITT_FISSION_MAX_PARAMS];
    uint32_t           n_stores_all;
    uint64_t          *v;           /* Phase 2 scratch */
    uint32_t          *miss;        /* per operation of the reduce tape: times its guard did not hold */
    uint32_t           reducible;
    uint32_t           index;
    struct FxShape    *chain;
} FxShape;

typedef void (*FxJobFn)(TrjittFissionBatch *b, uint32_t tid);

struct TrjittFissionBatch {
    const TrjittSimSnapshot *snap;
    const TrjittSimTx       *txs;
    size_t                   n;
    TrjittFissionOptions     opt;
    TrjittSimOptions         sim;

    uint32_t   n_hot;
    FxHot     *hot;
    uint8_t  (*hot_keys)[32];
    uint8_t   *arena0, *arena, *wmap;
    size_t     arena_len;
    FxTx      *tx;
    FxClass   *cls;
    uint32_t   n_cls;
    size_t     job_n;       /* items of the running job */

    FxShape  **shapes;
    uint32_t   n_shapes, cap_shapes;
    FxShape   *bucket[1024];
    pthread_mutex_t shape_mu;

    TrjittPoolDigest      *digests;
    size_t                 n_digests, cap_digests;
    uint32_t              *digest_tx;       /* digest -> transaction */
    uint8_t               *digest_path;     /* digest -> path */
    TrjittFissionOut      *outs;
    uint64_t              *params;          /* parameter words of all digests */
    size_t                 n_params, cap_params;
    uint64_t              *out_words;
    size_t                 n_out_words, cap_out_words;
    TrjittFissionTxResult *results;
    TrjittSimAccountUpdate *changed;
    size_t                 n_changed;

    /* threads */
    uint32_t         n_threads;
    pthread_t       *threads;
    FxSlicer       **slicers;
    FxPool          *pools;         /* one per thread, and one more for the calling thread's serial work */
    pthread_mutex_t  mu;
    pthread_cond_t   cv_go, cv_done;
    FxJobFn          job;
    uint64_t         job_seq;
    uint32_t         job_left, quit;
    size_t           next;          /* atomic chunk cursor */
    uint8_t         *wgrow;         /* per thread: set when a new path stores outside `wmap` */
    int              round;
    TrjittSimWorker *full_worker;   /* native execution, for Phase 2 */
    TrjittSimResult *full_res;
    int              redo;

    TrjittFissionStats st;
    uint64_t *st_thread;            /* per thread counters: insns, tainted, sliced, native, summarized, raw nodes, raw guards */
    int       extracted, reduced, fold_invalid;
};

/* ---- shared accounts -------------------------------------------------------------------------- */

typedef struct FxKeyEnt { const uint8_t *key; uint32_t refs; uint32_t writable; } FxKeyEnt;

static inline uint64_t fx_khash(const uint8_t k[32]) {
    uint64_t h; memcpy(&h, k + 8, 8);
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32;
    return h;
}

static inline int fx_tx_writable(const TrjittSimTx *tx, uint32_t a) {
    const uint32_t ns = tx->num_required_signatures;
    return a < ns - tx->num_readonly_signed || (a >= ns && a < (uint32_t)tx->static_accounts_len - tx->num_readonly_unsigned);
}

static int fx_find_hot(TrjittFissionBatch *b) {
    size_t total = 0U;
    for (size_t i = 0U; i < b->n; i++) total += b->txs[i].static_accounts_len;
    size_t cap = 64U;
    while (cap < total * 2U) cap <<= 1;
    FxKeyEnt *tab = (FxKeyEnt *)calloc(cap, sizeof(FxKeyEnt));
    if (!tab) return -1;
    uint32_t n_hot = 0U;
    for (size_t i = 0U; i < b->n; i++) {
        const TrjittSimTx *tx = &b->txs[i];
        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            const uint8_t *k = tx->static_accounts[a];
            size_t s = (size_t)fx_khash(k) & (cap - 1U);
            while (tab[s].key && memcmp(tab[s].key, k, 32U) != 0) s = (s + 1U) & (cap - 1U);
            if (!tab[s].key) tab[s].key = k;
            const uint32_t was = (tab[s].refs >= 2U && tab[s].writable);
            tab[s].refs++;
            tab[s].writable |= (uint32_t)fx_tx_writable(tx, a);
            if (!was && tab[s].refs >= 2U && tab[s].writable) n_hot++;
        }
    }
    b->n_hot = n_hot;
    b->hot = (FxHot *)calloc(n_hot ? n_hot : 1U, sizeof(FxHot));
    b->hot_keys = (uint8_t (*)[32])calloc(n_hot ? n_hot : 1U, 32U);
    uint32_t *gid_of = (uint32_t *)calloc(cap, sizeof(uint32_t));   /* slot -> shared index + 1 */
    if (!b->hot || !b->hot_keys || !gid_of) { free(tab); free(gid_of); return -1; }
    size_t off = 0U;
    uint32_t g = 0U;
    /* in order of first appearance, so that the layout does not depend on the table */
    for (size_t i = 0U; i < b->n; i++) {
        const TrjittSimTx *tx = &b->txs[i];
        FxTx *t = &b->tx[i];
        t->gid = (int32_t *)fx_alloc(&b->pools[b->n_threads], (size_t)tx->static_accounts_len * sizeof(int32_t));
        t->req = (uint8_t (*)[32])fx_alloc(&b->pools[b->n_threads], (size_t)tx->static_accounts_len * 32U);
        if (!t->gid || !t->req) { free(tab); free(gid_of); return -1; }
        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            const uint8_t *k = tx->static_accounts[a];
            size_t s = (size_t)fx_khash(k) & (cap - 1U);
            while (memcmp(tab[s].key, k, 32U) != 0) s = (s + 1U) & (cap - 1U);
            t->gid[a] = -1;
            if (fx_tx_writable(tx, a)) memcpy(t->req[t->n_req++], k, 32U);
            if (!(tab[s].refs >= 2U && tab[s].writable)) continue;
            if (!gid_of[s]) {
                FxHot *h = &b->hot[g];
                TrjittSimAccountView v;
                memset(&v, 0, sizeof(v));
                memcpy(h->key, k, 32U);
                memcpy(b->hot_keys[g], k, 32U);
                if (trjitt_sim_snapshot_get_account(b->snap, k, &v) == 0) {
                    memcpy(h->owner, v.owner, 32U);
                    h->rent_epoch = v.rent_epoch; h->executable = v.executable;
                    h->data_len = (uint32_t)v.data_len;
                } else {
                    h->rent_epoch = UINT64_MAX;
                }
                h->lam_off = (uint32_t)off; h->data_off = (uint32_t)off + 8U;
                off += 8U + (((size_t)h->data_len + 7U) & ~(size_t)7U);
                gid_of[s] = ++g;
            }
            t->gid[a] = (int32_t)gid_of[s] - 1;
        }
    }
    b->arena_len = off;
    b->arena0 = (uint8_t *)calloc(off + 64U, 1U);
    b->arena  = (uint8_t *)calloc(off + 64U, 1U);
    b->wmap   = (uint8_t *)calloc(off + 64U, 1U);
    free(tab); free(gid_of);
    if (!b->arena0 || !b->arena || !b->wmap) return -1;
    for (uint32_t i = 0U; i < n_hot; i++) {
        TrjittSimAccountView v;
        if (trjitt_sim_snapshot_get_account(b->snap, b->hot[i].key, &v) != 0) continue;
        memcpy(b->arena0 + b->hot[i].lam_off, &v.lamports, 8U);
        if (v.data_len) memcpy(b->arena0 + b->hot[i].data_off, v.data, (size_t)v.data_len);
    }
    b->st.n_hot = n_hot;
    b->st.hot_bytes = off;
    return 0;
}

/* ---- classes ------------------------------------------------------------------------------------ */

static const uint8_t FX_COMPUTE_BUDGET[32] = { 3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231,
                                               188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0 };
static const uint8_t FX_SYSTEM[32] = { 0 };

/* The bytes of instruction `ix` that may be parameters: all of a program's instruction data,
 * the amount of a System transfer or account creation, nothing of a ComputeBudget request. */
static void fx_param_range(const TrjittSimTx *tx, uint32_t ix, uint32_t *lo, uint32_t *hi) {
    const TrjittSimCompiledIx *c = &tx->instructions[ix];
    const uint8_t *prog = tx->static_accounts[c->program_id_index % tx->static_accounts_len];
    *lo = 0U; *hi = 0U;
    if (c->program_id_index >= tx->static_accounts_len || memcmp(prog, FX_COMPUTE_BUDGET, 32U) == 0) return;
    if (memcmp(prog, FX_SYSTEM, 32U) == 0) {
        uint32_t op = 0xFFFFFFFFU;
        if (c->data_len >= 12U) memcpy(&op, c->data, 4U);
        if (op == 0U || op == 2U) { *lo = 4U; *hi = 12U; }
        return;
    }
    *hi = (c->data_len < 4096U) ? c->data_len : 0U;
}

static int fx_same_skeleton(const TrjittSimTx *a, const TrjittSimTx *b) {
    if (a->num_required_signatures != b->num_required_signatures || a->num_readonly_signed != b->num_readonly_signed ||
        a->num_readonly_unsigned != b->num_readonly_unsigned || a->static_accounts_len != b->static_accounts_len ||
        a->instructions_len != b->instructions_len || a->address_table_lookups_len || b->address_table_lookups_len ||
        memcmp(a->static_accounts, b->static_accounts, (size_t)a->static_accounts_len * 32U) != 0) return 0;
    for (uint32_t i = 0U; i < a->instructions_len; i++) {
        const TrjittSimCompiledIx *x = &a->instructions[i], *y = &b->instructions[i];
        uint32_t lo, hi;
        if (x->program_id_index != y->program_id_index || x->accounts_len != y->accounts_len || x->data_len != y->data_len ||
            (x->accounts_len && memcmp(x->accounts, y->accounts, x->accounts_len) != 0)) return 0;
        fx_param_range(a, i, &lo, &hi);
        if (lo && memcmp(x->data, y->data, lo) != 0) return 0;
        if (hi < x->data_len && memcmp(x->data + hi, y->data + hi, x->data_len - hi) != 0) return 0;
    }
    return 1;
}

static uint64_t fx_skeleton_hash(const TrjittSimTx *tx) {
    uint64_t h = 0xCBF29CE484222325ULL ^ ((uint64_t)tx->static_accounts_len << 32) ^ tx->instructions_len;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        uint64_t w[4];
        memcpy(w, tx->static_accounts[a], 32U);
        for (int k = 0; k < 4; k++) { h = (h ^ w[k]) * 0x100000001B3ULL; h ^= h >> 31; }
    }
    for (uint32_t i = 0U; i < tx->instructions_len; i++) {
        const TrjittSimCompiledIx *c = &tx->instructions[i];
        h = (h ^ (((uint64_t)c->program_id_index << 40) | ((uint64_t)c->accounts_len << 20) | c->data_len)) * 0x100000001B3ULL;
        for (uint32_t k = 0U; k < c->accounts_len; k++) h = (h ^ c->accounts[k]) * 0x100000001B3ULL;
    }
    return h ^ (h >> 29);
}

static int fx_find_classes(TrjittFissionBatch *b) {
    FxPool *pool = &b->pools[b->n_threads];
    size_t cap = 64U;
    while (cap < b->n * 2U) cap <<= 1;
    uint32_t *tab = (uint32_t *)calloc(cap, sizeof(uint32_t));      /* class index + 1 */
    b->cls = (FxClass *)calloc(b->n ? b->n : 1U, sizeof(FxClass));
    if (!tab || !b->cls) { free(tab); return -1; }
    for (size_t i = 0U; i < b->n; i++) {
        const TrjittSimTx *tx = &b->txs[i];
        const int alone = tx->address_table_lookups_len != 0U || tx->static_accounts_len >= FX_PARAM_ACCT || tx->instructions_len > 255U;
        const uint64_t h = fx_skeleton_hash(tx);
        size_t s = (size_t)h & (cap - 1U);
        uint32_t ci = UINT32_MAX;
        while (!alone && tab[s]) {
            FxClass *c = &b->cls[tab[s] - 1U];
            if (c->hash == h && fx_same_skeleton(&b->txs[c->rep], tx)) { ci = tab[s] - 1U; break; }
            s = (s + 1U) & (cap - 1U);
        }
        if (ci == UINT32_MAX) {
            ci = b->n_cls++;
            FxClass *c = &b->cls[ci];
            c->rep = (uint32_t)i; c->hash = h;
            c->path = (FxPath *)fx_alloc(pool, (size_t)b->opt.max_paths * sizeof(FxPath));
            if (!c->path) { free(tab); return -1; }
            if (!alone) tab[s] = ci + 1U;
        }
        FxClass *c = &b->cls[ci];
        c->n_members++;
        b->tx[i].cls = ci;
        if ((uint32_t)i == c->rep) continue;
        /* bytes in which this member differs from the first are parameters */
        const TrjittSimTx *r = &b->txs[c->rep];
        for (uint32_t x = 0U; x < tx->instructions_len; x++) {
            uint32_t lo, hi;
            fx_param_range(tx, x, &lo, &hi);
            for (uint32_t k = lo; k < hi; k++) {
                if (tx->instructions[x].data[k] == r->instructions[x].data[k]) continue;
                if (!c->pmask) {
                    c->pmask = (uint8_t **)fx_alloc(pool, (size_t)tx->instructions_len * sizeof(uint8_t *));
                    if (!c->pmask) { free(tab); return -1; }
                    memset(c->pmask, 0, (size_t)tx->instructions_len * sizeof(uint8_t *));
                }
                if (!c->pmask[x]) {
                    c->pmask[x] = (uint8_t *)fx_alloc(pool, (size_t)tx->instructions[x].data_len + 1U);
                    if (!c->pmask[x]) { free(tab); return -1; }
                    memset(c->pmask[x], 0, (size_t)tx->instructions[x].data_len + 1U);
                }
                c->pmask[x][k] = 1U;
            }
        }
    }
    free(tab);
    return 0;
}

static inline uint64_t fx_read_p(const TrjittSimTx *tx, uint32_t src) {
    const uint32_t w = src >> 28, ix = (src >> 12) & 0xFFFFU, off = src & 0xFFFU;
    uint64_t v = 0ULL;
    memcpy(&v, tx->instructions[ix].data + off, w);
    return v;
}

/* The shared accounts of transaction `i` as the engine takes them, reading `arena`. */
static uint32_t fx_state_of(const TrjittFissionBatch *b, size_t i, const uint8_t *arena, TrjittSimAccountUpdate *st) {
    const TrjittSimTx *tx = &b->txs[i];
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const int32_t g = b->tx[i].gid[a];
        if (g < 0) continue;
        const FxHot *h = &b->hot[g];
        if (h->detached) { st[n++] = h->cur; continue; }
        TrjittSimAccountUpdate *u = &st[n++];
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, arena + h->lam_off, 8U);
        u->data = arena + h->data_off; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
    }
    return n;
}

/* ---- threads ------------------------------------------------------------------------------------- */

typedef struct FxThreadArg { TrjittFissionBatch *b; uint32_t tid; } FxThreadArg;

static void *fx_thread_main(void *p) {
    FxThreadArg *ta = (FxThreadArg *)p;
    TrjittFissionBatch *b = ta->b;
    const uint32_t tid = ta->tid;
    free(ta);
    uint64_t seen = 0ULL;
    for (;;) {
        pthread_mutex_lock(&b->mu);
        while (!b->quit && b->job_seq == seen) pthread_cond_wait(&b->cv_go, &b->mu);
        if (b->quit) { pthread_mutex_unlock(&b->mu); return NULL; }
        seen = b->job_seq;
        FxJobFn fn = b->job;
        pthread_mutex_unlock(&b->mu);
        fn(b, tid);
        pthread_mutex_lock(&b->mu);
        if (--b->job_left == 0U) pthread_cond_signal(&b->cv_done);
        pthread_mutex_unlock(&b->mu);
    }
}

/* Run `fn` on every thread (the caller is thread 0) and wait. */
static void fx_run_job(TrjittFissionBatch *b, FxJobFn fn, size_t items) {
    __atomic_store_n(&b->next, 0U, __ATOMIC_RELAXED);
    b->job_n = items;
    if (b->n_threads > 1U) {
        pthread_mutex_lock(&b->mu);
        b->job = fn; b->job_left = b->n_threads - 1U; b->job_seq++;
        pthread_cond_broadcast(&b->cv_go);
        pthread_mutex_unlock(&b->mu);
    }
    fn(b, 0U);
    if (b->n_threads > 1U) {
        pthread_mutex_lock(&b->mu);
        while (b->job_left) pthread_cond_wait(&b->cv_done, &b->mu);
        pthread_mutex_unlock(&b->mu);
    }
}

static inline size_t fx_take(TrjittFissionBatch *b, size_t chunk, size_t *end) {
    size_t at = __atomic_fetch_add(&b->next, chunk, __ATOMIC_RELAXED);
    *end = (at + chunk < b->job_n) ? at + chunk : b->job_n;
    return at;
}

/* ---- Phase 1: slicing ------------------------------------------------------------------------------ */

/* Keep what the fold needs of a raw path: the nodes its guards and sinks reach. */
static int fx_keep_raw(FxPool *pool, const FxRawPath *rp, FxRaw *out) {
    uint32_t *map = (uint32_t *)calloc((size_t)rp->n_nodes + 2U, sizeof(uint32_t));
    if (!map) return -1;
    #define MARK(o) do { if ((o).node) map[(o).node] = 1U; } while (0)
    for (uint32_t i = 0U; i < rp->n_guards; i++) map[rp->guards[i].node] = 1U;
    for (uint32_t i = 0U; i < rp->n_sinks; i++) MARK(rp->sinks[i].v);
    if (rp->skip_node) map[rp->skip_node] = 1U;
    for (uint32_t i = rp->n_nodes; i >= 2U; i--) {
        if (!map[i]) continue;
        const FxNode *n = &rp->nodes[i];
        if (n->op == TRJITT_FX_LOAD) continue;
        if (n->op == TRJITT_FX_CALLF) {
            const FxCall *k = &rp->calls[n->x];
            for (uint32_t j = 0U; j < 5U; j++) MARK(k->reg[j]);
            for (uint32_t j = 0U; j < k->n_in; j++) MARK(k->in[j].v);
            continue;
        }
        if (n->op == TRJITT_FX_ACCEQ) {
            const FxSumEq *se = &rp->sums[n->x];
            for (uint32_t j = 0U; j < se->n_a; j++) MARK(se->a[j]);
            for (uint32_t j = 0U; j < se->n_b; j++) MARK(se->b[j]);
            continue;
        }
        if (n->a) map[n->a] = 1U;
        if (n->b) map[n->b] = 1U;
    }
    /* every call of the path costs compute units whether or not its values are used */
    for (uint32_t i = 2U; i <= rp->n_nodes; i++) {
        const FxNode *n = &rp->nodes[i];
        if (n->op == TRJITT_FX_CALLF || (n->op == TRJITT_FX_CALLOUT && n->aux == 0xFFU)) map[i] = 1U;
    }
    for (uint32_t i = rp->n_nodes; i >= 2U; i--) {
        const FxNode *n = &rp->nodes[i];
        if (!map[i]) continue;
        if (n->op == TRJITT_FX_CALLF) {
            const FxCall *k = &rp->calls[n->x];
            for (uint32_t j = 0U; j < 5U; j++) MARK(k->reg[j]);
            for (uint32_t j = 0U; j < k->n_in; j++) MARK(k->in[j].v);
        } else if (n->op != TRJITT_FX_LOAD && n->op != TRJITT_FX_ACCEQ) {
            if (n->a) map[n->a] = 1U;
            if (n->b) map[n->b] = 1U;
        }
    }
    #undef MARK
    uint32_t kept = 0U;
    for (uint32_t i = 2U; i <= rp->n_nodes; i++) if (map[i]) map[i] = ++kept;
    memset(out, 0, sizeof(*out));
    out->nodes  = (FxNode *)fx_alloc(pool, ((size_t)kept + 1U) * sizeof(FxNode));
    out->guards = (FxGuard *)fx_alloc(pool, ((size_t)rp->n_guards + 1U) * sizeof(FxGuard));
    out->sinks  = (FxSink *)fx_alloc(pool, ((size_t)rp->n_sinks + 1U) * sizeof(FxSink));
    out->calls  = (FxCall *)fx_alloc(pool, ((size_t)rp->n_calls + 1U) * sizeof(FxCall));
    out->sums   = (FxSumEq *)fx_alloc(pool, ((size_t)rp->n_sums + 1U) * sizeof(FxSumEq));
    if (!out->nodes || !out->guards || !out->sinks || !out->calls || !out->sums) { free(map); return -1; }
    #define REMAP(o) do { if ((o).node) (o).node = map[(o).node]; } while (0)
    for (uint32_t i = 2U; i <= rp->n_nodes; i++) {
        if (!map[i]) continue;
        FxNode *n = &out->nodes[map[i]];
        *n = rp->nodes[i];
        if (n->op != TRJITT_FX_LOAD) { if (n->a) n->a = map[n->a]; if (n->b) n->b = map[n->b]; }
    }
    out->n_nodes = kept;
    for (uint32_t i = 0U; i < rp->n_guards; i++) { out->guards[i] = rp->guards[i]; out->guards[i].node = map[rp->guards[i].node]; }
    out->n_guards = rp->n_guards;
    for (uint32_t i = 0U; i < rp->n_sinks; i++) { out->sinks[i] = rp->sinks[i]; REMAP(out->sinks[i].v); }
    out->n_sinks = rp->n_sinks;
    for (uint32_t i = 0U; i < rp->n_calls; i++) {
        out->calls[i] = rp->calls[i];
        for (uint32_t j = 0U; j < 5U; j++) REMAP(out->calls[i].reg[j]);
        for (uint32_t j = 0U; j < out->calls[i].n_in; j++) REMAP(out->calls[i].in[j].v);
    }
    out->n_calls = rp->n_calls;
    for (uint32_t i = 0U; i < rp->n_sums; i++) {
        const FxSumEq *se = &rp->sums[i];
        FxSumEq *d = &out->sums[i];
        d->n_a = se->n_a; d->n_b = se->n_b;
        d->a = (FxOpnd *)fx_dup(pool, se->a, (size_t)se->n_a * sizeof(FxOpnd));
        d->b = (FxOpnd *)fx_dup(pool, se->b, (size_t)se->n_b * sizeof(FxOpnd));
        if (!d->a || !d->b) { free(map); return -1; }
        for (uint32_t j = 0U; j < d->n_a; j++) REMAP(d->a[j]);
        for (uint32_t j = 0U; j < d->n_b; j++) REMAP(d->b[j]);
    }
    out->n_sums = rp->n_sums;
    out->skip_node = rp->skip_node ? map[rp->skip_node] : 0U;
    out->skip_rec = rp->skip_rec;
    out->n_ro = rp->n_ro;
    for (uint32_t i = 0U; i < rp->n_ro && i < 8U; i++) out->ro[i] = rp->ro[i];
    #undef REMAP
    free(map);
    return 0;
}

/* The post images of the accounts only this transaction may change. */
static int fx_keep_priv(const TrjittFissionBatch *b, FxPool *pool, size_t i, const TrjittSimResult *res, FxPath *p) {
    const TrjittSimTx *tx = &b->txs[i];
    p->priv = (FxPriv *)fx_alloc(pool, ((size_t)res->post_account_count + 1U) * sizeof(FxPriv));
    if (!p->priv) return -1;
    p->n_priv = 0U;
    for (uint32_t q = 0U; q < res->post_account_count; q++) {
        const TrjittSimAccountPost *pa = &res->post_accounts[q];
        int shared = 0;
        for (uint32_t a = 0U; a < tx->static_accounts_len && !shared; a++) {
            shared = (b->tx[i].gid[a] >= 0 && memcmp(tx->static_accounts[a], pa->pubkey, 32U) == 0);
        }
        if (shared) continue;
        FxPriv *pv = &p->priv[p->n_priv++];
        memset(pv, 0, sizeof(*pv));
        memcpy(pv->key, pa->pubkey, 32U);
        pv->exists = pa->exists;
        if (!pa->exists) continue;
        memcpy(pv->owner, pa->owner, 32U);
        pv->lamports = pa->lamports; pv->data_len = pa->data_len; pv->rent_epoch = pa->rent_epoch;
        pv->executable = pa->executable;
        pv->data = (uint8_t *)fx_dup(pool, pa->data, (size_t)pa->data_len);
        if (!pv->data) return -1;
    }
    return 0;
}

/* A transaction's shared accounts from its packed witness. */
static uint32_t fx_state_of_witness(const TrjittFissionBatch *b, size_t i, const uint8_t *wit, TrjittSimAccountUpdate *st) {
    const TrjittSimTx *tx = &b->txs[i];
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const int32_t g = b->tx[i].gid[a];
        if (g < 0) continue;
        const FxHot *h = &b->hot[g];
        TrjittSimAccountUpdate *u = &st[n++];
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, wit, 8U);
        u->data = wit + 8U; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
        wit += 8U + h->data_len;
    }
    return n;
}

static void fx_slice_one(TrjittFissionBatch *b, uint32_t tid, size_t i, const uint8_t *wit) {
    FxTx *t = &b->tx[i];
    FxClass *cl = &b->cls[t->cls];
    FxPath *p = &cl->path[cl->n_paths];
    FxRawPath rp;
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    const uint32_t n_st = wit ? fx_state_of_witness(b, i, wit, st) : 0U;
    memset(p, 0, sizeof(*p));
    p->from = (uint32_t)i;
    if (fx_slice_tx(b->slicers[tid], &b->txs[i], &b->sim, st, n_st, (const uint8_t (*)[32])t->req, t->n_req,
                    (const uint8_t *const *)cl->pmask, &rp) != 0) {
        p->bail = TRJITT_FISSION_BAIL_ENGINE;
        cl->n_paths++;
        return;
    }
    uint64_t *c = &b->st_thread[(size_t)tid * 8U];
    c[0] += rp.insns; c[1] += rp.tainted_insns; c[2] += rp.sliced_frames; c[3] += rp.native_frames;
    c[4] += rp.n_calls; c[5] += rp.n_nodes; c[6] += rp.n_guards;
    p->bail = rp.bail; p->err = rp.err; p->units = rp.units; p->fee = rp.fee;
    p->cu_room = (rp.cu_limit > rp.units) ? rp.cu_limit - rp.units : 0ULL;
    if (!p->bail) {
        /* a shared account must come out with the owner, length and flags it had */
        const uint8_t *w = wit;
        for (uint32_t a = 0U; a < b->txs[i].static_accounts_len && !p->bail; a++) {
            const int32_t g = t->gid[a];
            if (g < 0) continue;
            const FxHot *h = &b->hot[g];
            uint64_t lam0;
            memcpy(&lam0, wit ? w : b->arena0 + h->lam_off, 8U);
            if (wit) w += 8U + h->data_len;
            for (uint32_t q = 0U; q < rp.res->post_account_count; q++) {
                const TrjittSimAccountPost *pa = &rp.res->post_accounts[q];
                if (memcmp(b->txs[i].static_accounts[a], pa->pubkey, 32U) != 0) continue;
                const int was = (lam0 != 0ULL || h->executable);
                if ((int)pa->exists != was ||
                    (pa->exists && (pa->data_len != h->data_len || memcmp(pa->owner, h->owner, 32U) != 0 || pa->executable != h->executable))) {
                    p->bail = TRJITT_FISSION_BAIL_HOT_META;
                }
                break;
            }
        }
    }
    if (!p->bail && (fx_keep_raw(&b->pools[tid], &rp, &p->raw) != 0 || fx_keep_priv(b, &b->pools[tid], i, rp.res, p) != 0)) {
        p->bail = TRJITT_FISSION_BAIL_TAPE;
    }
    if (!p->bail) {
        for (uint32_t s = 0U; s < p->raw.n_sinks; s++) {
            const FxSink *k = &p->raw.sinks[s];
            if (!k->hot) continue;
            const FxHot *h = &b->hot[t->gid[k->acct]];
            const uint32_t at = (k->off >= FX_LOAD_LAMPORTS) ? h->lam_off + (k->off - FX_LOAD_LAMPORTS) : h->data_off + k->off;
            for (uint32_t w2 = 0U; w2 < k->width; w2++) {
                /* a constant that is the byte's value at the start of the batch changes nothing; a
                 * byte only ever stored to like that stays out of the written set */
                if (!k->v.node && (uint8_t)(k->v.val >> (8U * w2)) == b->arena0[at + w2]) continue;
                if (!__atomic_load_n(&b->wmap[at + w2], __ATOMIC_RELAXED)) {
                    __atomic_store_n(&b->wmap[at + w2], 1U, __ATOMIC_RELAXED);
                    b->wgrow[tid] = 1U;
                }
            }
        }
    }
    cl->n_paths++;
}

/* One item per class: its first path from its first member, later ones from the member picked. */
static void fx_job_slice(TrjittFissionBatch *b, uint32_t tid) {
    for (;;) {
        size_t end, at = fx_take(b, 2U, &end);
        if (at >= b->job_n) return;
        for (size_t ci = at; ci < end; ci++) {
            FxClass *c = &b->cls[ci];
            if (b->round == 0) fx_slice_one(b, tid, c->rep, NULL);
            else for (uint32_t k = 0U; k < c->n_pick && c->n_paths < b->opt.max_paths; k++) fx_slice_one(b, tid, c->pick[k], b->tx[c->pick[k]].witness);
        }
    }
}

/* ---- the fold ----------------------------------------------------------------------------------------- */

typedef struct FxFv { uint8_t sym; uint16_t ref; uint64_t c; } FxFv;       /* a folded node */

typedef struct FxTape {
    TrjittFissionOp ops[FX_TAPE_OPS];
    uint32_t    n_ops;
    uint64_t    params[FX_TAPE_PARAMS];
    uint32_t    n_params;
    FxShapeCall calls[FX_TAPE_CALLS];
    uint32_t    n_calls, n_loads, n_pouts;
    uint32_t    cse[2048];
    uint32_t    rec[FX_TAPE_CALLS];
    uint32_t    psrc[FX_TAPE_PARAMS];
    int         has_psrc;
    uint32_t    n_ro;
    const TrjittSimdProgram *ro[8];
    FxPatch     patch[256];
    int         bad;
    int         has_skip;
} FxTape;

static uint16_t fx_tp_param(FxTape *t, uint64_t v) {
    for (uint32_t i = 0U; i < t->n_params; i++) if (t->params[i] == v && t->psrc[i] == UINT32_MAX) return (uint16_t)(FX_PARAM | i);
    if (t->n_params == FX_TAPE_PARAMS) { t->bad = TRJITT_FISSION_BAIL_PARAMS; return FX_PARAM; }
    t->params[t->n_params] = v;
    t->psrc[t->n_params] = UINT32_MAX;
    return (uint16_t)(FX_PARAM | t->n_params++);
}
/* A parameter that is bytes of the transaction's instruction data. */
static uint16_t fx_tp_param_src(FxTape *t, uint64_t v, uint32_t src) {
    for (uint32_t i = 0U; i < t->n_params; i++) if (t->psrc[i] == src) return (uint16_t)(FX_PARAM | i);
    if (t->n_params == FX_TAPE_PARAMS) { t->bad = TRJITT_FISSION_BAIL_PARAMS; return FX_PARAM; }
    t->params[t->n_params] = v;
    t->psrc[t->n_params] = src;
    t->has_psrc = 1;
    return (uint16_t)(FX_PARAM | t->n_params++);
}
static inline uint16_t fx_tp_ref(FxTape *t, FxFv v) { return v.sym ? v.ref : fx_tp_param(t, v.c); }

static uint16_t fx_tp_op(FxTape *t, uint8_t op, uint8_t aux, uint16_t a, uint16_t b, uint16_t c, uint16_t d, uint32_t imm, int cse) {
    TrjittFissionOp o = { op, aux, a, b, c, d, 0U, imm };
    uint64_t h = 0ULL;
    if (cse) {
        h = ((uint64_t)op << 56) ^ ((uint64_t)aux << 48) ^ ((uint64_t)a << 32) ^ ((uint64_t)b << 16) ^ imm ^ ((uint64_t)c << 8) ^ ((uint64_t)d << 40);
        h ^= h >> 31; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29;
        for (uint32_t probe = 0U, s = (uint32_t)h & 2047U; probe < 16U; probe++, s = (s + 1U) & 2047U) {
            if (!t->cse[s]) break;
            if (memcmp(&t->ops[t->cse[s] - 1U], &o, sizeof(o)) == 0) return (uint16_t)(t->cse[s] - 1U);
        }
    }
    if (t->n_ops >= FX_TAPE_OPS - 8U) { t->bad = TRJITT_FISSION_BAIL_TAPE; return 0U; }
    t->ops[t->n_ops] = o;
    if (cse) {
        for (uint32_t probe = 0U, s = (uint32_t)h & 2047U; probe < 16U; probe++, s = (s + 1U) & 2047U) {
            if (!t->cse[s]) { t->cse[s] = t->n_ops + 1U; break; }
        }
    }
    return (uint16_t)t->n_ops++;
}

static inline int fx_in_w(const TrjittFissionBatch *b, uint32_t at, uint32_t w) {
    for (uint32_t k = 0U; k < w; k++) if (b->wmap[at + k]) return 1;
    return 0;
}

/* Fold a recorded path against the bytes the batch never stores to. */
static void fx_fold_path(TrjittFissionBatch *b, size_t i, FxPath *p, FxTape *t, FxFv *fv) {
    const FxRaw *raw = &p->raw;
    const FxTx *tx = &b->tx[i];
    memset(t->cse, 0, sizeof(t->cse));
    t->n_ops = 0U; t->n_params = 0U; t->n_calls = 0U; t->n_loads = 0U; t->n_pouts = 0U; t->bad = 0; t->has_skip = 0; t->has_psrc = 0; t->n_ro = 0U;
    struct { uint8_t sym; uint16_t at; uint64_t r0, steps, out[FX_CALL_MAX_OUT]; } cr[64];
    if (raw->n_calls > sizeof(cr) / sizeof(cr[0])) { t->bad = TRJITT_FISSION_BAIL_TAPE; return; }

    #define OPND(o) ((o).node ? fv[(o).node] : (FxFv){ 0U, 0U, (o).val })
    for (uint32_t id = 1U; id <= raw->n_nodes && !t->bad; id++) {
        const FxNode *n = &raw->nodes[id];
        FxFv r = { 0U, 0U, 0ULL };
        if (n->op == TRJITT_FX_LOAD && n->a == FX_PARAM_ACCT) {
            /* instruction-data bytes: a parameter every member of the class fills from its own */
            const uint32_t ix = n->x >> 12, off = n->x & 0xFFFU;
            if (ix >= b->txs[i].instructions_len || off + n->aux > b->txs[i].instructions[ix].data_len) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
            r.sym = 1U;
            r.ref = fx_tp_param_src(t, n->val, FX_PSRC(n->aux, ix, off));
        } else if (n->op == TRJITT_FX_LOAD) {
            const int32_t g = (n->a < b->txs[i].static_accounts_len) ? tx->gid[n->a] : -1;
            if (g < 0) { t->bad = TRJITT_FISSION_BAIL_HOT_META; break; }
            const FxHot *h = &b->hot[g];
            const uint32_t w = n->aux;
            const uint32_t at = (n->x >= FX_LOAD_LAMPORTS) ? h->lam_off + (n->x - FX_LOAD_LAMPORTS) : h->data_off + n->x;
            if (n->x < FX_LOAD_LAMPORTS && n->x + w > h->data_len) { t->bad = TRJITT_FISSION_BAIL_HOT_META; break; }
            if (fx_in_w(b, at, w)) {
                const uint32_t before = t->n_ops;
                r.sym = 1U;
                r.ref = fx_tp_op(t, TRJITT_FX_LOAD, (uint8_t)w, 0U, 0U, 0U, 0U, at, 1);
                if (t->n_ops != before) t->ops[r.ref].d = (uint16_t)t->n_loads++;
            } else {
                memcpy(&r.c, b->arena0 + at, w);
            }
        } else if (fx_op_is_binary(n->op)) {
            FxFv x = (n->fl & FX_A_IMM) ? (FxFv){ 0U, 0U, n->imm } : fv[n->a];
            FxFv y = (n->fl & FX_B_IMM) ? (FxFv){ 0U, 0U, n->imm } : fv[n->b];
            if (!x.sym && !y.sym) r.c = fx_eval_op(n->op, x.c, y.c);
            else if (x.sym && y.sym && x.ref == y.ref &&
                     (n->op == TRJITT_FX_EQ || n->op == TRJITT_FX_LEU || n->op == TRJITT_FX_LES)) r.c = 1ULL;
            else if (x.sym && y.sym && x.ref == y.ref &&
                     (n->op == TRJITT_FX_NE || n->op == TRJITT_FX_LTU || n->op == TRJITT_FX_LTS || n->op == TRJITT_FX_SUB || n->op == TRJITT_FX_XOR)) r.c = 0ULL;
            else if (n->op == TRJITT_FX_LTU && !y.sym && y.c == 0ULL) r.c = 0ULL;      /* nothing is below zero */
            else if (n->op == TRJITT_FX_LEU && !x.sym && x.c == 0ULL) r.c = 1ULL;
            else if (n->op == TRJITT_FX_LEU && !y.sym && y.c == UINT64_MAX) r.c = 1ULL;
            else if (n->op == TRJITT_FX_LTU && !x.sym && x.c == UINT64_MAX) r.c = 0ULL;
            else {
                /* identities the byte-wise reads of a compiler leave behind */
                const int yc = !y.sym, xc = !x.sym;
                if (yc && ((n->op == TRJITT_FX_AND && y.c == UINT64_MAX) ||
                           ((n->op == TRJITT_FX_OR || n->op == TRJITT_FX_XOR || n->op == TRJITT_FX_ADD || n->op == TRJITT_FX_SUB ||
                             n->op == TRJITT_FX_SHL || n->op == TRJITT_FX_SHR || n->op == TRJITT_FX_SAR) && y.c == 0ULL) ||
                           (n->op == TRJITT_FX_MUL && y.c == 1ULL))) r = x;
                else if (xc && ((n->op == TRJITT_FX_AND && x.c == UINT64_MAX) ||
                                ((n->op == TRJITT_FX_OR || n->op == TRJITT_FX_XOR || n->op == TRJITT_FX_ADD) && x.c == 0ULL) ||
                                (n->op == TRJITT_FX_MUL && x.c == 1ULL))) r = y;
                else if ((yc && y.c == 0ULL && (n->op == TRJITT_FX_AND || n->op == TRJITT_FX_MUL)) ||
                         (xc && x.c == 0ULL && (n->op == TRJITT_FX_AND || n->op == TRJITT_FX_MUL))) r.c = 0ULL;
                else { r.sym = 1U; r.ref = fx_tp_op(t, n->op, 0U, fx_tp_ref(t, x), fx_tp_ref(t, y), 0U, 0U, 0U, 1); }
            }
        } else if (n->op == TRJITT_FX_ROLOAD) {
            const FxFv x = (n->fl & FX_A_IMM) ? (FxFv){ 0U, 0U, n->imm } : fv[n->a];
            const TrjittSimdProgram *rp = (n->x < raw->n_ro) ? raw->ro[n->x] : NULL;
            if (!rp) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
            if (!x.sym) {
                const uint64_t base = (rp->sbpf_ver == 3U) ? 0ULL : rp->rodata_vaddr;
                if (x.c < base || x.c - base + n->aux > rp->rodata_len) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                memcpy(&r.c, rp->rodata_owned + (x.c - base), n->aux);
            } else {
                uint32_t ri = 0U;
                for (; ri < t->n_ro; ri++) if (t->ro[ri] == rp) break;
                if (ri == t->n_ro) t->ro[t->n_ro++] = rp;
                r.sym = 1U;
                r.ref = fx_tp_op(t, TRJITT_FX_ROLOAD, n->aux, x.ref, 0U, 0U, 0U, ri, 1);
            }
        } else if (fx_op_is_unary(n->op)) {
            FxFv x = fv[n->a];
            if (!x.sym) r.c = fx_eval_op(n->op, x.c, 0ULL);
            else { r.sym = 1U; r.ref = fx_tp_op(t, n->op, 0U, x.ref, 0U, 0U, 0U, 0U, 1); }
        } else if (n->op == TRJITT_FX_CALLF) {
            const FxCall *k = &raw->calls[n->x];
            FxFv rg[5], in[FX_CALL_MAX_IN];
            int sym = 0;
            for (uint32_t j = 0U; j < 5U; j++) { rg[j] = OPND(k->reg[j]); sym |= rg[j].sym; }
            for (uint32_t j = 0U; j < k->n_in; j++) { in[j] = OPND(k->in[j].v); sym |= in[j].sym; }
            cr[n->x].sym = (uint8_t)sym;
            if (!sym) {
                uint64_t reg[5], inv[FX_CALL_MAX_IN];
                for (uint32_t j = 0U; j < 5U; j++) reg[j] = rg[j].c;
                for (uint32_t j = 0U; j < k->n_in; j++) inv[j] = in[j].c;
                int steps = fx_call_replay(k, reg, inv, &cr[n->x].r0, cr[n->x].out);
                if (steps < 0 || (uint32_t)steps != k->steps) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                cr[n->x].steps = (uint64_t)steps;
                r.c = cr[n->x].r0;
            } else {
                if (t->n_calls == FX_TAPE_CALLS) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                FxShapeCall *sc = &t->calls[t->n_calls];
                sc->c = *k;
                for (uint32_t j = 0U; j < 5U; j++) { sc->reg[j] = fx_tp_ref(t, rg[j]); sc->c.reg[j].node = 0U; sc->c.reg[j].val = 0ULL; }
                for (uint32_t j = 0U; j < k->n_in; j++) { sc->in[j] = fx_tp_ref(t, in[j]); sc->c.in[j].v.node = 0U; sc->c.in[j].v.val = 0ULL; }
                for (uint32_t j = 0U; j < k->n_out; j++) { sc->c.out[j].v.node = 0U; sc->c.out[j].v.val = 0ULL; }
                sc->c.r0 = 0ULL; sc->c.steps = 0U;
                r.sym = 1U;
                r.ref = fx_tp_op(t, TRJITT_FX_CALLF, (uint8_t)k->n_out, 0U, 0U, 0U, 0U, t->n_calls, 0);
                sc->at = r.ref;
                for (uint32_t j = 0U; j <= k->n_out; j++) (void)fx_tp_op(t, TRJITT_FX_CALLOUT, (uint8_t)j, r.ref, 0U, 0U, 0U, 0U, 0);
                cr[n->x].at = r.ref;
                t->rec[t->n_calls] = k->steps;
                t->n_calls++;
            }
        } else if (n->op == TRJITT_FX_CALLOUT) {
            const uint32_t ci = n->x;
            const FxCall *k = &raw->calls[ci];
            if (cr[ci].sym) { r.sym = 1U; r.ref = (uint16_t)(cr[ci].at + 1U + ((n->aux == 0xFFU) ? k->n_out : n->aux)); }
            else r.c = (n->aux == 0xFFU) ? cr[ci].steps : cr[ci].out[n->aux];
        } else if (n->op == TRJITT_FX_ACCEQ) {
            const FxSumEq *se = &raw->sums[n->x];
            int sym = 0;
            __uint128_t sa = 0, sb = 0;
            for (uint32_t j = 0U; j < se->n_a; j++) { FxFv v = OPND(se->a[j]); sym |= v.sym; if (!v.sym) sa += v.c; }
            for (uint32_t j = 0U; j < se->n_b; j++) { FxFv v = OPND(se->b[j]); sym |= v.sym; if (!v.sym) sb += v.c; }
            if (!sym) r.c = (sa == sb);
            else {
                (void)fx_tp_op(t, TRJITT_FX_ACCZ, 0U, 0U, 0U, 0U, 0U, 0U, 0);
                for (uint32_t j = 0U; j < se->n_a; j++) { FxFv v = OPND(se->a[j]); (void)fx_tp_op(t, TRJITT_FX_ACCA, 0U, fx_tp_ref(t, v), 0U, 0U, 0U, 0U, 0); }
                for (uint32_t j = 0U; j < se->n_b; j++) { FxFv v = OPND(se->b[j]); (void)fx_tp_op(t, TRJITT_FX_ACCB, 0U, fx_tp_ref(t, v), 0U, 0U, 0U, 0U, 0); }
                r.sym = 1U;
                r.ref = fx_tp_op(t, TRJITT_FX_ACCEQ, 0U, 0U, 0U, 0U, 0U, 0U, 0);
            }
        }
        fv[id] = r;
    }
    #undef OPND
    if (t->bad) return;
    for (uint32_t g = 0U; g < raw->n_guards; g++) {
        const FxFv v = fv[raw->guards[g].node];
        if (!v.sym) { if ((v.c != 0ULL) != (raw->guards[g].expect != 0U)) { t->bad = TRJITT_FISSION_BAIL_TAPE; return; } }
        else (void)fx_tp_op(t, TRJITT_FX_GUARD, (uint8_t)(raw->guards[g].expect != 0U), v.ref, 0U, 0U, 0U, 0U, 1);
    }
    for (uint32_t s = 0U; s < raw->n_sinks; s++) {
        const FxSink *k = &raw->sinks[s];
        const FxFv v = k->v.node ? fv[k->v.node] : (FxFv){ 0U, 0U, k->v.val };
        if (k->hot) {
            const FxHot *h = &b->hot[tx->gid[k->acct]];
            const uint32_t at = (k->off >= FX_LOAD_LAMPORTS) ? h->lam_off + (k->off - FX_LOAD_LAMPORTS) : h->data_off + k->off;
            if (!v.sym && !fx_in_w(b, at, k->width)) {
                /* no path of the batch changes these bytes, so this is their value already */
                uint64_t cur = 0ULL;
                memcpy(&cur, b->arena0 + at, k->width);
                if (cur != v.c) { t->bad = TRJITT_FISSION_BAIL_TAPE; return; }
                continue;
            }
            (void)fx_tp_op(t, TRJITT_FX_STORE, k->width, fx_tp_ref(t, v), 0U, 0U, 0U, at, 0);
        } else if (v.sym) {
            uint32_t pv = 0U;
            for (; pv < p->n_priv; pv++) if (memcmp(p->priv[pv].key, b->txs[i].static_accounts[k->acct], 32U) == 0) break;
            if (pv == p->n_priv || !p->priv[pv].exists || t->n_pouts == 254U) { t->bad = TRJITT_FISSION_BAIL_HOT_META; return; }
            t->patch[t->n_pouts].priv = pv; t->patch[t->n_pouts].off = k->off; t->patch[t->n_pouts].width = k->width;
            (void)fx_tp_op(t, TRJITT_FX_OUT, (uint8_t)t->n_pouts, v.ref, 0U, 0U, 0U, 0U, 0);
            t->n_pouts++;
        }
    }
    if (raw->skip_node) {
        const FxFv v = fv[raw->skip_node];
        if (v.sym) { (void)fx_tp_op(t, TRJITT_FX_OUT, 255U, v.ref, 0U, 0U, 0U, 0U, 0); t->has_skip = 1; }
        else if (v.c != raw->skip_rec) t->bad = TRJITT_FISSION_BAIL_TAPE;
    }
}

static FxShape *fx_intern(TrjittFissionBatch *b, const FxTape *t) {
    uint64_t h = 0xCBF29CE484222325ULL ^ t->n_params;
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        uint64_t w0, w1;
        memcpy(&w0, &t->ops[i], 8U); memcpy(&w1, (const uint8_t *)&t->ops[i] + 8U, 8U);
        h = (h ^ w0) * 0x100000001B3ULL; h = (h ^ w1) * 0x100000001B3ULL; h ^= h >> 29;
    }
    pthread_mutex_lock(&b->shape_mu);
    FxShape *s = b->bucket[h & 1023U];
    for (; s; s = s->chain) {
        if (s->hash != h || s->n_ops != t->n_ops || s->n_params != t->n_params || s->n_calls != t->n_calls || s->n_ro != t->n_ro) continue;
        int same = memcmp(s->ro, t->ro, (size_t)t->n_ro * sizeof(t->ro[0])) == 0;
        /* the stored tape numbers values [parameters | operations]; compare in that form */
        for (uint32_t i = 0U; i < t->n_ops && same; i++) {
            TrjittFissionOp o = t->ops[i];
            uint16_t *f[4] = { &o.a, &o.b, &o.c, &o.d };
            const int nf = (o.op == TRJITT_FX_LOAD || o.op == TRJITT_FX_CALLF) ? 0 : (o.op == TRJITT_FX_UDIVMOD128) ? 4 : 2;
            for (int q = 0; q < nf; q++) *f[q] = (*f[q] & FX_PARAM) ? (uint16_t)(*f[q] & 0x7FFFU) : (uint16_t)(*f[q] + t->n_params);
            same = memcmp(&o, &s->ops[i], sizeof(o)) == 0;
        }
        for (uint32_t c = 0U; c < t->n_calls && same; c++) {
            same = s->calls[c].c.prog == t->calls[c].c.prog && s->calls[c].c.entry_pc == t->calls[c].c.entry_pc &&
                   s->calls[c].c.r10 == t->calls[c].c.r10 && s->calls[c].c.n_in == t->calls[c].c.n_in &&
                   s->calls[c].c.n_out == t->calls[c].c.n_out &&
                   memcmp(s->calls[c].c.in, t->calls[c].c.in, sizeof(t->calls[c].c.in)) == 0 &&
                   memcmp(s->calls[c].c.out, t->calls[c].c.out, sizeof(t->calls[c].c.out)) == 0;
        }
        if (same) break;
    }
    if (!s) {
        FxPool *pool = &b->pools[b->n_threads];
        s = (FxShape *)fx_alloc(pool, sizeof(FxShape));
        if (s) {
            memset(s, 0, sizeof(*s));
            s->hash = h; s->n_ops = t->n_ops; s->n_params = t->n_params; s->n_calls = t->n_calls;
            s->n_loads = t->n_loads; s->n_pouts = t->n_pouts;
            s->n_ro = t->n_ro;
            memcpy(s->ro, t->ro, (size_t)t->n_ro * sizeof(t->ro[0]));
            s->ops = (TrjittFissionOp *)fx_dup(pool, t->ops, (size_t)t->n_ops * sizeof(TrjittFissionOp));
            s->calls = (FxShapeCall *)fx_dup(pool, t->calls, (size_t)t->n_calls * sizeof(FxShapeCall));
            s->varies = (uint8_t *)fx_alloc(pool, (size_t)t->n_params + 1U);
            if (s->ops && s->calls && s->varies) {
                for (uint32_t i = 0U; i < s->n_ops; i++) {
                    TrjittFissionOp *o = &s->ops[i];
                    uint16_t *f[4] = { &o->a, &o->b, &o->c, &o->d };
                    const int nf = (o->op == TRJITT_FX_LOAD || o->op == TRJITT_FX_CALLF) ? 0 : (o->op == TRJITT_FX_UDIVMOD128) ? 4 : 2;
                    for (int q = 0; q < nf; q++) *f[q] = (*f[q] & FX_PARAM) ? (uint16_t)(*f[q] & 0x7FFFU) : (uint16_t)(*f[q] + t->n_params);
                }
                for (uint32_t c = 0U; c < s->n_calls; c++) {
                    FxShapeCall *sc = &s->calls[c];
                    for (uint32_t j = 0U; j < 5U; j++) sc->reg[j] = (sc->reg[j] & FX_PARAM) ? (uint16_t)(sc->reg[j] & 0x7FFFU) : (uint16_t)(sc->reg[j] + t->n_params);
                    for (uint32_t j = 0U; j < sc->c.n_in; j++) sc->in[j] = (sc->in[j] & FX_PARAM) ? (uint16_t)(sc->in[j] & 0x7FFFU) : (uint16_t)(sc->in[j] + t->n_params);
                }
                if (b->n_shapes == b->cap_shapes) {
                    b->cap_shapes = b->cap_shapes ? b->cap_shapes * 2U : 64U;
                    b->shapes = (FxShape **)realloc(b->shapes, (size_t)b->cap_shapes * sizeof(FxShape *));
                }
                s->pub.hash = h;
                s->index = b->n_shapes;
                s->chain = b->bucket[h & 1023U];
                b->bucket[h & 1023U] = s;
                b->shapes[b->n_shapes++] = s;
            } else s = NULL;
        }
    }
    pthread_mutex_unlock(&b->shape_mu);
    return s;
}

static void fx_job_fold(TrjittFissionBatch *b, uint32_t tid) {
    FxTape *t = (FxTape *)malloc(sizeof(FxTape));
    FxFv *fv = (FxFv *)malloc(((size_t)1U << 16) * sizeof(FxFv));
    for (;;) {
        size_t end, at = fx_take(b, 8U, &end);
        if (at >= b->job_n || !t || !fv) break;
        for (size_t ci = at; ci < end; ci++) {
            FxClass *cl = &b->cls[ci];
            for (uint32_t k = 0U; k < cl->n_paths; k++) {
                FxPath *p = &cl->path[k];
                if (p->bail || p->folded) continue;
                p->folded = 1U; p->sp = NULL; p->usable = 0U;
                fx_fold_path(b, p->from, p, t, fv);
                /* members of a class have no account of their own, so nothing to fill in later */
                if (!t->bad && cl->n_members > 1U && (t->n_pouts || p->n_priv)) t->bad = TRJITT_FISSION_BAIL_HOT_META;
                if (t->bad) { p->bail = (uint32_t)t->bad; continue; }
                p->usable = 1U;
                p->n_params = 0U; p->n_patch = 0U; p->n_rec = 0U;
                p->skip_rec = p->raw.skip_rec; p->has_skip = (uint8_t)t->has_skip; p->has_psrc = (uint8_t)t->has_psrc;
                if (t->n_ops == 0U) continue;       /* nothing depends on shared bytes */
                FxShape *s = fx_intern(b, t);
                p->params = (uint64_t *)fx_dup(&b->pools[tid], t->params, (size_t)t->n_params * 8U);
                p->psrc = (uint32_t *)fx_dup(&b->pools[tid], t->psrc, (size_t)t->n_params * 4U);
                p->patch = (FxPatch *)fx_dup(&b->pools[tid], t->patch, (size_t)t->n_pouts * sizeof(FxPatch));
                p->rec = (uint32_t *)fx_dup(&b->pools[tid], t->rec, (size_t)t->n_calls * sizeof(uint32_t));
                if (!s || !p->params || !p->psrc || !p->patch || !p->rec) { p->bail = TRJITT_FISSION_BAIL_TAPE; p->usable = 0U; continue; }
                p->n_params = t->n_params; p->n_patch = t->n_pouts; p->n_rec = t->n_calls;
                p->sp = s;
                for (uint32_t e = 0U; e < k && p->usable; e++) {
                    const FxPath *q = &cl->path[e];
                    if (!q->usable || q->sp != s || q->n_params != p->n_params) continue;
                    int same = 1;
                    for (uint32_t x = 0U; x < p->n_params && same; x++) {
                        same = (p->psrc[x] == q->psrc[x]) && (p->psrc[x] != UINT32_MAX || p->params[x] == q->params[x]);
                    }
                    if (same) p->usable = 0U;       /* not a failure: `bail` stays 0 */
                }
            }
        }
    }
    free(t); free(fv);
}

/* ---- shapes: the reduce tape ------------------------------------------------------------------------------ */

/* The part of a shape's tape that Phase 2 needs: its guards and stores and what they depend on,
 * with the parameters that are the same in every member turned into constants. */
static int fx_build_reduce(TrjittFissionBatch *b, FxShape *s) {
    FxPool *pool = &b->pools[b->n_threads];
    const uint32_t np = s->n_params, nv = np + s->n_ops;
    uint8_t *need = (uint8_t *)calloc((size_t)nv + 1U, 1U);
    uint8_t *r0_used = (uint8_t *)calloc((size_t)s->n_calls + 1U, 1U);
    uint16_t *map = (uint16_t *)calloc((size_t)nv + 1U, sizeof(uint16_t));
    if (!need || !map || !r0_used) { free(need); free(map); free(r0_used); return -1; }
    s->reducible = 1U;
    memset(&s->pub, 0, sizeof(s->pub));
    s->pub.hash = s->hash;
    for (uint32_t i = s->n_ops; i-- > 0U;) {
        const TrjittFissionOp *o = &s->ops[i];
        const uint32_t self = np + i;
        if (o->op == TRJITT_FX_GUARD || o->op == TRJITT_FX_STORE || o->op == TRJITT_FX_LOAD) need[self] = 1U;
        if (o->op == TRJITT_FX_CALLOUT) { if (need[self]) need[o->a] = 1U; continue; }
        if (o->op == TRJITT_FX_ACCA || o->op == TRJITT_FX_ACCB || o->op == TRJITT_FX_ACCZ) {
            uint32_t j = i + 1U;                        /* part of the next ACCEQ */
            while (j < s->n_ops && s->ops[j].op != TRJITT_FX_ACCEQ) j++;
            if (j < s->n_ops && need[np + j]) need[self] = 1U;
        }
        if (!need[self]) continue;
        if (o->op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &s->calls[o->imm];
            for (uint32_t j = 0U; j < 5U; j++) need[sc->reg[j]] = 1U;
            for (uint32_t j = 0U; j < sc->c.n_in; j++) need[sc->in[j]] = 1U;
        } else if (o->op == TRJITT_FX_LOAD || o->op == TRJITT_FX_ACCZ || o->op == TRJITT_FX_ACCEQ) {
        } else if (fx_op_is_binary(o->op)) {
            need[o->a] = 1U; need[o->b] = 1U;
            for (int q = 0; q < 2; q++) {
                const uint32_t x = q ? o->b : o->a;
                if (x >= np && s->ops[x - np].op == TRJITT_FX_CALLF) r0_used[s->ops[x - np].imm] = 1U;
            }
        } else {
            need[o->a] = 1U;
            if (o->a >= np && s->ops[o->a - np].op == TRJITT_FX_CALLF) r0_used[s->ops[o->a - np].imm] = 1U;
        }
    }
    uint32_t nrp = 0U, nc = 0U, n_stores_all = 0U;
    uint64_t consts[FX_TAPE_PARAMS];
    for (uint32_t pi = 0U; pi < np && s->reducible; pi++) {
        if (!need[pi]) continue;
        if (s->varies[pi]) {
            if (nrp == TRJITT_FISSION_MAX_PARAMS) { s->reducible = 0U; break; }
            s->rsrc[nrp] = (uint16_t)pi;
            map[pi] = (uint16_t)nrp++;
        } else {
            consts[nc] = s->first[pi];
            map[pi] = (uint16_t)(0x4000U | nc++);
        }
    }
    for (uint32_t i = 0U; i < s->n_ops; i++) n_stores_all += (s->ops[i].op == TRJITT_FX_STORE);
    if (s->n_loads > TRJITT_FISSION_MAX_LOADS || n_stores_all > 64U) s->reducible = 0U;
    if (!s->reducible) { free(need); free(map); free(r0_used); return 0; }
    const uint32_t base = nrp + nc;
    for (uint32_t pi = 0U; pi < np; pi++) if (need[pi] && (map[pi] & 0x4000U)) map[pi] = (uint16_t)(nrp + (map[pi] & 0x3FFFU));
    TrjittFissionOp *rops = (TrjittFissionOp *)fx_alloc(pool, ((size_t)s->n_ops + 8U) * sizeof(TrjittFissionOp));
    if (!rops) { free(need); free(map); free(r0_used); return -1; }
    uint32_t nro = 0U, n_guards = 0U, n_stores = 0U, n_calls = 0U;
    /* A guard goes right after the value it tests, so that a path that does not hold is given up
     * early. `gnext[v]` chains the guards on value v (as op index + 1); guards on parameters and
     * constants come first. */
    uint32_t *ghead = (uint32_t *)calloc((size_t)nv + 1U, sizeof(uint32_t));
    uint32_t *gnext = (uint32_t *)calloc((size_t)s->n_ops + 1U, sizeof(uint32_t));
    if (!ghead || !gnext) { free(ghead); free(gnext); free(need); free(map); free(r0_used); return -1; }
    for (uint32_t i = s->n_ops; i-- > 0U;) {
        if (s->ops[i].op != TRJITT_FX_GUARD) continue;
        gnext[i] = ghead[s->ops[i].a];
        ghead[s->ops[i].a] = i + 1U;
    }
    #define EMIT_GUARDS(val) do {                                                             \
        for (uint32_t g_ = ghead[(val)]; g_; g_ = gnext[g_ - 1U]) {                           \
            TrjittFissionOp gr_ = s->ops[g_ - 1U];                                            \
            gr_.a = map[gr_.a];                                                               \
            rops[nro++] = gr_;                                                                \
            n_guards++;                                                                       \
        }                                                                                     \
    } while (0)
    for (uint32_t pi = 0U; pi < np; pi++) if (need[pi]) EMIT_GUARDS(pi);
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        const TrjittFissionOp *o = &s->ops[i];
        const uint32_t self = np + i;
        if (o->op == TRJITT_FX_CALLOUT || o->op == TRJITT_FX_GUARD || !need[self]) continue;
        TrjittFissionOp r = *o;
        if (o->op == TRJITT_FX_CALLF) {
            FxShapeCall *sc = &s->calls[o->imm];
            int needs_steps = need[self + 1U + sc->c.n_out];
            if (b->opt.intrinsics && sc->c.intrinsic == TRJITT_FX_UDIVMOD128 && !r0_used[o->imm] && !needs_steps) {
                uint64_t lo = UINT64_MAX;
                for (uint32_t j = 0U; j < sc->c.n_out; j++) if (sc->c.out[j].va < lo) lo = sc->c.out[j].va;
                r.op = TRJITT_FX_UDIVMOD128; r.aux = 0U; r.imm = 0U;
                r.a = map[sc->reg[1]]; r.b = map[sc->reg[2]]; r.c = map[sc->reg[3]]; r.d = map[sc->reg[4]];
                for (uint32_t j = 0U; j < sc->c.n_out; j++) map[self + 1U + j] = (uint16_t)(base + nro + ((sc->c.out[j].va - lo) >> 3));
                map[self] = (uint16_t)(base + nro);
                rops[nro++] = r;
                for (uint32_t q = 1U; q < 4U; q++) rops[nro++] = (TrjittFissionOp){ TRJITT_FX_PART, (uint8_t)q, 0U, 0U, 0U, 0U, 0U, 0U };
                for (uint32_t j = 0U; j <= sc->c.n_out; j++) EMIT_GUARDS(self + j);
            } else {
                for (uint32_t j = 0U; j < 5U; j++) sc->rreg[j] = map[sc->reg[j]];
                for (uint32_t j = 0U; j < sc->c.n_in; j++) sc->rin[j] = map[sc->in[j]];
                map[self] = (uint16_t)(base + nro);
                r.a = 0U; r.b = 0U; r.c = 0U; r.d = 0U;
                rops[nro++] = r;
                for (uint32_t j = 0U; j <= sc->c.n_out; j++) {
                    map[self + 1U + j] = (uint16_t)(base + nro);
                    rops[nro++] = (TrjittFissionOp){ TRJITT_FX_CALLOUT, (uint8_t)j, 0U, 0U, 0U, 0U, 0U, 0U };
                }
                n_calls++;
                for (uint32_t j = 0U; j <= sc->c.n_out + 1U; j++) EMIT_GUARDS(self + j);
            }
            continue;
        }
        if (o->op == TRJITT_FX_LOAD || o->op == TRJITT_FX_ACCZ || o->op == TRJITT_FX_ACCEQ) {
        } else if (fx_op_is_binary(o->op)) { r.a = map[o->a]; r.b = map[o->b]; }
        else r.a = map[o->a];
        n_stores += (o->op == TRJITT_FX_STORE);
        n_calls += (o->op == TRJITT_FX_ROLOAD);
        map[self] = (uint16_t)(base + nro);
        rops[nro++] = r;
        EMIT_GUARDS(self);
    }
    #undef EMIT_GUARDS
    free(ghead); free(gnext);
    s->rops = rops;
    s->rconsts = (uint64_t *)fx_dup(pool, consts, (size_t)nc * 8U);
    s->v = (uint64_t *)fx_alloc(pool, ((size_t)base + nro + 8U) * 8U);
    s->miss = (uint32_t *)fx_alloc(pool, ((size_t)nro + 8U) * 4U);
    free(need); free(map); free(r0_used);
    if (!s->rconsts || !s->v || !s->miss) return -1;
    memset(s->miss, 0, ((size_t)nro + 8U) * 4U);
    memcpy(s->v + nrp, consts, (size_t)nc * 8U);
    s->pub.n_params = nrp; s->pub.n_consts = nc; s->pub.n_ops = nro; s->pub.n_values = base + nro;
    s->pub.n_guards = n_guards; s->pub.n_stores = n_stores; s->pub.n_outs = s->n_loads; s->pub.n_calls = n_calls;
    s->pub.n_loads = s->n_loads; s->pub.klass = TRJITT_FISSION_CLASS_SERIAL;
    s->pub.members = s->members; s->pub.ops = rops; s->pub.consts = s->rconsts;
    return 0;
}

/* After a fold: which parameters vary within each shape, the reduce tapes, the digests. */
static int fx_finalize(TrjittFissionBatch *b) {
    for (uint32_t i = 0U; i < b->n_shapes; i++) {
        FxShape *s = b->shapes[i];
        s->members = 0U; s->first = NULL;
        memset(s->varies, 0, (size_t)s->n_params + 1U);
    }
    size_t n_dig = b->n;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *cl = &b->cls[ci];
        for (uint32_t k = 0U; k < cl->n_paths; k++) {
            FxPath *p = &cl->path[k];
            if (!p->usable || !p->sp) continue;
            FxShape *s = p->sp;
            if (!s->first) s->first = p->params;
            else for (uint32_t q = 0U; q < s->n_params; q++) s->varies[q] |= (p->params[q] != s->first[q]);
            /* a parameter read from instruction data is each member's own */
            for (uint32_t q = 0U; q < s->n_params; q++) s->varies[q] |= (p->psrc[q] != UINT32_MAX);
            s->members += cl->n_members;
        }
        n_dig += (size_t)cl->n_members * ((cl->n_paths > 1U) ? cl->n_paths - 1U : 0U);
    }
    for (uint32_t i = 0U; i < b->n_shapes; i++) {
        if (b->shapes[i]->members && fx_build_reduce(b, b->shapes[i]) != 0) return -1;
        if (!b->shapes[i]->members) { b->shapes[i]->reducible = 0U; memset(&b->shapes[i]->pub, 0, sizeof(b->shapes[i]->pub)); }
    }
    if (n_dig > b->cap_digests) {
        b->cap_digests = n_dig + b->n;
        b->digests = (TrjittPoolDigest *)realloc(b->digests, b->cap_digests * sizeof(TrjittPoolDigest));
        b->digest_tx = (uint32_t *)realloc(b->digest_tx, b->cap_digests * sizeof(uint32_t));
        b->digest_path = (uint8_t *)realloc(b->digest_path, b->cap_digests);
        if (!b->digests || !b->digest_tx || !b->digest_path) return -1;
    }
    size_t extra = b->n, need_params = 0U;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *cl = &b->cls[ci];
        for (uint32_t k = 0U; k < cl->n_paths; k++) {
            FxPath *p = &cl->path[k];
            if (p->usable && p->sp && !p->sp->reducible) {
                p->usable = 0U;
                p->bail = (p->sp->n_loads > TRJITT_FISSION_MAX_LOADS) ? TRJITT_FISSION_BAIL_OUTS : TRJITT_FISSION_BAIL_PARAMS;
            }
            if (p->usable && p->sp) need_params += (size_t)p->sp->pub.n_params * cl->n_members;
        }
    }
    if (need_params + 1U > b->cap_params) {
        b->cap_params = need_params + need_params / 2U + 64U;
        b->params = (uint64_t *)realloc(b->params, b->cap_params * 8U);
        if (!b->params) return -1;
    }
    b->n_params = 0U;
    b->n_out_words = 0U;
    memset(b->st.n_bail, 0, sizeof(b->st.n_bail));
    for (size_t i = 0U; i < b->n; i++) {
        const FxClass *cl = &b->cls[b->tx[i].cls];
        TrjittPoolDigest *prev = NULL;
        uint32_t why = TRJITT_FISSION_BAIL_NONE, max_loads = 0U;
        /* the paths that held most often in the trials first */
        uint8_t order[FX_MAX_PATHS];
        for (uint32_t k = 0U; k < cl->n_paths; k++) {
            uint32_t at = k;
            while (at > 0U && cl->path[order[at - 1U]].hits < cl->path[k].hits) { order[at] = order[at - 1U]; at--; }
            order[at] = (uint8_t)k;
        }
        for (uint32_t ko = 0U; ko < cl->n_paths; ko++) {
            const uint32_t k = order[ko];
            const FxPath *p = &cl->path[k];
            if (!p->usable) { if (!why) why = p->bail ? p->bail : TRJITT_FISSION_BAIL_TAPE; continue; }
            const size_t di = prev ? extra++ : i;
            TrjittPoolDigest *d = &b->digests[di];
            memset(d, 0, sizeof(*d));
            d->next = TRJITT_FISSION_NONE;
            d->shape = p->sp ? p->sp->index : TRJITT_FISSION_NOOP;
            d->param_off = (uint32_t)b->n_params;
            if (p->sp) {
                d->n_params = p->sp->pub.n_params;
                for (uint32_t q = 0U; q < p->sp->pub.n_params; q++) {
                    const uint32_t src = p->sp->rsrc[q];
                    b->params[b->n_params++] = (p->psrc[src] != UINT32_MAX) ? fx_read_p(&b->txs[i], p->psrc[src]) : p->params[src];
                }
                if (p->sp->n_loads > max_loads) max_loads = p->sp->n_loads;
            }
            b->digest_tx[di] = (uint32_t)i; b->digest_path[di] = (uint8_t)k;
            if (prev) prev->next = (uint32_t)di;
            prev = d;
        }
        if (!prev) {
            TrjittPoolDigest *d = &b->digests[i];
            memset(d, 0, sizeof(*d));
            d->shape = TRJITT_FISSION_FALLBACK; d->next = TRJITT_FISSION_NONE;
            b->digest_tx[i] = (uint32_t)i; b->digest_path[i] = 0U;
            b->st.n_bail[(why < TRJITT_FISSION_BAIL_COUNT) ? why : TRJITT_FISSION_BAIL_TAPE]++;
            b->results[i].bail = (uint8_t)why;
        } else b->results[i].bail = 0U;
        b->outs[i].out_off = (uint32_t)b->n_out_words;
        b->n_out_words += max_loads;
    }
    if (b->n_out_words + TRJITT_FISSION_MAX_LOADS > b->cap_out_words) {
        b->cap_out_words = b->n_out_words + TRJITT_FISSION_MAX_LOADS + 64U;
        b->out_words = (uint64_t *)realloc(b->out_words, b->cap_out_words * 8U);
        if (!b->out_words) return -1;
    }
    b->n_digests = extra;
    return 0;
}

/* ---- evaluating tapes -------------------------------------------------------------------------------------------- */

static inline int fx_roload(const TrjittSimdProgram *p, uint64_t addr, uint32_t w, uint64_t *out) {
    const uint64_t base = (p->sbpf_ver == 3U) ? 0ULL : p->rodata_vaddr;
    if (addr < base || addr - base + w > p->rodata_len || !p->rodata_owned) return 0;
    *out = 0ULL;
    memcpy(out, p->rodata_owned + (addr - base), w);
    return 1;
}

/* The reduce tape of `s` with parameters `p` on `arena`. Returns 1 and applies its stores when
 * every guard holds, else 0. `out[k]` receives the value of the k-th LOAD. */
static int fx_eval_reduce(TrjittFissionBatch *b, const FxShape *s, const uint64_t *p, uint8_t *arena, uint64_t *out) {
    uint64_t *const v = s->v;
    const uint32_t nrp = s->pub.n_params, n = s->pub.n_ops;
    uint64_t *const r = v + nrp + s->pub.n_consts;
    const TrjittFissionOp *const ops = s->rops;
    struct { uint32_t at; uint32_t w; uint64_t val; } st[64];
    uint32_t n_st = 0U;
    __uint128_t acca = 0, accb = 0;
    for (uint32_t k = 0U; k < nrp; k++) v[k] = p[k];
    for (uint32_t i = 0U; i < n; i++) {
        const TrjittFissionOp *o = &ops[i];
        switch (o->op) {
            case TRJITT_FX_LOAD: { uint64_t x = 0ULL; memcpy(&x, arena + o->imm, o->aux); r[i] = x; out[o->d] = x; break; }
            case TRJITT_FX_ADD: r[i] = v[o->a] + v[o->b]; break;
            case TRJITT_FX_SUB: r[i] = v[o->a] - v[o->b]; break;
            case TRJITT_FX_MUL: r[i] = v[o->a] * v[o->b]; break;
            case TRJITT_FX_OR:  r[i] = v[o->a] | v[o->b]; break;
            case TRJITT_FX_AND: r[i] = v[o->a] & v[o->b]; break;
            case TRJITT_FX_SHL: r[i] = v[o->a] << (v[o->b] & 63ULL); break;
            case TRJITT_FX_SHR: r[i] = v[o->a] >> (v[o->b] & 63ULL); break;
            case TRJITT_FX_EQ:  r[i] = v[o->a] == v[o->b]; break;
            case TRJITT_FX_NE:  r[i] = v[o->a] != v[o->b]; break;
            case TRJITT_FX_LTU: r[i] = v[o->a] < v[o->b]; break;
            case TRJITT_FX_LEU: r[i] = v[o->a] <= v[o->b]; break;
            case TRJITT_FX_UMULH: r[i] = (uint64_t)(((__uint128_t)v[o->a] * (__uint128_t)v[o->b]) >> 64); break;
            case TRJITT_FX_GUARD: if ((v[o->a] != 0ULL) != (o->aux != 0U)) { s->miss[i]++; return 0; } break;
            case TRJITT_FX_STORE: st[n_st].at = o->imm; st[n_st].w = o->aux; st[n_st].val = v[o->a]; n_st++; break;
            case TRJITT_FX_UDIVMOD128:
                if ((v[o->c] | v[o->d]) == 0ULL) return 0;
                fx_udivmod128(v[o->a], v[o->b], v[o->c], v[o->d], &r[i]);
                b->st.calls_native++;
                break;
            case TRJITT_FX_CALLF: {
                const FxShapeCall *sc = &s->calls[o->imm];
                uint64_t reg[5], in[FX_CALL_MAX_IN], outs[FX_CALL_MAX_OUT], r0 = 0ULL;
                for (uint32_t j = 0U; j < 5U; j++) reg[j] = v[sc->rreg[j]];
                for (uint32_t j = 0U; j < sc->c.n_in; j++) in[j] = v[sc->rin[j]];
                int steps = fx_call_replay(&sc->c, reg, in, &r0, outs);
                if (steps < 0) return 0;
                r[i] = r0;
                for (uint32_t j = 0U; j < sc->c.n_out; j++) r[i + 1U + j] = outs[j];
                r[i + 1U + sc->c.n_out] = (uint64_t)steps;
                b->st.calls_replayed++;
                break;
            }
            case TRJITT_FX_CALLOUT: case TRJITT_FX_PART: case TRJITT_FX_NOP: break;
            case TRJITT_FX_ROLOAD: { uint64_t x; if (!fx_roload(s->ro[o->imm], v[o->a], o->aux, &x)) return 0; r[i] = x; break; }
            case TRJITT_FX_ACCZ: acca = 0; accb = 0; break;
            case TRJITT_FX_ACCA: acca += v[o->a]; break;
            case TRJITT_FX_ACCB: accb += v[o->a]; break;
            case TRJITT_FX_ACCEQ: r[i] = (acca == accb); break;
            default: r[i] = fx_eval_op(o->op, v[o->a], fx_op_is_binary(o->op) ? v[o->b] : 0ULL); break;
        }
    }
    for (uint32_t k = 0U; k < n_st; k++) memcpy(arena + st[k].at, &st[k].val, st[k].w);
    b->st.ops_evaluated += n;
    return 1;
}

/* The whole tape of `s` for Phase 3: `loads[k]` is what its k-th LOAD read. `pout` receives the
 * values of the transaction's own bytes, `steps[c]` the compute units of call c. Returns 1, or 0
 * when a guard does not hold or a call leaves its record (which Phase 2 has then missed). */
static int fx_eval_full(const FxShape *s, const uint64_t *params, const uint64_t *loads, uint64_t *v,
                        uint64_t *pout, uint32_t *steps) {
    const uint32_t np = s->n_params;
    uint64_t *const r = v + np;
    __uint128_t acca = 0, accb = 0;
    memcpy(v, params, (size_t)np * 8U);
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        const TrjittFissionOp *o = &s->ops[i];
        switch (o->op) {
            case TRJITT_FX_LOAD: r[i] = loads[o->d]; break;
            case TRJITT_FX_GUARD: if ((v[o->a] != 0ULL) != (o->aux != 0U)) return 0; break;
            case TRJITT_FX_STORE: break;
            case TRJITT_FX_OUT: pout[o->aux] = v[o->a]; break;
            case TRJITT_FX_CALLF: {
                const FxShapeCall *sc = &s->calls[o->imm];
                uint64_t reg[5], in[FX_CALL_MAX_IN], outs[FX_CALL_MAX_OUT], r0 = 0ULL;
                for (uint32_t j = 0U; j < 5U; j++) reg[j] = v[sc->reg[j]];
                for (uint32_t j = 0U; j < sc->c.n_in; j++) in[j] = v[sc->in[j]];
                int st = fx_call_replay(&sc->c, reg, in, &r0, outs);
                if (st < 0) return 0;
                r[i] = r0;
                for (uint32_t j = 0U; j < sc->c.n_out; j++) r[i + 1U + j] = outs[j];
                r[i + 1U + sc->c.n_out] = (uint64_t)st;
                steps[o->imm] = (uint32_t)st;
                break;
            }
            case TRJITT_FX_CALLOUT: case TRJITT_FX_NOP: break;
            case TRJITT_FX_ROLOAD: { uint64_t x; if (!fx_roload(s->ro[o->imm], v[o->a], o->aux, &x)) return 0; r[i] = x; break; }
            case TRJITT_FX_ACCZ: acca = 0; accb = 0; break;
            case TRJITT_FX_ACCA: acca += v[o->a]; break;
            case TRJITT_FX_ACCB: accb += v[o->a]; break;
            case TRJITT_FX_ACCEQ: r[i] = (acca == accb); break;
            default: r[i] = fx_eval_op(o->op, v[o->a], fx_op_is_binary(o->op) ? v[o->b] : 0ULL); break;
        }
    }
    return 1;
}

/* Try the recorded paths of transaction `i` on `arena`. Returns the digest that held, or
 * TRJITT_FISSION_FALLBACK. */
static uint32_t fx_try_paths(TrjittFissionBatch *b, size_t i, uint8_t *arena, uint64_t *out) {
    uint32_t d = (uint32_t)i;
    while (d != TRJITT_FISSION_NONE) {
        const TrjittPoolDigest *dg = &b->digests[d];
        if (dg->shape == TRJITT_FISSION_FALLBACK) break;
        if (dg->shape == TRJITT_FISSION_NOOP || fx_eval_reduce(b, b->shapes[dg->shape], b->params + dg->param_off, arena, out)) {
            b->cls[b->tx[i].cls].path[b->digest_path[d]].hits++;
            return d;
        }
        b->st.guard_misses++;
        d = dg->next;
    }
    return TRJITT_FISSION_FALLBACK;
}

/* ---- Phase 1 ----------------------------------------------------------------------------------------------------- */

static void fx_merge_thread_stats(TrjittFissionBatch *b) {
    b->st.insns = b->st.tainted_insns = b->st.sliced_frames = b->st.native_frames = 0ULL;
    b->st.summarized_calls = b->st.raw_nodes = b->st.raw_guards = 0ULL;
    for (uint32_t t = 0U; t < b->n_threads; t++) {
        const uint64_t *c = &b->st_thread[(size_t)t * 8U];
        b->st.insns += c[0]; b->st.tainted_insns += c[1]; b->st.sliced_frames += c[2]; b->st.native_frames += c[3];
        b->st.summarized_calls += c[4]; b->st.raw_nodes += c[5]; b->st.raw_guards += c[6];
    }
}

int trjitt_fission_extract(TrjittFissionBatch *b) {
    if (!b || b->extracted) return -1;
    const uint64_t t0 = fx_now();
    b->round = 0;
    fx_run_job(b, fx_job_slice, b->n_cls);
    const uint64_t t1 = fx_now();
    b->st.extract_ns = t1 - t0;
    fx_run_job(b, fx_job_fold, b->n_cls);
    if (fx_finalize(b) != 0) return -1;
    b->st.fold_ns = fx_now() - t1;

    /* Further paths: reduce on trial, and slice a transaction no path held for on the shared bytes
     * the trial showed it (one per class). A transaction that would fail there, or take another
     * branch, gets that path recorded; the trial itself treats it as changing nothing. */
    for (uint32_t round = 1U; round < b->opt.max_paths; round++) {
        const uint64_t r0 = fx_now();
        FxPool *pool = &b->pools[b->n_threads];
        uint64_t out[TRJITT_FISSION_MAX_LOADS];
        size_t wanting = 0U;
        memcpy(b->arena, b->arena0, b->arena_len);
        for (size_t i = 0U; i < b->n; i++) {
            FxTx *t = &b->tx[i];
            FxClass *cl = &b->cls[t->cls];
            if (fx_try_paths(b, i, b->arena, out) != TRJITT_FISSION_FALLBACK || cl->n_paths + cl->n_pick >= b->opt.max_paths || cl->n_pick == FX_PICKS) continue;
            if (cl->n_paths && cl->path[0].bail && cl->path[0].bail != TRJITT_FISSION_BAIL_TAPE) continue;  /* another state will not help */
            size_t wl = 0U;
            for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) if (t->gid[a] >= 0) wl += 8U + b->hot[t->gid[a]].data_len;
            uint8_t *w = (uint8_t *)fx_alloc(pool, wl + 8U);
            if (!w) return -1;
            t->witness = w;
            for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
                if (t->gid[a] < 0) continue;
                const FxHot *h = &b->hot[t->gid[a]];
                memcpy(w, b->arena + h->lam_off, 8U);
                memcpy(w + 8U, b->arena + h->data_off, h->data_len);
                w += 8U + h->data_len;
            }
            cl->pick[cl->n_pick++] = (uint32_t)i;
            wanting++;
        }
        b->st.guard_misses = 0ULL; b->st.ops_evaluated = 0ULL; b->st.calls_replayed = 0ULL; b->st.calls_native = 0ULL;
        if (!wanting) break;
        b->round = (int)round;
        memset(b->wgrow, 0, b->n_threads);
        fx_run_job(b, fx_job_slice, b->n_cls);
        for (uint32_t ci = 0U; ci < b->n_cls; ci++) b->cls[ci].n_pick = 0U;
        const uint64_t r1 = fx_now();
        b->st.extract_ns += r1 - r0;
        int grew = 0;
        for (uint32_t t = 0U; t < b->n_threads; t++) grew |= b->wgrow[t];
        if (grew) for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->cls[ci].n_paths; k++) b->cls[ci].path[k].folded = 0U;
        fx_run_job(b, fx_job_fold, b->n_cls);
        if (fx_finalize(b) != 0) return -1;
        b->st.fold_ns += fx_now() - r1;
    }
    fx_merge_thread_stats(b);
    uint64_t wb = 0ULL;
    for (size_t k = 0U; k < b->arena_len; k++) wb += b->wmap[k];
    b->st.written_bytes = wb;
    b->st.n_digests = b->n_digests;
    b->st.n_shapes = 0ULL;
    for (uint32_t i = 0U; i < b->n_shapes; i++) b->st.n_shapes += (b->shapes[i]->members != 0U);
    b->st.n_classes = b->n_cls;
    b->extracted = 1;
    return 0;
}

/* ---- Phase 2 ----------------------------------------------------------------------------------------------------- */

/* Execute transaction `i` in full on the current shared bytes and take over what it did. */
static int fx_full(TrjittFissionBatch *b, size_t i) {
    FxTx *t = &b->tx[i];
    FxPool *pool = &b->pools[b->n_threads];
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    const uint32_t n_st = fx_state_of(b, i, b->arena, st);
    TrjittSimOptions o = b->sim;
    o.requested_accounts = (const uint8_t (*)[32])t->req;
    o.requested_accounts_len = t->n_req;
    TrjittSimResult *res = b->full_res;
    trjitt_sim_result_clear(res);
    if (trjitt_sim_transaction_with_state(b->full_worker, &b->txs[i], &o, st, n_st, res) != 0) return -1;
    if (!t->full) t->full = (FxPath *)fx_alloc(pool, sizeof(FxPath));
    if (!t->full) return -1;
    memset(t->full, 0, sizeof(FxPath));
    t->full->err = res->err; t->full->units = res->units_consumed; t->full->fee = res->fee_lamports;
    if (fx_keep_priv(b, pool, i, res, t->full) != 0) return -1;
    for (uint32_t q = 0U; q < res->post_account_count; q++) {
        const TrjittSimAccountPost *pa = &res->post_accounts[q];
        for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
            const int32_t g = t->gid[a];
            if (g < 0 || memcmp(b->txs[i].static_accounts[a], pa->pubkey, 32U) != 0) continue;
            FxHot *h = &b->hot[g];
            const uint64_t lam = pa->exists ? pa->lamports : 0ULL;
            uint64_t lam_before;
            memcpy(&lam_before, b->arena + h->lam_off, 8U);
            /* an account that was not there and is not there afterwards (opened and closed inside) is unchanged */
            if (!h->detached && !pa->exists && lam_before == 0ULL && !h->executable) break;
            const int same_meta = !h->detached && pa->exists && pa->data_len == h->data_len &&
                                  memcmp(pa->owner, h->owner, 32U) == 0 && pa->executable == h->executable;
            if (same_meta) {
                uint8_t lb[8];
                memcpy(lb, &lam, 8U);
                for (uint32_t k = 0U; k < 8U; k++) {
                    if (lb[k] == b->arena[h->lam_off + k] || b->wmap[h->lam_off + k]) continue;
                    if (!b->fold_invalid && getenv("TRJITT_FISSION_DEBUG")) {
                        fprintf(stderr, "fission: transaction %zu executed in full changed lamports byte %u of shared account %d (account %u of it), which no recorded path writes\n", i, k, g, a);
                    }
                    b->fold_invalid = 1;
                }
                for (uint32_t k = 0U; k < h->data_len; k++) {
                    if (pa->data[k] == b->arena[h->data_off + k] || b->wmap[h->data_off + k]) continue;
                    if (!b->fold_invalid && getenv("TRJITT_FISSION_DEBUG")) {
                        fprintf(stderr, "fission: transaction %zu executed in full changed data byte %u of shared account %d (account %u of it, %u bytes), which no recorded path writes\n", i, k, g, a, h->data_len);
                    }
                    b->fold_invalid = 1;
                }
                memcpy(b->arena + h->lam_off, lb, 8U);
                if (h->data_len) memcpy(b->arena + h->data_off, pa->data, h->data_len);
            } else {
                /* it no longer has the form the tapes were folded for: full execution from here on */
                free(h->cur_data);
                h->cur_data = (uint8_t *)malloc(pa->exists && pa->data_len ? (size_t)pa->data_len : 1U);
                if (!h->cur_data) return -1;
                if (pa->exists && pa->data_len) memcpy(h->cur_data, pa->data, (size_t)pa->data_len);
                if (pa->exists) memcpy(h->cur_owner, pa->owner, 32U);
                h->cur.pubkey = h->key; h->cur.owner = h->cur_owner; h->cur.lamports = lam;
                h->cur.data = h->cur_data; h->cur.data_len = pa->exists ? pa->data_len : 0ULL;
                h->cur.rent_epoch = pa->exists ? pa->rent_epoch : h->rent_epoch;
                h->cur.executable = pa->exists ? pa->executable : 0U;
                h->detached = 1U;
                b->fold_invalid = 1;
            }
            break;
        }
    }
    return 0;
}

int trjitt_fission_reduce(TrjittFissionBatch *b) {
    if (!b || !b->extracted) return -1;
    const uint64_t t0 = fx_now();
    memcpy(b->arena, b->arena0, b->arena_len);
    for (uint32_t g = 0U; g < b->n_hot; g++) { b->hot[g].detached = 0U; }
    b->fold_invalid = 0;
    b->st.n_path0 = b->st.n_alt = b->st.n_noop = b->st.n_fallback = 0ULL;
    b->st.guard_misses = b->st.ops_evaluated = b->st.calls_replayed = b->st.calls_native = 0ULL;
    b->st.fallback_ns = 0ULL;
    for (size_t i = 0U; i < b->n; i++) {
        TrjittFissionOut *o = &b->outs[i];
        uint32_t d = TRJITT_FISSION_FALLBACK;
        if (!b->fold_invalid && !b->tx[i].force_full) d = fx_try_paths(b, i, b->arena, b->out_words + o->out_off);
        o->taken = d;
        if (d != TRJITT_FISSION_FALLBACK) {
            if (b->digests[d].shape == TRJITT_FISSION_NOOP) b->st.n_noop++;
            else if (d == (uint32_t)i) b->st.n_path0++;
            else b->st.n_alt++;
            continue;
        }
        const uint64_t f0 = fx_now();
        if (!b->fold_invalid && getenv("TRJITT_FISSION_DEBUG")) {
            const FxClass *cl = &b->cls[b->tx[i].cls];
            fprintf(stderr, "fission: transaction %zu has no path that holds (class of %u, %u paths recorded, first bail %u)\n", i, cl->n_members, cl->n_paths, cl->n_paths ? cl->path[0].bail : 0U);
        }
        if (fx_full(b, i) != 0) return -1;
        b->st.fallback_ns += fx_now() - f0;
        b->st.n_fallback++;
    }
    b->st.fold_invalidated = (uint64_t)b->fold_invalid;
    b->st.reduce_ns = fx_now() - t0;
    b->reduced = 1;
    return 0;
}

int trjitt_fission_reduce_external(TrjittFissionBatch *b, const uint8_t *arena, size_t arena_len,
                                   const uint32_t *taken, const uint64_t *out_words) {
    if (!b || !b->extracted || !arena || !taken || !out_words || arena_len != b->arena_len) return -1;
    for (size_t i = 0U; i < b->n; i++) {
        const uint32_t d = taken[i];
        if (d >= b->n_digests || b->digest_tx[d] != (uint32_t)i || b->digests[d].shape == TRJITT_FISSION_FALLBACK) return -1;
    }
    memcpy(b->arena, arena, arena_len);
    for (size_t i = 0U; i < b->n; i++) b->outs[i].taken = taken[i];
    memcpy(b->out_words, out_words, b->n_out_words * 8U);
    b->fold_invalid = 0;
    b->reduced = 1;
    return 0;
}

/* ---- Phase 3 ----------------------------------------------------------------------------------------------------- */

static void fx_job_post(TrjittFissionBatch *b, uint32_t tid) {
    uint64_t *v = (uint64_t *)malloc(((size_t)FX_TAPE_PARAMS + FX_TAPE_OPS + 8U) * 8U);
    uint64_t own[FX_TAPE_PARAMS];
    uint64_t pout[256];
    uint32_t steps[FX_TAPE_CALLS];
    (void)tid;
    for (;;) {
        size_t end, at = fx_take(b, 64U, &end);
        if (at >= b->job_n || !v) break;
        for (size_t i = at; i < end; i++) {
            FxTx *t = &b->tx[i];
            TrjittFissionTxResult *r = &b->results[i];
            const uint32_t d = b->outs[i].taken;
            const uint8_t bail = r->bail;
            memset(r, 0, sizeof(*r));
            r->bail = bail;
            if (d == TRJITT_FISSION_FALLBACK) {
                r->err = t->full->err; r->units_consumed = t->full->units; r->fee_lamports = t->full->fee;
                r->how = TRJITT_FISSION_HOW_FALLBACK;
                continue;
            }
            FxPath *p = &b->cls[t->cls].path[b->digest_path[d]];
            r->err = p->err; r->units_consumed = p->units; r->fee_lamports = p->fee;
            r->how = TRJITT_FISSION_HOW_PATH; r->path = b->digest_path[d];
            if (!p->sp) continue;
            const uint64_t *params = p->params;
            if (p->has_psrc) {
                /* this member's own instruction-data bytes */
                memcpy(own, p->params, (size_t)p->n_params * 8U);
                for (uint32_t q = 0U; q < p->n_params; q++) if (p->psrc[q] != UINT32_MAX) own[q] = fx_read_p(&b->txs[i], p->psrc[q]);
                params = own;
            }
            if (!fx_eval_full(p->sp, params, b->out_words + b->outs[i].out_off, v, pout, steps)) {
                t->force_full = 1U;
                __atomic_store_n(&b->redo, 1, __ATOMIC_RELAXED);
                continue;
            }
            /* calls that ran longer than when recorded must fit in what the transaction had left */
            uint64_t longer = 0ULL;
            int64_t delta = 0;
            for (uint32_t c = 0U; c < p->n_rec; c++) {
                delta += (int64_t)steps[c] - (int64_t)p->rec[c];
                if (steps[c] > p->rec[c]) longer += steps[c] - p->rec[c];
            }
            if (p->has_skip) {
                /* every instruction a choice-branch skipped when recorded and does not skip now is one more executed */
                delta += (int64_t)p->skip_rec - (int64_t)pout[255];
                if (p->skip_rec > pout[255]) longer += p->skip_rec - pout[255];
            }
            if (longer > p->cu_room) {
                t->force_full = 1U;
                __atomic_store_n(&b->redo, 1, __ATOMIC_RELAXED);
                continue;
            }
            r->units_consumed = (uint64_t)((int64_t)p->units + delta);
            for (uint32_t j = 0U; j < p->n_patch; j++) {
                FxPriv *pv = &p->priv[p->patch[j].priv];
                if (p->patch[j].off >= FX_LOAD_LAMPORTS) pv->lamports = pout[j];
                else if ((uint64_t)p->patch[j].off + p->patch[j].width <= pv->data_len) memcpy(pv->data + p->patch[j].off, &pout[j], p->patch[j].width);
            }
        }
    }
    free(v);
}

int trjitt_fission_post(TrjittFissionBatch *b) {
    if (!b || !b->reduced) return -1;
    const uint64_t t0 = fx_now();
    b->redo = 0;
    fx_run_job(b, fx_job_post, b->n);
    b->st.post_ns = fx_now() - t0;
    if (b->redo) { b->reduced = 0; return 1; }

    size_t cap = b->n_hot;
    for (size_t i = 0U; i < b->n; i++) {
        const uint32_t d = b->outs[i].taken;
        cap += (d == TRJITT_FISSION_FALLBACK) ? b->tx[i].full->n_priv : b->cls[b->tx[i].cls].path[b->digest_path[d]].n_priv;
    }
    free(b->changed);
    b->changed = (TrjittSimAccountUpdate *)calloc(cap ? cap : 1U, sizeof(TrjittSimAccountUpdate));
    if (!b->changed) return -1;
    size_t n = 0U;
    for (uint32_t g = 0U; g < b->n_hot; g++) {
        const FxHot *h = &b->hot[g];
        TrjittSimAccountUpdate *u = &b->changed[n++];
        if (h->detached) { *u = h->cur; continue; }
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, b->arena + h->lam_off, 8U);
        u->data = b->arena + h->data_off; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
    }
    for (size_t i = 0U; i < b->n; i++) {
        const uint32_t d = b->outs[i].taken;
        const FxPath *p = (d == TRJITT_FISSION_FALLBACK) ? b->tx[i].full : &b->cls[b->tx[i].cls].path[b->digest_path[d]];
        for (uint32_t k = 0U; k < p->n_priv; k++) {
            const FxPriv *pv = &p->priv[k];
            TrjittSimAccountUpdate *u = &b->changed[n++];
            u->pubkey = pv->key; u->owner = pv->owner;
            u->lamports = pv->exists ? pv->lamports : 0ULL;
            u->data = pv->data; u->data_len = pv->exists ? pv->data_len : 0ULL;
            u->rent_epoch = pv->rent_epoch; u->executable = pv->executable;
        }
    }
    b->n_changed = n;
    return 0;
}

/* ---- the batch ----------------------------------------------------------------------------------------------------- */

static void fx_pin(uint32_t cpu) {
#ifdef __linux__
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    (void)pthread_setaffinity_np(pthread_self(), sizeof(set), &set);
#else
    (void)cpu;
#endif
}

static void fx_job_pin(TrjittFissionBatch *b, uint32_t tid) {
    if (b->opt.cpus && b->opt.n_cpus) fx_pin(b->opt.cpus[tid % b->opt.n_cpus]);
}

TrjittFissionBatch *trjitt_fission_new(const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n,
                                       const TrjittFissionOptions *opts) {
    if (!snap || (!txs && n) || n >= TRJITT_FISSION_NONE) return NULL;
    for (size_t i = 0U; i < n; i++) if (txs[i].static_accounts_len == 0U || !txs[i].static_accounts) return NULL;
    TrjittFissionBatch *b = (TrjittFissionBatch *)calloc(1U, sizeof(*b));
    if (!b) return NULL;
    b->snap = snap; b->txs = txs; b->n = n;
    if (opts) b->opt = *opts;
    if (b->opt.threads == 0U) b->opt.threads = 1U;
    if (b->opt.threads > 256U) b->opt.threads = 256U;
    if (b->opt.max_paths == 0U) b->opt.max_paths = 2U;
    if (b->opt.max_paths > FX_MAX_PATHS) b->opt.max_paths = FX_MAX_PATHS;
    b->sim = b->opt.sim;
    b->sim.collect_logs = 0U; b->sim.collect_inner_ixs = 0U; b->sim.collect_return_data = 0U;
    b->sim.requested_accounts = NULL; b->sim.requested_accounts_len = 0U;
    b->n_threads = b->opt.threads;
    pthread_mutex_init(&b->mu, NULL); pthread_mutex_init(&b->shape_mu, NULL);
    pthread_cond_init(&b->cv_go, NULL); pthread_cond_init(&b->cv_done, NULL);
    b->pools = (FxPool *)calloc((size_t)b->n_threads + 1U, sizeof(FxPool));
    b->tx = (FxTx *)calloc(n ? n : 1U, sizeof(FxTx));
    b->outs = (TrjittFissionOut *)calloc(n ? n : 1U, sizeof(TrjittFissionOut));
    b->results = (TrjittFissionTxResult *)calloc(n ? n : 1U, sizeof(TrjittFissionTxResult));
    b->slicers = (FxSlicer **)calloc(b->n_threads, sizeof(FxSlicer *));
    b->threads = (pthread_t *)calloc(b->n_threads, sizeof(pthread_t));
    b->wgrow = (uint8_t *)calloc(b->n_threads, 1U);
    b->st_thread = (uint64_t *)calloc((size_t)b->n_threads * 8U, 8U);
    b->full_res = (TrjittSimResult *)calloc(1U, sizeof(TrjittSimResult));
    b->full_worker = trjitt_sim_worker_new(snap);
    if (!b->pools || !b->tx || !b->outs || !b->results || !b->slicers || !b->threads || !b->wgrow || !b->st_thread ||
        !b->full_res || !b->full_worker || fx_find_classes(b) != 0 || fx_find_hot(b) != 0) { trjitt_fission_free(b); return NULL; }
    FxHotSet hs = { b->n_hot, (const uint8_t (*)[32])b->hot_keys };
    for (uint32_t t = 0U; t < b->n_threads; t++) {
        b->slicers[t] = fx_slicer_new(snap, &hs);
        if (!b->slicers[t]) { trjitt_fission_free(b); return NULL; }
        fx_slicer_set_intrinsics(b->slicers[t], b->opt.intrinsics);
        fx_slicer_set_summarize(b->slicers[t], b->opt.summarize_guards);
    }
    for (uint32_t t = 1U; t < b->n_threads; t++) {
        FxThreadArg *ta = (FxThreadArg *)malloc(sizeof(FxThreadArg));
        if (!ta) { b->n_threads = t; trjitt_fission_free(b); return NULL; }
        ta->b = b; ta->tid = t;
        if (pthread_create(&b->threads[t], NULL, fx_thread_main, ta) != 0) { free(ta); b->n_threads = t; trjitt_fission_free(b); return NULL; }
    }
    fx_run_job(b, fx_job_pin, b->n_threads);
    b->st.n_tx = n;
    return b;
}

void trjitt_fission_free(TrjittFissionBatch *b) {
    if (!b) return;
    if (b->threads) {
        pthread_mutex_lock(&b->mu);
        b->quit = 1U;
        pthread_cond_broadcast(&b->cv_go);
        pthread_mutex_unlock(&b->mu);
        for (uint32_t t = 1U; t < b->n_threads; t++) if (b->threads[t]) pthread_join(b->threads[t], NULL);
    }
    if (b->slicers) for (uint32_t t = 0U; t < b->opt.threads; t++) fx_slicer_free(b->slicers[t]);
    if (b->pools) for (uint32_t t = 0U; t <= b->opt.threads; t++) fx_pool_free(&b->pools[t]);
    if (b->hot) for (uint32_t g = 0U; g < b->n_hot; g++) free(b->hot[g].cur_data);
    if (b->full_worker) trjitt_sim_worker_free(b->full_worker);
    if (b->full_res) { trjitt_sim_result_clear(b->full_res); free(b->full_res); }
    free(b->cls);
    free(b->pools); free(b->tx); free(b->outs); free(b->results); free(b->slicers); free(b->threads); free(b->wgrow);
    free(b->st_thread); free(b->hot); free(b->hot_keys); free(b->arena0); free(b->arena); free(b->wmap);
    free(b->shapes); free(b->digests); free(b->digest_tx); free(b->digest_path); free(b->changed);
    free(b->params); free(b->out_words);
    pthread_mutex_destroy(&b->mu); pthread_mutex_destroy(&b->shape_mu);
    pthread_cond_destroy(&b->cv_go); pthread_cond_destroy(&b->cv_done);
    free(b);
}

const TrjittFissionTxResult *trjitt_fission_results(const TrjittFissionBatch *b) { return b ? b->results : NULL; }
void trjitt_fission_stats(const TrjittFissionBatch *b, TrjittFissionStats *out) { if (b && out) *out = b->st; }
size_t trjitt_fission_changed_accounts(const TrjittFissionBatch *b, const TrjittSimAccountUpdate **out) {
    if (!b || !out) return 0U;
    *out = b->changed;
    return b->n_changed;
}
const TrjittPoolDigest *trjitt_fission_digests(const TrjittFissionBatch *b, size_t *count) {
    if (count) *count = b ? b->n_digests : 0U;
    return b ? b->digests : NULL;
}
uint32_t trjitt_fission_shape_count(const TrjittFissionBatch *b) { return b ? b->n_shapes : 0U; }
const TrjittFissionShape *trjitt_fission_shape(const TrjittFissionBatch *b, uint32_t i) {
    return (b && i < b->n_shapes) ? &b->shapes[i]->pub : NULL;
}
const uint8_t *trjitt_fission_arena(const TrjittFissionBatch *b, size_t *len) {
    if (len) *len = b ? b->arena_len : 0U;
    return b ? (b->reduced ? b->arena : b->arena0) : NULL;
}
const TrjittFissionOut *trjitt_fission_outs(const TrjittFissionBatch *b) { return b ? b->outs : NULL; }
const uint64_t *trjitt_fission_params(const TrjittFissionBatch *b, size_t *count) {
    if (count) *count = b ? b->n_params : 0U;
    return b ? b->params : NULL;
}
const uint64_t *trjitt_fission_out_words(const TrjittFissionBatch *b, size_t *count) {
    if (count) *count = b ? b->n_out_words : 0U;
    return b ? b->out_words : NULL;
}

int trjitt_fission_eval(const TrjittFissionBatch *b, const TrjittPoolDigest *d, uint8_t *arena, uint64_t *out) {
    if (!b || !d || !arena || !out) return 0;
    if (d->shape == TRJITT_FISSION_NOOP) return 1;
    if (d->shape >= b->n_shapes || !b->shapes[d->shape]->reducible) return 0;
    return fx_eval_reduce((TrjittFissionBatch *)(uintptr_t)b, b->shapes[d->shape], b->params + d->param_off, arena, out);
}

void trjitt_fission_dump_shape(const TrjittFissionBatch *b, uint32_t i, void *file) {
    static const char *const N[TRJITT_FX_OP_COUNT] = {
        "nop", "const", "load", "add", "sub", "mul", "div", "mod", "sdiv", "smod", "or", "and", "xor", "shl", "shr", "sar",
        "umulh", "smulh", "shl32", "shr32", "sar32", "div32", "mod32", "sdiv32", "smod32", "eq", "ne", "ltu", "leu", "lts",
        "les", "set", "neg", "zext32", "sext32", "bswap16", "bswap32", "bswap64", "callf", "callout", "udivmod128", "part",
        "accz", "acca", "accb", "acceq", "guard", "store", "out", "roload" };
    FILE *f = (FILE *)file;
    if (!b || i >= b->n_shapes || !f) return;
    const FxShape *s = b->shapes[i];
    if (!s->members || !s->reducible) { fprintf(f, "shape %u: %u members, not reducible\n", i, s->members); return; }
    const uint32_t nrp = s->pub.n_params, base = nrp + s->pub.n_consts;
    fprintf(f, "shape %u: %u members, %u parameters, %u constants, %u operations (%u loads, %u guards, %u stores, %u calls re-run); full tape %u operations\n",
            i, s->members, nrp, s->pub.n_consts, s->pub.n_ops, s->pub.n_loads, s->pub.n_guards, s->pub.n_stores, s->pub.n_calls, s->n_ops);
    for (uint32_t k = 0U; k < s->pub.n_consts; k++) fprintf(f, "  c%u = %#llx\n", k, (unsigned long long)s->rconsts[k]);
    #define VN(x) ((x) < nrp ? 'p' : (x) < base ? 'c' : 'v'), ((x) < nrp ? (x) : (x) < base ? (x) - nrp : (x) - base)
    for (uint32_t k = 0U; k < s->pub.n_ops; k++) {
        const TrjittFissionOp *o = &s->rops[k];
        switch (o->op) {
            case TRJITT_FX_LOAD:  fprintf(f, "  v%u = load%u [%u]\n", k, o->aux * 8U, o->imm); break;
            case TRJITT_FX_STORE: fprintf(f, "  store%u [%u] = %c%u\n", o->aux * 8U, o->imm, VN(o->a)); break;
            case TRJITT_FX_GUARD:
                fprintf(f, "  guard %c%u is %s", VN(o->a), o->aux ? "true" : "false");
                if (s->miss[k]) fprintf(f, "      <- did not hold %u times", s->miss[k]);
                fprintf(f, "\n");
                break;
            case TRJITT_FX_UDIVMOD128: fprintf(f, "  v%u..v%u = udivmod128 (%c%u, %c%u) by (%c%u, %c%u)\n", k, k + 3U, VN(o->a), VN(o->b), VN(o->c), VN(o->d)); break;
            case TRJITT_FX_CALLF: fprintf(f, "  v%u.. = call pc %llu (re-run)\n", k, (unsigned long long)s->calls[o->imm].c.entry_pc); break;
            case TRJITT_FX_CALLOUT: case TRJITT_FX_PART: break;
            case TRJITT_FX_ROLOAD: fprintf(f, "  v%u = rodata%u [%c%u]\n", k, o->aux * 8U, VN(o->a)); break;
            case TRJITT_FX_ACCZ: fprintf(f, "  accz\n"); break;
            case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: fprintf(f, "  %s %c%u\n", N[o->op], VN(o->a)); break;
            case TRJITT_FX_ACCEQ: fprintf(f, "  v%u = acceq\n", k); break;
            default:
                if (fx_op_is_binary(o->op)) fprintf(f, "  v%u = %s %c%u, %c%u\n", k, N[o->op], VN(o->a), VN(o->b));
                else fprintf(f, "  v%u = %s %c%u\n", k, N[o->op], VN(o->a));
                break;
        }
    }
    #undef VN
}

/* ---- testing an intrinsic claim -------------------------------------------------------------------------------- */

static uint64_t fx_rng(uint64_t *s) {
    uint64_t z = (*s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static int64_t fx_certify(const TrjittSimdProgram *prog, uint64_t entry_pc, uint64_t vectors) {
    if (entry_pc >= prog->num_slots || prog->frame_bump == 0ULL || prog->stack_frame_size == 0U) return -1;
    FxCall k;
    memset(&k, 0, sizeof(k));
    k.prog = prog; k.entry_pc = entry_pc;
    k.r10 = 0x200000000ULL + 4ULL * prog->frame_bump + prog->stack_frame_size;
    k.own_lo = k.r10 - prog->stack_frame_size;
    const uint64_t sret = k.own_lo - prog->frame_bump + 64ULL;
    k.n_out = 4U;
    for (uint32_t j = 0U; j < 4U; j++) { k.out[j].va = sret + 8ULL * j; k.out[j].width = 8U; }
    static const uint64_t edge[] = { 0ULL, 1ULL, 2ULL, 3ULL, 9ULL, 10ULL, 10000ULL, 0xFFFFFFFFULL, 0x100000000ULL, 0x100000001ULL,
                                     0x7FFFFFFFFFFFFFFFULL, 0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFEULL, UINT64_MAX };
    const uint32_t ne = (uint32_t)(sizeof(edge) / sizeof(edge[0]));
    uint64_t seed = 0x5EED5EEDULL ^ entry_pc;
    int64_t bad = 0;
    for (uint64_t t = 0ULL; t < vectors; t++) {
        uint64_t a_lo, a_hi, b_lo, b_hi;
        if (t < (uint64_t)ne * ne * ne * ne) {
            a_lo = edge[t % ne]; a_hi = edge[(t / ne) % ne]; b_lo = edge[(t / ne / ne) % ne]; b_hi = edge[(t / ne / ne / ne) % ne];
        } else {
            /* every pair of operand widths, 1..128 bits */
            const uint32_t wa = 1U + (uint32_t)(fx_rng(&seed) % 128ULL), wb = 1U + (uint32_t)(fx_rng(&seed) % 128ULL);
            __uint128_t a = ((__uint128_t)fx_rng(&seed) << 64) | fx_rng(&seed), d = ((__uint128_t)fx_rng(&seed) << 64) | fx_rng(&seed);
            a >>= (128U - wa); d >>= (128U - wb);
            a_lo = (uint64_t)a; a_hi = (uint64_t)(a >> 64); b_lo = (uint64_t)d; b_hi = (uint64_t)(d >> 64);
        }
        if ((b_lo | b_hi) == 0ULL) continue;        /* the claim is for a divisor that is not zero */
        const uint64_t reg[5] = { sret, a_lo, a_hi, b_lo, b_hi };
        uint64_t got[4] = { 0 }, want[4], r0 = 0ULL;
        fx_udivmod128(a_lo, a_hi, b_lo, b_hi, want);
        if (fx_call_replay(&k, reg, NULL, &r0, got) < 0 || memcmp(got, want, sizeof(want)) != 0) bad++;
    }
    return bad;
}

int64_t trjitt_fission_certify_intrinsic(const uint8_t *elf, uint64_t elf_len, uint64_t entry_pc, uint32_t kind, uint64_t vectors) {
    if (!elf || kind != TRJITT_FX_UDIVMOD128) return -1;
    TrjittSimdProgram *prog = NULL;
    if (trjitt_simd_compile_elf(elf, elf_len, NULL, &prog) != 0 || !prog) return -1;
    const int64_t bad = fx_certify(prog, entry_pc, vectors);
    trjitt_simd_free(prog);
    return bad;
}

static const FxCall *fx_callee(const TrjittFissionBatch *b, uint32_t want, TrjittFissionCallee *out, uint32_t cap, uint32_t *count) {
    uint32_t n = 0U;
    const FxCall *hit = NULL;
    const FxCall *seen[64];
    for (uint32_t i = 0U; i < b->n_shapes; i++) {
        const FxShape *s = b->shapes[i];
        for (uint32_t c = 0U; c < s->n_calls; c++) {
            const FxCall *k = &s->calls[c].c;
            uint32_t j = 0U;
            for (; j < n; j++) if (seen[j]->prog == k->prog && seen[j]->entry_pc == k->entry_pc) break;
            if (j == n) {
                if (n == 64U) continue;
                seen[n++] = k;
                if (out && j < cap) {
                    memset(&out[j], 0, sizeof(out[j]));
                    memcpy(out[j].elf_sha256, k->elf_sha256, 32U);
                    out[j].entry_pc = k->entry_pc; out[j].n_in = k->n_in; out[j].n_out = k->n_out;
                }
            }
            if (out && j < cap) out[j].sites += s->members;
            if (j == want) hit = seen[j];
        }
    }
    if (count) *count = n;
    return hit;
}

uint32_t trjitt_fission_callees(const TrjittFissionBatch *b, TrjittFissionCallee *out, uint32_t cap) {
    uint32_t n = 0U;
    if (!b) return 0U;
    (void)fx_callee(b, UINT32_MAX, out, cap, &n);
    return n;
}

int64_t trjitt_fission_certify_callee(const TrjittFissionBatch *b, uint32_t i, uint32_t kind, uint64_t vectors) {
    if (!b || kind != TRJITT_FX_UDIVMOD128) return -1;
    const FxCall *k = fx_callee(b, i, NULL, 0U, NULL);
    return k ? fx_certify(k->prog, k->entry_pc, vectors) : -1;
}
