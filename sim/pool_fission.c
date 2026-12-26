/*
 * pool_fission.c
 * The batch engine of `pool_fission.h`.
 *
 * Transactions are grouped twice. A *family* has one structure: the same instructions over
 * accounts that are, position by position, the same program or read-only account, a shared
 * account of the same form, or an account only that transaction names of the same form. One
 * member is sliced with everything else symbolic, and the recorded paths serve the family. A
 * *class* is a part of a family that names the same shared accounts; its paths are folded against
 * their bytes. A folded path is a shape: three tapes. The `pre` tape reads only what is the
 * transaction's own; it decides, in parallel, whether the transaction may take the path, and
 * computes the parameters of the `reduce` tape, which runs in order on the shared bytes. The
 * `post` tape computes, in parallel again, the transaction's own bytes and its compute units.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"

#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <sys/mman.h>
#include <time.h>

#define FX_MAX_PATHS   32U
#define FX_PICKS       8U               /* transactions of a family sliced side by side */
#define FX_TAPE_OPS    32752U
#define FX_TAPE_CSE    65536U                  /* a power of two, and never more than half full: every value is found again */
#define FX_TAPE_PARAMS 4096U
#define FX_TAPE_CALLS  128U
#define FX_TAPE_PATCH  512U
#define FX_PARAM       0x8000U          /* operand of a tape under construction: a parameter */
#define FX_SEGMENT     16384U           /* transactions a trial reduction looks ahead */
#define FX_ASK         256U             /* of those that no path holds for: how many are asked why */
#define FX_WARM        8U               /* interpreted runs before a tape is compiled on demand */
#define FX_PDA_STEP    1500ULL          /* compute units per bump a search tries */
#define FX_CU_MAX      1400000U         /* no transaction has more */
#define FX_CU_BUILTIN  150U             /* what a ComputeBudget instruction takes */

static uint64_t fx_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* ---- memory that lives as long as the batch ------------------------------------------------ */

#define FX_CHUNK (2U << 20)
typedef struct FxChunk { struct FxChunk *next; size_t used, cap; uint64_t pad[5]; } FxChunk;    /* 64 bytes */
typedef struct FxPool { FxChunk *head, *spare; FxArena *arena; } FxPool;     /* `spare`: chunks of earlier batches; `arena`: where chunks come from, if not from the heap */
#define FX_ARENA_CHUNK (256U << 10)

static void *fx_pages(size_t n) {
    void *p = NULL;
    if (posix_memalign(&p, FX_CHUNK, n) != 0) return NULL;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    (void)madvise(p, n, MADV_HUGEPAGE);
#endif
    return p;
}
static void *fx_alloc(FxPool *p, size_t n) {
    n = (n + 15U) & ~(size_t)15U;
    if (p->arena && (!p->head || p->head->used + n > p->head->cap)) {
        const size_t cap = (n > FX_ARENA_CHUNK - sizeof(FxChunk)) ? n : FX_ARENA_CHUNK - sizeof(FxChunk);
        FxChunk *c = (FxChunk *)fx_arena_take(p->arena, sizeof(FxChunk) + cap, 64U);
        if (!c) return NULL;
        c->next = p->head; c->used = 0U; c->cap = cap;
        p->head = c;
    } else if (!p->head || p->head->used + n > p->head->cap) {
        size_t cap = (n + sizeof(FxChunk) > FX_CHUNK) ? ((n + sizeof(FxChunk) + FX_CHUNK - 1U) & ~(size_t)(FX_CHUNK - 1U)) : FX_CHUNK;
        FxChunk **q = &p->spare, *c;
        while (*q && ((*q)->cap < n || (cap == FX_CHUNK && (*q)->cap >= FX_CHUNK))) q = &(*q)->next;    /* a big one is kept for a big one */
        if ((c = *q) != NULL) { *q = c->next; cap = c->cap + sizeof(FxChunk); }
        else c = (FxChunk *)fx_pages(cap);
        if (!c) return NULL;
        c->next = p->head; c->used = 0U; c->cap = cap - sizeof(FxChunk);
        p->head = c;
    }
    void *r = (uint8_t *)(p->head + 1) + p->head->used;
    p->head->used += n;
    return r;
}
static void *fx_zalloc(FxPool *p, size_t n) { void *r = fx_alloc(p, n ? n : 1U); if (r) memset(r, 0, n); return r; }
static void *fx_dup(FxPool *p, const void *src, size_t n) {
    void *r = fx_alloc(p, n ? n : 1U);
    if (r && n) memcpy(r, src, n);
    return r;
}
static void fx_pool_reset(FxPool *p) {
    FxChunk **q = &p->spare;
    while (*q) q = &(*q)->next;
    *q = p->head;
    p->head = NULL;
}
static void fx_pool_free(FxPool *p) {
    if (p->arena) { p->head = NULL; return; }
    fx_pool_reset(p);
    while (p->spare) { FxChunk *n = p->spare->next; free(p->spare); p->spare = n; }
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

/* What a position of a family's transactions holds. */
enum { FX_POS_COMMON = 0,   /* an account no transaction of the batch may write and several name */
       FX_POS_HOT,          /* a shared account */
       FX_POS_OWN };        /* an account no other transaction names */
typedef struct FxForm {     /* form of a shared or own account: equal in every member */
    uint8_t  kind, exists, executable, pad;
    int32_t  gid;           /* shared account index, or -1 */
    uint64_t data_len, rent_epoch;
    uint8_t  owner[32];
} FxForm;

/* Where a transaction's record keeps what is its own: the lamports of its own accounts, their
 * addresses, their data and its instruction data, side by side at the same offsets in every member
 * of a family. Whatever may be a parameter is a word of it, and reading a batch's records is
 * reading memory in order. */
typedef struct FxLayout {
    uint32_t  n_own, size;
    uint32_t *data;         /* per own account */
    uint32_t *ix;           /* per instruction; the bytes that may be parameters start at a multiple of 8 */
} FxLayout;
#define FX_REC_MAX 32768U   /* a transaction with more of its own is executed in full */
static inline uint32_t fx_rec_lam(uint32_t w) { return 8U * w; }
static inline uint32_t fx_rec_key(const FxLayout *l, uint32_t w) { return 8U * l->n_own + 32U * w; }

/* How a parameter is read: `w` bytes at `off` of the record, or of the answers to a query. */
typedef struct FxGet { uint32_t off; uint16_t query; uint8_t w, answer; } FxGet;

/* The final image of an own account that the transaction may write. */
typedef struct FxImg {
    uint32_t acct;
    uint8_t  exists, touched, lam_ident, executable;
    uint8_t  owner[32];
    uint64_t lamports, data_len, rent_epoch;
    uint8_t *data;
    uint32_t id_lo, id_hi;  /* its ranges of `FxRec.ident` */
} FxImg;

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

/* A recorded path of a family. */
typedef struct FxRec {
    uint32_t     bail;
    TrjittSimErr err;
    uint64_t     units, fee, cu_room;
    FxRaw        raw;
    FxImg       *img;           /* per own writable account of the family (`FxFam.wpos`) */
    FxIdent     *ident;
    uint32_t     from;          /* the transaction it was sliced from */
    uint8_t      sound;         /* `execute` has confirmed it, under `tag` */
    uint8_t      asked;         /* ... or is about to be asked, in this reduction */
    uint64_t     weight;        /* transactions seen that it holds for, or that asked for it */
    uint32_t     tag;
    uint32_t     n_pda;
    FxPda       *pda;           /* as recorded, until the family's list has them */
    uint16_t     q[FX_MAX_PDA]; /* the family's query for each */
    uint8_t      q_bump[FX_MAX_PDA];
    uint32_t     q_uses[FX_MAX_PDA];
} FxRec;

/* Where a parameter's bytes are: width, account (or FX_PARAM_ACCT / FX_PDA_ACCT), offset. */
#define FX_PSRC(w, acct, off) (((uint64_t)(w) << 56) | ((uint64_t)(acct) << 32) | (uint64_t)(off))
#define FX_NOSRC UINT64_MAX
#define FX_PSRC_W(s)    ((uint32_t)((s) >> 56))
#define FX_PSRC_ACCT(s) ((uint32_t)((s) >> 32) & 0xFFU)
#define FX_PSRC_OFF(s)  ((uint32_t)(s))

typedef struct FxPatch { uint32_t img, off, width; } FxPatch;

/* A recorded path folded for a class. */
typedef struct FxPath {
    struct FxShape *sp;         /* NULL: nothing of it depends on anything */
    uint8_t      usable, folded, noop;  /* `noop`: Phase 2 has nothing to do */
    uint8_t      skipped;               /* the class is too small to try it (`fx_choose`) */
    uint32_t     bail;
    uint64_t    *psrc;          /* per varying parameter of the shape */
    FxGet       *pre, *post;    /* per parameter of those tapes */
    FxPatch     *patch;
    uint32_t     n_patch;
    uint32_t    *rec;           /* instructions each of the tape's calls took when recorded */
    uint32_t    *times;         /* how often the program makes the call */
    uint64_t    *pp;            /* per member: the reduce tape's parameters */
    uint64_t     hits, evals, weighed;
    int64_t      extra, extra_pos;
    size_t       param_base;    /* of `pp` in the published parameters */
} FxPath;

/* The answers to a family's query for a class: one when no member's own bytes enter it. */
typedef struct FxAns { uint8_t *ok, *bump, *addr; uint8_t constant, done; } FxAns;

/* The pre tapes of several paths of a class as one: what they share is computed once, and instead of
 * giving up at a guard it collects the paths the guard rules out. */
typedef struct FxUnion {
    uint32_t  set;              /* the paths it decides (0: none, each is checked by its own tape) */
    FxTapeX   x;                /* leaves the paths ruled out in word 0, then the parameters */
    FxGet    *get;              /* the words it reads */
    uint16_t *slot[FX_MAX_PATHS];   /* per path: where each parameter of its reduce tape is left */
} FxUnion;

typedef struct FxClass {
    uint32_t  fam, rep, n_members;
    uint32_t *mem;
    uint64_t  hash;
    uint32_t  tmpl;
    __uint128_t umask;
    FxForm   *form;         /* per account */
    FxLayout  lay;
    FxPath   *path;         /* per recorded path of the family */
    FxAns    *ans;
    uint32_t *adm;          /* per member: bit k set when it may take path k */
    uint32_t  redo;         /* paths to check members against */
    FxUnion   uni;
    uint8_t   order[FX_MAX_PATHS]; uint32_t n_order;
    uint32_t  max_loads;
    uint8_t   skips;        /* some record was not tried for it (`fx_choose`) */
    uint8_t   blocked;      /* a full execution took from under it what its folds rely on */
    uint8_t   moved;        /* ... or changed a byte of its shared accounts that no recorded path changes */
    size_t    out_base;
    uint32_t  next;         /* in its family */
} FxClass;

typedef struct FxFam {
    uint32_t   rep, n_members, first_cls, n_cls;
    uint32_t   n_accts;
    FxForm    *form;
    FxSymAcct *sym;
    uint8_t  **pmask;
    int        has_sym;
    FxLayout   lay;
    uint8_t   *own;         /* per account: index among its own accounts, or 0xFF */
    uint32_t   n_own, n_w;
    uint8_t   *wpos;        /* own accounts the transaction may write, in order */
    FxRec     *rec;
    uint32_t   n_rec, n_good, n_old;
    FxPda     *pda; uint32_t n_pda, cap_pda;
    uint32_t   pick[FX_PICKS]; uint32_t n_pick;
    uint8_t   *wit[FX_PICKS];
    uint64_t   why[FX_PICKS];
    uint32_t   like[FX_PICKS];      /* transactions seen that miss for the same reason */
    uint32_t   other[FX_PICKS];     /* one of them */
    uint32_t   vain, served;        /* records that did not serve the transactions they were made for, and that did */
} FxFam;

typedef struct FxFull { TrjittSimErr err; uint64_t units, fee; FxImg *img; uint32_t n_img, tag; } FxFull;

/* A transaction on a recorded path that `execute` is to confirm: the shared accounts it names
 * before and after it, as `fx_witness` packs them, and what became of the run. */
typedef struct FxCert { uint32_t tx, path; uint8_t *pre, *post; TrjittFissionRun *run; uint32_t tag; uint8_t agrees; } FxCert;

typedef struct FxTx {
    uint32_t  cls, rank;
    const uint8_t *rec;     /* what is its own (`FxLayout`); NULL when it is alone */
    FxFull   *full;         /* result of a full execution in Phase 2 */
    FxFull   *settled;      /* it fails, and has seen nothing that the batch changes: as executed in Phase 1 */
    uint8_t   force_full;   /* Phase 3 found its compute budget exceeded on the path taken */
    uint8_t   alone;        /* never grouped, never sliced */
    uint8_t   refused;      /* it names an account twice: no such message runs */
    uint8_t   passed;       /* the walk leaves it to full execution: too few are like it */
    uint8_t   taken;        /* path that held in Phase 2 (before it: in the walk), or FX_FULL */
} FxTx;
#define FX_FULL 0xFFU

typedef struct FxShapeCall {
    FxCall     c;           /* callee, frame, cell addresses */
    uint16_t   reg[5];
    uint16_t   in[FX_CALL_MAX_IN];
    uint16_t   at;          /* op index of its CALLF */
    uint8_t    claimed;     /* a native evaluation stood for it: check that against its own code */
    uint8_t    proved;      /* `native` divides, and has its count from the certificate (`fx_jit_exact`): there is nothing to check */
    FxCalleeFn native;
    uint64_t  *refuted;
} FxShapeCall;

typedef struct FxShape {
    uint64_t           hash;
    uint32_t           n_ops, n_params, n_calls, n_loads, n_patch, has_skip;
    TrjittFissionOp   *ops;         /* the folded path; values: [params | ops] */
    FxShapeCall       *calls;
    uint32_t           n_ro;
    const TrjittSimdProgram *ro[8]; /* programs whose read-only data its ROLOADs read */
    uint8_t           *varies;      /* per parameter: it is a transaction's own */
    uint64_t          *cval;        /* per parameter: its value where it is not */
    uint32_t           n_vary;
    uint32_t           members;
    /* the three tapes */
    FxTapeX            pre, red, post;
    uint32_t           has_pre, has_post;
    TrjittFissionShape pub;
    uint32_t           reducible, built;
    uint32_t           index;
    struct FxShape    *chain;
} FxShape;

typedef void (*FxJobFn)(TrjittFissionBatch *b, uint32_t tid);

typedef struct FxTmpl { uint32_t tx; __uint128_t shared; FxForm *form; } FxTmpl;
typedef struct FxProto { uint64_t hash; uint32_t tmpl, cls; __uint128_t umask; } FxProto;

typedef struct FxThread {
    FxPool    pool;
    uint64_t *v;            /* tape values */
    FxPdaSolver *pda;
    TrjittSimWorker *blind; /* for transactions no path holds for (`fx_job_settle`) */
    TrjittSimResult *blind_res;
    uint32_t  blind_bound;  /* ... has this batch's snapshot */
    FxTmpl   *tmpl; uint32_t n_tmpl, cap_tmpl;
    uint32_t *became; uint32_t n_became, cap_became;
    FxProto  *proto; uint32_t proto_cap, n_proto;
    uint8_t **diff; uint32_t cap_diff;      /* per class: the words of the records found to differ (0xFF) */
    uint64_t  st[8];
    uint64_t  own_refs, mismatches;
    uint8_t   wgrow, failed, primed;
    uint8_t   pad[64];
} FxThread;

typedef struct FxCalleeEnt { FxCall c; uint8_t known[5], out[4], proved; FxCalleeFn fn; struct FxCalleeEnt *next; } FxCalleeEnt;

struct TrjittFissionBatch {
    /* of the batch at hand: all of it is in the pools */
    const TrjittSimSnapshot *snap;
    const TrjittSimTx       *txs;       /* the caller's, or `resolved` */
    TrjittSimTx             *resolved;  /* them with the accounts of their lookup tables, */
    uint32_t                *own_tx;    /* and which of these hold memory */
    size_t                   n_own_tx;
    size_t                   n;

    uint64_t  *tab; size_t tab_cap;         /* addresses: see `fx_tab_put` */
    __uint128_t *umask;                     /* per transaction: positions its template does not share */
    uint32_t  *tmpl_of;
    FxTmpl    *tmpl; uint32_t n_tmpl;
    uint32_t  *cls_tab; size_t cls_cap;

    uint32_t   n_hot;
    FxHot     *hot;
    uint8_t  (*hot_keys)[32];
    uint8_t   *arena0, *arena, *ckpt;
    uint8_t   *wmap;        /* per shared byte: some recorded path changes it */
    uint8_t   *rmap;        /* per shared byte: some fold has taken it as the constant it is in `arena0` */
    size_t     arena_len;
    FxTx      *tx;
    FxClass   *cls;
    uint32_t   n_cls;
    FxFam     *fam;
    uint32_t   n_fam;

    FxShape  **shapes;
    uint32_t   n_shapes, cap_shapes;
    FxShape   *bucket[1024];
    FxCalleeEnt *callees;
    int        no_intrinsics, no_exact, reshape;
    uint64_t   refuted;

    /* items of the running jobs */
    struct FxSliceJob { uint32_t fam, pick, rec; } *slices;
    uint32_t  *work; size_t cap_work;
    size_t     adm_lo, adm_hi;
    uint32_t  *chg_off;
    uint64_t  *out_words; size_t n_out_words;
    TrjittFissionTxResult *results;
    TrjittSimAccountUpdate *changed;
    const uint8_t *full;                    /* transactions the caller wants executed in full */
    FxCert    *certs; size_t n_certs, cap_certs;
    size_t     next_cert;                   /* atomic: the next of them to run beside Phase 3 */
    int        save_all;                    /* keep the state before every transaction whose path is not known to be sound */
    size_t     n_changed, n_own_changed;

    /* the same as other reducers take it (`fx_publish`) */
    int                published, published_outs;
    TrjittPoolDigest  *digests; size_t n_digests;
    uint32_t          *digest_tx;
    uint8_t           *digest_path;
    TrjittFissionOut  *outs;
    uint64_t          *params; size_t n_params;

    int       redo, extracted, reduced, fold_invalid;
    TrjittFissionStats st;

    /* kept from batch to batch */
    TrjittFissionOptions opt;
    TrjittSimOptions sim;
    int              debug;
    uint32_t         n_threads;
    pthread_t       *threads;
    FxSlicer       **slicers;
    FxThread        *th;
    FxPool           pool;          /* the calling thread's serial work */
    FxCode          *code;
    int              keep;          /* the batch of a `TrjittPathStore`: tapes for any state of the accounts */
    pthread_mutex_t  shape_mu;
    pthread_mutex_t  mu;
    pthread_cond_t   cv_go, cv_done;
    FxJobFn          job;
    size_t           job_n;
    uint64_t         job_seq;
    uint32_t         job_left, quit;
    uint64_t         seq_open;      /* `job_seq` when the caller's threads were let in */
    size_t           next;          /* atomic chunk cursor */
    TrjittSimWorker *full_worker;   /* native execution, for Phase 2 */
    TrjittSimResult *full_res;
    TrjittFissionRun *full_run;
};

static inline int fx_tx_writable(const TrjittSimTx *tx, uint32_t a) {
    const uint32_t ns = tx->num_required_signatures;
    return a < ns - tx->num_readonly_signed || (a >= ns && a < (uint32_t)tx->static_accounts_len - tx->num_readonly_unsigned);
}

/* ---- threads ------------------------------------------------------------------------------------- */

typedef struct FxThreadArg { TrjittFissionBatch *b; uint32_t tid; } FxThreadArg;

/* Take part in every job after number `seen`, until the engine is closed. */
static void fx_serve(TrjittFissionBatch *b, uint32_t tid, uint64_t seen) {
    for (;;) {
        /* jobs of one phase follow each other within microseconds */
        for (uint32_t spin = 0U; spin < 4000U && __atomic_load_n(&b->job_seq, __ATOMIC_ACQUIRE) == seen; spin++) {
#if defined(__x86_64__)
            __builtin_ia32_pause();
#endif
        }
        pthread_mutex_lock(&b->mu);
        while (!b->quit && b->job_seq == seen) pthread_cond_wait(&b->cv_go, &b->mu);
        if (b->quit) { pthread_mutex_unlock(&b->mu); return; }
        seen = b->job_seq;
        FxJobFn fn = b->job;
        pthread_mutex_unlock(&b->mu);
        fn(b, tid);
        pthread_mutex_lock(&b->mu);
        if (--b->job_left == 0U) pthread_cond_signal(&b->cv_done);
        pthread_mutex_unlock(&b->mu);
    }
}

static void *fx_thread_main(void *p) {
    FxThreadArg *ta = (FxThreadArg *)p;
    TrjittFissionBatch *b = ta->b;
    const uint32_t tid = ta->tid;
    free(ta);
    fx_serve(b, tid, 0ULL);
    return NULL;
}

static void fx_quit(TrjittFissionBatch *b) {
    pthread_mutex_lock(&b->mu);
    b->quit = 1U;
    __atomic_store_n(&b->job_seq, b->job_seq + 1U, __ATOMIC_RELEASE);
    pthread_cond_broadcast(&b->cv_go);
    pthread_mutex_unlock(&b->mu);
}

void trjitt_fission_open(TrjittFissionBatch *b) {
    if (!b || !b->opt.external_threads) return;
    pthread_mutex_lock(&b->mu);
    b->quit = 0U; b->seq_open = b->job_seq;
    pthread_mutex_unlock(&b->mu);
}
void trjitt_fission_serve(TrjittFissionBatch *b, uint32_t thread) {
    if (b && b->opt.external_threads && thread > 0U && thread < b->n_threads) fx_serve(b, thread, b->seq_open);
}
void trjitt_fission_close(TrjittFissionBatch *b) {
    if (b && b->opt.external_threads) fx_quit(b);
}

/* Run `fn` on every thread (the caller is thread 0) and wait. */
static void fx_run_job(TrjittFissionBatch *b, FxJobFn fn, size_t items) {
    __atomic_store_n(&b->next, 0U, __ATOMIC_RELAXED);
    b->job_n = items;
    if (b->n_threads > 1U) {
        pthread_mutex_lock(&b->mu);
        b->job = fn; b->job_left = b->n_threads - 1U;
        __atomic_store_n(&b->job_seq, b->job_seq + 1U, __ATOMIC_RELEASE);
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
static int fx_failed(TrjittFissionBatch *b) {
    int f = 0;
    for (uint32_t t = 0U; t < b->n_threads; t++) f |= b->th[t].failed;
    return f;
}

/* ---- which accounts are shared ------------------------------------------------------------------------
 *
 * Every address of the batch is counted, but most of a transaction's addresses are those of a
 * transaction like it: only positions where it differs from its template go through the table.
 * An entry is a place where the address stands (transaction, position) with a tag of its hash
 * and two flags: named more than once, writable to someone. Both make an account shared; its
 * entry then holds the index of the shared account. */

#define FX_ENT_MANY  (1ULL << 63)
#define FX_ENT_WR    (1ULL << 62)
#define FX_ENT_HOT   (FX_ENT_MANY | FX_ENT_WR)
#define FX_ENT_ID    ((1ULL << 40) - 1ULL)
#define FX_ENT_TAG   (FX_ENT_WR - FX_ENT_ID - 1ULL)

static inline uint64_t fx_khash(const uint8_t k[32]) {
    uint64_t w[4];
    memcpy(w, k, 32U);
    uint64_t h = (w[0] ^ (w[1] * 0x9E3779B97F4A7C15ULL)) + (w[2] ^ (w[3] * 0xC2B2AE3D27D4EB4FULL)) * 0xD6E8FEB86659FD93ULL;
    h ^= h >> 32; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 29;
    return h;
}
static inline const uint8_t *fx_ent_key(const TrjittFissionBatch *b, uint64_t e) {
    const uint64_t id = (e & FX_ENT_ID) - 1ULL;
    return b->txs[id >> 7].static_accounts[id & 127ULL];
}
static void fx_became_hot(FxThread *th, uint32_t slot) {
    if (th->n_became == th->cap_became) {
        th->cap_became = th->cap_became ? th->cap_became * 2U : 256U;
        uint32_t *p = (uint32_t *)realloc(th->became, (size_t)th->cap_became * 4U);
        if (!p) { th->failed = 1U; return; }
        th->became = p;
    }
    th->became[th->n_became++] = slot;
}
static void fx_tab_put(TrjittFissionBatch *b, FxThread *th, size_t tx, uint32_t pos, uint64_t flags) {
    const uint8_t *k = b->txs[tx].static_accounts[pos];
    const uint64_t h = fx_khash(k), tag = (h >> 2) & FX_ENT_TAG;
    size_t s = (size_t)h & (b->tab_cap - 1U);
    const uint64_t mine = (((uint64_t)tx << 7) | pos) + 1ULL;
    for (;; s = (s + 1U) & (b->tab_cap - 1U)) {
        uint64_t e = __atomic_load_n(&b->tab[s], __ATOMIC_ACQUIRE);
        if (e == 0ULL) {
            const uint64_t ne = mine | tag | flags;
            if (__atomic_compare_exchange_n(&b->tab[s], &e, ne, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                if ((ne & FX_ENT_HOT) == FX_ENT_HOT) fx_became_hot(th, (uint32_t)s);
                return;
            }
        }
        if ((e & FX_ENT_TAG) != tag || memcmp(fx_ent_key(b, e), k, 32U) != 0) continue;
        const uint64_t want = flags | FX_ENT_MANY;
        if ((e & want) != want) {
            const uint64_t was = __atomic_fetch_or(&b->tab[s], want, __ATOMIC_ACQ_REL);
            if ((was & FX_ENT_HOT) != FX_ENT_HOT && ((was | want) & FX_ENT_HOT) == FX_ENT_HOT) fx_became_hot(th, (uint32_t)s);
        }
        return;
    }
}
static uint64_t fx_tab_get(const TrjittFissionBatch *b, const uint8_t *k, uint64_t h) {
    const uint64_t tag = (h >> 2) & FX_ENT_TAG;
    for (size_t s = (size_t)h & (b->tab_cap - 1U);; s = (s + 1U) & (b->tab_cap - 1U)) {
        const uint64_t e = b->tab[s];
        if (e == 0ULL) return 0ULL;
        if ((e & FX_ENT_TAG) != tag) continue;
        const uint8_t *q = ((e & FX_ENT_HOT) == FX_ENT_HOT) ? b->hot_keys[(e & FX_ENT_ID) - 1ULL] : fx_ent_key(b, e);
        if (memcmp(q, k, 32U) == 0) return e;
    }
}

static const uint8_t FX_COMPUTE_BUDGET[32] = { 3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231,
                                               188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0 };

/* The bytes of instruction `ix` that may be parameters: all but those of a ComputeBudget request, which are
 * the transaction's limits. What a path needs of them it asks of them itself: a program that branches on its
 * first byte leaves a guard on that byte, and so does the slicer on the number of a System instruction. */
static void fx_param_range(const TrjittSimTx *tx, uint32_t ix, uint32_t *lo, uint32_t *hi) {
    const TrjittSimCompiledIx *c = &tx->instructions[ix];
    const uint8_t *prog = tx->static_accounts[c->program_id_index % tx->static_accounts_len];
    *lo = 0U; *hi = 0U;
    if (c->program_id_index >= tx->static_accounts_len || memcmp(prog, FX_COMPUTE_BUDGET, 32U) == 0) return;
    *hi = (c->data_len <= FX_IX_PARAM_BYTES) ? c->data_len : 0U;
}

/* With both rules nothing depends on what a ComputeBudget instruction says. */
#define FX_HOST_RULES (TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE)
/* The limit of compute units is not part of a structure: whoever takes a path compares what it takes with
 * the limit he has. (It is, where the fee is computed from it.) */
static int fx_same_header(const TrjittSimTx *a, const TrjittSimTx *b) {
    return a->num_required_signatures == b->num_required_signatures && a->num_readonly_signed == b->num_readonly_signed &&
           a->num_readonly_unsigned == b->num_readonly_unsigned && a->static_accounts_len == b->static_accounts_len &&
           a->instructions_len == b->instructions_len && a->host_rules == b->host_rules &&
           (!(a->host_rules & TRJITT_SIM_HOST_LIMITS) ||
            (a->heap_bytes == b->heap_bytes && ((a->host_rules & TRJITT_SIM_HOST_FEE) || a->cu_limit == b->cu_limit)));
}
static inline uint64_t fx_limit_of(const TrjittSimTx *tx) { return tx->cu_limit > FX_CU_MAX ? FX_CU_MAX : tx->cu_limit; }
/* The same instructions over the same positions, up to bytes that may be parameters. The programs
 * are compared by the caller: `fx_param_range` is asked about `a` only. */
static int fx_same_ixs(const TrjittSimTx *a, const TrjittSimTx *b) {
    for (uint32_t i = 0U; i < a->instructions_len; i++) {
        const TrjittSimCompiledIx *x = &a->instructions[i], *y = &b->instructions[i];
        uint32_t lo, hi;
        if (x->program_id_index != y->program_id_index || x->accounts_len != y->accounts_len || x->data_len != y->data_len) return 0;
        if (x->accounts != y->accounts && x->accounts_len && memcmp(x->accounts, y->accounts, x->accounts_len) != 0) return 0;
        if (x->data == y->data) continue;
        if ((a->host_rules & FX_HOST_RULES) == FX_HOST_RULES && x->program_id_index < a->static_accounts_len &&
            memcmp(a->static_accounts[x->program_id_index], FX_COMPUTE_BUDGET, 32U) == 0) continue;
        fx_param_range(a, i, &lo, &hi);
        if (lo && memcmp(x->data, y->data, lo) != 0) return 0;
        if (hi < x->data_len && memcmp(x->data + hi, y->data + hi, x->data_len - hi) != 0) return 0;
    }
    return 1;
}
static inline __uint128_t fx_bit128(uint32_t p) { return (__uint128_t)1 << p; }
static inline __uint128_t fx_all128(uint32_t n) { return n >= 128U ? ~(__uint128_t)0 : fx_bit128(n) - 1; }
static inline uint32_t fx_pop128(__uint128_t m) { return (uint32_t)__builtin_popcountll((uint64_t)m) + (uint32_t)__builtin_popcountll((uint64_t)(m >> 64)); }
static inline uint32_t fx_low128(__uint128_t m) { return (uint64_t)m ? (uint32_t)__builtin_ctzll((uint64_t)m) : 64U + (uint32_t)__builtin_ctzll((uint64_t)(m >> 64)); }

/* Positions a program is named at are never parameters. */
static __uint128_t fx_programs(const TrjittSimTx *tx) {
    __uint128_t m = 0;
    for (uint32_t i = 0U; i < tx->instructions_len; i++) m |= fx_bit128(tx->instructions[i].program_id_index & 127U);
    return m;
}

/* Is that an account is named twice all there is to say of the message? (What the engine looks at before, and a caller
 * that executes itself, may have another answer.) */
static int fx_refuses_twice(const TrjittFissionBatch *b, const TrjittSimTx *tx) {
    const uint32_t n = tx->static_accounts_len, s = tx->num_required_signatures;
    return !b->opt.execute && !b->sim.check_blockhash && s > 0U && s <= n && tx->num_readonly_signed <= s && tx->num_readonly_unsigned <= n - s;
}

static void fx_job_match(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    for (;;) {
        size_t end, at = fx_take(b, 512U, &end);
        if (at >= b->job_n) return;
        for (size_t i = at; i < end; i++) {
            const TrjittSimTx *tx = &b->txs[i];
            const uint32_t n = tx->static_accounts_len;
            const __uint128_t all = fx_all128(n);
            b->umask[i] = all; b->tmpl_of[i] = UINT32_MAX;
            int alone = (b->full && b->full[i]) || tx->address_table_lookups_len != 0U || n >= FX_PDA_ACCT || tx->instructions_len > 255U || tx->instructions_len == 0U ||
                        b->sim.sig_verify || tx->num_required_signatures > n;
            for (uint32_t k = 0U; k < tx->instructions_len && !alone; k++) {
                const TrjittSimCompiledIx *c = &tx->instructions[k];
                alone = c->program_id_index >= n || (c->accounts_len && !c->accounts) || (c->data_len && !c->data);
                for (uint32_t q = 0U; q < c->accounts_len && !alone; q++) alone = c->accounts[q] >= n;
            }
            __uint128_t un = all;
            uint32_t use = UINT32_MAX;
            for (uint32_t back = 0U; back < th->n_tmpl && back < 8U && !alone; back++) {
                const uint32_t ti = th->n_tmpl - 1U - back;
                const TrjittSimTx *t = &b->txs[th->tmpl[ti].tx];
                if (!fx_same_header(t, tx)) continue;
                __uint128_t ne = 0;
                for (uint32_t a = 0U; a < n; a++) {
                    uint64_t x[4], y[4];
                    memcpy(x, t->static_accounts[a], 32U); memcpy(y, tx->static_accounts[a], 32U);
                    ne |= (__uint128_t)(((x[0] ^ y[0]) | (x[1] ^ y[1]) | (x[2] ^ y[2]) | (x[3] ^ y[3])) != 0ULL) << a;
                }
                if (fx_pop128(ne) * 2U > n || (ne & fx_programs(t)) != 0 || !fx_same_ixs(t, tx)) continue;
                if (b->sim.check_blockhash && memcmp(t->recent_blockhash, tx->recent_blockhash, 32U) != 0) continue;
                un = ne; use = ti;
                break;
            }
            /* no address twice in one transaction */
            for (__uint128_t m = un; m && !alone; m &= m - 1) {
                const uint32_t p = fx_low128(m);
                uint64_t x;
                memcpy(&x, tx->static_accounts[p], 8U);
                for (uint32_t a = 0U; a < n; a++) {
                    uint64_t y;
                    memcpy(&y, tx->static_accounts[a], 8U);
                    if (x == y && a != p && memcmp(tx->static_accounts[a], tx->static_accounts[p], 32U) == 0) { alone = 1; b->tx[i].refused = (uint8_t)fx_refuses_twice(b, tx); break; }
                }
            }
            b->tx[i].alone = (uint8_t)alone;
            if (alone) { th->own_refs += n; continue; }
            if (use == UINT32_MAX) {
                if (th->n_tmpl == th->cap_tmpl) {
                    th->cap_tmpl = th->cap_tmpl ? th->cap_tmpl * 2U : 64U;
                    FxTmpl *p = (FxTmpl *)realloc(th->tmpl, (size_t)th->cap_tmpl * sizeof(FxTmpl));
                    if (!p) { th->failed = 1U; return; }
                    th->tmpl = p;
                }
                use = th->n_tmpl++;
                th->tmpl[use].tx = (uint32_t)i; th->tmpl[use].shared = 0; th->tmpl[use].form = NULL;
                th->own_refs += n;
                un = 0;
            } else {
                th->tmpl[use].shared |= all & ~un;
                th->own_refs += fx_pop128(un);
            }
            b->umask[i] = un;
            b->tmpl_of[i] = (tid << 24) | use;
        }
    }
}

static void fx_job_count(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    for (;;) {
        size_t end, at = fx_take(b, 512U, &end);
        if (at >= b->job_n) return;
        for (size_t i = at; i < end; i++) {
            if (i >= b->n) {        /* a template's own positions */
                const FxTmpl *t = &b->tmpl[i - b->n];
                const TrjittSimTx *tx = &b->txs[t->tx];
                for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
                    fx_tab_put(b, th, t->tx, a, (fx_tx_writable(tx, a) ? FX_ENT_WR : 0ULL) | (((t->shared >> a) & 1) ? FX_ENT_MANY : 0ULL));
                }
                continue;
            }
            const TrjittSimTx *tx = &b->txs[i];
            for (__uint128_t m = b->umask[i]; m; m &= m - 1) {
                const uint32_t a = fx_low128(m);
                fx_tab_put(b, th, i, a, fx_tx_writable(tx, a) ? FX_ENT_WR : 0ULL);
            }
        }
    }
}

static void fx_job_clear(TrjittFissionBatch *b, uint32_t tid) {
    (void)tid;
    const size_t len = b->tab_cap * 8U;
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) return;
        memset((uint8_t *)b->tab + at * FX_CHUNK, 0, (len - at * FX_CHUNK < FX_CHUNK) ? len - at * FX_CHUNK : FX_CHUNK);
    }
}

static int fx_cmp_key(const void *x, const void *y) { return memcmp(x, y, 32U); }

static int fx_find_hot(TrjittFissionBatch *b) {
    fx_run_job(b, fx_job_match, b->n);
    if (fx_failed(b)) return -1;
    size_t refs = 0U;
    uint32_t base[256];
    for (uint32_t t = 0U; t < b->n_threads; t++) { base[t] = b->n_tmpl; b->n_tmpl += b->th[t].n_tmpl; refs += b->th[t].own_refs; }
    b->tmpl = (FxTmpl *)fx_alloc(&b->pool, ((size_t)b->n_tmpl + 1U) * sizeof(FxTmpl));
    b->tab_cap = 1024U;
    while (b->tab_cap < refs * 2U) b->tab_cap <<= 1;
    b->tab = (uint64_t *)fx_alloc(&b->pool, b->tab_cap * 8U);
    if (!b->tmpl || !b->tab) return -1;
    fx_run_job(b, fx_job_clear, (b->tab_cap * 8U + FX_CHUNK - 1U) / FX_CHUNK);
    for (uint32_t t = 0U; t < b->n_threads; t++) if (b->th[t].n_tmpl) memcpy(&b->tmpl[base[t]], b->th[t].tmpl, (size_t)b->th[t].n_tmpl * sizeof(FxTmpl));
    for (size_t i = 0U; i < b->n; i++) if (b->tmpl_of[i] != UINT32_MAX) b->tmpl_of[i] = base[b->tmpl_of[i] >> 24] + (b->tmpl_of[i] & 0xFFFFFFU);
    fx_run_job(b, fx_job_count, b->n + b->n_tmpl);
    if (fx_failed(b)) return -1;

    /* the shared accounts in order of address: the layout does not depend on who found them */
    uint32_t n_hot = 0U;
    for (uint32_t t = 0U; t < b->n_threads; t++) n_hot += b->th[t].n_became;
    typedef struct { uint8_t key[32]; uint32_t slot; } HotKey;
    HotKey *hk = (HotKey *)malloc(((size_t)n_hot + 1U) * sizeof(HotKey));
    b->n_hot = n_hot;
    b->hot = (FxHot *)fx_zalloc(&b->pool, ((size_t)n_hot + 1U) * sizeof(FxHot));
    b->hot_keys = (uint8_t (*)[32])fx_zalloc(&b->pool, ((size_t)n_hot + 1U) * 32U);
    if (!hk || !b->hot || !b->hot_keys) { free(hk); return -1; }
    uint32_t q = 0U;
    for (uint32_t t = 0U; t < b->n_threads; t++) for (uint32_t k = 0U; k < b->th[t].n_became; k++, q++) {
        hk[q].slot = b->th[t].became[k];
        memcpy(hk[q].key, fx_ent_key(b, b->tab[hk[q].slot]), 32U);
    }
    qsort(hk, n_hot, sizeof(HotKey), fx_cmp_key);
    size_t off = 0U;
    for (uint32_t g = 0U; g < n_hot; g++) {
        FxHot *h = &b->hot[g];
        TrjittSimAccountView v;
        memset(&v, 0, sizeof(v));
        memcpy(h->key, hk[g].key, 32U); memcpy(b->hot_keys[g], hk[g].key, 32U);
        b->tab[hk[g].slot] = (b->tab[hk[g].slot] & ~FX_ENT_ID) | ((uint64_t)g + 1ULL);
        if (trjitt_sim_snapshot_get_account(b->snap, h->key, &v) == 0) {
            memcpy(h->owner, v.owner, 32U);
            h->rent_epoch = v.rent_epoch; h->executable = v.executable;
            h->data_len = (uint32_t)v.data_len;
        } else h->rent_epoch = UINT64_MAX;
        h->lam_off = (uint32_t)off; h->data_off = (uint32_t)off + 8U;
        off += 8U + (((size_t)h->data_len + 7U) & ~(size_t)7U);
        if (off > 0xFFFFFFF0ULL) { free(hk); return -1; }
    }
    free(hk);
    b->arena_len = off;
    b->arena0 = (uint8_t *)fx_zalloc(&b->pool, off + 64U);
    b->arena  = (uint8_t *)fx_zalloc(&b->pool, off + 64U);
    b->ckpt   = (uint8_t *)fx_zalloc(&b->pool, off + 64U);
    b->wmap   = (uint8_t *)fx_zalloc(&b->pool, off + 64U);
    b->rmap   = (uint8_t *)fx_zalloc(&b->pool, off + 64U);
    if (!b->arena0 || !b->arena || !b->ckpt || !b->wmap || !b->rmap) return -1;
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

/* ---- families and classes ------------------------------------------------------------------------- */

static void fx_form_of(const TrjittFissionBatch *b, uint64_t ent, FxForm *f) {
    memset(f, 0, sizeof(*f));
    f->gid = -1;
    f->kind = ((ent & FX_ENT_HOT) == FX_ENT_HOT) ? FX_POS_HOT : (ent & FX_ENT_MANY) ? FX_POS_COMMON : FX_POS_OWN;
    if (f->kind != FX_POS_HOT) return;
    f->gid = (int32_t)(ent & FX_ENT_ID) - 1;
    const FxHot *h = &b->hot[f->gid];
    uint64_t lam;
    memcpy(&lam, b->arena0 + h->lam_off, 8U);
    f->exists = lam != 0ULL; f->executable = h->executable;
    f->data_len = h->data_len; f->rent_epoch = h->rent_epoch;
    memcpy(f->owner, h->owner, 32U);
}
static void fx_form_own(const TrjittSimAccountRef *r, FxForm *f) {
    if (!r->owner) { f->rent_epoch = UINT64_MAX; return; }
    f->exists = r->lamports != 0ULL; f->executable = r->executable;
    f->data_len = r->data_len; f->rent_epoch = r->rent_epoch;
    memcpy(f->owner, r->owner, 32U);
}
static inline int fx_same_form(const FxForm *x, const FxForm *y) {
    return x->kind == y->kind && x->exists == y->exists && x->executable == y->executable && x->data_len == y->data_len &&
           x->rent_epoch == y->rent_epoch && memcmp(x->owner, y->owner, 32U) == 0;
}
static inline uint64_t fx_mix(uint64_t h, uint64_t x) { h = (h ^ x) * 0x9FB21C651E98DF25ULL; return h ^ (h >> 32); }
static uint64_t fx_form_hash(uint64_t h, const FxForm *f) {
    uint64_t w[4];
    memcpy(w, f->owner, 32U);
    h = fx_mix(h, ((uint64_t)f->kind << 8) | ((uint64_t)f->exists << 1) | f->executable);
    h = fx_mix(h, f->data_len); h = fx_mix(h, f->rent_epoch);
    return fx_mix(fx_mix(h, w[0] ^ w[1]), w[2] ^ w[3]);
}

/* Is transaction `i`, whose forms are `f`, of class `c`? (`form` holds only the positions in
 * `check` that the template does not settle.) */
static int fx_in_class(const TrjittFissionBatch *b, const FxClass *c, size_t i, const FxForm *f, __uint128_t check) {
    for (__uint128_t m = check; m; m &= m - 1) {
        const uint32_t a = fx_low128(m);
        const FxForm *x = &c->form[a];
        if (x->kind != f[a].kind) return 0;
        if (x->kind == FX_POS_HOT) { if (x->gid != f[a].gid) return 0; }
        else if (x->kind == FX_POS_OWN) { if (x->executable || !fx_same_form(x, &f[a])) return 0; }
        else if (memcmp(b->txs[c->rep].static_accounts[a], b->txs[i].static_accounts[a], 32U) != 0) return 0;
    }
    return 1;
}

static int fx_layout(TrjittFissionBatch *b, const TrjittSimTx *tx, const FxForm *form, FxLayout *l) {
    uint32_t w = 0U;
    uint64_t at;
    memset(l, 0, sizeof(*l));
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) l->n_own += (form[a].kind == FX_POS_OWN);
    l->data = (uint32_t *)fx_alloc(&b->pool, ((size_t)l->n_own + 1U) * 4U);
    l->ix = (uint32_t *)fx_alloc(&b->pool, ((size_t)tx->instructions_len + 1U) * 4U);
    if (!l->data || !l->ix) return -1;
    at = 40ULL * l->n_own;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        if (form[a].kind != FX_POS_OWN) continue;
        l->data[w++] = (uint32_t)at;
        at += (form[a].data_len + 7ULL) & ~7ULL;
        if (at > FX_REC_MAX) return 0;      /* `size` stays 0 */
    }
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        uint32_t lo, hi;
        fx_param_range(tx, k, &lo, &hi);
        l->ix[k] = (uint32_t)at + ((8U - lo) & 7U);
        at = (l->ix[k] + (uint64_t)tx->instructions[k].data_len + 7ULL) & ~7ULL;
        if (at > FX_REC_MAX) return 0;
    }
    l->size = (uint32_t)at + 8U;
    return 0;
}

static uint32_t fx_class_of(TrjittFissionBatch *b, size_t i, const FxForm *f) {
    const TrjittSimTx *tx = &b->txs[i];
    const uint32_t n = tx->static_accounts_len;
    uint64_t h = fx_mix(0x1234567ULL, ((uint64_t)n << 32) | tx->instructions_len);
    for (uint32_t a = 0U; a < n; a++) {
        if (f[a].kind == FX_POS_HOT) h = fx_mix(h, (uint64_t)(uint32_t)f[a].gid | (1ULL << 40));
        else if (f[a].kind == FX_POS_OWN) h = fx_form_hash(h, &f[a]);
        else h = fx_mix(h, fx_khash(tx->static_accounts[a]));
    }
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[k];
        h = fx_mix(h, ((uint64_t)c->program_id_index << 40) | ((uint64_t)c->accounts_len << 20) | c->data_len);
        for (uint32_t q = 0U; q < c->accounts_len; q++) h = fx_mix(h, c->accounts[q]);
    }
    uint32_t ci = UINT32_MAX;
    pthread_mutex_lock(&b->shape_mu);
    size_t s = (size_t)h & (b->cls_cap - 1U);
    const __uint128_t all = fx_all128(n), progs = fx_programs(tx);
    for (; b->cls_tab[s] && !b->tx[i].alone; s = (s + 1U) & (b->cls_cap - 1U)) {
        const FxClass *c = &b->cls[b->cls_tab[s] - 1U];
        const TrjittSimTx *r = &b->txs[c->rep];
        if (c->hash != h || !fx_same_header(r, tx) || !fx_in_class(b, c, i, f, all) || !fx_same_ixs(r, tx)) continue;
        if (b->sim.check_blockhash && memcmp(r->recent_blockhash, tx->recent_blockhash, 32U) != 0) continue;
        int same = 1;
        for (__uint128_t m = progs; m && same; m &= m - 1) same = memcmp(r->static_accounts[fx_low128(m)], tx->static_accounts[fx_low128(m)], 32U) == 0;
        if (!same) continue;
        ci = b->cls_tab[s] - 1U;
        break;
    }
    if (ci == UINT32_MAX) {
        FxForm *copy = (FxForm *)fx_dup(&b->pool, f, (size_t)n * sizeof(FxForm));
        if (copy) {
            ci = b->n_cls++;
            FxClass *c = &b->cls[ci];
            memset(c, 0, sizeof(*c));
            c->rep = (uint32_t)i; c->hash = h; c->form = copy;
            if (fx_layout(b, tx, copy, &c->lay) != 0) { b->n_cls--; pthread_mutex_unlock(&b->shape_mu); return UINT32_MAX; }
            if (!b->tx[i].alone) b->cls_tab[s] = ci + 1U;
        }
    }
    pthread_mutex_unlock(&b->shape_mu);
    return ci;
}

/* Mark in `m` the words in which records `x` and `y` differ. */
static inline void fx_diff_rec(uint8_t *m, const uint8_t *x, const uint8_t *y, uint32_t size) {
    const uint64_t *a = (const uint64_t *)(const void *)x, *b = (const uint64_t *)(const void *)y;
    uint64_t *k = (uint64_t *)(void *)m, any = 0ULL;
    const uint32_t n = size / 8U;
    for (uint32_t q = 0U; q < n; q++) any |= (a[q] ^ b[q]) & ~k[q];
    if (!any) return;                       /* nothing that is not known to vary */
    for (uint32_t q = 0U; q < n; q++) if (a[q] != b[q]) k[q] = UINT64_MAX;
}
static uint8_t *fx_thread_diff(FxThread *th, uint32_t cls, uint32_t size) {
    if (cls >= th->cap_diff) {
        uint32_t cap = th->cap_diff ? th->cap_diff : 64U;
        while (cap <= cls) cap *= 2U;
        uint8_t **p = (uint8_t **)realloc(th->diff, (size_t)cap * sizeof(uint8_t *));
        if (!p) return NULL;
        memset(p + th->cap_diff, 0, (size_t)(cap - th->cap_diff) * sizeof(uint8_t *));
        th->diff = p; th->cap_diff = cap;
    }
    if (!th->diff[cls]) th->diff[cls] = (uint8_t *)fx_zalloc(&th->pool, size);
    return th->diff[cls];
}

static FxProto *fx_proto(FxThread *th, uint64_t h, uint32_t tmpl, __uint128_t um) {
    if (th->n_proto * 2U >= th->proto_cap) {
        const uint32_t cap = th->proto_cap ? th->proto_cap * 2U : 256U;
        FxProto *p = (FxProto *)calloc(cap, sizeof(FxProto));
        if (!p) return NULL;
        for (uint32_t k = 0U; k < th->proto_cap; k++) {
            if (!th->proto[k].hash) continue;
            uint32_t s = (uint32_t)th->proto[k].hash & (cap - 1U);
            while (p[s].hash) s = (s + 1U) & (cap - 1U);
            p[s] = th->proto[k];
        }
        free(th->proto);
        th->proto = p; th->proto_cap = cap;
    }
    h |= 1ULL;
    uint32_t s = (uint32_t)h & (th->proto_cap - 1U);
    for (; th->proto[s].hash; s = (s + 1U) & (th->proto_cap - 1U)) {
        FxProto *p = &th->proto[s];
        if (p->hash == h && p->tmpl == tmpl && p->umask == um) return p;
    }
    th->proto[s] = (FxProto){ h, tmpl, UINT32_MAX, um };
    th->n_proto++;
    return &th->proto[s];
}

static void fx_job_forms(TrjittFissionBatch *b, uint32_t tid) {
    (void)tid;
    for (;;) {
        size_t end, at = fx_take(b, 4U, &end);
        if (at >= b->job_n) return;
        for (size_t k = at; k < end; k++) {
            const TrjittSimTx *tx = &b->txs[b->tmpl[k].tx];
            for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
                const uint8_t *key = tx->static_accounts[a];
                fx_form_of(b, fx_tab_get(b, key, fx_khash(key)), &b->tmpl[k].form[a]);
            }
        }
    }
}

static void fx_job_classes(TrjittFissionBatch *b, uint32_t tid) {
    enum { GROUP = 32, MAXQ = GROUP * 128 };
    FxThread *th = &b->th[tid];
    FxForm *forms = (FxForm *)malloc((size_t)GROUP * 128U * sizeof(FxForm));
    const uint8_t **keys = (const uint8_t **)malloc((size_t)MAXQ * sizeof(uint8_t *));
    uint64_t *hash = (uint64_t *)malloc((size_t)MAXQ * 8U);
    TrjittSimAccountRef *refs = (TrjittSimAccountRef *)malloc((size_t)MAXQ * sizeof(TrjittSimAccountRef));
    if (!forms || !keys || !hash || !refs) { th->failed = 1U; goto done; }
    for (;;) {
        size_t end, at = fx_take(b, GROUP, &end);
        if (at >= b->job_n) break;
        /* positions the template does not settle: look their addresses up */
        size_t nq = 0U;
        for (size_t i = at; i < end; i++) {
            const FxTmpl *t = (b->tmpl_of[i] != UINT32_MAX) ? &b->tmpl[b->tmpl_of[i]] : NULL;
            const TrjittSimTx *tx = &b->txs[i];
            __uint128_t um = b->umask[i];
            if (t) um |= fx_all128(tx->static_accounts_len) & ~t->shared;
            for (__uint128_t m = um; m; m &= m - 1) {
                keys[nq] = tx->static_accounts[fx_low128(m)];
                hash[nq] = fx_khash(keys[nq]);
                __builtin_prefetch(&b->tab[hash[nq] & (b->tab_cap - 1U)]);
                nq++;
            }
        }
        size_t q = 0U, nr = 0U;
        for (size_t i = at; i < end; i++) {
            const FxTmpl *t = (b->tmpl_of[i] != UINT32_MAX) ? &b->tmpl[b->tmpl_of[i]] : NULL;
            FxForm *f = &forms[(i - at) * 128U];
            const uint32_t n = b->txs[i].static_accounts_len;
            __uint128_t um = b->umask[i];
            if (t) um |= fx_all128(n) & ~t->shared;
            for (__uint128_t m = um; m; m &= m - 1, q++) {
                const uint32_t a = fx_low128(m);
                fx_form_of(b, fx_tab_get(b, keys[q], hash[q]), &f[a]);
                if (f[a].kind == FX_POS_OWN) keys[nr++] = keys[q];
            }
        }
        trjitt_sim_snapshot_find_accounts(b->snap, keys, nr, refs);
        size_t r = 0U;
        for (size_t i = at; i < end; i++) {
            const FxTmpl *t = (b->tmpl_of[i] != UINT32_MAX) ? &b->tmpl[b->tmpl_of[i]] : NULL;
            FxForm *f = &forms[(i - at) * 128U];
            const TrjittSimTx *tx = &b->txs[i];
            FxTx *x = &b->tx[i];
            const uint32_t n = tx->static_accounts_len;
            const __uint128_t all = fx_all128(n);
            __uint128_t um = b->umask[i];
            if (t) um |= all & ~t->shared;
            const TrjittSimAccountRef *mine = &refs[r];
            uint64_t h = fx_mix(0x51ED270BULL, b->tmpl_of[i]);
            h = fx_mix(fx_mix(h, (uint64_t)um), (uint64_t)(um >> 64));
            for (__uint128_t m = um; m; m &= m - 1) {
                const uint32_t a = fx_low128(m);
                if (f[a].kind == FX_POS_OWN) {
                    fx_form_own(&refs[r++], &f[a]);
                    h = fx_form_hash(h, &f[a]);
                } else h = fx_mix(h, (f[a].kind == FX_POS_HOT) ? (uint64_t)(uint32_t)f[a].gid : fx_khash(tx->static_accounts[a]));
            }
            FxProto *p = t ? fx_proto(th, h, b->tmpl_of[i], um) : NULL;
            if (p && p->cls != UINT32_MAX && fx_in_class(b, &b->cls[p->cls], i, f, um)) x->cls = p->cls;
            else {
                if (t) for (__uint128_t m = all & ~um; m; m &= m - 1) { const uint32_t a = fx_low128(m); f[a] = t->form[a]; }
                x->cls = fx_class_of(b, i, f);
                if (x->cls == UINT32_MAX) { th->failed = 1U; goto done; }
                if (p) p->cls = x->cls;
            }
            const FxLayout *lay = &b->cls[x->cls].lay;
            if (x->alone || !lay->size) { x->alone = 1U; continue; }
            uint8_t *rec = (uint8_t *)fx_alloc(&th->pool, lay->size);
            if (!rec) { th->failed = 1U; goto done; }
            uint32_t w = 0U;
            for (__uint128_t m = um; m; m &= m - 1) {
                const uint32_t a = fx_low128(m);
                if (f[a].kind != FX_POS_OWN) continue;
                memcpy(rec + fx_rec_lam(w), &mine[w].lamports, 8U);
                memcpy(rec + fx_rec_key(lay, w), tx->static_accounts[a], 32U);
                const uint32_t len = (uint32_t)f[a].data_len, at8 = lay->data[w];
                if (len & 7U) memset(rec + at8 + (len & ~7U), 0, 8U);
                if (len) { memcpy(rec + at8, mine[w].data, len); }
                w++;
            }
            for (uint32_t k = 0U; k < tx->instructions_len; k++) {
                const TrjittSimCompiledIx *c = &tx->instructions[k];
                const uint32_t from = lay->ix[k] & ~7U, to = (k + 1U < tx->instructions_len) ? lay->ix[k + 1U] & ~7U : lay->size;
                memset(rec + from, 0, to - from);
                if (c->data_len) memcpy(rec + lay->ix[k], c->data, c->data_len);
            }
            x->rec = rec;
        }
    }
done:
    free(forms); free(keys); free(hash); free(refs);
}

/* In what the members of each class differ from its first one. */
static void fx_job_diffs(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    for (;;) {
        size_t end, at = fx_take(b, 256U, &end);
        if (at >= b->job_n) return;
        for (size_t i = at; i < end; i++) {
            const FxClass *c = &b->cls[b->tx[i].cls];
            if (c->rep == (uint32_t)i || b->tx[i].alone) continue;
            uint8_t *d = fx_thread_diff(th, b->tx[i].cls, c->lay.size);
            if (!d) { th->failed = 1U; return; }
            fx_diff_rec(d, b->tx[i].rec, b->tx[c->rep].rec, c->lay.size);
        }
    }
}

/* The family of each class, and what is symbolic in it. */
static int fx_find_families(TrjittFissionBatch *b) {
    size_t cap = 64U;
    while (cap < (size_t)b->n_cls * 2U) cap <<= 1;
    uint32_t *tab = (uint32_t *)calloc(cap, 4U);
    uint64_t *hs = (uint64_t *)calloc((size_t)b->n_cls + 1U, 8U);
    b->fam = (FxFam *)fx_zalloc(&b->pool, ((size_t)b->n_cls + 1U) * sizeof(FxFam));
    uint8_t **diff = (uint8_t **)calloc((size_t)b->n_cls + 1U, sizeof(uint8_t *));
    int rc = -1;
    if (!tab || !hs || !b->fam || !diff) goto done;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        const TrjittSimTx *tx = &b->txs[c->rep];
        const uint32_t n = tx->static_accounts_len;
        const int alone = b->tx[c->rep].alone;
        uint64_t h = fx_mix(0xFA31ULL, ((uint64_t)n << 32) | tx->instructions_len);
        for (uint32_t a = 0U; a < n; a++) h = (c->form[a].kind == FX_POS_COMMON) ? fx_mix(h, fx_khash(tx->static_accounts[a])) : fx_form_hash(h, &c->form[a]);
        size_t s = (size_t)h & (cap - 1U);
        uint32_t fi = UINT32_MAX;
        for (; tab[s] && !alone; s = (s + 1U) & (cap - 1U)) {
            const FxFam *f = &b->fam[tab[s] - 1U];
            const TrjittSimTx *r = &b->txs[f->rep];
            if (hs[tab[s] - 1U] != h || !fx_same_header(r, tx) || !fx_same_ixs(r, tx)) continue;
            int same = !b->sim.check_blockhash || memcmp(r->recent_blockhash, tx->recent_blockhash, 32U) == 0;
            for (uint32_t a = 0U; a < n && same; a++) {
                same = fx_same_form(&f->form[a], &c->form[a]) &&
                       (c->form[a].kind != FX_POS_COMMON || memcmp(r->static_accounts[a], tx->static_accounts[a], 32U) == 0) &&
                       /* a program keeps its address */
                       (!((c->form[a].executable) || ((fx_programs(tx) >> a) & 1)) || memcmp(r->static_accounts[a], tx->static_accounts[a], 32U) == 0);
            }
            if (same) { fi = tab[s] - 1U; break; }
        }
        if (fi == UINT32_MAX) {
            fi = b->n_fam++;
            FxFam *f = &b->fam[fi];
            hs[fi] = h;
            if (!alone) tab[s] = fi + 1U;
            f->rep = c->rep; f->n_accts = n; f->form = c->form; f->lay = c->lay; f->first_cls = UINT32_MAX;
            f->own = (uint8_t *)fx_alloc(&b->pool, (size_t)n + 1U);
            f->wpos = (uint8_t *)fx_alloc(&b->pool, (size_t)n + 1U);
            f->sym = (FxSymAcct *)fx_zalloc(&b->pool, ((size_t)n + 1U) * sizeof(FxSymAcct));
            f->rec = (FxRec *)fx_zalloc(&b->pool, (size_t)b->opt.max_paths * sizeof(FxRec));
            if (!f->own || !f->wpos || !f->sym || !f->rec) goto done;
            if (!alone) { diff[fi] = (uint8_t *)fx_zalloc(&b->pool, f->lay.size); if (!diff[fi]) goto done; }
            for (uint32_t a = 0U; a < n; a++) {
                f->own[a] = 0xFFU;
                if (c->form[a].kind != FX_POS_OWN) continue;
                f->own[a] = (uint8_t)f->n_own++;
                if (fx_tx_writable(tx, a)) f->wpos[f->n_w++] = (uint8_t)a;
            }
        }
        FxFam *f = &b->fam[fi];
        c->fam = fi; c->next = f->first_cls; f->first_cls = ci;
        f->n_cls++; f->n_members += c->n_members;
        for (uint32_t t = 0U; t < b->n_threads; t++) {
            if (ci >= b->th[t].cap_diff || !b->th[t].diff[ci]) continue;
            for (uint32_t k = 0U; k < f->lay.size; k++) diff[fi][k] |= b->th[t].diff[ci][k];
        }
        if (c->rep != f->rep) {
            fx_diff_rec(diff[fi], b->tx[c->rep].rec, b->tx[f->rep].rec, f->lay.size);
            const TrjittSimTx *r = &b->txs[f->rep];
            for (uint32_t a = 0U; a < n; a++) if (c->form[a].kind == FX_POS_HOT && memcmp(r->static_accounts[a], tx->static_accounts[a], 32U) != 0) f->sym[a].key = 1U;
        }
        c->path = (FxPath *)fx_zalloc(&b->pool, (size_t)b->opt.max_paths * sizeof(FxPath));
        if (!c->path) goto done;
    }
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) {
        FxFam *f = &b->fam[fi];
        const uint8_t *d = diff[fi];
        const TrjittSimTx *tx = &b->txs[f->rep];
        if (!d) continue;                   /* alone */
        for (uint32_t k = 0U; k < tx->instructions_len; k++) {
            uint32_t lo, hi, any = 0U;
            fx_param_range(tx, k, &lo, &hi);
            uint8_t *m = diff[fi] + f->lay.ix[k];
            for (uint32_t q = 0U; q < tx->instructions[k].data_len; q++) { if (q < lo || q >= hi) m[q] = 0U; any |= m[q]; }
            if (!any) continue;
            if (!f->pmask) { f->pmask = (uint8_t **)fx_zalloc(&b->pool, (size_t)tx->instructions_len * sizeof(uint8_t *)); if (!f->pmask) goto done; }
            f->pmask[k] = m;
        }
        for (uint32_t a = 0U; a < f->n_accts; a++) {
            if (f->form[a].kind == FX_POS_OWN) {
                const uint32_t w = f->own[a], len = (uint32_t)f->form[a].data_len;
                uint32_t any = 0U;
                for (uint32_t q = 0U; q < len; q++) any |= d[f->lay.data[w] + q];
                f->sym[a].key = f->n_members > 1U;
                f->sym[a].lam = d[fx_rec_lam(w)] != 0U;
                f->sym[a].dmask = any ? d + f->lay.data[w] : NULL;
                f->sym[a].dlen = len;
            }
            f->has_sym |= f->sym[a].key | f->sym[a].lam | (f->sym[a].dmask != NULL);
        }
    }
    rc = 0;
done:
    free(tab); free(hs); free(diff);
    return rc;
}

static int fx_group(TrjittFissionBatch *b) {
    if (fx_find_hot(b) != 0) return -1;
    for (uint32_t k = 0U; k < b->n_tmpl; k++) {
        b->tmpl[k].form = (FxForm *)fx_zalloc(&b->pool, (size_t)b->txs[b->tmpl[k].tx].static_accounts_len * sizeof(FxForm));
        if (!b->tmpl[k].form) return -1;
    }
    fx_run_job(b, fx_job_forms, b->n_tmpl);
    b->cls_cap = 64U;
    while (b->cls_cap < b->n * 2U) b->cls_cap <<= 1;
    b->cls_tab = (uint32_t *)fx_zalloc(&b->pool, b->cls_cap * 4U);
    /* as many classes as transactions at most; only those there are get touched */
    b->cls = (FxClass *)fx_alloc(&b->pool, (b->n + 1U) * sizeof(FxClass));
    if (!b->cls_tab || !b->cls) return -1;
    fx_run_job(b, fx_job_classes, b->n);
    if (fx_failed(b)) return -1;
    /* number the classes by their first member, which stands for them */
    uint32_t *map = (uint32_t *)malloc(((size_t)b->n_cls + 1U) * 4U), *fill = (uint32_t *)calloc((size_t)b->n_cls + 1U, 4U);
    FxClass *nc = (FxClass *)fx_zalloc(&b->pool, ((size_t)b->n_cls + 1U) * sizeof(FxClass));
    uint32_t *mem = (uint32_t *)fx_alloc(&b->pool, (b->n + 1U) * 4U);
    if (!map || !fill || !nc || !mem) { free(map); free(fill); return -1; }
    memset(map, 0xFF, ((size_t)b->n_cls + 1U) * 4U);
    uint32_t next = 0U;
    for (size_t i = 0U; i < b->n; i++) {
        FxTx *t = &b->tx[i];
        if (map[t->cls] == UINT32_MAX) { map[t->cls] = next; nc[next] = b->cls[t->cls]; nc[next].rep = (uint32_t)i; next++; }
        t->cls = map[t->cls];
        t->rank = nc[t->cls].n_members++;
        t->taken = FX_FULL;
    }
    b->cls = nc;
    uint32_t sum = 0U;
    for (uint32_t c = 0U; c < b->n_cls; c++) { nc[c].mem = mem + sum; sum += nc[c].n_members; }
    for (size_t i = 0U; i < b->n; i++) nc[b->tx[i].cls].mem[b->tx[i].rank] = (uint32_t)i;
    free(map); free(fill);
    for (uint32_t c = 0U; c < b->n_cls; c++) {
        nc[c].adm = (uint32_t *)fx_zalloc(&b->pool, (size_t)nc[c].n_members * 4U);
        if (!nc[c].adm) return -1;
    }
    fx_run_job(b, fx_job_diffs, b->n);
    if (fx_failed(b) || fx_find_families(b) != 0) return -1;
    b->st.n_classes = b->n_cls; b->st.n_families = b->n_fam;
    FxHotSet hs = { b->n_hot, (const uint8_t (*)[32])b->hot_keys };
    for (uint32_t t = 0U; t < b->n_threads; t++) if (fx_slicer_set_hot(b->slicers[t], &hs) != 0) return -1;
    return 0;
}

/* ---- Phase 1: slicing ------------------------------------------------------------------------------ */

/* The shared accounts of transaction `i` as the engine takes them, reading `arena`. */
static uint32_t fx_state_of(const TrjittFissionBatch *b, size_t i, const uint8_t *arena, TrjittSimAccountUpdate *st) {
    const FxForm *form = b->cls[b->tx[i].cls].form;
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
        if (form[a].kind != FX_POS_HOT) continue;
        const FxHot *h = &b->hot[form[a].gid];
        if (h->detached) { st[n++] = h->cur; continue; }
        TrjittSimAccountUpdate *u = &st[n++];
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, arena + h->lam_off, 8U);
        u->data = arena + h->data_off; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
    }
    return n;
}
static uint32_t fx_requested(const TrjittSimTx *tx, uint8_t (*req)[32]) {
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) if (fx_tx_writable(tx, a)) memcpy(req[n++], tx->static_accounts[a], 32U);
    return n;
}

/* The shared accounts of transaction `i` as they are in `arena`, packed: lamports, data. Returns the bytes written. */
static size_t fx_witness_into(const TrjittFissionBatch *b, size_t i, const uint8_t *arena, uint8_t *w) {
    const FxForm *form = b->cls[b->tx[i].cls].form;
    uint8_t *p = w;
    for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
        if (form[a].kind != FX_POS_HOT) continue;
        const FxHot *h = &b->hot[form[a].gid];
        memcpy(p, arena + h->lam_off, 8U);
        if (h->data_len) memcpy(p + 8U, arena + h->data_off, h->data_len);
        p += 8U + h->data_len;
    }
    return (size_t)(p - w);
}
static uint8_t *fx_witness(TrjittFissionBatch *b, size_t i, const uint8_t *arena) {
    const FxForm *form = b->cls[b->tx[i].cls].form;
    size_t len = 8U;
    for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) if (form[a].kind == FX_POS_HOT) len += 8U + b->hot[form[a].gid].data_len;
    uint8_t *w = (uint8_t *)fx_alloc(&b->pool, len);
    if (w) (void)fx_witness_into(b, i, arena, w);
    return w;
}
static uint32_t fx_state_of_witness(const TrjittFissionBatch *b, size_t i, const uint8_t *wit, TrjittSimAccountUpdate *st) {
    const FxForm *form = b->cls[b->tx[i].cls].form;
    uint32_t n = 0U;
    for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
        if (form[a].kind != FX_POS_HOT) continue;
        const FxHot *h = &b->hot[form[a].gid];
        TrjittSimAccountUpdate *u = &st[n++];
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, wit, 8U);
        u->data = wit + 8U; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
        wit += 8U + h->data_len;
    }
    return n;
}

/* Keep what the fold needs of a raw path: the nodes its guards and sinks reach. */
static int fx_keep_raw(FxPool *pool, const FxRawPath *rp, FxRaw *out) {
    uint32_t *map = (uint32_t *)calloc((size_t)rp->n_nodes + 2U, sizeof(uint32_t));
    if (!map) return -1;
    #define MARK(o) do { if ((o).node) map[(o).node] = 1U; } while (0)
    for (uint32_t i = 0U; i < rp->n_guards; i++) map[rp->guards[i].node] = 1U;
    for (uint32_t i = 0U; i < rp->n_sinks; i++) { MARK(rp->sinks[i].v); if (rp->sinks[i].win) map[rp->sinks[i].win] = 1U; }
    if (rp->skip_node) map[rp->skip_node] = 1U;
    /* an access at a computed place faults outside its account, whether or not its value is used */
    for (uint32_t i = 2U; i <= rp->n_nodes; i++) if (rp->nodes[i].op == TRJITT_FX_RANGE) map[i] = 1U;
    for (uint32_t i = rp->n_nodes; i >= 2U; i--) {
        if (!map[i]) continue;
        const FxNode *n = &rp->nodes[i];
        if (n->op == TRJITT_FX_LOAD) { if (n->b) map[n->b] = 1U; continue; }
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
        } else if (n->op == TRJITT_FX_LOAD) { if (n->b) map[n->b] = 1U; }
        else if (n->op != TRJITT_FX_ACCEQ) {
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
        if (n->op != TRJITT_FX_LOAD && n->a) n->a = map[n->a];
        if (n->b) n->b = map[n->b];
    }
    out->n_nodes = kept;
    for (uint32_t i = 0U; i < rp->n_guards; i++) { out->guards[i] = rp->guards[i]; out->guards[i].node = map[rp->guards[i].node]; }
    out->n_guards = rp->n_guards;
    for (uint32_t i = 0U; i < rp->n_sinks; i++) { out->sinks[i] = rp->sinks[i]; REMAP(out->sinks[i].v); out->sinks[i].win = map[rp->sinks[i].win]; }
    out->n_sinks = rp->n_sinks;
    for (uint32_t i = 0U; i < rp->n_calls; i++) {
        out->calls[i] = rp->calls[i];
        for (uint32_t j = 0U; j < 5U; j++) REMAP(out->calls[i].reg[j]);
        for (uint32_t j = 0U; j < out->calls[i].n_in; j++) REMAP(out->calls[i].in[j].v);
    }
    out->n_calls = rp->n_calls;
    /* what a callee left in a register is an output like the others if anything reads it */
    for (uint32_t i = 1U; i <= kept; i++) {
        FxNode *n = &out->nodes[i];
        if (n->op != TRJITT_FX_CALLOUT || n->aux <= FX_OUT_REG || n->aux > FX_OUT_REG + 5U) continue;
        FxCall *k = &out->calls[n->x];
        const uint32_t reg = n->aux - FX_OUT_REG;
        n->aux = (uint8_t)k->n_out;
        k->out[k->n_out++] = (FxCallCell){ reg, 8U, { 0U, k->left[reg - 1U] } };
        k->intrinsic = 0U; k->exact = NULL;
    }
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

/* The final images of the own accounts the transaction may write, from a result that has every
 * writable account in order. */
static FxImg *fx_keep_images(const TrjittFissionBatch *b, FxPool *pool, size_t i, const TrjittSimAccountPost *post, uint32_t n_post) {
    const FxFam *f = &b->fam[b->cls[b->tx[i].cls].fam];
    const TrjittSimTx *tx = &b->txs[i];
    FxImg *img = (FxImg *)fx_zalloc(pool, ((size_t)f->n_w + 1U) * sizeof(FxImg));
    if (!img) return NULL;
    uint32_t w = 0U, q = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        if (!fx_tx_writable(tx, a)) continue;
        const uint32_t at = q++;
        if (f->form[a].kind != FX_POS_OWN) continue;
        FxImg *m = &img[w++];
        m->acct = a;
        if (at >= n_post || !post) return NULL;
        const TrjittSimAccountPost *pa = &post[at];
        m->exists = pa->exists;
        if (!pa->exists) continue;
        memcpy(m->owner, pa->owner, 32U);
        m->lamports = pa->lamports; m->data_len = pa->data_len; m->rent_epoch = pa->rent_epoch; m->executable = pa->executable;
        m->data = (uint8_t *)fx_dup(pool, pa->data, (size_t)pa->data_len);
        if (!m->data) return NULL;
    }
    return img;
}

static void fx_slice_one(TrjittFissionBatch *b, uint32_t tid, uint32_t fi, size_t i, const uint8_t *wit, FxRec *p) {
    FxFam *f = &b->fam[fi];
    const FxForm *form = b->cls[b->tx[i].cls].form;
    const TrjittSimTx *tx = &b->txs[i];
    FxThread *th = &b->th[tid];
    FxRawPath rp;
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    const uint32_t n_st = wit ? fx_state_of_witness(b, i, wit, st) : 0U, n_req = fx_requested(tx, req);
    const FxSym sym = { (const uint8_t *const *)f->pmask, f->has_sym ? f->sym : NULL };
    memset(p, 0, sizeof(*p));
    p->from = (uint32_t)i;
    if (b->tx[i].alone) { p->bail = TRJITT_FISSION_BAIL_ALIAS; return; }
    /* recorded with all the units there can be, where only the limit depends on them; every member has its own */
    TrjittSimTx most = *tx;
    if ((tx->host_rules & FX_HOST_RULES) == FX_HOST_RULES) most.cu_limit = FX_CU_MAX;
    if (fx_slice_tx(b->slicers[tid], &most, &b->sim, st, n_st, (const uint8_t (*)[32])req, n_req,
                    (f->pmask || f->has_sym) ? &sym : NULL, &rp) != 0) { p->bail = TRJITT_FISSION_BAIL_ENGINE; return; }
    uint64_t *c = th->st;
    c[0] += rp.insns; c[1] += rp.tainted_insns; c[2] += rp.sliced_frames; c[3] += rp.native_frames;
    c[4] += rp.n_calls; c[5] += rp.n_nodes; c[6] += rp.n_guards; c[7]++;
    p->bail = rp.bail; p->err = rp.err; p->units = rp.units; p->fee = rp.fee;
    p->cu_room = (rp.cu_limit > rp.units) ? rp.cu_limit - rp.units : 0ULL;
    if (!p->bail) {
        /* a shared account must come out with the owner, length and flags it had */
        const uint8_t *w = wit;
        uint32_t q = 0U;
        for (uint32_t a = 0U; a < tx->static_accounts_len && !p->bail; a++) {
            const int wr = fx_tx_writable(tx, a);
            const uint32_t at = q;
            q += (uint32_t)wr;
            if (form[a].kind != FX_POS_HOT) continue;
            const FxHot *h = &b->hot[form[a].gid];
            uint64_t lam0;
            memcpy(&lam0, wit ? w : b->arena0 + h->lam_off, 8U);
            if (wit) w += 8U + h->data_len;
            if (!wr || at >= rp.res->post_account_count) continue;
            const TrjittSimAccountPost *pa = &rp.res->post_accounts[at];
            const int was = (lam0 != 0ULL || h->executable);
            if ((int)pa->exists != was ||
                (pa->exists && (pa->data_len != h->data_len || memcmp(pa->owner, h->owner, 32U) != 0 || pa->executable != h->executable))) {
                p->bail = TRJITT_FISSION_BAIL_HOT_META;
            }
        }
    }
    if (p->bail) return;
    p->img = fx_keep_images(b, &th->pool, i, rp.res->post_accounts, rp.res->post_account_count);
    p->ident = (FxIdent *)fx_dup(&th->pool, rp.ident, (size_t)rp.n_ident * sizeof(FxIdent));
    p->pda = (FxPda *)fx_dup(&th->pool, rp.pda, (size_t)rp.n_pda * sizeof(FxPda));
    if (!p->img || !p->ident || !p->pda || fx_keep_raw(&th->pool, &rp, &p->raw) != 0) { p->bail = TRJITT_FISSION_BAIL_TAPE; return; }
    p->n_pda = rp.n_pda;
    memcpy(p->q_uses, rp.pda_uses, (size_t)rp.n_pda * 4U);
    for (uint32_t k = 0U; k < f->n_w; k++) {
        FxImg *m = &p->img[k];
        m->touched = rp.touched[m->acct]; m->lam_ident = rp.lam_ident[m->acct];
        uint32_t lo = 0U;
        while (lo < rp.n_ident && rp.ident[lo].acct != m->acct) lo++;
        m->id_lo = lo;
        while (lo < rp.n_ident && rp.ident[lo].acct == m->acct) lo++;
        m->id_hi = lo;
    }
}

static void fx_job_slice(TrjittFissionBatch *b, uint32_t tid) {
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) return;
        const uint32_t fi = b->slices[at].fam, k = b->slices[at].pick;
        FxFam *f = &b->fam[fi];
        const uint64_t t0 = fx_now();
        fx_slice_one(b, tid, fi, f->pick[k], f->wit[k], &f->rec[b->slices[at].rec]);
        if (b->debug) fprintf(stderr, "fission: slice on thread %u from %.3f, %.3f ms\n", tid, (double)(t0 % 1000000000ULL) / 1e6, (double)(fx_now() - t0) / 1e6);
    }
}

/* Number a new record's address queries among the family's. */
static int fx_enter_queries(TrjittFissionBatch *b, FxFam *f, FxRec *r) {
    for (uint32_t k = 0U; k < r->n_pda; k++) {
        FxPda *p = &r->pda[k];
        r->q_bump[k] = p->bump;
        p->bump = 0U; p->pad = 0U;
        memset(p->e + p->n + 32U, 0, sizeof(p->e) - ((size_t)p->n + 32U) * 4U);
        memset(p->lit + p->n + 32U, 0, sizeof(p->lit) - ((size_t)p->n + 32U));
        for (uint32_t j = 0U; j < p->n + 32U; j++) {
            /* seeds that are an earlier query's answer */
            const uint32_t e = p->e[j];
            if ((e >> 31) && ((e >> 24) & 0x7FU) == FX_PDA_ACCT) p->e[j] = (e & 0xFF000000U) | (r->q[(e & 0xFFFFFFU) >> 6] * 64U + (e & 63U));
        }
        for (uint32_t j = 0U; j < 32U; j++) if (p->xe[j]) p->xlit[j] = 0U;
        uint32_t at = 0U;
        while (at < f->n_pda && memcmp(&f->pda[at], p, sizeof(*p)) != 0) at++;
        if (at == f->n_pda) {
            if (f->n_pda == f->cap_pda) {
                const uint32_t cap = f->cap_pda ? f->cap_pda * 2U : 16U;
                FxPda *np = (FxPda *)fx_alloc(&b->pool, (size_t)cap * sizeof(FxPda));
                if (!np) return -1;
                if (f->n_pda) memcpy(np, f->pda, (size_t)f->n_pda * sizeof(FxPda));
                for (uint32_t ci = f->first_cls; ci != UINT32_MAX; ci = b->cls[ci].next) {
                    FxAns *na = (FxAns *)fx_zalloc(&b->pool, (size_t)cap * sizeof(FxAns));
                    if (!na) return -1;
                    if (f->n_pda) memcpy(na, b->cls[ci].ans, (size_t)f->n_pda * sizeof(FxAns));
                    b->cls[ci].ans = na;
                }
                f->pda = np; f->cap_pda = cap;
            }
            f->pda[f->n_pda++] = *p;
        }
        r->q[k] = (uint16_t)at;
    }
    for (uint32_t id = 1U; id <= r->raw.n_nodes; id++) {
        FxNode *n = &r->raw.nodes[id];
        if (n->op == TRJITT_FX_LOAD && n->a == FX_PDA_ACCT) n->x = (uint32_t)r->q[n->x >> 6] * 64U + (n->x & 63U);
    }
    return 0;
}

/* ---- parameters of a member --------------------------------------------------------------------------- */

static inline uint32_t fx_member_ans(const FxAns *q, uint32_t rank) { return q->constant ? 0U : rank; }

/* How the parameter `src` is read. */
static FxGet fx_get_of(const FxFam *f, uint64_t src) {
    const uint32_t a = FX_PSRC_ACCT(src), off = FX_PSRC_OFF(src);
    FxGet g = { 0U, 0U, (uint8_t)FX_PSRC_W(src), 0U };
    if (a == FX_PARAM_ACCT) g.off = f->lay.ix[off >> 12] + (off & 0xFFFU);
    else if (a == FX_PDA_ACCT) { g.answer = 1U; g.query = (uint16_t)(off >> 6); g.off = off & 63U; }
    else if (off >= FX_LAM_OFF) g.off = fx_rec_lam(f->own[a]) + (off - FX_LAM_OFF);
    else if (off >= FX_KEY_OFF) g.off = fx_rec_key(&f->lay, f->own[a]) + (off - FX_KEY_OFF);
    else g.off = f->lay.data[f->own[a]] + off;
    return g;
}
static FxGet *fx_gets(FxPool *pool, const FxFam *f, const uint64_t *psrc, const uint16_t *takes, uint32_t n) {
    FxGet *g = (FxGet *)fx_alloc(pool, ((size_t)n + 1U) * sizeof(FxGet));
    for (uint32_t q = 0U; q < n && g; q++) g[q] = fx_get_of(f, psrc[takes ? takes[q] : q]);
    return g;
}
static inline void fx_gather(const FxClass *c, const FxTx *t, const FxGet *g, uint32_t n, uint64_t *raw) {
    const uint8_t *rec = t->rec;
    for (uint32_t q = 0U; q < n; q++) {
        uint64_t v;
        if (__builtin_expect(g[q].answer, 0)) {
            const FxAns *a = &c->ans[g[q].query];
            const uint32_t m = fx_member_ans(a, t->rank);
            if (g[q].off >= 32U) { raw[q] = a->bump[m]; continue; }
            v = 0ULL;
            memcpy(&v, a->addr + (size_t)m * 32U + g[q].off, g[q].w);
        } else {
            /* a record ends in eight bytes nobody asks for */
            memcpy(&v, rec + g[q].off, 8U);
            v &= UINT64_MAX >> (64U - 8U * g[q].w);
        }
        raw[q] = v;
    }
}

/* Is byte `off` of account `a` the same for every member of the class? Then `*v` gets its `w` bytes. */
static int fx_class_const(const TrjittFissionBatch *b, const FxClass *c, uint32_t a, uint32_t off, uint32_t w, uint64_t *v) {
    if (a == FX_PARAM_ACCT) return 0;
    if (a == FX_PDA_ACCT) {
        const FxAns *q = &c->ans[off >> 6];
        if (!q->constant) return 0;
        *v = 0ULL;
        if ((off & 63U) >= 32U) *v = q->bump[0]; else memcpy(v, q->addr + (off & 63U), w);
        return 1;
    }
    if (c->form[a].kind == FX_POS_OWN) return 0;
    if (off < FX_KEY_OFF || off >= FX_KEY_OFF + 32U) return 0;
    *v = 0ULL;
    memcpy(v, b->txs[c->rep].static_accounts[a] + (off - FX_KEY_OFF), w);
    return 1;
}

/* ---- address queries ------------------------------------------------------------------------------------ */

/* `len` bytes at `at` of a member's message: literal (`acct` 0xFF, `part` 0), of an earlier answer
 * (`acct` 0xFF, `part` bytes per member), or at `off` of the address of account `acct` (`part` 0) or
 * of the member's record (`part` 1). */
typedef struct FxRun { const uint8_t *src; uint32_t at, len, off; uint8_t acct, part; } FxRun;

static void fx_job_queries(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    if (!th->pda) th->pda = fx_pda_solver_new();
    enum { STEP = 2048 };
    FxPdaJob *jobs = (FxPdaJob *)malloc((size_t)STEP * sizeof(FxPdaJob));
    uint8_t *msg = (uint8_t *)malloc((size_t)STEP * (FX_PDA_BYTES + 64U));
    if (!jobs || !msg || !th->pda) { th->failed = 1U; goto done; }
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) break;
        FxClass *c = &b->cls[b->work[at * 3U]];
        const FxFam *f = &b->fam[c->fam];
        const uint32_t qi = b->work[at * 3U + 1U], from = b->work[at * 3U + 2U];
        const FxPda *p = &f->pda[qi];
        FxAns *q = &c->ans[qi];
        const uint32_t n = q->constant ? 1U : c->n_members, to = (n - from < STEP) ? n : from + STEP;
        const uint32_t len = p->n + 32U, stride = len + (p->expect ? 32U : 0U);
        /* where each run of bytes comes from; those of the whole class are copied from its first member */
        FxRun run[2U * (FX_PDA_BYTES + 32U)];
        uint32_t n_run = 0U;
        for (uint32_t part = 0U; part < (p->expect ? 2U : 1U); part++) {
            const uint32_t *e = part ? p->xe : p->e, pn = part ? 32U : len;
            const uint8_t *lit = part ? p->xlit : p->lit;
            for (uint32_t k = 0U; k < pn;) {
                FxRun *r = &run[n_run++];
                uint32_t l = 1U;
                r->at = (part ? len : 0U) + k; r->acct = 0xFFU; r->part = 0U; r->off = 0U; r->src = lit + k;
                if (!e[k]) while (k + l < pn && !e[k + l]) l++;
                else {
                    const uint32_t a = (e[k] >> 24) & 0x7FU, off = e[k] & 0xFFFFFFU;
                    while (k + l < pn && e[k + l] == e[k] + l && (a != FX_PDA_ACCT || (off & 63U) + l != 32U)) l++;
                    if (a == FX_PDA_ACCT) {         /* an answer, one per member: `part` bytes apart */
                        const FxAns *an = &c->ans[off >> 6];
                        const int bump = (off & 63U) >= 32U;
                        r->src = bump ? an->bump : an->addr + (off & 63U); r->part = bump ? 1U : 32U; r->off = off >> 6;
                    }
                    else if (a < FX_PDA_ACCT && c->form[a].kind != FX_POS_OWN) { r->acct = (uint8_t)a; r->off = off - FX_KEY_OFF; }  /* a shared account's address */
                    else { r->acct = 0U; r->part = 1U; r->off = fx_get_of(f, FX_PSRC(1U, a, off)).off; }
                }
                r->len = l;
                k += l;
            }
        }
        for (uint32_t m = from; m < to; m++) {
            const size_t i = c->mem[m];
            uint8_t *d = msg + (size_t)(m - from) * stride;
            for (uint32_t k = 0U; k < n_run; k++) {
                const FxRun *r = &run[k];
                const uint8_t *src = r->src;
                if (r->acct != 0xFFU) switch (r->part) {
                    case 0U: src = b->txs[i].static_accounts[r->acct] + r->off; break;
                    default: src = b->tx[i].rec + r->off; break;
                } else if (r->part) src += (size_t)fx_member_ans(&c->ans[r->off], m) * r->part;
                if (r->len == 32U) memcpy(d + r->at, src, 32U); else memcpy(d + r->at, src, r->len);
            }
            jobs[m - from] = (FxPdaJob){ .msg = d, .program = d + p->n, .want = p->expect ? d + len : NULL, .n = p->n, .kind = p->kind };
        }
        if (fx_pda_solve(th->pda, jobs, to - from) != 0) { th->failed = 1U; break; }
        for (uint32_t m = from; m < to; m++) {
            q->ok[m] = jobs[m - from].ok; q->bump[m] = jobs[m - from].bump;
            if (q->addr) memcpy(q->addr + (size_t)m * 32U, jobs[m - from].addr, 32U);
        }
    }
done:
    free(jobs); free(msg);
}

static int fx_need_work(TrjittFissionBatch *b, size_t words) {
    if (words <= b->cap_work) return 0;
    const size_t cap = (words * 2U < 4096U) ? 4096U : words * 2U;
    uint32_t *w = (uint32_t *)fx_alloc(&b->pool, cap * 4U);
    if (!w) return -1;
    if (b->cap_work) memcpy(w, b->work, b->cap_work * 4U);
    b->work = w; b->cap_work = cap;
    return 0;
}

/* Answer the queries nobody has yet, for every member. An answer may be a later query's seed. */
static int fx_answer_queries(TrjittFissionBatch *b) {
    for (;;) {
        size_t n = 0U;
        for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
            FxClass *c = &b->cls[ci];
            const FxFam *f = &b->fam[c->fam];
            uint32_t first = 0U;
            while (first < f->n_pda && c->ans[first].done) first++;
            for (uint32_t qi = first; qi < f->n_pda; qi++) {
                FxAns *q = &c->ans[qi];
                const FxPda *p = &f->pda[qi];
                if (q->done) continue;
                int ready = 1, constant = 1;
                for (uint32_t part = 0U; part < 2U; part++) {
                    const uint32_t *e = part ? p->xe : p->e;
                    for (uint32_t k = 0U; k < (part ? 32U : p->n + 32U) && ready; k++) {
                        if (!e[k]) continue;
                        const uint32_t a = (e[k] >> 24) & 0x7FU, off = e[k] & 0xFFFFFFU;
                        uint64_t v;
                        if (a == FX_PDA_ACCT && c->ans[off >> 6].done != 2U) { ready = 0; break; }
                        constant &= fx_class_const(b, c, a, off, 1U, &v);
                    }
                }
                if (!ready) continue;
                const uint32_t m = constant ? 1U : c->n_members;
                q->constant = (uint8_t)constant;
                q->ok = (uint8_t *)fx_alloc(&b->pool, m); q->bump = (uint8_t *)fx_alloc(&b->pool, m);
                q->addr = p->expect ? NULL : (uint8_t *)fx_alloc(&b->pool, (size_t)m * 32U);
                if (!q->ok || !q->bump || (!p->expect && !q->addr)) return -1;
                q->done = 1U;
                b->st.n_derivations += m;
                for (uint32_t from = 0U; from < m; from += 2048U) {
                    if (fx_need_work(b, n * 3U + 3U) != 0) return -1;
                    b->work[n * 3U] = ci; b->work[n * 3U + 1U] = qi; b->work[n * 3U + 2U] = from;
                    n++;
                }
            }
        }
        if (n == 0U) return 0;
        fx_run_job(b, fx_job_queries, n);
        if (fx_failed(b)) return -1;
        for (size_t k = 0U; k < n; k++) b->cls[b->work[k * 3U]].ans[b->work[k * 3U + 1U]].done = 2U;
    }
}

/* ---- the fold ----------------------------------------------------------------------------------------- */

typedef struct FxFv { uint8_t sym; uint16_t ref; uint64_t c; } FxFv;       /* a folded node */

typedef struct FxTape {
    TrjittFissionOp ops[FX_TAPE_OPS];
    uint32_t    n_ops;
    uint64_t    params[FX_TAPE_PARAMS];
    uint64_t    psrc[FX_TAPE_PARAMS];
    uint32_t    n_params;
    FxShapeCall calls[FX_TAPE_CALLS];
    uint32_t    n_calls, n_loads, n_patch;
    uint16_t    cse[FX_TAPE_CSE];
    uint32_t    rec[FX_TAPE_CALLS];
    uint32_t    times[FX_TAPE_CALLS];       /* how often the program makes the call */
    uint32_t    n_ro;
    const TrjittSimdProgram *ro[8];
    FxPatch     patch[FX_TAPE_PATCH];
    int         bad, has_skip;
    int64_t     extra, extra_pos;       /* instructions of calls on constants beyond what was recorded; the longer ones alone */
    uint8_t     need[FX_TAPE_OPS];
    uint16_t    map[FX_TAPE_OPS], pmap[FX_TAPE_PARAMS];
} FxTape;

static uint16_t fx_tp_param(FxTape *t, uint64_t v, uint64_t src) {
    for (uint32_t i = 0U; i < t->n_params; i++) if (t->psrc[i] == src && (src != FX_NOSRC || t->params[i] == v)) return (uint16_t)(FX_PARAM | i);
    if (t->n_params == FX_TAPE_PARAMS) { t->bad = TRJITT_FISSION_BAIL_PARAMS; return FX_PARAM; }
    t->params[t->n_params] = (src == FX_NOSRC) ? v : 0ULL;
    t->psrc[t->n_params] = src;
    return (uint16_t)(FX_PARAM | t->n_params++);
}
static inline uint16_t fx_tp_ref(FxTape *t, FxFv v) { return v.sym ? v.ref : fx_tp_param(t, v.c, FX_NOSRC); }

static uint16_t fx_tp_op(FxTape *t, uint8_t op, uint8_t aux, uint16_t a, uint16_t b, uint16_t c, uint16_t d, uint32_t imm, int cse) {
    TrjittFissionOp o = { op, aux, a, b, c, d, 0U, imm };
    uint16_t *slot = NULL;
    if (cse) {
        uint64_t h = ((uint64_t)op << 56) ^ ((uint64_t)aux << 48) ^ ((uint64_t)a << 32) ^ ((uint64_t)b << 16) ^ imm ^ ((uint64_t)c << 8) ^ ((uint64_t)d << 40);
        h ^= h >> 31; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29;
        uint32_t at = (uint32_t)h & (FX_TAPE_CSE - 1U);
        for (; t->cse[at]; at = (at + 1U) & (FX_TAPE_CSE - 1U))
            if (memcmp(&t->ops[t->cse[at] - 1U], &o, sizeof(o)) == 0) return (uint16_t)(t->cse[at] - 1U);
        slot = &t->cse[at];
    }
    if (t->n_ops >= FX_TAPE_OPS - 8U) { t->bad = TRJITT_FISSION_BAIL_TAPE; return 0U; }
    t->ops[t->n_ops] = o;
    if (slot) *slot = (uint16_t)(t->n_ops + 1U);
    return (uint16_t)t->n_ops++;
}

/* The call of the tape that `sc` would repeat, or `n_calls`: the same function in the same frame, on the same operands. */
static uint32_t fx_tp_same_call(const FxTape *t, const FxShapeCall *sc) {
    const FxCall *k = &sc->c;
    for (uint32_t i = 0U; i < t->n_calls; i++) {
        const FxShapeCall *o = &t->calls[i];
        const FxCall *q = &o->c;
        if (q->derive != k->derive || q->seed_len != k->seed_len || q->prog != k->prog || q->entry_pc != k->entry_pc || q->r10 != k->r10 || q->own_lo != k->own_lo || q->unread != k->unread || q->n_in != k->n_in ||
            q->n_out != k->n_out || memcmp(o->reg, sc->reg, sizeof(o->reg)) != 0) continue;
        uint32_t same = 1U;
        for (uint32_t j = 0U; j < k->n_in && same; j++) same = q->in[j].va == k->in[j].va && q->in[j].width == k->in[j].width && o->in[j] == sc->in[j];
        for (uint32_t j = 0U; j < k->n_out && same; j++) same = q->out[j].va == k->out[j].va && q->out[j].width == k->out[j].width;
        if (same) return i;
    }
    return t->n_calls;
}

static inline FxFv fx_fc(uint64_t c) { return (FxFv){ 0U, 0U, c }; }
static inline FxFv fx_fs(uint16_t r) { return (FxFv){ 1U, r, 0ULL }; }
static inline const TrjittFissionOp *fx_def(const FxTape *t, FxFv v) { return (v.sym && !(v.ref & FX_PARAM)) ? &t->ops[v.ref] : NULL; }
static int fx_ref_const(const FxTape *t, uint16_t r, uint64_t *c) {
    if (!(r & FX_PARAM) || t->psrc[r & 0x7FFFU] != FX_NOSRC) return 0;
    *c = t->params[r & 0x7FFFU];
    return 1;
}
static FxFv fx_of_ref(const FxTape *t, uint16_t r) { uint64_t c; return fx_ref_const(t, r, &c) ? fx_fc(c) : fx_fs(r); }
static int fx_is_bool(const FxTape *t, FxFv v, int depth) {
    if (!v.sym) return v.c <= 1ULL;
    const TrjittFissionOp *o = fx_def(t, v);
    if (!o || depth > 3) return 0;
    if ((o->op >= TRJITT_FX_EQ && o->op <= TRJITT_FX_SET) || o->op == TRJITT_FX_ACCEQ) return 1;
    if (o->op == TRJITT_FX_AND) return fx_is_bool(t, fx_of_ref(t, o->a), depth + 1) || fx_is_bool(t, fx_of_ref(t, o->b), depth + 1);
    if (o->op == TRJITT_FX_OR || o->op == TRJITT_FX_XOR || o->op == TRJITT_FX_MUL) return fx_is_bool(t, fx_of_ref(t, o->a), depth + 1) && fx_is_bool(t, fx_of_ref(t, o->b), depth + 1);
    return 0;
}

/* `x op y` on folded values, with the identities that the byte-wise accesses, carries and
 * comparisons of compiled code leave behind. */
static FxFv fx_tp_bin(FxTape *t, uint8_t op, FxFv x, FxFv y, int depth) {
    if (!x.sym && !y.sym) return fx_fc(fx_eval_op(op, x.c, y.c));
    if (!x.sym && (op == TRJITT_FX_ADD || op == TRJITT_FX_MUL || op == TRJITT_FX_OR || op == TRJITT_FX_AND || op == TRJITT_FX_XOR ||
                   op == TRJITT_FX_EQ || op == TRJITT_FX_NE || op == TRJITT_FX_SET)) { const FxFv z = x; x = y; y = z; }
    const int yc = !y.sym, xc = !x.sym;
    if (!yc && !xc && x.ref == y.ref) {
        switch (op) {
            case TRJITT_FX_EQ: case TRJITT_FX_LEU: case TRJITT_FX_LES: return fx_fc(1ULL);
            case TRJITT_FX_NE: case TRJITT_FX_LTU: case TRJITT_FX_LTS: case TRJITT_FX_SUB: case TRJITT_FX_XOR: case TRJITT_FX_CMP8: return fx_fc(0ULL);
            case TRJITT_FX_AND: case TRJITT_FX_OR: return x;
            default: break;
        }
    }
    if (yc) {
        const uint64_t c = y.c;
        switch (op) {
            case TRJITT_FX_LTU: if (c == 0ULL) return fx_fc(0ULL); break;       /* nothing is below zero */
            case TRJITT_FX_LEU: if (c == UINT64_MAX) return fx_fc(1ULL); break;
            case TRJITT_FX_OR: case TRJITT_FX_XOR: case TRJITT_FX_ADD: case TRJITT_FX_SUB: if (c == 0ULL) return x; break;
            case TRJITT_FX_SHL: case TRJITT_FX_SHR: case TRJITT_FX_SAR: {
                if ((c & 63ULL) == 0ULL) return x;
                const TrjittFissionOp *o = fx_def(t, x);
                uint64_t k;
                if (op == TRJITT_FX_SHR && c == 32ULL && o && o->op == TRJITT_FX_SHL && fx_ref_const(t, o->b, &k) && k == 32ULL) {
                    return fx_fs(fx_tp_op(t, TRJITT_FX_ZEXT32, 0U, o->a, 0U, 0U, 0U, 0U, 1));
                }
                break;
            }
            case TRJITT_FX_MUL: if (c == 0ULL) return fx_fc(0ULL); if (c == 1ULL) return x; break;
            case TRJITT_FX_AND:
                if (c == 0ULL) return fx_fc(0ULL);
                if (c == UINT64_MAX) return x;
                if (fx_is_bool(t, x, 0)) return (c & 1ULL) ? x : fx_fc(0ULL);
                break;
            case TRJITT_FX_EQ: case TRJITT_FX_NE: {
                const TrjittFissionOp *o = fx_def(t, x);
                if (o && c <= 1ULL && fx_is_bool(t, x, 0)) {
                    if ((op == TRJITT_FX_NE) == (c == 0ULL)) return x;
                    /* the opposite comparison */
                    if (depth < 4) switch (o->op) {
                        case TRJITT_FX_EQ:  return fx_tp_bin(t, TRJITT_FX_NE, fx_of_ref(t, o->a), fx_of_ref(t, o->b), depth + 1);
                        case TRJITT_FX_NE:  return fx_tp_bin(t, TRJITT_FX_EQ, fx_of_ref(t, o->a), fx_of_ref(t, o->b), depth + 1);
                        case TRJITT_FX_LTU: return fx_tp_bin(t, TRJITT_FX_LEU, fx_of_ref(t, o->b), fx_of_ref(t, o->a), depth + 1);
                        case TRJITT_FX_LEU: return fx_tp_bin(t, TRJITT_FX_LTU, fx_of_ref(t, o->b), fx_of_ref(t, o->a), depth + 1);
                        case TRJITT_FX_LTS: return fx_tp_bin(t, TRJITT_FX_LES, fx_of_ref(t, o->b), fx_of_ref(t, o->a), depth + 1);
                        case TRJITT_FX_LES: return fx_tp_bin(t, TRJITT_FX_LTS, fx_of_ref(t, o->b), fx_of_ref(t, o->a), depth + 1);
                        default: break;
                    }
                } else if (o && c == 0ULL && (o->op == TRJITT_FX_SUB || o->op == TRJITT_FX_XOR) && depth < 4) {
                    return fx_tp_bin(t, op, fx_of_ref(t, o->a), fx_of_ref(t, o->b), depth + 1);
                }
                break;
            }
            default: break;
        }
    }
    if (xc) {
        if (op == TRJITT_FX_LEU && x.c == 0ULL) return fx_fc(1ULL);
        if (op == TRJITT_FX_LTU && x.c == UINT64_MAX) return fx_fc(0ULL);
    }
    const uint16_t rx = fx_tp_ref(t, x), ry = fx_tp_ref(t, y);
    return fx_fs(fx_tp_op(t, op, 0U, rx, ry, 0U, 0U, 0U, 1));
}

static void fx_tp_guard(FxTape *t, FxFv v, uint32_t expect) {
    /* only whether the value is zero matters */
    for (;;) {
        const TrjittFissionOp *o = fx_def(t, v);
        uint64_t c;
        if (!o || (o->op != TRJITT_FX_NE && o->op != TRJITT_FX_EQ) || !fx_ref_const(t, o->b, &c) || c != 0ULL) break;
        if (o->op == TRJITT_FX_EQ) expect ^= 1U;
        v = fx_of_ref(t, o->a);
    }
    (void)fx_tp_op(t, TRJITT_FX_GUARD, (uint8_t)expect, v.ref, 0U, 0U, 0U, 0U, 1);
}

static inline int fx_in_w(const TrjittFissionBatch *b, uint32_t at, uint32_t w) {
    for (uint32_t k = 0U; k < w; k++) if (b->wmap[at + k]) return 1;
    return 0;
}
static inline void fx_relied_on(const TrjittFissionBatch *b, uint32_t at, uint32_t w) {
    for (uint32_t k = 0U; k < w; k++) if (!__atomic_load_n(&b->rmap[at + k], __ATOMIC_RELAXED)) __atomic_store_n(&b->rmap[at + k], 1U, __ATOMIC_RELAXED);
}
static inline uint32_t fx_arena_at(const FxHot *h, uint32_t x) { return (x >= FX_LOAD_LAMPORTS) ? h->lam_off + (x - FX_LOAD_LAMPORTS) : h->data_off + x; }

/* Operands of an operation of a folded path that are references: `f[0 .. n)`. */
static int fx_op_refs(TrjittFissionOp *o, uint16_t *f[4]) {
    if (fx_op_is_binary(o->op) || o->op == TRJITT_FX_STOREX) { f[0] = &o->a; f[1] = &o->b; return 2; }
    if (o->op == TRJITT_FX_RANGE) { f[0] = &o->a; f[1] = &o->b; f[2] = &o->c; return 3; }
    if (o->op == TRJITT_FX_LOADX) { f[0] = &o->b; return 1; }
    if (fx_op_is_unary(o->op) || o->op == TRJITT_FX_ROLOAD || o->op == TRJITT_FX_ACCA || o->op == TRJITT_FX_ACCB ||
        o->op == TRJITT_FX_GUARD || o->op == TRJITT_FX_STORE || o->op == TRJITT_FX_OUT || o->op == TRJITT_FX_CALLOUT) { f[0] = &o->a; return 1; }
    return 0;
}

/* Drop what nothing uses and number the rest again. */
static void fx_tp_sweep(FxTape *t) {
    memset(t->need, 0, t->n_ops);
    memset(t->pmap, 0, sizeof(t->pmap));
    #define NEED(r) do { const uint16_t r_ = (r); if (r_ & FX_PARAM) t->pmap[r_ & 0x7FFFU] = 1U; else t->need[r_] = 1U; } while (0)
    int acc = 0;
    for (uint32_t i = t->n_ops; i-- > 0U;) {
        TrjittFissionOp *o = &t->ops[i];
        switch (o->op) {
            case TRJITT_FX_GUARD: case TRJITT_FX_STORE: case TRJITT_FX_OUT: case TRJITT_FX_CALLF:
            case TRJITT_FX_RANGE: case TRJITT_FX_STOREX: t->need[i] = 1U; break;
            case TRJITT_FX_CALLOUT: t->need[i] = 1U; break;     /* a call's operations stay together */
            case TRJITT_FX_ACCEQ: acc = t->need[i]; break;
            case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: case TRJITT_FX_ACCZ: t->need[i] = (uint8_t)acc; break;
            default: break;
        }
        if (!t->need[i]) continue;
        uint16_t *f[4];
        const int n = fx_op_refs(o, f);
        for (int k = 0; k < n; k++) NEED(*f[k]);
        if (o->op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &t->calls[o->imm];
            for (uint32_t j = 0U; j < 5U; j++) NEED(sc->reg[j]);
            for (uint32_t j = 0U; j < sc->c.n_in; j++) NEED(sc->in[j]);
        }
    }
    #undef NEED
    uint32_t np = 0U, no = 0U, nl = 0U;
    for (uint32_t p = 0U; p < t->n_params; p++) {
        if (!t->pmap[p]) continue;
        t->params[np] = t->params[p]; t->psrc[np] = t->psrc[p];
        t->pmap[p] = (uint16_t)np++;
    }
    #define MOVE(r) ((uint16_t)(((r) & FX_PARAM) ? (FX_PARAM | t->pmap[(r) & 0x7FFFU]) : t->map[(r)]))
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        if (!t->need[i]) continue;
        TrjittFissionOp o = t->ops[i];
        uint16_t *f[4];
        const int n = fx_op_refs(&o, f);
        for (int k = 0; k < n; k++) *f[k] = MOVE(*f[k]);
        if (o.op == TRJITT_FX_LOAD) o.d = (uint16_t)nl++;
        if (o.op == TRJITT_FX_LOADX) nl++;
        if (o.op == TRJITT_FX_CALLF) {
            FxShapeCall *sc = &t->calls[o.imm];
            sc->at = (uint16_t)no;
            for (uint32_t j = 0U; j < 5U; j++) sc->reg[j] = MOVE(sc->reg[j]);
            for (uint32_t j = 0U; j < sc->c.n_in; j++) sc->in[j] = MOVE(sc->in[j]);
        }
        t->map[i] = (uint16_t)no;
        t->ops[no++] = o;
    }
    #undef MOVE
    t->n_params = np; t->n_ops = no; t->n_loads = nl;
}

/* The end of a kept path's tape: its compute units, which have to be within what the transaction
 * asked for and are left in word 0, and its stores. (A path is charged as it goes, never refunded:
 * it runs out of units on the way exactly when all of it takes more than there are.) */
static void fx_fold_kept(const FxRec *p, FxTape *t, const FxFv *fv, FxFv cost) {
    const FxRaw *raw = &p->raw;
    FxFv u = fx_tp_bin(t, TRJITT_FX_ADD, cost, fx_fc(p->units), 0);
    if (raw->skip_node) u = fx_tp_bin(t, TRJITT_FX_SUB, fx_tp_bin(t, TRJITT_FX_ADD, u, fx_fc(raw->skip_rec), 0), fv[raw->skip_node], 0);
    if (u.sym) fx_tp_guard(t, fx_tp_bin(t, TRJITT_FX_LEU, u, fx_fc(p->units + p->cu_room), 0), 1U);
    /* and within what the transaction has that runs it (`limitGuarded`, `Trjitt/Decompile/FissionBudget.lean`) */
    const FxFv lim = fx_fs(fx_tp_op(t, TRJITT_FX_LOAD, 8U, 0U, 0U, 0U, 0U, FX_AT_LIMIT, 1));
    (void)fx_tp_op(t, TRJITT_FX_GUARD, 1U, fx_tp_op(t, TRJITT_FX_LEU, 0U, fx_tp_ref(t, u), lim.ref, 0U, 0U, 0U, 1), 0U, 0U, 0U, 0U, 1);
    (void)fx_tp_op(t, TRJITT_FX_OUT, 0U, fx_tp_ref(t, u), 0U, 0U, 0U, 0U, 0);
    for (uint32_t s = 0U; s < raw->n_sinks; s++) {
        const FxSink *k = &raw->sinks[s];
        const FxFv v = k->v.node ? fv[k->v.node] : fx_fc(k->v.val), d = k->win ? fv[k->win] : fx_fc(0ULL);
        const uint32_t at = FX_AT(k->acct, (k->off >= FX_LOAD_LAMPORTS) ? k->off - FX_LOAD_LAMPORTS : 8U + k->off);
        if (d.sym) (void)fx_tp_op(t, TRJITT_FX_STOREX, k->width, fx_tp_ref(t, v), d.ref, 0U, 0U, at, 0);
        else (void)fx_tp_op(t, TRJITT_FX_STORE, k->width, fx_tp_ref(t, v), 0U, 0U, 0U, at + (uint32_t)d.c, 0);
    }
    if (!t->bad) fx_tp_sweep(t);
}

/* Fold a recorded path against what is constant for the class. Sets `t->bad` when it cannot be a
 * tape, or to -1 when no member of the class can take it. */
static void fx_fold_path(const TrjittFissionBatch *b, const FxClass *cl, const FxRec *p, FxTape *t, FxFv *fv) {
    const FxRaw *raw = &p->raw;
    const FxFam *f = &b->fam[cl->fam];
    const TrjittSimTx *rtx = &b->txs[cl->rep];
    memset(t->cse, 0, sizeof(t->cse));
    t->n_ops = 0U; t->n_params = 0U; t->n_calls = 0U; t->n_loads = 0U; t->n_patch = 0U; t->bad = 0; t->has_skip = 0; t->n_ro = 0U;
    t->extra = 0; t->extra_pos = 0;
    struct { uint8_t sym; uint16_t at; uint64_t r0, steps, out[FX_CALL_MAX_OUT]; } cr[FX_TAPE_CALLS];
    FxFv cost = fx_fc(0ULL);            /* keep mode: instructions the calls took */
    if (raw->n_calls > sizeof(cr) / sizeof(cr[0])) { t->bad = TRJITT_FISSION_BAIL_TAPE; return; }

    #define OPND(o) ((o).node ? fv[(o).node] : fx_fc((o).val))
    for (uint32_t id = 1U; id <= raw->n_nodes && !t->bad; id++) {
        const FxNode *n = &raw->nodes[id];
        FxFv r = { 0U, 0U, 0ULL };
        if (n->op == TRJITT_FX_LOAD) {
            const uint32_t w = n->aux, off = fx_x_to_off(n->x);
            if (b->keep) {
                uint32_t at;
                if (n->a == FX_PARAM_ACCT) at = FX_AT(FX_SLOT_IX + (off >> 12), off & 0xFFFU);
                else if (n->a == FX_CLOCK_ACCT) at = FX_AT(FX_SLOT_CLOCK, off);
                else if (n->a >= FX_CLOCK_ACCT) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                else if (off >= FX_LAM_OFF) at = FX_AT(n->a, off - FX_LAM_OFF);
                else if (off >= FX_KEY_OFF) at = FX_AT(FX_SLOT_KEYS, n->a * 32U + (off - FX_KEY_OFF));
                else at = FX_AT(n->a, 8U + off);
                const FxFv d = n->b ? fv[n->b] : fx_fc(0ULL);
                if (d.sym) r = fx_fs(fx_tp_op(t, TRJITT_FX_LOADX, (uint8_t)w, 0U, d.ref, 0U, 0U, at, 1));
                else r = fx_fs(fx_tp_op(t, TRJITT_FX_LOAD, (uint8_t)w, 0U, 0U, 0U, 0U, at + (uint32_t)d.c, 1));
            } else if (n->a >= FX_PDA_ACCT || cl->form[n->a].kind != FX_POS_HOT || (off >= FX_KEY_OFF && off < FX_KEY_OFF + 32U)) {
                /* a parameter, or the same for the whole class */
                if (!fx_class_const(b, cl, n->a, off, w, &r.c)) {
                    if (n->a == FX_PARAM_ACCT && ((off >> 12) >= rtx->instructions_len || (off & 0xFFFU) + w > rtx->instructions[off >> 12].data_len)) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                    r = fx_fs(fx_tp_param(t, 0ULL, FX_PSRC(w, n->a, off)));
                }
            } else {
                const FxHot *h = &b->hot[cl->form[n->a].gid];
                const uint32_t at = fx_arena_at(h, n->x);
                if (n->x < FX_LOAD_LAMPORTS && n->x + w > h->data_len) { t->bad = TRJITT_FISSION_BAIL_HOT_META; break; }
                if (fx_in_w(b, at, w)) r = fx_fs(fx_tp_op(t, TRJITT_FX_LOAD, (uint8_t)w, 0U, 0U, 0U, 0U, at, 1));
                else { memcpy(&r.c, b->arena0 + at, w); fx_relied_on(b, at, w); }
            }
        } else if (fx_op_is_binary(n->op)) {
            r = fx_tp_bin(t, n->op, (n->fl & FX_A_IMM) ? fx_fc(n->imm) : fv[n->a], (n->fl & FX_B_IMM) ? fx_fc(n->imm) : fv[n->b], 0);
        } else if (n->op == TRJITT_FX_RANGE) {
            const uint64_t lo = (uint64_t)(int64_t)(int32_t)(uint32_t)n->val, span = n->val >> 32;
            const FxFv x = fx_tp_bin(t, TRJITT_FX_SUB, fv[n->a], fx_fc(n->imm), 0);
            if (!x.sym) { if (x.c - lo > span) { t->bad = -1; break; } r = x; }
            else r = fx_fs(fx_tp_op(t, TRJITT_FX_RANGE, 0U, x.ref, fx_tp_param(t, lo, FX_NOSRC), fx_tp_param(t, span, FX_NOSRC), 0U, 0U, 1));
        } else if (n->op == TRJITT_FX_ROLOAD) {
            const FxFv x = (n->fl & FX_A_IMM) ? fx_fc(n->imm) : fv[n->a];
            const TrjittSimdProgram *rp = (n->x < raw->n_ro) ? raw->ro[n->x] : NULL;
            if (!rp) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
            if (!x.sym) {
                const uint64_t base = (rp->sbpf_ver == 3U) ? 0ULL : rp->rodata_vaddr;
                /* its guards, which come before it, say when this is outside the data */
                if (x.c < base || x.c - base + n->aux > rp->rodata_len) { t->bad = -1; break; }
                memcpy(&r.c, rp->rodata_owned + (x.c - base), n->aux);
            } else {
                uint32_t ri = 0U;
                for (; ri < t->n_ro; ri++) if (t->ro[ri] == rp) break;
                if (ri == t->n_ro) t->ro[t->n_ro++] = rp;
                r = fx_fs(fx_tp_op(t, TRJITT_FX_ROLOAD, n->aux, x.ref, 0U, 0U, 0U, ri, 1));
            }
        } else if (fx_op_is_unary(n->op)) {
            const FxFv x = fv[n->a];
            if (!x.sym) r.c = fx_eval_op(n->op, x.c, 0ULL);
            else if (n->op == TRJITT_FX_ZEXT32 && fx_is_bool(t, x, 0)) r = x;
            else r = fx_fs(fx_tp_op(t, n->op, 0U, x.ref, 0U, 0U, 0U, 0U, 1));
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
                const int steps = k->derive ? (int)fx_pda_site(k->derive, k->seed_len, inv, &cr[n->x].r0, cr[n->x].out)
                                            : fx_call_replay(k, reg, inv, &cr[n->x].r0, cr[n->x].out);
                if (steps < 0) { t->bad = -1; break; }
                cr[n->x].steps = (uint64_t)steps;
                if (b->keep) cost = fx_tp_bin(t, TRJITT_FX_ADD, cost, fx_fc((uint64_t)steps - (uint64_t)k->steps), 0);
                r.c = cr[n->x].r0;
                /* on this class's constants it may run longer or shorter than when it was recorded */
                t->extra += (int64_t)steps - (int64_t)k->steps;
                if ((uint32_t)steps > k->steps) t->extra_pos += (int64_t)steps - (int64_t)k->steps;
            } else {
                if (t->n_calls == FX_TAPE_CALLS) { t->bad = TRJITT_FISSION_BAIL_TAPE; break; }
                FxShapeCall *sc = &t->calls[t->n_calls];
                memset(sc, 0, sizeof(*sc));
                sc->c = *k;
                for (uint32_t j = 0U; j < 5U; j++) { sc->reg[j] = fx_tp_ref(t, rg[j]); sc->c.reg[j].node = 0U; sc->c.reg[j].val = 0ULL; }
                for (uint32_t j = 0U; j < k->n_in; j++) { sc->in[j] = fx_tp_ref(t, in[j]); sc->c.in[j].v.node = 0U; sc->c.in[j].v.val = 0ULL; }
                for (uint32_t j = 0U; j < k->n_out; j++) { sc->c.out[j].v.node = 0U; sc->c.out[j].v.val = 0ULL; }
                sc->c.r0 = 0ULL; memset(sc->c.left, 0, sizeof(sc->c.left)); sc->c.steps = 0U;
                const uint32_t at = fx_tp_same_call(t, sc);
                if (at < t->n_calls) { r = fx_fs(t->calls[at].at); t->times[at]++; }
                else {
                    r = fx_fs(sc->at = fx_tp_op(t, TRJITT_FX_CALLF, (uint8_t)k->n_out, 0U, 0U, 0U, 0U, t->n_calls, 0));
                    for (uint32_t j = 0U; j <= k->n_out; j++) (void)fx_tp_op(t, TRJITT_FX_CALLOUT, (uint8_t)j, r.ref, 0U, 0U, 0U, t->n_calls, 0);
                    t->rec[t->n_calls] = k->steps;
                    t->times[t->n_calls] = 1U;
                    t->n_calls++;
                }
                cr[n->x].at = r.ref;
                if (b->keep && k->derive != FX_PDA_CREATE) cost = fx_tp_bin(t, TRJITT_FX_ADD, cost, fx_tp_bin(t, TRJITT_FX_SUB, fx_fs((uint16_t)(r.ref + 1U + k->n_out)), fx_fc(k->steps), 0), 0);
            }
        } else if (n->op == TRJITT_FX_CALLOUT) {
            const uint32_t ci = n->x;
            const FxCall *k = &raw->calls[ci];
            if (cr[ci].sym) r = fx_fs((uint16_t)(cr[ci].at + 1U + ((n->aux == 0xFFU) ? k->n_out : n->aux)));
            else r.c = (n->aux == 0xFFU) ? cr[ci].steps : cr[ci].out[n->aux];
        } else if (n->op == TRJITT_FX_ACCEQ) {
            /* terms that stand on both sides cancel */
            const FxSumEq *se = &raw->sums[n->x];
            FxFv sa[TRJITT_SIM_MAX_IX_ACCOUNTS], sb[TRJITT_SIM_MAX_IX_ACCOUNTS];
            uint32_t na = 0U, nb = 0U;
            __uint128_t ca = 0, cb = 0;
            for (uint32_t j = 0U; j < se->n_a; j++) { const FxFv v = OPND(se->a[j]); if (v.sym) sa[na++] = v; else ca += v.c; }
            for (uint32_t j = 0U; j < se->n_b; j++) {
                const FxFv v = OPND(se->b[j]);
                if (!v.sym) { cb += v.c; continue; }
                uint32_t q = 0U;
                while (q < na && sa[q].ref != v.ref) q++;
                if (q < na) sa[q] = sa[--na]; else sb[nb++] = v;
            }
            if (!na && !nb) r.c = (ca == cb);
            else {
                /* the constants on one side; a difference of more than 64 bits takes several terms */
                __uint128_t da = (ca > cb) ? ca - cb : 0, db = (cb > ca) ? cb - ca : 0;
                (void)fx_tp_op(t, TRJITT_FX_ACCZ, 0U, 0U, 0U, 0U, 0U, 0U, 0);
                for (uint32_t j = 0U; j < na; j++) (void)fx_tp_op(t, TRJITT_FX_ACCA, 0U, sa[j].ref, 0U, 0U, 0U, 0U, 0);
                for (; da; ) { const uint64_t c = (da > UINT64_MAX) ? UINT64_MAX : (uint64_t)da; da -= c; (void)fx_tp_op(t, TRJITT_FX_ACCA, 0U, fx_tp_param(t, c, FX_NOSRC), 0U, 0U, 0U, 0U, 0); }
                for (uint32_t j = 0U; j < nb; j++) (void)fx_tp_op(t, TRJITT_FX_ACCB, 0U, sb[j].ref, 0U, 0U, 0U, 0U, 0);
                for (; db; ) { const uint64_t c = (db > UINT64_MAX) ? UINT64_MAX : (uint64_t)db; db -= c; (void)fx_tp_op(t, TRJITT_FX_ACCB, 0U, fx_tp_param(t, c, FX_NOSRC), 0U, 0U, 0U, 0U, 0); }
                r = fx_fs(fx_tp_op(t, TRJITT_FX_ACCEQ, 0U, 0U, 0U, 0U, 0U, 0U, 0));
            }
        }
        fv[id] = r;
    }
    #undef OPND
    if (t->bad) return;
    for (uint32_t g = 0U; g < raw->n_guards; g++) {
        const FxFv v = fv[raw->guards[g].node];
        if (!v.sym) { if ((v.c != 0ULL) != (raw->guards[g].expect != 0U)) { t->bad = -1; return; } }
        else fx_tp_guard(t, v, raw->guards[g].expect != 0U);
    }
    if (b->keep) { fx_fold_kept(p, t, fv, cost); return; }
    for (uint32_t s = 0U; s < raw->n_sinks; s++) {
        const FxSink *k = &raw->sinks[s];
        const FxFv v = k->v.node ? fv[k->v.node] : fx_fc(k->v.val);
        if (k->hot) {
            const uint32_t at = fx_arena_at(&b->hot[cl->form[k->acct].gid], k->off);
            if (!v.sym && !fx_in_w(b, at, k->width)) {
                /* no path of the batch changes these bytes, so this is their value already */
                uint64_t cur = 0ULL;
                memcpy(&cur, b->arena0 + at, k->width);
                fx_relied_on(b, at, k->width);
                if (((cur ^ v.c) << (64U - 8U * k->width)) != 0ULL) { t->bad = TRJITT_FISSION_BAIL_TAPE; return; }
                continue;
            }
            (void)fx_tp_op(t, TRJITT_FX_STORE, k->width, fx_tp_ref(t, v), 0U, 0U, 0U, at, 0);
        } else {
            uint32_t w = 0U;
            while (w < f->n_w && f->wpos[w] != k->acct) w++;
            if (w == f->n_w || t->n_patch == FX_TAPE_PATCH) { t->bad = TRJITT_FISSION_BAIL_HOT_META; return; }
            t->patch[t->n_patch] = (FxPatch){ w, k->off, k->width };
            (void)fx_tp_op(t, TRJITT_FX_OUT, 0U, fx_tp_ref(t, v), 0U, 0U, 0U, t->n_patch, 0);
            t->n_patch++;
        }
    }
    if (raw->skip_node) {
        const FxFv v = fv[raw->skip_node];
        if (v.sym || v.c != raw->skip_rec) { (void)fx_tp_op(t, TRJITT_FX_OUT, 1U, fx_tp_ref(t, v), 0U, 0U, 0U, 0U, 0); t->has_skip = 1; }
    }
    if (!t->bad) fx_tp_sweep(t);
}

static FxShape *fx_intern(TrjittFissionBatch *b, const FxTape *t) {
    uint64_t h = fx_mix(0xCBF29CE484222325ULL, ((uint64_t)t->n_params << 32) | t->n_ops);
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        uint64_t w[2];
        memcpy(w, &t->ops[i], 16U);
        h = fx_mix(fx_mix(h, w[0]), w[1]);
    }
    for (uint32_t i = 0U; i < t->n_params; i++) h = fx_mix(h, (t->psrc[i] != FX_NOSRC) ? 0x5A5AULL : t->params[i]);
    pthread_mutex_lock(&b->shape_mu);
    FxShape *s = b->bucket[h & 1023U];
    #define REF(r) ((uint16_t)(((r) & FX_PARAM) ? ((r) & 0x7FFFU) : (r) + t->n_params))
    for (; s; s = s->chain) {
        if (s->hash != h || s->n_ops != t->n_ops || s->n_params != t->n_params || s->n_calls != t->n_calls || s->n_ro != t->n_ro ||
            s->n_patch != t->n_patch || s->has_skip != (uint32_t)t->has_skip) continue;
        int same = memcmp(s->ro, t->ro, (size_t)t->n_ro * sizeof(t->ro[0])) == 0;
        for (uint32_t p = 0U; p < t->n_params && same; p++) same = s->varies[p] == (t->psrc[p] != FX_NOSRC) && (s->varies[p] || s->cval[p] == t->params[p]);
        for (uint32_t i = 0U; i < t->n_ops && same; i++) {
            TrjittFissionOp o = t->ops[i];
            uint16_t *f[4];
            const int nf = fx_op_refs(&o, f);
            for (int q = 0; q < nf; q++) *f[q] = REF(*f[q]);
            same = memcmp(&o, &s->ops[i], sizeof(o)) == 0;
        }
        for (uint32_t c = 0U; c < t->n_calls && same; c++) {
            const FxShapeCall *x = &s->calls[c], *y = &t->calls[c];
            same = x->c.derive == y->c.derive && x->c.seed_len == y->c.seed_len && x->c.prog == y->c.prog && x->c.entry_pc == y->c.entry_pc && x->c.r10 == y->c.r10 && x->c.n_in == y->c.n_in &&
                   x->c.n_out == y->c.n_out && memcmp(x->c.in, y->c.in, sizeof(y->c.in)) == 0 && memcmp(x->c.out, y->c.out, sizeof(y->c.out)) == 0;
            for (uint32_t j = 0U; j < 5U && same; j++) same = x->reg[j] == REF(y->reg[j]);
            for (uint32_t j = 0U; j < y->c.n_in && same; j++) same = x->in[j] == REF(y->in[j]);
        }
        if (same) break;
    }
    if (!s) {
        FxPool *pool = &b->pool;
        s = (FxShape *)fx_zalloc(pool, sizeof(FxShape));
        if (s) {
            s->hash = h; s->n_ops = t->n_ops; s->n_params = t->n_params; s->n_calls = t->n_calls;
            s->n_loads = t->n_loads; s->n_patch = t->n_patch; s->has_skip = (uint32_t)t->has_skip;
            s->n_ro = t->n_ro;
            memcpy(s->ro, t->ro, (size_t)t->n_ro * sizeof(t->ro[0]));
            s->ops = (TrjittFissionOp *)fx_dup(pool, t->ops, (size_t)t->n_ops * sizeof(TrjittFissionOp));
            s->calls = (FxShapeCall *)fx_dup(pool, t->calls, (size_t)t->n_calls * sizeof(FxShapeCall));
            s->varies = (uint8_t *)fx_alloc(pool, (size_t)t->n_params + 1U);
            s->cval = (uint64_t *)fx_dup(pool, t->params, (size_t)t->n_params * 8U);
            if (b->n_shapes == b->cap_shapes) {
                b->cap_shapes = b->cap_shapes ? b->cap_shapes * 2U : 256U;
                FxShape **np = (FxShape **)fx_alloc(pool, (size_t)b->cap_shapes * sizeof(FxShape *));
                if (np) { if (b->n_shapes) memcpy(np, b->shapes, (size_t)b->n_shapes * sizeof(FxShape *)); b->shapes = np; } else s->ops = NULL;
            }
            if (s->ops && s->calls && s->varies && s->cval) {
                for (uint32_t p = 0U; p < t->n_params; p++) { s->varies[p] = (t->psrc[p] != FX_NOSRC); s->n_vary += s->varies[p]; }
                for (uint32_t i = 0U; i < s->n_ops; i++) {
                    uint16_t *f[4];
                    const int nf = fx_op_refs(&s->ops[i], f);
                    for (int q = 0; q < nf; q++) *f[q] = REF(*f[q]);
                }
                for (uint32_t c = 0U; c < s->n_calls; c++) {
                    FxShapeCall *sc = &s->calls[c];
                    for (uint32_t j = 0U; j < 5U; j++) sc->reg[j] = REF(sc->reg[j]);
                    for (uint32_t j = 0U; j < sc->c.n_in; j++) sc->in[j] = REF(sc->in[j]);
                    sc->refuted = &b->refuted;
                }
                s->index = b->n_shapes;
                s->chain = b->bucket[h & 1023U];
                b->bucket[h & 1023U] = s;
                b->shapes[b->n_shapes++] = s;
            } else s = NULL;
        }
    }
    #undef REF
    pthread_mutex_unlock(&b->shape_mu);
    return s;
}

/* Mark the shared bytes that the new records of a class change. */
static void fx_mark_written(TrjittFissionBatch *b, uint32_t tid, const FxClass *c, const FxRec *r) {
    for (uint32_t s = 0U; s < r->raw.n_sinks; s++) {
        const FxSink *k = &r->raw.sinks[s];
        if (!k->hot) continue;
        const uint32_t at = fx_arena_at(&b->hot[c->form[k->acct].gid], k->off);
        for (uint32_t w = 0U; w < k->width; w++) {
            /* a constant that is the byte's value at the start of the batch changes nothing; a
             * byte only ever stored to like that stays out of the written set */
            if (!k->v.node && (uint8_t)(k->v.val >> (8U * w)) == b->arena0[at + w]) continue;
            if (!__atomic_load_n(&b->wmap[at + w], __ATOMIC_RELAXED)) {
                __atomic_store_n(&b->wmap[at + w], 1U, __ATOMIC_RELAXED);
                b->th[tid].wgrow = 1U;
            }
        }
    }
}
static void fx_job_mark(TrjittFissionBatch *b, uint32_t tid) {
    for (;;) {
        size_t end, at = fx_take(b, 8U, &end);
        if (at >= b->job_n) return;
        for (size_t ci = at; ci < end; ci++) {
            const FxFam *f = &b->fam[b->cls[ci].fam];
            for (uint32_t k = 0U; k < f->n_rec; k++) if (!f->rec[k].bail && !b->cls[ci].path[k].folded && !b->cls[ci].path[k].skipped) fx_mark_written(b, tid, &b->cls[ci], &f->rec[k]);
        }
    }
}

static void fx_job_fold(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    FxTape *t = NULL;
    FxFv *fv = NULL;
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) break;
        FxClass *cl = &b->cls[at];
        const FxFam *f = &b->fam[cl->fam];
        for (uint32_t k = 0U; k < f->n_rec; k++) {
            FxPath *p = &cl->path[k];
            const FxRec *r = &f->rec[k];
            if (p->folded) continue;
            p->folded = 1U; p->sp = NULL; p->usable = 0U; p->noop = 0U; p->bail = r->bail; p->pp = NULL; p->pre = p->post = NULL; p->n_patch = 0U;
            if (r->bail) continue;
            if (p->skipped) { p->bail = TRJITT_FISSION_BAIL_FEW; continue; }
            for (uint32_t q = 0U; q < r->n_pda && !p->bail; q++) if (cl->ans[r->q[q]].constant && !cl->ans[r->q[q]].ok[0]) p->bail = TRJITT_FISSION_BAIL_NOT_HERE;
            if (p->bail) continue;
            if (!t) { t = (FxTape *)malloc(sizeof(FxTape)); fv = (FxFv *)malloc(((size_t)1U << 16) * sizeof(FxFv)); }
            if (!t || !fv) { th->failed = 1U; break; }
            fx_fold_path(b, cl, r, t, fv);
            if (t->bad) { p->bail = (t->bad < 0) ? TRJITT_FISSION_BAIL_NOT_HERE : (uint32_t)t->bad; continue; }
            p->usable = 1U;
            p->extra = t->extra; p->extra_pos = t->extra_pos;
            if (t->n_ops == 0U) { p->noop = 1U; continue; }
            FxShape *s = fx_intern(b, t);
            p->psrc = (uint64_t *)fx_alloc(&th->pool, ((size_t)t->n_params + 1U) * 8U);
            p->patch = (FxPatch *)fx_dup(&th->pool, t->patch, (size_t)t->n_patch * sizeof(FxPatch));
            p->rec = (uint32_t *)fx_dup(&th->pool, t->rec, (size_t)t->n_calls * 4U);
            p->times = (uint32_t *)fx_dup(&th->pool, t->times, (size_t)t->n_calls * 4U);
            if (!s || !p->psrc || !p->patch || !p->rec || !p->times) { th->failed = 1U; p->usable = 0U; break; }
            uint32_t nv = 0U;
            for (uint32_t q = 0U; q < t->n_params; q++) if (t->psrc[q] != FX_NOSRC) p->psrc[nv++] = t->psrc[q];
            p->n_patch = t->n_patch;
            p->sp = s;
            for (uint32_t e = 0U; e < k && p->usable; e++) {
                const FxPath *q = &cl->path[e];
                const FxRec *re = &f->rec[e];
                /* the same tape on the same parameters under the same queries is the same path */
                if (q->usable && q->sp == s && memcmp(q->psrc, p->psrc, (size_t)nv * 8U) == 0 && re->n_pda == r->n_pda &&
                    memcmp(re->q, r->q, (size_t)r->n_pda * 2U) == 0) { p->usable = 0U; p->bail = TRJITT_FISSION_BAIL_NOT_HERE; }
            }
        }
    }
    free(t); free(fv);
}

/* ---- shapes: the three tapes ------------------------------------------------------------------------------ */

/* Run the callee of a call site: its native code where there is some, else the interpreter. */
static int64_t fx_call_site(void *ctx, FxCallBlk *blk) {
    FxShapeCall *sc = (FxShapeCall *)ctx;
    if (sc->c.derive) return fx_pda_site(sc->c.derive, sc->c.seed_len, blk->in, &blk->r0, blk->out);
    int64_t st = sc->native ? sc->native(blk) : -1;
    if (st < 0) st = fx_call_replay(&sc->c, blk->reg, blk->in, &blk->r0, blk->out);
    return st;
}
/* The same where only the call site itself is to be had: a path shared with other processes. A callee
 * that leaves what its native code covers means that the path does not hold. */
static int64_t fx_call_site_native(void *ctx, FxCallBlk *blk) {
    const FxShapeCall *sc = (const FxShapeCall *)ctx;
    return sc->c.derive ? fx_pda_site(sc->c.derive, sc->c.seed_len, blk->in, &blk->r0, blk->out) : sc->native(blk);
}
/* The same in Phase 3, where the callee's own results are there to be compared with what native
 * arithmetic said they were in Phase 2. */
static int64_t fx_call_site_checked(void *ctx, FxCallBlk *blk) {
    FxShapeCall *sc = (FxShapeCall *)ctx;
    const int64_t st = fx_call_site(ctx, blk);
    if (!sc->claimed || sc->proved || st < 0) return st;
    uint64_t want[4], lo = UINT64_MAX;
    if ((blk->reg[3] | blk->reg[4]) == 0ULL) return -1;
    fx_udivmod128(blk->reg[1], blk->reg[2], blk->reg[3], blk->reg[4], want);
    for (uint32_t j = 0U; j < 4U; j++) if (sc->c.out[j].va < lo) lo = sc->c.out[j].va;
    uint64_t bad = 0ULL;
    for (uint32_t j = 0U; j < 4U; j++) bad |= blk->out[j] ^ want[(sc->c.out[j].va - lo) >> 3];
    if (bad) { __atomic_fetch_add(sc->refuted, 1U, __ATOMIC_RELAXED); return -1; }
    return st;
}

/* TRJITT_FISSION_OWN_CODE in the environment: run every callee's own code, to compare the two. */
static int fx_own_code(void) { return getenv("TRJITT_FISSION_OWN_CODE") != NULL; }

/* The call is one that `replay_intrinsic` (`Trjitt/Decompile/Udiv128Code.lean`) speaks of (`Site`): a frame of 4,096 bytes and at most two
 * more of its own, where stack is, and below them the four words of the result, which are the outputs. `out[i]`: the cell of word `i`. The
 * callee's `r0` is not known, so nothing may read it. */
static int fx_exact_site(const FxShape *s, const FxShapeCall *sc, uint8_t out[4]) {
    const FxCall *k = &sc->c;
    if (!k->exact || k->derive || k->n_in || k->n_out != 4U) return 0;
    uint64_t lo = UINT64_MAX;
    uint32_t seen = 0U;
    for (uint32_t j = 0U; j < 4U; j++) if (k->out[j].va < lo) lo = k->out[j].va;
    for (uint32_t j = 0U; j < 4U; j++) {
        const uint64_t d = k->out[j].va - lo;
        if (d >= 32ULL || (d & 7ULL) || k->out[j].width != 8U) return 0;
        out[d >> 3] = (uint8_t)j; seen |= 1U << (d >> 3);
    }
    if (seen != 15U || lo < 0x200000000ULL || lo + 32ULL > k->own_lo || k->r10 != k->own_lo + 4096ULL || k->r10 + 2ULL * 8192ULL > 0x300000000ULL) return 0;
    if (k->prog->enable_stack_frame_gaps && (k->own_lo - 0x200000000ULL) % 8192ULL) return 0;
    if (sc->reg[0] >= s->n_params || s->varies[sc->reg[0]] || s->cval[sc->reg[0]] != lo) return 0;
    const uint32_t self = s->n_params + sc->at;
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        TrjittFissionOp o = s->ops[i];
        if (o.op == TRJITT_FX_CALLOUT) continue;
        uint16_t *f[4];
        const int n = fx_op_refs(&o, f);
        for (int j = 0; j < n; j++) if (*f[j] == self) return 0;
        if (o.op != TRJITT_FX_CALLF) continue;
        const FxShapeCall *q = &s->calls[o.imm];
        for (uint32_t j = 0U; j < 5U; j++) if (q->reg[j] == self) return 0;
        for (uint32_t j = 0U; j < q->c.n_in; j++) if (q->in[j] == self) return 0;
    }
    return 1;
}

static FxCalleeFn fx_callee_code(TrjittFissionBatch *b, const FxShape *s, FxShapeCall *sc) {
    FxCall c = sc->c;
    uint8_t out[4];
    const uint8_t exact = (uint8_t)(!b->no_exact && fx_exact_site(s, sc, out));
    uint8_t known[5];
    for (uint32_t j = 0U; j < 5U; j++) {
        known[j] = sc->reg[j] < s->n_params && !s->varies[sc->reg[j]];
        c.reg[j].val = known[j] ? s->cval[sc->reg[j]] : 0ULL;
    }
    pthread_mutex_lock(&b->shape_mu);
    FxCalleeEnt *e = b->callees;
    if (exact) for (; e; e = e->next) { if (e->proved && e->c.exact == c.exact && memcmp(e->out, out, 4U) == 0) break; }
    else for (; e; e = e->next) if (!e->proved && memcmp(&e->c, &c, sizeof(c)) == 0 && memcmp(e->known, known, 5U) == 0) break;
    if (!e) {
        e = (FxCalleeEnt *)fx_zalloc(&b->pool, sizeof(*e));
        if (e) {
            e->c = c; memcpy(e->known, known, 5U);
            if (exact) { e->fn = fx_jit_exact(b->code, c.exact, out); e->proved = e->fn != NULL; memcpy(e->out, out, 4U); }
            if (b->debug && e->proved) fprintf(stderr, "fission: the division at pc %llu is the machine's, with its proved count\n", (unsigned long long)c.entry_pc);
            if (!e->fn) e->fn = fx_jit_callee(b->code, &c, known);
            if (e->fn) b->st.n_native++;
            else if (b->debug) fprintf(stderr, "fission: the callee at pc %llu stays interpreted\n", (unsigned long long)c.entry_pc);
            e->next = b->callees; b->callees = e;
        }
    }
    const FxCalleeFn fn = e ? e->fn : NULL;
    sc->proved = e && e->proved;
    pthread_mutex_unlock(&b->shape_mu);
    return fn;
}

typedef struct FxLower {
    const FxShape *s;
    uint8_t  *keep;             /* per operation */
    uint8_t  *in;               /* per value: it is an input of the tape */
    uint16_t *inidx;
} FxLower;

/* Write the operations `keep` names as a tape of their own. Guards go right after the value they
 * test, so that a path that does not hold is given up early. `outs[k]` leaves value `outv[k]` in
 * slot `outs[k]`. */
static int fx_lower(FxPool *pool, const FxLower *L, uint32_t kind, uint32_t n_in, const uint16_t *outv, const uint32_t *outs,
                    uint32_t n_out, FxTapeX *x, int intrinsics) {
    const FxShape *s = L->s;
    const uint32_t np = s->n_params, nv = np + s->n_ops;
    uint32_t *map = (uint32_t *)malloc(((size_t)nv + 1U) * 4U), *ghead = (uint32_t *)calloc((size_t)nv + 1U, 4U), *gnext = (uint32_t *)calloc((size_t)s->n_ops + 1U, 4U);
    uint8_t *used = (uint8_t *)calloc((size_t)nv + 1U, 1U);
    uint16_t *in2 = (uint16_t *)calloc((size_t)nv + 1U, 2U);
    int rc = -1;
    if (!map || !ghead || !gnext || !used || !in2) goto done;
    #define USE(v) (used[(v)] = 1U)
    uint32_t kept = 0U;
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        if (!L->keep[i]) continue;
        TrjittFissionOp o = s->ops[i];
        uint16_t *f[4];
        const int n = (o.op == TRJITT_FX_CALLOUT) ? 0 : fx_op_refs(&o, f);
        for (int k = 0; k < n; k++) USE(*f[k]);
        if (o.op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &s->calls[o.imm];
            for (uint32_t j = 0U; j < 5U; j++) USE(sc->reg[j]);
            for (uint32_t j = 0U; j < sc->c.n_in; j++) USE(sc->in[j]);
        }
        kept++;
    }
    for (uint32_t k = 0U; k < n_out; k++) USE(outv[k]);
    uint16_t *takes = NULL, *inidx = L->inidx;
    if (kind == FX_TAPE_POST) {
        /* only the inputs it reads */
        takes = (uint16_t *)fx_alloc(pool, ((size_t)n_in + 1U) * 2U);
        if (!takes) goto done;
        n_in = 0U;
        for (uint32_t v = 0U; v < np; v++) if (L->in[v] && used[v]) { takes[n_in] = L->inidx[v]; in2[v] = (uint16_t)n_in++; }
        inidx = in2;
    }
    uint32_t nc = 0U;
    for (uint32_t v = 0U; v < np; v++) if (used[v] && !L->in[v]) nc++;
    uint64_t *consts = (uint64_t *)fx_alloc(pool, ((size_t)nc + 1U) * 8U);
    TrjittFissionOp *ops = (TrjittFissionOp *)fx_zalloc(pool, ((size_t)kept + n_out + (size_t)s->n_calls * 8U + 8U) * sizeof(TrjittFissionOp));
    FxTapeCall *calls = (FxTapeCall *)fx_zalloc(pool, ((size_t)s->n_calls + 1U) * sizeof(FxTapeCall));
    if (!consts || !ops || !calls) goto done;
    nc = 0U;
    for (uint32_t v = 0U; v < np; v++) if (used[v] && !L->in[v]) { map[v] = n_in + nc; consts[nc++] = s->cval[v]; }
    for (uint32_t v = 0U; v < nv; v++) if (L->in[v]) map[v] = inidx[v];
    const uint32_t base = n_in + nc;
    uint32_t no = 0U, ncall = 0U;
    for (uint32_t i = s->n_ops; i-- > 0U;) {
        if (s->ops[i].op != TRJITT_FX_GUARD || !L->keep[i]) continue;
        gnext[i] = ghead[s->ops[i].a];
        ghead[s->ops[i].a] = i + 1U;
    }
    #define GUARDS(v) do {                                                                              \
        for (uint32_t g_ = ghead[(v)]; g_; g_ = gnext[g_ - 1U]) {                                       \
            ops[no] = s->ops[g_ - 1U]; ops[no].a = (uint16_t)map[(v)]; no++;                            \
        }                                                                                               \
    } while (0)
    for (uint32_t v = 0U; v < nv; v++) if ((v < np && used[v]) || (L->in[v] && kind == FX_TAPE_REDUCE)) GUARDS(v);
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        const uint32_t self = np + i;
        const TrjittFissionOp *o = &s->ops[i];
        if (!L->keep[i] || o->op == TRJITT_FX_GUARD || o->op == TRJITT_FX_CALLOUT) continue;
        TrjittFissionOp r = *o;
        if (o->op == TRJITT_FX_CALLF) {
            FxShapeCall *sc = &s->calls[o->imm];
            const uint32_t nout = sc->c.n_out;
            if (intrinsics && sc->c.intrinsic == TRJITT_FX_UDIVMOD128 && !used[self] && !used[self + 1U + nout]) {
                uint64_t lo = UINT64_MAX;
                for (uint32_t j = 0U; j < nout; j++) if (sc->c.out[j].va < lo) lo = sc->c.out[j].va;
                for (uint32_t j = 0U; j < nout; j++) map[self + 1U + j] = base + no + (uint32_t)((sc->c.out[j].va - lo) >> 3);
                ops[no++] = (TrjittFissionOp){ TRJITT_FX_UDIVMOD128, 0U, (uint16_t)map[sc->reg[1]], (uint16_t)map[sc->reg[2]],
                                               (uint16_t)map[sc->reg[3]], (uint16_t)map[sc->reg[4]], 0U, 0U };
                for (uint32_t q = 1U; q < 4U; q++) ops[no++] = (TrjittFissionOp){ TRJITT_FX_PART, (uint8_t)q, 0U, 0U, 0U, 0U, 0U, 0U };
                sc->claimed = 1U;
            } else {
                FxTapeCall *tc = &calls[ncall];
                tc->ctx = sc; tc->n_in = sc->c.n_in; tc->n_out = nout;
                for (uint32_t j = 0U; j < 5U; j++) tc->reg[j] = (uint16_t)map[sc->reg[j]];
                for (uint32_t j = 0U; j < tc->n_in; j++) tc->in[j] = (uint16_t)map[sc->in[j]];
                map[self] = base + no;
                ops[no++] = (TrjittFissionOp){ TRJITT_FX_CALLF, (uint8_t)nout, 0U, 0U, 0U, 0U, 0U, ncall };
                for (uint32_t j = 0U; j <= nout; j++) {
                    map[self + 1U + j] = base + no;
                    ops[no++] = (TrjittFissionOp){ TRJITT_FX_CALLOUT, (uint8_t)j, 0U, 0U, 0U, 0U, 0U, ncall };
                }
                ncall++;
                GUARDS(self);
            }
            for (uint32_t j = 0U; j <= nout; j++) GUARDS(self + 1U + j);
            continue;
        }
        uint16_t *f[4];
        const int n = fx_op_refs(&r, f);
        for (int k = 0; k < n; k++) *f[k] = (uint16_t)map[*f[k]];
        map[self] = base + no;
        ops[no++] = r;
        GUARDS(self);
    }
    for (uint32_t k = 0U; k < n_out; k++) ops[no++] = (TrjittFissionOp){ TRJITT_FX_OUT, 0U, (uint16_t)map[outv[k]], 0U, 0U, 0U, 0U, outs[k] };
    #undef GUARDS
    #undef USE
    memset(x, 0, sizeof(*x));
    x->kind = kind; x->n_params = n_in; x->n_consts = nc; x->n_ops = no;
    x->takes = takes;
    x->ops = ops; x->consts = consts; x->calls = calls; x->n_calls = ncall; x->ro = s->ro;
    x->call = (kind == FX_TAPE_POST) ? fx_call_site_checked : fx_call_site;
    if (base + no > 0xFFFFU) goto done;
    rc = 0;
done:
    free(map); free(ghead); free(gnext); free(used); free(in2);
    return rc;
}

/* What `keep` (backwards from what is already marked) needs; `stop(v)` values are inputs. */
static void fx_close(const FxShape *s, uint8_t *keep, const uint8_t *stop) {
    const uint32_t np = s->n_params;
    #define NEED(v) do { const uint32_t v_ = (v); if (v_ >= np && !stop[v_]) keep[v_ - np] = 1U; } while (0)
    int acc = 0;
    for (uint32_t i = s->n_ops; i-- > 0U;) {
        TrjittFissionOp o = s->ops[i];
        if (o.op == TRJITT_FX_ACCEQ) acc = keep[i];
        else if (o.op == TRJITT_FX_ACCA || o.op == TRJITT_FX_ACCB || o.op == TRJITT_FX_ACCZ) keep[i] = (uint8_t)acc;
        if (!keep[i]) continue;
        uint16_t *f[4];
        const int n = fx_op_refs(&o, f);
        for (int k = 0; k < n; k++) NEED(*f[k]);
        if (o.op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &s->calls[o.imm];
            for (uint32_t j = 0U; j < 5U; j++) NEED(sc->reg[j]);
            for (uint32_t j = 0U; j < sc->c.n_in; j++) NEED(sc->in[j]);
        }
    }
    #undef NEED
}

static int fx_build_shape(TrjittFissionBatch *b, FxPool *pool, FxShape *s) {
    const uint32_t np = s->n_params, nv = np + s->n_ops;
    const int intr = b->opt.native_division != 0U && !b->no_intrinsics;
    s->built = 1U; s->reducible = 0U; s->has_pre = 0U; s->has_post = 0U;
    memset(&s->pub, 0, sizeof(s->pub));
    s->pub.hash = s->hash;
    for (uint32_t c = 0U; c < s->n_calls; c++) {
        s->calls[c].claimed = 0U;
        if (b->code && !s->calls[c].native) s->calls[c].native = fx_callee_code(b, s, &s->calls[c]);
    }
    uint8_t *hot = (uint8_t *)calloc((size_t)nv + 1U, 1U), *stop = (uint8_t *)calloc((size_t)nv + 1U, 1U);
    uint8_t *kr = (uint8_t *)calloc((size_t)s->n_ops + 1U, 1U), *kp = (uint8_t *)calloc((size_t)s->n_ops + 1U, 1U);
    uint8_t *none = (uint8_t *)calloc((size_t)nv + 1U, 1U), *raw = (uint8_t *)calloc((size_t)nv + 1U, 1U);
    uint16_t *idx = (uint16_t *)calloc((size_t)nv + 1U, 2U), *ridx = (uint16_t *)calloc((size_t)nv + 1U, 2U);
    uint16_t *outv = (uint16_t *)malloc(((size_t)nv + 8U) * 2U);
    uint32_t *outs = (uint32_t *)malloc(((size_t)nv + 8U) * 4U);
    int rc = -1;
    if (!hot || !stop || !kr || !kp || !none || !raw || !idx || !ridx || !outv || !outs) goto done;
    uint32_t nr = 0U;
    for (uint32_t p = 0U; p < np; p++) if (s->varies[p]) { raw[p] = 1U; ridx[p] = (uint16_t)nr++; }
    /* what depends on shared bytes */
    int acc = 0;
    uint32_t n_stores = 0U, n_guards = 0U;
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        TrjittFissionOp o = s->ops[i];
        uint16_t *f[4];
        const int n = fx_op_refs(&o, f);
        int h = (o.op == TRJITT_FX_LOAD);
        for (int k = 0; k < n; k++) h |= hot[*f[k]];
        if (o.op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &s->calls[o.imm];
            for (uint32_t j = 0U; j < 5U; j++) h |= hot[sc->reg[j]];
            for (uint32_t j = 0U; j < sc->c.n_in; j++) h |= hot[sc->in[j]];
        }
        if (o.op == TRJITT_FX_ACCZ) acc = 0;
        if (o.op == TRJITT_FX_ACCA || o.op == TRJITT_FX_ACCB) acc |= h;
        if (o.op == TRJITT_FX_ACCEQ) h = acc;
        hot[np + i] = (uint8_t)h;
        if (o.op == TRJITT_FX_GUARD) { if (h) { kr[i] = 1U; n_guards++; } else kp[i] = 1U; }
        if (o.op == TRJITT_FX_STORE) { kr[i] = 1U; n_stores++; }
        if (o.op == TRJITT_FX_LOAD) kr[i] = 1U;
    }
    /* the reduce tape: from its guards, stores and loads back to values that are the transaction's own */
    for (uint32_t v = 0U; v < nv; v++) stop[v] = !hot[v];
    fx_close(s, kr, stop);
    uint32_t nf = 0U;
    memset(stop, 0, nv);
    #define FRONT(v) do { const uint32_t v_ = (v); if (!hot[v_] && !(v_ < np && !raw[v_]) && !stop[v_]) { stop[v_] = 1U; idx[v_] = (uint16_t)nf; outv[nf] = (uint16_t)v_; outs[nf] = nf; nf++; } } while (0)
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        if (!kr[i]) continue;
        TrjittFissionOp o = s->ops[i];
        uint16_t *f[4];
        const int n = fx_op_refs(&o, f);
        for (int k = 0; k < n; k++) FRONT(*f[k]);
        if (o.op == TRJITT_FX_CALLF) {
            const FxShapeCall *sc = &s->calls[o.imm];
            for (uint32_t j = 0U; j < 5U; j++) FRONT(sc->reg[j]);
            for (uint32_t j = 0U; j < sc->c.n_in; j++) FRONT(sc->in[j]);
        }
    }
    #undef FRONT
    if (nf > TRJITT_FISSION_MAX_PARAMS || s->n_loads > TRJITT_FISSION_MAX_LOADS || n_stores > FX_MAX_STORES) {
        if (b->debug) fprintf(stderr, "fission: a tape has %u parameters, %u loads and %u stores: more than a shape may\n", nf, s->n_loads, n_stores);
        rc = 0;
        goto done;
    }
    uint32_t any_r = 0U, any_p = nf;
    for (uint32_t i = 0U; i < s->n_ops; i++) any_r |= kr[i];
    FxLower L = { s, kr, stop, idx };
    if (any_r) {
        if (fx_lower(pool, &L, FX_TAPE_REDUCE, nf, NULL, NULL, 0U, &s->red, intr) != 0) goto done;
        s->pub.n_params = nf; s->pub.n_consts = s->red.n_consts; s->pub.n_ops = s->red.n_ops; s->pub.n_values = nf + s->red.n_consts + s->red.n_ops;
        s->pub.n_guards = n_guards; s->pub.n_stores = n_stores; s->pub.n_outs = s->n_loads; s->pub.n_loads = s->n_loads;
        for (uint32_t i = 0U; i < s->red.n_ops; i++) s->pub.n_calls += (s->red.ops[i].op == TRJITT_FX_CALLF || s->red.ops[i].op == TRJITT_FX_ROLOAD);
        s->pub.klass = TRJITT_FISSION_CLASS_SERIAL;
        s->pub.ops = s->red.ops; s->pub.consts = s->red.consts;
    }
    /* the pre tape: its guards, and what the reduce tape takes as given */
    for (uint32_t k = 0U; k < nf; k++) if (outv[k] >= np) kp[outv[k] - np] = 1U;
    fx_close(s, kp, none);
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        any_p |= kp[i];
        if (s->ops[i].op == TRJITT_FX_CALLOUT) kp[i] = kp[s->ops[i].a - np];
    }
    if (any_p) {
        L.keep = kp; L.in = raw; L.inidx = ridx;
        if (fx_lower(pool, &L, FX_TAPE_POST, nr, outv, outs, nf, &s->pre, intr) != 0) goto done;
        s->pre.call = fx_call_site;
        s->has_pre = 1U;
    }
    /* the post tape: the transaction's own bytes, and how long the calls took */
    memset(kp, 0, s->n_ops);
    uint32_t no = 0U;
    for (uint32_t i = 0U; i < s->n_ops; i++) {
        const TrjittFissionOp *o = &s->ops[i];
        if (o->op == TRJITT_FX_OUT) {
            outv[no] = o->a; outs[no++] = o->aux ? s->n_patch + s->n_calls : o->imm;
            if (o->a >= np) kp[o->a - np] = 1U;
        } else if (o->op == TRJITT_FX_CALLF) {
            kp[i] = 1U;
            outv[no] = (uint16_t)(np + i + 1U + s->calls[o->imm].c.n_out); outs[no++] = s->n_patch + o->imm;
        }
    }
    if (no) {
        fx_close(s, kp, none);
        L.keep = kp; L.in = raw; L.inidx = ridx;
        if (fx_lower(pool, &L, FX_TAPE_POST, nr, outv, outs, no, &s->post, 0) != 0) goto done;
        s->has_post = 1U;
    }
    s->reducible = 1U;
    rc = 0;
done:
    free(hot); free(stop); free(kr); free(kp); free(none); free(raw); free(idx); free(ridx); free(outv); free(outs);
    return rc;
}

/* Native code for a tape, when it is worth it. */
static void fx_compile(TrjittFissionBatch *b, FxTapeX *x) {
    const FxTapeFn fn = fx_jit_tape(b->code, x);
    if (fn) __atomic_fetch_add(&b->st.n_native, 1U, __ATOMIC_RELAXED);
    else if (b->debug) fprintf(stderr, "fission: a tape of %u operations stays interpreted\n", x->n_ops);
    __atomic_store_n(&x->fn, fn, __ATOMIC_RELEASE);
}
#define FX_UNION_OUTS  1024U            /* words a tape may leave at most: a union tape's */
static inline int fx_run_tape(TrjittFissionBatch *b, FxThread *th, FxTapeX *x, void *mem, const uint64_t *params, uint64_t *out) {
    FxTapeFn fn = __atomic_load_n(&x->fn, __ATOMIC_ACQUIRE);
    if (__builtin_expect(fn != NULL && b->opt.native != 2U, 1)) return (int)fn(mem, params, out);
    if (!fn && b->code && __atomic_fetch_add(&x->runs, 1U, __ATOMIC_RELAXED) == FX_WARM) { fx_compile(b, x); fn = x->fn; }
    if (!fn || b->opt.native != 2U) return (int)fx_tape_run(x, mem, params, out, th->v);
    /* both, on copies; the first has the last word */
    const size_t len = (x->kind == FX_TAPE_REDUCE && mem) ? b->arena_len : 0U;
    uint64_t o1[FX_UNION_OUTS], o2[sizeof(o1) / 8U];
    memset(o1, 0, sizeof(o1)); memset(o2, 0, sizeof(o2));
    uint8_t *m1 = (uint8_t *)malloc(len + 8U), *m2 = (uint8_t *)malloc(len + 8U);
    if (!m1 || !m2) { free(m1); free(m2); return (int)fx_tape_run(x, mem, params, out, th->v); }
    if (len) { memcpy(m1, mem, len); memcpy(m2, mem, len); }
    const int r1 = (int)fx_tape_run(x, len ? (void *)m1 : mem, params, o1, th->v), r2 = (int)fn(len ? (void *)m2 : mem, params, o2);
    if (r1 != r2 || (len && memcmp(m1, m2, len) != 0) || (r1 && memcmp(o1, o2, sizeof(o1)) != 0)) th->mismatches++;
    if (r1 && len) memcpy(mem, m1, len);
    for (uint32_t i = 0U; i < x->n_ops && r1; i++) {
        if (x->ops[i].op == TRJITT_FX_OUT) out[x->ops[i].imm] = o1[x->ops[i].imm];
        else if (x->ops[i].op == TRJITT_FX_LOAD && len) out[x->ops[i].d] = o1[x->ops[i].d];
    }
    free(m1); free(m2);
    return r1;
}

static void fx_job_compile(TrjittFissionBatch *b, uint32_t tid) {
    (void)tid;
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) return;
        FxShape *s = b->shapes[b->work[at]];
        if (s->has_pre && !s->pre.fn) fx_compile(b, &s->pre);
        if (s->red.n_ops && !s->red.fn) fx_compile(b, &s->red);
        if (s->has_post && !s->post.fn) fx_compile(b, &s->post);
    }
}

/* ---- from records to checked paths --------------------------------------------------------------------------- */

static int fx_cmp_order(const void *x, const void *y) {
    const uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
    return (a < b) ? 1 : (a > b) ? -1 : 0;
}

/* Paths tried in the order in which they have held so far. */
static void fx_order(const TrjittFissionBatch *b, FxClass *c) {
    const FxFam *f = &b->fam[c->fam];
    uint64_t key[FX_MAX_PATHS];
    uint32_t n = 0U;
    for (uint32_t k = 0U; k < f->n_rec; k++) if (c->path[k].usable) key[n++] = (c->path[k].hits << 8) | (255U - k);
    qsort(key, n, 8U, fx_cmp_order);
    c->n_order = n;
    for (uint32_t k = 0U; k < n; k++) c->order[k] = (uint8_t)(255U - (key[k] & 255U));
}

#define FX_UNION_OPS   12000U
#define FX_UNION_WORDS 256U
#define FX_UNION_MIN   512U             /* members a union tape has to be good for */

typedef struct FxUb {                   /* a union tape being built; operands are tagged like a folded tape's */
    TrjittFissionOp ops[FX_UNION_OPS + 8U];
    uint32_t n_ops, n_words, n_consts, n_outs;
    uint64_t words[FX_UNION_WORDS], consts[FX_TAPE_PARAMS];
    uint16_t outv[FX_UNION_OUTS];
    uint32_t hash[8192];
    struct { uint16_t v; uint32_t yes, no; } guard[2048]; uint32_t n_guards;
    int      bad;
} FxUb;
/* tags: word 0x8000 | i, constant 0x4000 | i, else an operation */
static uint16_t fx_ub_word(FxUb *u, uint64_t src) {
    for (uint32_t k = 0U; k < u->n_words; k++) if (u->words[k] == src) return (uint16_t)(0x8000U | k);
    if (u->n_words == FX_UNION_WORDS) { u->bad = 1; return 0x8000U; }
    u->words[u->n_words] = src;
    return (uint16_t)(0x8000U | u->n_words++);
}
static uint16_t fx_ub_const(FxUb *u, uint64_t c) {
    for (uint32_t k = 0U; k < u->n_consts; k++) if (u->consts[k] == c) return (uint16_t)(0x4000U | k);
    if (u->n_consts == FX_TAPE_PARAMS) { u->bad = 1; return 0x4000U; }
    u->consts[u->n_consts] = c;
    return (uint16_t)(0x4000U | u->n_consts++);
}
static uint16_t fx_ub_op(FxUb *u, TrjittFissionOp o, uint32_t extra) {
    uint64_t w[2];
    memcpy(w, &o, 16U);
    uint32_t s = (uint32_t)fx_mix(fx_mix(7ULL, w[0]), w[1]) & 8191U;
    for (; u->hash[s]; s = (s + 1U) & 8191U) if (memcmp(&u->ops[u->hash[s] - 1U], &o, sizeof(o)) == 0) return (uint16_t)(u->hash[s] - 1U);
    if (u->n_ops + 1U + extra > FX_UNION_OPS || u->n_ops > 6000U) { u->bad = 1; return 0U; }
    const uint16_t at = (uint16_t)u->n_ops;
    u->hash[s] = u->n_ops + 1U;
    u->ops[u->n_ops++] = o;
    for (uint32_t q = 1U; q <= extra; q++) u->ops[u->n_ops++] = (TrjittFissionOp){ TRJITT_FX_PART, (uint8_t)q, 0U, 0U, 0U, 0U, 0U, 0U };
    return at;
}
/* Can the tape be part of a union: does nothing in it but a guard give up? */
static int fx_ub_plain(const FxTapeX *x) {
    for (uint32_t i = 0U; i < x->n_ops; i++) {
        const TrjittFissionOp *o = &x->ops[i];
        if (o->op == TRJITT_FX_CALLF || o->op == TRJITT_FX_ROLOAD || (o->op >= TRJITT_FX_ACCZ && o->op <= TRJITT_FX_ACCEQ)) return 0;
        if (o->op == TRJITT_FX_UDIVMOD128) {
            const uint32_t lo = x->n_params, hi = lo + x->n_consts;
            if (!((o->c >= lo && o->c < hi && x->consts[o->c - lo]) || (o->d >= lo && o->d < hi && x->consts[o->d - lo]))) return 0;
        }
    }
    return 1;
}

static void fx_build_union(TrjittFissionBatch *b, FxClass *c, FxPool *pool, uint32_t set) {
    FxUnion *un = &c->uni;
    const FxFam *f = &b->fam[c->fam];
    un->set = 0U;
    FxUb *u = (FxUb *)malloc(sizeof(FxUb));
    uint16_t *map = (uint16_t *)malloc(65536U * 2U);
    if (!u || !map) goto done;
    u->n_ops = u->n_words = u->n_consts = u->n_outs = u->n_guards = 0U; u->bad = 0;
    memset(u->hash, 0, sizeof(u->hash));
    u->outv[u->n_outs++] = 0U;      /* the ruled out paths, filled in at the end */
    uint32_t got = 0U;
    for (uint32_t k = 0U; k < f->n_rec && !u->bad; k++) {
        const FxPath *p = &c->path[k];
        if (!((set >> k) & 1U) || !p->sp || !p->sp->has_pre || !fx_ub_plain(&p->sp->pre)) continue;
        const FxTapeX *x = &p->sp->pre;
        const uint32_t base = x->n_params + x->n_consts;
        un->slot[k] = (uint16_t *)fx_zalloc(pool, ((size_t)p->sp->pub.n_params + 1U) * 2U);
        if (!un->slot[k]) goto done;
        for (uint32_t q = 0U; q < x->n_params; q++) map[q] = fx_ub_word(u, p->psrc[x->takes[q]]);
        for (uint32_t q = 0U; q < x->n_consts; q++) map[x->n_params + q] = fx_ub_const(u, x->consts[q]);
        for (uint32_t i = 0U; i < x->n_ops && !u->bad; i++) {
            TrjittFissionOp o = x->ops[i];
            if (o.op == TRJITT_FX_PART) { map[base + i] = (uint16_t)(map[base + i - 1U] + 1U); continue; }
            if (o.op == TRJITT_FX_GUARD) {
                const uint16_t v = map[o.a];
                uint32_t g = 0U;
                while (g < u->n_guards && u->guard[g].v != v) g++;
                if (g == 2048U) { u->bad = 1; break; }
                if (g == u->n_guards) { u->guard[g].v = v; u->guard[g].yes = u->guard[g].no = 0U; u->n_guards++; }
                if (o.aux) u->guard[g].yes |= 1U << k; else u->guard[g].no |= 1U << k;
                continue;
            }
            if (o.op == TRJITT_FX_OUT) {
                const uint16_t v = map[o.a];
                uint32_t q = 1U;
                while (q < u->n_outs && u->outv[q] != v) q++;
                if (q == FX_UNION_OUTS) { u->bad = 1; break; }
                if (q == u->n_outs) u->outv[u->n_outs++] = v;
                un->slot[k][o.imm] = (uint16_t)q;
                continue;
            }
            if (o.op == TRJITT_FX_UDIVMOD128) { o.a = map[o.a]; o.b = map[o.b]; o.c = map[o.c]; o.d = map[o.d]; map[base + i] = fx_ub_op(u, o, 3U); continue; }
            uint16_t *r[4];
            const int n = fx_op_refs(&o, r);
            for (int q = 0; q < n; q++) *r[q] = map[*r[q]];
            map[base + i] = fx_ub_op(u, o, 0U);
        }
        got |= 1U << k;
    }
    if (u->bad || __builtin_popcount(got) < 2) goto done;
    /* a path is ruled out where a guard's value is not what it needs */
    const uint16_t zero = fx_ub_const(u, 0ULL);
    uint16_t dead = zero;
    for (uint32_t g = 0U; g < u->n_guards; g++) {
        const uint32_t yes = u->guard[g].yes, no = u->guard[g].no;
        const uint16_t isz = fx_ub_op(u, (TrjittFissionOp){ TRJITT_FX_EQ, 0U, u->guard[g].v, zero, 0U, 0U, 0U, 0U }, 0U);
        /* zero: `yes` goes; otherwise `no` goes */
        uint16_t t = fx_ub_op(u, (TrjittFissionOp){ TRJITT_FX_MUL, 0U, isz, fx_ub_const(u, (uint64_t)yes - (uint64_t)no), 0U, 0U, 0U, 0U }, 0U);
        if (no) t = fx_ub_op(u, (TrjittFissionOp){ TRJITT_FX_ADD, 0U, t, fx_ub_const(u, no), 0U, 0U, 0U, 0U }, 0U);
        dead = (dead == zero) ? t : fx_ub_op(u, (TrjittFissionOp){ TRJITT_FX_OR, 0U, dead, t, 0U, 0U, 0U, 0U }, 0U);
    }
    if (u->bad) goto done;
    u->outv[0] = dead;
    const uint32_t base = u->n_words + u->n_consts;
    TrjittFissionOp *ops = (TrjittFissionOp *)fx_zalloc(pool, ((size_t)u->n_ops + u->n_outs) * sizeof(TrjittFissionOp));
    un->get = fx_gets(pool, f, u->words, NULL, u->n_words);
    uint64_t *consts = (uint64_t *)fx_dup(pool, u->consts, (size_t)u->n_consts * 8U);
    if (!ops || !un->get || !consts || base + u->n_ops + u->n_outs > 0xFFFFU) goto done;
    #define AT(r) ((uint16_t)(((r) & 0x8000U) ? ((r) & 0x7FFFU) : ((r) & 0x4000U) ? u->n_words + ((r) & 0x3FFFU) : base + (r)))
    for (uint32_t i = 0U; i < u->n_ops; i++) {
        TrjittFissionOp o = u->ops[i];
        if (o.op == TRJITT_FX_UDIVMOD128) { o.a = AT(o.a); o.b = AT(o.b); o.c = AT(o.c); o.d = AT(o.d); }
        else { uint16_t *r[4]; const int n = fx_op_refs(&o, r); for (int q = 0; q < n; q++) *r[q] = AT(*r[q]); }
        ops[i] = o;
    }
    for (uint32_t q = 0U; q < u->n_outs; q++) ops[u->n_ops + q] = (TrjittFissionOp){ TRJITT_FX_OUT, 0U, AT(u->outv[q]), 0U, 0U, 0U, 0U, q };
    #undef AT
    memset(&un->x, 0, sizeof(un->x));
    un->x.kind = FX_TAPE_POST; un->x.n_params = u->n_words; un->x.n_consts = u->n_consts; un->x.n_ops = u->n_ops + u->n_outs;
    un->x.ops = ops; un->x.consts = consts;
    if (b->code) fx_compile(b, &un->x);
    un->set = got;
done:
    free(u); free(map);
}
static void fx_job_union(TrjittFissionBatch *b, uint32_t tid) {
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) return;
        FxClass *c = &b->cls[b->work[at]];
        fx_build_union(b, c, &b->th[tid].pool, c->redo);
    }
}

/* Which transactions may take which paths, and with what parameters: transactions [adm_lo, adm_hi). */
/* What transaction `i` has left of its limit after what the record took. */
static uint64_t fx_room_of(const TrjittFissionBatch *b, size_t i, const FxFam *f, const FxRec *rec) {
    (void)f;
    if (!(b->txs[i].host_rules & TRJITT_SIM_HOST_LIMITS)) return rec->cu_room;
    const uint64_t lim = fx_limit_of(&b->txs[i]);
    return lim > rec->units ? lim - rec->units : 0ULL;
}
/* May a transaction with this limit take the record at all? One that ran out of units, or was charged all of
 * them, is for its own limit only. */
static int fx_limit_fits(const TrjittFissionBatch *b, size_t i, const FxRec *rec) {
    const TrjittSimTx *tx = &b->txs[i];
    if (!(tx->host_rules & TRJITT_SIM_HOST_LIMITS)) return 1;
    const uint64_t with = (tx->host_rules & TRJITT_SIM_HOST_FEE) ? FX_CU_MAX : fx_limit_of(&b->txs[rec->from]), has = fx_limit_of(tx);
    return has == with || (rec->units <= has && !(rec->err.kind != TRJITT_SIM_OK && rec->units >= with));
}

static void fx_job_admit(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    uint64_t raw[FX_TAPE_PARAMS], uout[FX_UNION_OUTS];
    for (;;) {
        size_t end, at = fx_take(b, 128U, &end);
        if (at >= b->job_n) return;
        for (size_t i = b->adm_lo + at; i < b->adm_lo + end; i++) {
            const FxTx *t = &b->tx[i];
            FxClass *c = &b->cls[t->cls];
            const FxFam *f = &b->fam[c->fam];
            uint32_t todo = c->redo, m = c->adm[t->rank] & ~todo;
            if (c->uni.set && (c->uni.set & ~todo) == 0U) {
                fx_gather(c, t, c->uni.get, c->uni.x.n_params, raw);
                if (fx_run_tape(b, th, &c->uni.x, NULL, raw, uout)) {
                    todo &= ~c->uni.set;
                    for (uint32_t u = c->uni.set & ~(uint32_t)uout[0]; u; u &= u - 1U) {
                        const uint32_t k = (uint32_t)__builtin_ctz(u);
                        const FxPath *p = &c->path[k];
                        const FxRec *r = &f->rec[k];
                        int ok = 1;
                        for (uint32_t q = 0U; q < r->n_pda && ok; q++) { const FxAns *a = &c->ans[r->q[q]]; ok = a->ok[fx_member_ans(a, t->rank)]; }
                        if (!ok) continue;
                        m |= 1U << k;
                        const uint32_t np = p->sp->pub.n_params;
                        if (np) { uint64_t *pp = p->pp + (size_t)t->rank * np; for (uint32_t q = 0U; q < np; q++) pp[q] = uout[c->uni.slot[k][q]]; }
                    }
                }
            }
            for (; todo; todo &= todo - 1U) {
                const uint32_t k = (uint32_t)__builtin_ctz(todo);
                FxPath *p = &c->path[k];
                const FxRec *r = &f->rec[k];
                int ok = 1;
                for (uint32_t q = 0U; q < r->n_pda && ok; q++) { const FxAns *a = &c->ans[r->q[q]]; ok = a->ok[fx_member_ans(a, t->rank)]; }
                if (ok && p->sp && p->sp->has_pre) {
                    FxShape *s = p->sp;
                    fx_gather(c, t, p->pre, s->pre.n_params, raw);
                    ok = fx_run_tape(b, th, &s->pre, NULL, raw, p->pp ? p->pp + (size_t)t->rank * s->pub.n_params : raw);
                }
                if (ok) m |= 1U << k;
            }
            for (uint32_t k = 0U; k < f->n_rec; k++) if (((m >> k) & 1U) && !fx_limit_fits(b, i, &f->rec[k])) m &= ~(1U << k);
            c->adm[t->rank] = m;
        }
    }
}
static void fx_admit(TrjittFissionBatch *b, size_t lo, size_t hi) {
    if (lo >= hi) return;
    const uint64_t t0 = fx_now();
    b->adm_lo = lo; b->adm_hi = hi;
    size_t n = 0U;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        c->uni.set = 0U;
        if (__builtin_popcount(c->redo) > 1 && (uint64_t)c->n_members * (hi - lo) / b->n >= FX_UNION_MIN) b->work[n++] = ci;
    }
    if (n) fx_run_job(b, fx_job_union, n);
    fx_run_job(b, fx_job_admit, hi - lo);
    const uint64_t dt = fx_now() - t0;
    b->st.admit_ns += dt; b->st.fold_ns += dt;
}

static void fx_job_build(TrjittFissionBatch *b, uint32_t tid) {
    for (;;) {
        size_t end, at = fx_take(b, 8U, &end);
        if (at >= b->job_n) return;
        for (; at < end; at++) if (fx_build_shape(b, &b->th[tid].pool, b->shapes[b->work[at]]) != 0) b->th[tid].failed = 1U;
    }
}

static int fx_build_shapes(TrjittFissionBatch *b) {
    size_t n = 0U;
    if (fx_need_work(b, (size_t)b->n_shapes + b->n_cls + 1U) != 0) return -1;
    for (uint32_t i = 0U; i < b->n_shapes; i++) b->shapes[i]->members = 0U;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) {
        const FxPath *p = &b->cls[ci].path[k];
        if (p->usable && p->sp) p->sp->members += b->cls[ci].n_members;
    }
    for (uint32_t i = 0U; i < b->n_shapes; i++) if (b->shapes[i]->members && !b->shapes[i]->built) b->work[n++] = i;
    if (n) fx_run_job(b, fx_job_build, n);
    if (fx_failed(b)) return -1;
    n = 0U;
    for (uint32_t i = 0U; i < b->n_shapes; i++) {
        FxShape *s = b->shapes[i];
        if (!s->members) continue;
        s->pub.members = s->members;
        if (b->code && s->reducible && s->members >= 256U && !(s->pre.fn || s->red.fn || s->post.fn)) b->work[n++] = i;
    }
    if (n) fx_run_job(b, fx_job_compile, n);
    return 0;
}

/* Folding a record for a class takes a fraction of what executing a transaction does. A class of a few gets the records
 * that have held most often, and what none of these holds for is executed. (Two transactions that name an account of
 * one of them are a class each; an attacker can make many of those.) */
#define FX_SMALL_TRIES 3U
/* So many records of a family that came to nothing are enough. (Two were: two transactions that cannot pay their fee,
 * sent first, and nobody else's of that form was recorded.) */
#define FX_FRUITLESS 8U
/* A round of recording takes as long as executing some dozens of transactions, whatever it records. */
#define FX_ROUND 8U                     /* times `min_members` */
static void fx_choose(TrjittFissionBatch *b) {
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        const FxClass *c = &b->cls[ci];
        FxFam *f = &b->fam[c->fam];
        for (uint32_t k = 0U; k < f->n_rec; k++) { f->rec[k].weight += c->path[k].hits - c->path[k].weighed; c->path[k].weighed = c->path[k].hits; }
    }
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        const FxFam *f = &b->fam[c->fam];
        if (c->n_members >= b->opt.min_members || f->n_rec <= FX_SMALL_TRIES) continue;
        uint32_t best = 0U;
        for (uint32_t t = 0U; t < FX_SMALL_TRIES; t++) {
            uint32_t at = UINT32_MAX;
            for (uint32_t k = 0U; k < f->n_rec; k++) if (!((best >> k) & 1U) && !f->rec[k].bail && (at == UINT32_MAX || f->rec[k].weight > f->rec[at].weight)) at = k;
            if (at != UINT32_MAX) best |= 1U << at;
        }
        for (uint32_t k = 0U; k < f->n_rec; k++) if (!c->path[k].folded) { c->path[k].skipped = !((best >> k) & 1U); c->skips |= c->path[k].skipped; }
    }
}

/* Fold the records that are not folded yet and give their members somewhere to put parameters. */
static int fx_fold_all(TrjittFissionBatch *b) {
    const uint64_t t0 = fx_now();
    if (fx_answer_queries(b) != 0) return -1;
    const uint64_t t1 = fx_now();
    b->st.derive_ns += t1 - t0;
    b->st.n_rounds++;
    for (uint32_t t = 0U; t < b->n_threads; t++) b->th[t].wgrow = 0U;
    fx_choose(b);
    fx_run_job(b, fx_job_mark, b->n_cls);
    int grew = 0;
    for (uint32_t t = 0U; t < b->n_threads; t++) grew |= b->th[t].wgrow;
    if (grew) memset(b->rmap, 0, b->arena_len);
    if (grew) for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) b->cls[ci].path[k].folded = 0U;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        for (uint32_t k = 0U; k < b->fam[c->fam].n_rec; k++) if (!c->path[k].folded) c->redo |= 1U << k;
    }
    fx_run_job(b, fx_job_fold, b->n_cls);
    const uint64_t t2 = fx_now();
    if (fx_failed(b) || fx_build_shapes(b) != 0) return -1;
    b->st.build_ns += fx_now() - t2;
    if (b->debug) fprintf(stderr, "fission: queries %.3f ms, folds %.3f ms, tapes %.3f ms%s\n", (double)(t1 - t0) / 1e6, (double)(t2 - t1) / 1e6, (double)(fx_now() - t2) / 1e6, grew ? ", everything folded again" : "");
    b->st.n_refolds += (uint64_t)grew;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        c->max_loads = 0U;
        for (uint32_t k = 0U; k < b->fam[c->fam].n_rec; k++) {
            FxPath *p = &c->path[k];
            if (p->usable && p->sp && !p->sp->reducible) { p->usable = 0U; p->bail = (p->sp->n_loads > TRJITT_FISSION_MAX_LOADS) ? TRJITT_FISSION_BAIL_OUTS : TRJITT_FISSION_BAIL_PARAMS; }
            if (!p->usable) { if ((c->redo >> k) & 1U) { c->redo &= ~(1U << k); for (uint32_t m = 0U; m < c->n_members; m++) c->adm[m] &= ~(1U << k); } continue; }
            if (!p->sp) continue;
            p->noop = p->sp->red.n_ops == 0U;
            if (!p->pre) {
                p->pre = fx_gets(&b->pool, &b->fam[c->fam], p->psrc, p->sp->pre.takes, p->sp->pre.n_params);
                p->post = fx_gets(&b->pool, &b->fam[c->fam], p->psrc, p->sp->post.takes, p->sp->post.n_params);
                if (!p->pre || !p->post) return -1;
            }
            if (p->sp->n_loads > c->max_loads) c->max_loads = p->sp->n_loads;
            if (!p->pp && p->sp->pub.n_params) {
                p->pp = (uint64_t *)fx_alloc(&b->pool, (size_t)c->n_members * p->sp->pub.n_params * 8U);
                if (!p->pp) return -1;
            }
        }
        fx_order(b, c);
    }
    b->st.fold_ns += fx_now() - t0;
    return 0;
}

/* ---- Phase 2's step ---------------------------------------------------------------------------------------------- */

/* Try the paths transaction `i` may take on `arena`. Returns the one that held, or FX_FULL. */
static inline uint32_t fx_try_paths(TrjittFissionBatch *b, size_t i, uint8_t *arena, uint64_t *out) {
    const FxTx *t = &b->tx[i];
    FxClass *c = &b->cls[t->cls];
    const uint32_t m = c->adm[t->rank], hint = t->taken;
    /* the path that held when the batch was walked is most likely the one that holds now */
    for (uint32_t o = (hint != FX_FULL) ? UINT32_MAX : 0U; o == UINT32_MAX || o < c->n_order; o++) {
        const uint32_t k = (o == UINT32_MAX) ? hint : c->order[o];
        if (!((m >> k) & 1U) || (k == hint && o != UINT32_MAX)) continue;
        FxPath *p = &c->path[k];
        if (p->noop) { p->hits++; return k; }
        if (fx_run_tape(b, &b->th[0], &p->sp->red, arena, p->pp ? p->pp + (size_t)t->rank * p->sp->pub.n_params : NULL, out)) {
            p->hits++;
            return k;
        }
        b->st.guard_misses++;
    }
    return FX_FULL;
}

/* ---- Phase 1 ----------------------------------------------------------------------------------------------------- */

/* Slice what was picked and fold it. */
static int fx_record(TrjittFissionBatch *b) {
    const uint64_t t0 = fx_now();
    size_t n = 0U;
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) n += b->fam[fi].n_pick;
    b->slices = (struct FxSliceJob *)fx_alloc(&b->pool, (n + 1U) * sizeof(*b->slices));
    if (!b->slices) return -1;
    n = 0U;
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) {
        FxFam *f = &b->fam[fi];
        for (uint32_t k = 0U; k < f->n_pick; k++) { b->slices[n].fam = fi; b->slices[n].pick = k; b->slices[n++].rec = f->n_rec + k; }
    }
    fx_run_job(b, fx_job_slice, n);
    if (fx_failed(b)) return -1;
    if (b->debug) fprintf(stderr, "fission: %zu transactions sliced in %.3f ms\n", n, (double)(fx_now() - t0) / 1e6);
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) {
        FxFam *f = &b->fam[fi];
        f->n_old = f->n_rec;
        for (uint32_t k = 0U; k < f->n_pick; k++) {
            FxRec *r = &f->rec[f->n_rec++];
            r->weight = f->like[k];
            if (r->bail) continue;
            f->n_good++;
            if (fx_enter_queries(b, f, r) != 0) return -1;
        }
        f->n_pick = 0U;
    }
    b->st.extract_ns += fx_now() - t0;
    return fx_fold_all(b);
}

/* Why no path holds for transaction `i`: the guard at which each one is given up. Transactions
 * that fail the same guards of the same paths most likely take the same path not yet recorded. */
static uint64_t fx_miss(TrjittFissionBatch *b, size_t i) {
    const FxTx *t = &b->tx[i];
    const FxClass *c = &b->cls[t->cls];
    const FxFam *f = &b->fam[c->fam];
    const uint32_t m = c->adm[t->rank];
    uint64_t raw[FX_TAPE_PARAMS], out[TRJITT_FISSION_MAX_LOADS + TRJITT_FISSION_MAX_PARAMS], h = 1ULL;
    for (uint32_t k = 0U; k < f->n_rec; k++) {
        const FxPath *p = &c->path[k];
        if (!p->usable) continue;
        h = fx_mix(h, k);
        if ((m >> k) & 1U) {
            h = fx_mix(h, fx_tape_where(&p->sp->red, b->arena, p->pp ? p->pp + (size_t)t->rank * p->sp->pub.n_params : NULL, out, b->th[0].v));
            continue;
        }
        if (m) continue;
        /* it may take none: what keeps it from this one */
        const FxRec *r = &f->rec[k];
        uint32_t q = 0U;
        while (q < r->n_pda && c->ans[r->q[q]].ok[fx_member_ans(&c->ans[r->q[q]], t->rank)]) q++;
        if (q < r->n_pda) { h = fx_mix(h, 0x10000ULL + q); continue; }
        if (!p->sp || !p->sp->has_pre) continue;
        fx_gather(c, t, p->pre, p->sp->pre.n_params, raw);
        h = fx_mix(h, 0x20000ULL + fx_tape_where(&p->sp->pre, NULL, raw, out, b->th[0].v));
    }
    return h;
}

/* Recording a path takes as long as executing some dozen transactions: is that many of the
 * family still to come (as far as its share of the batch tells) at transaction `i`? */
static int fx_worth(const TrjittFissionBatch *b, const FxFam *f, size_t i) {
    const uint64_t left = ((uint64_t)f->n_members * (uint64_t)(b->n - i) + b->n - 1U) / b->n;
    return left >= b->opt.min_members;
}

/* Every usable path is to be checked. */
static void fx_redo_all(TrjittFissionBatch *b) {
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        c->redo = 0U;
        for (uint32_t k = 0U; k < b->fam[c->fam].n_rec; k++) if (c->path[k].usable) c->redo |= 1U << k;
    }
}

/* A transaction that no path holds for has to be executed, and Phase 2 is the wrong place: it runs on one thread. But most
 * such transactions fail, and over something of their own. So execute it here, beside others, without the shared bytes that
 * paths change. If it fails and has not missed them, it fails like that at its turn, and all Phase 2 has to do is take the fee. */
#define FX_HOLES 256U
#define FX_PROBE 32U
static int fx_holes_of(const TrjittFissionBatch *b, size_t i, TrjittSimHole *hole, uint32_t *n) {
    const FxClass *c = &b->cls[b->tx[i].cls];
    uint32_t m = 0U;
    for (uint32_t a = 0U; a < b->txs[i].static_accounts_len; a++) {
        if (c->form[a].kind != FX_POS_HOT) continue;
        const FxHot *h = &b->hot[c->form[a].gid];
        const uint8_t *w = b->wmap + h->lam_off;
        /* the lamports lie before the data (`fx_find_hot`) */
        if (a == 0U) for (uint32_t k = 0U; k < 8U; k++) if (!w[k]) return 0;   /* the fee would be a change of its own */
        for (uint32_t k = 0U; k < 8U + h->data_len; k++) {
            if (!w[k]) continue;
            uint32_t e = k + 1U;
            while (e < 8U + h->data_len && w[e]) e++;
            if (m == FX_HOLES) return 0;
            hole[m++] = (TrjittSimHole){ a, k, e - k };
            k = e;
        }
    }
    *n = m;
    return 1;
}
static void fx_job_settle(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    TrjittSimHole hole[FX_HOLES];
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n) return;
        if (!th->blind_bound) {
            if (!th->blind) th->blind = trjitt_sim_worker_new(b->snap);
            else if (trjitt_sim_worker_bind_snapshot(th->blind, b->snap) != 0) { th->failed = 1U; return; }
            if (!th->blind_res) th->blind_res = (TrjittSimResult *)calloc(1U, sizeof(TrjittSimResult));
            if (!th->blind || !th->blind_res) { th->failed = 1U; return; }
            th->blind_bound = 1U;
        }
        const uint32_t i = b->work[at];
        TrjittSimResult *r = th->blind_res;
        uint32_t n = 0U;
        int saw = 1;
        if (!fx_holes_of(b, i, hole, &n)) continue;
        trjitt_sim_result_clear(r);
        if (trjitt_sim_transaction_blind(th->blind, &b->txs[i], &b->sim, hole, n, r, &saw) != 0 || saw) continue;
        /* a failure of an instruction, and none of the engine's own; or a fee that the transaction's own payer cannot pay */
        if (r->err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY || r->err.kind == TRJITT_SIM_ERR_ENGINE) continue;
        if (r->err.kind < TRJITT_SIM_IX_ERR_CUSTOM &&
            !(b->cls[b->tx[i].cls].form[0].kind == FX_POS_OWN && (r->err.kind == TRJITT_SIM_ERR_INSUFFICIENT_FUNDS_FOR_FEE || r->err.kind == TRJITT_SIM_ERR_ACCOUNT_NOT_FOUND ||
                                                                  r->err.kind == TRJITT_SIM_ERR_INVALID_ACCOUNT_FOR_FEE))) continue;
        FxFull *s = (FxFull *)fx_zalloc(&th->pool, sizeof(FxFull));
        if (!s) { th->failed = 1U; return; }
        s->err = r->err; s->units = r->units_consumed; s->fee = r->fee_lamports;
        b->tx[i].settled = s;
    }
}
static int fx_settle(TrjittFissionBatch *b) {
    if (b->opt.execute) return 0;       /* only the caller knows what its execution would have seen */
    const uint64_t t0 = fx_now();
    size_t n = 0U;
    if (fx_need_work(b, b->n + 1U) != 0) return -1;
    for (size_t i = 0U; i < b->n; i++) {
        const FxTx *t = &b->tx[i];
        const uint32_t may = b->cls[t->cls].adm[t->rank];
        if (t->refused || (b->full && b->full[i]) || (may && (b->opt.max_paths == 1U || t->taken != FX_FULL))) continue;
        b->work[n++] = (uint32_t)i;
    }
    /* Many programs read all of their accounts before they look at any of them, and then none of this helps: a few say whether it pays. */
    const size_t few = n < FX_PROBE ? 0U : FX_PROBE;
    if (few) fx_run_job(b, fx_job_settle, few);
    if (fx_failed(b)) return -1;
    size_t got = 0U;
    for (size_t q = 0U; q < few; q++) got += b->tx[b->work[q]].settled != NULL;
    if (got * b->n_threads > few) {
        memmove(b->work, b->work + few, (n - few) * sizeof(b->work[0]));
        fx_run_job(b, fx_job_settle, n - few);
        if (fx_failed(b)) return -1;
    } else n = few;
    b->st.settle_ns = fx_now() - t0;
    if (b->debug) fprintf(stderr, "fission: %zu transactions executed ahead in %.3f ms\n", n, (double)b->st.settle_ns / 1e6);
    return 0;
}

int trjitt_fission_extract(TrjittFissionBatch *b) {
    if (!b || b->extracted) return -1;
    const uint64_t t0 = fx_now();
    if (fx_group(b) != 0) return -1;
    b->st.group_ns = fx_now() - t0;
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) if (b->fam[fi].n_members >= b->opt.min_members && !b->tx[b->fam[fi].rep].alone) { b->fam[fi].pick[0] = b->fam[fi].rep; b->fam[fi].wit[0] = NULL; b->fam[fi].n_pick = 1U; }
    if (fx_record(b) != 0) return -1;

    /* Walk the batch in order on a copy of the shared bytes, checking transactions against the
     * paths a segment ahead. One that no path holds for is sliced on the bytes it saw there, and
     * the walk goes on from it. Where a family has as many records as it may, its transaction
     * is passed over as if it changed nothing: Phase 2 will execute it in full. */
    uint64_t out[TRJITT_FISSION_MAX_LOADS];
    uint32_t *again = (uint32_t *)calloc((size_t)b->n_cls + 1U, 4U);   /* per class: paths folded anew behind the walk */
    if (!again) return -1;
    size_t lo = 0U, hi = 0U;
    int rc = 0, any_again = 0;
    memcpy(b->arena, b->arena0, b->arena_len);
    if (b->opt.max_paths == 1U) { fx_redo_all(b); fx_admit(b, 0U, b->n); lo = b->n; }
    while (lo < b->n && !rc) {
        const uint64_t w0 = fx_now(), s0 = b->st.fold_ns + b->st.extract_ns;
        if (hi <= lo) { hi = (b->n - lo < FX_SEGMENT) ? b->n : lo + FX_SEGMENT; fx_redo_all(b); fx_admit(b, lo, hi); }
        size_t first = SIZE_MAX, i = lo;
        uint32_t asked = 0U, kept = 0U;
        struct { uint32_t tx, fam, pick; } miss[FX_ASK];
        for (; i < hi && asked < FX_ASK; i++) {
            const uint32_t held = fx_try_paths(b, i, b->arena, out);
            b->tx[i].taken = (uint8_t)held;
            if (held != FX_FULL) continue;
            FxFam *f = &b->fam[b->cls[b->tx[i].cls].fam];
            if (b->tx[i].passed || b->tx[i].alone || f->n_rec + f->n_pick >= b->opt.max_paths) continue;
            /* a record that was not tried for so small a class may hold for it */
            if (b->cls[b->tx[i].cls].skips) continue;
            /* nothing of this family can be recorded, or only for the one transaction (its paths hash addresses, say) */
            if ((f->n_rec >= FX_FRUITLESS && f->n_good == 0U) || f->vain >= 3U + 2U * f->served) continue;
            if (!fx_worth(b, f, i)) continue;
            const uint64_t why = fx_miss(b, i);
            uint32_t k = 0U;
            while (k < f->n_pick && f->why[k] != why) k++;
            if (k == FX_PICKS) continue;
            miss[asked].tx = (uint32_t)i; miss[asked].fam = b->cls[b->tx[i].cls].fam; miss[asked++].pick = k;
            if (k < f->n_pick) { f->like[k]++; f->other[k] = (uint32_t)i; continue; }
            if (first == SIZE_MAX) { first = i; memcpy(b->ckpt, b->arena, b->arena_len); }
            uint8_t *w = fx_witness(b, i, b->arena);
            if (!w) { rc = -1; break; }
            f->pick[k] = (uint32_t)i; f->why[k] = why; f->like[k] = 1U; f->other[k] = (uint32_t)i; f->wit[k] = w; f->n_pick++;
        }
        /* keep the picks whose like, at the rate seen here, are still to come often enough */
        for (uint32_t q = 0U; q < asked; q++) {
            const FxFam *f = &b->fam[miss[q].fam];
            if ((uint64_t)f->like[miss[q].pick] * (b->n - first) < (uint64_t)b->opt.min_members * (i - first)) b->tx[miss[q].tx].passed = 1U;
        }
        for (uint32_t q = 0U; q < asked; q++) {
            FxFam *f = &b->fam[miss[q].fam];
            if (f->pick[miss[q].pick] == miss[q].tx && b->tx[miss[q].tx].passed) f->like[miss[q].pick] = 0U;
        }
        /* are there as many still to come, over all kinds, as make up for the round? */
        uint64_t gain = 0ULL;
        for (uint32_t q = 0U; q < asked; q++) {
            const FxFam *f = &b->fam[miss[q].fam];
            if (f->pick[miss[q].pick] == miss[q].tx) gain += (uint64_t)f->like[miss[q].pick] * (b->n - first) / (i - first);
        }
        if (gain < (uint64_t)FX_ROUND * b->opt.min_members) for (uint32_t q = 0U; q < asked; q++) {
            b->tx[miss[q].tx].passed = 1U;
            b->fam[miss[q].fam].like[miss[q].pick] = 0U;
        }
        for (uint32_t q = 0U; q < asked; q++) {
            FxFam *f = &b->fam[miss[q].fam];
            uint32_t m = 0U;
            for (uint32_t k = 0U; k < f->n_pick; k++) {
                if (!f->like[k]) continue;
                f->pick[m] = f->pick[k]; f->why[m] = f->why[k]; f->wit[m] = f->wit[k]; f->like[m] = f->like[k]; f->other[m] = f->other[k];
                m++;
            }
            f->n_pick = m;
        }
        for (uint32_t q = 0U; q < asked; q++) kept |= b->fam[miss[q].fam].n_pick;
        if (b->debug) fprintf(stderr, "fission: walked %zu to %zu in %.3f ms, %u asked, first %zd%s\n", lo, i, (double)(fx_now() - w0) / 1e6, asked, (ssize_t)first, kept ? "" : ", nothing worth recording");
        if (!kept) lo = i;
        else if (!rc) {
            for (uint32_t ci = 0U; ci < b->n_cls; ci++) b->cls[ci].redo = 0U;
            if (fx_record(b) != 0) { rc = -1; break; }
            for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
                /* what was folded again has to be checked again for the transactions behind as well */
                again[ci] |= b->cls[ci].redo & (uint32_t)((1ULL << b->fam[b->cls[ci].fam].n_old) - 1ULL);
                any_again |= again[ci] != 0U;
            }
            memcpy(b->arena, b->ckpt, b->arena_len);
            lo = first;
            fx_admit(b, lo, hi);
            for (uint32_t fi = 0U; fi < b->n_fam; fi++) {
                FxFam *f = &b->fam[fi];
                for (uint32_t k = f->n_old; k < f->n_rec; k++) {
                    const FxTx *o = &b->tx[f->other[k - f->n_old]];
                    if (f->rec[k].from == f->other[k - f->n_old]) continue;
                    if ((b->cls[o->cls].adm[o->rank] >> k) & 1U) f->served++; else f->vain++;
                }
                f->n_old = f->n_rec;
            }
        }
        b->st.extract_ns += (fx_now() - w0) - (b->st.fold_ns + b->st.extract_ns - s0);
    }
    if (rc == 0 && any_again) {
        for (uint32_t ci = 0U; ci < b->n_cls; ci++) b->cls[ci].redo = again[ci];
        fx_admit(b, 0U, b->n);
    }
    free(again);
    if (rc) return -1;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) { b->cls[ci].redo = 0U; fx_order(b, &b->cls[ci]); }
    if (fx_settle(b) != 0) return -1;

    if (b->debug) for (uint32_t ci = 0U; ci < b->n_cls && ci < 8U; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) {
        const FxPath *p = &b->cls[ci].path[k];
        uint64_t may = 0ULL;
        for (uint32_t m = 0U; m < b->cls[ci].n_members; m++) may += (b->cls[ci].adm[m] >> k) & 1U;
        fprintf(stderr, "fission: class %u path %u: usable %u bail %u held %llu, %llu may take it; pre %u operations on %u words, %u parameters\n", ci, k, p->usable, p->bail,
                (unsigned long long)p->hits, (unsigned long long)may, p->sp ? p->sp->pre.n_ops : 0U, p->sp ? p->sp->pre.n_params : 0U, p->sp ? p->sp->pub.n_params : 0U);
    }
    const uint64_t f0 = fx_now();
    for (uint32_t t = 0U; t < b->n_threads; t++) {
        const uint64_t *c = b->th[t].st;
        b->st.insns += c[0]; b->st.tainted_insns += c[1]; b->st.sliced_frames += c[2]; b->st.native_frames += c[3];
        b->st.summarized_calls += c[4]; b->st.raw_nodes += c[5]; b->st.raw_guards += c[6]; b->st.n_slices += c[7];
    }
    b->n_out_words = 0U;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) { b->cls[ci].out_base = b->n_out_words; b->n_out_words += (size_t)b->cls[ci].max_loads * b->cls[ci].n_members; }
    b->out_words = (uint64_t *)fx_alloc(&b->pool, (b->n_out_words + TRJITT_FISSION_MAX_LOADS + 8U) * 8U);
    if (!b->out_words) return -1;
    uint32_t off = 0U;
    for (size_t i = 0U; i < b->n; i++) {
        const FxClass *c = &b->cls[b->tx[i].cls];
        const FxFam *f = &b->fam[c->fam];
        b->chg_off[i] = off;
        off += f->n_w;
        if (c->adm[b->tx[i].rank]) continue;
        uint32_t why = TRJITT_FISSION_BAIL_NONE;
        for (uint32_t k = 0U; k < f->n_rec && !why; k++) if (f->rec[k].bail || c->path[k].bail) why = f->rec[k].bail ? f->rec[k].bail : c->path[k].bail;
        if (b->full && b->full[i]) why = TRJITT_FISSION_BAIL_ASKED;
        else if (b->tx[i].alone) why = b->txs[i].address_table_lookups_len ? TRJITT_FISSION_BAIL_LOOKUP_TABLE : TRJITT_FISSION_BAIL_ALIAS;
        else if (f->n_rec == 0U) why = TRJITT_FISSION_BAIL_FEW;
        else if (!why) why = TRJITT_FISSION_BAIL_NOT_HERE;
        b->results[i].bail = (uint8_t)why;
        b->st.n_bail[why]++;
    }
    b->n_own_changed = off;
    uint64_t wb = 0ULL;
    for (size_t k = 0U; k < b->arena_len; k++) wb += b->wmap[k];
    b->st.written_bytes = wb;
    b->st.n_shapes = 0ULL; b->st.n_digests = 0ULL;
    for (uint32_t i = 0U; i < b->n_shapes; i++) b->st.n_shapes += (b->shapes[i]->members != 0U && b->shapes[i]->red.n_ops != 0U);
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t m = 0U; m < b->cls[ci].n_members; m++) b->st.n_digests += b->cls[ci].adm[m] ? (uint64_t)__builtin_popcount(b->cls[ci].adm[m]) : 1ULL;
    b->st.fold_ns += fx_now() - f0;
    b->extracted = 1;
    return 0;
}

/* ---- Phase 2 ----------------------------------------------------------------------------------------------------- */

/* Shared account `g` is no longer what the classes that name it were folded against: their
 * transactions are executed in full from here on. */
static void fx_block(TrjittFissionBatch *b, int32_t g) {
    b->fold_invalid = 1;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        for (uint32_t a = 0U; a < b->txs[c->rep].static_accounts_len && !c->blocked; a++) c->blocked = (c->form[a].kind == FX_POS_HOT && c->form[a].gid == g);
    }
}

/* Shared account `g` differs in a byte that no recorded path changes: what was executed without looking at
 * those that paths change may have looked at it. */
static void fx_moved(TrjittFissionBatch *b, int32_t g) {
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        for (uint32_t a = 0U; a < b->txs[c->rep].static_accounts_len && !c->moved; a++) c->moved = (c->form[a].kind == FX_POS_HOT && c->form[a].gid == g);
    }
}

/* Transaction `i` fails as it did in Phase 1, if it can still pay for that. */
static int fx_take_settled(TrjittFissionBatch *b, size_t i) {
    FxTx *t = &b->tx[i];
    const FxClass *c = &b->cls[t->cls];
    if (!t->settled || c->moved) return 0;
    if (t->settled->fee && c->form[0].kind == FX_POS_HOT) {
        uint8_t *at = b->arena + b->hot[c->form[0].gid].lam_off;
        uint64_t lam;
        memcpy(&lam, at, 8U);
        if (lam < t->settled->fee) return 0;
        lam -= t->settled->fee;
        memcpy(at, &lam, 8U);
    }
    t->full = t->settled;
    return 1;
}

/* Execute transaction `i` in full on the current shared bytes and take over what it did. */
static int fx_full(TrjittFissionBatch *b, size_t i) {
    FxTx *t = &b->tx[i];
    const TrjittSimTx *tx = &b->txs[i];
    const FxForm *form = b->cls[t->cls].form;
    FxPool *pool = &b->pool;
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    const uint32_t n_st = fx_state_of(b, i, b->arena, st);
    TrjittFissionRun *run = b->full_run;
    memset(run, 0, offsetof(TrjittFissionRun, post));
    if (b->opt.execute) {
        if (b->opt.execute(b->opt.execute_user, 0U, i, st, n_st, run) != 0) return -1;
    } else {
        TrjittSimResult *res = b->full_res;
        TrjittSimOptions o = b->sim;
        o.requested_accounts = (const uint8_t (*)[32])req;
        o.requested_accounts_len = fx_requested(tx, req);
        trjitt_sim_result_clear(res);
        if (trjitt_sim_transaction_with_state(b->full_worker, tx, &o, st, n_st, res) != 0) return -1;
        run->err = res->err; run->units_consumed = res->units_consumed; run->fee_lamports = res->fee_lamports;
        if (res->post_accounts) {
            run->n_post = res->post_account_count;
            memcpy(run->post, res->post_accounts, run->n_post * sizeof(run->post[0]));
        }
    }
    if (!t->full || t->full == t->settled) t->full = (FxFull *)fx_alloc(pool, sizeof(FxFull));
    if (!t->full) return -1;
    memset(t->full, 0, sizeof(FxFull));
    t->full->err = run->err; t->full->units = run->units_consumed; t->full->fee = run->fee_lamports; t->full->tag = run->tag;
    if (!run->n_post) return 0;                 /* turned away before anything happened to an account */
    t->full->img = fx_keep_images(b, pool, i, run->post, run->n_post);
    if (!t->full->img) return -1;
    uint32_t q = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        if (!fx_tx_writable(tx, a)) continue;
        const TrjittSimAccountPost *pa = &run->post[q++];
        if (form[a].kind != FX_POS_HOT) continue;
        FxHot *h = &b->hot[form[a].gid];
        const uint64_t lam = pa->exists ? pa->lamports : 0ULL;
        uint64_t lam_before;
        memcpy(&lam_before, b->arena + h->lam_off, 8U);
        /* an account that was not there and is not there afterwards (opened and closed inside) is unchanged */
        if (!h->detached && !pa->exists && lam_before == 0ULL && !h->executable) continue;
        const int same_meta = !h->detached && pa->exists && pa->data_len == h->data_len &&
                              memcmp(pa->owner, h->owner, 32U) == 0 && pa->executable == h->executable;
        if (same_meta) {
            uint8_t lb[8];
            int relied = 0, moved = 0;
            memcpy(lb, &lam, 8U);
            for (uint32_t k = 0U; k < 8U + h->data_len; k++) {
                const uint8_t now = (k < 8U) ? lb[k] : pa->data[k - 8U];
                if (now == b->arena[h->lam_off + k]) continue;
                moved |= !b->wmap[h->lam_off + k];
                if (!b->rmap[h->lam_off + k]) continue;
                if (!relied && b->debug) {
                    fprintf(stderr, "fission: transaction %zu executed in full changed byte %u (lamports, then data) of shared account %d (account %u of it), which folds took as constant\n", i, k, form[a].gid, a);
                }
                relied = 1;
            }
            if (relied) fx_block(b, form[a].gid);
            if (moved) fx_moved(b, form[a].gid);
            memcpy(b->arena + h->lam_off, lb, 8U);
            if (h->data_len) memcpy(b->arena + h->data_off, pa->data, h->data_len);
        } else {
            /* it no longer has the form the tapes were folded for: full execution from here on */
            uint8_t *old = h->cur_data;     /* which `pa->data` may be */
            h->cur_data = (uint8_t *)malloc(pa->exists && pa->data_len ? (size_t)pa->data_len : 1U);
            if (h->cur_data && pa->exists && pa->data_len) memcpy(h->cur_data, pa->data, (size_t)pa->data_len);
            free(old);
            if (!h->cur_data) return -1;
            if (pa->exists) memcpy(h->cur_owner, pa->owner, 32U);
            h->cur.pubkey = h->key; h->cur.owner = h->cur_owner; h->cur.lamports = lam;
            h->cur.data = h->cur_data; h->cur.data_len = pa->exists ? pa->data_len : 0ULL;
            h->cur.rent_epoch = pa->exists ? pa->rent_epoch : h->rent_epoch;
            h->cur.executable = pa->exists ? pa->executable : 0U;
            if (!h->detached) { fx_block(b, form[a].gid); fx_moved(b, form[a].gid); }
            h->detached = 1U;
        }
    }
    return 0;
}

/* A native evaluation was contradicted by the callee's own code: evaluate every call by that code. */
static int fx_reshape(TrjittFissionBatch *b) {
    b->reshape = 0; b->no_intrinsics = 1;
    for (uint32_t i = 0U; i < b->n_shapes; i++) {
        FxShape *s = b->shapes[i];
        if (!s->members) continue;
        if (fx_build_shape(b, &b->pool, s) != 0) return -1;
        s->pub.members = s->members;
    }
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) {
        FxPath *p = &b->cls[ci].path[k];
        if (!p->usable || !p->sp) continue;
        if (!p->sp->reducible) { p->usable = 0U; continue; }
        p->pp = (uint64_t *)fx_alloc(&b->pool, (size_t)b->cls[ci].n_members * p->sp->pub.n_params * 8U + 8U);
        p->pre = fx_gets(&b->pool, &b->fam[b->cls[ci].fam], p->psrc, p->sp->pre.takes, p->sp->pre.n_params);
        p->post = fx_gets(&b->pool, &b->fam[b->cls[ci].fam], p->psrc, p->sp->post.takes, p->sp->post.n_params);
        if (!p->pp || !p->pre || !p->post) return -1;
    }
    fx_redo_all(b);
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) { memset(b->cls[ci].adm, 0, (size_t)b->cls[ci].n_members * 4U); fx_order(b, &b->cls[ci]); }
    fx_admit(b, 0U, b->n);
    b->published = 0;
    return 0;
}

/* ---- having paths confirmed ---- */

/* Note that transaction `i`, which took path `k`, is to be run in full on `pre`. */
static int fx_ask(TrjittFissionBatch *b, size_t i, uint32_t k, const uint8_t *pre, size_t pre_len) {
    if (b->n_certs == b->cap_certs) {
        const size_t cap = b->cap_certs ? b->cap_certs * 2U : (b->opt.certify == TRJITT_FISSION_CERTIFY_ALL ? b->n + 1U : 64U);
        FxCert *c = (FxCert *)fx_alloc(&b->pool, cap * sizeof(FxCert));
        if (!c) return -1;
        if (b->n_certs) memcpy(c, b->certs, b->n_certs * sizeof(FxCert));
        b->certs = c; b->cap_certs = cap;
    }
    FxCert *c = &b->certs[b->n_certs++];
    c->tx = (uint32_t)i; c->path = k; c->tag = 0U; c->agrees = 0U; c->run = NULL;
    c->pre = (uint8_t *)fx_dup(&b->pool, pre, pre_len);
    c->post = fx_witness(b, i, b->arena);
    return (c->pre && c->post) ? 0 : -1;
}

static int fx_differs(const TrjittFissionBatch *b, const FxCert *c, const char *what, uint64_t path, uint64_t run) {
    if (b->debug) fprintf(stderr, "fission: transaction %u: %s: %llu on path %u, %llu when executed\n", c->tx, what, (unsigned long long)path, c->path, (unsigned long long)run);
    return 0;
}
/* Is what the path says of transaction `c->tx` what `run` says? */
static int fx_agrees(const TrjittFissionBatch *b, const FxCert *c, const TrjittFissionRun *run) {
    const size_t i = c->tx;
    const TrjittSimTx *tx = &b->txs[i];
    const FxForm *form = b->cls[b->tx[i].cls].form;
    const TrjittFissionTxResult *r = &b->results[i];
    const TrjittSimAccountUpdate *own = &b->changed[b->n_hot + b->chg_off[i]];
    const uint8_t *hot = c->post;
    uint32_t q = 0U;
    if ((r->err.kind == TRJITT_SIM_OK) != (run->err.kind == TRJITT_SIM_OK) ||
        (r->err.kind == TRJITT_SIM_IX_ERR_CUSTOM) != (run->err.kind == TRJITT_SIM_IX_ERR_CUSTOM)) return fx_differs(b, c, "outcome", r->err.kind, run->err.kind);
    if (r->err.kind == TRJITT_SIM_IX_ERR_CUSTOM && (r->err.ix_index != run->err.ix_index || r->err.custom_code != run->err.custom_code)) return fx_differs(b, c, "error code", r->err.custom_code, run->err.custom_code);
    if (r->units_consumed != run->units_consumed) return fx_differs(b, c, "compute units", r->units_consumed, run->units_consumed);
    if (r->fee_lamports != run->fee_lamports) return fx_differs(b, c, "fee", r->fee_lamports, run->fee_lamports);
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const FxHot *h = (form[a].kind == FX_POS_HOT) ? &b->hot[form[a].gid] : NULL;
        TrjittSimAccountUpdate now = { 0 };
        if (h) {
            now.owner = h->owner; now.data = hot + 8U; now.data_len = h->data_len; now.executable = h->executable;
            memcpy(&now.lamports, hot, 8U);
            hot += 8U + h->data_len;
        }
        if (!fx_tx_writable(tx, a)) continue;
        if (q >= run->n_post) return fx_differs(b, c, "accounts given", a, run->n_post);
        const TrjittSimAccountPost *pa = &run->post[q++];
        if (!h) now = *own++;
        const uint64_t lam = pa->exists ? pa->lamports : 0ULL;
        if (memcmp(pa->pubkey, tx->static_accounts[a], 32U) != 0 || lam != now.lamports) return fx_differs(b, c, h ? "lamports of a shared account" : "lamports of an own account", now.lamports, lam);
        if (!lam) continue;
        if (pa->data_len != now.data_len || memcmp(pa->owner, now.owner, 32U) != 0 || !pa->executable != !now.executable ||
            (pa->data_len && memcmp(pa->data, now.data, (size_t)pa->data_len) != 0)) return fx_differs(b, c, h ? "a shared account" : "an own account", now.data_len, pa->data_len);
    }
    return 1;
}

static void fx_job_confirm(TrjittFissionBatch *b, uint32_t tid) {
    TrjittFissionRun *run = (TrjittFissionRun *)calloc(1U, sizeof(*run));
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    if (!run) b->th[tid].failed = 1U;
    for (;;) {
        size_t end, at = fx_take(b, 1U, &end);
        if (at >= b->job_n || !run) break;
        FxCert *c = &b->certs[at];
        if (c->run) { c->tag = c->run->tag; c->agrees = (uint8_t)fx_agrees(b, c, c->run); continue; }
        const uint32_t n_st = fx_state_of_witness(b, c->tx, c->pre, st);
        memset(run, 0, offsetof(TrjittFissionRun, post));
        if (b->opt.execute(b->opt.execute_user, tid, c->tx, st, n_st, run) != 0) { b->th[tid].failed = 1U; break; }
        c->tag = run->tag;
        c->agrees = (uint8_t)fx_agrees(b, c, run);
    }
    free(run);
}

/* Ask. Returns the number of paths given up, or -1. */
static int fx_confirm(TrjittFissionBatch *b) {
    const uint64_t t0 = fx_now();
    int gone = 0;
    fx_run_job(b, fx_job_confirm, b->n_certs);
    if (fx_failed(b)) return -1;
    for (size_t q = 0U; q < b->n_certs; q++) {
        const FxCert *c = &b->certs[q];
        const uint32_t fi = b->cls[b->tx[c->tx].cls].fam;
        FxRec *r = &b->fam[fi].rec[c->path];
        b->results[c->tx].tag = c->tag;
        if (c->agrees) { if (!r->bail) { r->sound = 1U; r->tag = c->tag; } continue; }
        b->st.n_contradicted++;
        if (b->debug) fprintf(stderr, "fission: the outcome of transaction %u on path %u of family %u was not confirmed\n", c->tx, c->path, fi);
        if (r->bail) continue;
        r->bail = TRJITT_FISSION_BAIL_CONTRADICTED; r->sound = 0U;
        gone++;
        for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
            FxClass *k = &b->cls[ci];
            if (k->fam != fi) continue;
            k->path[c->path].usable = 0U;
            for (uint32_t m = 0U; m < k->n_members; m++) k->adm[m] &= ~(1U << c->path);
        }
    }
    b->st.n_certified += b->n_certs;
    if (!gone && b->opt.certify == TRJITT_FISSION_CERTIFY_PATHS) {
        /* paths confirmed in an earlier round count too */
        for (size_t i = 0U; i < b->n; i++) if (b->tx[i].taken != FX_FULL) b->results[i].tag = b->fam[b->cls[b->tx[i].cls].fam].rec[b->tx[i].taken].tag;
    }
    b->st.certify_ns += fx_now() - t0;
    return gone;
}

int trjitt_fission_set_full(TrjittFissionBatch *b, const uint8_t *full) {
    if (!b || b->extracted) return -1;
    b->full = full;
    return 0;
}

int trjitt_fission_reduce(TrjittFissionBatch *b) {
    if (!b || !b->extracted) return -1;
    if (b->reshape && fx_reshape(b) != 0) return -1;
    const uint64_t t0 = fx_now();
    memcpy(b->arena, b->arena0, b->arena_len);
    for (uint32_t g = 0U; g < b->n_hot; g++) { b->hot[g].detached = 0U; }
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) b->cls[ci].path[k].evals = 0ULL;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) b->cls[ci].blocked = b->cls[ci].moved = 0U;
    b->fold_invalid = 0; b->published_outs = 0;
    b->st.n_path0 = b->st.n_alt = b->st.n_noop = b->st.n_settled = b->st.n_fallback = 0ULL;
    b->st.guard_misses = b->st.ops_evaluated = b->st.calls_replayed = b->st.calls_native = 0ULL;
    b->st.fallback_ns = 0ULL;
    uint64_t missed = 0ULL;
    uint8_t *before = b->opt.certify ? (uint8_t *)fx_alloc(&b->pool, b->arena_len + 8U * TRJITT_SIM_MAX_TX_ACCOUNTS) : NULL;
    if (b->opt.certify && !before) return -1;
    b->n_certs = 0U;
    for (uint32_t fi = 0U; fi < b->n_fam; fi++) for (uint32_t k = 0U; k < b->fam[fi].n_rec; k++) b->fam[fi].rec[k].asked = 0U;
    for (size_t i = 0U; i < b->n; i++) {
        FxTx *t = &b->tx[i];
        FxClass *c = &b->cls[t->cls];
        uint32_t k = FX_FULL;
        if (t->settled && fx_take_settled(b, i)) { t->taken = FX_FULL; b->st.n_settled++; continue; }
        if (!c->blocked && !t->force_full) {
            FxRec *rec = b->fam[c->fam].rec;
            size_t kept = 0U;
            if (b->opt.certify && (b->opt.certify == TRJITT_FISSION_CERTIFY_ALL || b->save_all || t->taken == FX_FULL || !(rec[t->taken].sound | rec[t->taken].asked))) {
                kept = fx_witness_into(b, i, b->arena, before);
                if (!kept) kept = 8U;       /* it names no shared account */
            }
            k = fx_try_paths(b, i, b->arena, b->out_words + c->out_base + (size_t)t->rank * c->max_loads);
            t->taken = (uint8_t)k;
            if (k != FX_FULL && b->opt.certify && (b->opt.certify == TRJITT_FISSION_CERTIFY_ALL || !(rec[k].sound | rec[k].asked))) {
                /* it took another path than in the walk, and what it met is gone: start over, keeping it this time */
                if (!kept) { b->save_all = 1; return trjitt_fission_reduce(b); }
                rec[k].asked = 1U;
                if (fx_ask(b, i, k, before, kept) != 0) return -1;
            }
            if (k != FX_FULL) {
                c->path[k].evals++;
                if (c->path[k].noop) b->st.n_noop++;
                else if (b->st.guard_misses == missed) b->st.n_path0++;
                else b->st.n_alt++;
                missed = b->st.guard_misses;
                continue;
            }
            missed = b->st.guard_misses;
            if (b->debug) fprintf(stderr, "fission: transaction %zu has no path that holds (family of %u with %u records; it may take %#x)\n", i, b->fam[c->fam].n_members, b->fam[c->fam].n_rec, c->adm[t->rank]);
        }
        t->taken = FX_FULL;
        if (t->refused) {
            static FxFull twice = { .err = { .kind = TRJITT_SIM_ERR_ACCOUNT_LOADED_TWICE } };
            t->full = &twice;
            b->st.n_settled++;
            continue;
        }
        const uint64_t f0 = fx_now();
        if (fx_full(b, i) != 0) return -1;
        b->st.fallback_ns += fx_now() - f0;
        b->st.n_fallback++;
    }
    b->st.reduce_ns = fx_now() - t0;
    b->st.fold_invalidated = (uint64_t)b->fold_invalid;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) {
        const FxPath *p = &b->cls[ci].path[k];
        if (!p->evals || !p->sp) continue;
        uint64_t nd = 0ULL, nr = 0ULL;
        for (uint32_t o = 0U; o < p->sp->red.n_ops; o++) { nd += p->sp->red.ops[o].op == TRJITT_FX_UDIVMOD128; nr += p->sp->red.ops[o].op == TRJITT_FX_CALLF; }
        b->st.ops_evaluated += p->evals * p->sp->red.n_ops; b->st.calls_native += p->evals * nd; b->st.calls_replayed += p->evals * nr;
    }
    b->reduced = 1;
    return 0;
}

/* ---- Phase 3 ----------------------------------------------------------------------------------------------------- */

/* The final state of transaction `i`'s own accounts, from an image of another member and `pout`. */
static int fx_write_images(const TrjittFissionBatch *b, FxThread *th, size_t i, const FxFam *f, const FxRec *r, const FxPath *p,
                           const uint64_t *pout, TrjittSimAccountUpdate *u) {
    const FxTx *t = &b->tx[i];
    uint8_t *at[TRJITT_SIM_MAX_TX_ACCOUNTS];
    size_t need = 0U;
    for (uint32_t w = 0U; w < f->n_w; w++) if (r->img[w].touched) need += (size_t)((r->img[w].data_len + 15ULL) & ~15ULL);
    uint8_t *room = need ? (uint8_t *)fx_alloc(&th->pool, need) : NULL;
    if (need && !room) return -1;
    for (uint32_t w = 0U; w < f->n_w; w++) {
        const FxImg *m = &r->img[w];
        const uint32_t a = m->acct;
        const uint8_t *was = t->rec + f->lay.data[f->own[a]];
        uint64_t lam;
        memcpy(&lam, t->rec + fx_rec_lam(f->own[a]), 8U);
        TrjittSimAccountUpdate *o = &u[w];
        o->pubkey = b->txs[i].static_accounts[a];
        at[w] = NULL;
        if (!m->touched) {
            /* as it was, but for the fee. (Where the payers' balances differ, a patch says the same.) */
            const FxForm *form = &f->form[a];
            o->owner = form->owner; o->data = was; o->data_len = form->data_len;
            o->lamports = lam - (a == 0U ? r->fee : 0ULL); o->rent_epoch = form->rent_epoch; o->executable = form->executable;
            continue;
        }
        o->owner = m->owner; o->rent_epoch = m->rent_epoch; o->executable = m->executable;
        o->lamports = m->exists ? (m->lam_ident ? lam : m->lamports) : 0ULL;
        o->data_len = m->exists ? m->data_len : 0ULL; o->data = NULL;
        if (!m->exists) continue;
        uint8_t *d = room;
        room += (m->data_len + 15ULL) & ~15ULL;
        if (m->data_len) memcpy(d, m->data, (size_t)m->data_len);
        for (uint32_t k = m->id_lo; k < m->id_hi; k++) memcpy(d + r->ident[k].off, was + r->ident[k].off, r->ident[k].len);
        o->data = d;
        at[w] = d;
    }
    for (uint32_t j = 0U; j < p->n_patch; j++) {
        const FxPatch *h = &p->patch[j];
        const FxImg *m = &r->img[h->img];
        if (h->off >= FX_LOAD_LAMPORTS) { if (m->exists || !m->touched) u[h->img].lamports = pout[j]; }
        else if (at[h->img] && (uint64_t)h->off + h->width <= m->data_len) memcpy(at[h->img] + h->off, &pout[j], h->width);
    }
    for (uint32_t w = 0U; w < f->n_w; w++) if (u[w].lamports == 0ULL) u[w].data_len = 0ULL;
    return 0;
}

/* Have the caller execute the transactions that stand for a path, and keep what it says until the
 * images to compare it with are there. */
static void fx_ask_caller(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (;;) {
        const size_t at = __atomic_fetch_add(&b->next_cert, 1U, __ATOMIC_RELAXED);
        if (at >= b->n_certs) return;
        FxCert *c = &b->certs[at];
        c->run = (TrjittFissionRun *)fx_zalloc(&th->pool, sizeof(TrjittFissionRun));
        if (!c->run || b->opt.execute(b->opt.execute_user, tid, c->tx, st, fx_state_of_witness(b, c->tx, c->pre, st), c->run) != 0) { th->failed = 1U; return; }
        for (uint32_t q = 0U; q < c->run->n_post; q++) {
            TrjittSimAccountPost *p = &c->run->post[q];
            if (!p->exists || !p->data_len) continue;
            p->data = (uint8_t *)fx_dup(&th->pool, p->data, (size_t)p->data_len);
            if (!p->data) { th->failed = 1U; return; }
        }
    }
}

static void fx_job_post(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    uint64_t raw[FX_TAPE_PARAMS];
    uint64_t pout[FX_TAPE_PATCH + FX_TAPE_CALLS + 2U];
    if (b->opt.certify == TRJITT_FISSION_CERTIFY_PATHS) fx_ask_caller(b, tid);
    for (;;) {
        size_t end, at = fx_take(b, 64U, &end);
        if (at >= b->job_n) return;
        for (size_t i = at; i < end; i++) {
            FxTx *t = &b->tx[i];
            TrjittFissionTxResult *r = &b->results[i];
            const FxClass *c = &b->cls[t->cls];
            const FxFam *f = &b->fam[c->fam];
            TrjittSimAccountUpdate *u = &b->changed[b->n_hot + b->chg_off[i]];
            const uint8_t bail = r->bail;
            memset(r, 0, sizeof(*r));
            r->bail = bail;
            if (t->taken == FX_FULL) {
                r->err = t->full->err; r->units_consumed = t->full->units; r->fee_lamports = t->full->fee; r->tag = t->full->tag;
                r->how = TRJITT_FISSION_HOW_FALLBACK;
                for (uint32_t w = 0U; w < f->n_w; w++) {
                    const uint32_t a = f->wpos[w];
                    u[w].pubkey = b->txs[i].static_accounts[a];
                    if (t->full->img) {
                        const FxImg *m = &t->full->img[w];
                        u[w].owner = m->owner; u[w].lamports = m->exists ? m->lamports : 0ULL; u[w].data = m->data;
                        u[w].data_len = m->exists ? m->data_len : 0ULL; u[w].rent_epoch = m->rent_epoch; u[w].executable = m->executable;
                    } else {
                        TrjittSimAccountRef was;
                        const uint8_t *key = u[w].pubkey;
                        trjitt_sim_snapshot_find_accounts(b->snap, &key, 1U, &was);
                        u[w].owner = f->form[a].owner; u[w].lamports = was.lamports - (a == 0U ? t->full->fee : 0ULL); u[w].data = was.data;
                        u[w].data_len = u[w].lamports ? was.data_len : 0ULL; u[w].rent_epoch = was.rent_epoch; u[w].executable = was.executable;
                    }
                }
                continue;
            }
            const uint32_t k = t->taken;
            const FxPath *p = &c->path[k];
            const FxRec *rec = &f->rec[k];
            FxShape *s = p->sp;
            r->err = rec->err; r->fee_lamports = rec->fee;
            r->how = TRJITT_FISSION_HOW_PATH; r->path = (uint8_t)k;
            /* what ran longer than when recorded must fit in what the transaction had left */
            uint64_t longer = (uint64_t)p->extra_pos;
            int64_t delta = p->extra;
            if (s && s->has_post) {
                fx_gather(c, t, p->post, s->post.n_params, raw);
                if (!fx_run_tape(b, th, &s->post, b->out_words + c->out_base + (size_t)t->rank * c->max_loads, raw, pout)) {
                    if (!__atomic_load_n(&b->refuted, __ATOMIC_RELAXED)) t->force_full = 1U;
                    __atomic_store_n(&b->redo, 1, __ATOMIC_RELAXED);
                    continue;
                }
                for (uint32_t q = 0U; q < s->n_calls; q++) {
                    const uint64_t steps = pout[s->n_patch + q];
                    delta += ((int64_t)steps - (int64_t)p->rec[q]) * (int64_t)p->times[q];
                    if (steps > p->rec[q]) longer += (steps - p->rec[q]) * p->times[q];
                }
                if (s->has_skip) {
                    /* every instruction a choice-branch skipped when recorded and does not skip now is one more executed */
                    const uint64_t now = pout[s->n_patch + s->n_calls];
                    delta += (int64_t)rec->raw.skip_rec - (int64_t)now;
                    if (rec->raw.skip_rec > now) longer += rec->raw.skip_rec - now;
                }
            }
            for (uint32_t q = 0U; q < rec->n_pda; q++) {
                if (!rec->q_uses[q]) continue;
                /* a search that stops at a lower bump has tried more of them */
                const FxAns *an = &c->ans[rec->q[q]];
                const int64_t d = ((int64_t)rec->q_bump[q] - (int64_t)an->bump[fx_member_ans(an, t->rank)]) * (int64_t)FX_PDA_STEP * (int64_t)rec->q_uses[q];
                delta += d;
                if (d > 0) longer += (uint64_t)d;
            }
            if (longer > fx_room_of(b, i, f, rec)) {
                t->force_full = 1U;
                __atomic_store_n(&b->redo, 1, __ATOMIC_RELAXED);
                continue;
            }
            r->units_consumed = (uint64_t)((int64_t)rec->units + delta);
            if (f->n_w && fx_write_images(b, th, i, f, rec, p, pout, u) != 0) { th->failed = 1U; return; }
        }
    }
}

int trjitt_fission_post(TrjittFissionBatch *b) {
    if (!b || !b->reduced) return -1;
    const uint64_t t0 = fx_now();
    b->redo = 0;
    b->next_cert = 0U;
    if (!b->changed) {
        b->changed = (TrjittSimAccountUpdate *)fx_alloc(&b->pool, (b->n_hot + b->n_own_changed + 1U) * sizeof(TrjittSimAccountUpdate));
        if (!b->changed) return -1;
    }
    const uint64_t refuted = b->refuted;
    fx_run_job(b, fx_job_post, b->n);
    if (fx_failed(b)) return -1;
    b->st.claims_refuted = b->refuted;
    b->st.native_mismatches = 0ULL;
    for (uint32_t t = 0U; t < b->n_threads; t++) b->st.native_mismatches += b->th[t].mismatches;
    b->st.code_bytes = fx_code_bytes(b->code);
    if (b->refuted != refuted) { b->reshape = 1; b->redo = 1; }
    if (!b->redo && b->opt.certify) {
        const int gone = fx_confirm(b);
        if (gone < 0) return -1;
        b->redo = gone > 0;
    }
    if (b->redo) { b->reduced = 0; b->st.post_ns = fx_now() - t0; return 1; }
    for (uint32_t g = 0U; g < b->n_hot; g++) {
        const FxHot *h = &b->hot[g];
        TrjittSimAccountUpdate *u = &b->changed[g];
        if (h->detached) { *u = h->cur; continue; }
        u->pubkey = h->key; u->owner = h->owner;
        memcpy(&u->lamports, b->arena + h->lam_off, 8U);
        u->data = b->arena + h->data_off; u->data_len = h->data_len;
        u->rent_epoch = h->rent_epoch; u->executable = h->executable;
    }
    b->n_changed = b->n_hot + b->n_own_changed;
    b->st.post_ns = fx_now() - t0;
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

/* What each thread keeps, made by the thread that uses it. */
static void fx_job_setup(TrjittFissionBatch *b, uint32_t tid) {
    FxThread *th = &b->th[tid];
    if (!b->slicers[tid]) {
        if (b->opt.cpus && b->opt.n_cpus) fx_pin(b->opt.cpus[tid % b->opt.n_cpus]);
        th->v = (uint64_t *)malloc(((size_t)FX_TAPE_PARAMS + FX_TAPE_OPS * 2U + 64U) * 8U);
        b->slicers[tid] = fx_slicer_new(b->snap);
        if (!th->v || !b->slicers[tid]) { th->failed = 1U; return; }
    } else if (fx_slicer_bind(b->slicers[tid], b->snap) != 0) { th->failed = 1U; return; }
    fx_slicer_set_division(b->slicers[tid], b->opt.native_division != 0U);
    fx_slicer_set_summarize(b->slicers[tid], b->opt.summarize_guards);
    fx_slicer_set_rent(b->slicers[tid], b->opt.keep_rent_exempt != 0U);
    if (th->primed || b->n == 0U) return;
    /* a new slicer touches some megabytes for the first time in its first run: have that happen here,
     * on a transaction of each of the first two lengths, with every address symbolic */
    th->primed = 1U;
    FxSymAcct sym[TRJITT_SIM_MAX_TX_ACCOUNTS];
    memset(sym, 0, sizeof(sym));
    for (uint32_t a = 0U; a < TRJITT_SIM_MAX_TX_ACCOUNTS; a++) sym[a].key = 1U;
    const FxSym all = { NULL, sym };
    size_t second = 0U;
    while (second < b->n && second < 256U && b->txs[second].static_accounts_len == b->txs[0].static_accounts_len) second++;
    for (int k = 0; k < 2; k++) {
        const size_t i = k ? second : 0U;
        FxRawPath rp;
        uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
        if (i < b->n && i < 256U) (void)fx_slice_tx(b->slicers[tid], &b->txs[i], &b->sim, NULL, 0U, (const uint8_t (*)[32])req, fx_requested(&b->txs[i], req), &all, &rp);
    }
}

static void fx_drop_resolved(TrjittFissionBatch *b) {
    for (size_t i = 0U; i < b->n_own_tx; i++) trjitt_sim_tx_resolve_free(&b->resolved[b->own_tx[i]]);
    free(b->resolved); free(b->own_tx);
    b->resolved = NULL; b->own_tx = NULL; b->n_own_tx = 0U;
}

/* Take up a batch. */
static int fx_bind(TrjittFissionBatch *b, const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n) {
    if (!snap || (!txs && n) || n >= TRJITT_FISSION_NONE) return -1;
    for (size_t i = 0U; i < n; i++) if (txs[i].static_accounts_len == 0U || txs[i].static_accounts_len > TRJITT_SIM_MAX_TX_ACCOUNTS || !txs[i].static_accounts) return -1;
    fx_drop_resolved(b);
    for (size_t i = 0U; i < n; i++) {
        if (!txs[i].address_table_lookups_len) continue;
        if (!b->resolved) {
            b->resolved = (TrjittSimTx *)malloc(n * sizeof(TrjittSimTx));
            b->own_tx = (uint32_t *)malloc(n * 4U);
            if (!b->resolved || !b->own_tx) return -1;
            memcpy(b->resolved, txs, n * sizeof(TrjittSimTx));
        }
        /* one whose tables cannot be read stays as it is: executing it gives the error */
        TrjittSimTx r;
        if (trjitt_sim_tx_resolve(snap, &txs[i], &r, NULL, NULL) == 0) { b->resolved[i] = r; b->own_tx[b->n_own_tx++] = (uint32_t)i; }
    }
    b->snap = snap; b->txs = b->resolved ? b->resolved : txs; b->n = n;
    b->tx = (FxTx *)fx_zalloc(&b->pool, (n + 1U) * sizeof(FxTx));
    b->umask = (__uint128_t *)fx_alloc(&b->pool, (n + 1U) * sizeof(__uint128_t));
    b->tmpl_of = (uint32_t *)fx_alloc(&b->pool, (n + 1U) * 4U);
    b->chg_off = (uint32_t *)fx_alloc(&b->pool, (n + 1U) * 4U);
    b->results = (TrjittFissionTxResult *)fx_zalloc(&b->pool, (n + 1U) * sizeof(TrjittFissionTxResult));
    if (!b->tx || !b->umask || !b->tmpl_of || !b->chg_off || !b->results) return -1;
    if (!b->opt.execute) {
        if (!b->full_worker) b->full_worker = trjitt_sim_worker_new(snap);
        else if (trjitt_sim_worker_bind_snapshot(b->full_worker, snap) != 0) return -1;
        if (!b->full_worker) return -1;
    }
    fx_run_job(b, fx_job_setup, b->n_threads);
    if (fx_failed(b)) return -1;
    b->st.n_tx = n;
    return 0;
}

TrjittFissionBatch *trjitt_fission_new(const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n,
                                       const TrjittFissionOptions *opts) {
    TrjittFissionBatch *b = (TrjittFissionBatch *)calloc(1U, sizeof(*b));
    if (!b) return NULL;
    if (opts) b->opt = *opts;
    if (b->opt.threads == 0U) b->opt.threads = 1U;
    if (b->opt.threads > 255U) b->opt.threads = 255U;
    if (b->opt.max_paths == 0U) b->opt.max_paths = 2U;
    if (b->opt.max_paths > FX_MAX_PATHS) b->opt.max_paths = FX_MAX_PATHS;
    if (b->opt.min_members == 0U) b->opt.min_members = 8U;
    if (!b->opt.execute) b->opt.certify = TRJITT_FISSION_CERTIFY_NONE;
    b->debug = getenv("TRJITT_FISSION_DEBUG") != NULL;
    b->sim = b->opt.sim;
    b->sim.collect_logs = 0U; b->sim.collect_inner_ixs = 0U; b->sim.collect_return_data = 0U;
    b->sim.requested_accounts = NULL; b->sim.requested_accounts_len = 0U;
    pthread_mutex_init(&b->mu, NULL); pthread_mutex_init(&b->shape_mu, NULL);
    pthread_cond_init(&b->cv_go, NULL); pthread_cond_init(&b->cv_done, NULL);
    b->slicers = (FxSlicer **)calloc(b->opt.threads, sizeof(FxSlicer *));
    b->threads = (pthread_t *)calloc(b->opt.threads, sizeof(pthread_t));
    b->th = (FxThread *)calloc(b->opt.threads, sizeof(FxThread));
    b->full_res = (TrjittSimResult *)calloc(1U, sizeof(TrjittSimResult));
    b->full_run = (TrjittFissionRun *)calloc(1U, sizeof(TrjittFissionRun));
    if (b->opt.native != 1U) b->code = fx_code_new();
    b->no_exact = fx_own_code();
    if (!b->slicers || !b->threads || !b->th || !b->full_res || !b->full_run) { trjitt_fission_free(b); return NULL; }
    b->n_threads = b->opt.external_threads ? b->opt.threads : 1U;
    for (uint32_t t = 1U; t < b->opt.threads && !b->opt.external_threads; t++) {
        FxThreadArg *ta = (FxThreadArg *)malloc(sizeof(FxThreadArg));
        if (!ta) { trjitt_fission_free(b); return NULL; }
        ta->b = b; ta->tid = t;
        if (pthread_create(&b->threads[t], NULL, fx_thread_main, ta) != 0) { free(ta); trjitt_fission_free(b); return NULL; }
        b->n_threads = t + 1U;
    }
    if (b->opt.external_threads) {
        if (snap || txs || n) { trjitt_fission_free(b); return NULL; }
        b->quit = 1U;
        return b;
    }
    if (fx_bind(b, snap, txs, n) != 0) { trjitt_fission_free(b); return NULL; }
    return b;
}

/* Forget the batch at hand; its memory stays in the pools. */
static void fx_unbind(TrjittFissionBatch *b) {
    for (uint32_t g = 0U; b->hot && g < b->n_hot; g++) free(b->hot[g].cur_data);
    fx_pool_reset(&b->pool);
    for (uint32_t t = 0U; t < b->n_threads; t++) {
        FxThread *th = &b->th[t];
        fx_pool_reset(&th->pool);
        th->blind_bound = 0U; th->n_tmpl = 0U; th->n_became = 0U; th->n_proto = 0U; th->own_refs = 0ULL; th->mismatches = 0ULL; th->wgrow = 0U; th->failed = 0U;
        if (th->proto) memset(th->proto, 0, (size_t)th->proto_cap * sizeof(FxProto));
        if (th->diff) memset(th->diff, 0, (size_t)th->cap_diff * sizeof(uint8_t *));
        memset(th->st, 0, sizeof(th->st));
    }
    fx_code_reset(b->code);
    memset(b, 0, offsetof(TrjittFissionBatch, opt));
}

int trjitt_fission_rebind(TrjittFissionBatch *b, const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n) {
    if (!b) return -1;
    fx_unbind(b);
    return fx_bind(b, snap, txs, n);
}

void trjitt_fission_free(TrjittFissionBatch *b) {
    if (!b) return;
    if (b->threads && !b->opt.external_threads) {
        fx_quit(b);
        for (uint32_t t = 1U; t < b->n_threads; t++) pthread_join(b->threads[t], NULL);
    }
    if (b->th) {
        fx_unbind(b);
        for (uint32_t t = 0U; t < b->opt.threads; t++) {
            FxThread *th = &b->th[t];
            fx_pool_free(&th->pool);
            fx_pda_solver_free(th->pda);
            if (th->blind) trjitt_sim_worker_free(th->blind);
            if (th->blind_res) { trjitt_sim_result_clear(th->blind_res); free(th->blind_res); }
            free(th->v); free(th->tmpl); free(th->became); free(th->proto); free(th->diff);
        }
    }
    if (b->slicers) for (uint32_t t = 0U; t < b->opt.threads; t++) fx_slicer_free(b->slicers[t]);
    fx_pool_free(&b->pool);
    fx_drop_resolved(b);
    if (b->full_worker) trjitt_sim_worker_free(b->full_worker);
    if (b->full_res) { trjitt_sim_result_clear(b->full_res); free(b->full_res); }
    free(b->full_run);
    fx_code_free(b->code);
    free(b->slicers); free(b->threads); free(b->th);
    pthread_mutex_destroy(&b->mu); pthread_mutex_destroy(&b->shape_mu);
    pthread_cond_destroy(&b->cv_go); pthread_cond_destroy(&b->cv_done);
    free(b);
}

uint64_t trjitt_fission_abi(void) {
    static const size_t SIZE[] = { sizeof(TrjittSimClock), sizeof(TrjittSimRent), sizeof(TrjittSimEpochSchedule), sizeof(TrjittSimAccountUpdate), sizeof(TrjittSimCompiledIx),
                                   sizeof(TrjittSimTx), sizeof(TrjittFissionOptions), sizeof(TrjittFissionRun), sizeof(TrjittFissionTxResult), sizeof(TrjittFissionStats) };
    uint64_t h = TRJITT_FISSION_ABI_VERSION;
    for (size_t k = 0U; k < sizeof(SIZE) / sizeof(SIZE[0]); k++) h = TRJITT_FISSION_ABI_STEP(h, SIZE[k]);
    return h;
}

const TrjittFissionTxResult *trjitt_fission_results(const TrjittFissionBatch *b) { return b ? b->results : NULL; }
void trjitt_fission_stats(const TrjittFissionBatch *b, TrjittFissionStats *out) { if (b && out) *out = b->st; }
size_t trjitt_fission_changed_accounts(const TrjittFissionBatch *b, const TrjittSimAccountUpdate **out) {
    if (!b || !out) return 0U;
    *out = b->changed;
    return b->n_changed;
}

/* ---- the reduce problem for another reducer ---------------------------------------------------------------------------- */

/* The engine keeps parameters per path and says which paths a transaction may take in a bit set.
 * Lay the same out as digests: transaction `i`'s first path is digest `i`, the others follow all
 * of those and are chained. */
static int fx_publish(TrjittFissionBatch *b) {
    if (b->published) return 0;
    if (!b->extracted) return -1;
    size_t np = 0U, nd = b->n;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) {
        FxClass *c = &b->cls[ci];
        for (uint32_t o = 0U; o < c->n_order; o++) {
            FxPath *p = &c->path[c->order[o]];
            p->param_base = np;
            if (!p->noop) np += (size_t)c->n_members * p->sp->pub.n_params;
        }
        for (uint32_t m = 0U; m < c->n_members; m++) if (c->adm[m]) nd += (size_t)__builtin_popcount(c->adm[m]) - 1U;
    }
    b->digests = (TrjittPoolDigest *)fx_zalloc(&b->pool, (nd + 1U) * sizeof(TrjittPoolDigest));
    b->digest_tx = (uint32_t *)fx_zalloc(&b->pool, (nd + 1U) * 4U);
    b->digest_path = (uint8_t *)fx_zalloc(&b->pool, nd + 1U);
    b->outs = (TrjittFissionOut *)fx_zalloc(&b->pool, (b->n + 1U) * sizeof(TrjittFissionOut));
    b->params = (uint64_t *)fx_zalloc(&b->pool, (np + 1U) * 8U);
    if (!b->digests || !b->digest_tx || !b->digest_path || !b->outs || !b->params) return -1;
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t o = 0U; o < b->cls[ci].n_order; o++) {
        const FxPath *p = &b->cls[ci].path[b->cls[ci].order[o]];
        if (!p->noop && p->pp) memcpy(b->params + p->param_base, p->pp, (size_t)b->cls[ci].n_members * p->sp->pub.n_params * 8U);
    }
    size_t extra = b->n;
    for (size_t i = 0U; i < b->n; i++) {
        const FxTx *t = &b->tx[i];
        const FxClass *c = &b->cls[t->cls];
        TrjittPoolDigest *prev = NULL;
        for (uint32_t o = 0U; o < c->n_order; o++) {
            const uint32_t k = c->order[o];
            if (!((c->adm[t->rank] >> k) & 1U)) continue;
            const FxPath *p = &c->path[k];
            const size_t di = prev ? extra++ : i;
            TrjittPoolDigest *d = &b->digests[di];
            d->next = TRJITT_FISSION_NONE;
            d->shape = p->noop ? TRJITT_FISSION_NOOP : p->sp->index;
            if (!p->noop) { d->n_params = p->sp->pub.n_params; d->param_off = (uint32_t)(p->param_base + (size_t)t->rank * d->n_params); }
            b->digest_tx[di] = (uint32_t)i; b->digest_path[di] = (uint8_t)k;
            if (prev) prev->next = (uint32_t)di;
            prev = d;
        }
        if (!prev) {
            b->digests[i].shape = TRJITT_FISSION_FALLBACK; b->digests[i].next = TRJITT_FISSION_NONE;
            b->digest_tx[i] = (uint32_t)i; b->digest_path[i] = FX_FULL;
        }
        b->outs[i].out_off = (uint32_t)(c->out_base + (size_t)t->rank * c->max_loads);
    }
    b->n_digests = extra; b->n_params = np;
    b->published = 1; b->published_outs = 0;
    return 0;
}
static TrjittFissionBatch *fx_published(const TrjittFissionBatch *b) {
    TrjittFissionBatch *w = (TrjittFissionBatch *)(uintptr_t)b;
    return (w && fx_publish(w) == 0) ? w : NULL;
}

const TrjittPoolDigest *trjitt_fission_digests(const TrjittFissionBatch *b, size_t *count) {
    const TrjittFissionBatch *w = fx_published(b);
    if (count) *count = w ? w->n_digests : 0U;
    return w ? w->digests : NULL;
}
uint32_t trjitt_fission_shape_count(const TrjittFissionBatch *b) { return b ? b->n_shapes : 0U; }
const TrjittFissionShape *trjitt_fission_shape(const TrjittFissionBatch *b, uint32_t i) {
    return (b && i < b->n_shapes) ? &b->shapes[i]->pub : NULL;
}
const uint8_t *trjitt_fission_arena(const TrjittFissionBatch *b, size_t *len) {
    if (len) *len = b ? b->arena_len : 0U;
    return b ? (b->reduced ? b->arena : b->arena0) : NULL;
}
const TrjittFissionOut *trjitt_fission_outs(const TrjittFissionBatch *b) {
    TrjittFissionBatch *w = fx_published(b);
    if (!w) return NULL;
    if (w->reduced && !w->published_outs) {
        for (size_t i = 0U; i < w->n; i++) {
            uint32_t d = (uint32_t)i;
            if (w->tx[i].taken == FX_FULL) d = TRJITT_FISSION_FALLBACK;
            else while (d != TRJITT_FISSION_NONE && w->digest_path[d] != w->tx[i].taken) d = w->digests[d].next;
            w->outs[i].taken = d;
        }
        w->published_outs = 1;
    }
    return w->outs;
}
const uint64_t *trjitt_fission_params(const TrjittFissionBatch *b, size_t *count) {
    const TrjittFissionBatch *w = fx_published(b);
    if (count) *count = w ? w->n_params : 0U;
    return w ? w->params : NULL;
}
const uint64_t *trjitt_fission_out_words(const TrjittFissionBatch *b, size_t *count) {
    if (count) *count = b ? b->n_out_words : 0U;
    return b ? b->out_words : NULL;
}

int trjitt_fission_reduce_external(TrjittFissionBatch *b, const uint8_t *arena, size_t arena_len,
                                   const uint32_t *taken, const uint64_t *out_words) {
    if (!b || !b->extracted || !arena || !taken || !out_words || arena_len != b->arena_len || fx_publish(b) != 0) return -1;
    for (size_t i = 0U; i < b->n; i++) {
        const uint32_t d = taken[i];
        if (d >= b->n_digests || b->digest_tx[d] != (uint32_t)i || b->digests[d].shape == TRJITT_FISSION_FALLBACK) return -1;
    }
    memcpy(b->arena, arena, arena_len);
    for (size_t i = 0U; i < b->n; i++) b->tx[i].taken = b->digest_path[taken[i]];
    if (out_words != b->out_words) memcpy(b->out_words, out_words, b->n_out_words * 8U);
    b->fold_invalid = 0; b->published_outs = 0;
    b->reduced = 1;
    return 0;
}

int trjitt_fission_eval(const TrjittFissionBatch *b, const TrjittPoolDigest *d, uint8_t *arena, uint64_t *out) {
    TrjittFissionBatch *w = fx_published(b);
    if (!w || !d || !arena || !out) return 0;
    if (d->shape == TRJITT_FISSION_NOOP) return 1;
    if (d->shape >= b->n_shapes || !b->shapes[d->shape]->reducible) return 0;
    return fx_run_tape(w, &w->th[0], &w->shapes[d->shape]->red, arena, w->params + d->param_off, out);
}

static void fx_dump_tape(FILE *f, const char *name, const FxTapeX *x) {
    static const char *const N[TRJITT_FX_OP_COUNT] = {
        "nop", "const", "load", "add", "sub", "mul", "div", "mod", "sdiv", "smod", "or", "and", "xor", "shl", "shr", "sar",
        "umulh", "smulh", "shl32", "shr32", "sar32", "div32", "mod32", "sdiv32", "smod32", "eq", "ne", "ltu", "leu", "lts",
        "les", "set", "neg", "zext32", "sext32", "bswap16", "bswap32", "bswap64", "callf", "callout", "udivmod128", "part",
        "accz", "acca", "accb", "acceq", "guard", "store", "out", "roload", "cmp8", "range", "loadx", "storex" };
    const uint32_t np = x->n_params, base = np + x->n_consts;
    fprintf(f, " %s: %u parameters, %u constants, %u operations\n", name, np, x->n_consts, x->n_ops);
    for (uint32_t k = 0U; k < x->n_consts; k++) fprintf(f, "  c%u = %#llx\n", k, (unsigned long long)x->consts[k]);
    #define VN(x) ((x) < np ? 'p' : (x) < base ? 'c' : 'v'), ((x) < np ? (x) : (x) < base ? (x) - np : (x) - base)
    for (uint32_t k = 0U; k < x->n_ops; k++) {
        const TrjittFissionOp *o = &x->ops[k];
        switch (o->op) {
            case TRJITT_FX_LOAD:
                if (x->kind == FX_TAPE_POST) fprintf(f, "  v%u = word %u\n", k, o->d); else fprintf(f, "  v%u = load%u [%u]\n", k, o->aux * 8U, o->imm);
                break;
            case TRJITT_FX_STORE: fprintf(f, "  store%u [%u] = %c%u\n", o->aux * 8U, o->imm, VN(o->a)); break;
            case TRJITT_FX_OUT: fprintf(f, "  out %u = %c%u\n", o->imm, VN(o->a)); break;
            case TRJITT_FX_GUARD: fprintf(f, "  guard %c%u is %s\n", VN(o->a), o->aux ? "true" : "false"); break;
            case TRJITT_FX_UDIVMOD128: fprintf(f, "  v%u..v%u = udivmod128 (%c%u, %c%u) by (%c%u, %c%u)\n", k, k + 3U, VN(o->a), VN(o->b), VN(o->c), VN(o->d)); break;
            case TRJITT_FX_CALLF: fprintf(f, "  v%u.. = call pc %llu (re-run)\n", k, (unsigned long long)((const FxShapeCall *)x->calls[o->imm].ctx)->c.entry_pc); break;
            case TRJITT_FX_CALLOUT: case TRJITT_FX_PART: break;
            case TRJITT_FX_ROLOAD: fprintf(f, "  v%u = rodata%u [%c%u]\n", k, o->aux * 8U, VN(o->a)); break;
            case TRJITT_FX_ACCZ: fprintf(f, "  accz\n"); break;
            case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: fprintf(f, "  %s %c%u\n", N[o->op], VN(o->a)); break;
            case TRJITT_FX_ACCEQ: fprintf(f, "  v%u = acceq\n", k); break;
            case TRJITT_FX_RANGE: fprintf(f, "  v%u = range %c%u in %c%u + %c%u\n", k, VN(o->a), VN(o->b), VN(o->c)); break;
            case TRJITT_FX_LOADX: fprintf(f, "  v%u = loadx%u [%u + %c%u]\n", k, o->aux * 8U, o->imm, VN(o->b)); break;
            case TRJITT_FX_STOREX: fprintf(f, "  storex%u [%u + %c%u] = %c%u\n", o->aux * 8U, o->imm, VN(o->b), VN(o->a)); break;
            default:
                if (fx_op_is_binary(o->op)) fprintf(f, "  v%u = %s %c%u, %c%u\n", k, N[o->op], VN(o->a), VN(o->b));
                else fprintf(f, "  v%u = %s %c%u\n", k, N[o->op], VN(o->a));
                break;
        }
    }
    #undef VN
}

void trjitt_fission_dump_shape(const TrjittFissionBatch *b, uint32_t i, void *file) {
    FILE *f = (FILE *)file;
    if (!b || i >= b->n_shapes || !f) return;
    const FxShape *s = b->shapes[i];
    if (!s->members || !s->reducible) { fprintf(f, "shape %u: %u members, not reducible\n", i, s->members); return; }
    fprintf(f, "shape %u: %u members; %u loads, %u guards, %u stores, %u calls re-run\n", i, s->members, s->pub.n_loads, s->pub.n_guards, s->pub.n_stores, s->pub.n_calls);
    for (uint32_t ci = 0U; ci < b->n_cls; ci++) for (uint32_t k = 0U; k < b->fam[b->cls[ci].fam].n_rec; k++) {
        const FxPath *p = &b->cls[ci].path[k];
        if (p->sp != s || !p->usable) continue;
        fprintf(f, " class %u, path %u, held %llu times; its members' own bytes:", ci, k, (unsigned long long)p->evals);
        for (uint32_t q = 0U; q < s->n_vary; q++) {
            const uint32_t a = FX_PSRC_ACCT(p->psrc[q]), off = FX_PSRC_OFF(p->psrc[q]), w = FX_PSRC_W(p->psrc[q]);
            if (a == FX_PARAM_ACCT) fprintf(f, " p%u=ix%u[%u:%u]", q, off >> 12, off & 0xFFFU, w);
            else if (a == FX_PDA_ACCT) fprintf(f, " p%u=address%u[%u:%u]", q, off >> 6, off & 63U, w);
            else if (off >= FX_LAM_OFF) fprintf(f, " p%u=acct%u.lamports", q, a);
            else if (off >= FX_KEY_OFF) fprintf(f, " p%u=acct%u.key[%u:%u]", q, a, off - FX_KEY_OFF, w);
            else fprintf(f, " p%u=acct%u.data[%u:%u]", q, a, off, w);
        }
        fprintf(f, "\n");
    }
    if (s->has_pre) fx_dump_tape(f, "pre", &s->pre);
    if (s->red.n_ops) fx_dump_tape(f, "reduce", &s->red);
    if (s->has_post) fx_dump_tape(f, "post", &s->post);
}

/* ---- the callees of a batch ------------------------------------------------------------------------------------- */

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
                    out[j].entry_pc = k->entry_pc; out[j].n_in = k->n_in; out[j].n_out = k->n_out; out[j].intrinsic = k->intrinsic;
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

/* ---- paths that are kept --------------------------------------------------------------------------------------------- */

/* A program or a builtin: its address is part of the structure, and so is what little it holds. */
typedef struct FxFixed { uint8_t key[32]; uint64_t lamports; uint8_t data[64]; } FxFixed;
typedef struct FxKinAcct { uint8_t owner[32]; uint64_t data_len; TrjittSimProgram *program; FxFixed *fixed; uint8_t executable; } FxKinAcct;

typedef struct FxKept {
    FxTapeX      x;
    TrjittSimErr err;
    uint64_t     fee, wrote[2];
    uint32_t     tag, kin;
    uint8_t      state;         /* 0 recorded, 1 published, 2 dropped */
    uint32_t     n_inner, ret_len;      /* of a call: the calls it makes in turn, and what it returns */
    uint8_t      ret_program[32];
    const FxMemoPlan *memo;     /* how to run it with a memo, or NULL */
    const FxProved *code;       /* its proved code */
    const FxFoot *foot;         /* what it reads, or NULL: it gives no receipts */
    const uint8_t (*ro)[32];    /* the hashes of the programs whose data it reads */
    const struct FxTree *tree;  /* it and paths of its structure that were published before it, as one; or NULL */
    const struct FxTree *joined;    /* the same as proved code */
} FxKept;

#define FX_KIN_PATHS 48U
#define FX_KIN_CHUNK 64U                /* structures are allocated so many at a time and never move */
#define FX_KIN_CHUNKS 1024U
#define FX_SHARED_KIN 2048U             /* structures of a store in shared memory, */
#define FX_PATH_ROOM  (4U << 20)        /* and what has to be left of either memory to record another path */
/* Several paths of one structure as one. `code`: their proved code; else `fn`, `log` and `memo`, of the generator in `pool_fission_jit.c`.
 * `n_inner`: the most calls of any; `words`: what the longest log of any takes. */
typedef struct FxTree { FxTapeFn fn; const FxLog *log; const FxMemoPlan *memo; const FxProved *code; uint32_t n, path[FX_TREE_PATHS], n_inner, words; } FxTree;

/* A structure. All of it but `path`, `tree`, `first` and `n_path` is as it was before anybody could see it. */
typedef struct FxKin {
    uint64_t    hash;
    TrjittSimTx tx;                     /* a transaction of it */
    FxKinAcct  *acct;
    uint64_t    cu_limit;               /* the limit of its transactions, where the structure decides it */
    uint32_t    path[FX_KIN_PATHS];     /* numbers of published paths, + 1; 0 is a free place */
    const FxTree *tree, *proved;        /* of published paths only, or NULL; the second as proved code */
    uint32_t    first, n_path;          /* the place of the one that held last; how many there are */
    uint32_t    evict;                  /* the place that makes room next */
    uint32_t    next;                   /* in its bucket, + 1 */
} FxKin;

typedef uint32_t FxLock;
/* Held for microseconds at most, by one of a few processes that may not make system calls. */
static void fx_lock(FxLock *l) {
    while (__atomic_exchange_n(l, 1U, __ATOMIC_ACQUIRE)) while (__atomic_load_n(l, __ATOMIC_RELAXED)) {
#if defined(__x86_64__)
        __builtin_ia32_pause();
#endif
    }
}
static void fx_unlock(FxLock *l) { __atomic_store_n(l, 0U, __ATOMIC_RELEASE); }

/* Counters of transactions that are run, by thread, so that threads do not wait for each other's. */
#define FX_STRIPES 16U
typedef struct FxStripe { uint64_t n_run, n_held, n_tried, pad[5]; } FxStripe;

/* Readers take no lock. A structure or a path is complete before its number is stored where a reader finds it
 * (release, acquire), nothing a reader can hold is ever freed or written again, and a path that is dropped
 * stays valid for whoever is running it. `mu` is for those who write. */
struct TrjittPathStore {
    TrjittFissionBatch b;               /* what the folding code works on: it has no batch */
    int                shared;          /* it lies in `arena`, with all that a run looks at */
    int                memos;           /* `trjitt_path_store_unproved_memos` */
    FxArena            arena;
    FxClass            cls;
    FxKept            *kept; uint32_t n_kept, cap_kept;
    FxKin             *kin[FX_KIN_CHUNKS]; uint32_t n_kin, cap_kin;
    uint32_t           bucket[4096];
    FxSlicer          *slicer;
    FxProver          *prover;          /* of the thread that records, as the slicer */
    FxLock             mu;
    TrjittPathStats    st;
    FxStripe           stripe[FX_STRIPES];
};
/* May paths be joined? A joined one is written beside its paths, which stay. In a store of a fixed size it needs room for itself and for the next
 * path, and paths come first: joined ones are made while half of the code's memory is free. */
static int fx_join_room(const TrjittPathStore *s) {
    if (!s->shared) return 1;
    const size_t room = fx_code_room(s->b.code);
    return room >= 2U * (size_t)FX_PATH_ROOM && room >= fx_code_size(s->b.code) / 2U && s->arena.cap - s->arena.used >= 2U * (size_t)FX_PATH_ROOM;
}
static inline FxKin *fx_kin_at(const TrjittPathStore *s, uint32_t i) { return &s->kin[i / FX_KIN_CHUNK][i % FX_KIN_CHUNK]; }
static FxStripe *fx_stripe(TrjittPathStore *s) {
    int here;
    const uint64_t a = (uint64_t)(uintptr_t)&here >> 16;        /* threads have stacks of their own */
    return &s->stripe[(a * 0x9E3779B97F4A7C15ULL) >> 60];
}
static inline void fx_count(uint64_t *c, uint64_t n) { __atomic_fetch_add(c, n, __ATOMIC_RELAXED); }

/* ---- the form in which a transaction is looked up ----
 *
 * Where the host gives the limits and takes the fee, much of a message has no effect on what its programs do:
 * its ComputeBudget instructions (but for the units each takes), accounts no other instruction names, and the
 * order of the accounts, which wallets take from their addresses. So a transaction is put into one form: no
 * such instructions, no such accounts, and the others in the order in which the instructions first name them,
 * signers before the others and writable before read-only, as a header can say it. */
#define FX_NORM_REFS 4096U
typedef struct FxNorm {
    const TrjittSimTx       *tx;        /* `own`, or the transaction as it came */
    const TrjittPathAccount *ac;
    uint32_t    n_budget;               /* instructions left out: those of ComputeBudget, and a nonce that the host has advanced */
    uint8_t     ix_from[FX_NORM_IXS];   /* where an instruction stood, */
    uint8_t     from[TRJITT_SIM_MAX_TX_ACCOUNTS];       /* and an account */
    TrjittSimTx own;
    TrjittSimCompiledIx ix[FX_NORM_IXS];
    TrjittPathAccount   acct[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t     keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    uint8_t     refs[FX_NORM_REFS];
} FxNorm;

/* May a transaction like this one be on a kept path at all? */
static int fx_keepable(const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    const uint32_t n = tx->static_accounts_len, n_sig = tx->num_required_signatures;
    if (n == 0U || n > TRJITT_SIM_MAX_TX_ACCOUNTS || !tx->static_accounts || tx->address_table_lookups_len || tx->instructions_len == 0U || !tx->instructions ||
        tx->instructions_len > 255U || n_sig == 0U || n_sig > n || tx->num_readonly_signed > n_sig || tx->num_readonly_unsigned > n - n_sig) return 0;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[k];
        if (c->program_id_index >= n || (c->accounts_len && !c->accounts) || (c->data_len && !c->data) || c->data_len > FX_IX_PARAM_BYTES) return 0;
        for (uint32_t q = 0U; q < c->accounts_len; q++) if (c->accounts[q] >= n) return 0;
    }
    for (uint32_t a = 0U; a < n; a++) if (!ac[a].lamports || (!ac[a].data && ac[a].data_len) || !ac[a].owner || ac[a].data_len > (16U << 20) - 16U) return 0;
    return 1;
}

/* Is the first instruction the System program's `AdvanceNonceAccount`? */
static int fx_advances_nonce(const TrjittSimTx *tx) {
    static const uint8_t SYSTEM[32] = { 0 };
    const TrjittSimCompiledIx *c = &tx->instructions[0];
    return c->data_len >= 4U && c->data[0] == 4U && !(c->data[1] | c->data[2] | c->data[3]) && memcmp(tx->static_accounts[c->program_id_index], SYSTEM, 32U) == 0;
}

/* 0 when there is no path for a transaction like this one. A message that has the form already is taken as it is, unless `copy`. */
static int fx_norm(const TrjittSimTx *tx, const TrjittPathAccount *ac, FxNorm *z, int copy) {
    if (!fx_keepable(tx, ac)) return 0;
    z->tx = tx; z->ac = ac; z->n_budget = 0U;
    const int nonce = (tx->host_rules & TRJITT_SIM_HOST_NONCE) != 0U;
    if (nonce && ((tx->host_rules & FX_HOST_RULES) != FX_HOST_RULES || !fx_advances_nonce(tx))) return 0;
    if ((tx->host_rules & FX_HOST_RULES) != FX_HOST_RULES) return tx->static_accounts_len < FX_CLOCK_ACCT && tx->instructions_len <= FX_NORM_IXS;
    const uint32_t n = tx->static_accounts_len, n_sig = tx->num_required_signatures;
    uint8_t order[4][TRJITT_SIM_MAX_TX_ACCOUNTS], to[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint32_t cnt[4] = { 0U, 0U, 0U, 0U }, n_ix = 0U, n_ref = 0U;
    __uint128_t seen = 0;
    #define TAKE(a_) do { const uint32_t t_ = (a_); if (!((seen >> t_) & 1)) { \
        const uint32_t c_ = (t_ < n_sig ? 0U : 2U) + (fx_tx_writable(tx, t_) ? 0U : 1U); seen |= (__uint128_t)1 << t_; order[c_][cnt[c_]++] = (uint8_t)t_; } } while (0)
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[k];
        if (memcmp(tx->static_accounts[c->program_id_index], FX_COMPUTE_BUDGET, 32U) == 0 || (nonce && k == 0U)) { z->n_budget++; continue; }
        if (n_ix == FX_NORM_IXS || n_ref + c->accounts_len > FX_NORM_REFS) return 0;
        for (uint32_t q = 0U; q < c->accounts_len; q++) TAKE(c->accounts[q]);
        TAKE(c->program_id_index);
        z->ix_from[n_ix++] = (uint8_t)k; n_ref += c->accounts_len;
    }
    if (n_ix == 0U) return 0;
    if (cnt[0] + cnt[1] == 0U) TAKE(0U);        /* a message has a signer */
    #undef TAKE
    uint32_t m = cnt[0] + cnt[1] + cnt[2] + cnt[3];
    if (!copy && z->n_budget == 0U && m == n && m < FX_CLOCK_ACCT) {
        /* accounts of a class are next to each other in a header, so nothing moves if no class is out of order */
        uint32_t at = 0U, same = 1U;
        for (uint32_t c = 0U; c < 4U; c++) for (uint32_t i = 0U; i < cnt[c]; i++) same &= order[c][i] == at++;
        if (same) return 1;
    }
    m = 0U;
    for (uint32_t c = 0U; c < 4U; c++) for (uint32_t i = 0U; i < cnt[c]; i++) {
        const uint32_t a = order[c][i];
        z->from[m] = (uint8_t)a; to[a] = (uint8_t)m; z->acct[m] = ac[a];
        memcpy(z->keys[m++], tx->static_accounts[a], 32U);
    }
    if (m >= FX_CLOCK_ACCT) return 0;
    n_ref = 0U;
    for (uint32_t k = 0U; k < n_ix; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[z->ix_from[k]];
        z->ix[k] = *c;
        z->ix[k].program_id_index = to[c->program_id_index]; z->ix[k].accounts = z->refs + n_ref;
        for (uint32_t q = 0U; q < c->accounts_len; q++) z->refs[n_ref++] = to[c->accounts[q]];
    }
    z->own = *tx;
    z->own.host_rules &= ~TRJITT_SIM_HOST_NONCE;      /* what is left is what a message without a nonce would be */
    z->own.num_required_signatures = (uint8_t)(cnt[0] + cnt[1]); z->own.num_readonly_signed = (uint8_t)cnt[1]; z->own.num_readonly_unsigned = (uint8_t)cnt[3];
    z->own.static_accounts_len = (uint8_t)m; z->own.static_accounts = (const uint8_t (*)[32])z->keys;
    z->own.instructions = z->ix; z->own.instructions_len = n_ix;
    z->own.signatures = NULL; z->own.signatures_len = 0U; z->own.message_bytes = NULL; z->own.message_bytes_len = 0U;
    z->tx = &z->own; z->ac = z->acct;
    (void)n;
    return 1;
}
/* Units that the instructions left out take in a transaction that ends as `err` (of the form) says. */
static uint64_t fx_norm_units(const FxNorm *z, const TrjittSimErr *err) {
    if (!z->n_budget) return 0ULL;
    return FX_CU_BUILTIN * (uint64_t)((err->kind == TRJITT_SIM_OK) ? z->n_budget : z->ix_from[err->ix_index] - err->ix_index);
}

static int fx_is_fixed(const TrjittSimTx *tx, const TrjittPathAccount *ac, uint32_t a) {
    static const uint8_t NATIVE[32] = { 5, 135, 132, 191, 20, 139, 164, 40, 47, 176, 18, 87, 72, 136, 169, 241, 83, 160, 125, 173, 247, 101, 192, 69, 92, 154, 151, 3, 128, 0, 0, 0 };
    if (ac[a].program || ac[a].executable || memcmp(ac[a].owner, NATIVE, 32U) == 0) return 1;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) if (tx->instructions[k].program_id_index == a) return 1;
    return 0;
}

static uint64_t fx_kin_hash(const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    uint64_t h = fx_mix(0x9E37ULL, ((uint64_t)tx->num_required_signatures << 32) | ((uint64_t)tx->num_readonly_signed << 24) |
                                   ((uint64_t)tx->num_readonly_unsigned << 16) | ((uint64_t)tx->static_accounts_len << 8) | tx->instructions_len);
    h = fx_mix(h, tx->host_rules);
    if (tx->host_rules & TRJITT_SIM_HOST_LIMITS) h = fx_mix(h, tx->heap_bytes);
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[k];
        h = fx_mix(h, ((uint64_t)c->program_id_index << 40) | ((uint64_t)c->accounts_len << 20) | c->data_len);
        h = fx_mix(h, fx_khash(tx->static_accounts[c->program_id_index]));
    }
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        uint64_t w[2];
        memcpy(w, ac[a].owner, 16U);
        h = fx_mix(fx_mix(h, w[0] ^ w[1]), ac[a].data_len ^ (uint64_t)(uintptr_t)ac[a].program);
    }
    return h;
}

static int fx_in_kin(const FxKin *k, const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    if (!fx_same_header(&k->tx, tx)) return 0;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const FxKinAcct *x = &k->acct[a];
        if (x->data_len != ac[a].data_len || x->program != ac[a].program || x->executable != ac[a].executable || memcmp(x->owner, ac[a].owner, 32U) != 0) return 0;
        if (!x->fixed) { if (ac[a].program || ac[a].executable) return 0; continue; }
        if (memcmp(x->fixed->key, tx->static_accounts[a], 32U) != 0 || x->fixed->lamports != *ac[a].lamports) return 0;
        if (x->data_len && x->data_len <= 64U && memcmp(x->fixed->data, ac[a].data, (size_t)x->data_len) != 0) return 0;
    }
    return fx_same_ixs(&k->tx, tx);
}

static uint32_t fx_kin_of(const TrjittPathStore *s, uint64_t h, const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    for (uint32_t i = __atomic_load_n(&s->bucket[h & 4095U], __ATOMIC_ACQUIRE); i;) {
        const FxKin *k = fx_kin_at(s, i - 1U);
        if (k->hash == h && fx_in_kin(k, tx, ac)) return i - 1U;
        i = k->next;
    }
    return UINT32_MAX;
}

static void fx_slots(const FxNorm *z, FxEnv *env, FxSlots *slots) {
    for (uint32_t a = 0U; a < z->tx->static_accounts_len; a++) {
        slots->at[a] = (const uint8_t *)((uintptr_t)z->ac[a].data - 8U);
        slots->lamports[a] = *z->ac[a].lamports;
    }
    slots->at[FX_SLOT_KEYS] = (const uint8_t *)z->tx->static_accounts;
    slots->at[FX_SLOT_CLOCK] = (const uint8_t *)env;
    for (uint32_t i = 0U; i < z->tx->instructions_len; i++) slots->at[FX_SLOT_IX + i] = z->tx->instructions[i].data;
}

/* TRJITT_FISSION_DEBUG: at which operation a path that did not hold is given up, and on what values. */
static void fx_kept_where(const FxKept *p, uint32_t pi, FxSlots *slots) {
    const uint32_t base = p->x.n_params + p->x.n_consts;
    uint64_t *v = (uint64_t *)malloc(((size_t)base + p->x.n_ops + 8U) * 8U + FX_LOG_AT + FX_LOG_BYTES);
    if (!v) return;
    const uint32_t at = fx_tape_where(&p->x, slots, NULL, v + base + p->x.n_ops + 8U, v);
    if (at != UINT32_MAX) {
        fprintf(stderr, "fission: path %u is given up at operation %u of %u:", pi, at, p->x.n_ops);
        uint32_t q = p->x.ops[at].a;
        for (int k = 0; k < 6; k++) {
            fprintf(stderr, " %s%u=%#llx", q < base ? "c" : "v", q < base ? q : q - base, (unsigned long long)v[q]);
            if (q < base) break;
            const TrjittFissionOp *o = &p->x.ops[q - base];
            fprintf(stderr, " (op %u aux %u imm %#x b %u=%#llx)", o->op, o->aux, o->imm, o->b, (unsigned long long)v[o->b]);
            q = o->a;
        }
        fprintf(stderr, "\n");
    }
    free(v);
}

static uint64_t fx_limit_for(const TrjittPathStore *s, uint32_t kin, const FxNorm *z) {
    return (z->tx->host_rules & TRJITT_SIM_HOST_LIMITS) ? fx_limit_of(z->tx) : fx_kin_at(s, kin)->cu_limit;
}
/* What to say of a transaction for which path `pi` held, with `units` taken by its form. */
static void fx_kept_outcome(const TrjittPathStore *s, uint32_t pi, const FxNorm *z, uint64_t units, TrjittPathOutcome *out) {
    const FxKept *p = &s->kept[pi];
    *out = (TrjittPathOutcome){ .err = p->err, .path = pi, .tag = p->tag, .units_consumed = units + fx_norm_units(z, &p->err), .fee_lamports = p->fee, .wrote = { p->wrote[0], p->wrote[1] } };
    if (z->tx != &z->own) return;
    if (p->err.kind != TRJITT_SIM_OK) out->err.ix_index = z->ix_from[p->err.ix_index];
    out->wrote[0] = out->wrote[1] = 0ULL;
    for (uint32_t w = 0U; w < 2U; w++) for (uint64_t m = p->wrote[w]; m; m &= m - 1ULL) {
        const uint32_t a = z->from[w * 64U + (uint32_t)__builtin_ctzll(m)];
        out->wrote[a >> 6] |= 1ULL << (a & 63U);
    }
}

/* Run path `pi` on a transaction of its structure. */
typedef void (*FxWriteFn)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len);
typedef struct FxWith { TrjittPathMemo *memo; TrjittPathStamp *stamps; TrjittPathCall *call; FxWriteFn write; void *write_user; TrjittPathReceipt *receipt; size_t room; } FxWith;
/* Path or tree `m` with a memo, if it can be and there is one: 1, 0, or -1 when it has to be run without. */
static int fx_with_memo(const FxMemoPlan *m, const FxWith *with, const FxNorm *z, const FxSlots *slots, uint64_t *left) {
    if (!m || !with->memo) return -1;
    return fx_memo_run(m, with->memo, slots, with->stamps, z->tx == &z->own ? z->from : NULL, left);
}
/* A path held that did not say which words it wrote. */
static void fx_unstamp(const FxWith *with, const FxNorm *z, const FxKept *p) {
    if (with->stamps) for (uint32_t w = 0U; w < 2U; w++) for (uint64_t m = p->wrote[w]; m; m &= m - 1ULL) {
        const uint32_t a = w * 64U + (uint32_t)__builtin_ctzll(m);
        with->stamps[z->tx == &z->own ? z->from[a] : a].version = 0ULL;
    }
}

/* Word by word, as a tape wrote them a moment ago: a load over several stores that are not yet in the cache waits for all of them. */
static inline void fx_put_run(uint8_t *to, const uint8_t *from, uint32_t n) {
    uint64_t w;
    for (; n >= 8U; n -= 8U, to += 8, from += 8) { memcpy(&w, from, 8U); memcpy(to, &w, 8U); }
    if (n & 4U) { uint32_t x; memcpy(&x, from, 4U); memcpy(to, &x, 4U); to += 4; from += 4; }
    if (n & 2U) { uint16_t x; memcpy(&x, from, 2U); memcpy(to, &x, 2U); to += 2; from += 2; }
    if (n & 1U) *to = *from;
}
/* A path held: its stores (`l`, by leaf) go from the log behind `left` to the accounts. */
static void fx_store(const FxLog *l, uint64_t leaf, const uint64_t *left, const FxNorm *z, const FxWith *with) {
    const uint8_t *const log = (const uint8_t *)left + FX_LOG_AT;
    const FxWriteFn write = with->write;
    for (const FxLogRun *r = &l->run[l->first[leaf]], *end = r + l->n[leaf]; r < end; r++) {
        uint64_t off = r->off, moved;
        if (r->moves) { memcpy(&moved, log + r->at - 8U, 8U); off += moved; }
        const int lam = !r->moves && r->off < 8U;
        if (write && (!lam || r->len == 8U)) { write(with->write_user, z->tx == &z->own ? z->from[r->acct] : r->acct, lam ? TRJITT_PATH_LAMPORTS : off - 8U, log + r->at, r->len); continue; }
        fx_put_run(lam ? (uint8_t *)z->ac[r->acct].lamports + off : z->ac[r->acct].data + (off - 8U), log + r->at, r->len);
    }
}

/* What the proved code of a path left goes to the accounts, or into a receipt. 0 when that has no room. */
static int fx_leave(const FxKept *p, const uint64_t *left, const FxSlots *slots, const FxNorm *z, const FxWith *with) {
    if (with->receipt) return p->foot && fx_receipt(p->foot, p->x.log, left, slots, z->ac, z->tx->static_accounts_len, z->tx == &z->own ? z->from : NULL, with->receipt, with->room);
    fx_store(p->x.log, 0U, left, z, with);
    fx_unstamp(with, z, p);
    return 1;
}

/* What a call returned, and how many calls it made. */
static void fx_returned(const FxKept *p, const FxEnv *env, const FxWith *with) {
    TrjittPathCall *c = with->call;
    if (!c) return;
    c->n_calls = p->n_inner;
    c->ret_len = p->err.kind == TRJITT_SIM_OK ? p->ret_len : 0U;
    if (c->ret_len) { memcpy(c->ret_program, p->ret_program, 32U); memcpy(c->ret, env->ret, c->ret_len); }
}

/* What a path leaves: its units, which of a tree it is, and its log. The array is as long as it has to be: one for the longest log
 * is eight pages of stack. */
#define FX_LEFT(left_, a_, b_)                                                                               \
    const uint32_t left_##_n = (a_)->words > ((b_) ? (b_)->log->words : 0U) ? (a_)->words : (b_)->log->words; \
    uint64_t left_[left_##_n];                                                                                \
    left_[0] = left_[1] = 0ULL

static int fx_kept_run(const TrjittPathStore *s, uint32_t pi, const FxNorm *z, FxEnv *env, FxSlots *slots, const FxWith *with, TrjittPathOutcome *out) {
    const FxKept *p = &s->kept[pi];
    if (with->call && p->n_inner > with->call->room) return 0;
    const uint64_t limit = fx_limit_for(s, p->kin, z), budget = fx_norm_units(z, &p->err);
    if (limit < budget) return 0;
    env->cu_limit = limit - budget;
    FX_LEFT(left, p->x.log, p->memo);
    const int by_memo = fx_with_memo(p->memo, with, z, slots, left);
    if (by_memo == 0) return 0;
    if (by_memo > 0) { fx_store(p->memo->log, 0U, left, z, with); fx_kept_outcome(s, pi, z, left[0], out); fx_returned(p, env, with); return 1; }
    if (!fx_proved_run(p->code, slots, with->stamps, z->tx == &z->own ? z->from : NULL, left, s->b.debug != 0)) { if (s->b.debug) fx_kept_where(p, pi, slots); return 0; }
    if (!fx_leave(p, left, slots, z, with)) return 0;
    fx_kept_outcome(s, pi, z, left[0], out);
    fx_returned(p, env, with);
    return 1;
}

/* Run the paths of a tree. */
static int fx_tree_run(const TrjittPathStore *s, uint32_t kin, const FxTree *t, const FxNorm *z, FxEnv *env, FxSlots *slots, const FxWith *with, TrjittPathOutcome *out) {
    if (with->call && t->n_inner > with->call->room) return 0;
    const uint64_t limit = fx_limit_for(s, kin, z);
    FX_LEFT(left, t->log, t->memo);
    for (uint32_t k = 0U; k <= z->tx->instructions_len; k++) {
        const TrjittSimErr e = { k ? TRJITT_SIM_IX_ERR_CUSTOM : TRJITT_SIM_OK, k ? k - 1U : 0U, 0U };
        const uint64_t budget = fx_norm_units(z, &e);
        env->by[k] = limit > budget ? limit - budget : 0ULL;
    }
    const int by_memo = fx_with_memo(t->memo, with, z, slots, left);
    if (by_memo == 0 || (by_memo < 0 && !t->fn(slots, NULL, left))) return 0;
    fx_store(by_memo < 0 ? t->log : t->memo->log, left[1], left, z, with);
    if (by_memo < 0) fx_unstamp(with, z, &s->kept[t->path[left[1]]]);
    fx_kept_outcome(s, t->path[left[1]], z, left[0], out);
    fx_returned(&s->kept[t->path[left[1]]], env, with);
    return 1;
}
/* Run the paths of a tree as proved code. They all compare their units with one limit, the least of those that their outcomes leave:
 * that of success, for which every ComputeBudget instruction has been taken. */
static int fx_proved_tree_run(const TrjittPathStore *s, uint32_t kin, const FxTree *t, const FxNorm *z, FxEnv *env, FxSlots *slots, const FxWith *with, TrjittPathOutcome *out) {
    if (with->call && t->n_inner > with->call->room) return 0;
    const TrjittSimErr ok = { TRJITT_SIM_OK, 0U, 0U };
    const uint64_t limit = fx_limit_for(s, kin, z), budget = fx_norm_units(z, &ok);
    if (limit < budget) return 0;
    env->cu_limit = limit - budget;
    uint64_t left[t->words];
    if (!fx_proved_run(t->code, slots, with->stamps, z->tx == &z->own ? z->from : NULL, left, 0)) return 0;
    const FxKept *p = &s->kept[t->path[left[1]]];
    if (!fx_leave(p, left, slots, z, with)) return 0;
    fx_kept_outcome(s, t->path[left[1]], z, left[0], out);
    fx_returned(p, env, with);
    return 1;
}
static inline int fx_tree_has(const FxTree *t, uint32_t path) {
    for (uint32_t i = 0U; t && i < t->n; i++) if (t->path[i] == path) return 1;
    return 0;
}

static int fx_path_run(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, FxWith with, TrjittPathOutcome *out);
int trjitt_path_run(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathOutcome *out) {
    return trjitt_path_run_memo(s, tx, ac, NULL, clock, NULL, out);
}
int trjitt_path_run_memo(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, TrjittPathStamp *stamps, const TrjittSimClock *clock, TrjittPathMemo *memo, TrjittPathOutcome *out) {
    return trjitt_path_run_call(s, tx, ac, stamps, clock, memo, NULL, out);
}
int trjitt_path_run_write(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, TrjittPathStamp *stamps, const TrjittSimClock *clock, TrjittPathMemo *memo,
                          void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user, TrjittPathOutcome *out) {
    const FxWith with = { s && s->memos ? memo : NULL, stamps, NULL, write, user, NULL, 0U };
    return fx_path_run(s, tx, ac, clock, with, out);
}
int trjitt_path_run_call(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, TrjittPathStamp *stamps, const TrjittSimClock *clock, TrjittPathMemo *memo, TrjittPathCall *call, TrjittPathOutcome *out) {
    const FxWith with = { s && s->memos ? memo : NULL, stamps, call, call ? call->write : NULL, call ? call->user : NULL, NULL, 0U };
    return fx_path_run(s, tx, ac, clock, with, out);
}
int trjitt_path_run_receipt(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathReceipt *r, size_t room) {
    const FxWith with = { NULL, NULL, NULL, NULL, NULL, r, room };
    TrjittPathOutcome out;
    if (!r || room < sizeof(*r) || !fx_path_run(s, tx, ac, clock, with, &out)) return 0;
    r->out = out;
    return 1;
}
static int fx_path_run(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, const FxWith with, TrjittPathOutcome *out) {
    FxNorm z;
    if (!tx || !TRJITT_SIM_HOST_CALL_OF(tx->host_rules) != !with.call) return 0;
    if (!s || !tx || !ac || !clock || !out || !fx_norm(tx, ac, &z, 0)) return 0;
    FxStripe *st = fx_stripe(s);
    fx_count(&st->n_run, 1U);
    const uint32_t ki = fx_kin_of(s, fx_kin_hash(z.tx, z.ac), z.tx, z.ac);
    if (ki == UINT32_MAX) return 0;
    FxKin *k = fx_kin_at(s, ki);
    if (!__atomic_load_n(&k->n_path, __ATOMIC_ACQUIRE)) return 0;
    FxSlots slots;
    FxEnv env;
    env.clock = *clock;
    fx_slots(&z, &env, &slots);
    /* a run with a memo is the C generator's, in a store that allows it; the paths themselves run as proved code */
    const FxTree *tree = with.memo ? __atomic_load_n(&k->tree, __ATOMIC_ACQUIRE) : __atomic_load_n(&k->proved, __ATOMIC_ACQUIRE);
    const uint32_t first = __atomic_load_n(&k->first, __ATOMIC_RELAXED);
    uint32_t tried = 0U;
    int held = 0;
    if (tree) { tried++; held = tree->code ? fx_proved_tree_run(s, ki, tree, &z, &env, &slots, &with, out) : fx_tree_run(s, ki, tree, &z, &env, &slots, &with, out); }
    for (uint32_t i = 0U; i <= FX_KIN_PATHS && !held; i++) {
        /* the one that held last, then the others */
        const uint32_t at = i ? i - 1U : first;
        if (i && at == first) continue;
        const uint32_t pi = __atomic_load_n(&k->path[at], __ATOMIC_ACQUIRE);
        if (!pi || __atomic_load_n(&s->kept[pi - 1U].state, __ATOMIC_ACQUIRE) != 1U || fx_tree_has(tree, pi - 1U)) continue;
        tried++;
        held = fx_kept_run(s, pi - 1U, &z, &env, &slots, &with, out);
        if (held && at != first) __atomic_store_n(&k->first, at, __ATOMIC_RELAXED);
    }
    fx_count(&st->n_tried, tried);
    fx_count(&st->n_held, (uint64_t)held);
    return held;
}

int trjitt_path_try(TrjittPathStore *s, uint32_t path, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathOutcome *out) {
    return trjitt_path_try_call(s, path, tx, ac, clock, NULL, out);
}
int trjitt_path_try_call(TrjittPathStore *s, uint32_t path, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathCall *call, TrjittPathOutcome *out) {
    FxNorm z;
    if (!tx || !TRJITT_SIM_HOST_CALL_OF(tx->host_rules) != !call) return 0;
    if (!s || path >= __atomic_load_n(&s->n_kept, __ATOMIC_ACQUIRE) || !tx || !ac || !clock || !out || !fx_norm(tx, ac, &z, 0)) return 0;
    if (!fx_in_kin(fx_kin_at(s, s->kept[path].kin), z.tx, z.ac)) return 0;
    FxSlots slots;
    FxEnv env;
    env.clock = *clock;
    fx_slots(&z, &env, &slots);
    const FxWith without = { NULL, NULL, call, call ? call->write : NULL, call ? call->user : NULL, NULL, 0U };
    return fx_kept_run(s, path, &z, &env, &slots, &without, out);
}

/* The two below: with `mu` held. */
static void fx_unlist(TrjittPathStore *s, uint32_t path) {
    FxKin *k = fx_kin_at(s, s->kept[path].kin);
    if (fx_tree_has(k->tree, path)) __atomic_store_n(&k->tree, NULL, __ATOMIC_RELEASE);
    if (fx_tree_has(k->proved, path)) __atomic_store_n(&k->proved, NULL, __ATOMIC_RELEASE);
    __atomic_store_n(&s->kept[path].state, 2U, __ATOMIC_RELEASE);
    for (uint32_t i = 0U; i < FX_KIN_PATHS; i++) if (k->path[i] == path + 1U) {
        __atomic_store_n(&k->path[i], 0U, __ATOMIC_RELEASE);
        __atomic_store_n(&k->n_path, k->n_path - 1U, __ATOMIC_RELEASE);
    }
    s->st.n_dropped++;
}
static uint32_t fx_place(TrjittPathStore *s, FxKin *k) {
    for (uint32_t i = 0U; i < FX_KIN_PATHS; i++) if (!k->path[i]) return i;
    /* full: one goes that did not hold last */
    if (k->evict == __atomic_load_n(&k->first, __ATOMIC_RELAXED)) k->evict = (k->evict + 1U) % FX_KIN_PATHS;
    const uint32_t at = k->evict;
    k->evict = (at + 1U) % FX_KIN_PATHS;
    fx_unlist(s, k->path[at] - 1U);
    return at;
}

void trjitt_path_publish(TrjittPathStore *s, uint32_t path, uint32_t tag) {
    if (!s || path >= __atomic_load_n(&s->n_kept, __ATOMIC_ACQUIRE)) return;
    fx_lock(&s->mu);
    if (s->kept[path].state == 0U) {
        FxKin *k = fx_kin_at(s, s->kept[path].kin);
        const uint32_t at = fx_place(s, k);
        s->kept[path].tag = tag;
        __atomic_store_n(&s->kept[path].state, 1U, __ATOMIC_RELEASE);
        __atomic_store_n(&k->path[at], path + 1U, __ATOMIC_RELEASE);
        __atomic_store_n(&k->first, at, __ATOMIC_RELAXED);
        __atomic_store_n(&k->n_path, k->n_path + 1U, __ATOMIC_RELEASE);
        const FxTree *t = s->kept[path].tree;
        int whole = t != NULL;
        for (uint32_t i = 0U; whole && i < t->n; i++) whole = s->kept[t->path[i]].state == 1U;
        if (whole) __atomic_store_n(&k->tree, t, __ATOMIC_RELEASE);
        t = s->kept[path].joined;
        whole = t != NULL;
        for (uint32_t i = 0U; whole && i < t->n; i++) whole = t->path[i] == UINT32_MAX || s->kept[t->path[i]].state == 1U;
        if (whole) __atomic_store_n(&k->proved, t, __ATOMIC_RELEASE);
        s->st.n_published++;
    }
    fx_unlock(&s->mu);
}

void trjitt_path_drop(TrjittPathStore *s, uint32_t path) {
    if (!s || path >= __atomic_load_n(&s->n_kept, __ATOMIC_ACQUIRE)) return;
    fx_lock(&s->mu);
    if (s->kept[path].state != 2U) fx_unlist(s, path);
    fx_unlock(&s->mu);
}

static uint32_t fx_kin_new(TrjittPathStore *s, uint64_t h, const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    FxPool *pool = &s->b.pool;
    if (s->n_kin == s->cap_kin) return UINT32_MAX;
    if (!s->kin[s->n_kin / FX_KIN_CHUNK] && !(s->kin[s->n_kin / FX_KIN_CHUNK] = (FxKin *)fx_zalloc(pool, FX_KIN_CHUNK * sizeof(FxKin)))) return UINT32_MAX;
    FxKin *k = fx_kin_at(s, s->n_kin);
    memset(k, 0, sizeof(*k));
    k->hash = h; k->tx = *tx;
    k->tx.static_accounts = (const uint8_t (*)[32])fx_dup(pool, tx->static_accounts, (size_t)tx->static_accounts_len * 32U);
    TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)fx_dup(pool, tx->instructions, (size_t)tx->instructions_len * sizeof(TrjittSimCompiledIx));
    k->tx.instructions = ix;
    k->tx.signatures = NULL; k->tx.signatures_len = 0U; k->tx.message_bytes = NULL; k->tx.message_bytes_len = 0U;
    k->acct = (FxKinAcct *)fx_zalloc(pool, (size_t)tx->static_accounts_len * sizeof(FxKinAcct));
    if (!k->tx.static_accounts || !ix || !k->acct) return UINT32_MAX;
    for (uint32_t i = 0U; i < tx->instructions_len; i++) {
        ix[i].accounts = (const uint8_t *)fx_dup(pool, tx->instructions[i].accounts, tx->instructions[i].accounts_len);
        ix[i].data = (const uint8_t *)fx_dup(pool, tx->instructions[i].data, tx->instructions[i].data_len);
        if (!ix[i].accounts || !ix[i].data) return UINT32_MAX;
    }
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        FxKinAcct *x = &k->acct[a];
        memcpy(x->owner, ac[a].owner, 32U);
        x->data_len = ac[a].data_len; x->executable = ac[a].executable;
        if (!fx_is_fixed(tx, ac, a)) continue;
        x->fixed = (FxFixed *)fx_zalloc(pool, sizeof(FxFixed));
        if (!x->fixed) return UINT32_MAX;
        memcpy(x->fixed->key, tx->static_accounts[a], 32U);
        x->fixed->lamports = *ac[a].lamports;
        if (x->data_len && x->data_len <= 64U) memcpy(x->fixed->data, ac[a].data, (size_t)x->data_len);
    }
    /* nothing can fail any more: hold on to the programs, whose code and data the tapes name */
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) { k->acct[a].program = ac[a].program; trjitt_sim_program_retain(ac[a].program); }
    k->next = s->bucket[h & 4095U];
    __atomic_store_n(&s->bucket[h & 4095U], s->n_kin + 1U, __ATOMIC_RELEASE);
    return s->n_kin++;
}

static void *fx_plan_take(void *pool, size_t n) { return fx_zalloc((FxPool *)pool, n); }

/* The tape of a sliced transaction. 0, or why there is none. */
static uint32_t fx_keep_tape(TrjittPathStore *s, const FxRec *rec, FxKept *p, const FxShape **shape) {
    TrjittFissionBatch *b = &s->b;
    FxTape *t = (FxTape *)malloc(sizeof(FxTape));
    FxFv *fv = (FxFv *)malloc(((size_t)1U << 16) * sizeof(FxFv));
    FxShape *sh = NULL;
    uint32_t why = TRJITT_FISSION_BAIL_ENGINE, n_st = 0U;
    uint8_t *ones = NULL, *none = NULL;
    uint16_t *idx = NULL;
    if (!t || !fv) goto done;
    fx_fold_path(b, &s->cls, rec, t, fv);
    if (t->bad) { why = (t->bad < 0) ? TRJITT_FISSION_BAIL_ENGINE : (uint32_t)t->bad; goto done; }
    for (uint32_t i = 0U; i < t->n_ops; i++) n_st += t->ops[i].op == TRJITT_FX_STORE || t->ops[i].op == TRJITT_FX_STOREX;
    if (n_st > FX_MAX_STORES) { why = TRJITT_FISSION_BAIL_TAPE; goto done; }
    sh = fx_intern(b, t);
    if (!sh) goto done;
    *shape = sh;
    const size_t nv = (size_t)sh->n_params + sh->n_ops + 1U;
    ones = (uint8_t *)malloc(nv); none = (uint8_t *)calloc(nv, 1U); idx = (uint16_t *)calloc(nv, 2U);
    if (!ones || !none || !idx) goto done;
    memset(ones, 1, nv);
    for (uint32_t c = 0U; c < sh->n_calls && s->memos; c++) if (b->code && !sh->calls[c].native && !sh->calls[c].c.derive) sh->calls[c].native = fx_callee_code(b, sh, &sh->calls[c]);
    const FxLower L = { sh, ones, none, idx };
    if (fx_lower(&b->pool, &L, FX_TAPE_PATH, 0U, NULL, NULL, 0U, &p->x, 0) != 0) goto done;
    if (s->shared && s->memos) {
        p->x.call = fx_call_site_native;
    }
    p->x.log = fx_log_of(p->x.ops, p->x.n_ops, 0U, fx_plan_take, &b->pool);
    if (!p->x.log) { why = TRJITT_FISSION_BAIL_TAPE; goto done; }
    if (b->code && s->memos) p->x.fn = fx_jit_tape(b->code, &p->x);
    if (p->x.fn) p->memo = fx_memo_plan(b->code, &p->x, 0U, fx_plan_take, &b->pool);
    if (b->debug && p->memo) fprintf(stderr, "fission: with a memo: %u of %u guards and calls can be left out, on %u words of %u units; %u values kept\n", p->memo->n_skip, p->memo->n_guards, p->memo->n_pieces, p->memo->n_units, p->memo->n_saved);
    why = 0U;
done:
    free(t); free(fv); free(ones); free(none); free(idx);
    return why;
}

/* ---- several paths as one ----
 *
 * Two recordings of one structure do the same until a comparison comes out differently. A tree has their common
 * beginning once and forks at the guard on which they part (`FissionTree.lean`; `evalTree_leaf`: what a tree
 * gives, the tape on the way to its leaf gives). It is made of tapes that the checker has accepted, and before
 * it is compiled it is held against them (`fx_tree_check`): on the way to every leaf stand all operations of the
 * leaf's tape, on the same operands, and no other store. A path that cannot be joined with the others is left
 * out, and tried after the tree. */

typedef struct FxTw {
    const FxTapeX *x;
    uint16_t *num;              /* what each of its operations is in the tree */
    uint16_t *cmap;             /* and each of its constants */
    uint32_t  i, path, by;      /* the next operation; the path; which of `FxEnv.by` is its limit */
    uint32_t *wait, n_wait;     /* guards it has passed that are not in the tree yet */
    uint8_t  *has;              /* per operation of the tree: it is one of its own */
} FxTw;
typedef struct FxTb {
    TrjittFissionOp *ops; uint32_t n;
    uint64_t *consts; uint32_t nc;
    FxTapeCall *calls; uint32_t n_calls;
    const TrjittSimdProgram *ro[8]; uint32_t n_ro;
    uint32_t *cse, *log; uint32_t n_log;    /* operations by content, and in the order they were entered */
    uint32_t n_fork, n_leaf, path[FX_TREE_PATHS];
    int      bad;
} FxTb;
#define FX_TB_CSE (4U * FX_TREE_OPS)

static uint16_t fx_tw_ref(const FxTw *w, uint16_t r) { return r < w->x->n_consts ? w->cmap[r] : w->num[r - w->x->n_consts]; }
/* Its next operation as the tree has it. */
static TrjittFissionOp fx_tw_op(FxTb *b, const FxTw *w, uint32_t i) {
    TrjittFissionOp o = w->x->ops[i];
    uint16_t *f[4];
    const int n = (o.op == TRJITT_FX_CALLOUT) ? 0 : fx_op_refs(&o, f);
    for (int k = 0; k < n; k++) *f[k] = fx_tw_ref(w, *f[k]);
    o.d = 0U; o.pad = 0U;
    if (o.op == TRJITT_FX_LOAD && o.imm == FX_AT_LIMIT) o.imm = FX_AT_BY(w->by);
    if (o.op == TRJITT_FX_ROLOAD) {
        const TrjittSimdProgram *p = w->x->ro[o.imm];
        uint32_t r = 0U;
        while (r < b->n_ro && b->ro[r] != p) r++;
        if (r == 8U) b->bad = 1; else { if (r == b->n_ro) b->ro[b->n_ro++] = p; o.imm = r; }
    }
    return o;
}
static uint16_t fx_tb_put(FxTb *b, TrjittFissionOp o) {
    if (b->n + 2U >= FX_TREE_OPS || b->nc + b->n + 2U > 0xFFFFU) { b->bad = 1; return 0U; }
    b->ops[b->n] = o;
    return (uint16_t)(b->nc + b->n++);
}
static uint16_t fx_tb_pure(FxTb *b, TrjittFissionOp o) {
    uint64_t w[2];
    memcpy(w, &o, 16U);
    uint64_t h = (w[0] ^ (w[1] * 0x9E3779B97F4A7C15ULL)) * 0xD6E8FEB86659FD93ULL;
    uint32_t at = (uint32_t)((h ^ (h >> 32)) % FX_TB_CSE);
    for (; b->cse[at]; at = (at + 1U) % FX_TB_CSE) if (memcmp(&b->ops[b->cse[at] - 1U], &o, 16U) == 0) return (uint16_t)(b->nc + b->cse[at] - 1U);
    const uint16_t v = fx_tb_put(b, o);
    if (b->bad) return v;
    b->cse[at] = b->n; b->log[b->n_log++] = at;
    return v;
}
static inline int fx_op_is_pure(uint8_t op) { return op == TRJITT_FX_NOP || op == TRJITT_FX_LOAD || op == TRJITT_FX_LOADX || fx_op_is_unary(op) || fx_op_is_binary(op); }
/* Operations that belong together from operation `i` on. */
static uint32_t fx_tw_unit(const FxTw *w, uint32_t i) {
    const TrjittFissionOp *o = w->x->ops;
    uint32_t n = 1U;
    if (o[i].op == TRJITT_FX_CALLF) return 2U + w->x->calls[o[i].imm].n_out;
    if (o[i].op == TRJITT_FX_ACCZ) while (i + n < w->x->n_ops && o[i + n - 1U].op != TRJITT_FX_ACCEQ) n++;
    return n;
}
/* Do both do the same thing next? */
static int fx_tw_same(FxTb *b, const FxTw *p, const FxTw *q) {
    const uint32_t n = fx_tw_unit(p, p->i);
    if (q->i >= q->x->n_ops || fx_tw_unit(q, q->i) != n) return 0;
    const TrjittFissionOp *o = &p->x->ops[p->i], *r = &q->x->ops[q->i];
    if (o->op == TRJITT_FX_CALLF && r->op == TRJITT_FX_CALLF) {
        const FxTapeCall *c = &p->x->calls[o->imm], *d = &q->x->calls[r->imm];
        if (c->n_in != d->n_in || c->n_out != d->n_out || memcmp(&((const FxShapeCall *)c->ctx)->c, &((const FxShapeCall *)d->ctx)->c, sizeof(FxCall)) != 0) return 0;
        for (uint32_t j = 0U; j < 5U; j++) if (fx_tw_ref(p, c->reg[j]) != fx_tw_ref(q, d->reg[j])) return 0;
        for (uint32_t j = 0U; j < c->n_in; j++) if (fx_tw_ref(p, c->in[j]) != fx_tw_ref(q, d->in[j])) return 0;
        return 1;
    }
    for (uint32_t k = 0U; k < n; k++) {
        const TrjittFissionOp x = fx_tw_op(b, p, p->i + k), y = fx_tw_op(b, q, q->i + k);
        if (memcmp(&x, &y, sizeof(x)) != 0) return 0;
    }
    return 1;
}
/* `p`'s next unit into the tree. */
static uint16_t fx_tb_unit(FxTb *b, const FxTw *p) {
    const uint32_t n = fx_tw_unit(p, p->i);
    uint16_t v = 0U;
    for (uint32_t k = 0U; k < n && !b->bad; k++) {
        TrjittFissionOp o = fx_tw_op(b, p, p->i + k);
        if (o.op == TRJITT_FX_CALLF) {
            const FxTapeCall *c = &p->x->calls[o.imm];
            FxTapeCall *d = &b->calls[b->n_calls];
            *d = *c;
            for (uint32_t j = 0U; j < 5U; j++) d->reg[j] = fx_tw_ref(p, c->reg[j]);
            for (uint32_t j = 0U; j < c->n_in; j++) d->in[j] = fx_tw_ref(p, c->in[j]);
        }
        if (o.op == TRJITT_FX_CALLF || o.op == TRJITT_FX_CALLOUT) { o.imm = b->n_calls; b->n_calls += k + 1U == n; }
        const uint16_t at = fx_tb_put(b, o);
        if (!k) v = at;
    }
    return v;
}
static void fx_tw_is(const FxTb *b, FxTw *p, uint32_t i, uint16_t v) { p->num[i] = v; if (v >= b->nc) p->has[v - b->nc] = 1U; }
static void fx_tw_step(const FxTb *b, FxTw *p, uint16_t v) {
    const uint32_t n = fx_tw_unit(p, p->i);
    for (uint32_t k = 0U; k < n; k++) fx_tw_is(b, p, p->i + k, (uint16_t)(v + k));
    p->i += n;
}
/* A guard of `q`, waiting or next, that says the same as `g` (1), the opposite (2), or that the value `g` finds to be one
 * constant is another (3); 0: it has none. `at`: its operation. */
static int fx_tw_guard(FxTb *b, const FxTw *q, const TrjittFissionOp *g, uint32_t *at) {
    int excl = 0;
    for (uint32_t k = 0U; k <= q->n_wait; k++) {
        const uint32_t i = k < q->n_wait ? q->wait[k] : q->i;
        if (i >= q->x->n_ops || q->x->ops[i].op != TRJITT_FX_GUARD) continue;
        const TrjittFissionOp r = fx_tw_op(b, q, i);
        if (r.a == g->a) { *at = i; return r.aux == g->aux ? 1 : 2; }
        if (excl || r.a < b->nc || g->a < b->nc || !g->aux || !r.aux) continue;
        const TrjittFissionOp *x = &b->ops[g->a - b->nc], *y = &b->ops[r.a - b->nc];
        if (x->op == TRJITT_FX_EQ && y->op == TRJITT_FX_EQ && x->a == y->a && x->b < b->nc && y->b < b->nc && x->b != y->b) { *at = i; excl = 3; }
    }
    return excl;
}
/* Guard `i` of `p` is operation `v` of the tree. */
static void fx_tw_passed(const FxTb *b, FxTw *p, uint32_t i, uint16_t v) {
    fx_tw_is(b, p, i, v);
    if (i == p->i) { p->i++; return; }
    uint32_t m = 0U;
    for (uint32_t k = 0U; k < p->n_wait; k++) if (p->wait[k] != i) p->wait[m++] = p->wait[k];
    p->n_wait = m;
}

static void fx_tb_build(FxTb *b, FxTw **w, uint32_t n);
/* The paths part at guard `i` of `p`: `side[k]` is what `fx_tw_guard` says of `w[k]` (0: it is left out), `at[k]` its guard. */
static void fx_tb_part(FxTb *b, FxTw **w, uint32_t *n, const TrjittFissionOp *g, const int *side, const uint32_t *at) {
    FxTw *with[FX_TREE_PATHS], *other[FX_TREE_PATHS];
    uint32_t nw = 0U, no = 0U;
    const uint32_t f = b->n_fork++;
    const uint16_t v = fx_tb_put(b, (TrjittFissionOp){ .op = FX_OP_FORK, .aux = g->aux ? 1U : 0U, .a = g->a, .imm = f });
    for (uint32_t k = 0U; k < *n; k++) if (side[k] == 1) { fx_tw_passed(b, w[k], at[k], v); with[nw++] = w[k]; }
    const uint32_t mark = b->n_log;
    fx_tb_build(b, with, nw);
    if (b->bad) return;
    /* what the first side computed is not there on the second */
    while (b->n_log > mark) b->cse[b->log[--b->n_log]] = 0U;
    const uint16_t e = fx_tb_put(b, (TrjittFissionOp){ .op = FX_OP_ELSE, .imm = f });
    for (uint32_t k = 0U; k < *n; k++) if (side[k] > 1) { if (side[k] == 2) fx_tw_passed(b, w[k], at[k], e); other[no++] = w[k]; }
    for (uint32_t k = 0U; k < no; k++) w[k] = other[k];
    *n = no;
}

/* The tree of the paths `w[0 .. n)`, which have done the same so far. Values are computed where a path has them; a
 * guard is free to come later than its value, but it has to come before the path ends. */
static void fx_tb_build(FxTb *b, FxTw **w, uint32_t n) {
    while (n && !b->bad) {
        if (n == 1U) while (w[0]->n_wait && !b->bad) { const uint32_t i = w[0]->wait[0]; fx_tw_passed(b, w[0], i, fx_tb_pure(b, fx_tw_op(b, w[0], i))); }
        for (uint32_t k = 0U; k < n; k++) {
            FxTw *p = w[k];
            while (p->i < p->x->n_ops && fx_op_is_pure(p->x->ops[p->i].op) && !b->bad) { const uint16_t v = fx_tb_pure(b, fx_tw_op(b, p, p->i)); fx_tw_is(b, p, p->i++, v); }
        }
        if (b->bad) return;
        FxTw *p = w[0];
        if (n == 1U) {
            if (p->i == p->x->n_ops) {
                b->path[b->n_leaf] = p->path;
                (void)fx_tb_put(b, (TrjittFissionOp){ .op = FX_OP_END, .imm = b->n_leaf++ });
                return;
            }
            fx_tw_step(b, p, p->x->ops[p->i].op == TRJITT_FX_GUARD ? fx_tb_pure(b, fx_tw_op(b, p, p->i)) : fx_tb_unit(b, p));
            continue;
        }
        /* Whose guard, waiting or next, settles something for all of them? */
        int side[FX_TREE_PATHS], done = 0;
        uint32_t at[FX_TREE_PATHS];
        for (uint32_t l = 0U; l < n && !done; l++) for (uint32_t q = 0U; q <= w[l]->n_wait && !done; q++) {
            const uint32_t i = q < w[l]->n_wait ? w[l]->wait[q] : w[l]->i;
            if (i >= w[l]->x->n_ops || w[l]->x->ops[i].op != TRJITT_FX_GUARD) continue;
            const TrjittFissionOp g = fx_tw_op(b, w[l], i);
            uint32_t same = 0U, part = 0U, lacks = 0U;
            for (uint32_t k = 0U; k < n; k++) {
                if (k == l) { side[k] = 1; at[k] = i; same++; continue; }
                side[k] = fx_tw_guard(b, w[k], &g, &at[k]);
                same += side[k] == 1; part += side[k] > 1;
                lacks += side[k] == 0 && g.a >= b->nc && w[k]->has[g.a - b->nc];
            }
            if (same == n) {
                const uint16_t v = fx_tb_pure(b, g);
                for (uint32_t k = 0U; k < n; k++) fx_tw_passed(b, w[k], at[k], v);
                done = 1;
            } else if (same + part == n && g.a >= b->nc && b->n_fork < FX_TREE_FORKS) { fx_tb_part(b, w, &n, &g, side, at); done = 1; }
            else if (q == w[l]->n_wait && same + part + lacks == n && !part) {
                /* the others have the value and ask nothing of it: this one asks later */
                for (uint32_t k = 0U; k < n; k++) if (side[k] == 1 && at[k] == w[k]->i) w[k]->wait[w[k]->n_wait++] = w[k]->i++;
                done = 1;
            }
        }
        if (done) continue;
        /* or is the next thing the same for all? Then it is no guard. */
        uint32_t best = 0U, most = 0U;
        for (uint32_t l = 0U; l < n; l++) {
            if (w[l]->i >= w[l]->x->n_ops) continue;
            uint32_t same = 0U;
            for (uint32_t k = 0U; k < n; k++) same += k == l || fx_tw_same(b, w[l], w[k]);
            if (same > most) { most = same; best = l; }
        }
        /* what else there is to do is done without those that do not do it */
        p = w[best];
        const uint8_t op = p->x->ops[p->i].op;
        const int ends = op == TRJITT_FX_OUT || op == TRJITT_FX_STORE || op == TRJITT_FX_STOREX;
        FxTw *with[FX_TREE_PATHS];
        uint32_t nw = 0U;
        for (uint32_t k = 0U; k < n; k++) if (k == best || (!ends && fx_tw_same(b, p, w[k]))) with[nw++] = w[k];
        if (nw == n) { const uint16_t v = fx_tb_unit(b, p); for (uint32_t k = 0U; k < n; k++) fx_tw_step(b, w[k], v); }
        for (uint32_t k = 0U; k < nw; k++) w[k] = with[k];
        n = nw;
        if (op == TRJITT_FX_GUARD && nw > 1U) n = 1U;       /* nothing settles it for more */
    }
}

/* Is what stands on the way to leaf `leaf` the tape `w->x`? `on`: scratch, a byte per operation of the tree. */
static int fx_tree_check(FxTb *b, const FxTw *w, uint32_t leaf, uint8_t *on) {
    /* the way: from the leaf's END back, over the sides of forks that were left */
    memset(on, 0, b->n);
    uint32_t end = 0U, effects = 0U, mine = 0U;
    while (end < b->n && !(b->ops[end].op == FX_OP_END && b->ops[end].imm == leaf)) end++;
    if (end == b->n) return 0;
    for (uint32_t i = end + 1U; i-- > 0U;) {
        on[i] = 1U;
        if (b->ops[i].op != FX_OP_ELSE) continue;
        const uint32_t f = b->ops[i].imm;
        while (i > 0U && !(b->ops[i].op == FX_OP_FORK && b->ops[i].imm == f)) i--;      /* the other side is not on it */
        on[i] = 2U;                                                                    /* and the fork went the other way */
    }
    for (uint32_t i = 0U; i <= end; i++) effects += on[i] && (b->ops[i].op == TRJITT_FX_STORE || b->ops[i].op == TRJITT_FX_STOREX || b->ops[i].op == TRJITT_FX_OUT);
    uint32_t last = 0U;
    for (uint32_t i = 0U; i < w->x->n_ops; i++) {
        const uint32_t at = (uint32_t)w->num[i] - b->nc;
        TrjittFissionOp o = fx_tw_op(b, w, i);
        if (at > end || !on[at]) return 0;
        const TrjittFissionOp *t = &b->ops[at];
        if (o.op == TRJITT_FX_GUARD) {
            if (effects && mine) return 0;
            if (t->op == FX_OP_ELSE) {      /* it failed the fork that this belongs to */
                uint32_t k = at;
                while (k > 0U && !(b->ops[k].op == FX_OP_FORK && b->ops[k].imm == t->imm)) k--;
                if (b->ops[k].a != o.a || (b->ops[k].aux != 0U) == (o.aux != 0U)) return 0;
            } else if (t->a != o.a || (t->aux != 0U) != (o.aux != 0U) || !(t->op == TRJITT_FX_GUARD || (t->op == FX_OP_FORK && on[at] == 1U))) return 0;
            continue;
        }
        if (o.op == TRJITT_FX_CALLF) {
            const FxTapeCall *c = &w->x->calls[w->x->ops[i].imm], *d = &b->calls[t->imm];
            if (t->op != o.op || c->n_in != d->n_in || c->n_out != d->n_out || memcmp(&((const FxShapeCall *)c->ctx)->c, &((const FxShapeCall *)d->ctx)->c, sizeof(FxCall)) != 0) return 0;
            for (uint32_t j = 0U; j < 5U; j++) if (fx_tw_ref(w, c->reg[j]) != d->reg[j]) return 0;
            for (uint32_t j = 0U; j < c->n_in; j++) if (fx_tw_ref(w, c->in[j]) != d->in[j]) return 0;
            continue;
        }
        if (o.op == TRJITT_FX_CALLOUT) { if (t->op != o.op || t->aux != o.aux || i == 0U || w->num[i] != w->num[i - 1U] + 1U) return 0; continue; }
        if (memcmp(t, &o, sizeof(o)) != 0) return 0;
        if (o.op >= TRJITT_FX_ACCZ && o.op <= TRJITT_FX_ACCEQ && o.op != TRJITT_FX_ACCZ && w->num[i] != w->num[i - 1U] + 1U) return 0;
        if (o.op == TRJITT_FX_STORE || o.op == TRJITT_FX_STOREX || o.op == TRJITT_FX_OUT) { if (mine && at <= last) return 0; last = at; mine++; }
    }
    return mine == effects;
}

/* The tree of path `pi`, which was just recorded, and the published ones of its structure; NULL when there is
 * nothing to join or no code generator. */
static const FxTree *fx_tree_of(TrjittPathStore *s, uint32_t pi) {
    TrjittFissionBatch *b = &s->b;
    const FxKin *k = fx_kin_at(s, s->kept[pi].kin);
    if (!b->code || !s->kept[pi].x.fn || !fx_join_room(s)) return NULL;
    FxTw w[FX_TREE_PATHS];
    uint32_t n = 0U, total = 0U, consts = 0U, calls = 0U;
    memset(w, 0, sizeof(w));
    for (uint32_t i = 0U; i <= FX_KIN_PATHS && n < FX_TREE_PATHS; i++) {
        const uint32_t at = i ? __atomic_load_n(&k->path[i - 1U], __ATOMIC_ACQUIRE) : pi + 1U;
        if (!at || (i && s->kept[at - 1U].state != 1U) || !s->kept[at - 1U].x.fn) continue;
        const FxKept *p = &s->kept[at - 1U];
        if (total + p->x.n_ops > FX_TREE_OPS / 2U) continue;
        w[n++] = (FxTw){ .x = &p->x, .path = at - 1U, .by = (p->err.kind == TRJITT_SIM_OK) ? 0U : 1U + p->err.ix_index };
        total += p->x.n_ops; consts += p->x.n_consts; calls += p->x.n_calls;
    }
    if (n < 2U) return NULL;
    const FxTree *tree = NULL;
    FxTb t;
    memset(&t, 0, sizeof(t));
    t.ops = (TrjittFissionOp *)calloc(FX_TREE_OPS, sizeof(TrjittFissionOp)); t.consts = (uint64_t *)malloc(((size_t)consts + 1U) * 8U);
    t.calls = (FxTapeCall *)calloc((size_t)calls + 1U, sizeof(FxTapeCall));
    t.cse = (uint32_t *)calloc(FX_TB_CSE, 4U); t.log = (uint32_t *)malloc(FX_TREE_OPS * 4U);
    uint16_t *maps = (uint16_t *)calloc((size_t)total + consts + 1U, 2U), *at = maps;
    uint8_t *on = (uint8_t *)malloc(FX_TREE_OPS), *has = (uint8_t *)calloc(n, FX_TREE_OPS);
    uint32_t *waits = (uint32_t *)malloc((size_t)total * 4U + 4U), *wat = waits;
    if (!has || !waits || !t.ops || !t.consts || !t.calls || !t.cse || !t.log || !maps || !on) goto done;
    /* one table of constants; it is small, and this is done once a path */
    for (uint32_t i = 0U; i < n; i++) {
        w[i].has = has + (size_t)i * FX_TREE_OPS; w[i].wait = wat; wat += w[i].x->n_ops;
        w[i].num = at; at += w[i].x->n_ops; w[i].cmap = at; at += w[i].x->n_consts;
        for (uint32_t c = 0U; c < w[i].x->n_consts; c++) {
            uint32_t q = 0U;
            while (q < t.nc && t.consts[q] != w[i].x->consts[c]) q++;
            if (q == t.nc) t.consts[t.nc++] = w[i].x->consts[c];
            w[i].cmap[c] = (uint16_t)q;
        }
    }
    if (t.nc > 0x7FFFU) goto done;
    FxTw *order[FX_TREE_PATHS];
    for (uint32_t i = 0U; i < n; i++) order[i] = &w[i];
    fx_tb_build(&t, order, n);
    if (t.bad || t.n_leaf < 2U) goto done;
    for (uint32_t l = 0U; l < t.n_leaf; l++) {
        uint32_t i = 0U;
        while (w[i].path != t.path[l]) i++;
        if (!fx_tree_check(&t, &w[i], l, on)) { if (b->debug) fprintf(stderr, "fission: a tree is not made of its paths\n"); goto done; }
    }
    FxTapeX x;
    memset(&x, 0, sizeof(x));
    x.kind = FX_TAPE_PATH; x.n_consts = t.nc; x.n_ops = t.n; x.ops = t.ops; x.consts = t.consts; x.calls = t.calls; x.n_calls = t.n_calls; x.ro = t.ro;
    x.call = s->kept[pi].x.call;
    const FxTapeFn fn = fx_jit_tape(b->code, &x);
    const FxLog *log = fn ? fx_log_of(t.ops, t.n, t.n_leaf, fx_plan_take, &b->pool) : NULL;
    FxTree *r = log ? (FxTree *)fx_zalloc(&b->pool, sizeof(FxTree)) : NULL;
    if (r) { r->fn = fn; r->log = log; r->memo = fx_memo_plan(b->code, &x, t.n_leaf, fx_plan_take, &b->pool); r->n = t.n_leaf; memcpy(r->path, t.path, sizeof(r->path)); for (uint32_t i = 0U; i < r->n; i++) if (s->kept[r->path[i]].n_inner > r->n_inner) r->n_inner = s->kept[r->path[i]].n_inner; tree = r; }
    if (b->debug) fprintf(stderr, "fission: a tree of %u of %u paths: %u operations of %u, %u forks%s\n", t.n_leaf, n, t.n, total, t.n_fork, fn ? "" : ", no code");
done:
    free(t.ops); free(t.consts); free(t.calls); free(t.cse); free(t.log); free(maps); free(on); free(has); free(waits);
    return tree;
}

/* ---- kept paths as proved code ---- */

/* How long the memory of every slot is. */
static void fx_slot_lens(const TrjittSimTx *tx, const TrjittPathAccount *ac, uint64_t len[FX_SLOTS]) {
    memset(len, 0, FX_SLOTS * sizeof(*len));
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) len[a] = 8ULL + ac[a].data_len;
    len[FX_SLOT_KEYS] = 32ULL * tx->static_accounts_len;
    len[FX_SLOT_CLOCK] = sizeof(FxEnv);
    for (uint32_t i = 0U; i < tx->instructions_len; i++) len[FX_SLOT_IX + i] = tx->instructions[i].data_len;
}

/* The code of `n` paths as one, or NULL. */
static const FxProved *fx_prove_code(TrjittPathStore *s, const uint32_t *path, uint32_t n, const TrjittSimTx *tx, const TrjittPathAccount *ac, uint32_t *joined, FxCallee *of) {
    const FxTapeX *x[FX_TREE_PATHS];
    const uint8_t (*ro[FX_TREE_PATHS])[32];
    uint64_t len[FX_SLOTS], words = 0ULL;
    char why[128];
    for (uint32_t i = 0U; i < n; i++) { x[i] = &s->kept[path[i]].x; ro[i] = s->kept[path[i]].ro; }
    uint64_t *w = fx_lower_paths(s->prover, x, ro, n, ac, tx->static_accounts_len, &words, why, of);
    if (!w) { if (s->b.debug) fprintf(stderr, "fission: no proved code for path %u and %u others: %s\n", path[0], n - 1U, why); return NULL; }
    fx_slot_lens(tx, ac, len);
    const FxProved *c = fx_proved_load(s->b.code, w, words, x, n, len, joined, fx_plan_take, &s->b.pool);
    free(w);
    return c;
}

/* Does the code of path `p` hold for the transaction it was recorded from? It may give up where its tape does not: at what a callee does that its copy does not
 * follow. In a store whose code only other processes can run, they find out (`trjitt_path_try`). */
static int fx_code_holds(const TrjittPathStore *s, const FxKept *p, const FxNorm *z, const TrjittSimSnapshot *snap) {
    if (!fx_code_runs(s->b.code)) return 1;
    FxSlots slots;
    FxEnv env;
    memset(&env, 0, sizeof(env));
    if (trjitt_sim_snapshot_get_clock(snap, &env.clock) != 0) return 0;
    env.cu_limit = FX_CU_MAX;
    fx_slots(z, &env, &slots);
    uint64_t left[p->x.log->words];
    const int held = fx_proved_run(p->code, &slots, NULL, NULL, left, s->b.debug != 0);
    if (!held && s->b.debug) fprintf(stderr, "fission: the code does not hold for the transaction it was recorded from\n");
    return held;
}

/* Path `pi`, which was just recorded, and the published ones of its structure as one. */
static const FxTree *fx_join_proved(TrjittPathStore *s, uint32_t pi, const TrjittSimTx *tx, const TrjittPathAccount *ac) {
    const FxKin *k = fx_kin_at(s, s->kept[pi].kin);
    uint32_t path[FX_TREE_PATHS], n = 0U, total = 0U, joined = 0U;
    if (!fx_join_room(s)) return NULL;
    for (uint32_t i = 0U; i <= FX_KIN_PATHS && n < FX_TREE_PATHS; i++) {
        const uint32_t at = i ? __atomic_load_n(&k->path[i - 1U], __ATOMIC_ACQUIRE) : pi + 1U;
        if (!at || (i && s->kept[at - 1U].state != 1U) || !s->kept[at - 1U].code) continue;
        if (total + s->kept[at - 1U].x.n_ops > FX_TREE_OPS / 2U) continue;
        total += s->kept[at - 1U].x.n_ops;
        path[n++] = at - 1U;
    }
    if (n < 2U) return NULL;
    const FxProved *c = fx_prove_code(s, path, n, tx, ac, &joined, NULL);
    if (!c || (joined & (joined - 1U)) == 0U) return NULL;
    FxTree *r = (FxTree *)fx_zalloc(&s->b.pool, sizeof(FxTree));
    if (!r) return NULL;
    r->code = c; r->n = n;
    for (uint32_t i = 0U; i < n; i++) {
        r->path[i] = (joined >> i) & 1U ? path[i] : UINT32_MAX;
        if (r->path[i] == UINT32_MAX) continue;
        const FxKept *p = &s->kept[path[i]];
        if (p->n_inner > r->n_inner) r->n_inner = p->n_inner;
        if (p->x.log->words > r->words) r->words = p->x.log->words;
    }
    if (s->b.debug) fprintf(stderr, "fission: %u of %u paths joined as proved code\n", (uint32_t)__builtin_popcount(joined), n);
    return r;
}

/* `again`: there would be a path if a function whose copy cannot be written were followed instead, and from now on it is. */
static int64_t fx_record_once(TrjittPathStore *s, const TrjittSimSnapshot *snap, const TrjittSimTx *whole, const TrjittPathAccount *accts, int *again) {
    *again = 0;
    FxNorm z;
    if (whole && whole->address_table_lookups_len) return -(int64_t)TRJITT_FISSION_BAIL_LOOKUP_TABLE;
    if (!s || !snap || !whole || !accts || !fx_norm(whole, accts, &z, 1)) return -(int64_t)TRJITT_FISSION_BAIL_ALIAS;
    /* recorded with all the units there can be: what it takes is compared with what a transaction has when it runs */
    if (z.tx == &z.own) z.own.cu_limit = FX_CU_MAX;
    const TrjittSimTx *const tx = z.tx;
    const TrjittPathAccount *const ac = z.ac;
    if (s->n_kept == s->cap_kept) return -(int64_t)TRJITT_PATH_BAIL_FULL;
    if (s->shared && (s->n_kin == s->cap_kin || s->arena.cap - s->arena.used < FX_PATH_ROOM || fx_code_room(s->b.code) < FX_PATH_ROOM)) return -(int64_t)TRJITT_PATH_BAIL_FULL;
    const uint64_t t0 = fx_now(), h = fx_kin_hash(tx, ac);
    uint64_t cert_ns = 0ULL, code_ns = 0ULL;
    uint32_t why = TRJITT_FISSION_BAIL_ENGINE, ki, n_hot = 0U;
    int64_t rc = 0;
    const uint32_t n = tx->static_accounts_len;
    uint8_t hot[TRJITT_SIM_MAX_TX_ACCOUNTS][32], req[TRJITT_SIM_MAX_TX_ACCOUNTS][32], fixed[TRJITT_SIM_MAX_TX_ACCOUNTS];
    FxSymAcct sym[TRJITT_SIM_MAX_TX_ACCOUNTS];
    const uint8_t *pmask[64];
    uint8_t *mask = NULL;
    FxRawPath rp;
    fx_lock(&s->mu);
    ki = fx_kin_of(s, h, tx, ac);
    if (ki == UINT32_MAX) ki = fx_kin_new(s, h, tx, ac);
    fx_unlock(&s->mu);
    if (ki == UINT32_MAX) goto done;
    /* everything that can vary is symbolic */
    memset(sym, 0, sizeof(sym));
    for (uint32_t a = 0U; a < n; a++) {
        fixed[a] = (uint8_t)fx_is_fixed(tx, ac, a);
        if (fixed[a]) continue;
        memcpy(hot[n_hot++], tx->static_accounts[a], 32U);
        sym[a].key = 1U;
    }
    size_t bytes = 1U;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) bytes += tx->instructions[k].data_len;
    mask = (uint8_t *)calloc(bytes, 1U);
    if (!mask) goto done;
    size_t at = 0U;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        uint32_t lo, hi;
        fx_param_range(tx, k, &lo, &hi);
        pmask[k] = (hi > lo) ? mask + at : NULL;
        for (uint32_t q = lo; q < hi && q < tx->instructions[k].data_len; q++) mask[at + q] = 1U;
        at += tx->instructions[k].data_len;
    }
    if (!s->slicer) {
        s->slicer = fx_slicer_new(snap);
        if (!s->prover) s->prover = fx_prover_new();
        if (!s->slicer || !s->prover) goto done;
        fx_slicer_set_keep(s->slicer, 1);
        fx_slicer_set_rent(s->slicer, s->b.opt.keep_rent_exempt != 0U);
    } else if (fx_slicer_bind(s->slicer, snap) != 0) goto done;
    fx_slicer_set_division(s->slicer, s->memos != 0);       /* proved code runs the callee's functions itself */
    const FxHotSet hs = { n_hot, (const uint8_t (*)[32])hot };
    if (fx_slicer_set_hot(s->slicer, &hs) != 0) goto done;
    const FxSym all = { pmask, sym };
    if (fx_slice_tx(s->slicer, tx, &s->b.sim, NULL, 0U, (const uint8_t (*)[32])req, fx_requested(tx, req), &all, &rp) != 0) goto done;
    why = rp.bail;
    if (why) goto done;
    const int call = TRJITT_SIM_HOST_CALL_OF(tx->host_rules) != 0U;
    if (call && ((rp.err.kind != TRJITT_SIM_OK && rp.err.kind != TRJITT_SIM_IX_ERR_CUSTOM) || rp.n_inner >= TRJITT_SIM_MAX_INNER_IXS)) { why = TRJITT_PATH_BAIL_CALL; goto done; }
    if (z.tx == &z.own && rp.units + fx_norm_units(&z, &rp.err) > fx_limit_of(whole)) { why = TRJITT_PATH_BAIL_LIMIT; goto done; }
    if (!fx_kin_at(s, ki)->cu_limit) fx_kin_at(s, ki)->cu_limit = rp.cu_limit;       /* before any path of it is published */
    for (uint32_t a = 0U, q = 0U; a < n; a++) {
        if (!fx_tx_writable(tx, a)) continue;
        const uint32_t pi = q++;
        if (!rp.res->post_accounts || pi >= rp.res->post_account_count) continue;
        const TrjittSimAccountPost *pa = &rp.res->post_accounts[pi];
        const uint64_t lam = *ac[a].lamports;
        if ((lam != 0ULL) != (pa->exists && pa->lamports != 0ULL) ||
            (lam && (pa->data_len != ac[a].data_len || memcmp(pa->owner, ac[a].owner, 32U) != 0 || !pa->executable != !ac[a].executable))) { why = TRJITT_FISSION_BAIL_HOT_META; goto done; }
    }
    FxRec rec;
    memset(&rec, 0, sizeof(rec));
    rec.err = rp.err; rec.units = rp.units; rec.fee = rp.fee;
    rec.cu_room = (rp.cu_limit > rp.units) ? rp.cu_limit - rp.units : 0ULL;
    FxPool raw = { NULL, NULL, NULL };
    if (fx_keep_raw(&raw, &rp, &rec.raw) != 0) { fx_pool_free(&raw); why = TRJITT_FISSION_BAIL_TAPE; goto done; }
    FxKept *p = &s->kept[s->n_kept];
    memset(p, 0, sizeof(*p));
    p->err = rp.err; p->fee = rp.fee; p->kin = ki;
    p->n_inner = rp.n_inner; p->ret_len = rp.ret_len; memcpy(p->ret_program, rp.ret_program, 32U);
    for (uint32_t i = 0U; i < rp.n_sinks; i++) if (rp.sinks[i].hot && rp.sinks[i].acct < n) p->wrote[rp.sinks[i].acct >> 6] |= 1ULL << (rp.sinks[i].acct & 63U);
    const FxShape *sh = NULL;
    const uint32_t shapes = s->b.n_shapes;
    why = fx_keep_tape(s, &rec, p, &sh);
    if (s->b.debug) fprintf(stderr, "fission: kept path %u of structure %u: reason %u, %u instructions, %u nodes, %u guards, %u stores; tape of %u operations, %u constants, %zu bytes of code\n",
                            s->n_kept, ki, why, (uint32_t)rp.insns, rec.raw.n_nodes, rec.raw.n_guards, rec.raw.n_sinks, p->x.n_ops, p->x.n_consts, fx_code_bytes(s->b.code));
    fx_pool_free(&raw);
    if (!why && s->b.n_shapes == shapes) for (uint32_t i = 0U; i < s->n_kept && !why; i++) {
        const FxKept *o = &s->kept[i];
        if (o->kin == ki && o->state != 2U && o->x.n_ops == p->x.n_ops && o->x.n_consts == p->x.n_consts && memcmp(o->x.ops, p->x.ops, (size_t)p->x.n_ops * sizeof(TrjittFissionOp)) == 0 &&
            memcmp(o->x.consts, p->x.consts, (size_t)p->x.n_consts * 8U) == 0) why = TRJITT_PATH_BAIL_KNOWN;
    }
    if (why) goto done;
    /* only a path that is proved to do what the programs do is kept */
    const uint64_t t1 = fx_now();
    uint64_t *foot = NULL, n_foot = 0ULL;
    if (fx_cert_path(s->prover, &rp, &p->x, tx, ac, &all, &foot, &n_foot) != 1) why = TRJITT_PATH_BAIL_UNPROVED;
    else {
        uint64_t len[FX_SLOTS], whole[2] = { 0ULL, 0ULL };
        fx_slot_lens(tx, ac, len);
        for (uint32_t a = 0U; a < n; a++) whole[a >> 6] |= (uint64_t)(fixed[a] != 0U) << (a & 63U);
        p->foot = fx_foot_new(foot, n_foot, &p->x, len, whole, fx_plan_take, &s->b.pool);
    }
    free(foot);
    cert_ns = fx_now() - t1;
    if (why) goto done;
    /* and only one with code that is proved to do what the path does */
    {
        const uint64_t t2 = fx_now();
        uint32_t n_ro = 0U, joined = 0U;
        FxCallee of = { .known = 0 };
        const uint32_t one = s->n_kept;
        for (uint32_t i = 0U; i < p->x.n_ops; i++) if (p->x.ops[i].op == TRJITT_FX_ROLOAD && p->x.ops[i].imm >= n_ro) n_ro = p->x.ops[i].imm + 1U;
        uint8_t (*ro)[32] = (uint8_t (*)[32])fx_zalloc(&s->b.pool, (size_t)(n_ro + 1U) * 32U);
        for (uint32_t i = 0U; ro && i < n_ro; i++) for (uint32_t f = 0U; f < rp.cert->n_progs; f++) if (rp.cert->prog[f] == p->x.ro[i]) { memcpy(ro[i], rp.cert->elf_sha256[f], 32U); break; }
        p->ro = (const uint8_t (*)[32])ro;
        p->code = ro ? fx_prove_code(s, &one, 1U, tx, ac, &joined, &of) : NULL;
        code_ns = fx_now() - t2;
        *again = !p->code && of.known && fx_slicer_avoid(s->slicer, of.elf_sha256, of.entry_pc);
        if (!p->code || !fx_code_holds(s, p, &z, snap)) { why = TRJITT_PATH_BAIL_NO_CODE; goto done; }
    }
    rc = (int64_t)s->n_kept;
    p->tree = fx_tree_of(s, s->n_kept);
    { const uint64_t t2 = fx_now(); p->joined = fx_join_proved(s, s->n_kept, tx, ac); code_ns += fx_now() - t2; }
done:
    free(mask);
    fx_lock(&s->mu);
    if (why && *again) rc = -(int64_t)why;
    else if (why) { s->st.n_given_up++; s->st.n_unproved += why == TRJITT_PATH_BAIL_UNPROVED; s->st.n_no_code += why == TRJITT_PATH_BAIL_NO_CODE; rc = -(int64_t)why; }
    else {
        const FxKept *p = &s->kept[s->n_kept];
        s->st.n_native++; s->st.ops += p->x.n_ops; s->st.windows += rp.n_win; s->st.n_recorded++;
        __atomic_store_n(&s->n_kept, s->n_kept + 1U, __ATOMIC_RELEASE);
    }
    s->st.record_ns += fx_now() - t0; s->st.certify_ns += cert_ns; s->st.code_ns += code_ns;
    fx_unlock(&s->mu);
    return rc;
}

int64_t trjitt_path_record(TrjittPathStore *s, const TrjittSimSnapshot *snap, const TrjittSimTx *whole, const TrjittPathAccount *accts) {
    int again;
    int64_t rc;
    do rc = fx_record_once(s, snap, whole, accts, &again); while (rc < 0 && again);      /* a function is new to the slicer once */
    return rc;
}

uint32_t fx_paths_joined(const TrjittPathStore *s) {
    uint32_t n = 0U;
    for (uint32_t i = 0U; i < s->n_kept; i++) n += s->kept[i].joined != NULL;
    return n;
}
void trjitt_path_store_unproved_memos(TrjittPathStore *s) { if (s) s->memos = 1; }

static void *fx_store_zalloc(TrjittPathStore *s, size_t n) {
    if (!s->shared) return calloc(1U, n);
    void *p = fx_arena_take(&s->arena, n, 64U);
    if (p) memset(p, 0, n);
    return p;
}

static TrjittPathStore *fx_store_new(const TrjittSimOptions *sim, uint32_t keep_rent_exempt, uint32_t max_paths, const TrjittPathRegion *r) {
    TrjittPathStore *s;
    if (r) {
        FxArena at = { (uint8_t *)r->data, 0U, r->data_size };
        s = (TrjittPathStore *)fx_arena_take(&at, sizeof(*s), 64U);
        if (!s) return NULL;
        memset(s, 0, sizeof(*s));
        s->shared = 1; s->arena = at;
        s->b.pool.arena = &s->arena;
    } else s = (TrjittPathStore *)calloc(1U, sizeof(*s));
    if (!s) return NULL;
    s->cap_kin = r ? FX_SHARED_KIN : FX_KIN_CHUNK * FX_KIN_CHUNKS;
    TrjittFissionBatch *b = &s->b;
    pthread_mutex_init(&b->shape_mu, NULL);
    if (sim) b->sim = *sim;
    b->sim.collect_logs = 0U; b->sim.collect_inner_ixs = 0U; b->sim.collect_return_data = 0U;
    b->sim.requested_accounts = NULL; b->sim.requested_accounts_len = 0U;
    b->opt.keep_rent_exempt = keep_rent_exempt;
    b->no_exact = fx_own_code();
    b->keep = 1;
    b->debug = getenv("TRJITT_FISSION_DEBUG") != NULL;
    if (r) {
        const void **calls = (const void **)r->calls;
        trjitt_path_attach(calls);
        b->code = fx_code_new_shared(r->code_w, r->code_x, r->code_size, calls, &s->arena);
    } else {
        fx_proved_warm();
        b->code = fx_code_new();
    }
    s->cap_kept = max_paths ? max_paths : 4096U;
    s->kept = (FxKept *)fx_store_zalloc(s, (size_t)s->cap_kept * sizeof(FxKept));
    b->fam = (FxFam *)fx_store_zalloc(s, sizeof(FxFam));
    if (!s->kept || !b->fam || (r && !b->code)) { trjitt_path_store_free(s); return NULL; }
    return s;
}

TrjittPathStore *trjitt_path_store_new(const TrjittSimOptions *sim, uint32_t keep_rent_exempt, uint32_t max_paths) {
    return fx_store_new(sim, keep_rent_exempt, max_paths, NULL);
}
TrjittPathStore *trjitt_path_store_new_shared(const TrjittSimOptions *sim, uint32_t keep_rent_exempt, uint32_t max_paths, const TrjittPathRegion *r) {
    if (!r || !r->data || !r->code_w || !r->code_x || !r->calls) return NULL;
    return fx_store_new(sim, keep_rent_exempt, max_paths, r);
}
void trjitt_path_attach(const void **calls) {
    fx_proved_warm();
    fx_code_calls(calls);
    calls[FX_FN_CALL] = (const void *)(uintptr_t)fx_call_site_native;
}

void trjitt_path_store_free(TrjittPathStore *s) {
    if (!s) return;
    for (uint32_t i = 0U; i < s->n_kin; i++) for (uint32_t a = 0U; a < fx_kin_at(s, i)->tx.static_accounts_len; a++) trjitt_sim_program_release(fx_kin_at(s, i)->acct[a].program);
    fx_slicer_free(s->slicer);
    fx_prover_free(s->prover);
    fx_code_free(s->b.code);
    fx_pool_free(&s->b.pool);
    pthread_mutex_destroy(&s->b.shape_mu);
    if (s->shared) return;
    free(s->b.fam); free(s->kept);
    free(s);
}

void trjitt_path_stats(TrjittPathStore *s, TrjittPathStats *out) {
    if (!s || !out) return;
    fx_lock(&s->mu);
    *out = s->st;
    out->n_structures = s->n_kin; out->n_paths = s->n_kept - s->st.n_dropped;
    fx_unlock(&s->mu);
    for (uint32_t i = 0U; i < FX_STRIPES; i++) {
        out->n_run += __atomic_load_n(&s->stripe[i].n_run, __ATOMIC_RELAXED);
        out->n_held += __atomic_load_n(&s->stripe[i].n_held, __ATOMIC_RELAXED);
        out->n_tried += __atomic_load_n(&s->stripe[i].n_tried, __ATOMIC_RELAXED);
    }
}

uint64_t trjitt_path_abi(void) {
    uint64_t h = 8ULL;      /* version */
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittPathReceipt));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittPathCall));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittPathAccount));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittPathOutcome));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittPathStats));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittSimTx));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittSimCompiledIx));
    h = TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittSimClock));
    return TRJITT_FISSION_ABI_STEP(h, sizeof(TrjittSimOptions));
}
