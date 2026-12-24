/* SPDX-License-Identifier: Apache-2.0
 * pool_fission_clmm_batch.c
 * Batches of swaps on Orca Whirlpool and Raydium CLMM pools: what the header says, in this order:
 * tick prices, accounts and their images, what a transaction is (`plan_make`, once per transaction, side by side),
 * the pools and the ticks around the price (`pool_get`, `bound_*`), runs of swaps (`flush`), execution in full, and the two loops.
 */
#include "pool_fission_clmm_batch.h"
#include "pool_fission_clmm.h"
#include "pool_fission_internal.h"

#include <math.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

#define WHIRL TRJITT_CLMM_IMAGE_WHIRLPOOL
#define RAY   TRJITT_CLMM_IMAGE_RAYDIUM
#define WHY(x) TRJITT_CLMM_FULL_##x

static const TrjittClmmImage IMAGES[] = {
    { { 0xc4, 0x22, 0xb2, 0x2f, 0x3e, 0xef, 0xe8, 0x6d, 0xd5, 0x58, 0x78, 0xa4, 0xf5, 0x05, 0xb9, 0xc6,
        0x8c, 0x26, 0xe2, 0x41, 0xdc, 0x96, 0xaf, 0x15, 0x73, 0xca, 0x03, 0x2b, 0x24, 0xb8, 0xee, 0x3f }, WHIRL },
    { { 0xe9, 0xae, 0x00, 0xf7, 0xbd, 0xfa, 0x3b, 0x10, 0x45, 0x95, 0xe6, 0x8b, 0x3e, 0x32, 0x8d, 0x10,
        0x80, 0x29, 0xe1, 0x6a, 0xf3, 0xba, 0x4f, 0xb1, 0xf3, 0x96, 0x82, 0x10, 0x17, 0x8f, 0xfc, 0x5c }, RAY },
    { { 0x81, 0x90, 0xd3, 0xf7, 0xce, 0xb6, 0xcb, 0x7a, 0x7a, 0x8d, 0x89, 0x24, 0xbf, 0xf8, 0x9f, 0x9f,
        0x61, 0x1e, 0x15, 0xce, 0x1f, 0x80, 0x6f, 0x2b, 0x62, 0x37, 0xf3, 0x31, 0x1a, 0x98, 0xf6, 0x97 }, TRJITT_CLMM_IMAGE_TOKEN },
    { { 0x15, 0xa2, 0xe6, 0x15, 0xa4, 0x2e, 0x20, 0xf3, 0x17, 0x14, 0xbb, 0xaa, 0xee, 0x43, 0x00, 0x2a,
        0xe6, 0xf1, 0xcd, 0xa2, 0xe8, 0xd7, 0x11, 0x82, 0x43, 0x11, 0x7a, 0xb3, 0xc1, 0x34, 0x2e, 0x2d }, TRJITT_CLMM_IMAGE_TOKEN_2022 },
};
const TrjittClmmImage *trjitt_fission_clmm_images(size_t *count) { if (count) *count = sizeof IMAGES / sizeof IMAGES[0]; return IMAGES; }

const char *trjitt_fission_clmm_full_name(uint32_t why) {
    static const char *const N[TRJITT_CLMM_FULL_COUNT] = { "none", "no swap", "other instructions", "program image", "message",
        "exact output", "token", "pool", "adaptive fee", "rewards", "observation", "tick arrays", "reaches a tick", "fails",
        "user account", "fee payer", "unit limit", "mispredicted" };
    return why < TRJITT_CLMM_FULL_COUNT ? N[why] : "?";
}

static const u8 KEY_WHIRLPOOL[32] = { 14, 3, 104, 95, 142, 144, 144, 83, 228, 88, 18, 28, 102, 245, 167, 106, 237, 199, 112, 106, 161, 28, 130, 248, 170, 149, 42, 143, 43, 120, 121, 169 };
static const u8 KEY_RAYDIUM[32] = { 165, 213, 202, 158, 4, 207, 93, 181, 144, 183, 20, 186, 47, 227, 44, 177, 89, 19, 63, 193, 193, 146, 183, 34, 87, 253, 7, 211, 156, 176, 64, 30 };
static const u8 KEY_TOKEN[32] = { 6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169 };
static const u8 KEY_TOKEN_2022[32] = { 6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252 };
static const u8 KEY_MEMO[32] = { 5, 74, 83, 90, 153, 41, 33, 6, 77, 36, 232, 113, 96, 218, 56, 124, 124, 53, 181, 221, 188, 146, 187, 129, 228, 31, 168, 64, 65, 5, 68, 141 };
static const u8 KEY_BUDGET[32] = { 3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0 };
static const u8 KEY_SYSTEM[32] = { 0 };

static inline u32 r32(const u8 *p) { u32 v; memcpy(&v, p, 4); return v; }
static inline u32 r16(const u8 *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static inline u64 r64(const u8 *p) { u64 v; memcpy(&v, p, 8); return v; }
static inline u128 r128(const u8 *p) { u128 v; memcpy(&v, p, 16); return v; }
static inline void w32(u8 *p, u32 v) { memcpy(p, &v, 4); }
static inline void w64(u8 *p, u64 v) { memcpy(p, &v, 8); }
static inline void w128(u8 *p, u128 v) { memcpy(p, &v, 16); }
static inline int same32(const u8 *a, const u8 *b) { return memcmp(a, b, 32) == 0; }
static inline u128 rd(const u64 w[2]) { return ((u128)w[1] << 64) | w[0]; }
static inline void wr(u64 w[2], u128 v) { w[0] = (u64)v; w[1] = (u64)(v >> 64); }
static u64 now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (u64)t.tv_sec * 1000000000ULL + (u64)t.tv_nsec; }

/* ---- ticks ----------------------------------------------------------------------------------------------
 * sqrt(1.0001^tick) in Q64.64 as each venue computes it: the product of the factors for the bits of |tick|. The factors
 * are the immediates of the two images. */
#define MAX_TICK 443636
#define WHIRL_MAX_LOW 0x35bb7f32a81b33afULL
static const u64 FACTOR_WHIRL_DOWN[19] = {
    0xfffcb933bd6fad37ULL, 0xfff97272373d4132ULL, 0xfff2e50f5f656932ULL, 0xffe5caca7e10e4e6ULL, 0xffcb9843d60f6159ULL,
    0xff973b41fa98c081ULL, 0xff2ea16466c96a38ULL, 0xfe5dee046a99a2a8ULL, 0xfcbe86c7900a88aeULL, 0xf987a7253ac41317ULL,
    0xf3392b0822b70005ULL, 0xe7159475a2c29b74ULL, 0xd097f3bdfd2022b8ULL, 0xa9f746462d870fdfULL, 0x70d869a156d2a1b8ULL,
    0x31be135f97d08fd9ULL, 0x9aa508b5b7a84e1ULL, 0x5d6af8dedb8119ULL, 0x2216e584f5faULL };
static const u64 FACTOR_WHIRL_UP[19][2] = {         /* Q32.96, high word first */
    { 0x1000346d6ULL, 0xff11672ae55ad00fULL }, { 0x100068db8ULL, 0xbac710cb295e9e1bULL }, { 0x1000d1b9cULL, 0x68abe5f76b30fb75ULL },
    { 0x1001a37e4ULL, 0xa234cb0830516e51ULL }, { 0x100347278ULL, 0xab0e92ada25ab460ULL }, { 0x10068efb0ULL, 0xa525480a5d7fdc2ULL },
    { 0x100d20a63ULL, 0xb4173839df9daaa5ULL }, { 0x101a4c11cULL, 0x742dd7729738df5eULL }, { 0x1034c35c3ULL, 0x1f64cfa6dc0d6de4ULL },
    { 0x106a34b78ULL, 0xc8aaffbf81bed5a3ULL }, { 0x10d72a6a4ULL, 0x6ccd8bce9ae771b1ULL }, { 0x11b9a258eULL, 0x63928596dc757faaULL },
    { 0x13a2e2bdaULL, 0x4f8379f3cd17be5ULL }, { 0x181954be6ULL, 0x9e0da8fe77f2ab42ULL }, { 0x244c2655dULL, 0x185a029080252877ULL },
    { 0x525816eebULL, 0x9f935b1c616779e8ULL }, { 0x1a7c8d00b5ULL, 0x51684ff4d31ae065ULL }, { 0x2bd893d0b2dULL, 0xf7c97884590c66cdULL },
    { 0x78278e1e19e44ULL, 0x8cf8b95d2152dccfULL } };
static const u64 FACTOR_RAY[19] = {
    0xfffcb933bd6fb800ULL, 0xfff97272373d4000ULL, 0xfff2e50f5f657000ULL, 0xffe5caca7e10f000ULL, 0xffcb9843d60f7000ULL,
    0xff973b41fa98e800ULL, 0xff2ea16466c9b000ULL, 0xfe5dee046a9a3800ULL, 0xfcbe86c7900bb000ULL, 0xf987a7253ac65800ULL,
    0xf3392b0822bb6000ULL, 0xe7159475a2caf000ULL, 0xd097f3bdfd2f2000ULL, 0xa9f746462d9f8000ULL, 0x70d869a156f31c00ULL,
    0x31be135f97ed3200ULL, 0x9aa508b5b85a500ULL, 0x5d6af8dedc582cULL, 0x2216e584f5faULL };

static inline u128 mul_shift_64(u128 a, u64 b) { return (((u128)(u64)a * b) >> 64) + (u128)(u64)(a >> 64) * b; }
/* a * b / 2^96 of values whose product is below 2^224 */
static u128 mul_shift_96(u128 a, u128 b) {
    const u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
    const u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    const u128 m = (p00 >> 64) + (u64)p01 + (u64)p10;
    const u128 h = p11 + (p01 >> 64) + (p10 >> 64) + (m >> 64);
    return (h << 32) | ((u64)m >> 32);
}
static u128 tick_price(u32 venue, int32_t tick) {
    const u32 t = tick < 0 ? (u32)-tick : (u32)tick;
    u128 r;
    if (venue == WHIRL && tick >= 0) {
        r = (u128)1 << 96;
        for (u32 i = 0; i < 19; i++) if (t >> i & 1U) r = mul_shift_96(r, (u128)FACTOR_WHIRL_UP[i][0] << 64 | FACTOR_WHIRL_UP[i][1]);
        return r >> 32;
    }
    const u64 *f = venue == WHIRL ? FACTOR_WHIRL_DOWN : FACTOR_RAY;
    r = (u128)1 << 64;
    for (u32 i = 0; i < 19; i++) if (t >> i & 1U) r = mul_shift_64(r, f[i]);
    return tick > 0 ? ~(u128)0 / r : r;
}
/* The greatest tick whose price is not above `p`. */
static int32_t price_tick(u32 venue, u128 p) {
    int32_t t = (int32_t)floor(log((double)p * 0x1p-64) * 19999.000050000);      /* 2 / log(1.0001) */
    if (t > MAX_TICK) t = MAX_TICK;
    if (t < -MAX_TICK) t = -MAX_TICK;
    while (t > -MAX_TICK && tick_price(venue, t) > p) t--;
    while (t < MAX_TICK && tick_price(venue, t + 1) <= p) t++;
    return t;
}
void trjitt_fission_clmm_tick_price(uint32_t venue, int32_t tick, uint64_t p[2]) { wr(p, tick_price(venue, tick)); }
int32_t trjitt_fission_clmm_price_tick(uint32_t venue, const uint64_t p[2]) { return price_tick(venue, rd(p)); }
static inline int32_t floor_div(int32_t a, int32_t b) { return a / b - (a % b != 0 && (a < 0) != (b < 0)); }

/* ---- the batch ----------------------------------------------------------------------------------------- */

/* What an account holds at one point of the batch. */
typedef struct Img {
    u8        owner[32];
    u64       lamports, len, rent_epoch;
    const u8 *data;                 /* of `own` and of a predicted image: writable, `cap` bytes */
    u64       cap;
    u8        exec;
} Img;

typedef struct Ticks {              /* a tick array, or an address where one could be */
    u32     ver, pool;              /* read when the account had this version, for this pool */
    u8      known, ok, absent;
    int32_t start;
    u128    bits;                   /* initialized ticks */
} Ticks;

struct Pool;
typedef struct Acct {
    u8    key[32];
    Img   base, own;                /* the snapshot's; what the batch left there, once it did */
    Img  *cur, *done;               /* as the reducer has it; as executions have it (confirmed mode) */
    u32   ver;                      /* changes with every change that is not the reducer's */
    u32   run;                      /* state_only: the run that uses it as a token account */
    u32   pend_run;
    u8    handed, touched, is_vault;/* confirmed: `cur` belongs to an execution; in the window's list */
    u64   pend;                     /* lamports the run may take from it */
    struct Pool *pool;
    Ticks ticks;
} Acct;

#define MAX_ARRAYS 8U
#define MAX_SWAPS 4U
#define MAX_MOVES 4U
typedef struct Swap {
    u8   venue, a_to_b, n_arrays;
    u32  pool, cfg, in, out, vault_in, vault_out, mint_in, mint_out, oracle, authority;
    u32  prog_in, prog_out;         /* the token programs named for the two (Whirlpool v2), or UINT32_MAX */
    u32  arrays[MAX_ARRAYS];
    u64  arrays_sig;
    u64  amount, min_out;
    u128 limit;
    u32  ix;
    u8   v2, prepared;              /* an earlier instruction names the user's token accounts */
} Swap;
typedef struct Move { u32 from, to; u64 amount; } Move;     /* a System transfer */
typedef struct Plan {
    TrjittSimTx  tx;                /* with the addresses of its lookup tables among its own */
    u8           resolved, bad;     /* a malformed message: `tx` is the caller's */
    u8           why;               /* the reason it cannot be reduced alone */
    u8           why_swap;          /* the reason its effect on a pool cannot be predicted */
    u8           n_swaps, n_moves;
    u32         *acct;
    u32          n, units;
    u64          fee;
    Swap         swaps[MAX_SWAPS];
    Move         moves[MAX_MOVES];
} Plan;

typedef struct Reward { u128 growth, emission; u32 off; u8 on; } Reward;
typedef struct Pool {
    u32       acct, venue;
    u64       vers;                 /* sum of the versions of the accounts it was read from */
    u8        ok, why, odd;         /* odd: the tick is not the one of the price */
    u8        dirty, used, native_a, native_b;
    u32       cfg, vault_a, vault_b, mint_a, mint_b, oracle;
    int32_t   spacing, tick;
    TrjittClmmInterval iv;          /* rates and price limits */
    TrjittClmmPool p;
    u64       vault0_a, vault0_b;   /* as last written to the accounts */
    u8        stale;                /* Whirlpool: the time of the rewards moves with the next swap */
    u8        due, noted;           /* Raydium: the next swap that changes the tick notes the one before (`noted`: it has) */
    int32_t   note;
    Reward    rew[3];
    u8        oracle_key[32], have_oracle;
    struct { int32_t start; u8 key[32]; } pda[16]; u32 n_pda, next_pda;
    struct Pool *next;
} Pool;

typedef struct Post { Img img; u32 pos; } Post;     /* one account an execution changed; img.data in the thread's memory */
typedef struct Exec {
    int      rc;
    TrjittSimErr err; u32 tag; u64 units, fee;
    Post    *post; u32 n_post;
} Exec;

typedef struct Chunk { struct Chunk *next; size_t cap, used; u8 mem[]; } Chunk;
typedef struct Mem { Chunk *first, *cur; } Mem;

#define RUN_MAX 256U
struct TrjittClmmBatch {
    const TrjittSimSnapshot *snap;
    const TrjittSimTx       *txs;
    size_t                   n;
    TrjittClmmOptions        opt;
    TrjittSimClock           clock;
    u64                      rent0;
    u8                       have_whirl, have_ray, have_token, have_token22;
    Acct                    *accts; u32 n_accts, cap_accts;
    u32                     *table; u32 mask;
    Plan                    *plans; u32 *ids; size_t *id_at;
    TrjittClmmTxResult      *res;
    TrjittClmmStats          st;
    TrjittSimAccountUpdate  *changed; size_t n_changed;
    Pool                    *pools;
    /* the open run */
    u32                      run_id, n_run, run_pool;
    u32                      run[RUN_MAX];
    const Swap              *ref[RUN_MAX];
    TrjittClmmSwap           sw[RUN_MAX];
    TrjittClmmFill           fill[RUN_MAX];
    /* threads */
    u32                      n_threads, n_started;
    pthread_t               *th;
    pthread_mutex_t          mu; pthread_cond_t go, idle;
    u64                      gen; u32 working; int quit;
    void                   (*job)(struct TrjittClmmBatch *, u32, size_t);
    size_t                   job_n, job_next, job_step;
    TrjittSimWorker        **wk; TrjittSimResult **wres; TrjittFissionRun **wrun; Mem *tmem;
    int                      failed;
    /* confirmed: the window */
    Mem                      wmem;
    size_t                   w0, wn;
    Img                    **use, **aft; Exec *ex; u32 *off; u32 *touched, n_touched;
};

static void *mem_get(Mem *m, size_t n) {
    n = (n + 15U) & ~(size_t)15U;
    while (m->cur && m->cur->cap - m->cur->used < n) { if (!m->cur->next) break; m->cur = m->cur->next; m->cur->used = 0; }
    if (!m->cur || m->cur->cap - m->cur->used < n) {
        const size_t cap = n > (1U << 20) ? n : (1U << 20);
        Chunk *c = (Chunk *)malloc(sizeof(Chunk) + 16U + cap);
        if (!c) return NULL;
        c->cap = cap; c->used = 0; c->next = NULL;
        if (m->cur) m->cur->next = c; else m->first = c;
        m->cur = c;
    }
    void *p = m->cur->mem + m->cur->used;
    m->cur->used += n;
    return (void *)(((uintptr_t)p + 7U) & ~(uintptr_t)7U);
}
static void mem_reset(Mem *m) { m->cur = m->first; if (m->cur) m->cur->used = 0; }
static void mem_free(Mem *m) { for (Chunk *c = m->first; c;) { Chunk *n = c->next; free(c); c = n; } }

/* ---- threads */
static void job_work(TrjittClmmBatch *b, u32 t) {
    for (;;) {
        const size_t i = __atomic_fetch_add(&b->job_next, b->job_step, __ATOMIC_RELAXED);
        if (i >= b->job_n) return;
        for (size_t k = i; k < i + b->job_step && k < b->job_n; k++) b->job(b, t, k);
    }
}
typedef struct ThreadArg { TrjittClmmBatch *b; u32 t; } ThreadArg;
static void *thread_main(void *p) {
    const ThreadArg a = *(ThreadArg *)p;
    free(p);
    u64 seen = 0;
    for (;;) {
        pthread_mutex_lock(&a.b->mu);
        while (a.b->gen == seen && !a.b->quit) pthread_cond_wait(&a.b->go, &a.b->mu);
        seen = a.b->gen;
        const int quit = a.b->quit;
        pthread_mutex_unlock(&a.b->mu);
        if (quit) return NULL;
        job_work(a.b, a.t);
        pthread_mutex_lock(&a.b->mu);
        if (--a.b->working == 0U) pthread_cond_signal(&a.b->idle);
        pthread_mutex_unlock(&a.b->mu);
    }
}
static void side_by_side(TrjittClmmBatch *b, void (*job)(TrjittClmmBatch *, u32, size_t), size_t n, size_t step) {
    b->job = job; b->job_n = n; b->job_next = 0; b->job_step = step;
    if (b->n_started == 0U || n <= step) { job_work(b, 0); return; }
    pthread_mutex_lock(&b->mu);
    b->working = b->n_started; b->gen++;
    pthread_cond_broadcast(&b->go);
    pthread_mutex_unlock(&b->mu);
    job_work(b, 0);
    pthread_mutex_lock(&b->mu);
    while (b->working) pthread_cond_wait(&b->idle, &b->mu);
    pthread_mutex_unlock(&b->mu);
}

/* ---- accounts */
static u32 key_hash(const u8 *k) { u64 h = r64(k) ^ r64(k + 8) * 0x9E3779B97F4A7C15ULL; h ^= h >> 32; h *= 0xD6E8FEB86659FD93ULL; return (u32)(h >> 32); }
/* The number of the account at `key`; several threads may ask at once. UINT32_MAX when there is no room. */
static u32 acct_of(TrjittClmmBatch *b, const u8 *key) {
    u32 mine = UINT32_MAX;
    for (u32 h = key_hash(key) & b->mask;; h = (h + 1U) & b->mask) {
        u32 v = __atomic_load_n(&b->table[h], __ATOMIC_ACQUIRE);
        if (v == 0U) {
            if (mine == UINT32_MAX) {
                mine = __atomic_fetch_add(&b->n_accts, 1U, __ATOMIC_RELAXED);
                if (mine >= b->cap_accts) return UINT32_MAX;
                Acct *a = &b->accts[mine];
                memcpy(a->key, key, 32);
                TrjittSimAccountRef r;
                const u8 *ks[1] = { key };
                trjitt_sim_snapshot_find_accounts(b->snap, ks, 1, &r);
                if (r.owner) {
                    memcpy(a->base.owner, r.owner, 32);
                    a->base.lamports = r.lamports; a->base.len = r.data_len; a->base.data = r.data; a->base.rent_epoch = r.rent_epoch; a->base.exec = r.executable;
                } else a->base.rent_epoch = UINT64_MAX;
                a->cur = a->done = &a->base;
            }
            if (__atomic_compare_exchange_n(&b->table[h], &v, mine + 1U, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return mine;
        }
        if (same32(b->accts[v - 1U].key, key)) return v - 1U;       /* a number taken in vain stays unused */
    }
}
static int img_same(const Img *a, const Img *b) {
    if (a == b) return 1;
    if (a->lamports != b->lamports) return 0;
    if (a->lamports == 0U) return 1;
    return a->len == b->len && a->exec == b->exec && same32(a->owner, b->owner) && (a->data == b->data || a->len == 0U || memcmp(a->data, b->data, a->len) == 0);
}
/* Copy `from` to `to`, whose memory is `own` or comes from `m`. */
static int img_copy(Img *to, const Img *from, Mem *m) {
    u8 *d = (u8 *)to->data;
    u64 cap = to->cap;
    if (m) { d = NULL; cap = from->len; if (cap && !(d = (u8 *)mem_get(m, cap))) return -1; }
    else if (cap < from->len || !d) { free(d); cap = from->len + 8U; d = (u8 *)malloc(cap); if (!d) { to->data = NULL; to->cap = 0; return -1; } }
    if (from->len) memcpy(d, from->data, from->len);
    *to = *from;
    to->data = d; to->cap = cap;
    return 0;
}
/* The account's image for the reducer to write. */
static Img *acct_write(TrjittClmmBatch *b, u32 i) {
    Acct *a = &b->accts[i];
    if (b->opt.state_only) {
        if (a->cur == &a->base) { if (img_copy(&a->own, &a->base, NULL)) { b->failed = 1; return NULL; } a->cur = &a->own; }
        return a->cur;
    }
    if (a->cur == a->done || a->handed) {
        Img *n = (Img *)mem_get(&b->wmem, sizeof(Img));
        if (!n || img_copy(n, a->cur, &b->wmem)) { b->failed = 1; return NULL; }
        a->cur = n; a->handed = 0;
    }
    return a->cur;
}
/* What an execution left, in the mode without predictions. */
static void acct_commit(TrjittClmmBatch *b, u32 i, const Img *img) {
    Acct *a = &b->accts[i];
    if (img_same(a->cur, img)) return;
    if (img_copy(&a->own, img, NULL)) { b->failed = 1; return; }
    a->cur = &a->own;
    a->ver++;
}

/* ---- what a transaction is ----------------------------------------------------------------------------- */

static int is_writable(const TrjittSimTx *t, u32 a) {
    const u32 ns = t->num_required_signatures;
    return a < ns - t->num_readonly_signed || (a >= ns && a < (u32)t->static_accounts_len - t->num_readonly_unsigned);
}

static const u8 IX_SWAP[8] = { 0xf8, 0xc6, 0x9e, 0x91, 0xe1, 0x75, 0x87, 0xc8 };
static const u8 IX_SWAP_V2[8] = { 0x2b, 0x04, 0xed, 0x0b, 0x1a, 0xc9, 0x1e, 0x62 };

/* The swap instruction `ix` of the plan's transaction. Returns 0 or the reason. */
static u8 swap_parse(TrjittClmmBatch *b, const Plan *p, u32 ix, u32 venue, Swap *s) {
    const TrjittSimTx *t = &p->tx;
    const TrjittSimCompiledIx *c = &t->instructions[ix];
    const u8 *d = c->data;
    const u32 na = c->accounts_len;
#define A(k) (p->acct[c->accounts[k]])
#define KEY(k) (t->static_accounts[c->accounts[k]])
#define NEED(cond, why) do { if (!(cond)) return WHY(why); } while (0)
    memset(s, 0, sizeof *s);
    if (c->data_len < 8U) return WHY(NO_SWAP);
    s->v2 = memcmp(d, IX_SWAP_V2, 8) == 0;
    if (!s->v2 && memcmp(d, IX_SWAP, 8) != 0) return WHY(NO_SWAP);
    s->venue = (u8)venue; s->ix = ix; s->prog_in = s->prog_out = UINT32_MAX;
    NEED(c->data_len >= 41U, MESSAGE);
    s->amount = r64(d + 8); s->min_out = r64(d + 16); s->limit = r128(d + 24);
    u32 k_auth, k_pool, k_oracle, writes[16], nw = 0, first, last;
    if (venue == WHIRL) {
        NEED(c->data_len >= 42U && d[40] <= 1U && d[41] <= 1U, MESSAGE);
        NEED(d[40] == 1U, EXACT_OUTPUT);
        s->a_to_b = d[41];
        NEED(na >= (s->v2 ? 15U : 11U), MESSAGE);
        u32 ka, kva, kb, kvb, kt;
        if (s->v2) {
            /* what follows the fixed accounts: nothing, or tick arrays */
            u32 extra = 0;
            NEED(c->data_len >= 43U && d[42] <= 1U, MESSAGE);
            if (d[42]) {
                NEED(c->data_len == 49U && r32(d + 43) == 1U && d[47] == 6U, MESSAGE);
                extra = d[48];
            } else NEED(c->data_len == 43U, MESSAGE);
            NEED(na == 15U + extra && extra <= 3U, MESSAGE);
            s->prog_in = A(s->a_to_b ? 0 : 1); s->prog_out = A(s->a_to_b ? 1 : 0);
            NEED(same32(KEY(2), KEY_MEMO), MESSAGE);
            k_auth = 3; k_pool = 4; ka = 7; kva = 8; kb = 9; kvb = 10; kt = 11; k_oracle = 14;
            s->mint_in = A(s->a_to_b ? 5 : 6); s->mint_out = A(s->a_to_b ? 6 : 5);
        } else {
            NEED(c->data_len == 42U && na == 11U, MESSAGE);
            NEED(same32(KEY(0), KEY_TOKEN), TOKEN);
            k_auth = 1; k_pool = 2; ka = 3; kva = 4; kb = 5; kvb = 6; kt = 7; k_oracle = 10;
            s->mint_in = s->mint_out = UINT32_MAX;
        }
        s->in = A(s->a_to_b ? ka : kb); s->out = A(s->a_to_b ? kb : ka);
        s->vault_in = A(s->a_to_b ? kva : kvb); s->vault_out = A(s->a_to_b ? kvb : kva);
        for (u32 k = 0; k < 3U; k++) { s->arrays[s->n_arrays++] = A(kt + k); writes[nw++] = kt + k; }
        for (u32 k = 15U; k < na; k++) { s->arrays[s->n_arrays++] = A(k); writes[nw++] = k; }
        writes[nw++] = ka; writes[nw++] = kb; writes[nw++] = kva; writes[nw++] = kvb;
        if (s->v2) writes[nw++] = k_oracle;
        first = last = 0;
    } else {
        NEED(c->data_len == 41U && d[40] <= 1U, MESSAGE);
        NEED(d[40] == 1U, EXACT_OUTPUT);
        NEED(na >= (s->v2 ? 14U : 10U), MESSAGE);
        k_auth = 0; k_pool = 2; k_oracle = 7;
        s->cfg = A(1); s->in = A(3); s->out = A(4); s->vault_in = A(5); s->vault_out = A(6);
        NEED(same32(KEY(8), KEY_TOKEN), TOKEN);
        if (s->v2) {
            NEED(same32(KEY(9), KEY_TOKEN_2022) && same32(KEY(10), KEY_MEMO), MESSAGE);
            s->mint_in = A(11); s->mint_out = A(12);
            first = 13;
        } else { s->mint_in = s->mint_out = UINT32_MAX; first = 9; }
        last = na;
        writes[nw++] = 3; writes[nw++] = 4; writes[nw++] = 5; writes[nw++] = 6; writes[nw++] = 7;
    }
    for (u32 k = first; k < last; k++) {
        NEED(s->n_arrays < MAX_ARRAYS && is_writable(t, c->accounts[k]), MESSAGE);
        for (u32 j = 0; j < s->n_arrays; j++) NEED(s->arrays[j] != A(k), MESSAGE);
        s->arrays[s->n_arrays++] = A(k);
    }
    writes[nw++] = k_pool;
    for (u32 k = 0; k < nw; k++) NEED(is_writable(t, c->accounts[writes[k]]), MESSAGE);
    NEED(c->accounts[k_auth] < t->num_required_signatures, MESSAGE);
    s->authority = A(k_auth); s->pool = A(k_pool); s->oracle = A(k_oracle);
    s->arrays_sig = 0x100000001B3ULL + s->v2;       /* what the ticks ahead depend on, besides pool and direction */
    for (u32 k = 0; k < s->n_arrays; k++) s->arrays_sig = (s->arrays_sig ^ s->arrays[k]) * 0x9E3779B97F4A7C15ULL + 1U;
    for (u32 i = 0; i < ix && !s->prepared; i++) {
        const TrjittSimCompiledIx *q = &t->instructions[i];
        for (u32 k = 0; k < q->accounts_len; k++) if (p->acct[q->accounts[k]] == s->in || p->acct[q->accounts[k]] == s->out) s->prepared = 1;
    }
    (void)b;
    return 0;
#undef A
#undef KEY
#undef NEED
}

static void plan_make(TrjittClmmBatch *b, u32 thread, size_t i) {
    (void)thread;
    Plan *p = &b->plans[i];
    const TrjittSimTx *src = &b->txs[i];
    p->tx = *src;
    p->why = p->why_swap = WHY(MESSAGE);
    p->bad = 1;
    if (src->address_table_lookups_len) {
        if (trjitt_sim_tx_resolve(b->snap, src, &p->tx, NULL, NULL) != 0) { p->tx = *src; }
        else p->resolved = 1;
    }
    const TrjittSimTx *t = &p->tx;
    p->acct = b->ids + b->id_at[i];
    p->n = t->static_accounts_len;
    if (!t->static_accounts || p->n > TRJITT_SIM_MAX_TX_ACCOUNTS || p->n > b->id_at[i + 1U] - b->id_at[i]) { p->n = 0; return; }
    for (u32 a = 0; a < p->n; a++) {
        p->acct[a] = acct_of(b, t->static_accounts[a]);
        if (p->acct[a] == UINT32_MAX) { __atomic_store_n(&b->failed, 1, __ATOMIC_RELAXED); p->n = 0; return; }
    }
    if (src->address_table_lookups_len && !p->resolved) return;
    const u32 ns = t->num_required_signatures;
    if (!ns || ns > p->n || t->num_readonly_signed >= ns || t->num_readonly_unsigned > p->n - ns || (t->instructions_len && !t->instructions)) return;

    /* limits and fee, as the engine reads them */
    u32 limit = 0, others = 0, seen = 0;
    u64 price = 0;
    const int host_limits = (t->host_rules & TRJITT_SIM_HOST_LIMITS) != 0;
    int has_limit = 0;
    for (u32 x = 0; x < t->instructions_len; x++) {
        const TrjittSimCompiledIx *c = &t->instructions[x];
        if (c->program_id_index >= p->n || (c->accounts_len && !c->accounts) || (c->data_len && !c->data) || c->accounts_len > TRJITT_SIM_MAX_IX_ACCOUNTS) return;
        for (u32 k = 0; k < c->accounts_len; k++) if (c->accounts[k] >= p->n) return;
        if (!same32(t->static_accounts[c->program_id_index], KEY_BUDGET)) { others++; continue; }
        if (host_limits) continue;
        const u32 tag = c->data_len ? c->data[0] : 0U;
        if (tag < 1U || tag > 4U || c->data_len < (tag == 3U ? 9U : 5U) || (seen >> tag & 1U)) return;
        seen |= 1U << tag;
        if (tag == 1U) { const u32 h = r32(c->data + 1); if (h < 32768U || h > 262144U || h % 1024U) return; }
        if (tag == 2U) { limit = r32(c->data + 1); has_limit = 1; }
        if (tag == 3U) price = r64(c->data + 1);
    }
    if (!has_limit) limit = b->opt.sim.default_cu_limit ? b->opt.sim.default_cu_limit : others == 0U ? 200000U : others >= 7U ? 1400000U : others * 200000U;
    if (host_limits) { limit = t->cu_limit; if (t->heap_bytes < 32768U || t->heap_bytes > 262144U || t->heap_bytes % 1024U) return; }
    p->units = limit > 1400000U ? 1400000U : limit;
    if (b->opt.sim.lamports_per_signature != UINT64_MAX && !(t->host_rules & TRJITT_SIM_HOST_FEE)) {
        const u64 per = b->opt.sim.lamports_per_signature ? b->opt.sim.lamports_per_signature : 5000U;
        const u128 f = (u128)per * ns + (u128)p->units * (price / 1000000U) + ((u128)p->units * (price % 1000000U) + 999999U) / 1000000U;
        p->fee = f >> 64 ? UINT64_MAX : (u64)f;
    }
    p->bad = 0;

    /* the instructions */
    p->why = p->why_swap = 0;
    for (u32 x = 0; x < t->instructions_len; x++) {
        const TrjittSimCompiledIx *c = &t->instructions[x];
        const u8 *prog = t->static_accounts[c->program_id_index];
        if (same32(prog, KEY_BUDGET)) continue;
        if (same32(prog, KEY_SYSTEM)) {
            if (c->data_len == 12U && r32(c->data) == 2U && c->accounts_len == 2U && p->n_moves < MAX_MOVES && c->accounts[0] != c->accounts[1] &&
                c->accounts[0] < ns && is_writable(t, c->accounts[0]) && is_writable(t, c->accounts[1]))
                p->moves[p->n_moves++] = (Move){ p->acct[c->accounts[0]], p->acct[c->accounts[1]], r64(c->data + 4) };
            else p->why = WHY(INSTRUCTIONS);
            continue;
        }
        const u32 venue = same32(prog, KEY_WHIRLPOOL) ? WHIRL : same32(prog, KEY_RAYDIUM) ? RAY : 0U;
        if (!venue) { p->why = WHY(INSTRUCTIONS); continue; }
        if (p->n_swaps == MAX_SWAPS) { p->why = p->why_swap = WHY(INSTRUCTIONS); continue; }
        u8 e = swap_parse(b, p, x, venue, &p->swaps[p->n_swaps]);
        if (e == WHY(NO_SWAP)) {                /* another instruction of the program: it may change the pool */
            p->why = WHY(INSTRUCTIONS); if (!p->why_swap) p->why_swap = WHY(NO_SWAP);
            continue;
        }
        if (!e && !((b->have_token || b->have_token22) && (venue == WHIRL ? b->have_whirl : b->have_ray))) e = WHY(IMAGE);
        if (e) { p->why = e; p->why_swap = e; }
        p->n_swaps++;
    }
    if (p->n_swaps > 1U && !p->why) p->why = WHY(INSTRUCTIONS);
    if (p->n_swaps == 0U && (!p->why || p->why == WHY(INSTRUCTIONS))) p->why = WHY(NO_SWAP);
    if (!p->why && p->units < b->opt.min_units) p->why = WHY(UNITS);
    for (u32 a = 1; a < p->n && !p->why; a++) for (u32 c = 0; c < a; c++) if (p->acct[a] == p->acct[c]) p->why = WHY(MESSAGE);    /* an address named twice */
}

/* ---- pools --------------------------------------------------------------------------------------------- */

static const u8 DISC_WHIRLPOOL[8] = { 0x3f, 0x95, 0xd1, 0x0c, 0xe1, 0x80, 0x63, 0x09 };
static const u8 DISC_TICKS_FIXED[8] = { 0x45, 0x61, 0xbd, 0xbe, 0x6e, 0x07, 0x42, 0xbb };
static const u8 DISC_TICKS_DYNAMIC[8] = { 0x11, 0xd8, 0xf6, 0x8e, 0xe1, 0xc7, 0xda, 0x38 };
static const u8 DISC_RAY_CONFIG[8] = { 0xda, 0xf4, 0x21, 0x68, 0xcb, 0xcb, 0x2b, 0x6f };
static const u8 DISC_RAY_POOL[8] = { 0xf7, 0xed, 0xe3, 0xf5, 0xd7, 0xc3, 0xde, 0x46 };
static const u8 DISC_RAY_TICKS[8] = { 0xc0, 0x9b, 0x55, 0xcd, 0x31, 0xf9, 0x81, 0x2a };
static const u8 DISC_RAY_BITMAP[8] = { 0x3c, 0x96, 0x24, 0xdb, 0x61, 0x80, 0x8b, 0x99 };
static const u8 DISC_RAY_OBSERVATION[8] = { 0x7a, 0xae, 0xc5, 0x35, 0x81, 0x09, 0xa5, 0x84 };

static int all_zero(const u8 *p, size_t n) { u8 x = 0; for (size_t i = 0; i < n; i++) x |= p[i]; return x == 0; }

/* The extensions of a Token-2022 mint or account (`kind` 1 or 2) are ones that let a transfer move the amount and nothing else. */
static int extensions_ok(const Img *a, u32 kind) {
    if (a->len < 166U || a->data[165] != kind) return 0;
    for (u64 at = 166; at < a->len;) {
        if (a->len - at < 4U) return 1;                 /* too short for another */
        const u32 type = r16(a->data + at), n = r16(a->data + at + 2);
        const u8 *v = a->data + at + 4;
        if (type == 0U) return 1;
        if (n > a->len - at - 4U) return 0;
        if (kind == 2U && type != 7U && type != 15U && type != 27U) return 0;               /* immutable owner, hook state, pausable */
        if (kind == 1U) switch (type) {
            case 3: case 4: case 6: case 12: case 18: case 19: case 25: break;      /* close authority, confidential transfers,
                                       state of new accounts, permanent delegate, metadata and its pointer, scaled display */
            case 14: if (n != 64U || !all_zero(v + 32, 32)) return 0; break;        /* a transfer hook, without a program */
            case 26: if (n != 33U || v[32]) return 0; break;                        /* pausable, not paused */
            default: return 0;
        }
        at += 4U + n;
    }
    return 1;
}
/* A mint whose tokens the module moves. */
static int mint_ok(const TrjittClmmBatch *b, const Img *a) {
    if (same32(a->owner, KEY_TOKEN)) return a->len == 82U && b->have_token;
    return same32(a->owner, KEY_TOKEN_2022) && b->have_token22 && a->len > 165U && all_zero(a->data + 82, 83) && extensions_ok(a, 1);
}
/* A token account in use, of `mint`. */
static int token_ok(const TrjittClmmBatch *b, const Img *a, const u8 *mint) {
    if (!a->lamports || a->len < 165U || a->data[108] != 1U || !same32(a->data, mint) || r32(a->data + 109) > 1U) return 0;
    if (same32(a->owner, KEY_TOKEN)) return a->len == 165U && b->have_token;
    return same32(a->owner, KEY_TOKEN_2022) && b->have_token22 && (a->len == 165U || extensions_ok(a, 2));
}
static inline u8 token_native(const Img *a) { return a->data[109] == 1U; }

static int pda_find(const u8 *msg, u32 n, const u8 program[32], u8 out[32]) {
    for (int bump = 255; bump > 0; bump--) { const u8 x = (u8)bump; if (fx_pda_derive(msg, n, &x, program, out)) return 1; }
    return 0;
}
static const u8 *pool_tick_address(Pool *ps, const u8 *pool, int32_t start) {
    for (u32 i = 0; i < ps->n_pda; i++) if (ps->pda[i].start == start) return ps->pda[i].key;
    u8 msg[64]; char num[16];
    u32 at = 16, z = 16, v = start < 0 ? (u32)-start : (u32)start;
    memcpy(msg, "tick_array", 10); memcpy(msg + 10, pool, 32);
    do { num[--at] = (char)('0' + v % 10U); v /= 10U; } while (v);
    if (start < 0) num[--at] = '-';
    memcpy(msg + 42, num + at, z - at);
    const u32 k = ps->n_pda < 16U ? ps->n_pda++ : ps->next_pda++ % 16U;
    ps->pda[k].start = start;
    if (!pda_find(msg, 42U + z - at, KEY_WHIRLPOOL, ps->pda[k].key)) memset(ps->pda[k].key, 0, 32);
    return ps->pda[k].key;
}

static u8 whirl_load(TrjittClmmBatch *b, Pool *ps, const Swap *s) {
    const Acct *a = &b->accts[ps->acct];
    const Img *g = a->cur;
    if (g->lamports == 0U || g->len != 653U || !same32(g->owner, KEY_WHIRLPOOL) || memcmp(g->data, DISC_WHIRLPOOL, 8) != 0) return WHY(POOL);
    const u8 *d = g->data;
    ps->spacing = (int32_t)r16(d + 41);
    if (ps->spacing == 0) return WHY(POOL);
    if (r16(d + 43) != (u32)ps->spacing) return WHY(ADAPTIVE_FEE);
    ps->iv.fee_rate = r16(d + 45);
    if (r16(d + 47) > 10000U) return WHY(POOL);
    ps->iv.protocol_rate = r16(d + 47) * 100U; ps->iv.fund_rate = 0;
    wr(ps->iv.min_price, 4295048016ULL); wr(ps->iv.max_price, (u128)4294886577ULL << 64 | 0x35bb7f32a81b33afULL);
    wr(ps->p.liquidity, r128(d + 49)); wr(ps->p.sqrt_price, r128(d + 65));
    ps->tick = (int32_t)r32(d + 81);
    ps->p.protocol_a = r64(d + 85); ps->p.protocol_b = r64(d + 93);
    ps->p.fund_a = ps->p.fund_b = 0;
    wr(ps->p.growth_a, r128(d + 165)); wr(ps->p.growth_b, r128(d + 245));
    const u32 va = s->a_to_b ? s->vault_in : s->vault_out, vb = s->a_to_b ? s->vault_out : s->vault_in;
    if (!same32(b->accts[va].key, d + 133) || !same32(b->accts[vb].key, d + 213)) return WHY(MESSAGE);
    if (!token_ok(b, b->accts[va].cur, d + 101) || !token_ok(b, b->accts[vb].cur, d + 181)) return WHY(TOKEN);
    ps->vault_a = va; ps->vault_b = vb;
    /* a pool with a fixed fee has no oracle: its address is empty */
    if (!ps->have_oracle) {
        u8 msg[38];
        memcpy(msg, "oracle", 6); memcpy(msg + 6, a->key, 32);
        if (!pda_find(msg, 38, KEY_WHIRLPOOL, ps->oracle_key)) return WHY(POOL);
        ps->have_oracle = 1;
    }
    /* rewards: they grow with time and not with swaps, so with the first swap of a block */
    const u64 last = r64(d + 261), now = (u64)b->clock.unix_timestamp;
    if (now < last) return WHY(POOL);
    ps->stale = now != last;
    const u128 L = rd(ps->p.liquidity);
    for (u32 i = 0; i < 3U; i++) {
        Reward *r = &ps->rew[i];
        const u8 *q = d + 269 + 128U * i;
        r->on = !all_zero(q, 32); r->off = 269U + 128U * i + 112U;
        if (!r->on || !ps->stale) { r->on = 0; continue; }
        r->growth = r128(q + 112); r->emission = r128(q + 96);
        /* growth += seconds * emission / liquidity; a product of more than 128 bits counts as nothing */
        u128 grown;
        if (L && !__builtin_mul_overflow(r->emission, (u128)(now - last), &grown)) r->growth += grown / L;
    }
    return 0;
}

static u8 ray_load(TrjittClmmBatch *b, Pool *ps, const Swap *s) {
    const Img *g = b->accts[ps->acct].cur, *c = b->accts[s->cfg].cur, *o = b->accts[s->oracle].cur;
    if (g->lamports == 0U || g->len != 1544U || !same32(g->owner, KEY_RAYDIUM) || memcmp(g->data, DISC_RAY_POOL, 8) != 0) return WHY(POOL);
    const u8 *d = g->data;
    if (!same32(b->accts[s->cfg].key, d + 9) || !same32(b->accts[s->oracle].key, d + 201)) return WHY(MESSAGE);
    if (c->len != 117U || !same32(c->owner, KEY_RAYDIUM) || memcmp(c->data, DISC_RAY_CONFIG, 8) != 0) return WHY(POOL);
    if (o->len != 4483U || !same32(o->owner, KEY_RAYDIUM) || memcmp(o->data, DISC_RAY_OBSERVATION, 8) != 0 || !same32(o->data + 19, b->accts[ps->acct].key)) return WHY(POOL);
    const u64 now = (u64)b->clock.unix_timestamp;
    if (d[389] != 0U || now <= r64(d + 1080)) return WHY(POOL);         /* some action is switched off; not open yet */
    if (!all_zero(d + 390, 7)) return WHY(POOL);
    if (!all_zero(d + 1096, 448)) return WHY(ADAPTIVE_FEE);
    ps->cfg = s->cfg; ps->oracle = s->oracle;
    ps->spacing = (int32_t)r16(d + 235);
    if (ps->spacing == 0) return WHY(POOL);
    ps->iv.protocol_rate = r32(c->data + 43); ps->iv.fee_rate = r32(c->data + 47); ps->iv.fund_rate = r32(c->data + 53);
    wr(ps->iv.min_price, 4295048016ULL + 1U); wr(ps->iv.max_price, tick_price(RAY, MAX_TICK) - 1U);
    wr(ps->p.liquidity, r128(d + 237)); wr(ps->p.sqrt_price, r128(d + 253));
    ps->tick = (int32_t)r32(d + 269);
    wr(ps->p.growth_a, r128(d + 277)); wr(ps->p.growth_b, r128(d + 293));
    ps->p.protocol_a = r64(d + 309); ps->p.protocol_b = r64(d + 317);
    ps->p.fund_a = r64(d + 1064); ps->p.fund_b = r64(d + 1072);
    const u32 va = s->a_to_b ? s->vault_in : s->vault_out, vb = s->a_to_b ? s->vault_out : s->vault_in;
    if (!same32(b->accts[va].key, d + 137) || !same32(b->accts[vb].key, d + 169)) return WHY(MESSAGE);
    if (!token_ok(b, b->accts[va].cur, d + 73) || !token_ok(b, b->accts[vb].cur, d + 105)) return WHY(TOKEN);
    ps->vault_a = va; ps->vault_b = vb;
    ps->stale = 0;
    /* every reward is up to date */
    for (u32 i = 0; i < 3U; i++) {
        const u8 *q = d + 397 + 169U * i;
        if (all_zero(q + 57, 32)) continue;
        const u64 open = r64(q + 1), end = r64(q + 9), last = r64(q + 17);
        if (now <= open) continue;
        if (last != (now < end ? now : end) || q[0] != (now < end ? 2U : 3U)) return WHY(REWARDS);
    }
    /* the price observation is written when the last one is 15 seconds old */
    const u32 at = r16(o->data + 17);
    if (at >= 100U || o->data[8] != 1U) return WHY(POOL);
    const u32 seen = r32(o->data + 51 + 44U * at);
    if (seen == 0U || (u32)now < seen) return WHY(OBSERVATION);
    ps->due = (u32)now - seen >= 15U; ps->noted = 0;
    return 0;
}

static u64 pool_vers(const TrjittClmmBatch *b, const Pool *ps) {
    u64 v = (u64)b->accts[ps->acct].ver + b->accts[ps->vault_a].ver + b->accts[ps->vault_b].ver;
    if (ps->venue == RAY) v += (u64)b->accts[ps->cfg].ver + b->accts[ps->oracle].ver;
    return v;
}
/* The pool of `s` as it is now. NULL without memory. `ok` or `why` says whether the reducer may have it. */
static Pool *pool_get(TrjittClmmBatch *b, const Swap *s) {
    Acct *a = &b->accts[s->pool];
    Pool *ps = a->pool;
    if (!ps) {
        ps = (Pool *)calloc(1, sizeof *ps);
        if (!ps) { b->failed = 1; return NULL; }
        ps->acct = s->pool; ps->venue = s->venue; ps->next = b->pools; b->pools = ps; a->pool = ps;
    }
    if (ps->venue != s->venue) { ps->ok = 0; ps->why = WHY(POOL); return ps; }
    if (ps->ok && ps->vers == pool_vers(b, ps)) return ps;
    ps->ok = 0; ps->dirty = 0; ps->used = 0;
    ps->why = ps->venue == WHIRL ? whirl_load(b, ps, s) : ray_load(b, ps, s);
    if (ps->why) return ps;
    const Img *va = b->accts[ps->vault_a].cur, *vb = b->accts[ps->vault_b].cur;
    ps->native_a = token_native(va); ps->native_b = token_native(vb);
    ps->p.vault_a = ps->vault0_a = r64(va->data + 64); ps->p.vault_b = ps->vault0_b = r64(vb->data + 64);
    if (ps->tick < -MAX_TICK || ps->tick > MAX_TICK) { ps->why = WHY(POOL); return ps; }
    b->accts[ps->vault_a].is_vault = b->accts[ps->vault_b].is_vault = 1;
    ps->odd = price_tick(ps->venue, rd(ps->p.sqrt_price)) != ps->tick;
    ps->vers = pool_vers(b, ps);
    ps->ok = 1;
    return ps;
}
/* Write what the reducer changed into the accounts. */
static void pool_sync(TrjittClmmBatch *b, Pool *ps) {
    if (!ps->dirty) return;
    Img *g = acct_write(b, ps->acct), *va = acct_write(b, ps->vault_a), *vb = acct_write(b, ps->vault_b);
    if (!g || !va || !vb) return;
    u8 *d = (u8 *)g->data;
    if (ps->venue == WHIRL) {
        w128(d + 65, rd(ps->p.sqrt_price)); w32(d + 81, (u32)ps->tick);
        w64(d + 85, ps->p.protocol_a); w64(d + 93, ps->p.protocol_b);
        w128(d + 165, rd(ps->p.growth_a)); w128(d + 245, rd(ps->p.growth_b));
        if (ps->stale) {
            w64(d + 261, (u64)b->clock.unix_timestamp);
            for (u32 i = 0; i < 3U; i++) if (ps->rew[i].on) w128(d + ps->rew[i].off, ps->rew[i].growth);
            ps->stale = 0;
        }
    } else {
        w128(d + 253, rd(ps->p.sqrt_price)); w32(d + 269, (u32)ps->tick);
        w128(d + 277, rd(ps->p.growth_a)); w128(d + 293, rd(ps->p.growth_b));
        w64(d + 309, ps->p.protocol_a); w64(d + 317, ps->p.protocol_b);
        w64(d + 1064, ps->p.fund_a); w64(d + 1072, ps->p.fund_b);
        Img *o;
        if (ps->noted && (o = acct_write(b, ps->oracle))) {
            u8 *z = (u8 *)o->data;
            const u32 at = r16(z + 17), next = at == 99U ? 0U : at + 1U, now = (u32)b->clock.unix_timestamp;
            const u8 *last = z + 51 + 44U * at;
            const u64 sum = r64(last + 4) + (u64)((int64_t)ps->note * (int64_t)(now - r32(last)));
            w32(z + 51 + 44U * next, now); w64(z + 51 + 44U * next + 4, sum);
            z[17] = (u8)next; z[18] = 0;
            ps->noted = 0;
        }
    }
    w64((u8 *)va->data + 64, ps->p.vault_a); w64((u8 *)vb->data + 64, ps->p.vault_b);
    if (ps->native_a) va->lamports += ps->p.vault_a - ps->vault0_a;
    if (ps->native_b) vb->lamports += ps->p.vault_b - ps->vault0_b;
    ps->vault0_a = ps->p.vault_a; ps->vault0_b = ps->p.vault_b;
    ps->dirty = 0;
}

/* ---- the ticks around the price ------------------------------------------------------------------------ */

static const Ticks *ticks_get(TrjittClmmBatch *b, u32 i, const Pool *ps) {
    const u32 venue = ps->venue;
    const u8 *pool = b->accts[ps->acct].key;
    Acct *a = &b->accts[i];
    Ticks *k = &a->ticks;
    if (k->known && k->ver == a->ver && k->pool == ps->acct) return k;
    const Img *g = a->cur;
    const u8 *d = g->data;
    k->known = 1; k->ver = a->ver; k->pool = ps->acct; k->ok = k->absent = 0; k->bits = 0;
    if (venue == WHIRL) {
        if (g->len == 0U && same32(g->owner, KEY_SYSTEM)) { k->ok = k->absent = 1; return k; }
        if (!same32(g->owner, KEY_WHIRLPOOL) || g->len < 148U) return k;
        k->start = (int32_t)r32(d + 8);
        if (memcmp(d, DISC_TICKS_FIXED, 8) == 0 && g->len == 9988U && same32(d + 9956, pool)) {
            for (u32 t = 0; t < 88U; t++) if (d[12U + 113U * t]) k->bits |= (u128)1 << t;
        } else if (memcmp(d, DISC_TICKS_DYNAMIC, 8) == 0 && same32(d + 12, pool)) k->bits = r128(d + 44);
        else return k;
        k->ok = 1;
    } else {
        if (!same32(g->owner, KEY_RAYDIUM) || g->len != 10240U || memcmp(d, DISC_RAY_TICKS, 8) != 0 || !same32(d + 8, pool)) return k;
        k->start = (int32_t)r32(d + 40);
        for (u32 t = 0; t < 60U; t++) {
            const u8 *q = d + 44U + 168U * t;
            /* liquidity starts or ends there, or limit orders wait there (the amounts after their phase) */
            if (!all_zero(q + 20, 16) || !all_zero(q + 124, 44)) k->bits |= (u128)1 << t;
        }
        k->ok = 1;
    }
    return k;
}
/* Nearest set bit at `from` or below, or at `from` or above, among the first `n`; -1: none. */
static int bit_near(u128 bits, int from, int up, int n) {
    if (up) { if (from < 0) from = 0; for (; from < n; from++) if (bits >> from & 1U) return from; return -1; }
    if (from >= n) from = n - 1;
    for (; from >= 0; from--) if (bits >> from & 1U) return from;
    return -1;
}

/* The tick a swap of `s` heads for, from the pool's tick: the next initialized one in its direction, or where its tick arrays end. */
static u8 bound_whirl(TrjittClmmBatch *b, Pool *ps, const Swap *s, int32_t *out) {
    const u8 *pool = b->accts[ps->acct].key;
    const int32_t sp = ps->spacing, span = 88 * sp, base = floor_div(ps->tick, span) * span;
    int32_t start = base;
    if (!s->a_to_b && ps->tick + sp >= base + span) start += span;
    const Ticks *k[MAX_ARRAYS];
    for (u32 i = 0; i < s->n_arrays; i++) { k[i] = ticks_get(b, s->arrays[i], ps); if (!k[i]->ok) return WHY(TICK_ARRAYS); }
    int found = 0;
    for (int n = 0; n < 3; n++, start += s->a_to_b ? -span : span) {
        if (start + span <= -MAX_TICK || start > MAX_TICK) break;
        u128 bits = 0;
        int have = 0;
        for (u32 i = 0; i < s->n_arrays && !have; i++) if (!k[i]->absent && k[i]->start == start) { have = 1; bits = k[i]->bits; }
        if (!have) {
            const u8 *want = pool_tick_address(ps, pool, start);
            for (u32 i = 0; i < s->n_arrays && !have; i++) have = k[i]->absent && same32(b->accts[s->arrays[i]].key, want);
        }
        if (!have) break;
        found = 1;
        const int at = floor_div(ps->tick - start, sp);
        const int t = bit_near(bits, s->a_to_b ? at : at + 1, !s->a_to_b, 88);
        if (t >= 0) { *out = start + t * sp; return 0; }
        *out = s->a_to_b ? start : start + span - 1;
    }
    if (*out < -MAX_TICK) *out = -MAX_TICK;
    if (*out > MAX_TICK) *out = MAX_TICK;
    return found ? 0 : WHY(TICK_ARRAYS);
}

/* Whether the pool's bitmap, or its extension `ext`, has the tick array in place `slot`; -1: neither says. */
static int ray_slot(const u8 *bitmap, const u8 *ext, int32_t slot) {
    if (slot >= -512 && slot < 512) return bitmap[(slot + 512) >> 3] >> ((slot + 512) & 7) & 1;
    if (!ext || slot >= 512 * 15 || slot < -512 * 15) return -1;
    const u32 k = slot >= 0 ? (u32)slot / 512U - 1U : (u32)(-slot - 1) / 512U - 1U, at = (u32)(slot & 511);
    return ext[40U + (slot < 0 ? 896U : 0U) + 64U * k + (at >> 3)] >> (at & 7U) & 1;
}
static u8 bound_ray(TrjittClmmBatch *b, Pool *ps, const Swap *s, int32_t *out) {
    const u8 *pool = b->accts[ps->acct].key, *bitmap = b->accts[ps->acct].cur->data + 904, *ext = NULL;
    const int32_t sp = ps->spacing, span = 60 * sp;
    const Ticks *k[MAX_ARRAYS];
    u32 n = 0, at = 0;
    for (u32 i = 0; i < s->n_arrays; i++) {
        const Img *g = b->accts[s->arrays[i]].cur;
        if (g->len == 1832U && same32(g->owner, KEY_RAYDIUM) && memcmp(g->data, DISC_RAY_BITMAP, 8) == 0) {
            if (ext || (i == 0U && !s->v2) || !same32(g->data + 8, pool)) return WHY(TICK_ARRAYS);
            ext = g->data;
            continue;
        }
        k[n] = ticks_get(b, s->arrays[i], ps);
        if (!k[n++]->ok) return WHY(TICK_ARRAYS);
    }
    int32_t slot = floor_div(ps->tick, span);           /* the array of the price, then the next ones there are */
    for (int first = 1;; first = 0) {
        if (!first) slot += s->a_to_b ? -1 : 1;
        int is;
        while ((is = ray_slot(bitmap, ext, slot)) == 0) slot += s->a_to_b ? -1 : 1;
        if (is < 0) return WHY(TICK_ARRAYS);
        const int32_t start = slot * span;
        while (at < n && k[at]->start != start) at++;   /* they are taken in the order given */
        if (at == n) return WHY(TICK_ARRAYS);
        const int here = floor_div(ps->tick - start, sp);
        const int t = bit_near(k[at]->bits, s->a_to_b ? here : here + 1, !s->a_to_b, 60);
        if (t >= 0) { *out = start + t * sp; return *out < -MAX_TICK || *out > MAX_TICK ? WHY(TICK_ARRAYS) : 0; }
    }
}

/* The interval for members `[0, n)` of the run from `m` on. With one member: the ticks it heads for. With several: besides, no
 * further than the price can go while all of them see the same tick arrays. Returns how many it covers; 0 with `why`. */
static u32 interval_of(TrjittClmmBatch *b, Pool *ps, u32 m, u32 n, TrjittClmmInterval *iv, u8 *why) {
    u128 lo = 0, hi = ~(u128)0;
    *iv = ps->iv;
    if (n > 1U) {
        const int32_t sp = ps->spacing, span = (ps->venue == WHIRL ? 88 : 60) * sp, s0 = floor_div(ps->tick, span) * span;
        int32_t a = s0, z = s0 + span;
        if (ps->venue == WHIRL) { if (ps->tick + sp >= z) a = z - sp; else z -= sp; }
        if (ps->due) { if (ps->tick > a) a = ps->tick; if (ps->tick + 1 < z) z = ps->tick + 1; }      /* and see the same tick */
        if (a < -MAX_TICK) a = -MAX_TICK;
        if (z > MAX_TICK) z = MAX_TICK;
        lo = tick_price(ps->venue, a); hi = tick_price(ps->venue, z);
    }
    u64 seen[2] = { 0, 0 };
    u32 i = 0;
    for (; i < n; i++) {
        const Swap *s = b->ref[m + i];
        if (seen[s->a_to_b] == s->arrays_sig) continue;
        int32_t t = 0;
        *why = ps->venue == WHIRL ? bound_whirl(b, ps, s, &t) : bound_ray(b, ps, s, &t);
        if (*why) break;
        const u128 p = tick_price(ps->venue, t);
        if (s->a_to_b) { if (p > lo) lo = p; } else if (p < hi) hi = p;
        seen[s->a_to_b] = s->arrays_sig;
    }
    if (lo >= hi) { *why = WHY(TICK); return 0; }
    wr(iv->lo, lo); wr(iv->hi, hi);
    return i;
}

/* ---- runs ---------------------------------------------------------------------------------------------- */

/* The accounts of the swap are those of the pool it is on. */
static u8 swap_fits(TrjittClmmBatch *b, const Pool *ps, const Swap *s) {
    const u32 va = s->a_to_b ? s->vault_in : s->vault_out, vb = s->a_to_b ? s->vault_out : s->vault_in;
    if (va != ps->vault_a || vb != ps->vault_b) return WHY(MESSAGE);
    const u8 *d = b->accts[ps->acct].cur->data;
    if (s->mint_in == UINT32_MAX) {         /* the first kind of swap knows one token program */
        if (!same32(b->accts[va].cur->owner, KEY_TOKEN) || !same32(b->accts[vb].cur->owner, KEY_TOKEN)) return WHY(TOKEN);
    } else {
        const u32 ma = s->a_to_b ? s->mint_in : s->mint_out, mb = s->a_to_b ? s->mint_out : s->mint_in;
        const u32 off = ps->venue == WHIRL ? 101U : 73U, off2 = ps->venue == WHIRL ? 181U : 105U;
        if (!same32(b->accts[ma].key, d + off) || !same32(b->accts[mb].key, d + off2)) return WHY(MESSAGE);
        if (!mint_ok(b, b->accts[ma].cur) || !mint_ok(b, b->accts[mb].cur)) return WHY(TOKEN);
        if (s->prog_in != UINT32_MAX && (!same32(b->accts[s->prog_in].key, b->accts[s->mint_in].cur->owner) ||
                                         !same32(b->accts[s->prog_out].key, b->accts[s->mint_out].cur->owner))) return WHY(MESSAGE);
    }
    if (ps->venue == RAY) return s->cfg == ps->cfg && s->oracle == ps->oracle ? 0 : WHY(MESSAGE);
    const Img *o = b->accts[s->oracle].cur;
    if (!same32(b->accts[s->oracle].key, ps->oracle_key)) return WHY(MESSAGE);
    return o->len == 0U && same32(o->owner, KEY_SYSTEM) ? 0 : WHY(ADAPTIVE_FEE);
}
/* Raydium takes the direction from the vaults. */
static void swap_direction(TrjittClmmBatch *b, Swap *s) {
    const Img *g = b->accts[s->pool].cur;
    if (s->venue == RAY && g->len == 1544U) s->a_to_b = same32(b->accts[s->vault_in].key, g->data + 137);
}
/* The user can pay `amount` and receive, by the accounts as they are. */
static u8 user_check(TrjittClmmBatch *b, const Swap *s) {
    const Img *g = b->accts[s->pool].cur, *in = b->accts[s->in].cur, *out = b->accts[s->out].cur;
    if (g->len != (s->venue == WHIRL ? 653U : 1544U)) return WHY(POOL);
    const u32 off_a = s->venue == WHIRL ? 101U : 73U, off_b = s->venue == WHIRL ? 181U : 105U;
    if (b->accts[s->in].is_vault || b->accts[s->out].is_vault || s->in == s->vault_in || s->out == s->vault_out || s->in == s->out) return WHY(USER);
    if (!token_ok(b, in, g->data + (s->a_to_b ? off_a : off_b)) || !token_ok(b, out, g->data + (s->a_to_b ? off_b : off_a))) return WHY(USER);
    const Img *vi = b->accts[s->vault_in].cur, *vo = b->accts[s->vault_out].cur;
    if (vi->len < 165U || vo->len < 165U || !same32(in->owner, vi->owner) || !same32(out->owner, vo->owner) || token_native(in) != token_native(vi) || token_native(out) != token_native(vo)) return WHY(USER);
    const u8 *auth = b->accts[s->authority].key;
    if (!same32(in->data + 32, auth) || (r32(in->data + 72) == 1U && same32(in->data + 76, auth))) return WHY(USER);
    return r64(in->data + 64) >= s->amount ? 0 : WHY(USER);
}
static int plain(const Img *a) { return a->lamports && a->len == 0U && !a->exec && same32(a->owner, KEY_SYSTEM); }

/* Take fee and transfers of the plan into the open run's account: 0, a reason, or -1 when the run has to be done first. */
static int pay_check(TrjittClmmBatch *b, const Plan *p) {
    u32 from[1 + MAX_MOVES]; u64 take[1 + MAX_MOVES]; u32 n = 0;
    from[n] = p->acct[0]; take[n++] = p->fee;
    for (u32 i = 0; i < p->n_moves; i++) {
        if (!plain(b->accts[p->moves[i].to].cur)) return WHY(PAYER);
        u32 k = 0;
        while (k < n && from[k] != p->moves[i].from) k++;
        if (k == n) { from[n] = p->moves[i].from; take[n++] = 0; }
        if (take[k] + p->moves[i].amount < take[k]) return WHY(PAYER);
        take[k] += p->moves[i].amount;
    }
    for (u32 k = 0; k < n; k++) {
        const Acct *a = &b->accts[from[k]];
        if (!plain(a->cur)) return WHY(PAYER);
        const u64 pend = a->pend_run == b->run_id ? a->pend : 0U, have = a->cur->lamports, keep = b->opt.keep_rent_exempt ? b->rent0 : 0U;
        if (take[k] > have || have - take[k] < keep) return WHY(PAYER);
        if (pend > have - take[k] - keep) return -1;
    }
    for (u32 k = 0; k < n; k++) {
        Acct *a = &b->accts[from[k]];
        if (a->pend_run != b->run_id) { a->pend_run = b->run_id; a->pend = 0; }
        a->pend += take[k];
    }
    return 0;
}
static void pay(TrjittClmmBatch *b, const Plan *p, int ok) {
    Img *g;
    if (p->fee && (g = acct_write(b, p->acct[0]))) g->lamports -= p->fee;
    for (u32 i = 0; ok && i < p->n_moves; i++) {
        if ((g = acct_write(b, p->moves[i].from))) g->lamports -= p->moves[i].amount;
        if ((g = acct_write(b, p->moves[i].to))) g->lamports += p->moves[i].amount;
    }
}
static void credit(TrjittClmmBatch *b, const Swap *s, const TrjittClmmFill *f) {
    Img *in = acct_write(b, s->in), *out = acct_write(b, s->out);
    if (!in || !out) return;
    w64((u8 *)in->data + 64, r64(in->data + 64) - f->paid); w64((u8 *)out->data + 64, r64(out->data + 64) + f->got);
    if (token_native(in)) in->lamports -= f->paid;
    if (token_native(out)) out->lamports += f->got;
}
static void swap_digest(const TrjittClmmBatch *b, const Swap *s, TrjittClmmSwap *w) {
    *w = (TrjittClmmSwap){ .amount = s->amount, .min_out = s->min_out, .a_to_b = s->a_to_b };
    if (s->venue == RAY && w->min_out == 0U) w->min_out = 1;         /* it refuses to give nothing */
    u128 l = s->limit;
    if (l == 0U) l = s->a_to_b ? 4295048016ULL + (s->venue == RAY) : s->venue == RAY ? tick_price(RAY, MAX_TICK) - 1U : (u128)4294886577ULL << 64 | WHIRL_MAX_LOW;
    wr(w->limit, l);
    const Img *out = b->accts[s->out].cur;
    w->balance_out = out->len >= 165U ? r64(out->data + 64) : 0U;
}
/* What the reducer said is what the program does: a fill, or a failure for the minimum. */
static int known_outcome(const Swap *s, const TrjittClmmFill *f) {
    return f->outcome == TRJITT_CLMM_OK || (f->outcome == TRJITT_CLMM_BELOW_MINIMUM && (s->venue == WHIRL || f->got != 0U));
}
static u32 minimum_code(const Swap *s) { return s->venue == WHIRL ? 6036U : 6018U; }

/* Reduce members `[m, m + n)` of the run as far as one call goes: how many, or 0 and the reason the first one cannot be. */
static u32 run_step(TrjittClmmBatch *b, Pool *ps, u32 m, u32 n, u8 *why) {
    for (int again = 0; again < 2; again++) {
        TrjittClmmInterval iv;
        if (again || ps->odd) n = 1;
        const u32 c = interval_of(b, ps, m, n, &iv, why);
        if (c == 0U) { if (n == 1U) return 0; continue; }
        const TrjittClmmPool before = ps->p;
        size_t k = trjitt_fission_clmm_reduce(&iv, &ps->p, b->sw + m, c, b->fill + m);
        b->st.n_runs++;
        if (k == SIZE_MAX) { *why = WHY(POOL); return 0; }
        u32 good = 0;
        while (good < k && known_outcome(b->ref[m + good], &b->fill[m + good])) good++;
        if (good < k) {
            ps->p = before;
            if (good == 0U) { *why = WHY(FAILS); return 0; }
            k = trjitt_fission_clmm_reduce(&iv, &ps->p, b->sw + m, good, b->fill + m);
            b->st.n_runs++;
        }
        if (k == 0U) { *why = WHY(TICK); if (n == 1U) return 0; continue; }
        for (u32 i = 0; i < k && !ps->used; i++) ps->used = b->fill[m + i].outcome == TRJITT_CLMM_OK;
        if (ps->used) ps->dirty = 1;
        if (memcmp(ps->p.sqrt_price, before.sqrt_price, 16) != 0) {
            const u128 p = rd(ps->p.sqrt_price);
            const int32_t t = ps->tick < MAX_TICK && ps->tick > -MAX_TICK && tick_price(ps->venue, ps->tick) <= p && p < tick_price(ps->venue, ps->tick + 1) ? ps->tick : price_tick(ps->venue, p);
            if (ps->due && t != ps->tick) { ps->due = 0; ps->noted = 1; ps->note = ps->tick; }
            ps->tick = t; ps->odd = 0;
        }
        ps->used = 0;
        return (u32)k;
    }
    return 0;
}

/* ---- execution in full --------------------------------------------------------------------------------- */

static void exec_full(TrjittClmmBatch *b, u32 t, size_t i, Img *const *use, Exec *ex, Mem *m) {
    const Plan *p = &b->plans[i];
    const TrjittSimTx *tx = &p->tx;
    TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    size_t ns = 0;
    ex->rc = -1; ex->n_post = 0; ex->tag = 0;
    for (u32 a = 0; a < p->n; a++) {
        const Acct *c = &b->accts[p->acct[a]];
        const Img *g = use[a];
        if (g == &c->base || c->base.exec) continue;
        st[ns++] = (TrjittSimAccountUpdate){ c->key, g->owner, g->lamports, g->data, g->len, g->rent_epoch, g->exec };
    }
    const TrjittSimAccountPost *post = NULL;
    u32 n_post = 0;
    if (b->opt.execute) {
        if (!b->wrun[t] && !(b->wrun[t] = (TrjittFissionRun *)calloc(1, sizeof(TrjittFissionRun)))) return;
        TrjittFissionRun *r = b->wrun[t];
        memset(r, 0, offsetof(TrjittFissionRun, post));
        if (b->opt.execute(b->opt.execute_user, t, i, st, ns, r) != 0) return;
        ex->err = r->err; ex->tag = r->tag; ex->units = r->units_consumed; ex->fee = r->fee_lamports;
        post = r->post; n_post = r->n_post;
    } else {
        if (!b->wk[t] && !(b->wk[t] = trjitt_sim_worker_new(b->snap))) return;
        if (!b->wres[t] && !(b->wres[t] = (TrjittSimResult *)calloc(1, sizeof(TrjittSimResult)))) return;
        u8 want[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
        TrjittSimOptions o = b->opt.sim;
        o.collect_logs = o.collect_inner_ixs = o.collect_return_data = 0;
        u32 nw = 0;
        for (u32 a = 0; a < p->n; a++) if (p->bad || is_writable(tx, a)) memcpy(want[nw++], b->accts[p->acct[a]].key, 32);
        o.requested_accounts = (const uint8_t (*)[32])want; o.requested_accounts_len = nw;
        TrjittSimResult *r = b->wres[t];
        trjitt_sim_result_clear(r);
        if (trjitt_sim_transaction_with_state(b->wk[t], p->bad ? &b->txs[i] : tx, &o, st, ns, r) != 0) return;
        if (r->err.kind == TRJITT_SIM_ERR_ENGINE || r->err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY) return;
        ex->err = r->err; ex->units = r->units_consumed; ex->fee = r->fee_lamports;
        post = r->post_accounts; n_post = r->post_accounts ? r->post_account_count : 0U;
    }
    ex->post = (Post *)mem_get(m, (n_post + 1U) * sizeof(Post));
    if (!ex->post) return;
    u32 at = 0;
    for (u32 k = 0; k < n_post; k++) {
        const TrjittSimAccountPost *q = &post[k];
        u32 tries = 0;
        while (tries < p->n && !same32(b->accts[p->acct[at]].key, q->pubkey)) { at = at + 1U == p->n ? 0U : at + 1U; tries++; }
        if (tries == p->n) return;
        Img g = { .lamports = q->exists ? q->lamports : 0U, .rent_epoch = q->rent_epoch, .exec = q->executable };
        if (g.lamports) { memcpy(g.owner, q->owner, 32); g.len = q->data_len; g.data = q->data; } else g.exec = 0;
        if (img_same(use[at], &g)) continue;
        Post *o = &ex->post[ex->n_post++];
        o->pos = at;
        if (img_copy(&o->img, &g, m)) return;
    }
    ex->rc = 0;
}
static void result_of(TrjittClmmBatch *b, size_t i, const Exec *ex, u32 how, u8 why) {
    b->res[i] = (TrjittClmmTxResult){ .err = ex->err, .tag = ex->tag, .units_consumed = ex->units, .fee_lamports = ex->fee,
                                      .units_known = 1, .how = (u8)how, .why = why };
}

/* ---- without executing what is reduced ----------------------------------------------------------------- */

static void full_now(TrjittClmmBatch *b, size_t i, u8 why) {
    const u64 t0 = now_ns();
    for (Pool *ps = b->pools; ps; ps = ps->next) pool_sync(b, ps);
    const Plan *p = &b->plans[i];
    Img *use[TRJITT_SIM_MAX_TX_ACCOUNTS];
    Exec ex;
    for (u32 a = 0; a < p->n; a++) use[a] = b->accts[p->acct[a]].cur;
    mem_reset(&b->tmem[0]);
    exec_full(b, 0, i, use, &ex, &b->tmem[0]);
    b->st.n_executions++;
    if (ex.rc) { b->failed = 1; return; }
    for (u32 k = 0; k < ex.n_post; k++) acct_commit(b, p->acct[ex.post[k].pos], &ex.post[k].img);
    result_of(b, i, &ex, TRJITT_CLMM_HOW_FULL, why);
    b->st.n_full++; b->st.why[why]++;
    b->st.execute_ns += now_ns() - t0;
}
static void run_flush(TrjittClmmBatch *b) {
    for (u32 m = 0; m < b->n_run && !b->failed;) {
        Pool *ps = pool_get(b, b->ref[m]);
        if (!ps) return;
        u8 why = ps->ok ? 0 : ps->why;
        u32 n = 0, k = 0;
        while (!why && m + n < b->n_run) { const u8 e = swap_fits(b, ps, b->ref[m + n]); if (e) { if (n == 0U) why = e; break; } n++; }
        if (!why) k = run_step(b, ps, m, n, &why);
        for (u32 j = m; j < m + k; j++) {
            const size_t i = b->run[j];
            const Plan *p = &b->plans[i];
            const int ok = b->fill[j].outcome == TRJITT_CLMM_OK;
            if (ok) credit(b, b->ref[j], &b->fill[j]);
            pay(b, p, ok);
            b->res[i] = (TrjittClmmTxResult){ .fee_lamports = p->fee, .how = TRJITT_CLMM_HOW_REDUCED };
            if (!ok) { b->res[i].err = (TrjittSimErr){ TRJITT_SIM_IX_ERR_CUSTOM, b->ref[j]->ix, minimum_code(b->ref[j]) }; b->st.n_failed++; }
            b->st.n_reduced++;
        }
        m += k;
        if (k == 0U) { full_now(b, b->run[m], why); m++; }
    }
    b->n_run = 0;
    b->run_id++;
}
static void loop_state_only(TrjittClmmBatch *b) {
    b->run_id = 1;
    for (size_t i = 0; i < b->n && !b->failed; i++) {
        Plan *p = &b->plans[i];
        Swap *s = &p->swaps[0];
        int e = p->why;
        if (!e) {
            swap_direction(b, s);
            if (b->n_run && (b->run_pool != s->pool || b->n_run == RUN_MAX)) run_flush(b);
            for (int again = 0; again < 2; again++) {
                Acct *in = &b->accts[s->in], *out = &b->accts[s->out];
                if (in->run == b->run_id || out->run == b->run_id) { run_flush(b); continue; }
                e = user_check(b, s);
                if (!e) e = pay_check(b, p);
                if (e >= 0) break;
                run_flush(b);
            }
            if (e < 0) e = WHY(PAYER);
        }
        if (e) { run_flush(b); if (!b->failed) full_now(b, i, (u8)e); continue; }
        b->accts[s->in].run = b->accts[s->out].run = b->run_id;
        b->run_pool = s->pool; b->run[b->n_run] = (u32)i; b->ref[b->n_run] = s;
        swap_digest(b, s, &b->sw[b->n_run++]);
    }
    if (!b->failed) run_flush(b);
    for (Pool *ps = b->pools; ps && !b->failed; ps = ps->next) pool_sync(b, ps);
}

/* ---- predicting, executing side by side, accepting in order ---------------------------------------------- */

/* Leave in `cur` what transaction `i` is expected to leave. 0, or the reason nothing can be said about a pool it changes. */
static u8 predict(TrjittClmmBatch *b, size_t i) {
    Plan *p = &b->plans[i];
    if (p->bad || p->why_swap) return p->bad ? WHY(MESSAGE) : p->why_swap;
    if (!plain(b->accts[p->acct[0]].cur) || b->accts[p->acct[0]].cur->lamports < p->fee) return 0;
    if (p->n_swaps == 0U) {
        /* another program may call one of the two */
        for (u32 a = 0; a < p->n; a++) {
            const Img *g = b->accts[p->acct[a]].cur;
            if (is_writable(&p->tx, a) && (g->len == 653U || g->len == 1544U) && (same32(g->owner, KEY_WHIRLPOOL) || same32(g->owner, KEY_RAYDIUM))) return WHY(NO_SWAP);
        }
        pay(b, p, 0);
        return 0;
    }
    Pool saved[MAX_SWAPS]; Pool *at[MAX_SWAPS];
    TrjittClmmFill f[MAX_SWAPS];
    int ok = 1;
    u8 why = 0;
    u32 k = 0;
    for (; k < p->n_swaps && ok && !why; k++) {
        Swap *s = &p->swaps[k];
        swap_direction(b, s);
        Pool *ps = at[k] = pool_get(b, s);
        if (!ps) return WHY(POOL);
        saved[k] = *ps;
        why = ps->ok ? swap_fits(b, ps, s) : ps->why;
        if (why) break;
        if (p->n_swaps == 1U && !s->prepared && user_check(b, s)) { ok = 0; break; }
        b->n_run = 1; b->ref[0] = s; b->run[0] = (u32)i;
        swap_digest(b, s, &b->sw[0]);
        if (run_step(b, ps, 0, 1, &why) == 0U) { if (why == WHY(FAILS)) { ok = 0; why = 0; } break; }
        f[k] = b->fill[0];
        if (f[k].outcome != TRJITT_CLMM_OK) ok = 0;
    }
    b->n_run = 0;
    for (u32 j = 0; ok && !why && j < p->n_moves; j++) ok = b->accts[p->moves[j].from].cur->lamports >= p->moves[j].amount;
    if (!ok || why) {
        for (u32 j = k; j-- > 0U;) { Pool *next = at[j]->next; *at[j] = saved[j]; at[j]->next = next; }
        if (!why) pay(b, p, 0);
        return why;
    }
    for (u32 j = 0; j < k; j++) pool_sync(b, at[j]);
    if (p->n_swaps == 1U && !p->swaps[0].prepared) credit(b, &p->swaps[0], &f[0]);
    pay(b, p, 1);
    return 0;
}
static void window_exec(TrjittClmmBatch *b, u32 t, size_t k) { exec_full(b, t, b->w0 + k, b->use + b->off[k], &b->ex[k], &b->tmem[t]); }

static void loop_confirmed(TrjittClmmBatch *b) {
    const u32 wmax = b->opt.window;
    u32 w = wmax;
    b->ex = (Exec *)calloc(wmax, sizeof(Exec)); b->off = (u32 *)calloc(wmax + 1U, sizeof(u32));
    b->use = (Img **)malloc((size_t)wmax * TRJITT_SIM_MAX_TX_ACCOUNTS * sizeof(Img *)); b->aft = (Img **)malloc((size_t)wmax * TRJITT_SIM_MAX_TX_ACCOUNTS * sizeof(Img *));
    b->touched = (u32 *)malloc((size_t)wmax * TRJITT_SIM_MAX_TX_ACCOUNTS * sizeof(u32));
    u8 *why = (u8 *)malloc(wmax);
    if (!b->ex || !b->off || !b->use || !b->aft || !b->touched || !why) { b->failed = 1; free(why); return; }
    b->run_id = 1;
    for (b->w0 = 0; b->w0 < b->n && !b->failed;) {
        const u64 t0 = now_ns();
        /* predict */
        b->n_touched = 0;
        size_t n = 0;
        while (n < w && b->w0 + n < b->n && !b->failed) {
            const Plan *p = &b->plans[b->w0 + n];
            const u32 o = b->off[n];
            for (u32 a = 0; a < p->n; a++) {
                Acct *c = &b->accts[p->acct[a]];
                b->use[o + a] = c->cur; c->handed = 1;
                if (!c->touched) { c->touched = 1; b->touched[b->n_touched++] = p->acct[a]; }
            }
            why[n] = predict(b, b->w0 + n);
            for (u32 a = 0; a < p->n; a++) { Acct *c = &b->accts[p->acct[a]]; b->aft[o + a] = c->cur; c->handed = 1; }
            b->off[n + 1U] = o + p->n;
            if (why[n++]) break;
        }
        const u64 t1 = now_ns();
        /* execute */
        for (u32 t = 0; t < b->n_threads; t++) mem_reset(&b->tmem[t]);
        if (!b->failed) side_by_side(b, window_exec, n, 1);
        b->st.n_executions += n;
        const u64 t2 = now_ns();
        /* accept */
        size_t k = 0;
        for (; k < n && !b->failed; k++) {
            const Plan *p = &b->plans[b->w0 + k];
            const Exec *ex = &b->ex[k];
            const u32 o = b->off[k];
            int right = 1;
            for (u32 a = 0; a < p->n && right; a++) right = img_same(b->use[o + a], b->accts[p->acct[a]].done);
            if (!right) break;
            if (ex->rc) { b->failed = 1; break; }
            int as_said = 1;
            u32 q = 0;
            for (u32 a = 0; a < p->n; a++) b->accts[p->acct[a]].handed = 2;     /* 2: not changed by the execution */
            for (; q < ex->n_post; q++) {
                Acct *c = &b->accts[p->acct[ex->post[q].pos]];
                Img *said = b->aft[o + ex->post[q].pos];
                c->handed = 1;
                if (img_same(said, &ex->post[q].img)) { c->done = said; continue; }
                Img *g = (Img *)mem_get(&b->wmem, sizeof(Img));
                if (!g || img_copy(g, &ex->post[q].img, &b->wmem)) { b->failed = 1; break; }
                if (c->pool || c->is_vault) as_said = 0;
                c->done = g;
            }
            for (u32 a = 0; a < p->n; a++) {
                Acct *c = &b->accts[p->acct[a]];
                if (c->handed == 2U && b->aft[o + a] != b->use[o + a] && !img_same(b->aft[o + a], b->use[o + a]) && (c->pool || c->is_vault)) as_said = 0;
                c->handed = 1;
            }
            const int alone = n == 1U;
            result_of(b, b->w0 + k, ex, alone ? TRJITT_CLMM_HOW_FULL : TRJITT_CLMM_HOW_CONFIRMED, why[k]);
            if (alone) { b->st.n_full++; b->st.why[why[k]]++; } else b->st.n_confirmed++;
            if (!why[k] && p->n_swaps) { b->st.n_predicted++; if (!as_said) b->st.n_wrong++; }
        }
        /* go on from what is accepted: it moves into the accounts' own memory */
        for (u32 j = 0; j < b->n_touched; j++) {
            Acct *c = &b->accts[b->touched[j]];
            if (!img_same(c->cur, c->done)) c->ver++;
            if (c->done != &c->base && c->done != &c->own && img_copy(&c->own, c->done, NULL)) b->failed = 1;
            if (c->done != &c->base) c->done = &c->own;
            c->cur = c->done; c->handed = c->touched = 0;
        }
        mem_reset(&b->wmem);
        b->w0 += k;
        if (k == n) w = w * 2U < wmax ? w * 2U : wmax;
        else { w = (u32)k * 2U > b->n_threads ? (u32)k * 2U : b->n_threads; if (w > wmax) w = wmax; }
        b->st.reduce_ns += t1 - t0 + (now_ns() - t2); b->st.execute_ns += t2 - t1;
    }
    free(why);
}

/* ---- the interface --------------------------------------------------------------------------------------- */

static int image_listed(const TrjittClmmOptions *o, const TrjittSimSnapshot *snap, const u8 key[32], u32 kind) {
    const u8 *sha = trjitt_sim_snapshot_program_sha256(snap, key);
    for (u32 i = 0; sha && i < o->n_images; i++) if (o->images[i].kind == kind && same32(o->images[i].elf_sha256, sha)) return 1;
    return 0;
}

void trjitt_fission_clmm_free(TrjittClmmBatch *b) {
    if (!b) return;
    if (b->n_started) {
        pthread_mutex_lock(&b->mu); b->quit = 1; pthread_cond_broadcast(&b->go); pthread_mutex_unlock(&b->mu);
        for (u32 t = 0; t < b->n_started; t++) pthread_join(b->th[t], NULL);
    }
    pthread_mutex_destroy(&b->mu); pthread_cond_destroy(&b->go); pthread_cond_destroy(&b->idle);
    for (u32 t = 0; t < b->n_threads; t++) {
        if (b->wk && b->wk[t]) trjitt_sim_worker_free(b->wk[t]);
        if (b->wres && b->wres[t]) { trjitt_sim_result_clear(b->wres[t]); free(b->wres[t]); }
        if (b->wrun) free(b->wrun[t]);
        if (b->tmem) mem_free(&b->tmem[t]);
    }
    for (size_t i = 0; b->plans && i < b->n; i++) if (b->plans[i].resolved) trjitt_sim_tx_resolve_free(&b->plans[i].tx);
    for (u32 i = 0; b->accts && i < b->n_accts && i < b->cap_accts; i++) free((void *)(uintptr_t)b->accts[i].own.data);
    for (Pool *p = b->pools; p;) { Pool *n = p->next; free(p); p = n; }
    mem_free(&b->wmem);
    free(b->wk); free(b->wres); free(b->wrun); free(b->tmem); free(b->th); free(b->accts); free(b->table); free(b->plans); free(b->ids); free(b->id_at); free(b->res);
    free(b->changed); free(b->use); free(b->aft); free(b->ex); free(b->off); free(b->touched);
    free(b);
}

TrjittClmmBatch *trjitt_fission_clmm_run(const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n, const TrjittClmmOptions *opts) {
    if (!snap || (n && !txs) || n > (1U << 26)) return NULL;
    const u64 t0 = now_ns();
    TrjittClmmBatch *b = (TrjittClmmBatch *)calloc(1, sizeof *b);
    if (!b) return NULL;
    pthread_mutex_init(&b->mu, NULL); pthread_cond_init(&b->go, NULL); pthread_cond_init(&b->idle, NULL);
    if (opts) b->opt = *opts;
    b->snap = snap; b->txs = txs; b->n = n;
    if (b->opt.sim.sig_verify || b->opt.sim.check_blockhash) goto fail;
    if (!b->opt.threads) b->opt.threads = 1;
    if (b->opt.threads > 256U) b->opt.threads = 256;
    if (!b->opt.min_units) b->opt.min_units = 200000;
    if (!b->opt.window) b->opt.window = 16U * b->opt.threads;
    if (!b->opt.images) { size_t c; b->opt.images = trjitt_fission_clmm_images(&c); b->opt.n_images = (u32)c; }
    if (!b->opt.state_only) b->opt.min_units = 0;
    b->have_whirl = (u8)image_listed(&b->opt, snap, KEY_WHIRLPOOL, WHIRL); b->have_ray = (u8)image_listed(&b->opt, snap, KEY_RAYDIUM, RAY);
    b->have_token = (u8)image_listed(&b->opt, snap, KEY_TOKEN, TRJITT_CLMM_IMAGE_TOKEN);
    b->have_token22 = (u8)image_listed(&b->opt, snap, KEY_TOKEN_2022, TRJITT_CLMM_IMAGE_TOKEN_2022);
    trjitt_sim_snapshot_get_clock(snap, &b->clock);
    TrjittSimRent rent;
    if (trjitt_sim_snapshot_get_rent(snap, &rent) == 0) b->rent0 = (u64)((double)(128U * rent.lamports_per_byte_year) * rent.exemption_threshold);
    b->n_threads = b->opt.threads;
    /* room for every address, at most one number wasted per thread and address */
    size_t keys = 0;
    if (!(b->id_at = (size_t *)malloc((n + 1U) * sizeof(size_t)))) goto fail;
    for (size_t i = 0; i < n; i++) {
        b->id_at[i] = keys;
        keys += txs[i].static_accounts_len;
        for (u32 l = 0; l < txs[i].address_table_lookups_len; l++) keys += txs[i].address_table_lookups[l].writable_count + txs[i].address_table_lookups[l].readonly_count;
    }
    b->id_at[n] = keys;
    if (keys > UINT32_MAX / 4U) goto fail;
    b->cap_accts = (u32)keys + 1U;
    size_t slots = 64;
    while (slots < 2U * keys) slots *= 2U;
    b->mask = (u32)slots - 1U;
    b->accts = (Acct *)calloc(b->cap_accts, sizeof(Acct)); b->table = (u32 *)calloc(slots, sizeof(u32));
    b->plans = (Plan *)calloc(n + 1U, sizeof(Plan)); b->ids = (u32 *)malloc((keys + 1U) * sizeof(u32));
    b->res = (TrjittClmmTxResult *)calloc(n + 1U, sizeof(TrjittClmmTxResult));
    b->wk = (TrjittSimWorker **)calloc(b->n_threads, sizeof(void *)); b->wres = (TrjittSimResult **)calloc(b->n_threads, sizeof(void *));
    b->wrun = (TrjittFissionRun **)calloc(b->n_threads, sizeof(void *)); b->tmem = (Mem *)calloc(b->n_threads, sizeof(Mem)); b->th = (pthread_t *)calloc(b->n_threads, sizeof(pthread_t));
    if (!b->accts || !b->table || !b->plans || !b->ids || !b->res || !b->wk || !b->wres || !b->wrun || !b->tmem || !b->th) goto fail;
    for (u32 t = 1; t < b->n_threads; t++) {
        ThreadArg *a = (ThreadArg *)malloc(sizeof *a);
        if (!a) goto fail;
        *a = (ThreadArg){ b, t };
        if (pthread_create(&b->th[b->n_started], NULL, thread_main, a) != 0) { free(a); goto fail; }
        b->n_started++;
    }
    side_by_side(b, plan_make, n, 16);
    if (b->failed) goto fail;
    b->st.n_tx = n;
    for (size_t i = 0; i < n; i++) b->st.n_swaps += b->plans[i].n_swaps != 0U;
    const u64 t1 = now_ns();
    b->st.prepare_ns = t1 - t0;
    if (b->opt.state_only) { loop_state_only(b); b->st.reduce_ns = now_ns() - t1 - b->st.execute_ns; } else loop_confirmed(b);
    if (b->failed) goto fail;
    u32 used = b->n_accts, nc = 0;
    for (u32 i = 0; i < used; i++) nc += b->accts[i].cur != &b->accts[i].base && b->accts[i].cur && !img_same(b->accts[i].cur, &b->accts[i].base);
    b->changed = (TrjittSimAccountUpdate *)calloc(nc + 1U, sizeof *b->changed);
    if (!b->changed) goto fail;
    for (u32 i = 0; i < used; i++) {
        const Acct *a = &b->accts[i];
        if (!a->cur || a->cur == &a->base || img_same(a->cur, &a->base)) continue;
        b->changed[b->n_changed++] = (TrjittSimAccountUpdate){ a->key, a->cur->owner, a->cur->lamports, a->cur->data, a->cur->len, a->cur->rent_epoch, a->cur->exec };
    }
    b->st.total_ns = now_ns() - t0;
    return b;
fail:
    trjitt_fission_clmm_free(b);
    return NULL;
}
const TrjittClmmTxResult *trjitt_fission_clmm_results(const TrjittClmmBatch *b) { return b ? b->res : NULL; }
void trjitt_fission_clmm_stats(const TrjittClmmBatch *b, TrjittClmmStats *out) { if (b && out) *out = b->st; }
size_t trjitt_fission_clmm_changed_accounts(const TrjittClmmBatch *b, const TrjittSimAccountUpdate **out) { if (out) *out = b ? b->changed : NULL; return b ? b->n_changed : 0U; }
