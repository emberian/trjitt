/*
 * pool_fission_pda.c
 * Program-address derivations of a whole batch at once.
 *
 * `sol_try_find_program_address` tries bumps from 255 down and takes the first whose SHA-256 is
 * not a curve point. Deciding "is this hash a curve point" is a Legendre symbol, some 260 field
 * multiplications. Where the address is already known (the path needs it to be one of the
 * transaction's accounts), only hashes are needed to find which bump gives it; what remains is a
 * list of claims "this hash is a point" (the bumps above) and "this one is not". The symbol is
 * multiplicative, so 64 random subsets of the claims are checked with one symbol each: a list
 * with any wrong claim passes with probability 2^-64. The vector of subsets that fail is the
 * exclusive or of the wrong claims' subset masks, which names a single wrong claim outright;
 * with more of them every claim is decided on its own.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"

#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#include "trjitt_sim_crypto.h"
#pragma GCC diagnostic pop

#include <stdio.h>
#include <sys/mman.h>
#include <time.h>
#if defined(__linux__)
#include <sys/random.h>
#endif

/* ---- SHA-256 blocks ---------------------------------------------------------------------------- */

#if defined(__x86_64__)
#include <cpuid.h>
#include <immintrin.h>

#define FX_NI __attribute__((target("sha,sse4.1,ssse3")))
typedef struct FxNi { __m128i s0, s1, a0, a1, w[4]; } FxNi;
static const uint32_t FX_K[64] __attribute__((aligned(16))) = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U };

FX_NI static inline __attribute__((always_inline)) void fx_ni_open(FxNi *x, const uint32_t st[8]) {
    const __m128i t = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)&st[0]), 0xB1);
    const __m128i u = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)&st[4]), 0x1B);
    x->s0 = _mm_alignr_epi8(t, u, 8); x->s1 = _mm_blend_epi16(u, t, 0xF0);
}
FX_NI static inline __attribute__((always_inline)) void fx_ni_close(const FxNi *x, uint32_t st[8]) {
    const __m128i t = _mm_shuffle_epi32(x->s0, 0x1B), u = _mm_shuffle_epi32(x->s1, 0xB1);
    _mm_storeu_si128((__m128i *)&st[0], _mm_blend_epi16(t, u, 0xF0));
    _mm_storeu_si128((__m128i *)&st[4], _mm_alignr_epi8(u, t, 8));
}
FX_NI static inline __attribute__((always_inline)) void fx_ni_load(FxNi *x, const uint8_t *p) {
    const __m128i sw = _mm_set_epi64x(0x0c0d0e0f08090a0bLL, 0x0405060700010203LL);
    for (int i = 0; i < 4; i++) x->w[i] = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(p + 16 * i)), sw);
    x->a0 = x->s0; x->a1 = x->s1;
}
FX_NI static inline __attribute__((always_inline)) void fx_ni_step(FxNi *x, int i) {
    const __m128i m = _mm_add_epi32(x->w[i & 3], _mm_load_si128((const __m128i *)&FX_K[4 * i]));
    x->s1 = _mm_sha256rnds2_epu32(x->s1, x->s0, m);
    x->s0 = _mm_sha256rnds2_epu32(x->s0, x->s1, _mm_shuffle_epi32(m, 0x0E));
    if (i < 12) {       /* the schedule four words on */
        __m128i w = _mm_sha256msg1_epu32(x->w[i & 3], x->w[(i + 1) & 3]);
        w = _mm_add_epi32(w, _mm_alignr_epi8(x->w[(i + 3) & 3], x->w[(i + 2) & 3], 4));
        x->w[i & 3] = _mm_sha256msg2_epu32(w, x->w[(i + 3) & 3]);
    }
}
FX_NI static inline __attribute__((always_inline)) void fx_ni_add(FxNi *x) { x->s0 = _mm_add_epi32(x->s0, x->a0); x->s1 = _mm_add_epi32(x->s1, x->a1); }

FX_NI static void fx_sha_blocks_ni(uint32_t st[8], const uint8_t *p, size_t n) {
    FxNi x;
    fx_ni_open(&x, st);
    for (; n; n--, p += 64) {
        fx_ni_load(&x, p);
        for (int i = 0; i < 16; i++) fx_ni_step(&x, i);
        fx_ni_add(&x);
    }
    fx_ni_close(&x, st);
}
/* Two messages of the same length: the rounds of one fill the latency of the other's. */
FX_NI static void fx_sha_blocks_ni2(uint32_t sa[8], const uint8_t *p, uint32_t sb[8], const uint8_t *q, size_t n) {
    FxNi x, y;
    fx_ni_open(&x, sa); fx_ni_open(&y, sb);
    for (; n; n--, p += 64, q += 64) {
        fx_ni_load(&x, p); fx_ni_load(&y, q);
        #pragma GCC unroll 16
        for (int i = 0; i < 16; i++) { fx_ni_step(&x, i); fx_ni_step(&y, i); }
        fx_ni_add(&x); fx_ni_add(&y);
    }
    fx_ni_close(&x, sa); fx_ni_close(&y, sb);
}
static int fx_have_sha(void) {
    static int have = -1;
    int h = __atomic_load_n(&have, __ATOMIC_RELAXED);
    if (h < 0) {
        unsigned a, b, c, d;
        h = __get_cpuid_count(7U, 0U, &a, &b, &c, &d) && ((b >> 29) & 1U);
        __atomic_store_n(&have, h, __ATOMIC_RELAXED);
    }
    return h;
}
#endif

static void fx_sha_blocks(uint32_t st[8], const uint8_t *p, size_t n) {
#if defined(__x86_64__)
    if (fx_have_sha()) { fx_sha_blocks_ni(st, p, n); return; }
#endif
    for (; n; n--, p += 64) sim_sha256_block(st, p);
}

static void fx_sha_blocks2(uint32_t sa[8], const uint8_t *p, uint32_t sb[8], const uint8_t *q, size_t n) {
#if defined(__x86_64__)
    if (fx_have_sha()) { fx_sha_blocks_ni2(sa, p, sb, q, n); return; }
#endif
    fx_sha_blocks(sa, p, n); fx_sha_blocks(sb, q, n);
}

static const uint32_t FX_SHA_IV[8] = { 0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU, 0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U };

/* The hash of seeds, bump, program and marker, ready to be finished for any bump. */
typedef struct FxPdaHash {
    uint32_t mid[8];
    uint8_t  tail[192];
    uint32_t n_tail, bump_at;       /* blocks; offset of the bump in `tail`, or UINT32_MAX */
} FxPdaHash;

static void fx_pda_hash_init(FxPdaHash *h, const uint8_t *msg, uint32_t n, int has_bump, const uint8_t program[32]) {
    const uint32_t full = n / 64U, rest = n - full * 64U;
    memcpy(h->mid, FX_SHA_IV, sizeof(h->mid));
    if (full) fx_sha_blocks(h->mid, msg, full);
    if (rest) memcpy(h->tail, msg + full * 64U, rest);
    uint32_t at = rest;
    h->bump_at = has_bump ? at : UINT32_MAX;
    at += (has_bump != 0);
    memcpy(h->tail + at, program, 32U); at += 32U;
    memcpy(h->tail + at, "ProgramDerivedAddress", 21U); at += 21U;
    h->tail[at] = 0x80U;
    h->n_tail = (at + 1U + 8U + 63U) / 64U;
    memset(h->tail + at + 1U, 0, (size_t)h->n_tail * 64U - at - 1U);
    const uint64_t bits = ((uint64_t)full * 64U + at) * 8ULL;
    for (int i = 0; i < 8; i++) h->tail[(size_t)h->n_tail * 64U - 1U - (size_t)i] = (uint8_t)(bits >> (8 * i));
}
static inline void fx_pda_hash_at(FxPdaHash *h, uint8_t bump, uint8_t out[32]) {
    uint32_t st[8];
    memcpy(st, h->mid, sizeof(st));
    if (h->bump_at != UINT32_MAX) h->tail[h->bump_at] = bump;
    fx_sha_blocks(st, h->tail, h->n_tail);
    for (int i = 0; i < 8; i++) { const uint32_t w = __builtin_bswap32(st[i]); memcpy(out + 4 * i, &w, 4U); }
}
static inline void fx_pda_hash_at2(FxPdaHash *g, uint8_t gb, uint8_t gout[32], FxPdaHash *h, uint8_t hb, uint8_t hout[32]) {
    if (g->n_tail != h->n_tail) { fx_pda_hash_at(g, gb, gout); fx_pda_hash_at(h, hb, hout); return; }
    uint32_t s[8], t[8];
    memcpy(s, g->mid, sizeof(s)); memcpy(t, h->mid, sizeof(t));
    if (g->bump_at != UINT32_MAX) g->tail[g->bump_at] = gb;
    if (h->bump_at != UINT32_MAX) h->tail[h->bump_at] = hb;
    fx_sha_blocks2(s, g->tail, t, h->tail, g->n_tail);
    for (int i = 0; i < 8; i++) {
        const uint32_t w = __builtin_bswap32(s[i]), x = __builtin_bswap32(t[i]);
        memcpy(gout + 4 * i, &w, 4U); memcpy(hout + 4 * i, &x, 4U);
    }
}

int fx_pda_derive(const uint8_t *msg, uint32_t n, const uint8_t *bump, const uint8_t program[32], uint8_t out[32]) {
    FxPdaHash h;
    fx_pda_hash_init(&h, msg, n, bump != NULL, program);
    fx_pda_hash_at(&h, bump ? *bump : 0U, out);
    return sim_ed25519_is_off_curve(out);
}

static void fx_solve_plain(FxPdaJob *j, FxPdaHash *h);

/* ---- one derivation, as a kept path asks for it ------------------------------------------------------
 *
 * An answer depends on nothing but the question, so a question is answered once and looked up from then on.
 * An entry is good when its number is even and the same before and after it was read; whoever finds it odd, or
 * another question in it, derives the address himself. */
#define FX_MEMO 32768U          /* a swap derives some 14; with 400 users 4,096 entries doubled the time of a run */
typedef struct FxMemo { uint64_t seq, what, in[FX_CALL_MAX_IN], out[4], bump, units; } FxMemo;
static FxMemo *fx_memo;         /* FX_MEMO entries, or NULL: nothing is kept then */

/* When the library is loaded: a host may let no such call through later. No page is resident before an answer is kept. */
__attribute__((constructor)) static void fx_memo_load(void) {
    void *m = mmap(NULL, FX_MEMO * sizeof(FxMemo), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m != MAP_FAILED) fx_memo = (FxMemo *)m;
}

int64_t fx_pda_site(uint32_t kind, uint32_t seed_len, const uint64_t *in, uint64_t *bump, uint64_t out[4]) {
    const uint32_t bytes = seed_len + 32U, n = (bytes + 7U) / 8U;
    if (n > FX_CALL_MAX_IN) return -1;
    const uint64_t what = ((uint64_t)kind << 32) | (seed_len + 1U);
    uint64_t h = what * 0x9E3779B97F4A7C15ULL;
    for (uint32_t k = 0U; k < n; k++) { h = (h ^ in[k]) * 0xD6E8FEB86659FD93ULL; h ^= h >> 32; }
    FxMemo *e = fx_memo ? &fx_memo[h & (FX_MEMO - 1U)] : NULL;
    const uint64_t seq = e ? __atomic_load_n(&e->seq, __ATOMIC_ACQUIRE) : 0ULL;
    if (seq && !(seq & 1ULL) && __atomic_load_n(&e->what, __ATOMIC_RELAXED) == what) {
        uint64_t differ = 0ULL, o[4];
        for (uint32_t k = 0U; k < n; k++) differ |= __atomic_load_n(&e->in[k], __ATOMIC_RELAXED) ^ in[k];
        for (uint32_t k = 0U; k < 4U; k++) o[k] = __atomic_load_n(&e->out[k], __ATOMIC_RELAXED);
        const uint64_t b = __atomic_load_n(&e->bump, __ATOMIC_RELAXED), u = __atomic_load_n(&e->units, __ATOMIC_RELAXED);
        __atomic_thread_fence(__ATOMIC_ACQUIRE);
        if (!differ && __atomic_load_n(&e->seq, __ATOMIC_RELAXED) == seq) { *bump = b; memcpy(out, o, 32U); return (int64_t)u; }
    }
    /* as the system call does it */
    uint8_t msg[FX_CALL_MAX_IN * 8U];
    memcpy(msg, in, (size_t)n * 8U);
    FxPdaHash x;
    FxPdaJob j = { .msg = msg, .program = msg + seed_len, .want = NULL, .n = seed_len, .kind = (uint8_t)kind };
    fx_pda_hash_init(&x, msg, seed_len, kind == FX_PDA_FIND, msg + seed_len);
    fx_solve_plain(&j, &x);
    if (!j.ok) return -1;
    const uint64_t b = (kind == FX_PDA_FIND) ? j.bump : 0ULL, u = (kind == FX_PDA_FIND) ? FX_PDA_UNITS * (256ULL - j.bump) : FX_PDA_UNITS;
    *bump = b;
    memcpy(out, j.addr, 32U);
    if (!e) return (int64_t)u;
    uint64_t was = __atomic_load_n(&e->seq, __ATOMIC_RELAXED);
    if (!(was & 1ULL) && __atomic_compare_exchange_n(&e->seq, &was, was + 1ULL, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
        __atomic_thread_fence(__ATOMIC_RELEASE);
        __atomic_store_n(&e->what, what, __ATOMIC_RELAXED);
        for (uint32_t k = 0U; k < n; k++) __atomic_store_n(&e->in[k], in[k], __ATOMIC_RELAXED);
        for (uint32_t k = 0U; k < 4U; k++) __atomic_store_n(&e->out[k], out[k], __ATOMIC_RELAXED);
        __atomic_store_n(&e->bump, b, __ATOMIC_RELAXED);
        __atomic_store_n(&e->units, u, __ATOMIC_RELAXED);
        __atomic_store_n(&e->seq, was + 2ULL, __ATOMIC_RELEASE);
    }
    return (int64_t)u;
}

/* ---- many symbols at once ------------------------------------------------------------------------ */

#define FX_CLAIMS 8192U

typedef struct FxClaim { SimFe25519 w; uint64_t mask; uint32_t job; uint32_t point; uint64_t pad; } FxClaim;  /* 64 bytes */

struct FxPdaSolver {
    uint64_t   rng[2];
    FxClaim   *claim;
    uint32_t   n;
    uint32_t  *order;           /* scratch: claims by the value of a window of their masks */
    SimFe25519 bucket[8][256];
    uint64_t   n_claims, n_alone;
};

FxPdaSolver *fx_pda_solver_new(void) {
    FxPdaSolver *z = (FxPdaSolver *)calloc(1U, sizeof(*z));
    if (!z) return NULL;
    void *p = NULL;
    if (posix_memalign(&p, 64U, (size_t)(FX_CLAIMS + 256U) * sizeof(FxClaim)) != 0) { free(z); return NULL; }
    z->claim = (FxClaim *)p;
    z->order = (uint32_t *)malloc((size_t)(FX_CLAIMS + 256U) * 4U);
    if (!z->order) { free(z->claim); free(z); return NULL; }
#if defined(__linux__)
    if (getrandom(z->rng, sizeof(z->rng), 0) != (ssize_t)sizeof(z->rng))
#else
    arc4random_buf(z->rng, sizeof(z->rng));
    if (0)
#endif
    {
        fx_pda_solver_free(z);
        return NULL;
    }
    return z;
}
void fx_pda_solver_free(FxPdaSolver *z) { if (z) { free(z->claim); free(z->order); free(z); } }

static inline uint64_t fx_pda_mask(FxPdaSolver *z) {
    z->rng[0] += 0x9E3779B97F4A7C15ULL;
    const __uint128_t m = (__uint128_t)z->rng[0] * (z->rng[0] ^ z->rng[1] ^ 0xE7037ED1A0B428DBULL);
    uint64_t x = (uint64_t)m ^ (uint64_t)(m >> 64) ^ z->rng[1];
    x ^= x >> 32; x *= 0xD6E8FEB86659FD93ULL; x ^= x >> 32;
    return x;
}

/* w^((p - 1) / 2): 1 for a square, p - 1 for a non-square. */
static int fx_fe_is_square(SimFe25519 w) {
    const SimFe25519 r = sim_fe_pow_p58(w);         /* w^(2^252 - 3) */
    /* 2^254 - 10 = 4 (2^252 - 3) + 2 */
    return sim_fe_eq(sim_fe_mul(sim_fe_sq_n(r, 2), sim_fe_sq(w)), sim_fe_one());
}

/* Whether hash `k` is a curve point by looking at its bytes (1, 0), or -1 with `*y` its field
 * element: then it is a point exactly when u v is a square, u = y^2 - 1 and v = d y^2 + 1
 * (`sim_ed25519_is_off_curve`: x^2 = u / v; v is never zero, and u / v is a square exactly when
 * u v is). */
static int fx_point_symbol(const uint8_t k[32], SimFe25519 *y) {
    uint8_t sign = 0U;
    if (!sim_fe_from_bytes_canonical(k, y, &sign)) return 0;
    if (((y->v[1] | y->v[2] | y->v[3] | y->v[4]) == 0ULL && y->v[0] == 1ULL) ||
        (y->v[0] == SIM_FE_MASK51 - 19ULL && (y->v[1] & y->v[2] & y->v[3] & y->v[4]) == SIM_FE_MASK51)) return sign == 0U;    /* y = 1, -1: x = 0 */
    return -1;
}
static SimFe25519 fx_symbol_of(SimFe25519 y) {
    const SimFe25519 y2 = sim_fe_sq(y);
    return sim_fe_mul(sim_fe_sub(y2, sim_fe_one()), sim_fe_add(sim_fe_mul(sim_fe_d(), y2), sim_fe_one()));
}

#if defined(__x86_64__)
/* The same arithmetic on eight numbers at once, in 51-bit limbs, with 52-bit multiply-add. */
#define FX_IFMA __attribute__((target("avx512f,avx512ifma,avx512dq")))
typedef struct FxFe8 { __m512i v[5]; } FxFe8;

FX_IFMA static inline __attribute__((always_inline)) FxFe8 fe8_carry(FxFe8 r) {
    const __m512i m = _mm512_set1_epi64((long long)SIM_FE_MASK51);
    __m512i c[5];
    for (int i = 0; i < 5; i++) { c[i] = _mm512_srli_epi64(r.v[i], 51); r.v[i] = _mm512_and_si512(r.v[i], m); }
    const __m512i t = c[4];
    r.v[0] = _mm512_add_epi64(r.v[0], _mm512_add_epi64(_mm512_slli_epi64(t, 4), _mm512_add_epi64(_mm512_slli_epi64(t, 1), t)));
    for (int i = 1; i < 5; i++) r.v[i] = _mm512_add_epi64(r.v[i], c[i - 1]);
    return r;
}
FX_IFMA static inline __attribute__((always_inline)) FxFe8 fe8_mul(FxFe8 a, FxFe8 b) {
    __m512i lo[10], hi[10];
    for (int i = 0; i < 10; i++) lo[i] = hi[i] = _mm512_setzero_si512();
    #pragma GCC unroll 5
    for (int i = 0; i < 5; i++) {
        #pragma GCC unroll 5
        for (int j = 0; j < 5; j++) {
            lo[i + j] = _mm512_madd52lo_epu64(lo[i + j], a.v[i], b.v[j]);
            hi[i + j + 1] = _mm512_madd52hi_epu64(hi[i + j + 1], a.v[i], b.v[j]);
        }
    }
    FxFe8 r;
    #pragma GCC unroll 5
    for (int k = 0; k < 5; k++) {
        /* a high half counts 52 bits, a limb 51 */
        const __m512i l = _mm512_add_epi64(lo[k], _mm512_slli_epi64(hi[k], 1)), t = _mm512_add_epi64(lo[k + 5], _mm512_slli_epi64(hi[k + 5], 1));
        r.v[k] = _mm512_add_epi64(l, _mm512_add_epi64(_mm512_slli_epi64(t, 4), _mm512_add_epi64(_mm512_slli_epi64(t, 1), t)));
    }
    return fe8_carry(r);
}
FX_IFMA static inline __attribute__((always_inline)) FxFe8 fe8_set1(SimFe25519 x) {
    FxFe8 r;
    for (int i = 0; i < 5; i++) r.v[i] = _mm512_set1_epi64((long long)x.v[i]);
    return r;
}
/* Eight rows of eight words become eight columns; five are wanted. */
FX_IFMA static inline __attribute__((always_inline)) FxFe8 fe8_rows(const __m512i q[8]) {
    const __m512i a0 = _mm512_unpacklo_epi64(q[0], q[1]), a1 = _mm512_unpackhi_epi64(q[0], q[1]), a2 = _mm512_unpacklo_epi64(q[2], q[3]), a3 = _mm512_unpackhi_epi64(q[2], q[3]);
    const __m512i a4 = _mm512_unpacklo_epi64(q[4], q[5]), a5 = _mm512_unpackhi_epi64(q[4], q[5]), a6 = _mm512_unpacklo_epi64(q[6], q[7]), a7 = _mm512_unpackhi_epi64(q[6], q[7]);
    const __m512i b0 = _mm512_shuffle_i64x2(a0, a2, 0x88), b2 = _mm512_shuffle_i64x2(a0, a2, 0xDD), b1 = _mm512_shuffle_i64x2(a1, a3, 0x88), b3 = _mm512_shuffle_i64x2(a1, a3, 0xDD);
    const __m512i c0 = _mm512_shuffle_i64x2(a4, a6, 0x88), c2 = _mm512_shuffle_i64x2(a4, a6, 0xDD), c1 = _mm512_shuffle_i64x2(a5, a7, 0x88), c3 = _mm512_shuffle_i64x2(a5, a7, 0xDD);
    FxFe8 r;
    r.v[0] = _mm512_shuffle_i64x2(b0, c0, 0x88); r.v[4] = _mm512_shuffle_i64x2(b0, c0, 0xDD);
    r.v[1] = _mm512_shuffle_i64x2(b1, c1, 0x88); r.v[2] = _mm512_shuffle_i64x2(b2, c2, 0x88); r.v[3] = _mm512_shuffle_i64x2(b3, c3, 0x88);
    return r;
}
FX_IFMA static inline __attribute__((always_inline)) void fe8_put(FxFe8 r, SimFe25519 *const out[8]) {
    uint64_t t[5][8] __attribute__((aligned(64)));
    for (int i = 0; i < 5; i++) _mm512_store_si512(t[i], r.v[i]);
    for (int k = 0; k < 8; k++) for (int i = 0; i < 5; i++) out[k]->v[i] = t[i][k];
}

/* `fx_symbol_of` for every claim. */
FX_IFMA static void fx_symbols_ifma(FxPdaSolver *z) {
    const FxFe8 one = fe8_set1(sim_fe_one()), d = fe8_set1(sim_fe_d());
    /* 2 p, limb by limb, keeps a difference positive */
    const __m512i p0 = _mm512_set1_epi64(0xFFFFFFFFFFFDALL), pk = _mm512_set1_epi64(0xFFFFFFFFFFFFELL);
    for (uint32_t i = 0U; i < z->n; i += 8U) {
        __m512i q[8];
        SimFe25519 spare, *out[8];
        for (uint32_t k = 0U; k < 8U; k++) {
            const int in = i + k < z->n;
            q[k] = _mm512_load_si512(&z->claim[in ? i + k : i]);
            out[k] = in ? &z->claim[i + k].w : &spare;
        }
        const FxFe8 y = fe8_rows(q), y2 = fe8_mul(y, y);
        FxFe8 u, v = fe8_mul(d, y2);
        u.v[0] = _mm512_sub_epi64(_mm512_add_epi64(y2.v[0], p0), one.v[0]);
        for (int k = 1; k < 5; k++) u.v[k] = _mm512_add_epi64(y2.v[k], pk);
        v.v[0] = _mm512_add_epi64(v.v[0], one.v[0]);
        fe8_put(fe8_mul(fe8_carry(u), fe8_carry(v)), out);
    }
}
/* The product of the claims in every bucket of window `w`: eight buckets side by side. */
FX_IFMA static void fx_buckets_ifma(FxPdaSolver *z, uint32_t w) {
    uint32_t at[257] = { 0 };
    for (uint32_t i = 0U; i < z->n; i++) at[((z->claim[i].mask >> (8U * w)) & 0xFFU) + 1U]++;
    for (uint32_t v = 0U; v < 256U; v++) at[v + 1U] += at[v];
    uint32_t fill[256];
    memcpy(fill, at, sizeof(fill));
    for (uint32_t i = 0U; i < z->n; i++) z->order[fill[(z->claim[i].mask >> (8U * w)) & 0xFFU]++] = i;
    static const uint64_t ONE[8] __attribute__((aligned(64))) = { 1ULL };
    for (uint32_t v = 0U; v < 256U; v += 8U) {
        FxFe8 acc = fe8_set1(sim_fe_one());
        uint32_t most = 0U;
        for (uint32_t k = 0U; k < 8U; k++) if (at[v + k + 1U] - at[v + k] > most) most = at[v + k + 1U] - at[v + k];
        for (uint32_t r = 0U; r < most; r++) {
            __m512i q[8];
            for (uint32_t k = 0U; k < 8U; k++) {
                const uint32_t e = at[v + k] + r;
                q[k] = _mm512_load_si512(e < at[v + k + 1U] ? (const void *)&z->claim[z->order[e]] : (const void *)ONE);
            }
            acc = fe8_mul(acc, fe8_rows(q));
        }
        SimFe25519 *out[8];
        for (uint32_t k = 0U; k < 8U; k++) out[k] = &z->bucket[w][v + k];
        fe8_put(acc, out);
    }
}
FX_IFMA static inline __attribute__((always_inline)) FxFe8 fe8_sqn(FxFe8 a, int n) { for (int i = 0; i < n; i++) a = fe8_mul(a, a); return a; }
/* `fx_fe_is_square` of eight: bit k for the k-th. */
FX_IFMA static uint32_t fx_squares_ifma(const SimFe25519 x[8]) {
    FxFe8 z;
    for (int i = 0; i < 5; i++) {
        uint64_t t[8] __attribute__((aligned(64)));
        for (int k = 0; k < 8; k++) t[k] = x[k].v[i];
        z.v[i] = _mm512_load_si512(t);
    }
    const FxFe8 z2 = fe8_mul(z, z), z9 = fe8_mul(z, fe8_sqn(z2, 2)), z11 = fe8_mul(z2, z9), a5 = fe8_mul(z9, fe8_mul(z11, z11));
    const FxFe8 a10 = fe8_mul(fe8_sqn(a5, 5), a5), a20 = fe8_mul(fe8_sqn(a10, 10), a10), a40 = fe8_mul(fe8_sqn(a20, 20), a20), a50 = fe8_mul(fe8_sqn(a40, 10), a10);
    const FxFe8 a100 = fe8_mul(fe8_sqn(a50, 50), a50), a200 = fe8_mul(fe8_sqn(a100, 100), a100), a250 = fe8_mul(fe8_sqn(a200, 50), a50);
    const FxFe8 r = fe8_mul(fe8_sqn(fe8_mul(fe8_sqn(a250, 2), z), 2), z2);
    SimFe25519 o[8], *out[8];
    for (int k = 0; k < 8; k++) out[k] = &o[k];
    fe8_put(r, out);
    uint32_t m = 0U;
    for (int k = 0; k < 8; k++) m |= (uint32_t)(sim_fe_eq(o[k], sim_fe_one()) != 0) << k;
    return m;
}
static int fx_have_ifma(void) {
    static int have = -1;
    int h = __atomic_load_n(&have, __ATOMIC_RELAXED);
    if (h < 0) {
        h = __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq") && __builtin_cpu_supports("avx512ifma") && !getenv("TRJITT_FISSION_SCALAR");
        __atomic_store_n(&have, h, __ATOMIC_RELAXED);
    }
    return h;
}
#else
static int fx_have_ifma(void) { return 0; }
static void fx_symbols_ifma(FxPdaSolver *z) { (void)z; }
static void fx_buckets_ifma(FxPdaSolver *z, uint32_t w) { (void)z; (void)w; }
static uint32_t fx_squares_ifma(const SimFe25519 x[8]) { (void)x; return 0U; }
#endif

/* Which subsets of the claims have a non-square product where the claims say square, or the
 * other way round: the exclusive or of the wrong claims' masks. */
static uint64_t fx_claims_check(FxPdaSolver *z) {
    const SimFe25519 one = sim_fe_one();
    const int wide = fx_have_ifma();
    uint64_t said = 0ULL, got = 0ULL;
    for (uint32_t i = 0U; i < z->n; i++) if (!z->claim[i].point) said ^= z->claim[i].mask;
    for (uint32_t w = 0U; w < 8U; w++) {
        SimFe25519 *b = z->bucket[w];
        if (wide) fx_buckets_ifma(z, w);
        else {
            for (uint32_t v = 0U; v < 256U; v++) b[v] = one;
            for (uint32_t i = 0U; i < z->n; i++) {
                const uint32_t v = (uint32_t)(z->claim[i].mask >> (8U * w)) & 0xFFU;
                b[v] = sim_fe_mul(b[v], z->claim[i].w);
            }
        }
        /* bit j of the window: the product of the buckets whose number has it */
        SimFe25519 p[8];
        for (uint32_t j = 8U; j-- > 0U;) {
            const uint32_t half = 1U << j;
            p[j] = one;
            for (uint32_t v = 0U; v < half; v++) { p[j] = sim_fe_mul(p[j], b[v + half]); b[v] = sim_fe_mul(b[v], b[v + half]); }
        }
        uint32_t sq = 0U;
        if (wide) sq = fx_squares_ifma(p);
        else for (uint32_t j = 0U; j < 8U; j++) sq |= (uint32_t)fx_fe_is_square(p[j]) << j;
        got |= (uint64_t)(~sq & 0xFFU) << (8U * w);
    }
    return said ^ got;
}

/* Decide the claims; `ok` of a job with a wrong one is cleared. */
static void fx_claims_settle(FxPdaSolver *z, FxPdaJob *jobs) {
    z->n_claims += z->n;
    if (fx_have_ifma()) fx_symbols_ifma(z);
    else for (uint32_t i = 0U; i < z->n; i++) z->claim[i].w = fx_symbol_of(z->claim[i].w);
    if (z->n >= 32U) {
        const uint64_t f = fx_claims_check(z);
        if (f == 0ULL) { z->n = 0U; return; }
        uint32_t hit = UINT32_MAX;
        for (uint32_t i = 0U; i < z->n; i++) if (z->claim[i].mask == f) { hit = i; break; }
        if (hit != UINT32_MAX) {
            z->claim[hit].point ^= 1U;
            for (uint32_t i = 0U; i < z->n; i++) z->claim[i].mask = fx_pda_mask(z);
            if (fx_claims_check(z) == 0ULL) { jobs[z->claim[hit].job].ok = 0U; z->n = 0U; return; }
            z->claim[hit].point ^= 1U;
        }
    }
    for (uint32_t i = 0U; i < z->n; i++) {
        z->n_alone++;
        if (fx_fe_is_square(z->claim[i].w) != (int)z->claim[i].point) jobs[z->claim[i].job].ok = 0U;
    }
    z->n = 0U;
}

/* The address itself is asked for, or the wanted one is not among the first bumps: as the syscall
 * does it. */
static void fx_solve_plain(FxPdaJob *j, FxPdaHash *h) {
    uint8_t a[32];
    j->ok = 0U;
    for (int b = 255; b >= 1; b--) {
        fx_pda_hash_at(h, (uint8_t)b, a);
        if (sim_ed25519_is_off_curve(a)) {
            j->bump = (uint8_t)((j->kind == FX_PDA_FIND) ? b : 1);
            j->ok = !j->want || memcmp(a, j->want, 32U) == 0;
            if (!j->want) memcpy(j->addr, a, 32U);
            return;
        }
        if (j->kind == FX_PDA_CREATE) return;
    }
}

int fx_pda_solve(FxPdaSolver *z, FxPdaJob *jobs, size_t n) {
    enum { QUICK = 24 };
    typedef struct { FxPdaHash h; size_t job; int bump, live; uint32_t n; FxClaim c[QUICK]; uint8_t a[32]; } Lane;
    Lane lane[2];
    z->n = 0U;
    size_t next = 0U;
    lane[0].live = lane[1].live = 0;
    for (;;) {
        for (int l = 0; l < 2; l++) {
            Lane *t = &lane[l];
            while (!t->live && next < n) {
                FxPdaJob *j = &jobs[next];
                fx_pda_hash_init(&t->h, j->msg, j->n, j->kind == FX_PDA_FIND, j->program);
                j->bump = 1U; j->ok = 0U;
                if (j->want) { memcpy(j->addr, j->want, 32U); t->job = next; t->bump = 255; t->n = 0U; t->live = 1; }
                else fx_solve_plain(j, &t->h);
                next++;
            }
        }
        if (!lane[0].live && !lane[1].live) break;
        if (lane[0].live && lane[1].live) fx_pda_hash_at2(&lane[0].h, (uint8_t)lane[0].bump, lane[0].a, &lane[1].h, (uint8_t)lane[1].bump, lane[1].a);
        else for (int l = 0; l < 2; l++) if (lane[l].live) fx_pda_hash_at(&lane[l].h, (uint8_t)lane[l].bump, lane[l].a);
        for (int l = 0; l < 2; l++) {
            Lane *t = &lane[l];
            if (!t->live) continue;
            FxPdaJob *j = &jobs[t->job];
            const int here = memcmp(t->a, j->want, 32U) == 0;
            FxClaim *c = &t->c[t->n];
            const int known = fx_point_symbol(t->a, &c->w);
            int plain = 0;
            if (known < 0) { c->point = !here; c->job = (uint32_t)t->job; t->n++; }
            else if (known == here) plain = 1;      /* a point where the address should be, or an address above it */
            if (here && !plain) {
                j->ok = 1U; j->bump = (uint8_t)((j->kind == FX_PDA_FIND) ? t->bump : 1);
                for (uint32_t k = 0U; k < t->n; k++) { t->c[k].mask = fx_pda_mask(z); z->claim[z->n++] = t->c[k]; }
                t->live = 0;
            } else if (plain || j->kind == FX_PDA_CREATE || t->bump == 256 - QUICK) {
                t->live = 0;
                if (j->kind == FX_PDA_FIND) fx_solve_plain(j, &t->h);
            } else t->bump--;
        }
        if (z->n >= FX_CLAIMS) fx_claims_settle(z, jobs);
    }
    fx_claims_settle(z, jobs);
    return 0;
}
