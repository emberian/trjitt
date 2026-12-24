/*
 * tests/pool_fission_clmm.c
 * `trjitt_fission_clmm_reduce` against executing the swaps one at a time.
 *
 *   cc -std=gnu17 -O3 tests/pool_fission_clmm.c -lm -o pool_fission_clmm
 *   pool_fission_clmm [RUNS [SWAPS [SEED]]]        compare (10000 runs of 24 swaps)
 *   pool_fission_clmm --emit FILE RUNS SWAPS SEED  write runs with both results, for tests/ClmmVectors.lean
 *   pool_fission_clmm --bench                      time per swap
 *
 * The reference is the venue's step, written again from its description: it divides for the amount
 * that reaches the next tick or the limit, compares, and goes on through as many ticks as the
 * amount needs, with 512-bit integers divided one bit at a time. The split side reduces until the
 * reducer stops, runs that one swap by the reference, and goes on in the interval the price is in
 * then. Compared after every run: price, liquidity, both growths, both protocol and fund fees, both
 * vaults, the tick, and each swap's outcome, input and output. Pools have prices from 2^40 to 2^90,
 * liquidities up to 2^110, intervals without liquidity, and fees from nothing to 10 %.
 *
 * Before that the reducer's division is compared with the reference's on extreme operands.
 * The test fails, too, when a kind of swap it is meant to cover did not occur.
 */
#include "../sim/pool_fission_clmm.c"        /* with its division, which is tested on its own as well */

#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef __int128 i128;

static uint64_t rng;
static uint64_t rnd(void) {
    uint64_t z = (rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint64_t below(uint64_t n) { return rnd() % n; }
static double unit(void) { return (double)(rnd() >> 11) / 9007199254740992.0; }

/* ---- 512-bit integers, one bit at a time ---- */
#define NW 16
typedef struct Big { uint32_t w[NW]; } Big;
static Big big(u128 v) { Big b; memset(&b, 0, sizeof b); for (int i = 0; i < 4; i++) b.w[i] = (uint32_t)(v >> (32 * i)); return b; }
static Big big_of(const u64 *w, int n) { Big b; memset(&b, 0, sizeof b); for (int i = 0; i < n; i++) { b.w[2 * i] = (uint32_t)w[i]; b.w[2 * i + 1] = (uint32_t)(w[i] >> 32); } return b; }
static Big mul(Big a, Big b) {
    Big r; memset(&r, 0, sizeof r);
    for (int i = 0; i < NW; i++) {
        uint64_t c = 0;
        for (int j = 0; i + j < NW; j++) { c += (uint64_t)a.w[i] * b.w[j] + r.w[i + j]; r.w[i + j] = (uint32_t)c; c >>= 32; }
    }
    return r;
}
static Big add(Big a, Big b) { uint64_t c = 0; for (int i = 0; i < NW; i++) { c += (uint64_t)a.w[i] + b.w[i]; a.w[i] = (uint32_t)c; c >>= 32; } return a; }
static int cmp(const Big *a, const Big *b) { for (int i = NW - 1; i >= 0; i--) if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1; return 0; }
static Big quot(Big n, Big d, int up) {
    Big q, r; memset(&q, 0, sizeof q); memset(&r, 0, sizeof r);
    int top = NW - 1;
    while (top >= 0 && n.w[top] == 0) top--;
    for (int i = top * 32 + 31; i >= 0; i--) {
        for (int k = NW - 1; k > 0; k--) r.w[k] = (r.w[k] << 1) | (r.w[k - 1] >> 31);
        r.w[0] = (r.w[0] << 1) | ((n.w[i / 32] >> (i % 32)) & 1U);
        if (cmp(&r, &d) >= 0) {
            int64_t c = 0;
            for (int k = 0; k < NW; k++) { c += (int64_t)r.w[k] - d.w[k]; r.w[k] = (uint32_t)c; c >>= 32; }
            q.w[i / 32] |= 1U << (i % 32);
        }
    }
    const Big zero = big(0);
    if (up && cmp(&r, &zero) != 0) q = add(q, big(1));
    return q;
}
static u128 low(const Big *b) { return b->w[0] | (u128)b->w[1] << 32 | (u128)b->w[2] << 64 | (u128)b->w[3] << 96; }
/* The value, or 2^120 for anything above: no amount here comes near it. */
static u128 small(Big b) { const Big lim = big((u128)1 << 120); return cmp(&b, &lim) > 0 ? (u128)1 << 120 : low(&b); }
static Big q64(void) { return big((u128)1 << 64); }

/* `divide` on words that make its estimates fail: all ones, top bits, small ones. */
static uint64_t test_division(size_t cases) {
    uint64_t bad = 0;
    for (size_t c = 0; c < cases; c++) {
        u64 num[5], den[4], q[5];
        for (int i = 0; i < 9; i++) {
            static const u64 odd[] = { 0, 1, ~0ULL, ~0ULL - 1U, 1ULL << 63, (1ULL << 63) - 1U, 1ULL << 32, 0xFFFFFFFFULL };
            const u64 w = below(3) ? odd[below(8)] : rnd() >> below(64);
            if (i < 5) num[i] = w; else den[i - 5] = w;
        }
        for (u64 k = below(4), i = 3; k--; i--) den[i] = 0;
        if (!(den[0] | den[1] | den[2] | den[3])) den[0] = 1;
        Divisor d;
        divisor_init(&d, den);
        const int rest = divide(num, 5, &d, q);
        const Big n = big_of(num, 5), m = big_of(den, 4), got = big_of(q, 5);
        const Big down = quot(n, m, 0), up = quot(n, m, 1);
        const Big up1 = rest ? add(got, big(1)) : got;
        bad += cmp(&got, &down) != 0 || cmp(&up1, &up) != 0;
    }
    return bad;
}

/* ---- the reference ---- */
#define MAX_TICKS 12
typedef struct Venue {
    int  n;                             /* initialized ticks, ascending; the outer two lie beyond every limit */
    u128 price[MAX_TICKS];
    i128 net[MAX_TICKS];
    u128 min, max;
    uint32_t fee, prot, fund;
} Venue;
typedef struct State { TrjittClmmPool p; uint32_t tick; } State;

static u128 amount_a(u128 L, u128 lo, u128 hi, int up) { return small(quot(mul(mul(big(L), q64()), big(hi - lo)), mul(big(hi), big(lo)), up)); }
static u128 amount_b(u128 L, u128 lo, u128 hi, int up) { return small(quot(mul(big(L), big(hi - lo)), q64(), up)); }

static uint64_t n_cross, n_limit;
static TrjittClmmFill ref_swap(const Venue *v, State *st, const TrjittClmmSwap *s) {
    TrjittClmmFill f = { 0, 0, 0, 0 };
    const u128 limit = rd(s->limit);
    const int a2b = s->a_to_b != 0;
    u128 cur = rd(st->p.sqrt_price), L = rd(st->p.liquidity), g[2] = { rd(st->p.growth_a), rd(st->p.growth_b) }, out = 0;
    uint64_t pf[2] = { st->p.protocol_a, st->p.protocol_b }, ff[2] = { st->p.fund_a, st->p.fund_b }, rem = s->amount;
    uint32_t tick = st->tick;
    uint64_t crossed = 0, stopped = 0;
#define FAIL(o) do { f.outcome = (o); return f; } while (0)
    if (s->failed) FAIL(s->failed);
    if (!s->amount) FAIL(TRJITT_CLMM_ZERO_AMOUNT);
    if (limit < v->min || limit > v->max) FAIL(TRJITT_CLMM_LIMIT_OUT_OF_BOUNDS);
    if (a2b ? limit > cur : limit < cur) FAIL(TRJITT_CLMM_LIMIT_BEHIND_PRICE);
    while (rem && cur != limit) {
        const u128 tp = v->price[a2b ? tick : tick + 1];
        const u128 target = a2b ? (tp > limit ? tp : limit) : (tp < limit ? tp : limit);
        const uint64_t avail = (uint64_t)((u128)rem * (1000000U - v->fee) / 1000000U);
        const u128 need = a2b ? amount_a(L, target, cur, 1) : amount_b(L, cur, target, 1);
        u128 next;
        if (need <= avail) next = target;
        else if (a2b) {
            const Big lq = mul(big(L), q64());
            const Big x = quot(mul(lq, big(cur)), add(lq, mul(big(avail), big(cur))), 1);
            next = low(&x);
        } else next = cur + small(quot(mul(big(avail), q64()), big(L), 0));
        const u128 in = a2b ? amount_a(L, next, cur, 1) : amount_b(L, cur, next, 1);
        const u128 got = a2b ? amount_b(L, next, cur, 0) : amount_a(L, cur, next, 0);
        u128 fee;
        if (next == target) fee = (in * v->fee + (1000000U - v->fee) - 1U) / (1000000U - v->fee);
        else fee = rem - in;
        if (in + fee > rem) FAIL(TRJITT_CLMM_AMOUNT_REMAINING);
        const u128 cut = fee * v->prot / 1000000U, cut2 = fee * v->fund / 1000000U;
        if (L) { const Big x = quot(mul(big(fee - cut - cut2), q64()), big(L), 0); g[!a2b] += low(&x); }
        pf[!a2b] += (uint64_t)cut; ff[!a2b] += (uint64_t)cut2;
        rem -= (uint64_t)(in + fee); out += got; cur = next;
        if (next == tp) {
            L = (u128)((i128)L + (a2b ? -v->net[tick] : v->net[tick + 1]));
            tick += a2b ? -1 : 1;
            crossed++;
        } else if (next == limit) stopped = 1;
    }
    const uint64_t paid = s->amount - rem;
    uint64_t *vin = a2b ? &st->p.vault_a : &st->p.vault_b, *vout = a2b ? &st->p.vault_b : &st->p.vault_a;
    if (out < s->min_out) { f.got = (uint64_t)out; FAIL(TRJITT_CLMM_BELOW_MINIMUM); }
    if (out > *vout) FAIL(TRJITT_CLMM_VAULT_EMPTY);
    if ((out + s->balance_out) >> 64 || ((u128)*vin + paid) >> 64) FAIL(TRJITT_CLMM_OVERFLOW);
    *vin += paid; *vout -= (uint64_t)out;
    wr(st->p.sqrt_price, cur); wr(st->p.liquidity, L); wr(st->p.growth_a, g[0]); wr(st->p.growth_b, g[1]);
    st->p.protocol_a = pf[0]; st->p.protocol_b = pf[1]; st->p.fund_a = ff[0]; st->p.fund_b = ff[1]; st->tick = tick;
    n_cross += crossed != 0; n_limit += stopped;
    f.paid = paid; f.got = (uint64_t)out;
    return f;
#undef FAIL
}

/* ---- worlds ---- */
static u128 at(double lg) {         /* 2^lg with random low bits */
    const int e = (int)lg;
    u128 v = (u128)((uint64_t)ldexp(pow(2.0, lg - e), 52)) << 64 | rnd();
    v >>= 52 + 64 - e > 0 ? 52 + 64 - e : 0;
    return v ? v : 1;
}
static void make_venue(Venue *v, State *st) {
    static const uint32_t fees[] = { 0, 100, 400, 500, 2500, 3000, 10000, 100000 };
    memset(v, 0, sizeof *v); memset(st, 0, sizeof *st);
    v->n = 4 + (int)below(MAX_TICKS - 3);
    v->fee = fees[below(8)]; v->prot = below(4) ? (uint32_t)below(250001) : (uint32_t)(below(2) * 1000000);
    v->fund = below(3) ? (uint32_t)below(1000001U - v->prot) : 0U;
    v->min = 4295048016ULL; v->max = ((u128)4294967295ULL << 64) - 1U;
    const double mid = 40.0 + 50.0 * unit(), step = exp2(-14.0 + 12.0 * unit());
    const int inner = v->n - 2;
    v->price[0] = 1; v->price[v->n - 1] = (u128)1 << 126;
    for (int i = 0; i < inner; i++) {
        v->price[i + 1] = at(mid + step * (i - inner / 2.0) * (0.5 + 0.5 * unit() / inner));
        if (v->price[i + 1] <= v->price[i]) v->price[i + 1] = v->price[i] + 1;
    }
    u128 liq[MAX_TICKS];
    /* Mostly liquidities whose amounts fit the vaults. */
    const double lg = below(6) ? 50.0 - fabs(mid - 64.0) + 10.0 * unit() : 20.0 + 85.0 * unit();
    for (int i = 0; i + 1 < v->n; i++) liq[i] = below(12) ? at(lg + 5.0 * unit()) : 0;
    for (int i = 1; i + 1 < v->n; i++) v->net[i] = (i128)liq[i] - (i128)liq[i - 1];
    st->tick = 1 + (uint32_t)below((uint64_t)inner - 1U);
    const u128 a = v->price[st->tick], b = v->price[st->tick + 1];
    wr(st->p.sqrt_price, below(16) ? a + (u128)((double)(b - a) * unit() * 0.999) : a);
    wr(st->p.liquidity, liq[st->tick]);
    wr(st->p.growth_a, (u128)rnd() << 64 | rnd()); wr(st->p.growth_b, below(2) ? ~(u128)0 - rnd() : rnd());
    st->p.protocol_a = below(8) ? below(1ULL << 40) : ~0ULL - below(1000); st->p.protocol_b = below(1ULL << 40);
    st->p.fund_a = below(1ULL << 40); st->p.fund_b = below(8) ? below(1ULL << 40) : ~0ULL - below(1000);
    st->p.vault_a = below(8) ? 1ULL << 63 | rnd() >> 3 : rnd() >> below(60); st->p.vault_b = below(8) ? 1ULL << 63 | rnd() >> 3 : rnd() >> below(60);
}
static uint64_t clamp(double x) { return !(x > 0) ? 0 : x >= 1.8e19 ? ~0ULL - below(100) : (uint64_t)x; }
/* A swap on the pool as `st` has it: sized by what reaches the next tick, or by nothing in particular. */
static void make_swap(const Venue *v, const State *st, TrjittClmmSwap *s) {
    memset(s, 0, sizeof *s);
    const double cur = (double)rd(st->p.sqrt_price), L = (double)rd(st->p.liquidity), Q = 0x1p64;
    const int a2b = s->a_to_b = (uint8_t)below(2);
    const double tp = (double)v->price[a2b ? st->tick : st->tick + 1];
    const double need = a2b ? L * Q * (cur - tp) / cur / tp : L * (tp - cur) / Q;
    const uint64_t kind = below(100);
    const double frac = kind < 72 ? exp2(-24.0 * unit() * unit()) * 0.3 : kind < 80 ? exp2(3.0 * unit()) : 1.0 + (unit() - 0.5) * 1e-9;
    s->amount = kind < 95 ? clamp(need * frac) + below(3) : rnd() >> below(64);
    const double x = (double)s->amount * (1.0 - v->fee * 1e-6);
    const double out = a2b ? x * (cur / Q) * (cur / Q) : x / (cur / Q) / (cur / Q);
    s->min_out = below(3) == 0 ? clamp(out * (0.97 + 0.06 * unit())) : below(8) ? 0 : clamp(out);
    const uint64_t lk = below(100);
    u128 lim = a2b ? v->min : v->max;
    if (lk < 12) lim = (u128)(cur + (tp - cur) * unit());                                   /* before the tick */
    else if (lk < 18) lim = (u128)(cur * (1.0 + (a2b ? 1e-3 : -1e-3) * unit()));            /* behind, mostly */
    else if (lk < 21) lim = v->price[a2b ? st->tick : st->tick + 1];                        /* the tick */
    else if (lk < 22) lim = below(2) ? 0 : v->max + 1U + below(1000);
    else if (lk < 23) lim = rd(st->p.sqrt_price);
    wr(s->limit, lim);
    s->balance_out = below(50) ? rnd() >> 8 : ~0ULL - below(1000);
    if (below(40) == 0) s->failed = (uint8_t)(TRJITT_CLMM_FIRST_FREE + below(3));
}

/* ---- the split side ---- */
static uint64_t n_reduced, n_stops;
static void interval_of(const Venue *v, uint32_t tick, TrjittClmmInterval *iv) {
    wr(iv->lo, v->price[tick]); wr(iv->hi, v->price[tick + 1]); wr(iv->min_price, v->min); wr(iv->max_price, v->max);
    iv->fee_rate = v->fee; iv->protocol_rate = v->prot; iv->fund_rate = v->fund; iv->pad = 0;
}
static int split(const Venue *v, State *st, const TrjittClmmSwap *sw, size_t n, TrjittClmmFill *f) {
    for (size_t i = 0; i < n;) {
        TrjittClmmInterval iv;
        interval_of(v, st->tick, &iv);
        const size_t k = trjitt_fission_clmm_reduce(&iv, &st->p, sw + i, n - i, f + i);
        if (k > n - i) return -1;
        n_reduced += k; i += k;
        if (i < n) {
            /* It may stop only where it has to. */
            const uint64_t c0 = n_cross;
            const State before = *st;
            f[i] = ref_swap(v, st, sw + i);
            n_stops++;
            const int idle = !rd(before.p.liquidity) || rd(sw[i].limit) == rd(before.p.sqrt_price);
            if (f[i].outcome == TRJITT_CLMM_OK && n_cross == c0 && !idle) { printf("stopped at a swap that crosses no tick\n"); return -1; }
            i++;
        }
    }
    return 0;
}

static int same_state(const State *a, const State *b) { return !memcmp(&a->p, &b->p, sizeof a->p) && a->tick == b->tick; }

static void dec(FILE *o, u128 v) { char b[48]; int i = 47; b[i] = 0; do { b[--i] = (char)('0' + (int)(v % 10)); v /= 10; } while (v); fprintf(o, "%s ", b + i); }
static void put_state(FILE *o, const State *s) {
    dec(o, rd(s->p.sqrt_price)); dec(o, rd(s->p.liquidity)); dec(o, rd(s->p.growth_a)); dec(o, rd(s->p.growth_b));
    dec(o, s->p.protocol_a); dec(o, s->p.protocol_b); dec(o, s->p.fund_a); dec(o, s->p.fund_b); dec(o, s->tick); dec(o, s->p.vault_a); dec(o, s->p.vault_b);
}
static void put_fills(FILE *o, const TrjittClmmFill *f, size_t n) { for (size_t i = 0; i < n; i++) { dec(o, f[i].outcome); dec(o, f[i].paid); dec(o, f[i].outcome ? 0 : f[i].got); } }

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }

static int bench(void) {
    enum { N = 1 << 14 };
    static TrjittClmmSwap sw[N];
    static TrjittClmmFill f[N];
    TrjittClmmPool p0;
    TrjittClmmInterval iv;
    memset(&p0, 0, sizeof p0);
    /* A SOL/USDC-like pool: price 0.15 (token units), one tick spacing of 64 ticks around it. */
    const double s = sqrt(0.15);
    wr(p0.sqrt_price, (u128)(s * 0x1p64)); wr(p0.liquidity, (u128)400000000000000ULL);
    wr(iv.lo, (u128)(s * 0.9968 * 0x1p64)); wr(iv.hi, (u128)(s * 1.0032 * 0x1p64));
    wr(iv.min_price, 4295048016ULL); wr(iv.max_price, ((u128)4294967295ULL << 64) - 1U);
    iv.fee_rate = 400; iv.protocol_rate = 130000; iv.fund_rate = 0; iv.pad = 0;
    p0.vault_a = p0.vault_b = 1ULL << 60;
    for (int side = 0; side < 3; side++) {
        for (int i = 0; i < N; i++) {
            memset(&sw[i], 0, sizeof sw[i]);
            sw[i].a_to_b = side == 2 ? (uint8_t)(i & 1) : (uint8_t)side;
            const uint64_t a = side == 2 ? 100000000ULL + below(1000000000) : 1000000ULL + below(20000000);
            sw[i].amount = sw[i].a_to_b ? a : (uint64_t)((double)a * 0.15);
            sw[i].min_out = side == 2 && below(3) == 0 ? sw[i].amount * 100 : 1;
            wr(sw[i].limit, sw[i].a_to_b ? (u128)4295048016ULL : ((u128)4294967295ULL << 64) - 1U);
        }
        double best = 1e30; size_t k = 0;
        for (int rep = 0; rep < 200; rep++) {
            TrjittClmmPool p = p0;
            const double t = now();
            k = trjitt_fission_clmm_reduce(&iv, &p, sw, N, f);
            const double d = (now() - t) / (double)k;
            if (d < best) best = d;
        }
        size_t ok = 0;
        for (size_t i = 0; i < k; i++) ok += f[i].outcome == TRJITT_CLMM_OK;
        printf("%-28s %zu of %d reduced, %zu filled, %.1f ns per swap\n",
               side == 0 ? "sell B" : side == 1 ? "sell A" : "both, a third fail minimum", k, N, ok, best);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "--bench")) return bench();
    FILE *emit = NULL;
    int a = 1;
    if (argc > 2 && !strcmp(argv[1], "--emit")) { emit = fopen(argv[2], "w"); if (!emit) { perror(argv[2]); return 2; } a = 3; }
    const size_t runs = argc > a ? strtoull(argv[a], NULL, 0) : 10000U, n = argc > a + 1 ? strtoull(argv[a + 1], NULL, 0) : 24U;
    rng = argc > a + 2 ? strtoull(argv[a + 2], NULL, 0) : 1U;
    TrjittClmmSwap *sw = calloc(n, sizeof *sw);
    TrjittClmmFill *fr = calloc(n, sizeof *fr), *fs = calloc(n, sizeof *fs);
    if (!sw || !fr || !fs) return 2;
    uint64_t by_outcome[256] = { 0 }, cross = 0, limit = 0, bad = test_division(100000U);
    printf("division: 100000 cases, %" PRIu64 " wrong\n", bad);
    for (size_t r = 0; r < runs; r++) {
        Venue v; State st0;
        make_venue(&v, &st0);
        State ref = st0;
        for (size_t i = 0; i < n; i++) {
            make_swap(&v, &ref, &sw[i]);
            const uint64_t c0 = n_cross, l0 = n_limit;
            fr[i] = ref_swap(&v, &ref, &sw[i]);
            cross += n_cross - c0; limit += n_limit - l0;
            by_outcome[fr[i].outcome]++;
        }
        State got = st0;
        const int e = split(&v, &got, sw, n, fs);
        if (e || !same_state(&got, &ref) || memcmp(fs, fr, n * sizeof *fs)) {
            if (bad++ < 5) {
                size_t i = 0;
                while (i < n && !memcmp(&fs[i], &fr[i], sizeof *fs)) i++;
                printf("run %zu differs (swap %zu)\n", r, i);
            }
        }
        /* Tokens: what a vault gained is what was paid less what was given. */
        u128 in[2] = { st0.p.vault_a, st0.p.vault_b }, out[2] = { got.p.vault_a, got.p.vault_b };
        for (size_t i = 0; i < n; i++) { in[!sw[i].a_to_b] += fs[i].paid; if (!fs[i].outcome) out[sw[i].a_to_b] += fs[i].got; }
        if (in[0] != out[0] || in[1] != out[1]) { bad++; printf("run %zu: tokens are not conserved\n", r); }
        if (emit) {
            dec(emit, (u128)v.n);
            for (int i = 0; i < v.n; i++) dec(emit, v.price[i]);
            for (int i = 0; i < v.n; i++) { fprintf(emit, "%d ", v.net[i] < 0); dec(emit, v.net[i] < 0 ? (u128)-v.net[i] : (u128)v.net[i]); }
            dec(emit, v.fee); dec(emit, v.prot); dec(emit, v.fund); dec(emit, v.min); dec(emit, v.max);
            put_state(emit, &st0);
            dec(emit, n);
            for (size_t i = 0; i < n; i++) {
                dec(emit, sw[i].a_to_b); dec(emit, sw[i].amount); dec(emit, rd(sw[i].limit)); dec(emit, sw[i].min_out);
                dec(emit, sw[i].balance_out); dec(emit, sw[i].failed);
            }
            State first = st0;
            TrjittClmmInterval iv;
            interval_of(&v, first.tick, &iv);
            const size_t k = trjitt_fission_clmm_reduce(&iv, &first.p, sw, n, fs);
            dec(emit, k); put_state(emit, &first); put_fills(emit, fs, k);
            put_state(emit, &ref); put_fills(emit, fr, n);
            fputc('\n', emit);
        }
    }
    if (emit && fclose(emit)) { perror("write"); return 2; }
    const uint64_t total = runs * n;
    printf("%zu runs, %" PRIu64 " swaps: %" PRIu64 " filled (%" PRIu64 " to a price limit, %" PRIu64 " through a tick), "
           "failed: %" PRIu64 " minimum, %" PRIu64 " limit behind, %" PRIu64 " limit bounds, %" PRIu64 " zero, "
           "%" PRIu64 " vault, %" PRIu64 " overflow, %" PRIu64 " remaining\n",
           runs, total, by_outcome[0], limit, cross, by_outcome[TRJITT_CLMM_BELOW_MINIMUM], by_outcome[TRJITT_CLMM_LIMIT_BEHIND_PRICE],
           by_outcome[TRJITT_CLMM_LIMIT_OUT_OF_BOUNDS], by_outcome[TRJITT_CLMM_ZERO_AMOUNT], by_outcome[TRJITT_CLMM_VAULT_EMPTY],
           by_outcome[TRJITT_CLMM_OVERFLOW], by_outcome[TRJITT_CLMM_AMOUNT_REMAINING]);
    printf("reducer: %" PRIu64 " swaps, stopped %" PRIu64 " times; %" PRIu64 " runs differ\n", n_reduced, n_stops, bad);
    if (total >= 100000U && (cross < total / 50U || limit < total / 100U || by_outcome[TRJITT_CLMM_BELOW_MINIMUM] < total / 50U ||
        by_outcome[TRJITT_CLMM_LIMIT_BEHIND_PRICE] < total / 100U || !by_outcome[TRJITT_CLMM_LIMIT_OUT_OF_BOUNDS] || !by_outcome[TRJITT_CLMM_ZERO_AMOUNT] ||
        !by_outcome[TRJITT_CLMM_VAULT_EMPTY] || !by_outcome[TRJITT_CLMM_OVERFLOW] || by_outcome[0] < total / 3U)) {
        printf("some kind of swap is missing\n");
        return 1;
    }
    free(sw); free(fr); free(fs);
    return bad != 0;
}
