/*
 * pool_fission_clmm.c
 * `kernel` of `Trjitt/PoolFissionClmm.lean`, over a run of swaps. See the header.
 *
 * Every quotient here is exact: the venue rounds the input up and the output down on numbers of up
 * to 320 bits, and one unit of difference is another pool. What keeps it fast:
 *   - a swap moves the price once and compares it with the tick; that this decides as the venue's
 *     own test does, which divides for the amount that reaches the tick, is `boundaryA` and
 *     `boundaryB`;
 *   - the liquidity is a loop constant (`kernel_fast_interval`), and so is its reciprocal;
 *   - the input of a sale of A is nearly always the amount itself, and that is checked by
 *     multiplying (`ceilDiv_eq_iff`).
 */
#include "pool_fission_clmm.h"

#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

#define FEE_UNIT 1000000U

static inline u128 rd(const u64 w[2]) { return ((u128)w[1] << 64) | w[0]; }
static inline void wr(u64 w[2], u128 v) { w[0] = (u64)v; w[1] = (u64)(v >> 64); }

/* ---- division --------------------------------------------------------------------------------
 * Two words by one with a reciprocal computed ahead (Moeller and Granlund, "Improved division by
 * invariant integers", algorithms 2 and 4). `d` has its top bit set. */
static inline u64 reciprocal(u64 d) { return (u64)((((u128)~d << 64) | ~0ULL) / d); }

static inline u64 div_2by1(u64 hi, u64 lo, u64 d, u64 v, u64 *r) {
    const u128 q = (u128)v * hi + (((u128)(hi + 1U) << 64) | lo);
    u64 q1 = (u64)(q >> 64), rem = lo - q1 * d;
    if (rem > (u64)q) { q1--; rem += d; }
    if (__builtin_expect(rem >= d, 0)) { q1++; rem -= d; }
    *r = rem;
    return q1;
}

/* A divisor of up to four words, shifted so that its top bit is set. */
typedef struct Divisor { u64 w[4], v; int n, shift; } Divisor;

static inline void divisor_init(Divisor *d, const u64 w[4]) {
    int n = 4;
    while (n > 1 && w[n - 1] == 0) n--;
    const int s = __builtin_clzll(w[n - 1]);
    for (int i = n - 1; i > 0; i--) d->w[i] = s ? (w[i] << s) | (w[i - 1] >> (64 - s)) : w[i];
    d->w[0] = w[0] << s;
    d->n = n; d->shift = s;
    d->v = reciprocal(d->w[n - 1]);
}

/* `num[0 .. nn)` by `d` (Knuth, algorithm D). `q` takes `nn` words. Returns whether there is a remainder. */
static inline int divide(const u64 *num, int nn, const Divisor *d, u64 *q) {
    u64 u[8];
    const int n = d->n, s = d->shift;
    u[nn] = s ? num[nn - 1] >> (64 - s) : 0;
    for (int i = nn - 1; i > 0; i--) u[i] = s ? (num[i] << s) | (num[i - 1] >> (64 - s)) : num[i];
    u[0] = num[0] << s;
    if (n == 1) {
        u64 r = u[nn];
        for (int i = nn - 1; i >= 0; i--) q[i] = div_2by1(r, u[i], d->w[0], d->v, &r);
        return r != 0;
    }
    const u64 d1 = d->w[n - 1], d0 = d->w[n - 2];
    int top = nn;
    for (; top >= n && u[top] == 0 && u[top - 1] < d1; top--) if (top - n < nn) q[top - n] = 0;
    for (int i = nn - 1; i > top - n; i--) q[i] = 0;
    for (int j = top - n; j >= 0; j--) {
        const u64 u2 = u[j + n], u1 = u[j + n - 1], u0 = u[j + n - 2];
        u64 qh, r;
        int over;                               /* the remainder no longer fits a word: no more corrections */
        if (u2 >= d1) { qh = ~0ULL; r = u1 + d1; over = r < d1; }
        else { qh = div_2by1(u2, u1, d1, d->v, &r); over = 0; }
        while (!over && (u128)qh * d0 > (((u128)r << 64) | u0)) { qh--; r += d1; over = r < d1; }
        u64 borrow = 0, carry = 0;
        for (int i = 0; i < n; i++) {
            const u128 p = (u128)qh * d->w[i] + carry;
            carry = (u64)(p >> 64);
            const u128 t = (u128)u[i + j] - (u64)p - borrow;
            u[i + j] = (u64)t; borrow = (u64)(t >> 64) & 1U;
        }
        const u128 t = (u128)u2 - carry - borrow;
        u[j + n] = (u64)t;
        if (__builtin_expect((u64)(t >> 64) & 1U, 0)) {     /* one too many */
            qh--;
            u64 c = 0;
            for (int i = 0; i < n; i++) {
                const u128 a = (u128)u[i + j] + d->w[i] + c;
                u[i + j] = (u64)a; c = (u64)(a >> 64);
            }
            u[j + n] += c;
        }
        q[j] = qh;
    }
    u64 rest = 0;
    for (int i = 0; i < n; i++) rest |= u[i];
    return rest != 0;
}

/* ---- products -------------------------------------------------------------------------------- */
static inline void mul_128(u128 a, u128 b, u64 out[4]) {
    const u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
    const u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    const u128 m = (p00 >> 64) + (u64)p01 + (u64)p10;
    const u128 h = p11 + (p01 >> 64) + (p10 >> 64) + (m >> 64);
    out[0] = (u64)p00; out[1] = (u64)m; out[2] = (u64)h; out[3] = (u64)(h >> 64);
}

/* out[0 .. 5) = a * b */
static inline void mul_256_64(const u64 a[4], u64 b, u64 out[5]) {
    u64 c = 0;
    for (int i = 0; i < 4; i++) {
        const u128 p = (u128)a[i] * b + c;
        out[i] = (u64)p; c = (u64)(p >> 64);
    }
    out[4] = c;
}

static inline int less_5(const u64 a[5], const u64 b[5]) {
    u64 borrow = 0;
    for (int i = 0; i < 5; i++) borrow = (u64)(((u128)a[i] - b[i] - borrow) >> 64) & 1U;
    return (int)borrow;
}

/* A quotient as an amount: anything of 64 bits or more is `BIG`, which no vault holds and no input
 * covers. */
#define BIG ((u128)1 << 64)
static inline u128 amount_of(const u64 *q, int n, int round_up) {
    u64 high = 0;
    for (int i = 1; i < n; i++) high |= q[i];
    if (high) return BIG;
    return (u128)q[0] + (u64)round_up;
}

/* ---- the loop -------------------------------------------------------------------------------- */
typedef struct Run {
    u128 liq;
    Divisor by_liq;
} Run;

/* floor(x * 2^64 / liquidity) */
static inline u128 per_liquidity(const Run *r, u64 x) {
    const u64 num[2] = { 0, x };
    u64 q[2] = { 0, 0 };
    divide(num, 2, &r->by_liq, q);
    return ((u128)q[1] << 64) | q[0];
}

/* The price after `amt` of A comes in: ceil(L * 2^64 * cur / (L * 2^64 + amt * cur)). */
static inline u128 next_a(const Run *r, u128 cur, u64 amt) {
    if (amt == 0) return cur;
    /* den = liq * 2^64 + amt * cur */
    const u128 lo = (u128)amt * (u64)cur, hi = (u128)amt * (u64)(cur >> 64) + (lo >> 64);
    u64 den[4];
    den[0] = (u64)lo;
    const u128 s = (u128)(u64)r->liq + (u64)hi;
    const u128 t = (u128)(u64)(r->liq >> 64) + (u64)(hi >> 64) + (u64)(s >> 64);
    den[1] = (u64)s; den[2] = (u64)t; den[3] = (u64)(t >> 64);
    u64 num[5], q[5];
    num[0] = 0;
    mul_128(r->liq, cur, num + 1);
    Divisor d;
    divisor_init(&d, den);
    const int up = divide(num, 5, &d, q);
    return (((u128)q[1] << 64) | q[0]) + (u64)up;       /* at most `cur` */
}

/* Token A between two prices `lo <= hi`, `lo > 0`. `guess`, when not zero, is an amount that covers it. */
static inline u128 delta_a(const Run *r, u128 lo, u128 hi, int up, u64 guess) {
    u64 num[5], den[4], q[5];
    num[0] = 0;
    mul_128(r->liq, hi - lo, num + 1);
    mul_128(hi, lo, den);
    if (up && guess) {
        u64 low[5];
        mul_256_64(den, guess - 1U, low);
        if (__builtin_expect(less_5(low, num), 1)) return guess;
    }
    Divisor d;
    divisor_init(&d, den);
    const int rest = divide(num, 5, &d, q);
    return amount_of(q, 5, up && rest);
}

/* Token B between two prices. */
static inline u128 delta_b(const Run *r, u128 lo, u128 hi, int up) {
    u64 p[4];
    mul_128(r->liq, hi - lo, p);
    return amount_of(p + 1, 3, up && p[0] != 0);
}

/* floor(x * a / b) for constants a <= b; exact in one word when the amount is small. */
static inline u64 scale(u64 x, u64 a, u64 b) {
    if (__builtin_expect(x < (1ULL << 44), 1)) return x * a / b;
    return (u64)((u128)x * a / b);
}

size_t trjitt_fission_clmm_reduce(const TrjittClmmInterval *iv, TrjittClmmPool *pool,
                                  const TrjittClmmSwap *swaps, size_t n, TrjittClmmFill *fills) {
    const u128 lo = rd(iv->lo), hi = rd(iv->hi), min_p = rd(iv->min_price), max_p = rd(iv->max_price);
    if (iv->fee_rate >= FEE_UNIT || iv->protocol_rate > FEE_UNIT || iv->fund_rate > FEE_UNIT - iv->protocol_rate || lo >= hi) return SIZE_MAX;
    const u64 keep = FEE_UNIT - iv->fee_rate, rate = iv->fee_rate, prot = iv->protocol_rate, fund_rate = iv->fund_rate;
    Run r = { 0 };
    r.liq = rd(pool->liquidity);
    if (r.liq) {
        const u64 w[4] = { (u64)r.liq, (u64)(r.liq >> 64), 0, 0 };
        divisor_init(&r.by_liq, w);
    }
    u128 cur = rd(pool->sqrt_price), growth[2] = { rd(pool->growth_a), rd(pool->growth_b) };
    u64 protocol[2] = { pool->protocol_a, pool->protocol_b }, fund[2] = { pool->fund_a, pool->fund_b }, vault[2] = { pool->vault_a, pool->vault_b };

    size_t i = 0;
    for (; i < n; i++) {
        const TrjittClmmSwap *s = &swaps[i];
        TrjittClmmFill *f = &fills[i];
        const u128 limit = rd(s->limit);
        const int sell_a = s->a_to_b != 0, in = sell_a ? 0 : 1;
        uint32_t outcome;
        u64 short_got = 0;
        if (s->failed) { outcome = s->failed; goto abort; }
        if (s->amount == 0) { outcome = TRJITT_CLMM_ZERO_AMOUNT; goto abort; }
        if (limit < min_p || limit > max_p || limit == 0) { outcome = TRJITT_CLMM_LIMIT_OUT_OF_BOUNDS; goto abort; }
        if (sell_a ? cur < limit : limit < cur) { outcome = TRJITT_CLMM_LIMIT_BEHIND_PRICE; goto abort; }
        if (cur == limit || r.liq == 0) break;

        const u64 amt = scale(s->amount, keep, FEE_UNIT);
        u128 next, paid_in, got;
        int reached = 0;
        if (sell_a) {
            next = next_a(&r, cur, amt);
            if (next <= lo || next <= limit) {
                if (limit <= lo) break;
                next = limit; reached = 1;
            }
            paid_in = delta_a(&r, next, cur, 1, reached ? 0 : amt);
            got = delta_b(&r, next, cur, 0);
        } else {
            const u128 up = per_liquidity(&r, amt);
            next = cur + up;
            if (next < cur || next >= hi || next >= limit) {
                if (limit >= hi) break;
                next = limit; reached = 1;
            }
            paid_in = delta_b(&r, cur, next, 1);
            got = delta_a(&r, cur, next, 0, 0);
        }
        /* The fee is what is left of the input, or the rate on what a partial fill used. */
        u128 fee;
        if (!reached) fee = s->amount - (u64)paid_in;
        else {
            if (paid_in > s->amount) { outcome = TRJITT_CLMM_AMOUNT_REMAINING; goto abort; }
            fee = (paid_in * rate + keep - 1U) / keep;
            if (paid_in + fee > s->amount) { outcome = TRJITT_CLMM_AMOUNT_REMAINING; goto abort; }
        }
        const u64 paid = (u64)paid_in + (u64)fee;
        if (got < s->min_out) { short_got = (u64)got; outcome = TRJITT_CLMM_BELOW_MINIMUM; goto abort; }
        if (got > vault[1 - in]) { outcome = TRJITT_CLMM_VAULT_EMPTY; goto abort; }
        if (s->balance_out + (u64)got < s->balance_out || vault[in] + paid < paid) {
            outcome = TRJITT_CLMM_OVERFLOW; goto abort;
        }
        const u64 cut = scale((u64)fee, prot, FEE_UNIT), cut_fund = scale((u64)fee, fund_rate, FEE_UNIT);
        cur = next;
        growth[in] += per_liquidity(&r, (u64)fee - cut - cut_fund);
        protocol[in] += cut;
        fund[in] += cut_fund;
        vault[in] += paid;
        vault[1 - in] -= (u64)got;
        *f = (TrjittClmmFill){ paid, (u64)got, TRJITT_CLMM_OK, 0 };
        continue;
    abort:
        *f = (TrjittClmmFill){ 0, short_got, outcome, 0 };
    }
    wr(pool->sqrt_price, cur);
    wr(pool->growth_a, growth[0]);
    wr(pool->growth_b, growth[1]);
    pool->protocol_a = protocol[0]; pool->protocol_b = protocol[1];
    pool->fund_a = fund[0]; pool->fund_b = fund[1];
    pool->vault_a = vault[0]; pool->vault_b = vault[1];
    return i;
}
