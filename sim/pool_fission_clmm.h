/*
 * pool_fission_clmm.h
 * Phase 2 for a run of exact-input swaps on one concentrated-liquidity pool (Orca Whirlpool,
 * Raydium CLMM), while the price stays between two initialized ticks.
 *
 * Between two initialized ticks the liquidity is one constant, and a swap reads and writes a few
 * words: the Q64.64 square-root price, the fee growth and protocol fee of the token paid, and the
 * two vault balances. `trjitt_fission_clmm_reduce` keeps them in registers over a run of swaps and
 * stops at the first one that reaches a tick. It is `kernel` of `Trjitt/PoolFissionClmm.lean`,
 * where `split_index` proves that the swaps before the stop do what executing them in order does,
 * and that the rest can be executed from the pool it leaves. `tests/pool_fission_clmm.c` compares
 * the two and a step-by-step walk with arithmetic of its own.
 *
 * The caller reads each user's accounts first (`TrjittClmmSwap`), runs the swap the reducer stopped
 * at in full, calls it again with the interval the price is in then, and writes the users' token
 * accounts from `TrjittClmmFill` at the end. `pool_fission_clmm_batch.h` is that caller, for
 * accounts and transactions as they are on chain. The engine of `pool_fission.h` does not call it: there
 * the arithmetic comes from the program that ran, here it is the venue's published source.
 */
#ifndef TRJITT_POOL_FISSION_CLMM_H
#define TRJITT_POOL_FISSION_CLMM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* 128-bit values are two words, low first. */
typedef struct TrjittClmmPool {
    uint64_t sqrt_price[2];
    uint64_t liquidity[2];
    uint64_t growth_a[2], growth_b[2];      /* fees per unit of liquidity, Q64.64, wrapping */
    uint64_t protocol_a, protocol_b;        /* wrapping */
    uint64_t fund_a, fund_b;                /* Raydium's second share of the fee; wrapping */
    uint64_t vault_a, vault_b;
} TrjittClmmPool;

/* What is the same for every swap of a run: the initialized ticks around the price
 * (`lo <= price < hi`), the prices a limit may name, and the fee. */
typedef struct TrjittClmmInterval {
    uint64_t lo[2], hi[2];
    uint64_t min_price[2], max_price[2];
    uint32_t fee_rate;                      /* millionths of the input, below 1,000,000 */
    uint32_t protocol_rate;                 /* millionths of the fee; Whirlpool's are ten-thousandths: times 100 */
    uint32_t fund_rate;                     /* the same; with `protocol_rate` at most 1,000,000 */
    uint32_t pad;
} TrjittClmmInterval;

/* Outcomes. Failures leave the pool as it is. */
enum {
    TRJITT_CLMM_OK = 0,
    TRJITT_CLMM_ZERO_AMOUNT,
    TRJITT_CLMM_LIMIT_OUT_OF_BOUNDS,
    TRJITT_CLMM_LIMIT_BEHIND_PRICE,
    TRJITT_CLMM_AMOUNT_REMAINING,           /* input and fee of a partial fill exceed the amount */
    TRJITT_CLMM_BELOW_MINIMUM,
    TRJITT_CLMM_VAULT_EMPTY,
    TRJITT_CLMM_OVERFLOW,                   /* of the user's or the vault's balance */
    TRJITT_CLMM_FIRST_FREE = 64             /* `failed` values from here on are the caller's */
};

/* One swap as Phase 1 leaves it. */
typedef struct TrjittClmmSwap {
    uint64_t amount;                        /* the input, fee included; the user has it */
    uint64_t min_out;
    uint64_t limit[2];                      /* square-root price the swap may not pass */
    uint64_t balance_out;                   /* what the user has of the token received */
    uint8_t  a_to_b;
    uint8_t  failed;                        /* nonzero: Phase 1 failed it, with this outcome */
    uint8_t  pad[6];
} TrjittClmmSwap;

typedef struct TrjittClmmFill {
    uint64_t paid, got;                     /* zero when it failed; but for TRJITT_CLMM_BELOW_MINIMUM `got` is
                                               what the user would have received */
    uint32_t outcome;
    uint32_t pad;
} TrjittClmmFill;

/* Reduce `swaps[0 .. n)` on `pool` until one reaches a tick. Returns the number reduced, k: `pool` and
 * `fills[0 .. k)` are as after swap k - 1, and swap k, if there is one, is to be run in full on `pool`.
 * Also stops at a swap on a pool without liquidity and at one whose limit is the price. Returns
 * SIZE_MAX, and does nothing, when `iv` holds a rate out of range or an empty interval. */
size_t trjitt_fission_clmm_reduce(const TrjittClmmInterval *iv, TrjittClmmPool *pool,
                                  const TrjittClmmSwap *swaps, size_t n, TrjittClmmFill *fills);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_POOL_FISSION_CLMM_H */
