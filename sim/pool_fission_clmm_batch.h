/* SPDX-License-Identifier: Apache-2.0
 * pool_fission_clmm_batch.h
 * Contended batches of swaps on Orca Whirlpool and Raydium CLMM pools, from real accounts and real
 * transactions, over the reducer of `pool_fission_clmm.h`.
 *
 * `trjitt_fission_clmm_run` takes transactions in execution order and a snapshot, like `pool_fission.h`,
 * and leaves every account as executing them in order does. It reads the pools, the fee settings, the
 * initialized ticks around the price from the tick arrays each transaction names, the vaults and the
 * users' token accounts, and reduces runs of exact-input swaps that stay between two ticks. Everything
 * else is executed in full where it stands in the order, and the reduction goes on from what that left.
 *
 * The reducer gives amounts and state. It does not know compute units: they depend on the path through the
 * program. So there are two ways to run:
 *
 *   confirmed (default): the reducer only *predicts*. It runs ahead and gives each transaction the state it
 *     will meet; the transactions then execute in full, side by side, each on its predicted state, and are
 *     accepted in order when every account they name was predicted as it turned out. Outcome, compute units and
 *     every byte are those of the executions. A wrong prediction costs time and nothing else, so nothing
 *     here has to be trusted, and transactions with other instructions around the swap take part.
 *   `state_only`: no execution of what is reduced. Outcome, fee and all account bytes are given, compute
 *     units are not (`units_known` is 0): not for a caller that has to report them. Only for transactions made of one swap,
 *     ComputeBudget instructions and System transfers. A swap whose compute-unit limit is below `min_units`
 *     is executed in full, because the limit decides whether it succeeds; that more than `min_units` is
 *     never needed is an observation (the most any swap of the tests took is in the docs), not a proof.
 *
 * What is proved and what is tested: the reducer is `kernel` of `Trjitt/PoolFissionClmm.lean`, about which
 * the theorems are. That the two programs on chain compute it, where their accounts keep what, and all the rest of this file is
 * tested against executing the programs (`tests/clmm_batch_conformance.c`), and used only for program
 * images whose SHA-256 is in the list the tests ran on (`trjitt_fission_clmm_images`).
 */
#ifndef TRJITT_POOL_FISSION_CLMM_BATCH_H
#define TRJITT_POOL_FISSION_CLMM_BATCH_H

#include "pool_fission.h"

#ifdef __cplusplus
extern "C" {
#endif

#define TRJITT_CLMM_IMAGE_WHIRLPOOL 1U
#define TRJITT_CLMM_IMAGE_RAYDIUM   2U
#define TRJITT_CLMM_IMAGE_TOKEN     3U      /* the token programs, which move the amounts */
#define TRJITT_CLMM_IMAGE_TOKEN_2022 4U
typedef struct TrjittClmmImage { uint8_t elf_sha256[32]; uint32_t kind; } TrjittClmmImage;
/* The images the tests cover. */
const TrjittClmmImage *trjitt_fission_clmm_images(size_t *count);

/* Why a transaction was executed in full, and not reduced or predicted. */
enum {
    TRJITT_CLMM_FULL_NONE = 0,
    TRJITT_CLMM_FULL_NO_SWAP,           /* no swap of a known kind at top level */
    TRJITT_CLMM_FULL_INSTRUCTIONS,      /* state_only: other instructions, or several swaps */
    TRJITT_CLMM_FULL_IMAGE,             /* a program image that is not in the list */
    TRJITT_CLMM_FULL_MESSAGE,           /* the message or the swap's data or account list is not as expected */
    TRJITT_CLMM_FULL_EXACT_OUTPUT,
    TRJITT_CLMM_FULL_TOKEN,             /* a Token-2022 extension that does more than carry data (transfer fee, hook,
                                           pause ...), or a vault that is frozen or odd */
    TRJITT_CLMM_FULL_POOL,              /* size, discriminator, status or a field without a model */
    TRJITT_CLMM_FULL_ADAPTIVE_FEE,      /* the fee depends on an oracle account, or on fields of the pool */
    TRJITT_CLMM_FULL_REWARDS,           /* Raydium: a reward accrues */
    TRJITT_CLMM_FULL_OBSERVATION,       /* Raydium: a price observation from the future, or none yet */
    TRJITT_CLMM_FULL_TICK_ARRAYS,       /* missing, foreign, or outside what the pool's own bitmap covers */
    TRJITT_CLMM_FULL_TICK,              /* it reaches a tick, or the pool has no liquidity */
    TRJITT_CLMM_FULL_FAILS,             /* the reducer says it fails, and not for its minimum output */
    TRJITT_CLMM_FULL_USER,              /* a token account of the user, or its balance */
    TRJITT_CLMM_FULL_PAYER,             /* the fee payer or the source of a transfer */
    TRJITT_CLMM_FULL_UNITS,             /* state_only: the compute-unit limit is below `min_units` */
    TRJITT_CLMM_FULL_MISPREDICTED,      /* confirmed: what came before it left something else */
    TRJITT_CLMM_FULL_COUNT
};
const char *trjitt_fission_clmm_full_name(uint32_t why);

#define TRJITT_CLMM_HOW_REDUCED   0U    /* state_only: by the reducer alone */
#define TRJITT_CLMM_HOW_CONFIRMED 1U    /* executed on a predicted state, which was right */
#define TRJITT_CLMM_HOW_FULL      2U    /* executed in its turn */

typedef struct TrjittClmmTxResult {
    TrjittSimErr err;
    uint32_t     tag;                   /* what `execute` said */
    uint64_t     units_consumed;        /* only with `units_known` */
    uint64_t     fee_lamports;
    uint8_t      units_known;
    uint8_t      how;                   /* TRJITT_CLMM_HOW_* */
    uint8_t      why;                   /* TRJITT_CLMM_FULL_*, when `how` is FULL; when CONFIRMED, why its own effect on
                                           a pool could not be predicted, or NONE */
    uint8_t      pad[5];
} TrjittClmmTxResult;

/* Zero-initialize; a zero field takes the default in brackets. */
typedef struct TrjittClmmOptions {
    uint32_t              threads;      /* [1] */
    uint32_t              state_only;
    uint32_t              min_units;    /* state_only: [200000] */
    uint32_t              window;       /* confirmed: how many transactions to run ahead [16 per thread] */
    uint32_t              keep_rent_exempt; /* state_only: a fee payer left below the rent-exempt minimum goes to full
                                           execution. The simulation engine does not check rent, an `execute` that does decides */
    uint32_t              n_images;
    const TrjittClmmImage *images;      /* [those of `trjitt_fission_clmm_images`] */
    TrjittSimOptions      sim;          /* fee and compute-unit settings; `sig_verify` and `check_blockhash` are the
                                           caller's to do first, and refused here */
    TrjittFissionExecute  execute;      /* how to execute in full [the simulation engine]. `state` has every account the
                                           transaction names whose value may differ from the snapshot's */
    void                 *execute_user;
} TrjittClmmOptions;

typedef struct TrjittClmmStats {
    uint64_t n_tx, n_swaps;             /* transactions, and those with a swap of a known kind */
    uint64_t n_reduced, n_failed;       /* by the reducer alone, and of those the ones that fail */
    uint64_t n_confirmed, n_full;
    uint64_t n_predicted;               /* confirmed: transactions whose effect on a pool the reducer gave */
    uint64_t n_wrong;                   /* ... and where execution then left the pool otherwise */
    uint64_t n_executions;              /* full executions, those that were thrown away too */
    uint64_t n_runs;                    /* calls of the reducer */
    uint64_t why[TRJITT_CLMM_FULL_COUNT];
    uint64_t prepare_ns, reduce_ns, execute_ns, total_ns;
} TrjittClmmStats;

typedef struct TrjittClmmBatch TrjittClmmBatch;

/* Run `txs[0 .. n)` in order on `snap`. The snapshot and the transactions are borrowed until the batch is
 * freed. NULL on bad arguments, lack of memory, or when `execute` gave up. */
TrjittClmmBatch          *trjitt_fission_clmm_run(const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n,
                                                  const TrjittClmmOptions *opts);
const TrjittClmmTxResult *trjitt_fission_clmm_results(const TrjittClmmBatch *b);
void                      trjitt_fission_clmm_stats(const TrjittClmmBatch *b, TrjittClmmStats *out);
/* Every account the batch changed, with its final state; `lamports == 0`: closed. */
size_t                    trjitt_fission_clmm_changed_accounts(const TrjittClmmBatch *b, const TrjittSimAccountUpdate **out);
void                      trjitt_fission_clmm_free(TrjittClmmBatch *b);

/* The venues' square-root price of a tick, and the tick of a price: `venue` is TRJITT_CLMM_IMAGE_WHIRLPOOL or
 * _RAYDIUM, `tick` within +-443636. */
void    trjitt_fission_clmm_tick_price(uint32_t venue, int32_t tick, uint64_t sqrt_price[2]);
int32_t trjitt_fission_clmm_price_tick(uint32_t venue, const uint64_t sqrt_price[2]);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_POOL_FISSION_CLMM_BATCH_H */
