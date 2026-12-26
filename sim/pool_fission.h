/*
 * pool_fission.h
 * Split execution of a batch of transactions that contend on the same accounts.
 *
 * Executed in order, such a batch is one long critical section: every transaction reads what
 * the one before it wrote to the pool. Almost none of a transaction's work depends on those
 * few bytes, though. This engine records, for each transaction, how its outcome depends on
 * the shared bytes, and then replays only that dependence in order:
 *
 *   Phase 1 (parallel): each transaction runs once on the batch's initial state under a
 *     taint-tracking sBPF interpreter that sits behind the simulation engine's executor hook
 *     (`trjitt_sim_worker_set_exec_hooks`), so accounts, syscalls, CPI and account rules are
 *     the engine's own. Every data byte and the lamports of the shared accounts are symbolic;
 *     everything else is concrete. The result is a *path*: the conditions on the shared bytes
 *     under which the run takes the same branches (guards), the values it stores to shared
 *     accounts and to its own accounts as expressions of the shared bytes, and the concrete
 *     rest (status, compute units, the post images of its own accounts).
 *     Transactions that name the same accounts in the same instructions and differ only in
 *     instruction-data bytes (one wallet sending many swaps) are one class: one of them is run,
 *     with the bytes that differ symbolic as well, and the path serves all of them.
 *   Fold (parallel): a shared byte no path of the batch stores to has one value for the whole
 *     batch, so reads of it become constants and guards on it are decided. What is left is the
 *     *residual tape*. Tapes that differ only in constants are one *shape*; the constants are
 *     the transaction's parameters. A transaction is then a `TrjittPoolDigest`: a shape and its
 *     parameters.
 *   Phase 2 (one thread): the digests are evaluated in order on the shared bytes. When a
 *     path's guards hold, its stores are applied; when no recorded path's guards hold, that one
 *     transaction is executed in full on the current state.
 *   Phase 3 (parallel): each transaction's own accounts take their recorded post image, with
 *     the bytes that depend on shared state filled in from Phase 2's outputs.
 *
 * The final account state, every transaction's status and its compute units are those of
 * executing the batch in order with `trjitt_sim_transaction` (`tests/pool_fission_conformance.c`
 * compares them byte for byte). Logs, return data and inner-instruction records are not produced
 * for transactions that take a recorded path.
 *
 * Nothing here names a program. A function a program calls with shared values and that
 * branches on them (128-bit division is the common one) is recorded as one operation and
 * re-run on the actual arguments; with `native_division` set, callees that are proved to divide
 * 128-bit numbers are evaluated natively instead.
 */
#ifndef TRJITT_POOL_FISSION_H
#define TRJITT_POOL_FISSION_H

#include "../include/trjitt_sim_engine.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- the residual tape ----------------------------------------------------------------------
 *
 * A shape's values are numbered: parameters `[0, n_params)`, the shape's constants
 * `[n_params, n_params + n_consts)`, then one value per operation in order. Every operand is a
 * value number. All values are 64-bit. LOAD reads the shared bytes as they were before the
 * transaction; STOREs are applied after every GUARD of the tape has held. */
enum {
    TRJITT_FX_NOP = 0,
    TRJITT_FX_CONST,        /* slicer only */
    TRJITT_FX_LOAD,         /* aux = width (1, 2, 4, 8), imm = arena offset; zero-extended */
    /* two operands a, b */
    TRJITT_FX_ADD, TRJITT_FX_SUB, TRJITT_FX_MUL, TRJITT_FX_DIV, TRJITT_FX_MOD,
    TRJITT_FX_SDIV, TRJITT_FX_SMOD, TRJITT_FX_OR, TRJITT_FX_AND, TRJITT_FX_XOR,
    TRJITT_FX_SHL, TRJITT_FX_SHR, TRJITT_FX_SAR,          /* shift count taken modulo 64 */
    TRJITT_FX_UMULH, TRJITT_FX_SMULH,
    TRJITT_FX_SHL32, TRJITT_FX_SHR32, TRJITT_FX_SAR32,    /* on the low halves, count modulo 32, zero-extended */
    TRJITT_FX_DIV32, TRJITT_FX_MOD32, TRJITT_FX_SDIV32, TRJITT_FX_SMOD32,
    TRJITT_FX_EQ, TRJITT_FX_NE, TRJITT_FX_LTU, TRJITT_FX_LEU, TRJITT_FX_LTS, TRJITT_FX_LES,
    TRJITT_FX_SET,          /* (a & b) != 0 */
    /* one operand a */
    TRJITT_FX_NEG, TRJITT_FX_ZEXT32, TRJITT_FX_SEXT32,
    TRJITT_FX_BSWAP16, TRJITT_FX_BSWAP32, TRJITT_FX_BSWAP64,
    /* a recorded call, re-run on its arguments: imm = index into the shape's calls. Defines the
     * callee's r0 and, in the `aux` values after it (held by CALLOUT operations), its outputs. */
    TRJITT_FX_CALLF, TRJITT_FX_CALLOUT,
    /* 128 by 128 bit unsigned division with remainder: (a, b) = dividend low, high; (c, d) =
     * divisor low, high. Defines the quotient's low half and, in the three values after it (held
     * by PART operations), its high half and the remainder's low and high halves. A zero divisor
     * is a path that does not hold. */
    TRJITT_FX_UDIVMOD128, TRJITT_FX_PART,
    /* exact sums: ACCZ clears two 128-bit accumulators, ACCA / ACCB add a to one, ACCEQ is 1
     * when they are equal */
    TRJITT_FX_ACCZ, TRJITT_FX_ACCA, TRJITT_FX_ACCB, TRJITT_FX_ACCEQ,
    /* effects */
    TRJITT_FX_GUARD,        /* the path holds only if (a != 0) == aux */
    TRJITT_FX_STORE,        /* aux = width, imm = arena offset: the low `aux` bytes of a */
    TRJITT_FX_OUT,          /* imm = slot: a value left for the other phases (never in a reduce tape, whose
                               outputs are its LOADs) */
    /* aux bytes of a program's read-only data at guest address a (a lookup table indexed by a
     * shared value); imm = which program, among those the shape names. An address outside the
     * data is a path that does not hold. Counted in `n_calls`: it needs the program's image. */
    TRJITT_FX_ROLOAD,
    /* two operands: eight bytes each compared as `memcmp` does, low byte first: 0 when equal, else
     * the difference of the first two bytes that differ (sign-extended) */
    TRJITT_FX_CMP8,
    /* Accesses at a computed place; in kept paths only (`TrjittPathStore`), never in a batch's shapes.
     * RANGE: a, when it lies between b and b + c (as unsigned distance), else the path does not hold.
     * LOADX, STOREX: LOAD and STORE at `imm` plus a RANGE's value (operand b). */
    TRJITT_FX_RANGE, TRJITT_FX_LOADX, TRJITT_FX_STOREX,
    TRJITT_FX_OP_COUNT
};

typedef struct TrjittFissionOp {
    uint8_t  op;
    uint8_t  aux;
    uint16_t a, b, c, d;
    uint16_t pad;
    uint32_t imm;
} TrjittFissionOp;              /* 16 bytes */

#define TRJITT_FISSION_MAX_PARAMS 32U   /* per shape */
#define TRJITT_FISSION_MAX_LOADS  64U   /* per shape */

/* What a reducer may do with a shape beyond evaluating it in order. */
#define TRJITT_FISSION_CLASS_SERIAL 0U /* general */
#define TRJITT_FISSION_CLASS_PREFIX 1U /* every store adds a parameter-only amount to what it loads, and every guard
                                          compares such a word with a parameter-only bound: a run of these reduces
                                          with a prefix sum */
#define TRJITT_FISSION_CLASS_RECIP  2U /* its 128-bit divisions divide by words that only take such additive stores:
                                          the divisors of a run are known before the run is reduced */

typedef struct TrjittFissionShape {
    uint64_t               hash;
    uint32_t               n_params, n_consts, n_ops, n_values;
    uint32_t               n_guards, n_stores, n_outs, n_calls, n_loads;
    uint32_t               klass;
    uint32_t               members;     /* digests of this shape */
    const TrjittFissionOp *ops;
    const uint64_t        *consts;
} TrjittFissionShape;

#define TRJITT_FISSION_NOOP     0xFFFFFFFFU /* nothing of this path depends on shared bytes or stores to them */
#define TRJITT_FISSION_FALLBACK 0xFFFFFFFEU /* no recorded path: execute in full */
#define TRJITT_FISSION_NONE     0xFFFFFFFDU

/* One recorded path of one transaction as Phase 2 sees it: a shape and where its parameters are
 * in the batch's parameter words (`trjitt_fission_params`). Transaction `i` owns digest `i`;
 * further paths of the same transaction are chained through `next`. A swap whose tape has one
 * varying constant is 16 + 8 bytes. */
typedef struct TrjittPoolDigest {
    uint32_t shape;             /* shape index, TRJITT_FISSION_NOOP or TRJITT_FISSION_FALLBACK */
    uint32_t next;              /* digest to try when this path's guards do not hold, or TRJITT_FISSION_NONE */
    uint32_t param_off;         /* first parameter word */
    uint32_t n_params;
} TrjittPoolDigest;             /* 16 bytes */

/* What Phase 2 leaves per transaction: which path held, and (at `out_off` of the batch's output
 * words, `trjitt_fission_out_words`) the shared words it read: the values of its LOADs in tape
 * order. Phase 3 recomputes everything else from those. */
typedef struct TrjittFissionOut {
    uint32_t taken;             /* digest whose path held, or TRJITT_FISSION_FALLBACK */
    uint32_t out_off;
} TrjittFissionOut;             /* 8 bytes */

/* Why a transaction has no recorded path. */
enum {
    TRJITT_FISSION_BAIL_NONE = 0,
    TRJITT_FISSION_BAIL_TAPE,           /* more nodes, guards or sinks than a path may hold */
    TRJITT_FISSION_BAIL_FOREIGN_WRITE,  /* a store whose legality depends on shared bytes */
    TRJITT_FISSION_BAIL_HOT_META,       /* a shared account was resized, reassigned or closed */
    TRJITT_FISSION_BAIL_POISON,         /* a value left behind by a summarized call was read */
    TRJITT_FISSION_BAIL_LOOKUP_TABLE,   /* the message loads accounts through a lookup table that the snapshot does not have */
    TRJITT_FISSION_BAIL_BUILTIN,        /* a builtin instruction with shared operands that is not modelled */
    TRJITT_FISSION_BAIL_PARAMS,         /* more than TRJITT_FISSION_MAX_PARAMS parameters */
    TRJITT_FISSION_BAIL_OUTS,           /* more than TRJITT_FISSION_MAX_LOADS shared words read */
    TRJITT_FISSION_BAIL_ENGINE,         /* the engine could not run it (overlay bounds) */
    TRJITT_FISSION_BAIL_ALIAS,          /* it names an account twice, or is not a message the grouping understands */
    TRJITT_FISSION_BAIL_NOT_HERE,       /* paths of its family are recorded, but it can take none of them */
    TRJITT_FISSION_BAIL_FEW,            /* too few transactions like it for recording to pay */
    TRJITT_FISSION_BAIL_ASKED,          /* `trjitt_fission_set_full` */
    TRJITT_FISSION_BAIL_RENT,           /* `keep_rent_exempt`: it leaves an account below the rent-exempt minimum */
    TRJITT_FISSION_BAIL_CONTRADICTED,   /* `certify`: `execute` had another outcome */
    TRJITT_FISSION_BAIL_COUNT
};

#define TRJITT_FISSION_HOW_PATH     0U  /* a recorded path held */
#define TRJITT_FISSION_HOW_FALLBACK 1U  /* executed in full during Phase 2 */

typedef struct TrjittFissionTxResult {
    TrjittSimErr err;
    uint32_t     how;           /* TRJITT_FISSION_HOW_* */
    uint64_t     units_consumed;
    uint64_t     fee_lamports;
    uint8_t      path;          /* which recorded path held (0 = the one of the initial state) */
    uint8_t      bail;          /* TRJITT_FISSION_BAIL_* when it had no recorded path */
    uint8_t      pad[2];
    uint32_t     tag;           /* what `execute` said of this transaction, or of the one that stood for its path */
} TrjittFissionTxResult;

/* Full execution by the caller, for one that has a runtime of its own whose outcomes are the ones
 * that count (a validator). Transaction `tx` is to be run on the batch's snapshot with
 * `state[0 .. n_state - 1]` laid over it: every shared account the transaction names, as it is at
 * that point of the batch. Nothing is to be kept of the run. `out` takes what came of it. Called
 * on thread `thread` of the engine (0 is the caller's), on several at once. Nonzero gives up the
 * batch: the phase that made the call returns -1. */
typedef struct TrjittFissionRun {
    TrjittSimErr err;           /* TRJITT_SIM_OK, TRJITT_SIM_IX_ERR_CUSTOM with `ix_index` and `custom_code`, or any
                                   other kind for a failure without a custom code */
    uint32_t     tag;           /* the caller's: returned in the result of every transaction this run decides */
    uint64_t     units_consumed, fee_lamports;
    uint32_t     n_post, pad;
    /* One per account the transaction may write, in message order, as the batch is to go on with it
     * (after a failure: what remains is the fee). `data` stays the caller's, or is that of `state`;
     * it is read before the next call on the same thread. */
    TrjittSimAccountPost post[TRJITT_SIM_MAX_TX_ACCOUNTS];
} TrjittFissionRun;
typedef int (*TrjittFissionExecute)(void *user, uint32_t thread, size_t tx,
                                    const TrjittSimAccountUpdate *state, size_t n_state, TrjittFissionRun *out);

/* `certify`: which transactions that took a recorded path are run through `execute` as well, on
 * the state they met, and compared: outcome, compute units, fee and every account they may write.
 * A path that is contradicted is not used, and the batch is reduced again without it. */
#define TRJITT_FISSION_CERTIFY_NONE  0U
#define TRJITT_FISSION_CERTIFY_PATHS 1U     /* the first one on each recorded path */
#define TRJITT_FISSION_CERTIFY_ALL   2U     /* every one */

/* Zero-initialize; a zero field takes the default in brackets. */
typedef struct TrjittFissionOptions {
    uint32_t         threads;           /* threads of phases 1 and 3 [1] */
    const uint32_t  *cpus;              /* thread i runs on cpus[i % n_cpus] */
    uint32_t         n_cpus;
    uint32_t         max_paths;         /* recorded paths per family, 1..32 [2] */
    uint32_t         min_members;       /* a path is recorded when about this many transactions that would take it are still
                                           to come; fewer are executed in full [8] */
    uint32_t         native;            /* 0: compile tapes to native code where there is a generator; 1: interpret them;
                                           2: run both and count disagreements (`native_mismatches`) */
    uint32_t         summarize_guards;  /* a call that branches on shared values this often becomes one operation [3] */
    uint64_t         native_division;   /* 1: Phase 2 divides natively where a program calls Rust's `u128_div_rem` (r1 = pointer to
                                           quotient low, high, remainder low, high; r2:r3 dividend; r4:r5 divisor). A function is taken for
                                           that only with a proof: `trjitt_certify_intrinsic_cost` is asked once for each. The proof gives the
                                           compute units as well, as a function of the operands, so nothing is re-run
                                           [0: every summarized call is re-run]. A path store does this for the tapes it runs
                                           with unproved memos; its proved code runs the callee's functions */
    TrjittSimOptions sim;               /* fee and compute-unit settings of every transaction; collection flags are ignored */
    TrjittFissionExecute execute;       /* how to execute in full [the simulation engine] */
    void            *execute_user;
    uint32_t         certify;           /* TRJITT_FISSION_CERTIFY_*; needs `execute` */
    uint32_t         keep_rent_exempt;  /* a path holds only while every account whose lamports it changes is left with the
                                           rent-exempt minimum of the snapshot's rent. The simulation engine does not check
                                           rent when a transaction ends; an `execute` that does decides the others */
    uint32_t         external_threads;  /* start no threads: threads 1 .. threads - 1 are the caller's (`trjitt_fission_serve`) */
} TrjittFissionOptions;

typedef struct TrjittFissionStats {
    uint64_t n_tx, n_hot, hot_bytes, written_bytes;
    uint64_t group_ns, extract_ns, fold_ns, reduce_ns, post_ns;    /* the first three are Phase 1 */
    uint64_t admit_ns, derive_ns, build_ns;            /* parts of fold_ns: checking every transaction against the recorded
                                                          paths, its program addresses, and generating code */
    uint64_t n_rounds, n_refolds;                      /* rounds of recording; those in which more shared bytes became variable */
    uint64_t n_path0, n_alt, n_noop, n_fallback;       /* how transactions were decided in Phase 2 */
    uint64_t n_settled, settle_ns;                     /* ... and in Phase 1: failures that nothing the batch changes has a part in, and
                                                          the time for finding them */
    uint64_t n_bail[TRJITT_FISSION_BAIL_COUNT];        /* transactions without a recorded path, by reason */
    uint64_t n_digests, n_shapes;
    uint64_t n_families;                               /* sets of transactions of one structure, which share recorded paths */
    uint64_t n_classes;                                /* ... and name the same shared accounts, which share folded tapes */
    uint64_t n_slices;                                 /* transactions run under the slicer */
    uint64_t n_derivations;                            /* program-address derivations checked, one per transaction and query */
    uint64_t code_bytes, n_native;                     /* native code generated, tapes and callees it covers */
    uint64_t ops_evaluated, guard_misses, calls_replayed, calls_native;
    uint64_t raw_nodes, raw_guards;                    /* before folding, summed over paths */
    uint64_t insns, tainted_insns, sliced_frames, native_frames, summarized_calls;
    uint64_t fallback_ns;                              /* part of reduce_ns spent executing in full */
    uint64_t native_mismatches;                        /* with `native == 2`: tapes whose native code and interpretation disagreed */
    uint64_t claims_refuted;                           /* native divisions that the callee's own code contradicted: a mistake of this engine */
    uint64_t n_certified, certify_ns;                  /* transactions `execute` was asked to confirm */
    uint64_t n_contradicted;                           /* ... and those where it did not */
    uint64_t fold_invalidated;                         /* 1: a full execution changed a shared account in a way folds rely on not to happen; the
                                                          transactions that name it ran in full from there on */
} TrjittFissionStats;

typedef struct TrjittFissionBatch TrjittFissionBatch;

/* For callers that load the library at run time and declare these types themselves: a digest of the
 * size of every structure that crosses the interface, and of the version of what they mean. */
#define TRJITT_FISSION_ABI_VERSION 2ULL
#define TRJITT_FISSION_ABI_STEP(h, size) (((h) ^ (uint64_t)(size)) * 0x100000001B3ULL)
uint64_t trjitt_fission_abi(void);

/* `txs[0 .. n - 1]` in execution order on `snap`. The snapshot and the transactions are borrowed
 * until the batch is freed. NULL on bad arguments or lack of memory. */
TrjittFissionBatch *trjitt_fission_new(const TrjittSimSnapshot *snap, const TrjittSimTx *txs,
                                       size_t n, const TrjittFissionOptions *opts);
/* The next batch on the same engine: threads, their memory and the options stay, everything the
 * last batch gave out becomes invalid. 0, or -1 (then only `trjitt_fission_free` is left to do). */
int                 trjitt_fission_rebind(TrjittFissionBatch *b, const TrjittSimSnapshot *snap, const TrjittSimTx *txs, size_t n);
void                trjitt_fission_free(TrjittFissionBatch *b);

/* With `external_threads`. `trjitt_fission_new` takes no batch then (`snap` and `txs` NULL, `n` 0);
 * every batch comes through `trjitt_fission_rebind`. Between `open` and `close` each of the threads
 * 1 .. threads - 1 has to be in `trjitt_fission_serve`, which returns after `close`; a phase does
 * not end before all of them have taken part. Everything but `serve` belongs to one thread. Results
 * stay readable after `close`. */
void                trjitt_fission_open(TrjittFissionBatch *b);
void                trjitt_fission_serve(TrjittFissionBatch *b, uint32_t thread);
void                trjitt_fission_close(TrjittFissionBatch *b);

/* Between taking up a batch and `extract`: transactions with `full[i] != 0` are executed in full
 * whatever they look like. Borrowed until the extraction is done. */
int                 trjitt_fission_set_full(TrjittFissionBatch *b, const uint8_t *full);

int trjitt_fission_extract(TrjittFissionBatch *b);   /* Phase 1 and the fold */
int trjitt_fission_reduce(TrjittFissionBatch *b);    /* Phase 2 */
int trjitt_fission_post(TrjittFissionBatch *b);      /* Phase 3 */

const TrjittFissionTxResult *trjitt_fission_results(const TrjittFissionBatch *b);
void                         trjitt_fission_stats(const TrjittFissionBatch *b, TrjittFissionStats *out);

/* Every account the batch changed, with its final state, valid until the batch is freed. An
 * account the batch closed has `lamports == 0`. */
size_t trjitt_fission_changed_accounts(const TrjittFissionBatch *b, const TrjittSimAccountUpdate **out);

/* ---- what another reducer needs (`gpu/pool_fission`) ------------------------------------------
 * The shared bytes are one arena: for each shared account its lamports (8 bytes) and its data,
 * at the offsets LOAD and STORE use. */
const TrjittPoolDigest   *trjitt_fission_digests(const TrjittFissionBatch *b, size_t *count);
const uint64_t           *trjitt_fission_params(const TrjittFissionBatch *b, size_t *count);
uint32_t                  trjitt_fission_shape_count(const TrjittFissionBatch *b);
const TrjittFissionShape *trjitt_fission_shape(const TrjittFissionBatch *b, uint32_t i);
/* The arena before Phase 2 (after it: the final shared bytes). */
const uint8_t            *trjitt_fission_arena(const TrjittFissionBatch *b, size_t *len);
/* Phase 2's per-transaction records, and the output words they index (`count` of them; the
 * offsets are fixed by the extraction, so another reducer writes to the same places). */
const TrjittFissionOut   *trjitt_fission_outs(const TrjittFissionBatch *b);
const uint64_t           *trjitt_fission_out_words(const TrjittFissionBatch *b, size_t *count);
/* Take Phase 2's result from another reducer instead of running `trjitt_fission_reduce`: the
 * final arena, which digest held for each transaction, and the output words. Every `taken` must
 * be a digest of its transaction; a reducer that meets a transaction with no path that holds has
 * to stop there. */
int trjitt_fission_reduce_external(TrjittFissionBatch *b, const uint8_t *arena, size_t arena_len,
                                   const uint32_t *taken, const uint64_t *out_words);

/* Evaluate one digest on `arena`. Returns 1 and applies its stores when its guards hold, 0 (and
 * leaves the arena alone) when they do not. `out` receives the shared words it read (at most
 * TRJITT_FISSION_MAX_LOADS). Not for use while a phase of the batch is running. */
int trjitt_fission_eval(const TrjittFissionBatch *b, const TrjittPoolDigest *d, uint8_t *arena, uint64_t *out);

/* The functions an extracted batch recorded as one operation. */
typedef struct TrjittFissionCallee {
    uint8_t  elf_sha256[32];
    uint64_t entry_pc;
    uint64_t sites;             /* calls of it in the batch's shapes */
    uint32_t n_in, n_out;       /* memory words it reads from its caller, and stores to it */
    uint32_t intrinsic, pad;    /* TRJITT_FX_UDIVMOD128: with `native_division`, proved to be that */
} TrjittFissionCallee;
uint32_t trjitt_fission_callees(const TrjittFissionBatch *b, TrjittFissionCallee *out, uint32_t cap);

/* ---- paths that are kept ------------------------------------------------------------------------
 *
 * A batch folds its paths against the bytes nothing in it writes, so what it recorded ends with it.
 * A path store keeps paths for good. All that can differ between two transactions of one *structure*
 * is an input of the path, read when it runs: every byte and the lamports of every account that is
 * not a program, the addresses, the instruction data and the clock. A path whose guards hold gives
 * the outcome of executing the transaction, in whatever block that is.
 *
 * Two transactions have one structure when they have the same header, the same instructions over
 * the same positions with data of the same lengths (and the same ComputeBudget requests), the same
 * programs, and at every other position accounts of the same owner, length and flags.
 *
 * With both TRJITT_SIM_HOST_* rules this is asked of a normal form, not of the message: without its
 * ComputeBudget instructions, whatever they say, wherever they stand and however many there are, without
 * accounts that no other instruction names, and with the rest in the order in which the instructions name
 * them. So it does not matter how a wallet sorts its accounts or what it asks for. The outcome is that of the
 * message as it is: its instruction's number, its account positions, and 150 compute units for every
 * ComputeBudget instruction that ran.
 *
 * A transaction with a durable nonce begins with an instruction that advances it. A host that has done that says so
 * (TRJITT_SIM_HOST_NONCE), and the instruction is left out like the others: a path is the same for both kinds of message.
 *
 * The limit of compute units is no part of the structure. A path holds for every limit that what it takes
 * fits in, and for no lower one.
 *
 * The published paths of a structure, up to eight, are one piece of code besides: what they have in common runs
 * once, up to the guards on which they part.
 *
 * An account may be reached at a place the path computes, like the next entry of a ring buffer: the
 * bytes move with the index, under guards that keep them inside the account and apart from all else
 * the path touches.
 *
 * Program addresses are derived when the path runs, from whatever their seeds then hold: seeds of the
 * recorded lengths at the recorded places, up to 224 bytes of them. The answers are remembered. So a path
 * that is recorded from one user's transaction, with his token accounts, holds for another's.
 *
 * Not recorded: transactions that resize, create or close an account, and what a batch cannot record either.
 * A message with lookup tables is resolved by the caller (`trjitt_sim_tx_resolve`), who has the accounts.
 *
 * Rent, the epoch schedule, the last restart slot and the options are taken to stay as they are for
 * the life of the store. No address may be named twice by a transaction.
 *
 * The recorder is not proved, what it records is checked: `trjitt_path_record` hands the tape, the programs
 * and the transaction's shape (its accounts and instructions) to `trjitt_certify_fission_tape`, whose
 * acceptance implies that the tape does what the transaction does wherever its guards hold, with the calls
 * its programs make to each other and to the System program (`certifyFissionTape_sound`,
 * `Trjitt/Decompile/FissionTapeSound.lean`; the transaction on the reference machine is
 * `Trjitt/Decompile/FissionTx.lean`), with any limit of compute units the tape's units are within. A path it does not accept is not kept: `n_unproved`
 * counts them, and `trjitt_path_record` gives the reason TRJITT_PATH_BAIL_UNPROVED. Outside the theorem: that a transaction which takes the
 * path has the shape (`fx_norm` puts it into its normal form, `fx_in_kin` compares them), what the runtime checks around the programs (fee, rent,
 * balances, who may write to an account).
 *
 * A path that is kept has machine code for this host, x86-64 or ARM64, that is proved to do what its tape says: the library's own compiler makes it
 * (`trjitt_lower_tapes`; `x64_paths_run`, `arm64_paths_run`, `Trjitt/Decompile/TapeRun.lean` and `TapeMachine.lean`). Where there is none, or it does not
 * hold for the very transaction it was recorded from, the path is not kept: `n_no_code`, TRJITT_PATH_BAIL_NO_CODE. What is left to trust is
 * `pool_fission_proved.c`, which sets up a run and stores what it computed.
 *
 * One thread may record (`trjitt_path_record`, `_try`, `_publish`) while another runs transactions
 * (`trjitt_path_run`), and any number may run them at once: they take no lock and wait for nobody. Any may drop
 * a path. What is recorded is used only once it is published, so that
 * the caller can hold it against an execution of its own first. */
typedef struct TrjittPathStore TrjittPathStore;

typedef struct TrjittPathAccount {
    uint64_t         *lamports;     /* both are read where they are, and written by a path that holds, but not */
    uint8_t          *data;         /* with `TrjittPathCall.write`; NULL when there is none */
    const uint8_t    *owner;        /* 32 bytes; of an account that is not there: all zero */
    uint64_t          data_len;
    TrjittSimProgram *program;      /* of an account that is a program the engine can run, else NULL */
    uint8_t           executable;
    uint8_t           pad[7];
} TrjittPathAccount;

typedef struct TrjittPathOutcome {
    TrjittSimErr err;
    uint32_t     path;              /* its number: from 0, never used again */
    uint32_t     tag;               /* the caller's, given when it was published */
    uint32_t     pad;
    uint64_t     units_consumed, fee_lamports;
    uint64_t     wrote[2];          /* accounts it may have changed, by position */
} TrjittPathOutcome;

typedef struct TrjittPathStats {
    uint64_t n_structures, n_paths, n_native;
    uint64_t n_run, n_held, n_tried;            /* transactions looked up, of those on a path, tapes run for them */
    uint64_t n_recorded, n_published, n_given_up, n_dropped, record_ns;
    uint64_t ops;                               /* operations in the tapes of all paths */
    uint64_t windows;
    uint64_t n_unproved;                        /* of those given up, the ones whose tape was not proved to do what the programs do */
    uint64_t certify_ns;                        /* part of record_ns */
    uint64_t n_no_code;                         /* of those given up, the ones for which no proved code was found */
    uint64_t code_ns;                           /* of record_ns: to write, check and compile the code */
} TrjittPathStats;

#define TRJITT_PATH_BAIL_KNOWN   101U   /* it recorded a path the store has, and which did not hold */
#define TRJITT_PATH_BAIL_FULL    102U   /* the store has no room: start another */
#define TRJITT_PATH_BAIL_UNPROVED 103U  /* the tape was not proved to do what the programs do */
#define TRJITT_PATH_BAIL_NO_CODE 106U   /* the tape was proved, but there is no code that is proved to do what it does */
#define TRJITT_PATH_BAIL_LIMIT   104U   /* the transaction runs out of compute units before its programs end */
#define TRJITT_PATH_BAIL_CALL    105U   /* a call that ends in an error which is not a program's own, or makes too many calls */

/* `sim`: fee and compute-unit settings, as in `TrjittFissionOptions`. A transaction with TRJITT_SIM_HOST_*
 * rules is of another structure than one without. With both rules the fee is not in the accounts: they are
 * given, and left, as if it had been paid before. */
TrjittPathStore *trjitt_path_store_new(const TrjittSimOptions *sim, uint32_t keep_rent_exempt, uint32_t max_paths);
void             trjitt_path_store_free(TrjittPathStore *s);

/* The same store for several processes: one records, any may run transactions, publish or drop. The
 * store and all that a run looks at lie in `data`, the paths' code in `code_w`. Every process maps both
 * at the same addresses, the code a second time at `code_x` where it runs; the two may be one mapping
 * per process, writable in the one that records (`code_w == code_x`) and executable in the others.
 * At `calls`, the same address again, each process has TRJITT_PATH_CALLS words of its own, filled in by
 * `trjitt_path_attach`. Programs are compared by their addresses in the process that records, and only
 * there looked into. A run makes no system call.
 * With `code_w == code_x`, the process that records cannot try the path: another one does
 * (`trjitt_path_try`), and publishes it. */
#define TRJITT_PATH_CALLS 8U
typedef struct TrjittPathRegion {
    void        *data;   size_t data_size;
    void        *code_w, *code_x; size_t code_size;
    const void **calls;
} TrjittPathRegion;
TrjittPathStore *trjitt_path_store_new_shared(const TrjittSimOptions *sim, uint32_t keep_rent_exempt, uint32_t max_paths, const TrjittPathRegion *r);
void             trjitt_path_attach(const void **calls);

/* Run `tx` on `accts` (one per address, in order) by a recorded path. 1 when one held: the accounts
 * are as executing it leaves them. 0 when none did: nothing was changed. No two threads may have the same
 * account's memory at the same time. */
int  trjitt_path_run(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *accts,
                     const TrjittSimClock *clock, TrjittPathOutcome *out);

/* ---- guards that hold as long as nothing they read changes ----
 *
 * Whoever runs paths can keep a memo, for one thread. It has, for the paths that held last, the words that
 * their guards read: of accounts, addresses and instruction data, and what addresses were derived from them. While
 * those are the same, the guards are not evaluated and the addresses not derived (`memoRun_eq`,
 * `Trjitt/Decompile/GuardMemo.lean`). This asks nothing of the caller, on whatever fork the accounts are: the words
 * themselves are compared.
 *
 * With a stamp for an account not even that. `version` names a state of an account, its address, owner, lamports and data:
 * two accounts, or one at two times or on two forks, may have the same version only if they are the same. A slot
 * number is no such name, nor a count of writes that two forks both go on from. 0: not known. `dirty`: what may have been
 * written since; bit `i % 64` for the 8 bytes at `8 * i` of the lamports and the data after them (so bit 0 for the lamports). A path that holds adds what it
 * writes, or sets `version` to 0. Whatever else changes an account has to do the same, and a new version starts with `dirty` 0. */
typedef struct TrjittPathMemo TrjittPathMemo;
typedef struct TrjittPathStamp { uint64_t version, dirty; } TrjittPathStamp;
typedef struct TrjittPathMemoStats { uint64_t n_run, n_known, n_part; } TrjittPathMemoStats;    /* runs with a memo that held or not; those that held with all the words
                                                                                                    as before, and with some of them */
/* The memory is the caller's, on a multiple of 64 bytes, and may be used with any stores; 64 entries are half a megabyte. */
size_t           trjitt_path_memo_footprint(uint32_t entries);
TrjittPathMemo  *trjitt_path_memo_init(void *mem, size_t size);
void             trjitt_path_memo_stats(const TrjittPathMemo *m, TrjittPathMemoStats *out);
/* Kept paths run as code that is proved to do what they do. The blocks that a memo leaves out are not: they are written by the C generator of
 * `pool_fission_jit.c`, for x86-64 only. So a memo is used, and paths are compiled a second time for it, only in a store that was told so before it recorded
 * anything; in any other it makes no difference. */
void             trjitt_path_store_unproved_memos(TrjittPathStore *s);
/* `trjitt_path_run` with a memo, and with a stamp for each account or NULL. Without a memo it is `trjitt_path_run`, with one difference: proved code has
 * a prologue that turns most transactions away that it is not for, and with stamps the prologue does not ask again what it found at the same versions.
 * The proved code asks everything itself, so what a path leaves does not depend on the stamps. */
int  trjitt_path_run_memo(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *accts, TrjittPathStamp *stamps,
                          const TrjittSimClock *clock, TrjittPathMemo *memo, TrjittPathOutcome *out);
/* `trjitt_path_run_memo` for a host whose accounts are read in place and copied only when a path holds (`write` as in `TrjittPathCall`). */
int  trjitt_path_run_write(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *accts, TrjittPathStamp *stamps,
                           const TrjittSimClock *clock, TrjittPathMemo *memo,
                           void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user,
                           TrjittPathOutcome *out);

/* ---- one call and what is below it ----
 *
 * A message with TRJITT_SIM_HOST_CALL(h) among its `host_rules` is one instruction, a transaction's own (`h` = 1) or a program that
 * another one calls (`h` > 1), together with everything it calls in turn. It has both other TRJITT_SIM_HOST_* rules too, its `cu_limit` is what
 * is left for it, its accounts are the instruction's (each once, the signers first, as they are at that moment) and its program, with the
 * rights they have in the instruction. It is recorded, published and run like a transaction, and is never of one structure with one, or with a
 * call at another height: `sol_get_stack_height` gives the programs their own (`certifySubtrace_sound`,
 * `Trjitt/Decompile/FissionInvoke.lean`). So a swap that a router calls runs on a path whatever the route and the rest of the transaction are.
 *
 * Paths end in success or in an error of a program (TRJITT_SIM_IX_ERR_CUSTOM). A path writes return data like an account. The host
 * checks, as for any call, before: that the caller may give these rights, that no program below is one that is on the stack already (but for
 * one that calls itself), how deep calls may go; and after: the balances. `room` is how many more instructions the transaction may
 * have; a path with more calls than that does not hold.
 *
 * Nothing is written before a path holds, and then only the bytes it stores. A host whose accounts are not simply there to be written (they are
 * shared until somebody writes, or it notes which bytes change) gives `write`: it is called for each run of bytes that a path stores, after
 * all guards held and in order, and puts them in place itself. Then `lamports` and `data` of the accounts are only read, and not any more once
 * the first `write` is called. A path that holds always comes to its end: `write` cannot refuse. */
#define TRJITT_PATH_LAMPORTS UINT64_MAX
typedef struct TrjittPathCall {
    /* in: or NULL. `bytes[0 .. len - 1]` go to the data of `accts[account]` from `offset`, or, with TRJITT_PATH_LAMPORTS for the offset, are
     * its lamports (`len` is 8). */
    void   (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len);
    void    *user;
    uint32_t room;                  /* in: calls it may make */
    uint32_t n_calls;               /* out: calls it made, at any depth, itself not counted */
    uint32_t ret_len, pad;          /* what it returned; 0: nothing */
    uint8_t  ret_program[32];
    uint8_t  ret[TRJITT_SIM_MAX_RETURN_DATA];
} TrjittPathCall;
/* `trjitt_path_run_memo` and `trjitt_path_try` for a call, whose `tx` those two do not take. */
int  trjitt_path_run_call(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *accts, TrjittPathStamp *stamps,
                          const TrjittSimClock *clock, TrjittPathMemo *memo, TrjittPathCall *call, TrjittPathOutcome *out);
int  trjitt_path_try_call(TrjittPathStore *s, uint32_t path, const TrjittSimTx *tx, const TrjittPathAccount *accts,
                          const TrjittSimClock *clock, TrjittPathCall *call, TrjittPathOutcome *out);

/* ---- results that wait ----
 *
 * A transaction can run before its turn, on accounts that others may still change. `trjitt_path_run_receipt` is `trjitt_path_run` for that: it changes nothing, and
 * writes down what the path read and what it would store. When it is the transaction's turn, `trjitt_path_take` compares, and stores.
 *
 * A receipt stands if the accounts are what the path read of them: the same bytes at the places it loads from, whatever else has changed. And a word that the
 * path only adds to, takes from and compares may have more or less in it, as long as every comparison comes out as it did: lamports, the amount of a token account, a program's own
 * counter. The path would have done the same and left as much more or less. That is `take_sound` (`Trjitt/Decompile/PathTakeSound.lean`), and `certified_take` says it of the programs. The footprint is computed by Lean from the
 * tape that was certified, when the path is recorded. That this file compares and stores what those say is tested (`tests/path_take_conformance.c`).
 *
 * What the caller has to see to: it is the same transaction, with the same limit of compute units, and the clock is the same. An account whose version
 * he knows to be the same he need not have compared. Programs and other accounts marked `whole` require that assurance. A bounded computed load can
 * instead appear as a byte span in the reads. What he checks around a transaction (fee, rent, balances) he checks at its turn as for a path that runs then.
 *
 * A receipt is one piece of memory without pointers. */
typedef struct TrjittPathForm { uint64_t data_len; uint8_t owner[32]; uint32_t account, executable; } TrjittPathForm;
/* `len` bytes at `offset` of the data, or the lamports (TRJITT_PATH_LAMPORTS, `len` 8). `at`: where the receipt has them. */
typedef struct TrjittPathBytes { uint64_t offset; uint32_t account, len, at, pad; } TrjittPathBytes;
/* A word that moves: what was found, and the least and the most there may be. */
typedef struct TrjittPathMove { uint64_t offset, found, least, most; uint32_t account, pad; } TrjittPathMove;
/* The 8 bytes at `at` of the receipt, among those to be stored, have as much more or less in them as there is in word `move`. */
typedef struct TrjittPathAdjust { uint32_t at, move; } TrjittPathAdjust;
typedef struct TrjittPathReceipt {
    TrjittPathOutcome out;
    uint64_t whole[2];              /* accounts, by position, that have to be of the same version */
    uint32_t size;                  /* bytes, all in all; 0: it was taken */
    uint32_t n_form, n_read, n_move, n_store, n_adjust;
    uint32_t form, read, move, store, adjust;       /* where those are: arrays of TrjittPathForm, ..Bytes, ..Move, ..Bytes, ..Adjust */
    uint32_t pad;
} TrjittPathReceipt;
/* `r`: `room` bytes, on a multiple of 8. 0 when no path holds, or the receipt has no room. Not for calls. */
int  trjitt_path_run_receipt(TrjittPathStore *s, const TrjittSimTx *tx, const TrjittPathAccount *accts, const TrjittSimClock *clock, TrjittPathReceipt *r, size_t room);
/* Canonical power-of-two chunk shift mapping [0, data_len) across 64 chunks
 * (minimum 4 bytes per chunk for data_len <= 256 B; matches WaveState's
 * fd_wavestate_chunk_shift and Trjitt.Decompile.DeltaLens.waveStateChunkShift). */
static inline uint32_t trjitt_path_chunk_shift(uint64_t data_len) {
    uint32_t shift = 2U;
    while (data_len > (64ULL << shift) && shift < 24U) shift++;
    return shift;
}
/* 64-bit chunk mask covering account data bytes [off, off + len) at chunk shift `shift`
 * (matches WaveState's fd_wavestate_chunk_range_mask and EarlyKernel.chunkMark). */
static inline uint64_t trjitt_path_chunk_range_mask(uint64_t off, uint64_t len, uint32_t shift) {
    if (!len) return 0ULL;
    const uint64_t c0 = off >> (shift & 63U);
    if (c0 >= 63ULL) return 1ULL << 63;
    const uint64_t end = (len - 1ULL > UINT64_MAX - off) ? UINT64_MAX : (off + len - 1ULL);
    uint64_t c1 = end >> (shift & 63U);
    if (c1 > 63ULL) c1 = 63ULL;
    const uint64_t cnt = c1 - c0 + 1ULL;
    return (cnt >= 64ULL ? UINT64_MAX : ((1ULL << cnt) - 1ULL)) << c0;
}
/* Is it still so, and if it is, store. `same`: accounts, by position in the transaction, that are of the version the path ran on. Of these `accts` need only have `lamports` and `data`
 * for `write` to be NULL, and nothing if it is not. `write` as in `TrjittPathCall`. 1: stored, `r->out` is the outcome, and the receipt is used up. 0: nothing was changed,
 * and `why` (or NULL) is the account that is not as it was. */
int  trjitt_path_take(TrjittPathReceipt *r, const uint64_t same[2], const TrjittPathAccount *accts,
                      void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user, uint32_t *why);
/* As `trjitt_path_take`, with per-account 64-bit `dirty_chunks` masks (indexed by transaction account position, or NULL for all chunks dirty)
 * at canonical chunk shift `trjitt_path_chunk_shift(data_len)`. For a changed account with matching `(owner, executable, data_len)`, any non-lamports
 * read slice or data move whose chunk range is disjoint from `dirty_chunks[account]` is proven unchanged without touching `accts[account].data`
 * (0 cache misses, 0 `memcmp`); overlapping chunks and all lamports reads/moves still validate exactness and `[least, most]` rooms. */
int  trjitt_path_take_chunks(TrjittPathReceipt *r, const uint64_t same[2], const uint64_t *dirty_chunks, const TrjittPathAccount *accts,
                             void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user, uint32_t *why);

/* Record the path `tx` takes on `snap`, which holds `accts` as they are, their programs and the
 * clock. Returns the path's number, or the negated reason (TRJITT_FISSION_BAIL_* or
 * TRJITT_PATH_BAIL_*) for which there is none. Nothing is changed. */
int64_t trjitt_path_record(TrjittPathStore *s, const TrjittSimSnapshot *snap, const TrjittSimTx *tx,
                           const TrjittPathAccount *accts);
/* `trjitt_path_run` with that one path, published or not. `tx` is of the structure it was recorded from. */
int  trjitt_path_try(TrjittPathStore *s, uint32_t path, const TrjittSimTx *tx, const TrjittPathAccount *accts,
                     const TrjittSimClock *clock, TrjittPathOutcome *out);
/* From here on `trjitt_path_run` uses it. */
void trjitt_path_publish(TrjittPathStore *s, uint32_t path, uint32_t tag);
void trjitt_path_drop(TrjittPathStore *s, uint32_t path);
void trjitt_path_stats(TrjittPathStore *s, TrjittPathStats *out);
/* Like `trjitt_fission_abi`, for what is declared here. */
uint64_t trjitt_path_abi(void);

/* Print a shape's tape. */
void trjitt_fission_dump_shape(const TrjittFissionBatch *b, uint32_t i, void *file);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_POOL_FISSION_H */
