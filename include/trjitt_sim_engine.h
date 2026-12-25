/*
 * trjitt_sim_engine.h
 * Provider simulation engine: `simulateTransaction`, ordered bundle simulation and batched
 * counterfactual quotes over one immutable slot snapshot.
 *
 *   1. `TrjittSimSnapshot`: accounts, sysvars, address lookup tables, the blockhash queue and
 *      compiled programs for one slot, built once and then shared read-only by any number of
 *      workers.
 *   2. `TrjittSimWorker`: one per thread. It never modifies the snapshot. Writes go to a
 *      per-worker overlay of 64-byte lines tagged with a `sim_epoch`; starting the next
 *      simulation is `sim_epoch++` and a handful of counter resets, with no allocation and
 *      no pass over the overlay.
 *        - An account of up to 32 KiB is staged: its bytes are copied into the call frame's
 *          contiguous input image for the run and the lines the program changed are written
 *          to the overlay afterwards.
 *        - A larger account is mapped onto the snapshot copy-on-write: only the 64-byte lines
 *          a program stores to are copied, whatever the account's size.
 *        - Guest stack, heap and the input image are zero wherever a program has not written
 *          in the current run, as on a validator; nothing of an earlier simulation is visible.
 *      Results carry `err`, `unitsConsumed`, ordered `logs[]`, `returnData`, `innerInstructions`
 *      with stack heights and requested post-simulation `accounts[]`.
 *   3. `TrjittSimEngine`: a worker pool and `trjitt_sim_quote_batch`, which evaluates many
 *      variations of one transaction:
 *        - Gear 2: native `trjitt` code on the worker pool (the default on CPU);
 *        - Gear 1: eight simulations of one program in lockstep, on the native 8-lane
 *          AVX-512 image where the program has one (compiled on first use) and otherwise on
 *          an 8-lane (AVX-512) / 4-lane (AVX2) interpreter (`TRJITT_SIM_GEAR_1_LOCKSTEP`
 *          asks for the interpreter by name);
 *        - Gear 3: a Vulkan GPU, for bulk sweeps, when `trjitt_sim_engine_enable_gpu` finds one.
 *          Quotes it cannot decide exactly are finished by Gear 2.
 *
 * Bounds: 128 accounts per transaction, 255 per instruction, CPI
 * depth 9, 1,536 bytes of instruction data (1,024 for a CPI), 4,096 dirty lines and 768 touched
 * accounts per epoch. Exceeding an overlay bound yields `TRJITT_SIM_ERR_OVERLAY_CAPACITY`, and
 * needing more instruction data, or anything else a validator has and this engine lacks,
 * `TRJITT_SIM_ERR_ENGINE`. Neither says anything about the transaction.
 */
#ifndef TRJITT_SIM_ENGINE_H
#define TRJITT_SIM_ENGINE_H

#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_simd_batch.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define TRJITT_SIM_COW_LINE_BYTES       64U
#define TRJITT_SIM_MAX_TX_ACCOUNTS      128U
#define TRJITT_SIM_MAX_IX_ACCOUNTS      255U   /* a repeated account counts each time */
#define TRJITT_SIM_MAX_CPI_DEPTH        9U     /* Top-level depth 1 .. max stack height 9 (SIMD-0268) */
#define TRJITT_SIM_MAX_INNER_IXS        64U
#define TRJITT_SIM_MAX_RETURN_DATA      1024U
#define TRJITT_SIM_MAX_LOG_BYTES        10000U /* Canonical Solana LogCollector 10,000-byte limit */
#define TRJITT_SIM_MAX_LOG_LINES        256U
#define TRJITT_SIM_MAX_DATA_GROWTH      10240U /* MAX_PERMITTED_DATA_INCREASE: per account and instruction */
#define TRJITT_SIM_MAX_ACCOUNT_BYTES    (10U << 20) /* 10 MiB max Solana account size */

/* Adaptive 3-Gear Router modes */
#define TRJITT_SIM_GEAR_AUTO            0U
#define TRJITT_SIM_GEAR_1_SIMD          1U /* Lockstep AVX-512 8-lane / AVX2 4-lane CPU SIMD */
#define TRJITT_SIM_GEAR_2_MULTICORE_COW 2U /* Multi-core Zero-Clone 64B-CoW native `trjitt` */
#define TRJITT_SIM_GEAR_3_GPU           3U /* Vulkan real-ELF GPU quote engine (CPU fallback) */
#define TRJITT_SIM_GEAR_1_LOCKSTEP      4U /* Gear 1 on the lockstep interpreter, never the native image */
#define TRJITT_SIM_GEAR_HYBRID          5U /* Gears 2 and 3 on one batch at once; Gear 2 without a GPU */

/* Canonical Solana RPC `TransactionError` / `InstructionError` classifications */
typedef enum TrjittSimErrKind {
    TRJITT_SIM_OK                               = 0,
    TRJITT_SIM_ERR_INVALID_PARAMS               = 1,  /* e.g. sigVerify && replaceRecentBlockhash */
    TRJITT_SIM_ERR_SIGNATURE_FAILURE            = 2,
    TRJITT_SIM_ERR_BLOCKHASH_NOT_FOUND          = 3,
    TRJITT_SIM_ERR_ACCOUNT_NOT_FOUND            = 4,
    TRJITT_SIM_ERR_INSUFFICIENT_FUNDS_FOR_FEE   = 5,
    TRJITT_SIM_ERR_INVALID_ACCOUNT_FOR_FEE      = 6,
    TRJITT_SIM_ERR_ADDRESS_LOOKUP_NOT_FOUND     = 7,
    TRJITT_SIM_ERR_ADDRESS_LOOKUP_INVALID_INDEX = 8,
    TRJITT_SIM_ERR_DUPLICATE_INSTRUCTION        = 9,
    /* Instruction-scoped errors (`err.ix_index` identifies the outer instruction) */
    TRJITT_SIM_IX_ERR_CUSTOM                    = 10, /* `err.custom_code` holds u32 program error */
    TRJITT_SIM_IX_ERR_INVALID_ARGUMENT          = 11,
    TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA  = 12,
    TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA      = 13,
    TRJITT_SIM_IX_ERR_ACCOUNT_DATA_TOO_SMALL    = 14,
    TRJITT_SIM_IX_ERR_INSUFFICIENT_FUNDS        = 15,
    TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID      = 16,
    TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG      = 17,
    TRJITT_SIM_IX_ERR_ACCOUNT_ALREADY_INIT      = 18,
    TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT     = 19,
    TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION    = 20,
    TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID       = 21,
    TRJITT_SIM_IX_ERR_EXTERNAL_LAMPORT_SPEND    = 22,
    TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED    = 23,
    TRJITT_SIM_IX_ERR_READONLY_LAMPORT_CHANGE   = 24,
    TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED    = 25,
    TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION      = 26,
    TRJITT_SIM_IX_ERR_EXECUTABLE_MODIFIED       = 27,
    TRJITT_SIM_IX_ERR_RENT_EPOCH_MODIFIED       = 28,
    TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS   = 29,
    TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED= 30,
    TRJITT_SIM_IX_ERR_CALL_DEPTH                = 31,
    TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET      = 32,
    TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE= 33,
    TRJITT_SIM_IX_ERR_UNSUPPORTED_PROGRAM       = 34,
    /* Not a transaction outcome: the worker's bounded overlay (4,096 dirty 64 B lines,
     * 768 touched accounts per epoch, 512 mapped regions per call frame) ran out. The
     * simulation was rolled back; route the request to a simulator without these bounds. */
    TRJITT_SIM_ERR_OVERLAY_CAPACITY             = 35,
    TRJITT_SIM_IX_ERR_INVALID_REALLOC           = 36, /* an account grew by more than 10 KiB in one
                                                         instruction, or past 10 MiB */
    /* Not a transaction outcome either, and nothing was kept. Either the transaction asked for what
     * this engine does not have and a validator does: a syscall, a builtin program or precompile, a
     * program that is not in the snapshot, more than 1,536 bytes of instruction data (1,024 in a
     * CPI); ask a simulator that has it. Or native code could not be run (the JIT had no memory
     * for it); then the request can be sent again. */
    TRJITT_SIM_ERR_ENGINE                       = 37,
    /* Errors only a program's own return value names (`ProgramError`) */
    TRJITT_SIM_IX_ERR_ACCOUNT_BORROW_FAILED     = 38,
    TRJITT_SIM_IX_ERR_MAX_SEED_LENGTH_EXCEEDED  = 39,
    TRJITT_SIM_IX_ERR_INVALID_SEEDS             = 40,
    TRJITT_SIM_IX_ERR_BORSH_IO                  = 41,
    TRJITT_SIM_IX_ERR_ACCOUNT_NOT_RENT_EXEMPT   = 42,
    TRJITT_SIM_IX_ERR_UNSUPPORTED_SYSVAR        = 43,
    TRJITT_SIM_IX_ERR_ILLEGAL_OWNER             = 44,
    TRJITT_SIM_IX_ERR_MAX_TRACE_LENGTH_EXCEEDED = 45,
    TRJITT_SIM_IX_ERR_BUILTINS_MUST_CONSUME_CU  = 46,
    TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_OWNER     = 47,
    TRJITT_SIM_IX_ERR_ARITHMETIC_OVERFLOW       = 48,
    TRJITT_SIM_IX_ERR_IMMUTABLE                 = 49,
    TRJITT_SIM_IX_ERR_INCORRECT_AUTHORITY       = 50,
    TRJITT_SIM_IX_ERR_INVALID_ERROR             = 51,
    /* Not an instruction's error: the message names an account twice. Nothing ran and no fee was taken. */
    TRJITT_SIM_ERR_ACCOUNT_LOADED_TWICE         = 52
} TrjittSimErrKind;

typedef struct TrjittSimErr {
    uint32_t kind;        /* TrjittSimErrKind (0 = TRJITT_SIM_OK) */
    uint32_t ix_index;    /* 0-based outer instruction index when `kind >= 10` */
    uint32_t custom_code; /* Program custom error code when `kind == TRJITT_SIM_IX_ERR_CUSTOM` */
} TrjittSimErr;

/* Sysvar configurations stored in `TrjittSimSnapshot` */
typedef struct TrjittSimClock {
    uint64_t slot;
    int64_t  epoch_start_timestamp;
    uint64_t epoch;
    uint64_t leader_schedule_epoch;
    int64_t  unix_timestamp;
} TrjittSimClock;

typedef struct TrjittSimRent {
    uint64_t lamports_per_byte_year; /* default 3480 */
    double   exemption_threshold;    /* default 2.0 */
    uint8_t  burn_percent;           /* default 50 */
} TrjittSimRent;

typedef struct TrjittSimEpochSchedule {
    uint64_t slots_per_epoch;
    uint64_t leader_schedule_slot_offset;
    uint8_t  warmup;
    uint64_t first_normal_epoch;
    uint64_t first_normal_slot;
} TrjittSimEpochSchedule;

/* Immutable view of a snapshot account */
typedef struct TrjittSimAccountView {
    uint8_t        pubkey[32];
    uint8_t        owner[32];
    uint64_t       lamports;
    uint64_t       data_len;
    uint64_t       rent_epoch;
    uint8_t        executable;
    const uint8_t *data;
} TrjittSimAccountView;

/* v0 VersionedTransaction Address Lookup Table (ALT) reference */
typedef struct TrjittSimAltLookup {
    uint8_t        account_key[32];
    const uint8_t *writable_indexes;
    uint32_t       writable_count;
    const uint8_t *readonly_indexes;
    uint32_t       readonly_count;
} TrjittSimAltLookup;

/* Compiled Solana instruction inside a message */
typedef struct TrjittSimCompiledIx {
    uint8_t        program_id_index;
    const uint8_t *accounts;      /* indices into resolved message account list */
    uint32_t       accounts_len;
    const uint8_t *data;
    uint32_t       data_len;
} TrjittSimCompiledIx;

/* Transaction descriptor (supports both Legacy and v0 ALT messages) */
/* What the host has worked out for a transaction, so that its ComputeBudget instructions are not
 * asked. They still run, as instructions that do nothing. A v1 message has no other way to say it:
 * it carries its limits and its fee in the header. */
#define TRJITT_SIM_HOST_LIMITS 1U       /* `cu_limit` and `heap_bytes` are the limits */
#define TRJITT_SIM_HOST_FEE    2U       /* the fee payer has paid already: nothing is charged or reported */
#define TRJITT_SIM_HOST_NONCE  0x80000000U /* kept paths only (`trjitt_path_*`), with both others: the first instruction advances a durable nonce, and the host has done that:
                                             * the accounts are as it left them. It still counts as an instruction and takes its units. */
/* The message is no transaction but one instruction out of one, with whatever it calls: a program that is entered at
 * stack height `h` (1 for a transaction's own instruction, up to TRJITT_SIM_MAX_CPI_DEPTH), on accounts as they are then and
 * with the rights they have there. For one signature or more. */
#define TRJITT_SIM_HOST_CALL(h) ((uint32_t)(h) << 8)
#define TRJITT_SIM_HOST_CALL_OF(rules) ((uint32_t)(rules) >> 8 & 15U)      /* 0: a transaction */

typedef struct TrjittSimTx {
    /* Static message header */
    uint8_t                     num_required_signatures;
    uint8_t                     num_readonly_signed;
    uint8_t                     num_readonly_unsigned;
    uint8_t                     static_accounts_len;
    const uint8_t             (*static_accounts)[32];
    uint8_t                     recent_blockhash[32];
    /* Compiled top-level instructions */
    const TrjittSimCompiledIx  *instructions;
    uint32_t                    instructions_len;
    uint32_t                    host_rules;     /* TRJITT_SIM_HOST_*, else 0 */
    /* Optional v0 Address Lookup Table lookups (NULL / 0 for legacy messages) */
    const TrjittSimAltLookup   *address_table_lookups;
    uint32_t                    address_table_lookups_len;
    uint32_t                    cu_limit;       /* with TRJITT_SIM_HOST_LIMITS */
    /* Optional Ed25519 signatures + signed message bytes for `sig_verify = 1` */
    const uint8_t             (*signatures)[64];
    uint32_t                    signatures_len;
    uint32_t                    heap_bytes;     /* with TRJITT_SIM_HOST_LIMITS */
    const uint8_t              *message_bytes;
    uint32_t                    message_bytes_len;
} TrjittSimTx;

/* Per-simulation RPC configuration matching Helius / Solana `simulateTransaction` */
typedef struct TrjittSimOptions {
    uint8_t         sig_verify;               /* Verify Ed25519 signatures before execution */
    uint8_t         replace_recent_blockhash; /* Replace message blockhash with snapshot tip */
    uint8_t         check_blockhash;          /* Require recent_blockhash in snapshot queue */
    uint8_t         collect_logs;             /* Populate ordered `logs[]` */
    uint8_t         collect_inner_ixs;        /* Populate ordered CPI `innerInstructions[]` */
    uint8_t         collect_return_data;      /* Populate `returnData` */
    uint32_t        default_cu_limit;         /* 0 => standard 200,000 per non-builtin ix */
    uint64_t        lamports_per_signature;   /* 0 => 5,000; UINT64_MAX => 0 fee (quote mode) */
    const uint8_t (*requested_accounts)[32];  /* Optional post-sim `accounts[]` keys to return */
    uint32_t        requested_accounts_len;
} TrjittSimOptions;

/* Recorded CPI inner instruction matching Solana RPC `innerInstructions` */
typedef struct TrjittSimInnerIx {
    uint16_t outer_ix_index;                  /* 0-based outer instruction index */
    uint16_t stack_height;                    /* 2 .. 9 (Agave RPC stackHeight) */
    uint8_t  program_id[32];
    uint8_t  program_id_index;                /* Index in resolved tx accounts (0xFF if dynamic) */
    uint8_t  accounts_len;
    uint8_t  accounts[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint16_t data_len;
    uint8_t  data[1024];
} TrjittSimInnerIx;

/* Recorded transaction return data matching Solana RPC `returnData` */
typedef struct TrjittSimReturnData {
    uint8_t  present;
    uint8_t  program_id[32];
    uint16_t len;
    uint8_t  data[TRJITT_SIM_MAX_RETURN_DATA];
} TrjittSimReturnData;

/* Materialized post-simulation account snapshot */
typedef struct TrjittSimAccountPost {
    uint8_t  exists;
    uint8_t  executable;
    uint8_t  pubkey[32];
    uint8_t  owner[32];
    uint64_t lamports;
    uint64_t rent_epoch;
    uint64_t data_len;
    uint8_t *data; /* Owned buffer when `data_len > 0`; freed by `trjitt_sim_result_clear` */
} TrjittSimAccountPost;

/* Complete RPC `simulateTransaction` observable result */
typedef struct TrjittSimResult {
    TrjittSimErr          err;
    uint64_t              units_consumed;
    uint64_t              fee_lamports;
    /* Replacement blockhash metadata when `replace_recent_blockhash != 0` */
    uint8_t               has_replacement_blockhash;
    uint8_t               replacement_blockhash[32];
    uint64_t              last_valid_block_height;
    /* Ordered RPC log lines (pointing into `log_buf`) */
    uint32_t              log_count;
    uint8_t               logs_truncated;
    const char           *logs[TRJITT_SIM_MAX_LOG_LINES];
    char                  log_buf[TRJITT_SIM_MAX_LOG_BYTES + 256U];
    /* Return data */
    TrjittSimReturnData   return_data;
    /* Ordered CPI inner instructions (inline fast-path for `<= 4` CPIs -> 0 heap allocs!) */
    uint32_t              inner_ix_count;
    uint32_t              inner_ix_cap;
    TrjittSimInnerIx     *inner_ixs;
    TrjittSimInnerIx      inline_inner_ixs[4];
    /* Requested post-simulation account snapshots */
    uint32_t              post_account_count;
    TrjittSimAccountPost *post_accounts;
    /* Zero-Clone `64 B` Sparse-CoW telemetry */
    uint32_t              cow_lines_dirtied;
    uint64_t              cow_bytes_materialized;
} TrjittSimResult;

/* Ordered Jito `simulateBundle` (`tx_1 .. tx_N`) result */
typedef struct TrjittSimBundleResult {
    uint8_t          succeeded;
    uint32_t         tx_count;
    uint32_t         executed_count;
    uint32_t         failed_tx_index; /* Valid when `succeeded == 0` */
    TrjittSimErr     first_err;
    uint64_t         total_units_consumed;
    TrjittSimResult *tx_results;      /* Caller-supplied array of `tx_count` results */
} TrjittSimBundleResult;

/* Counterfactual quote variation patch & compact output for `trjitt_sim_quote_batch`. A patch
 * that does not fit (no such instruction, bytes past the end of its data, a probe index past the
 * transaction's accounts) gives that quote `TRJITT_SIM_ERR_INVALID_PARAMS`; the others run. */
typedef struct TrjittSimQuotePatch {
    uint32_t ix_index;        /* Outer instruction index to patch (usually 0 for swap ix) */
    uint32_t data_offset;     /* Byte offset inside `ix.data` (e.g. 8 for Whirlpool `amount`, 1 for SPL Token) */
    uint32_t data_len;        /* 1..16 bytes to overwrite; 0 evaluates the transaction as it is */
    uint8_t  bytes[16];       /* Counterfactual parameter bytes (e.g. little-endian u64 swap amount) */
    uint8_t  probe_src_acct;  /* Resolved tx account index of source vault/token account (0xFF = skip) */
    uint8_t  probe_dst_acct;  /* Resolved tx account index of destination token account (0xFF = skip) */
    uint16_t balance_offset;  /* Offset of u64 token balance inside account data (64 for SPL/Token-2022) */
    uint16_t withheld_offset; /* Offset of u64 withheld fee inside dst data (0 = none, 174/183 for Token-2022) */
} TrjittSimQuotePatch;

typedef struct TrjittSimQuoteOut {
    TrjittSimErr err;
    uint64_t     units_consumed;
    uint64_t     post_src_balance;
    uint64_t     post_dst_balance;
    uint64_t     amount_out_delta;
    uint64_t     withheld_fee;
    uint64_t     return_data_u64;
} TrjittSimQuoteOut;

typedef struct TrjittSimBatchStats {
    uint32_t selected_gear;          /* TRJITT_SIM_GEAR_* actually dispatched */
    uint32_t worker_threads_used;    /* CPU threads used (0 when the GPU answered every quote) */
    uint32_t simd_vector_width;      /* 8 (AVX-512), 4 (AVX2/Portable), or 1 (native JIT) */
    uint32_t gear1_native;           /* 1 when Gear 1 ran the native 8-lane AVX-512 image */
    uint64_t total_units_consumed;
    uint64_t total_cow_lines_dirtied;
    uint64_t simd_broadcast_loads;
    uint64_t simd_lane_insns_retired;
    uint64_t elapsed_ns;
    uint64_t gpu_quotes;             /* quotes answered by the GPU; the others ran on the CPU */
} TrjittSimBatchStats;

typedef struct TrjittSimSnapshot TrjittSimSnapshot;
typedef struct TrjittSimWorker   TrjittSimWorker;
typedef struct TrjittSimEngine   TrjittSimEngine;
typedef struct TrjittSimProgram      TrjittSimProgram;
typedef struct TrjittSimProgramStore TrjittSimProgramStore;

/* One account a slot changed. `lamports == 0` means the account was closed: the other fields are
 * then ignored and the account reads as absent. */
typedef struct TrjittSimAccountUpdate {
    const uint8_t *pubkey;      /* 32 bytes */
    const uint8_t *owner;       /* 32 bytes */
    uint64_t       lamports;
    const uint8_t *data;        /* `data_len` bytes, copied by the call */
    uint64_t       data_len;
    uint64_t       rent_epoch;
    uint8_t        executable;
} TrjittSimAccountUpdate;

typedef struct TrjittSimProgramStoreStats {
    uint32_t programs;          /* programs in the store */
    uint64_t compiles;          /* requests that compiled */
    uint64_t hits;              /* requests answered by an earlier or concurrent compile */
} TrjittSimProgramStoreStats;

/* Zero-initialize; a zero field takes the default in brackets. */
typedef struct TrjittSimGpuOptions {
    const char *library;        /* [$TRJITT_GPU_QUOTE_LIB, else "libtrjitt_gpu_quote.so"] */
    const char *shader_dir;     /* directory of aco_runtime.glsl and aco_cpi.glsl ["."] */
    const char *glsl_compiler;  /* ["glslangValidator"] */
    const char *pipeline_cache; /* file that keeps the driver's compiled pipelines [none] */
    uint32_t    max_lanes;      /* quotes in flight per dispatch [16384] */
    uint32_t    call_levels;    /* 1 + deepest CPI nesting the GPU runs [3] */
    uint32_t    stack_bytes;    /* per call level [65536] */
    uint32_t    heap_bytes;     /* per call level [32768] */
    uint32_t    cow_lines;      /* 64-byte lines a quote may write in accounts above 16 KiB [32] */
    uint64_t    lane_bytes;     /* cap on GPU memory for running quotes; halved until it fits the card [7 GiB] */
    uint32_t    min_auto_quotes;/* smallest batch `TRJITT_SIM_GEAR_AUTO` sends to the GPU [2048] */
} TrjittSimGpuOptions;

/* ============================================================================
 * 1. Compiled-Program Store
 * ============================================================================ */

/* Compiled programs keyed by (SHA-256 of the ELF, JIT mode) and shared by reference. All calls
 * are thread-safe; two threads asking for the same new program compile it once. A store made
 * here keeps its programs until `trim` or `free`; the one behind `trjitt_sim_snapshot_new` drops
 * a program with the last snapshot that uses it. Snapshots hold a reference on their store, so
 * the two may be freed in either order. */
TrjittSimProgramStore *trjitt_sim_program_store_new(void);
void                   trjitt_sim_program_store_free(TrjittSimProgramStore *store);

/* A `jit_mode` beside the LEAN_SVM_MODE_* ones: decode the program and compile nothing, which takes a
 * few milliseconds for the largest ones and neither maps memory executable nor starts a thread. Only
 * a `run` hook (`TrjittSimExecHooks`) can run such a program; without one a transaction that calls it
 * ends in TRJITT_SIM_ERR_ENGINE. Recording paths (`trjitt_path_record`) needs no more than this. */
#define TRJITT_SIM_MODE_INTERPRET 0x100U

/* The program for `elf`, compiled if the store does not have it. `*out` is the caller's reference
 * (`trjitt_sim_program_release`). Returns 0, -1 (arguments or memory), -2 (rejected by the native
 * compiler) or -3 (rejected by the 8-lane decoder). */
int                    trjitt_sim_program_store_get(TrjittSimProgramStore *store,
                                                    const uint8_t *elf, uint64_t elf_len,
                                                    uint32_t jit_mode, TrjittSimProgram **out);
void                   trjitt_sim_program_release(TrjittSimProgram *prog);
/* Another handle on a program one holds: released like the first. */
void                   trjitt_sim_program_retain(TrjittSimProgram *prog);
/* The ELF a program was made from (the handle's own copy), and its SHA-256. */
const uint8_t         *trjitt_sim_program_elf(const TrjittSimProgram *prog, uint64_t *len, const uint8_t **sha256);

/* Drop the programs no snapshot and no caller references; returns how many. */
uint32_t               trjitt_sim_program_store_trim(TrjittSimProgramStore *store);
void                   trjitt_sim_program_store_stats(TrjittSimProgramStore *store,
                                                      TrjittSimProgramStoreStats *out);

/* ============================================================================
 * 1b. Immutable Shared Slot Snapshot (`TrjittSimSnapshot`) Lifecycle
 * ============================================================================ */

TrjittSimSnapshot *trjitt_sim_snapshot_new(uint64_t slot, uint64_t last_valid_block_height);
TrjittSimSnapshot *trjitt_sim_snapshot_new_in_store(TrjittSimProgramStore *store,
                                                    uint64_t slot, uint64_t last_valid_block_height);
void               trjitt_sim_snapshot_free(TrjittSimSnapshot *snap);

/* The next slot's snapshot: everything `parent` (sealed) holds, with `changed[0 .. count - 1]`
 * applied (a key listed twice takes its last entry). Unchanged accounts, programs and lookup
 * tables are shared with the parent, not copied, and no program is compiled; the cost is the
 * changed accounts' bytes plus 12 bytes of table per account.
 *
 * The result is not sealed: set the clock, add the blockhash and block height, add accounts,
 * programs or lookup tables the slot introduced, then `trjitt_sim_snapshot_seal` it. Parent and
 * child may be freed in any order and from any thread, workers may keep reading the parent
 * meanwhile, and several children may be derived from one parent (forks). NULL on bad
 * arguments or lack of memory. */
TrjittSimSnapshot *trjitt_sim_snapshot_derive_delta(const TrjittSimSnapshot *parent,
                                                    const TrjittSimAccountUpdate *changed,
                                                    size_t count);
int trjitt_sim_snapshot_set_last_valid_block_height(TrjittSimSnapshot *snap, uint64_t height);

int trjitt_sim_snapshot_set_clock(TrjittSimSnapshot *snap, const TrjittSimClock *clock);
/* Other sysvars are read from their accounts: `sol_get_last_restart_slot` returns 0 unless the snapshot
 * holds the LastRestartSlot sysvar account. */
int trjitt_sim_snapshot_set_rent(TrjittSimSnapshot *snap, const TrjittSimRent *rent);
int trjitt_sim_snapshot_get_rent(const TrjittSimSnapshot *snap, TrjittSimRent *out);
int trjitt_sim_snapshot_get_clock(const TrjittSimSnapshot *snap, TrjittSimClock *out);
int trjitt_sim_snapshot_set_epoch_schedule(TrjittSimSnapshot *snap,
                                           const TrjittSimEpochSchedule *sched);
int trjitt_sim_snapshot_add_blockhash(TrjittSimSnapshot *snap, const uint8_t blockhash[32]);

/* Insert or update an account in the snapshot before sealing. Its data (up to 10 MiB) is
 * copied once into 64-byte aligned snapshot storage that every worker then reads in place. */
int trjitt_sim_snapshot_add_account(TrjittSimSnapshot *snap,
                                    const uint8_t pubkey[32],
                                    const uint8_t owner[32],
                                    uint64_t lamports,
                                    const uint8_t *data,
                                    uint64_t data_len,
                                    uint8_t executable,
                                    uint64_t rent_epoch);

/* The same for many accounts at once, in one allocation. The order is that of calls one by one. After
 * an error some of them may have been added. With `borrow`, their data is not copied: each `data` is
 * 64-byte aligned, below 2^47, followed by zeros up to a multiple of 64 bytes, and has to stay as it is
 * until the snapshot and all that derive from it are freed. */
int trjitt_sim_snapshot_add_accounts(TrjittSimSnapshot *snap,
                                     const TrjittSimAccountUpdate *accts, size_t count, int borrow);

/* Register an unmodified sBPF v0..v3 ELF64 `.so` program, compiled through the snapshot's program
 * store (so at most once per store and mode), into BOTH:
 *   - `trjitt` native machine code (`jit_mode`: `LEAN_SVM_MODE_QUICK` / `FULL`), and
 *   - `trjitt_simd_batch` pre-decoded SoA vector ISA (`AVX-512` 8-lane / `AVX2` 4-lane). */
int trjitt_sim_snapshot_add_program(TrjittSimSnapshot *snap,
                                    const uint8_t program_id[32],
                                    const uint8_t *elf,
                                    uint64_t elf_len,
                                    uint32_t jit_mode);

/* The same for a program already compiled (`trjitt_sim_program_store_get`). The snapshot takes
 * its own reference. */
int trjitt_sim_snapshot_add_program_ref(TrjittSimSnapshot *snap,
                                        const uint8_t program_id[32],
                                        TrjittSimProgram *prog);

/* Register a v0 Address Lookup Table (ALT) with `addr_count` 32-byte addresses, replacing the
 * snapshot's table of that key if it has one. */
int trjitt_sim_snapshot_add_alt(TrjittSimSnapshot *snap,
                                const uint8_t table_key[32],
                                const uint8_t (*addresses)[32],
                                uint32_t addr_count);

/* `tx` with the accounts of its lookup tables among its own, as a legacy message has them: signers, then the
 * other writable accounts (its own, then those looked up), then the read-only ones. It does what `tx` does.
 * `pos[a]`, where not NULL, is where account `a` of `tx`, counted as its instructions count, stands in `out`.
 * Returns 0, or -1 with the transaction's error in `err` (which may be NULL). `out` borrows the instruction
 * data of `tx` and holds memory of its own until `trjitt_sim_tx_resolve_free`. */
int  trjitt_sim_tx_resolve(const TrjittSimSnapshot *snap, const TrjittSimTx *tx, TrjittSimTx *out,
                           uint8_t pos[TRJITT_SIM_MAX_TX_ACCOUNTS], TrjittSimErr *err);
void trjitt_sim_tx_resolve_free(TrjittSimTx *out);

/* Seal the snapshot for lock-free concurrent read-only sharing across 1..256 workers. */
int trjitt_sim_snapshot_seal(TrjittSimSnapshot *snap);

/* Inspect snapshot metadata & accounts (zero-copy). */
uint32_t trjitt_sim_snapshot_account_count(const TrjittSimSnapshot *snap);
uint32_t trjitt_sim_snapshot_program_count(const TrjittSimSnapshot *snap);
/* The SHA-256 of the ELF of the program at `program_id`; NULL when the snapshot has no such program. */
const uint8_t *trjitt_sim_snapshot_program_sha256(const TrjittSimSnapshot *snap, const uint8_t program_id[32]);
int      trjitt_sim_snapshot_get_account(const TrjittSimSnapshot *snap,
                                         const uint8_t pubkey[32],
                                         TrjittSimAccountView *out_view);

/* An account of the snapshot by reference: `owner` is NULL when the snapshot has none at that key. */
typedef struct TrjittSimAccountRef {
    const uint8_t *owner;       /* 32 bytes */
    const uint8_t *data;
    uint64_t       lamports, data_len, rent_epoch;
    uint8_t        executable;
} TrjittSimAccountRef;

/* Look up `n` keys at once, overlapping their cache misses. The references live as long as the
 * snapshot. */
void     trjitt_sim_snapshot_find_accounts(const TrjittSimSnapshot *snap,
                                           const uint8_t *const *pubkeys, size_t n,
                                           TrjittSimAccountRef *out);

/* Load a captured mainnet live transaction/quote fixture (`285.bin`, `fee.bin`, `tx40.bin`,
 * `tx49.bin`, `tx285.bin`, `tx356.bin`, `route296.bin`, `route302.bin` + ELF directory)
 * directly into a sealed `TrjittSimSnapshot` and populate `*out_tx` (with owned message storage
 * freed via `trjitt_sim_loaded_fixture_free`). */
typedef struct TrjittSimLoadedFixture {
    TrjittSimSnapshot   *snapshot;
    TrjittSimTx          tx;
    uint32_t             expected_cu;
    uint32_t             default_cu_limit;
    uint8_t              payer_pubkey[32];
    void                *owned_backing;
} TrjittSimLoadedFixture;

int  trjitt_sim_load_live_fixture(const char *fixture_bin_path,
                                  const char *elf_dir_path,
                                  uint32_t jit_mode,
                                  TrjittSimLoadedFixture *out_fix);
void trjitt_sim_loaded_fixture_free(TrjittSimLoadedFixture *fix);

/* ============================================================================
 * 2. Per-Thread `64 B` Sparse-CoW Overlay Worker (`< 30 ns` `sim_epoch++` Reset)
 * ============================================================================ */

TrjittSimWorker *trjitt_sim_worker_new(const TrjittSimSnapshot *snap);
void             trjitt_sim_worker_free(TrjittSimWorker *worker);

/* Number of `sol_create_program_address` / `sol_try_find_program_address` calls this worker
 * has answered from its program-address memo. The memo is keyed by the exact seed count, seed
 * lengths, seed bytes and program id, and an answer taken from it charges the compute units
 * and performs the guest reads and writes of the search it replaces. */
uint64_t         trjitt_sim_worker_pda_memo_hits(const TrjittSimWorker *worker);

/* Rebind a worker to a newer slot-tip snapshot and increment `sim_epoch++` in O(1). The old
 * snapshot may be freed once no worker or engine is bound to it. */
int      trjitt_sim_worker_bind_snapshot(TrjittSimWorker *worker, const TrjittSimSnapshot *snap);

/* Start a fresh epoch: `sim_epoch++` plus a few counter resets. Every dirty line and
 * account-metadata entry of earlier epochs becomes invisible without being visited. */
void     trjitt_sim_worker_reset(TrjittSimWorker *worker);
uint64_t trjitt_sim_worker_epoch(const TrjittSimWorker *worker);

/* Free any heap buffers inside `*res` (`inner_ixs`, `post_accounts[i].data`) and zero it. */
void     trjitt_sim_result_clear(TrjittSimResult *res);

/* Execute a single `simulateTransaction` against `worker`'s bound `TrjittSimSnapshot`
 * (a new epoch is started first, so every call sees exactly the snapshot).
 * Returns 0 when simulation completed (check `out_res->err.kind`
 * for guest transaction/instruction status), negative only on NULL/invalid host pointers. */
int trjitt_sim_transaction(TrjittSimWorker *worker,
                           const TrjittSimTx *tx,
                           const TrjittSimOptions *opts,
                           TrjittSimResult *out_res);

/* The same on the snapshot with `state[0 .. n_state - 1]` laid over it first: each listed
 * account reads as the given owner, lamports and data (`lamports == 0`: absent), every other
 * account as the snapshot has it. The cost is the bytes that differ from the snapshot. A split
 * executor runs one transaction this way on shared state it carries itself
 * (`sim/pool_fission.h`). */
int trjitt_sim_transaction_with_state(TrjittSimWorker *worker,
                                      const TrjittSimTx *tx,
                                      const TrjittSimOptions *opts,
                                      const TrjittSimAccountUpdate *state,
                                      size_t n_state,
                                      TrjittSimResult *out_res);

/* Bytes of a transaction's account that it is not to see: `len` from `off` on, counting the eight bytes of the lamports
 * and then the data. `account` is a position among the transaction's accounts. */
typedef struct TrjittSimHole { uint32_t account, off, len; } TrjittSimHole;

/* `trjitt_sim_transaction` with those bytes taken out of every program's memory, for all that the transaction runs. The
 * holes come in ascending order and do not overlap. `*saw` is 0 when nothing, no program, syscall or builtin, read, wrote
 * or missed a byte of a hole; then the transaction does the same whatever these bytes are, as long as it can pay its fee.
 * When it is 1 the result means nothing. */
int trjitt_sim_transaction_blind(TrjittSimWorker *worker,
                                 const TrjittSimTx *tx,
                                 const TrjittSimOptions *opts,
                                 const TrjittSimHole *holes,
                                 size_t n_holes,
                                 TrjittSimResult *out_res,
                                 int *saw);

/* Executor hooks: another way to run a call frame than the worker's native code, with the
 * engine's accounts, syscalls, CPI and account rules unchanged around it. */

/* One account of a call frame, as serialized in the frame's input. The 88-byte record at
 * `hdr_va` holds flags, the key at +8, the owner at +40, lamports at +72 and the data length at
 * +80; a duplicate (`is_dup`) has only an 8-byte marker and no fields of its own. */
typedef struct TrjittSimFrameAcct {
    uint64_t       hdr_va;
    uint64_t       data_va;       /* guest address of the data */
    uint64_t       data_cap;      /* addressable bytes there: the data rounded up to 8, plus 10,240 */
    uint64_t       entry_len;     /* data length when the frame was entered */
    const uint8_t *hdr;           /* host address of the record */
    uint8_t        tx_index;      /* index among the transaction's accounts */
    uint8_t        is_signer;
    uint8_t        is_writable;
    uint8_t        executable;
    uint8_t        is_dup;
    uint8_t        dup_of;
    uint8_t        owned;         /* owned by the frame's program at entry */
    uint8_t        pad;
} TrjittSimFrameAcct;

typedef struct TrjittSimFrameInfo {
    uint32_t                  depth;            /* 1 = top level */
    uint32_t                  outer_ix_index;
    uint32_t                  n_accts;
    uint32_t                  ix_len;
    const uint8_t            *program_id;       /* 32 bytes */
    const TrjittSimdProgram  *program;          /* decoded instructions; NULL for a builtin */
    uint64_t                  ix_data_va;
    const uint8_t            *ix_data;          /* host address of the instruction data */
    TrjittNativeCtx          *ctx;              /* as prepared for native code; stack and heap fully writable */
    const TrjittSimFrameAcct *accts;
    const uint8_t            *elf_sha256;       /* of the program's ELF; NULL for a builtin */
    uint64_t                  cu_limit;         /* the transaction's compute-unit limit */
    uint64_t                  fee_lamports;     /* what its fee payer was debited before the first instruction */
    /* Written by `run`: bytes from the start of the stack and of the heap it may have stored to. */
    uint32_t                  stack_dirty;
    uint32_t                  heap_dirty;
    uint8_t                   no_native;        /* TRJITT_SIM_MODE_INTERPRET: if `run` declines, the engine gives up */
    const TrjittSimProgram   *image;            /* the program with its ELF (`trjitt_sim_program_elf`); NULL for a builtin */
} TrjittSimFrameInfo;

typedef struct TrjittSimExecHooks {
    void *user;
    /* Run an sBPF frame. Return 0 after leaving `ctx` as `trjitt_host_exec` would (registers,
     * `cu`, `exit_code`, `halt_pc`, fault fields), with every syscall delivered through
     * `ctx->syscall_trampoline`; or a negative value to have the engine run its native code. */
    int  (*run)(void *user, TrjittSimFrameInfo *frame);
    /* The System program is about to execute `frame` (`done == 0`), or has (`done == 1`, `ok`
     * telling whether it succeeded). */
    void (*builtin)(void *user, const TrjittSimFrameInfo *frame, int done, int ok);
} TrjittSimExecHooks;

/* Install (`hooks != NULL`) or remove executor hooks on one worker. */
void trjitt_sim_worker_set_exec_hooks(TrjittSimWorker *worker, const TrjittSimExecHooks *hooks);

/* Execute an ordered Jito `simulateBundle` (`txs[0 .. tx_count - 1]`) sequentially against
 * one cumulative `64 B` Sparse-CoW `sim_epoch`:
 *   - `txs[k]` reads `txs[0..k-1]`'s dirty `64 B` lines, balances, owners, and resized lengths!
 *   - If `txs[k]` fails, `txs[k]`'s partial writes roll back atomically to `txs[k-1]`'s state
 *     and bundle execution halts with `out_bundle->failed_tx_index = k`.
 *   - Resets the entire `N`-tx bundle at start/end in `1` `sim_epoch++` (`< 30 ns`). */
int trjitt_sim_bundle(TrjittSimWorker *worker,
                      const TrjittSimTx *txs,
                      size_t tx_count,
                      const TrjittSimOptions *per_tx_opts, /* length `tx_count`, or NULL for defaults */
                      TrjittSimResult *out_tx_results,     /* caller array of length `tx_count` */
                      TrjittSimBundleResult *out_bundle);

/* Format a `TrjittSimResult` as an exact Helius / Solana RPC `simulateTransaction` JSON response
 * (`value: { err, logs, accounts, unitsConsumed, returnData, innerInstructions, replacementBlockhash }`).
 * Returns number of bytes written (excluding NUL), or required size if `buf_cap` is too small. */
size_t trjitt_sim_format_rpc_json(const TrjittSimSnapshot *snap,
                                  const TrjittSimResult *res,
                                  char *buf,
                                  size_t buf_cap);

/* Base58 encode 32-byte Solana pubkey into `out_b58` (must have capacity >= 45 bytes). */
void trjitt_sim_base58_encode32(const uint8_t key[32], char out_b58[45]);

/* ============================================================================
 * 3. Multi-Core Engine & Adaptive 3-Gear Counterfactual Router
 * ============================================================================ */

TrjittSimEngine *trjitt_sim_engine_new(const TrjittSimSnapshot *snap, uint32_t num_workers);
void             trjitt_sim_engine_free(TrjittSimEngine *eng);
int              trjitt_sim_engine_update_snapshot(TrjittSimEngine *eng, const TrjittSimSnapshot *snap);

/* Pin the engine's helper threads: helper `i` (1-based; the caller is worker 0 and keeps its
 * own affinity) runs on `cpus[i % cpu_count]`. Linux only; returns 0, or -1 if unsupported. */
int              trjitt_sim_engine_set_affinity(TrjittSimEngine *eng,
                                                const uint32_t *cpus, uint32_t cpu_count);

/* Open libtrjitt_gpu_quote for Gear 3. Neither the engine nor its library links Vulkan or the
 * quote library: both are looked for here, and an engine without them works as before. `opts` may
 * be NULL. Returns 0, or -1 when there is no usable GPU; `trjitt_sim_engine_gpu_info` names the
 * device or says what is missing. Calling it again replaces the GPU state. */
int              trjitt_sim_engine_enable_gpu(TrjittSimEngine *eng, const TrjittSimGpuOptions *opts);
void             trjitt_sim_engine_disable_gpu(TrjittSimEngine *eng);
const char      *trjitt_sim_engine_gpu_info(const TrjittSimEngine *eng);

/* Compile what up to 32 representative quotes execute into GPU pipelines: `samples[i]` applied to
 * `*txs[i]`. Optional, results do not change; without it the GPU interprets. It blocks for as long
 * as the driver compiles (seconds to a minute the first time, much less from `pipeline_cache`)
 * and replaces what an earlier call compiled. It stays valid across snapshots. Returns 0, or -1
 * when the GPU takes none of the samples or the compile fails. */
int              trjitt_sim_engine_compile_gpu(TrjittSimEngine *eng, const TrjittSimTx *const *txs,
                                               const TrjittSimQuotePatch *samples, uint32_t count);

/* Execute `count` heterogeneous RPC `simulateTransaction` requests in parallel across
 * `eng`'s multi-core Zero-Clone `64 B`-CoW worker pool (Gear 2). */
int trjitt_sim_batch_transactions(TrjittSimEngine *eng,
                                  const TrjittSimTx *txs,
                                  const TrjittSimOptions *opts, /* shared or NULL */
                                  size_t count,
                                  TrjittSimResult *out_results,
                                  TrjittSimBatchStats *out_stats);

/* Adaptive 3-Gear Counterfactual Quote Router:
 * Evaluates `count` counterfactual variations (`patches[0 .. count-1]`) of `base_tx`
 * against the immutable `TrjittSimSnapshot`:
 *   - `gear_hint == TRJITT_SIM_GEAR_AUTO`:
 *       * Gear 3 for `min_auto_quotes` (2,048) quotes or more when a GPU is enabled, unless more
 *         than a quarter of this call's quotes have been coming back to the CPU.
 *       * Otherwise Gear 2 (native `trjitt` on the worker pool), unless this engine has run
 *         both CPU gears and measured Gear 1 cheaper per quote. Gear 1 is therefore only
 *         chosen automatically after an explicit Gear 1 batch on the same engine has shown
 *         it faster; the lockstep interpreter is several times slower per quote than the JIT.
 *   - Or pass explicit `TRJITT_SIM_GEAR_1_SIMD` / `2_MULTICORE_COW` / `3_GPU` for
 *     head-to-head differential conformance and crossover benchmarking. */
int trjitt_sim_quote_batch(TrjittSimEngine *eng,
                           const TrjittSimTx *base_tx,
                           const TrjittSimQuotePatch *patches,
                           size_t count,
                           uint32_t gear_hint,
                           TrjittSimQuoteOut *out_quotes,
                           TrjittSimBatchStats *out_stats);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_SIM_ENGINE_H */
