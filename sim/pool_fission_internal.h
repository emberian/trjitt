/*
 * pool_fission_internal.h
 * Shared between the slicer (`pool_fission_slice.c`) and the batch engine (`pool_fission.c`).
 */
#ifndef TRJITT_POOL_FISSION_INTERNAL_H
#define TRJITT_POOL_FISSION_INTERNAL_H

#include "pool_fission.h"
#include "../ffi/trjitt_simd_batch.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ---- expression nodes recorded by the slicer ---------------------------------------------- */

#define FX_A_IMM 1U             /* operand a is the constant `imm` (the node id `a` is 0) */
#define FX_B_IMM 2U             /* operand b is the constant `imm` */
#define FX_LOAD_LAMPORTS 0xFFFFFFF8U /* `x` of a LOAD of an account's lamports */

typedef struct FxNode {
    uint8_t  op;                /* TRJITT_FX_* */
    uint8_t  aux;               /* LOAD: width; CALLOUT: output index */
    uint16_t fl;
    uint32_t a, b;              /* operand node ids (1-based), or 0 */
    uint32_t x;                 /* LOAD: byte offset in the account; CALLF/SUMEQ: side record */
    uint64_t imm;
    uint64_t val;               /* value under the state the path was recorded on */
} FxNode;

typedef struct FxOpnd { uint32_t node; uint64_t val; } FxOpnd;

typedef struct FxGuard { uint32_t node; uint32_t expect; } FxGuard;

/* A store the path makes to a shared account (`hot` set), or a byte range of one of the
 * transaction's own accounts that takes a recorded value. `acct` is the account's index among the
 * transaction's accounts; so is `a` of a LOAD node. */
typedef struct FxSink {
    uint32_t hot;
    uint32_t acct;
    uint32_t off;               /* FX_LOAD_LAMPORTS for lamports */
    uint8_t  width;             /* 1..8 */
    uint8_t  shift;             /* the bytes stored are `value >> (8 * shift)` */
    uint16_t pad;
    FxOpnd   v;
} FxSink;

/* A call the slicer recorded as one operation: the callee is re-run on the actual arguments. */
#define FX_CALL_MAX_IN  12U
#define FX_CALL_MAX_OUT 4U
typedef struct FxCallCell { uint64_t va; uint32_t width; FxOpnd v; } FxCallCell;
typedef struct FxCall {
    const TrjittSimdProgram *prog;
    uint64_t   entry_pc;
    uint64_t   r10;             /* frame pointer the callee was entered with */
    uint64_t   own_lo;          /* stack offsets at or above this are the callee's own */
    FxOpnd     reg[5];          /* r1..r5 */
    uint32_t   n_in, n_out;
    FxCallCell in[FX_CALL_MAX_IN];
    FxCallCell out[FX_CALL_MAX_OUT];
    uint64_t   r0;
    uint32_t   steps;
    uint32_t   intrinsic;       /* TRJITT_FX_* a certified table names for this callee, or 0 */
    uint8_t    elf_sha256[32];  /* of the callee's program */
} FxCall;

typedef struct FxSumEq { uint32_t n_a, n_b; FxOpnd *a, *b; } FxSumEq;

/* One recorded path of one transaction. Storage is the slicer's until the next extraction. */
typedef struct FxRawPath {
    uint32_t        bail;       /* TRJITT_FISSION_BAIL_*: 0 when the path is usable */
    TrjittSimErr    err;
    uint64_t        units;
    uint64_t        fee;
    uint64_t        cu_limit;   /* of the transaction; 0 when no frame of it was sliced */
    uint32_t        skip_node;  /* node: instructions skipped by branches recorded as choices (0: none) */
    uint64_t        skip_rec;   /* its value on the recorded run */
    const FxNode   *nodes;      /* [1 .. n_nodes] */
    uint32_t        n_nodes;
    const FxGuard  *guards;
    uint32_t        n_guards;
    const FxSink   *sinks;
    uint32_t        n_sinks;
    const FxCall   *calls;
    uint32_t        n_calls;
    const FxSumEq  *sums;
    uint32_t        n_sums;
    const TrjittSimdProgram *const *ro;     /* programs whose read-only data ROLOAD nodes read (`x` indexes it) */
    uint32_t        n_ro;
    const TrjittSimResult *res; /* post images of the requested accounts */
    /* statistics */
    uint64_t        insns, tainted_insns, native_frames, sliced_frames;
} FxRawPath;

typedef struct FxSlicer FxSlicer;

/* The shared accounts of a batch, as the slicer needs them. */
typedef struct FxHotSet {
    uint32_t        n;
    const uint8_t (*keys)[32];
} FxHotSet;

FxSlicer *fx_slicer_new(const TrjittSimSnapshot *snap, const FxHotSet *hot);
void      fx_slicer_free(FxSlicer *s);
TrjittSimWorker *fx_slicer_worker(FxSlicer *s);
/* Certified intrinsics of the snapshot's programs (`pool_fission.c`). */
void      fx_slicer_set_intrinsics(FxSlicer *s, const struct TrjittFissionIntrinsics *tab);

/* Instruction-data bytes that are parameters: a LOAD node with `a == FX_PARAM_ACCT` reads
 * `aux` bytes at `x & 0xFFF` of the data of top-level instruction `x >> 12`. */
#define FX_PARAM_ACCT 127U

/* Run `tx` on the snapshot with `state` laid over it, recording the path it takes as a function of
 * the shared accounts' bytes and, where `pmask[ix][byte]` is set, of its instruction data (`pmask`
 * or any `pmask[ix]` may be NULL). `req`/`n_req` are the accounts whose post images are wanted. */
int fx_slice_tx(FxSlicer *s, const TrjittSimTx *tx, const TrjittSimOptions *opts,
                const TrjittSimAccountUpdate *state, size_t n_state,
                const uint8_t (*req)[32], uint32_t n_req, const uint8_t *const *pmask, FxRawPath *out);

void      fx_slicer_set_summarize(FxSlicer *s, uint32_t guards);

/* Re-run a recorded call on actual arguments. Returns the instructions it executed (what it
 * costs in compute units) with the results, or -1 when the run leaves what was recorded (another
 * memory cell, a syscall, a fault, the step bound). */
int fx_call_replay(const FxCall *c, const uint64_t reg[5], const uint64_t *in,
                   uint64_t *r0, uint64_t *out);

/* Exact value of one operation (shared by the slicer's checks, constant folding and both tape
 * evaluators). Division by zero yields 0: a guard on the divisor precedes every division. */
static inline uint64_t fx_eval_op(uint8_t op, uint64_t a, uint64_t b) {
    switch (op) {
        case TRJITT_FX_ADD:    return a + b;
        case TRJITT_FX_SUB:    return a - b;
        case TRJITT_FX_MUL:    return a * b;
        case TRJITT_FX_DIV:    return b ? a / b : 0ULL;
        case TRJITT_FX_MOD:    return b ? a % b : 0ULL;
        case TRJITT_FX_SDIV:   return (b == 0ULL || (a == 0x8000000000000000ULL && b == UINT64_MAX)) ? 0ULL
                                      : (uint64_t)((int64_t)a / (int64_t)b);
        case TRJITT_FX_SMOD:   return (b == 0ULL || (a == 0x8000000000000000ULL && b == UINT64_MAX)) ? 0ULL
                                      : (uint64_t)((int64_t)a % (int64_t)b);
        case TRJITT_FX_OR:     return a | b;
        case TRJITT_FX_AND:    return a & b;
        case TRJITT_FX_XOR:    return a ^ b;
        case TRJITT_FX_SHL:    return a << (b & 63ULL);
        case TRJITT_FX_SHR:    return a >> (b & 63ULL);
        case TRJITT_FX_SAR:    return (uint64_t)((int64_t)a >> (b & 63ULL));
        case TRJITT_FX_UMULH:  return (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64);
        case TRJITT_FX_SMULH:  return (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64);
        case TRJITT_FX_SHL32:  return (uint64_t)((uint32_t)a << ((uint32_t)b & 31U));
        case TRJITT_FX_SHR32:  return (uint64_t)((uint32_t)a >> ((uint32_t)b & 31U));
        case TRJITT_FX_SAR32:  return (uint64_t)(uint32_t)((int32_t)(uint32_t)a >> ((uint32_t)b & 31U));
        case TRJITT_FX_DIV32:  return (uint32_t)b ? (uint64_t)((uint32_t)a / (uint32_t)b) : 0ULL;
        case TRJITT_FX_MOD32:  return (uint32_t)b ? (uint64_t)((uint32_t)a % (uint32_t)b) : 0ULL;
        case TRJITT_FX_SDIV32: return ((uint32_t)b == 0U || ((uint32_t)a == 0x80000000U && (uint32_t)b == UINT32_MAX)) ? 0ULL
                                      : (uint64_t)(uint32_t)((int32_t)(uint32_t)a / (int32_t)(uint32_t)b);
        case TRJITT_FX_SMOD32: return ((uint32_t)b == 0U || ((uint32_t)a == 0x80000000U && (uint32_t)b == UINT32_MAX)) ? 0ULL
                                      : (uint64_t)(uint32_t)((int32_t)(uint32_t)a % (int32_t)(uint32_t)b);
        case TRJITT_FX_EQ:     return a == b;
        case TRJITT_FX_NE:     return a != b;
        case TRJITT_FX_LTU:    return a < b;
        case TRJITT_FX_LEU:    return a <= b;
        case TRJITT_FX_LTS:    return (int64_t)a < (int64_t)b;
        case TRJITT_FX_LES:    return (int64_t)a <= (int64_t)b;
        case TRJITT_FX_SET:    return (a & b) != 0ULL;
        case TRJITT_FX_NEG:    return 0ULL - a;
        case TRJITT_FX_ZEXT32: return (uint64_t)(uint32_t)a;
        case TRJITT_FX_SEXT32: return (uint64_t)(int64_t)(int32_t)(uint32_t)a;
        case TRJITT_FX_BSWAP16:return (uint64_t)__builtin_bswap16((uint16_t)a);
        case TRJITT_FX_BSWAP32:return (uint64_t)__builtin_bswap32((uint32_t)a);
        case TRJITT_FX_BSWAP64:return __builtin_bswap64(a);
        default:               return 0ULL;
    }
}

static inline int fx_op_is_unary(uint8_t op) {
    return op >= TRJITT_FX_NEG && op <= TRJITT_FX_BSWAP64;
}
static inline int fx_op_is_binary(uint8_t op) {
    return op >= TRJITT_FX_ADD && op <= TRJITT_FX_SET;
}

/* 128-bit quotient and remainder (`out` = quotient low, high, remainder low, high). The divisor is
 * not zero: the evaluators treat a zero divisor as a path that does not hold. */
static inline void fx_udivmod128(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi, uint64_t out[4]) {
    const __uint128_t a = ((__uint128_t)a_hi << 64) | a_lo, b = ((__uint128_t)b_hi << 64) | b_lo;
    const __uint128_t q = a / b, r = a % b;
    out[0] = (uint64_t)q; out[1] = (uint64_t)(q >> 64);
    out[2] = (uint64_t)r; out[3] = (uint64_t)(r >> 64);
}

#endif /* TRJITT_POOL_FISSION_INTERNAL_H */
