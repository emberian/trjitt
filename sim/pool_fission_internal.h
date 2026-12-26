/*
 * pool_fission_internal.h
 * Shared between the slicer (`pool_fission_slice.c`) and the batch engine (`pool_fission.c`).
 */
#ifndef TRJITT_POOL_FISSION_INTERNAL_H
#define TRJITT_POOL_FISSION_INTERNAL_H

#include "pool_fission.h"
#include "../ffi/trjitt_simd_batch.h"
#include "../include/lean_svm_jit.h"

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* ---- expression nodes recorded by the slicer ---------------------------------------------- */

#define FX_A_IMM 1U             /* operand a is the constant `imm` (the node id `a` is 0) */
#define FX_B_IMM 2U             /* operand b is the constant `imm` */
#define FX_LOAD_LAMPORTS 0xFFFFFFF8U /* `x` of a LOAD of an account's lamports */
#define FX_LOAD_KEY      0xFFFFFFC0U /* `x` of a LOAD of an account's address (32 bytes from here) */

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
    uint32_t win;               /* the RANGE node of the window it lies in (0: it stays where it was recorded) */
    FxOpnd   v;
} FxSink;

/* Taken, the branch `x == 0` at `pc` leaves out a division by `x`. A compiler takes such a divisor for impossible, and what
 * the division would have set may be used all the same: a re-run stops there (`skipsDivision` in
 * `Trjitt/Decompile/FissionTape.lean`), and a run that goes that way is not recorded as a call. */
static inline int fx_skips_division(const TrjittSimdProgram *p, uint64_t pc) {
    const TrjittSimdInsn *q = &p->insns[pc];
    if (q->kind != SIMD_OP_JCC64_IMM || q->subop != SIMD_COND_EQ || q->imm64 != 0ULL || q->off < 1 || q->off > 32) return 0;
    for (uint64_t i = pc + 1ULL; i <= pc + (uint64_t)q->off && i < p->num_slots; i++) {
        const TrjittSimdInsn *d = &p->insns[i];
        if (d->kind == SIMD_OP_ALU64_REG && (d->subop == SIMD_ALU_DIV || d->subop == SIMD_ALU_MOD) && d->src == q->dst) return 1;
    }
    return 0;
}

/* ---- the count of a certified division (`pool_fission_exact.c`) --------------------------------------------- */

enum { EX_K = 0, EX_VAR = 1, EX_APP = 2, EX_ADD = 3 };
/* `Fn.code` in `Trjitt/Decompile/Udiv128Code.lean`. */
enum { EXF_LOW32 = 0, EXF_CLZ = 7, EXF_MUL = 8, EXF_MULHI = 9, EXF_DIVU = 10, EXF_OR = 11, EXF_AND = 12, EXF_XOR = 13, EXF_SHL = 14,
       EXF_SHR = 15, EXF_LTU = 16, EXF_EQZ = 17, EXF_SHLLO = 18, EXF_SHLHI = 19, EXF_SHRLO = 20, EXF_SHRHI = 21 };
#define EX_KNOWN (0x3FFF80U | 1U)
#define EX_AT(w, lo) ((uint32_t)((w) >> (lo)) & 4095U)
#define EX_KA(w)     (((w) >> 16) & 0xFFFFFFU)
#define EX_KB(w)     ((w) >> 40)
typedef struct FxExTerm { uint8_t tag, fn, inner; uint16_t a[4]; uint64_t k; } FxExTerm;    /* `inner`: it depends on a loop's variables */
typedef struct FxExact {
    uint32_t        n_terms, n_code;
    FxExTerm       *t;
    const uint64_t *code;       /* the constant, a sum, a way */
} FxExact;
/* NULL when the words are none that this file can evaluate. */
FxExact *fx_exact_new(const uint64_t *words, uint32_t n);
void     fx_exact_free(FxExact *x);
/* Instructions for the dividend `v[0] + 2^64 v[1]` and the divisor `v[2] + 2^64 v[3]`, which is not zero. */
uint64_t fx_exact_steps(const FxExact *x, const uint64_t v[4]);
uint32_t fx_exact_bits_end(const FxExact *x, uint32_t at);
uint32_t fx_exact_way_end(const FxExact *x, uint32_t at);

/* A call the slicer recorded as one operation: the callee is re-run on the actual arguments. */
#define FX_MAX_WIN 48U
#define FX_CALL_MAX_IN  32U     /* of a callee at most FX_CAND_MAX_IN; words of seeds and program of a derivation */
#define FX_CAND_MAX_IN  12U
#define FX_CAND_MAX_OUT 4U      /* cells of its caller's that a callee may store to, */
#define FX_CALL_MAX_OUT 9U      /* and what it leaves in r1 .. r5 that its caller reads: a function gives 16 bytes in two registers. Those outputs come last, at the "addresses" 1 .. 5 */
#define FX_OUT_REG 0xF0U        /* `aux` of the CALLOUT of register r, more by r, until it is known whether anything reads it (`fx_keep_raw`) */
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
    uint64_t   r0, left[5];     /* `left`: r1 .. r5 when it returned */
    uint32_t   steps;
    uint32_t   unread;          /* argument registers that held something not known, which the callee does not use: a mask */
    uint32_t   intrinsic;       /* TRJITT_FX_UDIVMOD128: proved to be that (`fx_divides`); or 0 */
    const FxExact *exact;       /* ... and how many instructions it takes; or NULL */
    uint8_t    elf_sha256[32];  /* of the callee's program */
    /* Not a callee but a program address derived from values (kept paths): FX_PDA_FIND or FX_PDA_CREATE. The
     * inputs are the words of the seeds, `seed_len` bytes of them, and the program's address after them; the
     * outputs are the four words of the address, `r0` is the bump and `steps` the compute units (`CallSpec.derive`
     * in `Trjitt/Decompile/FissionTape.lean`). There is no result when the seeds give no address. */
    uint32_t   derive, seed_len;
} FxCall;

/* What a kept path's run was, for the certificate checker (`pool_fission_cert.c`), beside the transaction's
 * shape. `bad`: a program ran as native code, so nothing is known of it. */
#define FX_CERT_PROGS 64U
typedef struct FxCertWin { uint64_t root, range; uint32_t lo, hi, wrote, node; } FxCertWin;    /* `node`: the root's */
typedef struct FxCertRun {
    uint32_t  n_progs, bad, n_wins;
    uint64_t  heap, r0;                           /* `r0`: what the last instruction, or the call that ended it, returned */
    uint64_t  rent[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t   rent_sysvar[17];
    const TrjittSimdProgram *prog[FX_CERT_PROGS];
    uint8_t   elf_sha256[FX_CERT_PROGS][32];      /* another handle of a program is the same program */
    FxCertWin win[FX_MAX_WIN];
} FxCertRun;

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
    const struct FxPda *pda;     /* program-address queries on parameters */
    const uint32_t *pda_uses;   /* how often the path searched for each (0 for a FX_PDA_CREATE) */
    uint32_t        n_pda;
    const struct FxIdent *ident; /* of own accounts `touched` says a sliced frame saw */
    uint32_t        n_ident;
    const uint8_t  *touched;    /* per account: 1 its final image is what `res`, `ident` and the sinks say,
                                   0 it ends as it began */
    const uint8_t  *lam_ident;  /* per account: its lamports end as they began */
    const TrjittSimResult *res; /* post images of the requested accounts */
    /* statistics */
    uint64_t        insns, tainted_insns, native_frames, sliced_frames;
    uint32_t        n_win;
    uint32_t        n_inner;    /* calls that a call (TRJITT_SIM_HOST_CALL) made, at any depth */
    uint32_t        ret_len;    /* what it returned: stores to FxEnv.ret */
    uint8_t         ret_program[32];
    const FxCertRun *cert;
} FxRawPath;

typedef struct FxSlicer FxSlicer;

/* The shared accounts of a batch, as the slicer needs them. */
typedef struct FxHotSet {
    uint32_t        n;
    const uint8_t (*keys)[32];
} FxHotSet;

FxSlicer *fx_slicer_new(const TrjittSimSnapshot *snap);
int       fx_slicer_set_hot(FxSlicer *s, const FxHotSet *hot);     /* `hot->keys` is borrowed */
int       fx_slicer_bind(FxSlicer *s, const TrjittSimSnapshot *snap);
void      fx_slicer_free(FxSlicer *s);
TrjittSimWorker *fx_slicer_worker(FxSlicer *s);
/* Whether to ask of the callees it records if they divide (`fx_divides`). */
void      fx_slicer_set_division(FxSlicer *s, int on);
/* Whether the function at `entry_pc` is proved to be `u128_div_rem` (`TRJITT_FX_UDIVMOD128`), from any thread. The
 * checker is asked once for each function in the life of the process. */
int       fx_divides(const TrjittSimProgram *program, uint64_t entry_pc, const FxExact **exact);

/* Instruction-data bytes that are parameters: a LOAD node with `a == FX_PARAM_ACCT` reads
 * `aux` bytes at `x & 0xFFF` of the data of top-level instruction `x >> 12`. */
#define FX_PARAM_ACCT 127U
#define FX_IX_PARAM_BYTES 4095U         /* longest instruction data that may hold parameters */
/* Bytes a program-address query (`FxPda`) of the path answers with: a LOAD node with
 * `a == FX_PDA_ACCT` reads at `x & 63` of answer `x >> 6` (the address, then the bump at 32). */
#define FX_PDA_ACCT   126U
/* The clock as system calls give it (`TrjittSimClock`), where it is not a constant of the path. */
#define FX_CLOCK_ACCT 125U

/* A path that is kept (`TrjittPathStore`) may reach a shared account at an address it computes, like
 * the next entry of a ring. The bytes it reaches through one such address are a *window*: they lie
 * where they were recorded plus `D`, what the address differs by. Its RANGE node computes D (`a`
 * less the recorded value `imm`) and is a guard as well: D has to be between `lo` and `lo + span`,
 * which keeps the window inside the account and off every byte the path reaches at a fixed place.
 * A LOAD in a window has the RANGE node as `b`. */
#define FX_RANGE_VAL(lo, span) ((uint64_t)(uint32_t)(lo) | ((uint64_t)(uint32_t)(span) << 32))

/* What else of a transaction is a parameter. A family is a set of transactions of one structure;
 * what differs between its members is symbolic while one of them is sliced: the address of an
 * account, and, of an account only that transaction names, its lamports and bytes of its data. */
typedef struct FxSymAcct {
    uint8_t        key;         /* the address differs */
    uint8_t        lam;         /* the lamports differ (own accounts only) */
    uint8_t        pad[2];
    uint32_t       dlen;
    const uint8_t *dmask;       /* per data byte: it differs (own accounts only; NULL: none does) */
} FxSymAcct;
typedef struct FxSym {
    const uint8_t *const *pmask;    /* per top-level instruction: which data bytes are parameters (or NULL) */
    const FxSymAcct      *acct;     /* per account of the transaction (or NULL: none has a symbolic part) */
} FxSym;

/* A program-address derivation whose seeds are parameters. `e[k]` is the shadow entry of byte `k`
 * of the seeds followed by the program address (0: the byte is `lit[k]`). A member takes the path
 * only if its own derivation succeeds and, where `expect` is set, gives the address `xe`/`xlit`. */
#define FX_PDA_FIND   1U        /* sol_try_find_program_address: the bump is searched */
#define FX_PDA_CREATE 2U        /* the seeds as they are */
#define FX_PDA_BYTES  288U      /* of seeds */
#define FX_MAX_PDA    24U       /* per path */
typedef struct FxPda {
    uint8_t  kind, bump, expect, pad;
    uint32_t n;                 /* seed bytes */
    uint32_t e[FX_PDA_BYTES + 32U];
    uint8_t  lit[FX_PDA_BYTES + 32U];
    uint32_t xe[32];
    uint8_t  xlit[32];
} FxPda;

/* Bytes of one of the transaction's own accounts that end as they began. */
typedef struct FxIdent { uint32_t acct, off, len; } FxIdent;

/* Shadow entries, as `FxPda` holds them (`pool_fission_slice.c`): bit 31 set, the account's index
 * in bits 24..30, and an offset: into its data, or FX_KEY_OFF + k / FX_LAM_OFF + k. */
#define FX_KEY_OFF 0xFFFFC0U
#define FX_LAM_OFF 0xFFFFF8U
static inline uint32_t fx_off_to_x(uint32_t off) { return off >= FX_KEY_OFF ? (off | 0xFF000000U) : off; }
static inline uint32_t fx_x_to_off(uint32_t x)   { return x & 0xFFFFFFU; }

/* Run `tx` on the snapshot with `state` laid over it, recording the path it takes as a function of
 * the shared accounts' bytes and of what `sym` names. `req`/`n_req` are the accounts whose post
 * images are wanted. */
int fx_slice_tx(FxSlicer *s, const TrjittSimTx *tx, const TrjittSimOptions *opts,
                const TrjittSimAccountUpdate *state, size_t n_state,
                const uint8_t (*req)[32], uint32_t n_req, const FxSym *sym, FxRawPath *out);

/* `SHA-256(msg, bump if not NULL, program, "ProgramDerivedAddress")` into `out`; 1 when that is an
 * address (not a curve point). (`pool_fission_pda.c`) */
int       fx_pda_derive(const uint8_t *msg, uint32_t n, const uint8_t *bump, const uint8_t program[32], uint8_t out[32]);

/* One member's derivation: `n` seed bytes at `msg`, under `program`. FX_PDA_FIND searches the bump.
 * `want`, when not NULL, is the address the path needs. `ok` is set when the derivation succeeds
 * and gives it; then `bump` is what a search finds and `addr` the address. */
typedef struct FxPdaJob {
    const uint8_t *msg, *program, *want;
    uint32_t n;
    uint8_t  kind, bump, ok, pad;
    uint8_t  addr[32];
} FxPdaJob;
/* The derivation of a call site (`FxCall.derive`) on the words `in`. The compute units, or -1 when there is no
 * address. What has been derived is remembered, for all threads of the process, without a lock. */
int64_t   fx_pda_site(uint32_t kind, uint32_t seed_len, const uint64_t *in, uint64_t *bump, uint64_t out[4]);
#define FX_PDA_UNITS 1500ULL    /* for each bump that is tried */
typedef struct FxPdaSolver FxPdaSolver;
FxPdaSolver *fx_pda_solver_new(void);
void         fx_pda_solver_free(FxPdaSolver *z);
int          fx_pda_solve(FxPdaSolver *z, FxPdaJob *jobs, size_t n);     /* 0, or -1 without memory */

void      fx_slicer_set_summarize(FxSlicer *s, uint32_t guards);
/* Guard that accounts whose lamports a path changes end with the snapshot's rent-exempt minimum. */
void      fx_slicer_set_rent(FxSlicer *s, int on);
/* Record for any later state, not for one batch: the clock is a value, and so are addresses in
 * windows. Every account that is not a program has to be in the hot set. */
void      fx_slicer_set_keep(FxSlicer *s, int on);
/* From now on the function at `entry_pc` of the program with this hash is followed where it is called, and not made one operation. 0 when that was known. */
int       fx_slicer_avoid(FxSlicer *s, const uint8_t elf_sha256[32], uint64_t entry_pc);

/* Have a tape checked against the programs it stands for (`pool_fission_cert.c`): 1 when the checker
 * proved it, 0 when it did not, below 0 when it could not read the certificate or (FX_CERT_OUTSIDE) was
 * not asked: a program ran as native code, or the engine took a fee. `sym` names the instruction data that
 * varies and the accounts whose address does. With a 1, `foot` is what `trjitt_certify_footprint` said, in memory of `malloc`. */
#define FX_CERT_OUTSIDE (-100)
typedef struct FxTapeX FxTapeX;
typedef struct FxProver FxProver;      /* the programs that the checker has loaded; for one thread */
FxProver *fx_prover_new(void);
void      fx_prover_free(FxProver *v);
int32_t   fx_cert_path(FxProver *v, const FxRawPath *rp, const FxTapeX *x, const TrjittSimTx *tx, const TrjittPathAccount *ac, const FxSym *sym, uint64_t **foot, uint64_t *n_foot);

/* Re-run a recorded call on actual arguments. Returns the instructions it executed (what it
 * costs in compute units) with the results, or -1 when the run leaves what was recorded (another
 * memory cell, a syscall, a fault, the step bound). */
int fx_call_replay(const FxCall *c, const uint64_t reg[5], const uint64_t *in,
                   uint64_t *r0, uint64_t *out);

/* Exact value of one operation (shared by the slicer's checks, constant folding and both tape
 * evaluators). Division by zero yields 0: a guard on the divisor precedes every division. */
static inline uint64_t fx_cmp8(uint64_t a, uint64_t b) {
    const uint64_t x = a ^ b;
    if (!x) return 0ULL;
    const uint32_t s = (uint32_t)__builtin_ctzll(x) & 56U;
    return (uint64_t)((int64_t)((a >> s) & 0xFFULL) - (int64_t)((b >> s) & 0xFFULL));
}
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
        case TRJITT_FX_CMP8:   return fx_cmp8(a, b);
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
    return (op >= TRJITT_FX_ADD && op <= TRJITT_FX_SET) || op == TRJITT_FX_CMP8;
}

/* 128-bit quotient and remainder (`out` = quotient low, high, remainder low, high). The divisor is
 * not zero: the evaluators treat a zero divisor as a path that does not hold. */
static inline void fx_udivmod128(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi, uint64_t out[4]) {
    const __uint128_t a = ((__uint128_t)a_hi << 64) | a_lo, b = ((__uint128_t)b_hi << 64) | b_lo;
    const __uint128_t q = a / b, r = a % b;
    out[0] = (uint64_t)q; out[1] = (uint64_t)(q >> 64);
    out[2] = (uint64_t)r; out[3] = (uint64_t)(r >> 64);
}

/* ---- native code (`pool_fission_jit.c`) ----------------------------------------------------- */

/* What a call exchanges with its callee: registers r1..r5 and the recorded input cells in, r0 and
 * the output cells out. */
typedef struct FxCallBlk { uint64_t reg[5], in[FX_CALL_MAX_IN], out[FX_CALL_MAX_OUT], r0; } FxCallBlk;
/* Runs a callee on `blk`. Returns the instructions it executed, or a negative number when the run
 * leaves what was recorded (or what the native code covers). */
typedef int64_t (*FxCalleeFn)(FxCallBlk *blk);
/* How a tape makes a call: `ctx` is the call site's. */
typedef int64_t (*FxCallFn)(void *ctx, FxCallBlk *blk);

/* A call as a tape's operations name it (`imm` of a CALLF). */
typedef struct FxTapeCall {
    void     *ctx;
    uint32_t  n_in, n_out;
    uint16_t  reg[5], in[FX_CALL_MAX_IN];
} FxTapeCall;

#define FX_TAPE_REDUCE 0U       /* LOAD reads `aux` bytes at `imm` of `mem` and leaves them at `out[d]`; STOREs go to `mem` */
#define FX_TAPE_POST   1U       /* LOAD reads word `d` of `mem`; OUT writes word `imm` of `out` */
#define FX_TAPE_PATH   2U       /* a whole path: `mem` is a `FxSlots`, LOAD and STORE name an entry in the upper byte of
                                   `imm` and an offset from it in the rest; OUT as above; STOREs to accounts go
                                   to the log (`FxLog`) */
#define FX_AT(slot, off) (((uint32_t)(slot) << 24) | (uint32_t)(off))
#define FX_SLOT_KEYS   126U     /* entries after the accounts': the message's addresses, the clock, */
#define FX_SLOT_CLOCK  127U
#define FX_SLOT_IX     128U     /* and the data of each instruction */
/* After the clock: the compute units the transaction may take. A path holds only within them. They depend on
 * the outcome (`fx_norm_units`), so a tree of several paths finds them by it: `by[0]` for success, `by[1 + i]`
 * for an error of instruction i. */
#define FX_NORM_IXS    64U      /* instructions of a transaction on a kept path */
typedef struct FxEnv {
    TrjittSimClock clock;
    uint64_t       cu_limit, by[1U + FX_NORM_IXS];
    uint8_t        pad[1024U - sizeof(TrjittSimClock) - 8U * (2U + FX_NORM_IXS)];
    uint8_t        ret[TRJITT_SIM_MAX_RETURN_DATA];     /* what a call returned (`retAt`, `Trjitt/Decompile/FissionTx.lean`) */
} FxEnv;
_Static_assert(offsetof(FxEnv, ret) == 1024U, "retAt");
/* What a path reads. An account is where its owner has it, and nothing else is there: its data at `at[a] + 8`, and its lamports,
 * which a tape has at offsets 0 .. 7, in the table itself. */
#define FX_SLOTS       (FX_SLOT_IX + FX_NORM_IXS)
typedef struct FxSlots { const uint8_t *at[FX_SLOTS]; uint64_t lamports[FX_SLOT_KEYS]; } FxSlots;
static inline int fx_is_lamports(uint32_t slot, uint32_t off) { return slot < FX_SLOT_KEYS && off < 8U; }
static inline const uint8_t *fx_slot_at(const FxSlots *s, uint32_t slot, uint32_t off) {
    return fx_is_lamports(slot, off) ? (const uint8_t *)&s->lamports[slot] + off : (const uint8_t *)((uintptr_t)s->at[slot] + off);
}
#define FX_AT_LIMIT    FX_AT(FX_SLOT_CLOCK, offsetof(FxEnv, cu_limit))
#define FX_AT_BY(k)    FX_AT(FX_SLOT_CLOCK, offsetof(FxEnv, by) + 8U * (k))
#define FX_MAX_STORES  2048U    /* per tape */

/* What a path writes to accounts. A tape leaves the values behind the first FX_LOG_AT bytes of `out`, and only when it holds
 * are they put where they belong, by `fx_store` or by the host. Stores to bytes that follow each other are a *run*, whose bytes lie side by
 * side in the log. Runs are put in place in the order of the tape. One that moves (STOREX) has the distance, 8 bytes, right before its bytes. */
#define FX_LOG_AT      16U      /* the units, and which path of a tree */
#define FX_LOG_BYTES   (16U * FX_MAX_STORES)
typedef struct FxLogRun { uint32_t off; uint16_t at, len; uint8_t acct, moves; } FxLogRun;
typedef struct FxLog { uint32_t words; uint16_t first[9], n[9]; FxLogRun run[]; } FxLog;     /* what `out` has to have room for; the runs by path of the tree */
/* Where the log is while the operations of a tape go by: the same for the generator, the interpreter and `fx_log_of`. */
typedef struct FxLogAt { FxLogRun run; uint32_t end; uint16_t by; uint8_t open, fresh; } FxLogAt;
static inline int fx_is_logged(const TrjittFissionOp *o) { return (o->op == TRJITT_FX_STORE || o->op == TRJITT_FX_STOREX) && (o->imm >> 24) < FX_SLOT_KEYS; }
/* Where in the log the bytes of store `o` are. `fresh`: it is the first of its run. */
static inline uint32_t fx_log_step(FxLogAt *l, const TrjittFissionOp *o) {
    const uint8_t acct = (uint8_t)(o->imm >> 24), moves = o->op == TRJITT_FX_STOREX;
    const uint32_t off = o->imm & 0xFFFFFFU;
    l->fresh = !(l->open && l->run.acct == acct && l->run.moves == moves && l->run.off + l->run.len == off && off != 8U && (!moves || l->by == o->b));
    if (l->fresh) {
        l->run = (FxLogRun){ off, (uint16_t)(l->end + (moves ? 8U : 0U)), 0U, acct, moves };
        l->end = l->run.at; l->by = o->b; l->open = 1U;
    }
    const uint32_t at = l->end;
    l->end += o->aux; l->run.len = (uint16_t)(l->run.len + o->aux);
    return at;
}

/* Operations of a tree of paths, for the code generator only. FORK: go on when (a != 0) == aux, else at the ELSE
 * with the same `imm`. END: a path ends, `imm` is its number in the tree, left in word 1 of `out`. After an END
 * comes the ELSE of the last FORK whose other side is still to come. */
enum { FX_OP_FORK = TRJITT_FX_OP_COUNT, FX_OP_ELSE, FX_OP_END,
/* And of one with a memo (`pool_fission_memo.c`), whose entry is where parameters are otherwise. SAME: find the units
 * whose words are those of the entry. SEG: segment `imm` begins; if the entry does not speak for it, no unit is known.
 * SKIP: go on at the next JOIN if every unit of set `imm` is known. SAVE: `a` into value `imm` of the entry; SAVED: that value. */
       FX_OP_SAME, FX_OP_SEG, FX_OP_SKIP, FX_OP_JOIN, FX_OP_SAVE, FX_OP_SAVED };
#define FX_TREE_FORKS 64U
#define FX_TREE_PATHS 8U        /* paths of one structure whose beginnings they share: code that goes through these once */
#define FX_TREE_OPS   40000U

/* Runs a tape. Returns 1 when every guard held (its STOREs are applied, or those of a path to accounts in the log), else 0 (none is). */
typedef int64_t (*FxTapeFn)(void *mem, const uint64_t *params, uint64_t *out);

struct FxTapeX {
    uint32_t               kind;
    uint32_t               n_params, n_consts, n_ops;   /* values are numbered in that order */
    const TrjittFissionOp *ops;
    const uint64_t        *consts;
    FxTapeCall            *calls;
    uint32_t               n_calls;
    FxCallFn               call;
    const TrjittSimdProgram *const *ro;
    FxTapeFn               fn;          /* its native code, or NULL */
    uint32_t               runs;        /* interpreted runs so far: when to compile */
    const uint16_t        *takes;       /* pre and post tapes: which of the path's own words each parameter is */
    const struct FxMemoPlan *memo;      /* with a memo: its units */
    const FxLog           *log;         /* of a path: what it leaves in the log */
};

/* ---- guards that need not be evaluated again (`pool_fission_memo.c`) ------------------------ */

#define FX_MEMO_UNITS 64U
#define FX_MEMO_WORDS 952U      /* that an entry holds */
/* What is read of one account and its address (`acct`), or one word of instruction data (`acct` 255). */
typedef struct FxMemoUnit { uint64_t words; uint16_t piece, n_pieces; uint8_t acct; } FxMemoUnit;     /* `words`: as in `TrjittPathStamp` */
typedef struct FxMemoPiece { uint32_t off; uint8_t slot, w; } FxMemoPiece;
typedef struct FxMemoWrote { uint64_t words; uint8_t acct; } FxMemoWrote;
typedef struct FxMemoPlan {
    FxTapeFn    fn;             /* takes the entry for its parameters */
    const FxLog *log;
    uint64_t    made;           /* when: another plan may come to lie here, in a store that takes this one's memory */
    uint32_t    n_units, n_pieces, n_saved, n_sets;
    uint32_t    n_guards, n_skip;
    uint8_t     anchor;         /* the account whose address finds the entry, or 255 */
    FxMemoUnit  unit[FX_MEMO_UNITS];
    const FxMemoPiece *piece;
    const FxMemoWrote *wrote;
    const uint64_t    *set;     /* for the generator */
    uint64_t    way[FX_TREE_PATHS];     /* per path: the segments on the way to it */
    struct { uint16_t wrote, n_wrote; } leaf[FX_TREE_PATHS];
} FxMemoPlan;
typedef struct FxMemoEntry {
    const FxMemoPlan *plan;     /* whose entry it is, or NULL */
    uint64_t made, unknown, compare, stale, held, pad[2];
    uint64_t version[FX_MEMO_UNITS];
    uint64_t data[FX_MEMO_WORDS];       /* the pieces, then the values of calls */
} FxMemoEntry;
_Static_assert(sizeof(FxMemoEntry) == 8192U, "FX_MEMO_ENTRY");
int fx_memo_run(const FxMemoPlan *p, TrjittPathMemo *m, const FxSlots *slots, TrjittPathStamp *stamps, const uint8_t *from, uint64_t *left);

/* Memory handed out once and never taken back. */
typedef struct FxArena { uint8_t *p; size_t used, cap; } FxArena;
static inline void *fx_arena_take(FxArena *a, size_t n, size_t align) {
    const size_t at = (a->used + align - 1U) & ~(align - 1U);
    if (at > a->cap || a->cap - at < n) return NULL;
    a->used = at + n;
    return a->p + at;
}

/* What generated code calls. The entry of each process's own table (`trjitt_path_attach`) when the
 * code is shared between processes, which have the library at different addresses. */
enum { FX_FN_OP_SLOW, FX_FN_DIV_SLOW, FX_FN_CALL, FX_FN_COUNT };
void       fx_code_calls(const void **table);       /* fills in all but FX_FN_CALL */

typedef struct FxCode FxCode;
/* The log of a tape or tree of `n_leaf` paths (0: a tape), in memory from `take`; NULL when it has a store or load that no log and no
 * slot stands for, or there is no memory. */
const FxLog *fx_log_of(const TrjittFissionOp *ops, uint32_t n_ops, uint32_t n_leaf, void *(*take)(void *user, size_t n), void *user);
const FxMemoPlan *fx_memo_plan(FxCode *code, const FxTapeX *x, uint32_t n_leaf, void *(*take)(void *user, size_t n), void *user);
FxCode    *fx_code_new(void);
/* Code goes to `w`, which is `x` where it runs, and names nothing that only this process has: it
 * calls through `calls`, and read-only data of programs is copied to `data` first. */
FxCode    *fx_code_new_shared(void *w, void *x, size_t size, const void *const *calls, FxArena *data);
size_t     fx_code_room(const FxCode *c);
size_t     fx_code_size(const FxCode *c);
uint32_t   fx_paths_joined(const TrjittPathStore *s);      /* how often paths of one structure were joined to run as one */
int        fx_code_runs(const FxCode *c);  /* in this process */
void       fx_code_free(FxCode *c);
/* Puts `n` bytes of code where they run; NULL without room. */
void      *fx_code_publish(FxCode *c, const uint8_t *code, size_t n);
void       fx_code_reset(FxCode *c);    /* forget all of it; none of it may be running */
size_t     fx_code_bytes(const FxCode *c);
/* NULL when the tape or the callee has something the generator does not cover. */
FxTapeFn   fx_jit_tape(FxCode *c, const FxTapeX *t);
/* `known[i]`: register r(i + 1) always holds `k->reg[i].val`. */
FxCalleeFn fx_jit_callee(FxCode *c, const FxCall *k, const uint8_t known[5]);
/* A division as native code: `out[i]` is the output cell of word `i` of quotient and remainder. It leaves `r0` alone. */
FxCalleeFn fx_jit_exact(FxCode *c, const FxExact *x, const uint8_t out[4]);

/* ---- kept paths as proved code (`pool_fission_proved.c`) ------------------------------------- */

typedef struct FxProved FxProved;
/* The tapes of `n` paths of one structure as code that is proved to do what they do: what `trjitt_lower_tapes` says of them, in
 * memory of `malloc`, or NULL (`why`, when not NULL). `ro[i]`: the hashes of the programs whose data tape i reads. */
/* `of`, or NULL: the function whose copy could not be written, when it is that; else its `known` is 0. */
typedef struct FxCallee { uint8_t elf_sha256[32]; uint64_t entry_pc; int known; } FxCallee;
uint64_t  *fx_lower_paths(FxProver *v, const FxTapeX *const *x, const uint8_t (*const *ro)[32], uint32_t n, const TrjittPathAccount *ac, uint32_t n_ac, uint64_t *n_words, char why[128],
                           FxCallee *of);

const FxProved *fx_proved_load(FxCode *code, uint64_t *w, uint64_t n, const FxTapeX *const *x, uint32_t n_x, const uint64_t len[FX_SLOTS], uint32_t *joined, void *(*take)(void *user, size_t n), void *user);
void       fx_proved_warm(void);
/* 1 when a path held. `left[0]`: its units, `left[1]`: which one; behind them its log, as `x->log` of its tape says. `say`: how it ended, if none did. */
/* `stamps`: as in `trjitt_path_run_memo`, or NULL; `from[a]`: where account `a` of the path stands there, or NULL when that is `a`. */
int        fx_proved_run(const FxProved *p, const FxSlots *slots, const TrjittPathStamp *stamps, const uint8_t *from, uint64_t *left, int say);
/* Of this thread's runs with stamps: how many there were of code whose prologue can use them, and how many of these found all versions known. */
void       fx_pre_counts(uint64_t *asked, uint64_t *known);

/* ---- results that wait (`pool_fission_take.c`) ------------------------------------------------ */

/* What a path reads of accounts, from `trjitt_certify_footprint`. The needs of the words that move are about values of the tape, which the code of a path does not leave: `op` computes
 * them again from the accounts, by the few operations they take. */
typedef struct FxFootRead { uint32_t off, len; uint8_t slot; } FxFootRead;         /* side by side in the order of their addresses */
typedef struct FxFootMove { uint32_t off; uint8_t slot, fixed; } FxFootMove;       /* `fixed`: only while it is made: it is read like any other, since a need is about a value that `op` cannot give */
typedef struct FxFootOp { uint64_t imm; uint16_t a, b; uint8_t op, aux; } FxFootOp;
typedef struct FxFootNeed { uint16_t y, x, move; uint8_t kind; } FxFootNeed;       /* 0: a range, 1: a side of 0, 2: a side of `x` */
typedef struct FxFootAdjust { uint32_t at; uint16_t move; } FxFootAdjust;          /* the 8 bytes at `at` of the log move with a word */
typedef struct FxFoot {
    uint64_t whole[2];
    uint32_t n_read, n_move, n_op, n_need, n_adjust, read_bytes;
    const FxFootRead *read; const FxFootMove *move; const FxFootOp *op; const FxFootNeed *need; const FxFootAdjust *adjust;
} FxFoot;
#define FX_FOOT_OPS 2048U
/* `fixed`: accounts that are part of the structure. NULL when there is no footprint, or no room. */
const FxFoot *fx_foot_new(const uint64_t *w, uint64_t n, const FxTapeX *x, const uint64_t len[FX_SLOTS], const uint64_t fixed[2], void *(*take)(void *user, size_t n), void *user);
/* Writes down a run that held: what it read (`slots`, on which nothing has been stored) and its log. `from`: the position in the transaction of each of the `n_ac` accounts, or
 * NULL. 0 when it takes more than `room` bytes. */
int        fx_receipt(const FxFoot *f, const FxLog *log, const uint64_t *left, const FxSlots *slots, const TrjittPathAccount *ac, uint32_t n_ac, const uint8_t *from, TrjittPathReceipt *r, size_t room);

/* The interpreter of the same tapes; `v` has room for every value. */
int64_t    fx_tape_run(const FxTapeX *t, void *mem, const uint64_t *params, uint64_t *out, uint64_t *v);
/* Run it for the operation at which it is given up, or UINT32_MAX when it holds (and is applied). */
uint32_t   fx_tape_where(const FxTapeX *t, void *mem, const uint64_t *params, uint64_t *out, uint64_t *v);

#endif /* TRJITT_POOL_FISSION_INTERNAL_H */
