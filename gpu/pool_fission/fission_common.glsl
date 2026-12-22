/* Shared by fission_pre.comp, fission_reduce.comp and fission_post.comp: the buffers of the one
 * descriptor set, and the record layouts. fission_gpu.c mirrors every constant here. */
#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require

#define FX_NOOP     0xFFFFFFFFu
#define FX_FALLBACK 0xFFFFFFFEu
#define FX_NONE     0xFFFFFFFDu
#define FX_UNSET    0xFFFFFFFCu     /* what the host fills `taken` with before the batch */
#define FX_MAX_CHAIN 4u             /* recorded paths per transaction (TrjittFissionOptions.max_paths) */

/* One pool: where its digests, parameters, shared bytes and outputs are in the batch's buffers. */
struct PoolDesc {
    uint digest_base, n_digests, n_tx, tx_base;
    uint param_base, n_params, arena_base, arena_len;       /* arena_base in 32-bit words, arena_len in bytes */
    uint out_base, n_out_words, pad0, pad1;
};

/* What fission_pre.comp leaves per digest: everything the reducer needs, already checked. */
#define REC_TAPE     0u
#define REC_NOOP     1u
#define REC_FALLBACK 2u             /* the engine recorded no path: the reducer stops here */
#define REC_INVALID  3u             /* failed a check; the reason is in bits 8.. of `kind` */
struct Rec {
    uint kind;          /* REC_* | reason << 8 | generated function << 16 */
    uint next;          /* absolute digest index, or FX_NONE */
    uint param_abs;     /* first parameter word in `params` */
    uint ops_off;       /* first operation in `ops` */
    uint n_ops;
    uint np_nc;         /* n_params | n_consts << 16 */
    uint consts_off;    /* first constant in `sconsts` */
    uint shape;
};

/* Reasons a digest is REC_INVALID. */
#define BAD_SHAPE_INDEX 1u
#define BAD_SHAPE       2u          /* the tape failed the host's checks, or has an operation no reducer here evaluates */
#define BAD_N_PARAMS    3u
#define BAD_PARAM_RANGE 4u
#define BAD_NEXT        5u
#define BAD_CHAIN       6u          /* longer than FX_MAX_CHAIN, or cyclic */
#define BAD_ARENA_RANGE 7u
#define BAD_OUT_RANGE   8u
#define BAD_CALL        9u          /* CALLF / CALLOUT: has to be re-run in the virtual machine */

/* Shape table: SHP_WORDS words per shape at the start of `shp`, the lists after it. */
#define SHP_WORDS      16u
#define SHP_FLAGS      0u           /* bit 0: tape passed the host's checks; bit 1: has a call */
#define SHP_N_PARAMS   1u
#define SHP_N_CONSTS   2u
#define SHP_N_OPS      3u
#define SHP_N_VALUES   4u
#define SHP_N_LOADS    5u
#define SHP_N_STORES   6u
#define SHP_OPS_OFF    7u
#define SHP_CONSTS_OFF 8u
#define SHP_STORES_OFF 9u           /* in `shp`: n_stores pairs (arena offset, value | width << 16) in tape order */
#define SHP_LOADS_OFF  10u          /* in `shp`: n_loads pairs (output word, value) */
#define SHP_MAX_END    11u          /* largest offset + width any LOAD or STORE touches */
#define SHP_GEN_ID     12u          /* 1 + index of the generated function, 0: interpret */
#define SHP_SCHED_OFF  13u          /* in `sched`: first step of the wave schedule */
#define SHP_N_STEPS    14u
#define SHP_MAX_OUT    15u          /* 1 + largest output word a LOAD writes */

/* Per pool, from the reducer. */
#define PST_WORDS   8u
#define PST_DONE    0u              /* transactions reduced */
#define PST_STOP    1u              /* 0: all; 1: fallback digest; 2: no path held; 3: invalid record */
#define PST_DETAIL  2u              /* the record's `kind` when PST_STOP is 3 */
#define PST_EVALS   3u              /* tapes evaluated */
#define PST_MISSES  4u              /* of them, paths that did not hold */
#define PST_SUBGROUP 5u             /* gl_SubgroupSize | gl_NumSubgroups << 16 as the reducer ran */
#define PST_MAGIC   6u              /* 0xF155104E when the reducer's last statement ran */

/* Per pool, from fission_post.comp. */
#define CNT_WORDS   8u              /* [0..3] path taken by hop, [4] no-op, [5] not reduced, [6] output words */

layout(push_constant) uniform Ctl { uint n_pools; uint n_shapes; uint max_digests; uint max_tx; } ctl;

layout(std430, set = 0, binding = 0)  readonly buffer BPools   { PoolDesc pools[]; };
layout(std430, set = 0, binding = 1)  readonly buffer BDigests { uvec4 digests[]; };    /* shape, next, param_off, n_params */
layout(std430, set = 0, binding = 2)  readonly buffer BParams  { uint64_t params[]; };
layout(std430, set = 0, binding = 3)  readonly buffer BShapes  { uint shp[]; };
layout(std430, set = 0, binding = 4)  readonly buffer BOutOff  { uint out_off[]; };     /* per transaction */
layout(std430, set = 0, binding = 5)  buffer BRecs    { Rec recs[]; };                  /* per digest */
layout(std430, set = 0, binding = 6)  buffer BArena   { uint arena_io[]; };
layout(std430, set = 0, binding = 7)  buffer BTaken   { uint taken[]; };                /* per transaction */
layout(std430, set = 0, binding = 8)  buffer BOutW    { uint64_t outw[]; };
layout(std430, set = 0, binding = 9)  buffer BStatus  { uint pstat[]; };
layout(std430, set = 0, binding = 10) buffer BResults { uvec4 results[]; };             /* per transaction */
layout(std430, set = 0, binding = 11) buffer BCounts  { uint counts[]; };
layout(std430, set = 0, binding = 12) readonly buffer BOps    { uvec4 ops[]; };         /* TrjittFissionOp, 16 bytes */
layout(std430, set = 0, binding = 13) readonly buffer BConsts { uint64_t sconsts[]; };
layout(std430, set = 0, binding = 14) readonly buffer BSched  { uvec4 sched[]; };       /* wave schedule, see fission_reduce.comp */
