#ifndef TRJITT_GPU_ACO_JIT_H
#define TRJITT_GPU_ACO_JIT_H

/* Self-contained C17 two-tier sBPF (v0..v3) -> GLSL 460 / SPIR-V emitter for Mesa RADV ACO.
   No Rust, Lean or Python at call time; usable from a standalone batch runner or from a
   validator co-processor's background compile thread.

   Shaders it emits (all include aco_runtime.glsl and share one pipeline layout):
     - Tier-0: a pre-decoded Wave32 interpreter. Program-independent, so a newly deployed
       contract runs at once.
     - Tier-1: the profiled (or statically reachable) hot CFG as superblocks, emitted per
       function in Tarjan-SCC / reverse-post-order so diverged lanes reconverge:
         * r0..r10 as SSA values in VGPRs, one compute-unit debit per superblock with exact
           refunds on every mid-superblock exit;
         * r10-relative stack slots as direct lane words, constant rodata loads folded;
         * every other access through a per-superblock window resolved once per base pointer;
         * memory and sysvar syscalls inline.
       With inline_cold_interp = 0 it is slim: code outside the hot set parks the lane at
       ACO_STATUS_YIELD_COLD for a chained Tier-0 dispatch. With 1 (what NULL options
       select, since it needs no chain) the interpreter is compiled in.
     - The crypto service: SHA-256 and program-address derivation for lanes parked at
       ACO_STATUS_YIELD_CRYPTO, so no execution tier carries that code.
     - The quote I/O kernel: builds lanes from shared templates and writes compact receipts.
   CPIs and unknown syscalls yield an aco_continuation_t the caller resumes. */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ACO_JIT_SUCCESS            ( 0)
#define ACO_JIT_ERR_ARGS           (-1)
#define ACO_JIT_ERR_ELF            (-2)
#define ACO_JIT_ERR_NOMEM          (-3)
#define ACO_JIT_ERR_CFG            (-4)
#define ACO_JIT_ERR_COMPILER       (-5)

/* Execution & Continuation Yield Status Codes (stored in aco_continuation_t.status) */
#define ACO_STATUS_OK              (  0u)
#define ACO_STATUS_OUT_OF_CU       (  1u)
#define ACO_STATUS_DIV_ZERO        (  2u)
#define ACO_STATUS_ACCESS_VIOL     (  3u)
#define ACO_STATUS_CALL_DEPTH      (  4u)
#define ACO_STATUS_INVALID_INSN    (  5u)
#define ACO_STATUS_PC_OOB          (  6u)
#define ACO_STATUS_ABORT           (  7u)
#define ACO_STATUS_ACCOUNT_VERIFY  (  8u)
#define ACO_STATUS_CPI_ERR         (  9u)
#define ACO_STATUS_PROG_ERR        ( 10u)
#define ACO_STATUS_RUNNING         (255u)

/* Continuation yield codes. A dispatch with ACO_DISPATCH_FLAG_RESUME runs exactly the lanes
   parked at ACO_STATUS_YIELD_COLD: runnable at `pc` by any tier that can execute it. The
   other three wait on a service, which applies the syscall's effects and then moves the
   lane to ACO_STATUS_YIELD_COLD (or to a final error status):
     YIELD_SYSCALL  host syscall handler      YIELD_CPI     CPI bridge
     YIELD_CRYPTO   crypto service pipeline (aco_jit_emit_crypto_service_glsl) */
#define ACO_STATUS_YIELD_SYSCALL   (240u)
#define ACO_STATUS_YIELD_CPI       (241u)
#define ACO_STATUS_YIELD_COLD      (242u)
#define ACO_STATUS_YIELD_CRYPTO    (243u)
/* Final for the device, and no claim about the guest: a device capacity (lane stack, frames, heap,
   overlay pool), account growth or an unimplemented syscall stopped the call. Rerun it on a CPU. */
#define ACO_STATUS_NEEDS_CPU       (244u)
#define ACO_STATUS_WAIT_CHILD      (245u) /* CPI caller whose callee lane is running */

/* Dispatch flags in aco_push_config_t.flags */
#define ACO_DISPATCH_FLAG_RESUME         (1u << 0)
#define ACO_DISPATCH_FLAG_YIELD_ON_COLD  (1u << 1)
#define ACO_DISPATCH_FLAG_YIELD_EXT_SYS  (1u << 2)
#define ACO_DISPATCH_FLAG_YIELD_ON_CPI   (1u << 3)
/* Phases of the quote I/O kernel (aco_jit_emit_quote_io_glsl); execution tiers ignore them */
#define ACO_DISPATCH_FLAG_QUOTE_INIT     (1u << 4)
#define ACO_DISPATCH_FLAG_QUOTE_RECEIPT  (1u << 5)
/* Workgroup k runs the 32-lane group named by LaneArena word lane_base + k (scheduler lists) */
#define ACO_DISPATCH_FLAG_LISTED         (1u << 6)
/* Tier-0 parks a lane that reaches a slot whose decoded tag names a Tier-1 stage */
#define ACO_DISPATCH_FLAG_REENTER        (1u << 7)

/* Bits 8..15: the scheduler round (1..255, in turn) a stage runs in. It leaves alone every lane that was
   written in the same round: the stages of a round are not ordered. */
#define ACO_DISPATCH_ROUND_SHIFT         8

/* Segment flags in aco_segment_desc_t.flags_priv_off */
#define ACO_SEG_FLAG_WRITABLE      (0x80000000u)
#define ACO_SEG_FLAG_COW_SLAB      (0x40000000u)
#define ACO_SEG_FLAG_LANE_PRIV     (0x20000000u)
#define ACO_SEG_FLAG_ELSEWHERE     (0x10000000u) /* leaving this segment, or storing to it read-only, is ACO_STATUS_NEEDS_CPU */
#define ACO_SEG_PRIV_WORD_MASK     (0x0fffffffu)

/* Raw 8-byte sBPF instruction slot */
typedef struct {
  uint8_t  op;
  uint8_t  regs; /* low nibble = dst, high nibble = src */
  int16_t  off;
  int32_t  imm;
} aco_sbpf_slot_t;

_Static_assert(sizeof(aco_sbpf_slot_t) == 8, "8-byte sBPF slot");

/* Pre-decoded 16-byte GPU instruction record (std430 uvec4) for Tier-0 & cold fallback */
typedef struct {
  uint32_t tag;          /* bits 0..7: op (or 0x85 w/ bit8=1 for syscall), 8..15: regs, 16..31: stage number
                            of the Tier-1 pipeline that can be entered at this slot (0: none) */
  uint32_t displacement; /* bits 0..15: signed off */
  uint32_t imm;          /* 32-bit immediate (low word for LDDW) */
  uint32_t target;       /* jump/call target PC, syscall ID, or high word for LDDW */
} aco_gpu_insn_t;

_Static_assert(sizeof(aco_gpu_insn_t) == 16, "16-byte std430 uvec4 GpuInsn");

/* Canonical internal syscall IDs decoded into aco_gpu_insn_t.target when (tag & 0x1ff) == 0x185 */
enum {
  ACO_SYS_NONE                     =  0u,
  ACO_SYS_INVOKE_SIGNED_C          =  1u,
  ACO_SYS_MEMCPY                   =  2u,
  ACO_SYS_MEMMOVE                  =  3u,
  ACO_SYS_MEMSET                   =  4u,
  ACO_SYS_MEMCMP                   =  5u,
  ACO_SYS_LOG                      =  6u,
  ACO_SYS_LOG_64                   =  7u,
  ACO_SYS_LOG_PUBKEY               =  8u,
  ACO_SYS_LOG_COMPUTE_UNITS        =  9u,
  ACO_SYS_SHA256                   = 10u,
  ACO_SYS_TRY_FIND_PROGRAM_ADDRESS = 11u,
  ACO_SYS_GET_CLOCK_SYSVAR         = 12u,
  ACO_SYS_GET_RENT_SYSVAR          = 13u,
  ACO_SYS_ABORT                    = 14u,
  ACO_SYS_PANIC                    = 15u,
  ACO_SYS_GET_STACK_HEIGHT         = 16u,
  ACO_SYS_ALLOC_FREE               = 17u,
  ACO_SYS_CREATE_PROGRAM_ADDRESS   = 18u,
  ACO_SYS_LOG_DATA                 = 19u,
  ACO_SYS_SET_RETURN_DATA          = 20u,
  ACO_SYS_INVOKE_SIGNED_RUST       = 21u,
  ACO_SYS_GET_SYSVAR               = 22u,
  ACO_SYS_GET_RETURN_DATA          = 23u,
  ACO_SYS_UNKNOWN                  = 255u
};

/* Per-lane header: 40 x uint32 continuation & receipt record (stored transposed in lane words 0..39) */
typedef struct {
  uint32_t pattern_vec_off; /* word  0: uvec4 offset in SharedArena of PatternHeader */
  uint32_t status;          /* word  1: bits 0..7 ACO_STATUS_*, 8..15 at YIELD_COLD the stage to run next (0: Tier-0),
                                        16..23 the scheduler round that wrote it (0: none) */
  int64_t  cu;              /* words 2..3: remaining compute units (input budget / output remaining) */
  uint64_t r[11];           /* words 4..25: sBPF registers r0..r10 (preserved across yield/resume) */
  uint32_t pc;              /* word 26: resume slot index on yield */
  uint32_t call_state;      /* word 27: bits 0..15 = depth, bits 16..23 = prog_id, bits 24..31 = cpi_level */
  uint32_t yield_info;      /* word 28: syscall hash / CPI target / cold PC on yield */
  uint32_t heap_top;        /* word 29: current bump-allocator cursor */
  uint32_t cow_count;       /* word 30: dirty 64B COW slab cache lines allocated */
  uint32_t vm_calls;        /* word 31: number of VM entries executed */
  uint32_t acct_touch;      /* word 32 (high half: word 37): accounts whose header the lane may have written since it was verified */
  uint32_t heap_touch;      /* word 33: the same for the lane heap */
  uint32_t reserved;        /* word 34 */
  uint32_t trace_len;       /* word 35: slots recorded by a profiling Tier-0 */
  uint32_t parent;          /* word 36: 1 + index of the lane whose CPI this lane runs (0: a root call) */
  uint32_t acct_touch_hi;   /* word 37 */
  uint32_t next;            /* word 38: a root lane's next top-level call (pattern), 0 after the last */
  uint32_t chained;         /* word 39: waiting for that call, not for a CPI */
  uint32_t stack_touch[16]; /* words 40..55: chunks of the lane stack written since they were last zero */
} aco_continuation_t;

#define ACO_LANE_HDR_WORDS 56u
_Static_assert(sizeof(aco_continuation_t) == ACO_LANE_HDR_WORDS * 4u, "lane header");

/* Pattern header: ACO_PATTERN_VECS uvec4 in the SharedArena.
     0: prog index | 64-byte chunk count << 16, segment count, instruction data offset (u64)
     1: segment table (uvec4 index), chunk directory (word index), compute budget (i64)
     2: initial ZONE_PRIV image (word index), its words, next top-level call (pattern) or 0, guest heap bytes
     3: account table (word index), accounts, callee layout list (word index), its capacity
     4: root pattern: 4 probe byte offsets in ZONE_PRIV (0xffffffff: none)
        callee layout: word runs (word index), run count, instruction data word in ZONE_PRIV,
        signature (word index)
     5: callee layout: in-place token transfer (uvec4 index of its description, see aco_cpi.glsl) or 0 */
#define ACO_PATTERN_VECS 6u

/* Push constants structure (32 bytes) matching PushCfg in aco_runtime.glsl */
typedef struct {
  uint32_t lane_count;
  uint32_t lane_base;
  uint32_t stack_words;
  uint32_t priv_words;
  uint32_t heap_words;
  uint32_t frame_words;
  uint32_t cow_lines;
  uint32_t flags_and_prog; /* bits 0..15: ACO_DISPATCH_FLAG_*, bits 16..31: default prog_id */
} aco_push_config_t;

_Static_assert(sizeof(aco_push_config_t) == 32, "32-byte push constants");

/* Quote records. A quote runs one call against a template (a pattern in the SharedArena, uploaded
   once) with up to 16 bytes patched into its lane-private input. The host uploads one 32-byte
   aco_quote_arg_t per lane and reads back one 64-byte aco_quote_result_t; the quote I/O kernel
   builds the lanes from the template and writes the receipts. Both arrays sit in the LaneArena:
   arguments at word lane_base, receipts right after the lane_count arguments. */
typedef struct {
  uint8_t  patch[16];
  uint32_t template_vec;   /* SharedArena uvec4 offset of the template's pattern header */
  uint32_t patch_info;     /* bits 0..23: byte offset in ZONE_PRIV, bits 24..30: patch length (0..16), bit 31: it lies in the instruction data */
  int64_t  initial_cu;     /* compute budget; -1 takes the template's */
} aco_quote_arg_t;

_Static_assert(sizeof(aco_quote_arg_t) == 32, "32-byte quote argument");

typedef struct {
  uint32_t status;         /* final ACO_STATUS_* */
  uint32_t ret_data_len;   /* published return_data length (bytes) */
  int64_t  cu_left;
  uint64_t r0;
  uint64_t probe[4];       /* 8 bytes LE at each of the template's probe offsets after the call */
  uint64_t ret_data;       /* first 8 bytes of return_data */
} aco_quote_result_t;

_Static_assert(sizeof(aco_quote_result_t) == 64, "64-byte quote receipt");

/* Virtual memory segment descriptor (16 bytes = uvec4 in SharedArena) */
typedef struct {
  uint32_t v_off;          /* Offset above 0x400000000 */
  uint32_t byte_len;       /* Mapped byte length */
  uint32_t shared_word_off;/* Word offset in SharedArena for read-only / COW base words */
  uint32_t flags_priv_off; /* ACO_SEG_FLAG_* | (priv_word_off & ACO_SEG_PRIV_WORD_MASK) */
} aco_segment_desc_t;

_Static_assert(sizeof(aco_segment_desc_t) == 16, "16-byte uvec4 Segment");

/* Owned relocated ELF image produced by aco_jit_load_elf */
typedef struct {
  aco_sbpf_slot_t *text;       /* Relocated 8-byte slots (points inside ro_data for v0..v2, separate for v3) */
  aco_gpu_insn_t  *decoded;    /* Pre-decoded 16-byte uvec4 instructions [slot_count] */
  uint8_t         *ro_data;    /* Read-only image bytes [ro_len] */
  uint32_t         slot_count;
  uint32_t         entry_pc;
  uint32_t         sbpf_version;
  uint32_t         text_vaddr;
  uint32_t         ro_len;
  uint8_t          owns_text;
  uint8_t          has_pda_imports;
  uint8_t          has_cpi_imports;
  uint8_t          r10_mutated;
  uint8_t          program_id[32];
} aco_program_image_t;

/* Zero-copy input view accepted by aco_jit_emit_glsl.
   Callers (e.g. fd_vm_gpu.c) may construct this directly from their existing
   relocated sBPF text + rodata without re-parsing the ELF. */
typedef struct {
  const aco_sbpf_slot_t *text;
  uint32_t               slot_count;
  uint32_t               entry_pc;
  uint32_t               sbpf_version;
  uint32_t               text_vaddr;
  const uint8_t         *ro_data;
  uint32_t               ro_len;
  uint8_t                program_id[32];

  /* Optional profile guidance (NULL => static reachability from entry_pc):
     hot_pc_bitmap[pc] != 0 marks slot `pc` as hot.
     pc_hit_counts[pc] (optional): dynamic execution count per slot; when
     non-NULL and hot PCs exceed opts->max_static_insns, the transpiler
     selects the highest-frequency hot loops & functions up to budget!
     callx_pairs[2*k] = callx_site_pc, callx_pairs[2*k+1] = target_entry_pc. */
  const uint8_t         *hot_pc_bitmap;
  const uint32_t        *pc_hit_counts;
  const uint32_t        *callx_pairs;
  uint32_t               callx_pair_count;

  /* Optional: addr_phase_mask[pc] has bit (address & 3) set for every address a load or store
     at slot `pc` was seen to use. The emitter assumes pointers are word-aligned unless this says
     otherwise for an access, and then resolves that access's window at any byte position. */
  const uint8_t         *addr_phase_mask;

  /* Optional: exact_mem[pc] != 0 marks a load or store that windows were seen to miss (a store to
     data in overlay lines, for one). It gets the exact resolver, inside the shader. */
  const uint8_t         *exact_mem;
  /* Optional: bit r of regions[pc] is set when the load or store was seen to go to region r (ACO_REGION_*) */
  const uint8_t         *regions;
  /* Optional: extra slots to begin a superblock at, because another stage jumps to them */
  const uint8_t         *leaders;
} aco_program_view_t;

/* Hot-CFG seed profile accumulator */
typedef struct {
  uint32_t  slot_count;
  uint8_t  *hot_pc_bitmap;
  uint32_t *pc_hit_counts;
  uint8_t  *addr_phase_mask;  /* per slot: bit (address & 3) for each load/store address seen */
  uint8_t  *exact_mem;        /* per slot: windows cannot serve this load or store */
  uint8_t  *regions;          /* per slot: 1 << ACO_REGION_* of each address seen */
  uint32_t *callx_pairs;      /* (site_pc, target_pc) pairs */
  uint32_t  callx_pair_count;
  uint32_t  callx_pair_cap;
} aco_profile_t;

typedef enum {
  ACO_EMIT_TIER0_INTERP  = 0, /* Pure Tier-0 pre-decoded Wave32 GPU interpreter */
  ACO_EMIT_TIER1_ACO_HOT = 1  /* 2-Tier Mesa-ACO Hot-CFG + in-shader Tier-0 cold fallback */
} aco_emit_mode_t;

typedef struct {
  aco_emit_mode_t mode;
  uint32_t        max_static_insns;  /* Max hot instructions in static-reachability mode (0 => 16384) */
  uint32_t        max_sb_insns;      /* Max instructions coalesced per superblock (0 => 64) */
  int             inline_cold_interp;/* Tier-1 only. 0: slim, cold code parks the lane at ACO_STATUS_YIELD_COLD; 1: interpreter compiled in */
  int             force_pda_support; /* 1: compile SHA-256 + the on-curve test into this shader instead of yielding to the crypto service */
  int             enable_cow_slabs;  /* 1: the patterns map shared-backed segments (COW slabs, large read-only accounts) */
  uint32_t        prog_table_index;  /* Default ProgArena slot index for single-program pipelines */
  uint32_t        zones[4];          /* with `stage`: stack, heap and frame words and overlay lines of a lane, compiled in; 0: push constants */
  uint32_t        ro_word;           /* with `stage`: ProgArena word of this program's read-only image, compiled in like its index */
  uint32_t        stage;             /* Tier-1 only. 1..254: this shader is one of several over a program. It takes
                                        prog->hot_pc_bitmap exactly as given and can be entered at every superblock;
                                        call records it pushes name it, so a return under another stage parks. */
  uint8_t        *out_entries;       /* optional [slot_count]: set to 1 at every slot the shader can be entered at */
  int             trace_pcs;         /* Tier-0 only: record every executed slot (see aco_jit_emit_glsl) */
  int             enable_pda_memo;   /* 1: the SharedArena holds a program-address memo (ACO_MEMO_* below) and the
                                        dispatch chain has a CPI service that reads it */
} aco_emit_opts_t;

typedef struct {
  uint32_t total_slots;
  uint32_t hot_functions;
  uint32_t hot_superblocks;
  uint32_t hot_sccs;
  uint32_t hot_loop_sccs;
  uint32_t hot_insns;
  uint32_t fast_stack_ops;
  uint32_t inline_syscalls;
  int      has_pda;
  int      has_cpi;
  double   transpile_ms;
  uint32_t alias_stack_ops;
  uint32_t folded_rodata_loads;
  uint32_t coalesced_mem_ops;
} aco_emit_stats_t;

/* Murmur3-32 Solana syscall / symbol hash */
uint32_t
aco_jit_murmur3_32( const void * data,
                    size_t       len );

uint32_t
aco_jit_syscall_id( uint32_t murmur_hash );

/* Parse, relocate (R_BPF_64_64, R_BPF_64_RELATIVE, R_BPF_64_32), and pre-decode
   an unmodified sBPF v0..v3 ELF (.so). */
int
aco_jit_load_elf( const uint8_t       * elf_bytes,
                  size_t                elf_len,
                  const uint8_t         program_id[32],
                  aco_program_image_t * out_image );

/* Pre-decode raw relocated sBPF slots into aco_gpu_insn_t[slot_count]
   (for callers that already relocated the ELF outside aco_jit_load_elf). */
int
aco_jit_predecode_slots( const aco_sbpf_slot_t * text,
                         uint32_t                slot_count,
                         uint32_t                entry_pc,
                         uint32_t                sbpf_version,
                         aco_gpu_insn_t        * out_decoded );

void
aco_jit_free_image( aco_program_image_t * image );

void
aco_program_view_from_image( const aco_program_image_t * image,
                             const aco_profile_t       * optional_profile,
                             aco_program_view_t        * out_view );

/* Lightweight host seed profiler (< 0.2 ms/run) for populating hot_pc_bitmap */
int
aco_jit_profile_init( aco_profile_t * prof,
                      uint32_t        slot_count );

void
aco_jit_profile_record_callx( aco_profile_t * prof,
                              uint32_t        site_pc,
                              uint32_t        target_pc );

void
aco_jit_profile_free( aco_profile_t * prof );

/* Core C17 Transpiler: lowers hot CFG into Function-Scoped Superblocks +
   Tarjan-SCC Topological SIMT-reconvergent GLSL 460 source.
   Caller owns *out_glsl (free with free()). Thread-safe. */
int
aco_jit_emit_glsl( const aco_program_view_t * prog,
                   const aco_emit_opts_t    * opts,
                   char                    ** out_glsl,
                   size_t                   * out_glsl_len,
                   aco_emit_stats_t         * out_stats );

/* A Tier-0 emitted with trace_pcs appends one word per executed instruction to ACO_TRACE_CAP words
   per lane that follow the lane blocks (lane i at lane_count * stride + i * ACO_TRACE_CAP): slot in bits 0..19, program index in 20..23, and for a load or
   store bit (address & 3) of 24..27. */
#define ACO_TRACE_CAP          262144u
#define ACO_TRACE_PC(w)        ((w) & 0xfffffu)
#define ACO_TRACE_PROG(w)      (((w) >> 20) & 15u)
#define ACO_TRACE_PHASE(w)     (((w) >> 24) & 15u)
#define ACO_TRACE_EXACT(w)     (((w) >> 28) & 1u)
#define ACO_TRACE_REGION(w)    ((w) >> 29) /* 0 none, or: */
enum { ACO_REGION_RODATA = 1, ACO_REGION_STACK, ACO_REGION_HEAP, ACO_REGION_INPUT_LANE, ACO_REGION_INPUT_SHARED };

/* One run of consecutive slots a lane executed in one program */
typedef struct {
  const uint32_t *words;       /* trace words as above */
  uint32_t        len;
} aco_trace_span_t;

/* Split the slots the spans execute into at most max_parts sets of at most max_insns instructions,
   following execution order so that a lane changes set as rarely as possible; code several sets
   need (helpers) is put in each. out_bitmaps[p] is [slot_count] bytes, owned by the caller.
   out_part[slot] is 1 + the set in which execution runs on longest from that slot, 0 when no set
   holds it. Returns the number of sets, or a negative ACO_JIT_ERR_*. */
int
aco_jit_partition_spans( uint32_t                 slot_count,
                         const aco_trace_span_t * spans,
                         uint32_t                 n_spans,
                         uint32_t                 max_insns,
                         uint32_t                 max_parts,
                         uint8_t               ** out_bitmaps,
                         uint8_t                * out_part,
                         uint64_t               * out_switches );

/* The scheduler: one dispatch over all lanes that sorts 32-lane groups by the stage their lanes
   wait for. Control block at LaneArena word lane_base:
     word 0        groups listed (all stages); zeroed by the caller
     word 1        word offset L of the group lists: stage s has G = lane_count / 32 words at L + s G,
                   and callee layout requests (see aco_cpi.glsl) follow the last list
     word 2        workgroups done, zeroed by the caller; word 3: 0 in the first round of a command buffer
     word 4 + 4 s  VkDispatchIndirectCommand of stage s, set to (0, 1, 1) by the caller; word 7 is the
                   scheduler's own, and read from the block of the round before, 4 + 4 S words back
   Stage 0 is Tier-0, 1..S-3 the Tier-1 pipelines, S-2 the crypto service, S-1 the CPI service.
   flags_and_prog bits 16..31 = S. A group can be on several lists; its lanes are not. */
#define ACO_MAX_STAGES 64u
#define ACO_CTRL_REQUEST_WORDS (1u + 8u * 68u)

/* Program-address memo (aco_runtime.glsl, ACO_PDA_MEMO). SharedArena words 0 and 1 hold the word
   offset of the slot table and its mask; a slot is the word offset of an entry (hash, key, 8 address
   words, bump) or 0. The crypto service posts each derivation it completes behind the callee layout
   requests: ACO_MEMO_QUEUE_SLOTS claim words (the key's hash, 0 when free), then as many records of
   ACO_MEMO_RECORD_WORDS (key, address, bump). The key is a header word (kind | seeds << 8 |
   key words << 16), 16 seed-length bytes, the program id and the seeds, each padded to 8 bytes. */
#define ACO_MEMO_QUEUE_SLOTS   64u
#define ACO_MEMO_RECORD_WORDS  152u
#define ACO_MEMO_QUEUE_WORDS   (ACO_MEMO_QUEUE_SLOTS * (1u + ACO_MEMO_RECORD_WORDS))
#define ACO_MEMO_PROBES        8u

/* What in-place token transfers cost, posted by the CPI service behind the program addresses:
   ACO_COST_SLOTS claim words (1 + (callee layout << 1 | class), 0 when free), then per slot the
   largest value of 1 + units and of ~units. 0xffffffff in the first says that the transfer changed
   something the description does not account for. */
#define ACO_COST_SLOTS         64u
#define ACO_COST_WORDS         (3u * ACO_COST_SLOTS)
/* Everything the services post behind the group lists */
#define ACO_POST_WORDS         (ACO_CTRL_REQUEST_WORDS + ACO_MEMO_QUEUE_WORDS + ACO_COST_WORDS)
/* Service shader flags (the `flags` argument of the two service emitters) */
#define ACO_SERVICE_COW        1
#define ACO_SERVICE_PDA_MEMO   2
int
aco_jit_emit_scheduler_glsl( char  ** out_glsl,
                             size_t * out_glsl_len );

/* The CPI service (aco_cpi.glsl). flags_and_prog bits 16..31 = lanes per call level / 32. */
int
aco_jit_emit_cpi_service_glsl( int      flags,
                               char  ** out_glsl,
                               size_t * out_glsl_len );

/* Emit the shared crypto service shader: one lane per Wave32 thread, same dispatch shape as
   the execution tiers. It picks up lanes parked at ACO_STATUS_YIELD_CRYPTO, runs the yielded
   sol_sha256 / sol_create_program_address / sol_try_find_program_address with exact CU
   accounting, and parks each lane at ACO_STATUS_YIELD_COLD (or its final error status).
   Program-independent: one pipeline serves every contract. Caller owns *out_glsl (free()). */
int
aco_jit_emit_crypto_service_glsl( int      flags,
                                  char  ** out_glsl,
                                  size_t * out_glsl_len );

/* Emit the quote I/O kernel, a program-independent shader dispatched twice around the execution
   rounds of a quote batch. flags_and_prog bits 16..31 = lanes per call level / 32.
     ACO_DISPATCH_FLAG_QUOTE_INIT     zeroes the stack and heap chunks each lane's last call wrote,
                                      copies the template's ZONE_PRIV image, applies the patch and
                                      parks the lane at its entry; also idles the callee lanes;
     ACO_DISPATCH_FLAG_QUOTE_RECEIPT  writes the lane's aco_quote_result_t.
   The arena must have been zeroed once since its lane layout last changed.
   Caller owns *out_glsl (free()). */
int
aco_jit_emit_quote_io_glsl( char  ** out_glsl,
                            size_t * out_glsl_len );

/* Thread-safe GLSL -> SPIR-V compiler helper (invokes glslangValidator or glslc
   against memory-backed /dev/shm temporary files on Linux so background tiering
   threads incur zero disk I/O). Caller owns *out_spv_words (free with free()). */
int
aco_jit_compile_spirv( const char  * glsl_source,
                       size_t        glsl_len,
                       const char  * include_dir,
                       const char  * compiler_bin,
                       uint32_t   ** out_spv_words,
                       size_t      * out_spv_bytes,
                       double      * out_compile_ms );

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_GPU_ACO_JIT_H */
