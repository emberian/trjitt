#ifndef TRJITT_GPU_QUOTE_H
#define TRJITT_GPU_QUOTE_H

/* Bulk sBPF call simulation on a Vulkan 1.3 GPU, as a C17 library.

     open -> add_program (each contract a call can reach) -> prepare_template -> [compile] ->
     submit_quotes ... -> close

   A template is one call: a program, its accounts and its instruction data. A quote runs a template
   with up to 16 bytes of its input replaced and returns a 64-byte receipt. Everything runs on the
   device, CPIs into other added programs included. A call the device cannot run exactly (see
   TRJITT_GPU_NEEDS_CPU) says so in its receipt; it is never reported as a guest failure.

   No function exits, aborts or writes to stdout. Each returns TRJITT_GPU_OK or a negative error,
   with text from trjitt_gpu_quote_error(). A context belongs to one thread at a time. */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(TRJITT_GPU_QUOTE_BUILD) && defined(__GNUC__)
#define TRJITT_GPU_API __attribute__((visibility("default")))
#else
#define TRJITT_GPU_API
#endif

#define TRJITT_GPU_OK            ( 0)
#define TRJITT_GPU_ERR_ARGS      (-1)
#define TRJITT_GPU_ERR_NOMEM     (-2)
#define TRJITT_GPU_ERR_DEVICE    (-3) /* no usable Vulkan device, or a Vulkan call failed */
#define TRJITT_GPU_ERR_ELF       (-4)
#define TRJITT_GPU_ERR_COMPILER  (-5) /* shader generation or GLSL compiler failure */
#define TRJITT_GPU_ERR_CAPACITY  (-6) /* a configured capacity is too small */
#define TRJITT_GPU_ERR_STUCK     (-7) /* lanes stopped making progress */

/* Receipt status. 0 is success; 1..10 are the guest's own failures (ACO_STATUS_* in aco_jit.h). */
#define TRJITT_GPU_STATUS_OK     (  0u)
#define TRJITT_GPU_NEEDS_CPU     (244u) /* rerun this quote on a CPU engine */

typedef struct trjitt_gpu_quote trjitt_gpu_quote_t;

/* Zero-initialize; a zero field takes the default in brackets. The *_bytes capacities are clamped to
   the device's storage buffer range. */
typedef struct {
  const char *shader_dir;       /* directory holding aco_runtime.glsl and aco_cpi.glsl ["."] */
  const char *glsl_compiler;    /* ["glslangValidator"] */
  const char *pipeline_cache;   /* file the driver's pipeline cache is loaded from and saved to [none] */
  uint32_t    max_lanes;        /* quotes in flight per dispatch; larger submissions are split. Lanes that do not
                                   fit one storage buffer are spread over up to four, within lane_bytes [16384] */
  uint32_t    call_levels;      /* 1 + deepest CPI nesting, 1..5 [1] */
  uint32_t    stack_bytes;      /* per call level, up to 256 KiB [65536] */
  uint32_t    heap_bytes;       /* per call level [32768] */
  uint32_t    cow_lines;        /* 64-byte overlay lines per lane for writable accounts above 16 KiB [32] */
  uint32_t    stage_insns;      /* compiled instructions per pipeline; driver build time grows faster than linearly [2048] */
  uint32_t    max_stages;       /* pipelines over all programs, up to 60 [48] */
  uint32_t    compile_threads;  /* [4] */
  uint64_t    program_bytes;    /* device memory for programs [256 MiB] */
  uint64_t    template_bytes;   /* device memory for templates [512 MiB] */
  uint64_t    lane_bytes;       /* cap on lane state, all buffers together; lanes per dispatch shrink to fit [3.5 GiB] */
  uint8_t     clock[40];        /* Clock sysvar as sol_get_clock_sysvar writes it */
  uint8_t     rent[24];         /* Rent sysvar as sol_get_rent_sysvar writes it */
  uint32_t    no_inline_transfers; /* 1: run the callee for every CPI, even a transfer or event the CPI service can do itself [0] */
  uint32_t    round_timing;     /* 1: a device timestamp per scheduler round, for trjitt_gpu_quote_round [0] */
  const char *trace_dump;       /* file trjitt_gpu_quote_compile writes the recorded execution to, for analysis [none] */
} trjitt_gpu_quote_options_t;

typedef struct {
  uint8_t        key[32];
  uint8_t        owner[32];
  uint64_t       lamports;
  const uint8_t *data;
  uint32_t       data_len;
  uint8_t        is_signer;
  uint8_t        is_writable;
  uint8_t        executable;
} trjitt_gpu_account_t;

/* One mapped range of an already serialized input region (offsets from 0x400000000) */
typedef struct {
  uint32_t       offset;
  uint32_t       len;
  const uint8_t *data;
  uint8_t        writable;
} trjitt_gpu_region_t;

#define TRJITT_GPU_NO_PROBE 0xffffffffu

/* A later top-level instruction of the same transaction */
typedef struct {
  uint32_t                    program;
  const trjitt_gpu_account_t *accounts; /* as they are before the template's call; an account the
                                           template's call also has is taken as that call leaves it */
  uint32_t                    n_accounts;
  const uint8_t              *data;
  uint32_t                    data_len;
} trjitt_gpu_call_t;

typedef struct {
  uint32_t program;                     /* index from trjitt_gpu_quote_add_program */
  uint64_t compute_units;
  uint32_t heap_bytes;                  /* the call's heap size [32768] */
  /* Either accounts in instruction order (a repeated key becomes a duplicate marker), ... */
  const trjitt_gpu_account_t *accounts;
  uint32_t                    n_accounts;
  const uint8_t              *data;
  uint32_t                    data_len;
  /* ... or, when `regions` is set, a captured input region. Its calls cannot make CPIs. */
  const trjitt_gpu_region_t  *regions;
  uint32_t                    n_regions;
  uint32_t                    data_offset; /* r2 - 0x400000000 */
  /* Calls that follow in the same transaction, on the same units, while each returns 0. The receipt is
     then the last one's; probes and patches stay with the template's own call. A failure in a later
     call reads like a failed CPI. Needs call_levels >= 2 and `accounts`. The last call may close
     accounts of its own program; their data then probes as 0. */
  const trjitt_gpu_call_t    *then;
  uint32_t                    n_then;
} trjitt_gpu_template_t;

typedef struct {
  uint32_t tmpl;
  uint32_t patch_offset;  /* in the input region: trjitt_gpu_quote_data_offset() + k for instruction data */
  uint32_t patch_len;     /* 0..16 */
  uint8_t  patch[16];
  uint64_t compute_units; /* 0: the template's */
} trjitt_gpu_quote_req_t;

typedef struct {
  uint32_t status;
  uint32_t return_data_len;
  int64_t  units_left;
  uint64_t r0;
  uint64_t probe[4];      /* u64 at each of the template's probe offsets after the call */
  uint64_t return_data;   /* its first 8 bytes */
} trjitt_gpu_receipt_t;

typedef struct {
  double   host_ms;       /* call to return */
  double   device_ms;     /* first to last timestamp, all submissions */
  double   reset_ms;      /* of which: clearing touched memory and building the lanes */
  uint32_t dispatches;    /* splits of the submission */
  uint32_t submits;
  uint32_t rounds;        /* scheduler rounds the slowest split used */
  uint32_t layouts_built; /* new callee layouts */
  uint32_t memo_added;    /* program addresses the crypto service derived and the memo now holds */
  uint32_t lanes_per_dispatch;
  uint32_t lane_buffers;  /* storage buffers the lanes of a dispatch are spread over */
  uint32_t lane_state_bytes; /* one level */
  uint32_t n_stages;
  uint64_t stage_groups[64]; /* 32-lane groups run per stage: 0 interpreter, compiled ..., crypto, CPI */
} trjitt_gpu_stats_t;

typedef struct {
  uint32_t stages;
  uint32_t hot_insns;          /* distinct instructions the profiled quotes executed */
  uint32_t compiled_insns;     /* summed over stages (helpers can repeat) */
  uint64_t traced_insns;
  uint64_t set_switches;       /* stage changes over the profiled quotes, as predicted */
  double   profile_ms;
  double   build_ms;           /* wall time */
  double   slowest_stage_ms;   /* emit + GLSL + driver for one stage */
} trjitt_gpu_compile_info_t;

TRJITT_GPU_API int trjitt_gpu_quote_open(const trjitt_gpu_quote_options_t *opts, trjitt_gpu_quote_t **out);
TRJITT_GPU_API void trjitt_gpu_quote_close(trjitt_gpu_quote_t *q);

/* Text of the last error. With q = NULL, of the last failed open on this thread. */
TRJITT_GPU_API const char *trjitt_gpu_quote_error(const trjitt_gpu_quote_t *q);
TRJITT_GPU_API const char *trjitt_gpu_quote_device(const trjitt_gpu_quote_t *q);

TRJITT_GPU_API int trjitt_gpu_quote_add_program(trjitt_gpu_quote_t *q, const uint8_t *elf, size_t elf_len,
                                 const uint8_t program_id[32], uint32_t *out_program);

/* Start a new slot: replace the Clock and Rent sysvars (as in the options) and forget every template.
   Programs and compiled pipelines stay. */
TRJITT_GPU_API int trjitt_gpu_quote_new_slot(trjitt_gpu_quote_t *q, const uint8_t clock[40], const uint8_t rent[24]);

/* Copies everything it needs. */
TRJITT_GPU_API int trjitt_gpu_quote_prepare_template(trjitt_gpu_quote_t *q, const trjitt_gpu_template_t *t, uint32_t *out_template);

/* Input-region offset of a template's instruction data, or of an account's data */
TRJITT_GPU_API uint32_t trjitt_gpu_quote_data_offset(const trjitt_gpu_quote_t *q, uint32_t tmpl);
TRJITT_GPU_API uint32_t trjitt_gpu_quote_account_offset(const trjitt_gpu_quote_t *q, uint32_t tmpl, uint32_t account);

/* Four input-region offsets each receipt reports a u64 from; TRJITT_GPU_NO_PROBE for none. The
   bytes must be lane state: instruction data, account headers or writable account data. */
TRJITT_GPU_API int trjitt_gpu_quote_set_probes(trjitt_gpu_quote_t *q, uint32_t tmpl, const uint32_t offsets[4]);

/* Optional: run up to 32 representative quotes on the interpreter, record what they execute, and
   compile that into pipelines. Until then everything runs interpreted, with the same results.
   Calling it again replaces the compiled set; if that fails, everything is interpreted again. */
TRJITT_GPU_API int trjitt_gpu_quote_compile(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n,
                             trjitt_gpu_compile_info_t *out_info);

TRJITT_GPU_API int trjitt_gpu_quote_submit(trjitt_gpu_quote_t *q, const trjitt_gpu_quote_req_t *reqs, uint32_t n,
                            trjitt_gpu_receipt_t *out_receipts, trjitt_gpu_stats_t *out_stats);

/* With options.round_timing: device time of scheduler round `round` of the last submission and the
   32-lane groups each stage ran in it. Rounds count on through every command buffer of the
   submission, empty ones included. TRJITT_GPU_ERR_ARGS past the last round. */
TRJITT_GPU_API int trjitt_gpu_quote_round(const trjitt_gpu_quote_t *q, uint32_t round, double *out_ms, uint32_t out_groups[64]);

/* What lane 0 of a call level holds after the last submission, for sizing: the reset masks (stack: its first 64 chunks), and
   where its stack and heap are non-zero (words, bytes in 256-byte chunks, extent). Slow. */
typedef struct {
  uint64_t stack_mask;
  uint32_t heap_mask;
  uint32_t stack_words, stack_256, stack_high;
  uint32_t heap_words, heap_256, heap_low, heap_high;
} trjitt_gpu_footprint_t;
TRJITT_GPU_API int trjitt_gpu_quote_footprint(trjitt_gpu_quote_t *q, uint32_t level, trjitt_gpu_footprint_t *out);

/* After a submission that fit one dispatch: bytes [offset, offset + len) of a quote's input
   region as the call left them. Slow; for checking and debugging. */
TRJITT_GPU_API int trjitt_gpu_quote_read_input(trjitt_gpu_quote_t *q, uint32_t quote, uint32_t offset, uint32_t len, uint8_t *out);

/* Verify that the next batch would start from zeroed stacks and heaps: runs the reset of the lanes
   last used and counts lanes with a non-zero stack or heap word (0 expected). For tests.
   out_touched_bytes (optional): what the reset had to clear per lane, averaged over the first 32. */
TRJITT_GPU_API int trjitt_gpu_quote_check_reset(trjitt_gpu_quote_t *q, uint32_t *out_dirty_lanes, uint32_t *out_touched_bytes);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_GPU_QUOTE_H */
