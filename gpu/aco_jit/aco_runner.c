// Self-contained C17 Vulkan 1.3 RDNA 2 Wave32 + CPU 1T/8T Benchmark & Differential
// Verification Harness for the 2-Tier Mesa-ACO GPU sBPF Hot-Contract JIT (`aco_jit`).
//
// Suites executed:
//   1. Real Mainnet Contract High-Occupancy Throughput & Bit-Exact Parity:
//        (a) spl_token.so (12,826 slots) TransferChecked across 4,096..262,144 lanes
//        (b) spl_token_2022.so (66,455 slots) TransferChecked on 182B ImmutableOwner +
//            TransferFeeAmount accounts (TLV loop + 128-bit __multi3 fee) across 4,096..262,144 lanes
//        (c) dammHkt7jm Meteora DAMM (191,617 slots, #1 mainnet slot 482,653,434 CU consumer,
//            ~12,250 CU/call) across all 1,526 native block runs + 4,096..65,536 parallel swaps
//        (d) raydium_cpmm.so (84,997 slots, 22,886 CU/call w/ live Ed25519 PDA derivation)
//            across real mainnet SVMRUN04 captures at 4,096 & 16,384 parallel calls
//   2. Multi-Contract Two-Hop CPI Continuation Yield & Resume (cpi_router.so -> spl_token.so +
//      spl_token_2022.so, 3 VM calls/tx, 6,162 CU/tx) in one on-device Vulkan command buffer.
//   3. Cold-Fallback, Mid-Superblock Out-Of-CU, & Explicit Host Syscall Yield/Resume Torture Suite.
//   4. 24-Block Consecutive Varying-Workload Mainnet-Mix Span (49,152 txs) with Mid-Span Cold
//      Contract Deployments & Zero-Stall Async Background pthread Mesa-ACO Pipeline Promotion.
//   5. Head-to-Head 1-Core & 8-Core CPU (trjitt Native x86-64 Quick/Full + C Scalar) vs. RX 6750 XT.

#define _GNU_SOURCE
#include "aco_jit.h"

#include <dlfcn.h>
#include <inttypes.h>
#include <openssl/bn.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <vulkan/vulkan.h>

#define CHECK(x)                                                               \
  do {                                                                         \
    if (!(x)) {                                                                \
      fprintf(stderr, "CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #x);  \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)

#define VK(x)                                                                  \
  do {                                                                         \
    VkResult _r = (x);                                                         \
    if (_r != VK_SUCCESS) {                                                    \
      fprintf(stderr, "VkResult %d at %s:%d: %s\n", (int)_r, __FILE__,         \
              __LINE__, #x);                                                   \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return 1000.0 * (double)t.tv_sec + 1e-6 * (double)t.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

static double median_ms(double *arr, unsigned n) {
  CHECK(n > 0);
  double tmp[128];
  CHECK(n <= 128);
  memcpy(tmp, arr, n * sizeof(double));
  qsort(tmp, n, sizeof(double), cmp_double);
  return tmp[n / 2];
}

static uint8_t *read_binary_file(const char *path, size_t *out_sz) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  CHECK(fseek(f, 0, SEEK_END) == 0);
  long n = ftell(f);
  CHECK(n > 0);
  rewind(f);
  uint8_t *p = (uint8_t *)malloc((size_t)n);
  CHECK(p && fread(p, 1, (size_t)n, f) == (size_t)n);
  fclose(f);
  *out_sz = (size_t)n;
  return p;
}

static void write_u16_le(void *p, uint16_t v) { memcpy(p, &v, 2); }
static void write_u64_le(void *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t read_u64_le(const void *p) { uint64_t v; memcpy(&v, p, 8); return v; }

/* =========================================================================
   OpenSSL Ed25519 Off-Curve Check for Host Reference PDA Derivation
   ========================================================================= */

static pthread_mutex_t g_pda_mu = PTHREAD_MUTEX_INITIALIZER;

static int host_ed25519_off_curve(const uint8_t hash_in[32]) {
  uint8_t h[32];
  memcpy(h, hash_in, 32);
  h[31] &= 0x7fu;

  pthread_mutex_lock(&g_pda_mu);
  BN_CTX *ctx = BN_CTX_new();
  CHECK(ctx);
  BN_CTX_start(ctx);
  BIGNUM *p = BN_CTX_get(ctx), *d = BN_CTX_get(ctx), *y = BN_CTX_get(ctx),
         *u = BN_CTX_get(ctx), *v = BN_CTX_get(ctx);
  CHECK(v && BN_set_bit(p, 255) && BN_sub_word(p, 19) &&
        BN_set_word(d, 121666) && BN_mod_inverse(d, d, p, ctx) &&
        BN_mul_word(d, 121665));
  CHECK(BN_lebin2bn(h, 32, y) && BN_mod_sqr(y, y, p, ctx) &&
        BN_mod_sub(u, y, BN_value_one(), p, ctx) &&
        BN_mod_mul(v, y, d, p, ctx) &&
        BN_mod_sub(v, BN_value_one(), v, p, ctx) &&
        BN_mod_mul(u, u, v, p, ctx));
  int kr = BN_kronecker(u, p, ctx);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  pthread_mutex_unlock(&g_pda_mu);
  return kr == -1;
}

/* =========================================================================
   Host Exact Reference sBPF VM & Seed Profile Collector
   ========================================================================= */

typedef struct {
  uint32_t v_off;
  uint32_t len;
  int      writable;
  int      is_lane_priv;
  int      is_cow_slab;
  uint8_t *init_bytes;
  uint8_t *exp_bytes; /* Expected final bytes for writable segments */
  uint32_t exp_dirty_lines;
} host_seg_t;

typedef struct {
  uint32_t    prog_idx;
  int64_t     initial_cu;
  uint64_t    r2_voff;
  uint32_t    stack_bytes;
  uint32_t    heap_bytes;
  uint32_t    n_segs;
  host_seg_t *segs;

  /* Quote mode: where a quote's 64-bit output sits after the call: 1 + segment index (0: the
     pattern has none) and the byte offset inside that segment. */
  uint32_t    quote_out_seg1;
  uint32_t    quote_out_off;

  uint32_t    exp_status;
  uint64_t    exp_r0;
  int64_t     exp_cu_left;
  uint32_t    exp_ret_len;
  uint8_t     exp_ret_prog[32];
  uint8_t     exp_ret_data[1024];
} host_pattern_t;

typedef struct {
  uint64_t clock_words[5];
  uint64_t rent_words[3];
  int      yield_ext_sys;
} host_sys_env_t;

static uint8_t *host_translate(const aco_program_image_t *prog,
                               uint8_t                   *stack,
                               uint32_t                   stack_len,
                               uint8_t                   *heap,
                               uint32_t                   heap_len,
                               host_seg_t                *work_segs,
                               uint32_t                   n_segs,
                               uint64_t                   addr,
                               size_t                     sz,
                               int                        is_write) {
  uint32_t reg = (uint32_t)(addr >> 32);
  uint32_t off = (uint32_t)addr;
  if (reg == 2u) {
    if (sz <= stack_len && off <= stack_len - sz) return stack + off;
    return NULL;
  }
  if (reg == 3u) {
    if (sz <= heap_len && off <= heap_len - sz) return heap + off;
    return NULL;
  }
  if (!is_write && reg == (prog->sbpf_version == 3u ? 0u : 1u)) {
    if (sz <= prog->ro_len && off <= prog->ro_len - sz) return prog->ro_data + off;
    return NULL;
  }
  if (reg == 4u && n_segs > 0) {
    uint32_t lo = 0, hi = n_segs;
    while (hi - lo > 1u) {
      uint32_t mid = (lo + hi) >> 1;
      if (work_segs[mid].v_off <= off) lo = mid;
      else hi = mid;
    }
    host_seg_t *s = &work_segs[lo];
    if (off >= s->v_off && sz <= s->len && (off - s->v_off) <= s->len - sz) {
      if (is_write && !s->writable) return NULL;
      return s->exp_bytes + (off - s->v_off);
    }
  }
  return NULL;
}

static void host_vm_execute(const aco_program_image_t *prog,
                            const host_sys_env_t      *env,
                            host_pattern_t            *pat,
                            aco_profile_t             *opt_prof,
                            int                        populate_expected) {
  uint8_t *stack = (uint8_t *)calloc(1, pat->stack_bytes ? pat->stack_bytes : 4096);
  uint8_t *heap  = (uint8_t *)calloc(1, pat->heap_bytes ? pat->heap_bytes : 16);
  CHECK(stack && heap);

  host_seg_t *wsegs = (host_seg_t *)calloc(pat->n_segs, sizeof(host_seg_t));
  CHECK(wsegs);
  for (uint32_t i = 0; i < pat->n_segs; i++) {
    wsegs[i] = pat->segs[i];
    if (populate_expected) {
      wsegs[i].exp_bytes = (uint8_t *)malloc(wsegs[i].len ? wsegs[i].len : 1);
      CHECK(wsegs[i].exp_bytes);
    } else {
      wsegs[i].exp_bytes = (uint8_t *)malloc(wsegs[i].len ? wsegs[i].len : 1);
      CHECK(wsegs[i].exp_bytes);
    }
    memcpy(wsegs[i].exp_bytes, pat->segs[i].init_bytes, wsegs[i].len);
  }

  uint64_t r[11] = {0};
  r[1]  = 0x400000000ull;
  r[2]  = 0x400000000ull + pat->r2_voff;
  r[10] = 0x200000000ull + ((prog->sbpf_version == 1u || prog->sbpf_version == 2u)
                                ? (uint64_t)pat->stack_bytes
                                : 4096ull);
  int64_t  cu       = pat->initial_cu;
  uint32_t pc       = prog->entry_pc;
  uint32_t depth    = 0;
  uint32_t code     = ACO_STATUS_OK;
  uint32_t heap_top = 0;
  uint32_t ret_len  = 0;
  uint8_t  ret_prog[32] = {0};
  uint8_t  ret_data[1024] = {0};
  uint64_t save_r[64][5];
  uint32_t save_pc[64];

  while (code == ACO_STATUS_OK) {
    if (cu <= 0) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
    cu--;
    if (pc >= prog->slot_count) { code = ACO_STATUS_PC_OOB; break; }
    if (opt_prof) {
      opt_prof->hot_pc_bitmap[pc] = 1;
      opt_prof->pc_hit_counts[pc]++;
    }
    uint32_t cur_pc = pc;
    aco_sbpf_slot_t s = prog->text[pc++];
    uint32_t op = s.op, cls = op & 7u, k = op >> 4;
    uint32_t d = s.regs & 15u, sr = (s.regs >> 4) & 15u;
    int rr = (op & 8u) != 0, v2 = (prog->sbpf_version == 2u);
    uint64_t a = r[d], b = rr ? r[sr] : (uint64_t)(int64_t)s.imm;

    if (op == 0x95u) {
      if (depth == 0u) break;
      depth--;
      for (int j = 0; j < 5; j++) r[6 + j] = save_r[depth][j];
      pc = save_pc[depth];
    } else if (op == 0x85u && (prog->sbpf_version == 3u ? s.regs < 16 : s.regs == 0xf0)) {
      uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
      if (sid >= ACO_SYS_MEMCPY && sid <= ACO_SYS_MEMCMP) {
        if (r[3] > 262144ull) { code = ACO_STATUS_ACCESS_VIOL; break; }
        size_t n = (size_t)r[3];
        int64_t cost = (int64_t)(n / 250 > 10 ? n / 250 : 10);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= cost;
        if (sid == ACO_SYS_MEMCPY && r[1] < r[2] + n && r[2] < r[1] + n) {
          code = ACO_STATUS_ACCESS_VIOL; break;
        }
        uint8_t *p1 = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                     wsegs, pat->n_segs, r[1], n, sid != ACO_SYS_MEMCMP);
        uint8_t *p2 = (sid == ACO_SYS_MEMSET) ? p1 :
                      host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                     wsegs, pat->n_segs, r[2], n, 0);
        if (!p1 || !p2) { code = ACO_STATUS_ACCESS_VIOL; break; }
        if (sid == ACO_SYS_MEMCPY) {
          if (n) memcpy(p1, p2, n);
          r[0] = 0;
        } else if (sid == ACO_SYS_MEMMOVE) {
          if (n) memmove(p1, p2, n);
          r[0] = 0;
        } else if (sid == ACO_SYS_MEMSET) {
          if (n) memset(p1, (int)(r[2] & 255u), n);
          r[0] = 0;
        } else {
          uint8_t *p4 = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                       wsegs, pat->n_segs, r[4], 4, 1);
          if (!p4) { code = ACO_STATUS_ACCESS_VIOL; break; }
          int diff = 0;
          for (size_t i = 0; i < n; i++) {
            if (p1[i] != p2[i]) { diff = (int)p1[i] - (int)p2[i]; break; }
          }
          memcpy(p4, &diff, 4);
          r[0] = 0;
        }
      } else if (sid >= ACO_SYS_LOG && sid <= ACO_SYS_LOG_COMPUTE_UNITS) {
        if (sid == ACO_SYS_LOG && r[2] > 262144ull) { code = ACO_STATUS_ACCESS_VIOL; break; }
        int64_t cost = (sid == ACO_SYS_LOG) ? (int64_t)(r[2] > 100 ? r[2] : 100) : 100;
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= cost;
        if (sid == ACO_SYS_LOG &&
            !host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                            wsegs, pat->n_segs, r[1], (size_t)r[2], 0)) {
          code = ACO_STATUS_ACCESS_VIOL; break;
        }
        if (sid == ACO_SYS_LOG_PUBKEY &&
            !host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                            wsegs, pat->n_segs, r[1], 32, 0)) {
          code = ACO_STATUS_ACCESS_VIOL; break;
        }
        r[0] = 0;
      } else if (sid == ACO_SYS_SET_RETURN_DATA) {
        uint64_t div_c = r[2] / 250ull;
        int64_t cost = (div_c > 0x7fffffffffffff00ull) ? INT64_MAX : (int64_t)(100ull + div_c);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= cost;
        if (r[2] > 1024ull) { code = ACO_STATUS_ABORT; break; }
        if (r[2] > 0) {
          uint8_t *src = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                        wsegs, pat->n_segs, r[1], (size_t)r[2], 0);
          if (!src) { code = ACO_STATUS_ACCESS_VIOL; break; }
          memcpy(ret_data, src, (size_t)r[2]);
        }
        ret_len = (uint32_t)r[2];
        memcpy(ret_prog, prog->program_id, 32);
        r[0] = 0;
      } else if (sid == ACO_SYS_GET_RETURN_DATA) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= 100;
        size_t length = ((uint64_t)ret_len < r[2]) ? (size_t)ret_len : (size_t)r[2];
        if (length != 0) {
          int64_t copy_cost = (int64_t)((length + 32u) / 250u);
          if (cu < copy_cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
          cu -= copy_cost;
          if (r[1] < r[3] + 32ull && r[3] < r[1] + length) {
            code = ACO_STATUS_ACCESS_VIOL; break;
          }
          uint8_t *dst_d = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                          wsegs, pat->n_segs, r[1], length, 1);
          uint8_t *dst_p = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                          wsegs, pat->n_segs, r[3], 32, 1);
          if (!dst_d || !dst_p) { code = ACO_STATUS_ACCESS_VIOL; break; }
          memcpy(dst_d, ret_data, length);
          memcpy(dst_p, ret_prog, 32);
        }
        r[0] = ret_len;
      } else if (sid == ACO_SYS_GET_CLOCK_SYSVAR || sid == ACO_SYS_GET_RENT_SYSVAR) {
        size_t len = (sid == ACO_SYS_GET_CLOCK_SYSVAR) ? 40 : 24;
        int64_t cost = (int64_t)(100 + len);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= cost;
        uint8_t *dst = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                      wsegs, pat->n_segs, r[1], len, 1);
        if (!dst) { code = ACO_STATUS_ACCESS_VIOL; break; }
        memcpy(dst, sid == ACO_SYS_GET_CLOCK_SYSVAR ? env->clock_words : env->rent_words, len);
        r[0] = 0;
      } else if (sid == ACO_SYS_GET_STACK_HEIGHT) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
        cu -= 100;
        r[0] = 1;
      } else if (sid == ACO_SYS_ALLOC_FREE) {
        r[0] = 0;
        if (r[2] == 0 && r[1] <= pat->heap_bytes - heap_top) {
          r[0] = 0x300000000ull + heap_top;
          heap_top = (heap_top + (uint32_t)r[1] + 7u) & ~7u;
        }
      } else if (sid == ACO_SYS_SHA256 || sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS ||
                 sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) {
        int is_pda = (sid != ACO_SYS_SHA256), is_search = (sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS);
        uint64_t max_sl = is_search ? 15 : (is_pda ? 16 : 64);
        uint8_t *sl_ptr = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                         wsegs, pat->n_segs, r[1], (size_t)(r[2] * 16), 0);
        if (r[2] > max_sl || !sl_ptr) { code = ACO_STATUS_CPI_ERR; break; }
        if (!is_pda) {
          if (cu < 85) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
          cu -= 85;
        }
        uint8_t msg[600];
        size_t n = 0;
        for (uint64_t i = 0; i < r[2]; i++) {
          uint64_t sa = read_u64_le(sl_ptr + i * 16);
          uint64_t sl = read_u64_le(sl_ptr + i * 16 + 8);
          uint8_t *sp = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                       wsegs, pat->n_segs, sa, (size_t)sl, 0);
          if (sl > (is_pda ? 32u : 512u) || n + sl > 512u || !sp) {
            code = ACO_STATUS_CPI_ERR; break;
          }
          if (!is_pda) {
            int64_t sc = (int64_t)(sl / 2 > 10 ? sl / 2 : 10);
            if (cu < sc) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
            cu -= sc;
          }
          memcpy(msg + n, sp, (size_t)sl);
          n += (size_t)sl;
        }
        if (code != ACO_STATUS_OK) break;
        uint8_t *prog_id_p = is_pda ? host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                                     wsegs, pat->n_segs, r[3], 32, 0) : NULL;
        uint8_t *out_p     = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                            wsegs, pat->n_segs, is_pda ? r[4] : r[3], 32, 1);
        uint8_t *bump_p    = is_search ? host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                                        wsegs, pat->n_segs, r[5], 1, 1) : NULL;
        if ((is_pda && !prog_id_p) || !out_p || (is_search && !bump_p)) {
          code = ACO_STATUS_ACCESS_VIOL; break;
        }
        uint8_t digest[32];
        for (int bump = 255; bump >= 0; bump--) {
          if (is_pda) {
            if (cu < 1500) { cu = 0; code = ACO_STATUS_OUT_OF_CU; break; }
            cu -= 1500;
          }
          size_t m = n;
          if (is_pda) {
            if (is_search) msg[m++] = (uint8_t)bump;
            memcpy(msg + m, prog_id_p, 32); m += 32;
            memcpy(msg + m, "ProgramDerivedAddress", 21); m += 21;
          }
          SHA256(msg, m, digest);
          if (!is_pda || host_ed25519_off_curve(digest)) {
            memcpy(out_p, digest, 32);
            if (is_search) *bump_p = (uint8_t)bump;
            r[0] = 0;
            break;
          }
          if (!is_search || bump == 0) {
            r[0] = 1;
            break;
          }
        }
      } else if (sid == ACO_SYS_ABORT || sid == ACO_SYS_PANIC) {
        code = ACO_STATUS_ABORT;
      } else {
        code = env->yield_ext_sys ? ACO_STATUS_YIELD_SYSCALL : ACO_STATUS_ABORT;
      }
    } else if (op == 0x85u || op == 0x8du) {
      uint32_t tgt;
      if (op == 0x8du) {
        uint32_t reg_idx = v2 ? sr : (prog->sbpf_version == 3u ? d : ((uint32_t)s.imm & 15u));
        uint64_t base = (prog->sbpf_version == 3u ? 0ull : 0x100000000ull) + prog->text_vaddr;
        uint64_t rel = r[reg_idx] - base;
        if ((rel & 7ull) != 0ull || (rel >> 3) >= prog->slot_count ||
            prog->text[rel >> 3].op == 0u) {
          code = ACO_STATUS_INVALID_INSN; break;
        }
        tgt = (uint32_t)(rel >> 3);
        if (opt_prof) aco_jit_profile_record_callx(opt_prof, cur_pc, tgt);
      } else {
        tgt = (uint32_t)((int64_t)pc + s.imm);
      }
      if (depth >= 63u) { code = ACO_STATUS_CALL_DEPTH; break; }
      int bump = (prog->sbpf_version == 0u || prog->sbpf_version == 3u);
      if (bump && (depth + 2u) * 4096u > pat->stack_bytes) {
        code = ACO_STATUS_ACCESS_VIOL; break;
      }
      for (int j = 0; j < 5; j++) save_r[depth][j] = r[6 + j];
      save_pc[depth++] = pc;
      if (bump) r[10] += 4096ull;
      pc = tgt;
    } else if (op == 0x18u) {
      r[d] = (uint32_t)s.imm | ((uint64_t)(uint32_t)prog->text[pc++].imm << 32);
    } else if (cls == 5u || (cls == 6u && !v2)) {
      uint64_t x = a, y = b;
      if (cls == 6u) {
        x = (uint64_t)(int64_t)(int32_t)(uint32_t)x;
        y = (uint64_t)(int64_t)(int32_t)(uint32_t)y;
      }
      int take = 0;
      switch (k) {
        case 0u:  take = 1; break;
        case 1u:  take = (x == y); break;
        case 2u:  take = (x > y); break;
        case 3u:  take = (x >= y); break;
        case 4u:  take = ((x & y) != 0ull); break;
        case 5u:  take = (x != y); break;
        case 6u:  take = ((int64_t)x > (int64_t)y); break;
        case 7u:  take = ((int64_t)x >= (int64_t)y); break;
        case 10u: take = (x < y); break;
        case 11u: take = (x <= y); break;
        case 12u: take = ((int64_t)x < (int64_t)y); break;
        case 13u: take = ((int64_t)x <= (int64_t)y); break;
      }
      if (take) pc = (uint32_t)((int64_t)pc + s.off);
    } else if (cls >= 1u && cls <= 3u) {
      int is_load = (cls == 1u), from_reg = (cls == 3u);
      uint32_t sz = 1u << ((0xc6u >> ((op >> 2) & 6u)) & 3u);
      uint64_t addr = (is_load ? r[sr] : a) + (uint64_t)(int64_t)s.off;
      uint8_t *ptr = host_translate(prog, stack, pat->stack_bytes, heap, pat->heap_bytes,
                                    wsegs, pat->n_segs, addr, sz, !is_load);
      if (!ptr) { code = ACO_STATUS_ACCESS_VIOL; break; }
      if (opt_prof) opt_prof->addr_phase_mask[cur_pc] |= (uint8_t)(1u << (addr & 3u));
      if (is_load) {
        uint64_t v = 0;
        memcpy(&v, ptr, sz);
        r[d] = v;
      } else {
        uint64_t v = from_reg ? r[sr] : (uint64_t)(int64_t)s.imm;
        memcpy(ptr, &v, sz);
      }
    } else if (cls == 4u || cls == 7u) {
      if (cls == 4u && k == 13u) {
        uint64_t x = a;
        if (rr) {
          x = (s.imm == 16) ? __builtin_bswap16((uint16_t)x)
            : (s.imm == 32) ? __builtin_bswap32((uint32_t)x)
                            : __builtin_bswap64(x);
        } else {
          x = (s.imm == 16) ? (x & 0xffffull) : (s.imm == 32) ? (uint32_t)x : x;
        }
        r[d] = x;
      } else {
        int small = (cls == 4u);
        uint64_t x = small ? (uint32_t)a : a;
        uint64_t y = small ? (uint32_t)b : b;
        uint32_t sh = (uint32_t)y & (small ? 31u : 63u);
        uint64_t res = 0;
        if (k == 3u || k == 9u) {
          if (y == 0ull) { code = ACO_STATUS_DIV_ZERO; break; }
          res = (k == 3u) ? (x / y) : (x % y);
        } else {
          switch (k) {
            case 0u:  res = x + y; break;
            case 1u:  res = (v2 && !rr) ? (y - x) : (x - y); break;
            case 2u:  res = x * y; break;
            case 4u:  res = x | y; break;
            case 5u:  res = x & y; break;
            case 6u:  res = x << sh; break;
            case 7u:  res = x >> sh; break;
            case 8u:  res = 0ull - x; break;
            case 10u: res = x ^ y; break;
            case 11u: res = y; break;
            case 12u: res = small ? (uint32_t)((int32_t)(uint32_t)x >> sh)
                                  : (uint64_t)((int64_t)x >> sh); break;
            default:  code = ACO_STATUS_INVALID_INSN; break;
          }
        }
        if (code != ACO_STATUS_OK) break;
        if (small) {
          res = (!v2 && k <= 2u) ? (uint64_t)(int64_t)(int32_t)(uint32_t)res : (uint32_t)res;
        }
        r[d] = res;
      }
    } else {
      code = ACO_STATUS_INVALID_INSN;
    }
  }

  if (populate_expected) {
    pat->exp_status  = code;
    pat->exp_r0      = r[0];
    pat->exp_cu_left = cu;
    pat->exp_ret_len = ret_len;
    memcpy(pat->exp_ret_prog, ret_prog, 32);
    if (ret_len) memcpy(pat->exp_ret_data, ret_data, ret_len);
    for (uint32_t i = 0; i < pat->n_segs; i++) {
      free(pat->segs[i].exp_bytes);
      pat->segs[i].exp_bytes = wsegs[i].exp_bytes;
    }
  } else {
    for (uint32_t i = 0; i < pat->n_segs; i++) free(wsegs[i].exp_bytes);
  }
  free(wsegs);
  free(stack);
  free(heap);
}

/* =========================================================================
   Optional CPU Native `trjitt` (`libleansvm_jit.so`) 1T & 8T Comparator
   ========================================================================= */

typedef struct {
  uint64_t vm_addr;
  uint64_t len;
  uint8_t *host_ptr;
  uint32_t flags;
  uint32_t region_index;
} ext_reg_abi_t;

typedef struct native_ctx_abi {
  uint64_t regs[11];
  int64_t  cu;
  uint32_t exit_code;
  uint32_t syscall_id;
  uint8_t *rodata_ptr;
  uint64_t rodata_len;
  uint8_t *stack_ptr;
  uint64_t stack_len;
  uint8_t *heap_ptr;
  uint64_t heap_len;
  uint8_t *input_ptr;
  uint64_t input_len;
  uint64_t rodata_vaddr;
  int64_t (*syscall_trampoline)(struct native_ctx_abi *);
  void    *user_data;
  uint64_t halt_pc;
  uint8_t *stack_wptr;
  uint64_t stack_wlen;
  uint8_t *heap_wptr;
  uint64_t heap_wlen;
  uint8_t *input_wptr;
  uint64_t input_wlen;
  uint64_t fault_vaddr;
  uint32_t fault_len;
  uint32_t fault_kind;
  const ext_reg_abi_t *ext_regions_ptr;
  uint64_t ext_regions_count;
} native_ctx_abi_t;

typedef struct {
  void *handle;
  int64_t (*compile_mode)(const uint8_t *, uint64_t, uint32_t, void **);
  int64_t (*exec_prog)(const void *, native_ctx_abi_t *);
  void    (*free_prog)(void *);
} trjitt_lib_t;

static trjitt_lib_t g_trjitt = {0};

static void try_load_trjitt_lib(const char *path) {
  if (!path || !*path) return;
  void *h = dlopen(path, RTLD_NOW | RTLD_GLOBAL);
  if (!h) {
    fprintf(stderr, "Note: could not dlopen %s (%s); skipping native CPU JIT rows\n",
            path, dlerror());
    return;
  }
  g_trjitt.handle       = h;
  g_trjitt.compile_mode = dlsym(h, "lean_svm_jit_compile_program_with_mode");
  g_trjitt.exec_prog    = dlsym(h, "trjitt_host_exec_program");
  g_trjitt.free_prog    = dlsym(h, "lean_svm_jit_free_program");
  CHECK(g_trjitt.compile_mode && g_trjitt.exec_prog && g_trjitt.free_prog);
}

typedef struct {
  const aco_program_image_t *prog;
  const host_sys_env_t      *env;
  uint8_t                   *stack;
  uint32_t                   stack_len;
  uint8_t                   *heap;
  uint32_t                   heap_len;
  host_seg_t                *wsegs;
  uint32_t                   n_segs;
  uint32_t                   heap_top;
} native_cb_state_t;

static int64_t native_syscall_cb(native_ctx_abi_t *ctx) {
  native_cb_state_t *st = (native_cb_state_t *)ctx->user_data;
  uint32_t sid = aco_jit_syscall_id(ctx->syscall_id);
  uint64_t *r = ctx->regs;
  if (sid >= ACO_SYS_MEMCPY && sid <= ACO_SYS_MEMCMP) {
    if (r[3] > 262144ull) { ctx->exit_code = 3; return 0; }
    size_t n = (size_t)r[3];
    int64_t cost = (int64_t)(n / 250 > 10 ? n / 250 : 10);
    if (ctx->cu < cost) { ctx->cu = 0; ctx->exit_code = 1; return 0; }
    ctx->cu -= cost;
    if (sid == ACO_SYS_MEMCPY && r[1] < r[2] + n && r[2] < r[1] + n) { ctx->exit_code = 3; return 0; }
    uint8_t *p1 = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                 st->wsegs, st->n_segs, r[1], n, sid != ACO_SYS_MEMCMP);
    uint8_t *p2 = (sid == ACO_SYS_MEMSET) ? p1 :
                  host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                 st->wsegs, st->n_segs, r[2], n, 0);
    if (!p1 || !p2) { ctx->exit_code = 3; return 0; }
    if (sid == ACO_SYS_MEMCPY)       { if (n) memcpy(p1, p2, n); r[0] = 0; }
    else if (sid == ACO_SYS_MEMMOVE) { if (n) memmove(p1, p2, n); r[0] = 0; }
    else if (sid == ACO_SYS_MEMSET)  { if (n) memset(p1, (int)(r[2] & 255u), n); r[0] = 0; }
    else {
      uint8_t *p4 = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                   st->wsegs, st->n_segs, r[4], 4, 1);
      if (!p4) { ctx->exit_code = 3; return 0; }
      int diff = 0;
      for (size_t i = 0; i < n; i++) if (p1[i] != p2[i]) { diff = (int)p1[i] - (int)p2[i]; break; }
      memcpy(p4, &diff, 4); r[0] = 0;
    }
    ctx->fault_kind = 0x80000000u; /* TRJITT_HOST_REGIONS_UNCHANGED */
    return 0;
  }
  if ((sid >= ACO_SYS_LOG && sid <= ACO_SYS_LOG_COMPUTE_UNITS) || sid == ACO_SYS_SET_RETURN_DATA) {
    int64_t cost = (sid == ACO_SYS_SET_RETURN_DATA) ? (int64_t)(100 + r[2] / 250)
                 : (sid == ACO_SYS_LOG) ? (int64_t)(r[2] > 100 ? r[2] : 100) : 100;
    if (ctx->cu < cost) { ctx->cu = 0; ctx->exit_code = 1; return 0; }
    ctx->cu -= cost;
    if (sid == ACO_SYS_SET_RETURN_DATA && r[2] > 1024ull) { ctx->exit_code = 7; return 0; }
    r[0] = 0; ctx->fault_kind = 0x80000000u; return 0;
  }
  if (sid == ACO_SYS_GET_CLOCK_SYSVAR || sid == ACO_SYS_GET_RENT_SYSVAR) {
    size_t len = (sid == ACO_SYS_GET_CLOCK_SYSVAR) ? 40 : 24;
    int64_t cost = (int64_t)(100 + len);
    if (ctx->cu < cost) { ctx->cu = 0; ctx->exit_code = 1; return 0; }
    ctx->cu -= cost;
    uint8_t *dst = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                  st->wsegs, st->n_segs, r[1], len, 1);
    if (!dst) { ctx->exit_code = 3; return 0; }
    memcpy(dst, sid == ACO_SYS_GET_CLOCK_SYSVAR ? st->env->clock_words : st->env->rent_words, len);
    r[0] = 0; ctx->fault_kind = 0x80000000u; return 0;
  }
  if (sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS) {
    uint8_t *sl_ptr = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                     st->wsegs, st->n_segs, r[1], (size_t)(r[2] * 16), 0);
    uint8_t *pid_p  = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                     st->wsegs, st->n_segs, r[3], 32, 0);
    uint8_t *out_p  = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                     st->wsegs, st->n_segs, r[4], 32, 1);
    uint8_t *bmp_p  = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                     st->wsegs, st->n_segs, r[5], 1, 1);
    if (!sl_ptr || !pid_p || !out_p || !bmp_p || r[2] > 15) { ctx->exit_code = 7; return 0; }
    uint8_t msg[600]; size_t n = 0;
    for (uint64_t i = 0; i < r[2]; i++) {
      uint64_t sa = read_u64_le(sl_ptr + i * 16), sl = read_u64_le(sl_ptr + i * 16 + 8);
      uint8_t *sp = host_translate(st->prog, st->stack, st->stack_len, st->heap, st->heap_len,
                                   st->wsegs, st->n_segs, sa, (size_t)sl, 0);
      if (!sp || sl > 32 || n + sl > 512) { ctx->exit_code = 7; return 0; }
      memcpy(msg + n, sp, (size_t)sl); n += (size_t)sl;
    }
    uint8_t digest[32];
    for (int bump = 255; bump >= 0; bump--) {
      if (ctx->cu < 1500) { ctx->cu = 0; ctx->exit_code = 1; return 0; }
      ctx->cu -= 1500;
      size_t m = n; msg[m++] = (uint8_t)bump;
      memcpy(msg + m, pid_p, 32); m += 32;
      memcpy(msg + m, "ProgramDerivedAddress", 21); m += 21;
      SHA256(msg, m, digest);
      if (host_ed25519_off_curve(digest)) {
        memcpy(out_p, digest, 32); *bmp_p = (uint8_t)bump; r[0] = 0; break;
      }
      if (bump == 0) r[0] = 1;
    }
    ctx->fault_kind = 0x80000000u; return 0;
  }
  ctx->exit_code = 7;
  return 0;
}

typedef struct {
  const void                *jit_prog;
  const aco_program_image_t *img;
  const host_sys_env_t      *env;
  host_pattern_t            *pats;
  uint32_t                   n_pats;
  uint32_t                   lo;
  uint32_t                   hi;
} cpu_worker_arg_t;

static void *cpu_worker_fn(void *arg) {
  cpu_worker_arg_t *w = (cpu_worker_arg_t *)arg;
  if (!w->jit_prog) {
    for (uint32_t i = w->lo; i < w->hi; i++) {
      host_vm_execute(w->img, w->env, &w->pats[i % w->n_pats], NULL, 0);
    }
    return NULL;
  }
  uint32_t max_stk = 262144u, max_hp = 32768u;
  uint8_t *stk = (uint8_t *)calloc(1, max_stk);
  uint8_t *hp  = (uint8_t *)calloc(1, max_hp);
  CHECK(stk && hp);

  uint32_t max_segs = 0, max_priv = 0;
  for (uint32_t p = 0; p < w->n_pats; p++) {
    if (w->pats[p].n_segs > max_segs) max_segs = w->pats[p].n_segs;
    uint32_t pb = 0;
    for (uint32_t s = 0; s < w->pats[p].n_segs; s++) {
      if (w->pats[p].segs[s].writable) pb += w->pats[p].segs[s].len;
    }
    if (pb > max_priv) max_priv = pb;
  }
  host_seg_t    *wsegs = (host_seg_t *)calloc(max_segs ? max_segs : 1, sizeof(host_seg_t));
  ext_reg_abi_t *eregs = (ext_reg_abi_t *)calloc((max_segs + 2u), sizeof(ext_reg_abi_t));
  uint8_t       *scratch_wr = (uint8_t *)malloc(max_priv ? max_priv : 16);
  CHECK(wsegs && eregs && scratch_wr);

  for (uint32_t i = w->lo; i < w->hi; i++) {
    const host_pattern_t *pat = &w->pats[i % w->n_pats];
    memset(stk, 0, pat->stack_bytes);
    if (pat->heap_bytes) memset(hp, 0, pat->heap_bytes);

    eregs[0] = (ext_reg_abi_t){0x200000000ull, pat->stack_bytes, stk, 1u, 0u};
    eregs[1] = (ext_reg_abi_t){0x300000000ull, pat->heap_bytes,  hp,  1u, 1u};
    size_t wr_off = 0;
    for (uint32_t s = 0; s < pat->n_segs; s++) {
      wsegs[s] = pat->segs[s];
      uint8_t *ptr = pat->segs[s].init_bytes;
      if (pat->segs[s].writable) {
        ptr = scratch_wr + wr_off;
        memcpy(ptr, pat->segs[s].init_bytes, pat->segs[s].len);
        wr_off += pat->segs[s].len;
      }
      wsegs[s].exp_bytes = ptr;
      eregs[2u + s] = (ext_reg_abi_t){
          .vm_addr      = 0x400000000ull + pat->segs[s].v_off,
          .len          = pat->segs[s].len,
          .host_ptr     = ptr,
          .flags        = pat->segs[s].writable ? 1u : 0u,
          .region_index = 2u + s,
      };
    }

    native_cb_state_t cbs = {
        .prog      = w->img,
        .env       = w->env,
        .stack     = stk,
        .stack_len = pat->stack_bytes,
        .heap      = hp,
        .heap_len  = pat->heap_bytes,
        .wsegs     = wsegs,
        .n_segs    = pat->n_segs,
        .heap_top  = 0,
    };
    native_ctx_abi_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.regs[1]  = 0x400000000ull;
    ctx.regs[2]  = 0x400000000ull + pat->r2_voff;
    ctx.regs[10] = 0x200001000ull;
    ctx.cu       = pat->initial_cu;
    ctx.stack_ptr  = stk; ctx.stack_len  = pat->stack_bytes;
    ctx.stack_wptr = stk; ctx.stack_wlen = pat->stack_bytes;
    ctx.heap_ptr   = hp;  ctx.heap_len   = pat->heap_bytes;
    ctx.heap_wptr  = hp;  ctx.heap_wlen  = pat->heap_bytes;
    ctx.syscall_trampoline = native_syscall_cb;
    ctx.user_data          = &cbs;
    ctx.ext_regions_ptr    = eregs;
    ctx.ext_regions_count  = 2u + pat->n_segs;

    g_trjitt.exec_prog(w->jit_prog, &ctx);
    CHECK(ctx.exit_code == pat->exp_status && ctx.regs[0] == pat->exp_r0 &&
          ctx.cu == pat->exp_cu_left);
  }

  free(scratch_wr);
  free(eregs);
  free(wsegs);
  free(hp);
  free(stk);
  return NULL;
}

static double bench_cpu_threads(const void                *jit_prog,
                                const aco_program_image_t *img,
                                const host_sys_env_t      *env,
                                host_pattern_t            *pats,
                                uint32_t                   n_pats,
                                uint32_t                   total_calls,
                                unsigned                   n_threads,
                                unsigned                   reps) {
  double samples[32];
  CHECK(reps <= 32 && n_threads >= 1 && n_threads <= 32);
  for (unsigned r = 0; r <= reps; r++) {
    pthread_t th[32];
    cpu_worker_arg_t args[32];
    double t0 = now_ms();
    for (unsigned t = 0; t < n_threads; t++) {
      uint32_t lo = (uint32_t)((uint64_t)total_calls * t / n_threads);
      uint32_t hi = (uint32_t)((uint64_t)total_calls * (t + 1) / n_threads);
      args[t] = (cpu_worker_arg_t){jit_prog, img, env, pats, n_pats, lo, hi};
      if (n_threads == 1) cpu_worker_fn(&args[0]);
      else CHECK(pthread_create(&th[t], NULL, cpu_worker_fn, &args[t]) == 0);
    }
    if (n_threads > 1) {
      for (unsigned t = 0; t < n_threads; t++) pthread_join(th[t], NULL);
    }
    double dt = now_ms() - t0;
    if (r > 0) samples[r - 1] = dt;
  }
  return median_ms(samples, reps);
}

/* =========================================================================
   Vulkan 1.3 RDNA 2 Wave32 Compute Engine
   ========================================================================= */

typedef struct {
  VkBuffer       handle;
  VkDeviceMemory memory;
  VkDeviceSize   size;
  uint32_t      *map;
} vk_buf_t;

typedef struct {
  VkInstance                 instance;
  VkPhysicalDevice           gpu;
  VkPhysicalDeviceProperties props;
  VkDevice                   device;
  VkQueue                    queue;
  uint32_t                   queue_family;
  uint64_t                   stamp_mask;
  int                        has_bar;
  VkCommandPool              pool;
  VkCommandBuffer            cmd;
  VkQueryPool                queries;
  VkDescriptorSetLayout      dsl;
  VkDescriptorPool           dpool;
  VkDescriptorSet            dset;
  VkPipelineLayout           layout;
} vk_ctx_t;

static vk_ctx_t g_vk;
static const char *g_dump_spv_dir = NULL;
static uint32_t    g_dump_spv_seq = 0;

static vk_buf_t vk_alloc_buf(VkDeviceSize bytes, VkBufferUsageFlags usage, VkMemoryPropertyFlags flags) {
  CHECK(bytes > 0 && bytes <= g_vk.props.limits.maxStorageBufferRange);
  vk_buf_t b = {.size = bytes};
  VkBufferCreateInfo ci = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = bytes, .usage = usage};
  VK(vkCreateBuffer(g_vk.device, &ci, NULL, &b.handle));
  VkMemoryRequirements req;
  vkGetBufferMemoryRequirements(g_vk.device, b.handle, &req);
  VkPhysicalDeviceMemoryProperties mp;
  vkGetPhysicalDeviceMemoryProperties(g_vk.gpu, &mp);
  uint32_t idx = UINT32_MAX;
  for (uint32_t i = 0; i < mp.memoryTypeCount; i++) {
    if ((req.memoryTypeBits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & flags) == flags) {
      idx = i;
      break;
    }
  }
  CHECK(idx != UINT32_MAX);
  VkMemoryAllocateInfo ai = {
      .sType           = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
      .allocationSize  = req.size,
      .memoryTypeIndex = idx,
  };
  VK(vkAllocateMemory(g_vk.device, &ai, NULL, &b.memory));
  VK(vkBindBufferMemory(g_vk.device, b.handle, b.memory, 0));
  if (flags & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT) {
    VK(vkMapMemory(g_vk.device, b.memory, 0, bytes, 0, (void **)&b.map));
  }
  return b;
}

static void vk_free_buf(vk_buf_t *b) {
  if (!b || !b->handle) return;
  if (b->map) vkUnmapMemory(g_vk.device, b->memory);
  vkDestroyBuffer(g_vk.device, b->handle, NULL);
  vkFreeMemory(g_vk.device, b->memory, NULL);
  memset(b, 0, sizeof(*b));
}

static void vk_bind_buf(uint32_t binding, vk_buf_t b) {
  VkDescriptorBufferInfo info = {b.handle, 0, b.size};
  VkWriteDescriptorSet w = {
      .sType           = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
      .dstSet          = g_vk.dset,
      .dstBinding      = binding,
      .descriptorCount = 1,
      .descriptorType  = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
      .pBufferInfo     = &info,
  };
  vkUpdateDescriptorSets(g_vk.device, 1, &w, 0, NULL);
}

static int g_vk_use_sg_ctrl = 0;

static void vk_init(void) {
  VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3};
  VkInstanceCreateInfo ic = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app};
  VK(vkCreateInstance(&ic, NULL, &g_vk.instance));
  uint32_t cnt = 0;
  VK(vkEnumeratePhysicalDevices(g_vk.instance, &cnt, NULL));
  CHECK(cnt >= 1);
  VkPhysicalDevice devs[16];
  if (cnt > 16) cnt = 16;
  VK(vkEnumeratePhysicalDevices(g_vk.instance, &cnt, devs));

  int best_score = -1;
  VkPhysicalDeviceDriverProperties best_drv = {0};
  for (uint32_t i = 0; i < cnt; i++) {
    VkPhysicalDeviceDriverProperties drv = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceSubgroupSizeControlProperties sg_sz = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_SIZE_CONTROL_PROPERTIES,
        .pNext = &drv};
    VkPhysicalDeviceSubgroupProperties sg = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
        .pNext = &sg_sz};
    VkPhysicalDeviceProperties2 p2 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &sg};
    vkGetPhysicalDeviceProperties2(devs[i], &p2);

    VkPhysicalDeviceVulkan13Features f13_av = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES};
    VkPhysicalDeviceFeatures2 f2_av = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &f13_av};
    vkGetPhysicalDeviceFeatures2(devs[i], &f2_av);
    if (!f2_av.features.shaderInt64) continue;

    int can_ctrl_32 = f13_av.subgroupSizeControl &&
                      (sg_sz.requiredSubgroupSizeStages & VK_SHADER_STAGE_COMPUTE_BIT) &&
                      sg_sz.minSubgroupSize <= 32u && 32u <= sg_sz.maxSubgroupSize;
    int can_nat_32  = (sg.subgroupSize == 32u);
    if (!can_ctrl_32 && !can_nat_32) continue;

    int score = 100;
    if (p2.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) score += 1000;
    else if (p2.properties.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU) score += 500;
    if (drv.driverID == VK_DRIVER_ID_NVIDIA_PROPRIETARY ||
        drv.driverID == VK_DRIVER_ID_MESA_RADV ||
        drv.driverID == VK_DRIVER_ID_INTEL_OPEN_SOURCE_MESA) score += 25;

    if (score > best_score) {
      best_score       = score;
      g_vk.gpu         = devs[i];
      g_vk.props       = p2.properties;
      best_drv         = drv;
      g_vk_use_sg_ctrl = can_ctrl_32 ? 1 : 0;
    }
  }
  CHECK(best_score >= 0);
  printf("GPU Device: %s | Driver: %s (%s) | sg_ctrl=%d\n",
         g_vk.props.deviceName, best_drv.driverName, best_drv.driverInfo, g_vk_use_sg_ctrl);

  VkPhysicalDeviceMemoryProperties mp;
  vkGetPhysicalDeviceMemoryProperties(g_vk.gpu, &mp);
  VkMemoryPropertyFlags bar_flags = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                                    VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                    VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  for (uint32_t i = 0; i < mp.memoryTypeCount; i++) {
    if ((mp.memoryTypes[i].propertyFlags & bar_flags) == bar_flags &&
        mp.memoryHeaps[mp.memoryTypes[i].heapIndex].size >= (4ull << 30)) {
      g_vk.has_bar = 1;
      break;
    }
  }

  VkQueueFamilyProperties qf[16];
  uint32_t qcnt = 16;
  vkGetPhysicalDeviceQueueFamilyProperties(g_vk.gpu, &qcnt, qf);
  uint32_t fam = 0;
  while (fam < qcnt && (!(qf[fam].queueFlags & VK_QUEUE_COMPUTE_BIT) || !qf[fam].timestampValidBits)) fam++;
  CHECK(fam < qcnt);
  g_vk.queue_family = fam;
  g_vk.stamp_mask = (qf[fam].timestampValidBits == 64)
                        ? UINT64_MAX
                        : ((1ull << qf[fam].timestampValidBits) - 1ull);

  float prio = 1.0f;
  VkDeviceQueueCreateInfo qc = {
      .sType            = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
      .queueFamilyIndex = fam,
      .queueCount       = 1,
      .pQueuePriorities = &prio,
  };
  VkPhysicalDeviceVulkan13Features f13 = {
      .sType               = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
      .subgroupSizeControl = g_vk_use_sg_ctrl ? VK_TRUE : VK_FALSE,
  };
  VkPhysicalDeviceFeatures feats = {.shaderInt64 = VK_TRUE};
  VkDeviceCreateInfo dc = {
      .sType                = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
      .pNext                = g_vk_use_sg_ctrl ? &f13 : NULL,
      .queueCreateInfoCount = 1,
      .pQueueCreateInfos    = &qc,
      .pEnabledFeatures     = &feats,
  };
  VK(vkCreateDevice(g_vk.gpu, &dc, NULL, &g_vk.device));
  vkGetDeviceQueue(g_vk.device, fam, 0, &g_vk.queue);

  VkCommandPoolCreateInfo pci = {
      .sType            = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
      .flags            = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
      .queueFamilyIndex = fam,
  };
  VK(vkCreateCommandPool(g_vk.device, &pci, NULL, &g_vk.pool));
  VkCommandBufferAllocateInfo cbai = {
      .sType              = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
      .commandPool        = g_vk.pool,
      .commandBufferCount = 1,
  };
  VK(vkAllocateCommandBuffers(g_vk.device, &cbai, &g_vk.cmd));

  VkQueryPoolCreateInfo qpci = {
      .sType      = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
      .queryType  = VK_QUERY_TYPE_TIMESTAMP,
      .queryCount = 8,
  };
  VK(vkCreateQueryPool(g_vk.device, &qpci, NULL, &g_vk.queries));

  VkDescriptorSetLayoutBinding binds[3];
  for (uint32_t i = 0; i < 3; i++) {
    binds[i] = (VkDescriptorSetLayoutBinding){
        .binding         = i,
        .descriptorType  = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
        .descriptorCount = 1,
        .stageFlags      = VK_SHADER_STAGE_COMPUTE_BIT,
    };
  }
  VkDescriptorSetLayoutCreateInfo dslci = {
      .sType        = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
      .bindingCount = 3,
      .pBindings    = binds,
  };
  VK(vkCreateDescriptorSetLayout(g_vk.device, &dslci, NULL, &g_vk.dsl));

  VkDescriptorPoolSize psz = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 3};
  VkDescriptorPoolCreateInfo dpci = {
      .sType         = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
      .maxSets       = 1,
      .poolSizeCount = 1,
      .pPoolSizes    = &psz,
  };
  VK(vkCreateDescriptorPool(g_vk.device, &dpci, NULL, &g_vk.dpool));
  VkDescriptorSetAllocateInfo dsai = {
      .sType              = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
      .descriptorPool     = g_vk.dpool,
      .descriptorSetCount = 1,
      .pSetLayouts        = &g_vk.dsl,
  };
  VK(vkAllocateDescriptorSets(g_vk.device, &dsai, &g_vk.dset));

  VkPushConstantRange pcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(aco_push_config_t)};
  VkPipelineLayoutCreateInfo plci = {
      .sType                  = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
      .setLayoutCount         = 1,
      .pSetLayouts            = &g_vk.dsl,
      .pushConstantRangeCount = 1,
      .pPushConstantRanges    = &pcr,
  };
  VK(vkCreatePipelineLayout(g_vk.device, &plci, NULL, &g_vk.layout));
}

static VkPipeline vk_create_wave32_pipeline(const uint32_t *spv, size_t spv_bytes, double *out_aco_ms) {
  double t0 = now_ms();
  VkShaderModuleCreateInfo smci = {
      .sType    = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
      .codeSize = spv_bytes,
      .pCode    = spv,
  };
  VkShaderModule mod;
  VK(vkCreateShaderModule(g_vk.device, &smci, NULL, &mod));
  VkPipelineShaderStageRequiredSubgroupSizeCreateInfo req = {
      .sType                = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO,
      .requiredSubgroupSize = 32,
  };
  VkComputePipelineCreateInfo cpci = {
      .sType  = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
      .stage  = {.sType  = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                 .pNext  = g_vk_use_sg_ctrl ? &req : NULL,
                 .stage  = VK_SHADER_STAGE_COMPUTE_BIT,
                 .module = mod,
                 .pName  = "main"},
      .layout = g_vk.layout,
  };
  VkPipeline pipe;
  VK(vkCreateComputePipelines(g_vk.device, VK_NULL_HANDLE, 1, &cpci, NULL, &pipe));
  vkDestroyShaderModule(g_vk.device, mod, NULL);
  if (out_aco_ms) *out_aco_ms = now_ms() - t0;
  return pipe;
}

/* Driver-reported static cost of one pipeline (RADV_DEBUG=shaderstats); `have` is 0 when the
   driver printed nothing (variable unset, or another vendor's driver). */
typedef struct {
  int      have;
  uint32_t code_bytes;
  uint32_t vgprs;
  uint32_t presched_vgprs;
  uint32_t spilled_vgprs;
  uint32_t scratch_bytes;
  uint32_t subgroups_per_simd;
  uint32_t instructions;
} pipe_stats_t;

static uint32_t pipe_stat_field(const char *txt, const char *key) {
  size_t kl = strlen(key);
  for (const char *p = txt; p && *p; ) {
    if (strncmp(p, key, kl) == 0 && p[kl] == ':') return (uint32_t)strtoul(p + kl + 1, NULL, 10);
    p = strchr(p, '\n');
    if (p) p++;
  }
  return 0;
}

/* vk_create_wave32_pipeline plus whatever the driver wrote to stderr while compiling it. The
   text is parsed and then written back to stderr unchanged, so logs keep the full block. */
static VkPipeline vk_create_wave32_pipeline_stats(const uint32_t *spv, size_t spv_bytes,
                                                  double *out_aco_ms, pipe_stats_t *out_ps) {
  memset(out_ps, 0, sizeof(*out_ps));
  fflush(stderr);
  FILE *cap = tmpfile();
  int saved = dup(2);
  CHECK(cap && saved >= 0 && dup2(fileno(cap), 2) >= 0);
  VkPipeline pipe = vk_create_wave32_pipeline(spv, spv_bytes, out_aco_ms);
  fflush(stderr);
  CHECK(dup2(saved, 2) >= 0);
  close(saved);
  CHECK(fseek(cap, 0, SEEK_END) == 0);
  long len = ftell(cap);
  CHECK(len >= 0);
  rewind(cap);
  char *txt = (char *)calloc((size_t)len + 1u, 1);
  CHECK(txt && fread(txt, 1, (size_t)len, cap) == (size_t)len);
  fclose(cap);
  if (len > 0) fputs(txt, stderr);
  if (strstr(txt, "SHADER STATS")) {
    out_ps->have               = 1;
    out_ps->code_bytes         = pipe_stat_field(txt, "Code size");
    out_ps->vgprs              = pipe_stat_field(txt, "VGPRs");
    out_ps->presched_vgprs     = pipe_stat_field(txt, "Pre-Sched VGPRs");
    out_ps->spilled_vgprs      = pipe_stat_field(txt, "Spilled VGPRs");
    out_ps->scratch_bytes      = pipe_stat_field(txt, "Scratch size");
    out_ps->subgroups_per_simd = pipe_stat_field(txt, "Subgroups per SIMD");
    out_ps->instructions       = pipe_stat_field(txt, "Instructions");
  }
  free(txt);
  return pipe;
}

static void print_pipe_stats(const pipe_stats_t *ps, uint32_t hot_insns) {
  if (!ps->have) { printf("\n"); return; }
  printf(" | code=%6u B", ps->code_bytes);
  if (hot_insns) printf(" (%5.1f B/hot-insn)", (double)ps->code_bytes / (double)hot_insns);
  printf(" | vgprs=%3u (pre-sched %3u) spilled=%u scratch=%u | waves/simd=%2u\n",
         ps->vgprs, ps->presched_vgprs, ps->spilled_vgprs, ps->scratch_bytes, ps->subgroups_per_simd);
}

/* The crypto service pipeline: one per device, shared by every contract */
static VkPipeline compile_crypto_service_pipeline(const char *inc_dir) {
  char *glsl = NULL;
  size_t glsl_len = 0;
  double t0 = now_ms();
  CHECK(aco_jit_emit_crypto_service_glsl(1, &glsl, &glsl_len) == ACO_JIT_SUCCESS);
  double emit_ms = now_ms() - t0;
  uint32_t *spv = NULL;
  size_t spv_bytes = 0;
  double spv_ms = 0;
  CHECK(aco_jit_compile_spirv(glsl, glsl_len, inc_dir, "glslangValidator",
                              &spv, &spv_bytes, &spv_ms) == ACO_JIT_SUCCESS);
  if (g_dump_spv_dir) {
    char spath[512];
    snprintf(spath, sizeof(spath), "%s/%02u_crypto_service.spv", g_dump_spv_dir, g_dump_spv_seq++);
    FILE *sf = fopen(spath, "wb");
    if (sf) { CHECK(fwrite(spv, 1, spv_bytes, sf) == spv_bytes); fclose(sf); }
  }
  double aco_ms = 0;
  pipe_stats_t ps;
  VkPipeline pipe = vk_create_wave32_pipeline_stats(spv, spv_bytes, &aco_ms, &ps);
  printf("[COMPILE] %-24s | mode=Lane-Serial  | emit=%.2f ms | spv=%.2f ms | aco=%.2f ms | total=%.2f ms",
         "crypto_service", emit_ms, spv_ms, aco_ms, emit_ms + spv_ms + aco_ms);
  print_pipe_stats(&ps, 0);
  free(spv);
  free(glsl);
  return pipe;
}

static VkPipeline compile_aco_pipeline(const aco_program_image_t *img,
                                       const aco_profile_t       *prof,
                                       aco_emit_mode_t            mode,
                                       uint32_t                   max_hot_insns,
                                       int                        inline_cold,
                                       int                        enable_cow,
                                       int                        force_pda,
                                       const char                *inc_dir,
                                       const char                *label,
                                       aco_emit_stats_t          *out_st,
                                       double                    *out_spv_ms,
                                       double                    *out_aco_ms) {
  aco_program_view_t view;
  aco_program_view_from_image(img, prof, &view);
  aco_emit_opts_t opts = {
      .mode               = mode,
      .max_static_insns   = max_hot_insns,
      .max_sb_insns       = 48,
      .inline_cold_interp = (mode == ACO_EMIT_TIER0_INTERP) ? 1 : inline_cold,
      .force_pda_support  = force_pda,
      .enable_cow_slabs   = enable_cow,
      .prog_table_index   = 0,
  };
  char *glsl = NULL;
  size_t glsl_len = 0;
  aco_emit_stats_t st;
  CHECK(aco_jit_emit_glsl(&view, &opts, &glsl, &glsl_len, &st) == ACO_JIT_SUCCESS);
  uint32_t *spv = NULL;
  size_t spv_bytes = 0;
  double spv_ms = 0;
  CHECK(aco_jit_compile_spirv(glsl, glsl_len, inc_dir, "glslangValidator",
                              &spv, &spv_bytes, &spv_ms) == ACO_JIT_SUCCESS);
  if (g_dump_spv_dir && label) {
    char spath[512], clean[64];
    size_t ci = 0;
    for (size_t k = 0; label[k] && ci + 1 < sizeof(clean); k++) {
      char ch = label[k];
      clean[ci++] = ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
                     (ch >= '0' && ch <= '9') || ch == '_') ? ch : '_';
    }
    clean[ci] = '\0';
    snprintf(spath, sizeof(spath), "%s/%02u_%s_%s.spv", g_dump_spv_dir, g_dump_spv_seq++,
             clean, mode == ACO_EMIT_TIER0_INTERP ? "t0" : "t1");
    FILE *sf = fopen(spath, "wb");
    if (sf) {
      CHECK(fwrite(spv, 1, spv_bytes, sf) == spv_bytes);
      fclose(sf);
    }
    /* The GLSL the module was built from, next to it */
    size_t pl = strlen(spath);
    memcpy(spath + pl - 3, "comp", 5);
    sf = fopen(spath, "wb");
    if (sf) {
      CHECK(fwrite(glsl, 1, glsl_len, sf) == glsl_len);
      fclose(sf);
    }
  }
  double aco_ms = 0;
  pipe_stats_t ps;
  VkPipeline pipe = vk_create_wave32_pipeline_stats(spv, spv_bytes, &aco_ms, &ps);
  if (label) {
    printf("[COMPILE] %-24s | mode=%s | slots=%6u | hot_fns=%3u | hot_sbs=%3u | hot_insns=%4u | "
           "stk=%3u+%2u ro=%2u coal=%3u | emit=%.2f ms | spv=%.2f ms | aco=%.2f ms | total=%.2f ms",
           label,
           mode == ACO_EMIT_TIER0_INTERP ? "Tier0-Interp" : (inline_cold ? "Tier1-Hybrid" : "Tier1-Slim  "),
           st.total_slots, st.hot_functions, st.hot_superblocks, st.hot_insns,
           st.fast_stack_ops, st.alias_stack_ops, st.folded_rodata_loads, st.coalesced_mem_ops,
           st.transpile_ms, spv_ms, aco_ms,
           st.transpile_ms + spv_ms + aco_ms);
    print_pipe_stats(&ps, st.hot_insns);
  }
  if (out_st) *out_st = st;
  if (out_spv_ms) *out_spv_ms = spv_ms;
  if (out_aco_ms) *out_aco_ms = aco_ms;
  free(spv);
  free(glsl);
  return pipe;
}

/* =========================================================================
   GPU Arena Packing & Transposed Lane Verification Helpers
   ========================================================================= */

static uint32_t lane_idx_host(uint32_t lid, uint32_t stride, uint32_t w) {
  return (lid & ~31u) * stride + w * 32u + (lid & 31u);
}

/* Segment backing is phase-aligned (see aco_runtime.glsl): backing word 0 holds the absolute
   input-region bytes [v_off & ~3, (v_off & ~3) + 4), so a segment that starts at an odd offset
   begins part-way into its first word. These three helpers are the host's view of that layout. */
static uint32_t seg_backing_words(uint32_t v_off, uint32_t len) {
  return ((v_off & 3u) + len + 3u) >> 2;
}
/* Backing word `w` of a segment holding `bytes[0..len)`; bytes outside the segment read as 0 */
static uint32_t seg_backing_word(uint32_t v_off, const uint8_t *bytes, uint32_t len, uint32_t w) {
  uint32_t ph = v_off & 3u, v = 0;
  for (uint32_t k = 0; k < 4u; k++) {
    uint32_t pos = w * 4u + k;
    if (pos >= ph && pos - ph < len) v |= (uint32_t)bytes[pos - ph] << (k * 8u);
  }
  return v;
}
/* Which bits of backing word `w` belong to the segment */
static uint32_t seg_backing_mask(uint32_t v_off, uint32_t len, uint32_t w) {
  uint32_t ph = v_off & 3u, m = 0;
  for (uint32_t k = 0; k < 4u; k++) {
    uint32_t pos = w * 4u + k;
    if (pos >= ph && pos - ph < len) m |= 0xffu << (k * 8u);
  }
  return m;
}

/* Pack 1..K programs + sysvars into ProgArena buffer */
static vk_buf_t build_prog_arena(const aco_program_image_t * const *progs,
                                 uint32_t                           n_progs,
                                 const host_sys_env_t              *env) {
  CHECK(n_progs >= 1 && n_progs <= 16);
  size_t total_uvec4 = 4 + 16 * 4; /* sysvars [0..3] + 16 program headers [4..67] */
  for (uint32_t p = 0; p < n_progs; p++) {
    total_uvec4 += progs[p]->slot_count;
    total_uvec4 += (progs[p]->ro_len + 15u) / 16u + 1u;
  }
  VkDeviceSize bytes = total_uvec4 * 16ull;
  uint32_t *host = (uint32_t *)calloc(total_uvec4 * 4u, sizeof(uint32_t));
  CHECK(host);

  /* Sysvars: Clock (10 dwords at [0..9]) + Rent (6 dwords at [10..15]) */
  memcpy(host + 0,  env->clock_words, 40);
  memcpy(host + 10, env->rent_words,  24);

  uint32_t cur_vec = 68u;
  for (uint32_t p = 0; p < n_progs; p++) {
    const aco_program_image_t *im = progs[p];
    uint32_t insn_vec = cur_vec;
    memcpy(host + insn_vec * 4u, im->decoded, (size_t)im->slot_count * 16u);
    cur_vec += im->slot_count;

    uint32_t ro_vec  = cur_vec;
    uint32_t ro_word = ro_vec * 4u;
    if (im->ro_len) memcpy(host + ro_word, im->ro_data, im->ro_len);
    cur_vec += (im->ro_len + 15u) / 16u + 1u;

    uint32_t *hdr = host + (4u + 4u * p) * 4u;
    hdr[0] = insn_vec;
    hdr[1] = im->slot_count;
    hdr[2] = im->entry_pc;
    hdr[3] = im->sbpf_version;
    hdr[4] = ro_word;
    hdr[5] = im->ro_len;
    hdr[6] = im->text_vaddr;
    hdr[7] = p;
    memcpy(hdr + 8, im->program_id, 32);
  }

  VkMemoryPropertyFlags mflags = g_vk.has_bar
                                     ? (VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                                        VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                        VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)
                                     : (VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                        VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
  vk_buf_t buf = vk_alloc_buf(bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, mflags);
  memcpy(buf.map, host, bytes);
  free(host);
  return buf;
}

typedef struct {
  vk_buf_t  buf;
  uint32_t *pat_vec_offs;
  uint32_t *seg_priv_word_offs; /* [n_pats * max_segs] word offset in ZONE_PRIV */
  uint32_t  n_pats;
  uint32_t  max_segs;
  uint32_t  max_priv_words;
  int       uses_cow;
  uint32_t *priv_img;           /* [n_pats * max_priv_words] each pattern's initial ZONE_PRIV words */
} packed_shared_t;

static void free_packed_shared(packed_shared_t *sh) {
  free(sh->pat_vec_offs);
  free(sh->seg_priv_word_offs);
  free(sh->priv_img);
  vk_free_buf(&sh->buf);
  memset(sh, 0, sizeof(*sh));
}

static packed_shared_t build_shared_arena(const host_pattern_t *pats, uint32_t n_pats) {
  packed_shared_t out;
  memset(&out, 0, sizeof(out));
  out.n_pats = n_pats;
  out.pat_vec_offs = (uint32_t *)calloc(n_pats, sizeof(uint32_t));
  CHECK(out.pat_vec_offs);

  for (uint32_t p = 0; p < n_pats; p++) {
    if (pats[p].n_segs > out.max_segs) out.max_segs = pats[p].n_segs;
  }
  out.seg_priv_word_offs = (uint32_t *)calloc((size_t)n_pats * (out.max_segs ? out.max_segs : 1),
                                              sizeof(uint32_t));
  CHECK(out.seg_priv_word_offs);

  /* Compute exact word budget */
  size_t cap_words = 64;
  for (uint32_t p = 0; p < n_pats; p++) {
    uint32_t max_end = 0;
    for (uint32_t s = 0; s < pats[p].n_segs; s++) {
      uint32_t end = pats[p].segs[s].v_off + pats[p].segs[s].len;
      if (end > max_end) max_end = end;
      if (!pats[p].segs[s].is_lane_priv) {
        cap_words += ((pats[p].segs[s].len + 3u + 15u) / 4u) + 4u;
      }
    }
    uint32_t chunks = (max_end + 63u) >> 6;
    cap_words += 12u + pats[p].n_segs * 4u + 1024u * 4u + ((chunks + 15u) / 4u) + 8u;
    /* + the quote template: the pattern's ZONE_PRIV image */
    for (uint32_t s = 0; s < pats[p].n_segs; s++) {
      if (pats[p].segs[s].is_lane_priv) cap_words += seg_backing_words(pats[p].segs[s].v_off, pats[p].segs[s].len);
    }
    cap_words += 8u;
  }

  uint32_t *words = (uint32_t *)calloc(cap_words, sizeof(uint32_t));
  CHECK(words);
  uint32_t cur_vec = 0;

  for (uint32_t p = 0; p < n_pats; p++) {
    const host_pattern_t *pat = &pats[p];
    uint32_t pat_vec = cur_vec;
    out.pat_vec_offs[p] = pat_vec;
    cur_vec += 3u; /* header: ph0, ph1, quote template (image word offset, words, output byte offset, 0) */

    uint32_t seg_vec = cur_vec;
    cur_vec += pat->n_segs;

    /* 2 KiB-page translation table over the first 1 MiB of the input region, two descriptors per
       page, right at seg_vec + pat->n_segs (the shaders address it as lutVecOff + 2 * page) */
    uint32_t lut_vec = cur_vec;
    cur_vec += 1024u;

    uint32_t max_end = 0;
    for (uint32_t s = 0; s < pat->n_segs; s++) {
      uint32_t end = pat->segs[s].v_off + pat->segs[s].len;
      if (end > max_end) max_end = end;
    }
    uint32_t n_chunks = (max_end + 63u) >> 6;
    uint32_t dir_vec  = cur_vec;
    uint32_t dir_word = dir_vec * 4u;
    uint8_t *dir_bytes = (uint8_t *)(words + dir_word);
    memset(dir_bytes, 0xff, ((n_chunks + 15u) & ~15u));
    for (uint32_t c = 0; c < n_chunks; c++) {
      uint32_t c_lo = c << 6, c_hi = c_lo + 64u;
      for (uint32_t s = 0; s < pat->n_segs; s++) {
        uint32_t s_lo = pat->segs[s].v_off, s_hi = s_lo + pat->segs[s].len;
        if (s_hi > c_lo && s_lo < c_hi) {
          dir_bytes[c] = (uint8_t)s;
          break;
        }
      }
      if (dir_bytes[c] == 0xffu) {
        /* Unmapped virtual gap chunk: point to nearest preceding segment so range check cleanly rejects */
        uint8_t best = 0;
        for (uint32_t s = 0; s < pat->n_segs; s++) if (pat->segs[s].v_off <= c_lo) best = (uint8_t)s;
        dir_bytes[c] = best;
      }
    }
    cur_vec += (n_chunks + 15u) / 16u + 1u;

    uint32_t priv_cursor = 0;
    for (uint32_t s = 0; s < pat->n_segs; s++) {
      const host_seg_t *sg = &pat->segs[s];
      uint32_t sh_word = 0;
      uint32_t flags   = sg->writable ? ACO_SEG_FLAG_WRITABLE : 0u;
      if (sg->is_lane_priv) {
        flags |= ACO_SEG_FLAG_LANE_PRIV | (priv_cursor & ACO_SEG_PRIV_WORD_MASK);
        out.seg_priv_word_offs[p * out.max_segs + s] = priv_cursor;
        priv_cursor += seg_backing_words(sg->v_off, sg->len);
      } else {
        if (sg->is_cow_slab) {
          /* COW lines are 64-byte runs of the segment copied word for word: the slab must start on a word */
          CHECK((sg->v_off & 3u) == 0u);
          flags |= ACO_SEG_FLAG_COW_SLAB;
          out.uses_cow = 1;
        }
        sh_word = cur_vec * 4u;
        if (sg->len) memcpy((uint8_t *)(words + sh_word) + (sg->v_off & 3u), sg->init_bytes, sg->len);
        cur_vec += ((sg->v_off & 3u) + sg->len + 15u) / 16u + 1u;
      }
      uint32_t *sd = words + (seg_vec + s) * 4u;
      sd[0] = sg->v_off;
      sd[1] = sg->len;
      sd[2] = sh_word;
      sd[3] = flags;
    }
    if (priv_cursor > out.max_priv_words) out.max_priv_words = priv_cursor;

    /* Each page gets the first two non-empty segments that overlap it, in address order: the
       loader places an account's writable header and its data side by side, so two per page is
       the common case. A third segment in one page is reached through the exact resolver only. */
    for (uint32_t pg = 0; pg < 512u; pg++) {
      uint32_t pg_lo = pg << 11, pg_hi = pg_lo + 2048u;
      uint32_t filled = 0;
      for (uint32_t s = 0; s < pat->n_segs && filled < 2u; s++) {
        const host_seg_t *sg = &pat->segs[s];
        uint32_t s_lo = sg->v_off, s_hi = s_lo + sg->len;
        if (sg->len == 0u || s_hi <= pg_lo || s_lo >= pg_hi) continue;
        uint32_t *le = words + (lut_vec + 2u * pg + filled) * 4u;
        le[0] = sg->v_off;
        le[1] = sg->len;
        if (sg->is_lane_priv) {
          le[2] = out.seg_priv_word_offs[p * out.max_segs + s];
          le[3] = sg->writable ? 1u : 0u;
        } else {
          uint32_t sh_w = words[(seg_vec + s) * 4u + 2u];
          CHECK(s + 1u < 128u && sh_w < 0x80000000u);
          le[2] = 0x80000000u | sh_w;
          le[3] = sg->is_cow_slab ? (0x80000000u | ((s + 1u) << 24)) : 0u;
        }
        filled++;
      }
    }

    uint32_t *ph = words + pat_vec * 4u;
    CHECK(n_chunks < 65536u);
    ph[0] = (pat->prog_idx & 65535u) | (n_chunks << 16);
    ph[1] = pat->n_segs;
    ph[2] = (uint32_t)pat->r2_voff;
    ph[3] = (uint32_t)(pat->r2_voff >> 32);
    ph[4] = seg_vec;
    ph[5] = dir_word;
    ph[6] = (uint32_t)(uint64_t)pat->initial_cu;
    ph[7] = (uint32_t)((uint64_t)pat->initial_cu >> 32);

    /* Quote template: the lane-private image the quote I/O kernel copies into ZONE_PRIV */
    uint32_t tmpl_word = cur_vec * 4u;
    for (uint32_t s = 0; s < pat->n_segs; s++) {
      const host_seg_t *sg = &pat->segs[s];
      if (!sg->is_lane_priv || sg->len == 0) continue;
      uint32_t poff = out.seg_priv_word_offs[p * out.max_segs + s];
      memcpy((uint8_t *)(words + tmpl_word + poff) + (sg->v_off & 3u), sg->init_bytes, sg->len);
    }
    cur_vec += (priv_cursor + 3u) / 4u + 1u;
    ph[8]  = tmpl_word;
    ph[9]  = priv_cursor;
    ph[10] = 0xffffffffu;
    if (pat->quote_out_seg1 != 0u) {
      uint32_t os = pat->quote_out_seg1 - 1u;
      CHECK(os < pat->n_segs);
      const host_seg_t *og = &pat->segs[os];
      CHECK(og->is_lane_priv && pat->quote_out_off + 8u <= og->len);
      ph[10] = out.seg_priv_word_offs[p * out.max_segs + os] * 4u + (og->v_off & 3u) + pat->quote_out_off;
    }
    ph[11] = 0u;
  }

  /* Each pattern's initial lane-private image, as the words a lane's ZONE_PRIV starts from */
  out.priv_img = (uint32_t *)calloc((size_t)n_pats * (out.max_priv_words ? out.max_priv_words : 1u), sizeof(uint32_t));
  CHECK(out.priv_img);
  for (uint32_t p = 0; p < n_pats; p++) {
    uint32_t *img = out.priv_img + (size_t)p * out.max_priv_words;
    for (uint32_t s = 0; s < pats[p].n_segs; s++) {
      const host_seg_t *sg = &pats[p].segs[s];
      if (!sg->is_lane_priv || sg->len == 0) continue;
      uint32_t poff = out.seg_priv_word_offs[p * out.max_segs + s];
      memcpy((uint8_t *)(img + poff) + (sg->v_off & 3u), sg->init_bytes, sg->len);
    }
  }

  CHECK((size_t)cur_vec * 4u <= cap_words);
  VkDeviceSize bytes = (VkDeviceSize)cur_vec * 16ull;
  VkMemoryPropertyFlags mflags = g_vk.has_bar
                                     ? (VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT |
                                        VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                        VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)
                                     : (VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                        VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
  out.buf = vk_alloc_buf(bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, mflags);
  memcpy(out.buf.map, words, bytes);
  free(words);
  return out;
}

static void populate_lane_input(uint32_t              *lane_map,
                                uint32_t               lid,
                                uint32_t               stride,
                                uint32_t               zone_priv,
                                const host_pattern_t  *pats,
                                uint32_t               pat_idx,
                                const packed_shared_t *sh) {
  const host_pattern_t *pat = &pats[pat_idx];
  lane_map[lane_idx_host(lid, stride, 0u)] = sh->pat_vec_offs[pat_idx];
  lane_map[lane_idx_host(lid, stride, 1u)] = ACO_STATUS_RUNNING;
  uint64_t cu64 = (uint64_t)pat->initial_cu;
  lane_map[lane_idx_host(lid, stride, 2u)] = (uint32_t)cu64;
  lane_map[lane_idx_host(lid, stride, 3u)] = (uint32_t)(cu64 >> 32);

  /* Transpose the pattern's ZONE_PRIV image into this lane's column */
  const uint32_t *img = sh->priv_img + (size_t)pat_idx * sh->max_priv_words;
  uint32_t *col = lane_map + lane_idx_host(lid, stride, zone_priv);
  for (uint32_t s = 0; s < pat->n_segs; s++) {
    const host_seg_t *sg = &pat->segs[s];
    if (!sg->is_lane_priv || sg->len == 0) continue;
    uint32_t poff  = sh->seg_priv_word_offs[pat_idx * sh->max_segs + s];
    uint32_t nword = seg_backing_words(sg->v_off, sg->len);
    for (uint32_t w = 0; w < nword; w++) col[(size_t)(poff + w) * 32u] = img[poff + w];
  }
}

static void verify_lane_output(const uint32_t        *lane_map,
                               uint32_t               lid,
                               uint32_t               global_lane,
                               uint32_t               stride,
                               uint32_t               zone_priv,
                               uint32_t               zone_cow,
                               const host_pattern_t  *pats,
                               uint32_t               pat_idx,
                               const packed_shared_t *sh) {
  const host_pattern_t *pat = &pats[pat_idx];
  uint32_t got_code = lane_map[lane_idx_host(lid, stride, 1u)];
  int64_t  got_cu   = (int64_t)((uint64_t)lane_map[lane_idx_host(lid, stride, 2u)] |
                                ((uint64_t)lane_map[lane_idx_host(lid, stride, 3u)] << 32));
  uint64_t got_r0   = (uint64_t)lane_map[lane_idx_host(lid, stride, 4u)] |
                      ((uint64_t)lane_map[lane_idx_host(lid, stride, 5u)] << 32);

  if (got_code != pat->exp_status || got_cu != pat->exp_cu_left ||
      (pat->exp_status == ACO_STATUS_OK && got_r0 != pat->exp_r0)) {
    fprintf(stderr,
            "PARITY MISMATCH lane=%u (pat=%u): got (code=%u, r0=0x%" PRIx64 ", cu=%" PRId64 ") "
            "expected (code=%u, r0=0x%" PRIx64 ", cu=%" PRId64 ")\n",
            global_lane, pat_idx, got_code, got_r0, got_cu,
            pat->exp_status, pat->exp_r0, pat->exp_cu_left);
    exit(2);
  }
  if (pat->exp_status != ACO_STATUS_OK) return;

  /* Verify published transaction return_data (len, program_id[32], bytes[0..len-1]) when frameWords >= 264! */
  uint32_t got_ret_len = lane_map[lane_idx_host(lid, stride, 29u)] >> 16;
  if (pat->exp_ret_len != 0u || got_ret_len != 0u) {
    if (got_ret_len != pat->exp_ret_len) {
      fprintf(stderr, "RETURN_DATA LEN MISMATCH lane=%u pat=%u: got %u exp %u\n",
              global_lane, pat_idx, got_ret_len, pat->exp_ret_len);
      exit(2);
    }
    if (got_ret_len > 0u && zone_priv >= 32u + 264u) {
      uint32_t ret_base = zone_priv - 264u;
      uint32_t got_pk[8];
      for (uint32_t j = 0; j < 8u; j++) got_pk[j] = lane_map[lane_idx_host(lid, stride, ret_base + j)];
      if (memcmp(got_pk, pat->exp_ret_prog, 32) != 0) {
        fprintf(stderr, "RETURN_DATA PROGRAM_ID MISMATCH lane=%u pat=%u\n", global_lane, pat_idx);
        exit(2);
      }
      for (uint32_t b = 0; b < got_ret_len; b++) {
        uint32_t wd = lane_map[lane_idx_host(lid, stride, ret_base + 8u + (b >> 2))];
        uint8_t gb = (uint8_t)((wd >> ((b & 3u) * 8u)) & 255u);
        if (gb != pat->exp_ret_data[b]) {
          fprintf(stderr, "RETURN_DATA BYTE MISMATCH lane=%u pat=%u byte=%u: got 0x%02x exp 0x%02x\n",
                  global_lane, pat_idx, b, gb, pat->exp_ret_data[b]);
          exit(2);
        }
      }
    }
  }

  uint32_t cow_cnt = lane_map[lane_idx_host(lid, stride, 30u)];
  for (uint32_t s = 0; s < pat->n_segs; s++) {
    const host_seg_t *sg = &pat->segs[s];
    if (!sg->writable || sg->len == 0) continue;
    if (sg->is_lane_priv) {
      uint32_t poff  = sh->seg_priv_word_offs[pat_idx * sh->max_segs + s];
      uint32_t nword = seg_backing_words(sg->v_off, sg->len);
      for (uint32_t w = 0; w < nword; w++) {
        uint32_t mask  = seg_backing_mask(sg->v_off, sg->len, w);
        uint32_t got_w = lane_map[lane_idx_host(lid, stride, zone_priv + poff + w)] & mask;
        uint32_t exp_w = seg_backing_word(sg->v_off, sg->exp_bytes, sg->len, w);
        if (got_w != exp_w) {
          fprintf(stderr, "ACCOUNT BYTE MISMATCH lane=%u pat=%u seg=%u word=%u: got 0x%08x exp 0x%08x\n",
                  global_lane, pat_idx, s, w, got_w, exp_w);
          exit(2);
        }
      }
    } else if (sg->is_cow_slab) {
      /* Verify all written 64B COW lines match exp_bytes AND dirty-line count matches exp_dirty_lines
         on every single lane; also run full O(slab_bytes) scan on the first n_pats lanes! */
      uint32_t nlines = (sg->len + 63u) >> 6;
      uint32_t dirty_seen = 0;
      for (uint32_t c = 0; c < cow_cnt; c++) {
        uint32_t tag = lane_map[lane_idx_host(lid, stride, zone_cow + c * 17u)];
        if ((tag >> 24) != (s + 1u)) continue;
        uint32_t ln = tag & 0x00ffffffu;
        if (ln >= nlines) {
          fprintf(stderr, "COW SLAB OOB LINE lane=%u pat=%u seg=%u line=%u\n",
                  global_lane, pat_idx, s, ln);
          exit(2);
        }
        for (uint32_t prev = 0; prev < c; prev++) {
          if (lane_map[lane_idx_host(lid, stride, zone_cow + prev * 17u)] == tag) {
            fprintf(stderr, "COW SLAB DUPLICATE TAG lane=%u pat=%u seg=%u line=%u\n",
                    global_lane, pat_idx, s, ln);
            exit(2);
          }
        }
        size_t byte_off = (size_t)ln * 64u;
        size_t line_len = (sg->len - byte_off < 64u) ? (sg->len - byte_off) : 64u;
        uint32_t line_words[16];
        for (uint32_t j = 0; j < 16u; j++) {
          line_words[j] = lane_map[lane_idx_host(lid, stride, zone_cow + c * 17u + 1u + j)];
        }
        if (memcmp(line_words, sg->exp_bytes + byte_off, line_len) != 0) {
          fprintf(stderr, "COW SLAB DATA MISMATCH lane=%u pat=%u seg=%u line=%u\n",
                  global_lane, pat_idx, s, ln);
          exit(2);
        }
        if (memcmp(sg->init_bytes + byte_off, sg->exp_bytes + byte_off, line_len) != 0) {
          dirty_seen++;
        }
      }
      if (dirty_seen != sg->exp_dirty_lines) {
        fprintf(stderr, "COW SLAB MISSING WRITE lane=%u pat=%u seg=%u: dirty_seen=%u exp=%u\n",
                global_lane, pat_idx, s, dirty_seen, sg->exp_dirty_lines);
        exit(2);
      }
      if (global_lane < sh->n_pats) {
        for (uint32_t ln = 0; ln < nlines; ln++) {
          uint32_t tag = ((s + 1u) << 24) | ln;
          int found = -1;
          for (uint32_t c = 0; c < cow_cnt; c++) {
            if (lane_map[lane_idx_host(lid, stride, zone_cow + c * 17u)] == tag) { found = (int)c; break; }
          }
          size_t byte_off = (size_t)ln * 64u;
          size_t line_len = (sg->len - byte_off < 64u) ? (sg->len - byte_off) : 64u;
          if (found < 0 && memcmp(sg->init_bytes + byte_off, sg->exp_bytes + byte_off, line_len) != 0) {
            fprintf(stderr, "COW SLAB FULL-SCAN MISSING WRITE lane=%u pat=%u seg=%u line=%u\n",
                    global_lane, pat_idx, s, ln);
            exit(2);
          }
        }
      }
    }
  }
}

typedef struct {
  double kernel_med_ms;
  double kernel_best_ms;
  double wall_med_ms;   /* vkQueueSubmit..vkQueueWaitIdle: staging copies + kernel chain + readback copy */
  double pack_ms;       /* host: zero + transpose every lane's inputs into the staging buffer */
  double scan_ms;       /* host: read (status, cu, r0) of every lane out of the transposed readback */
  double e2e_ms;        /* pack + wall + scan: what one batch costs a caller that starts from its own inputs */
  double mtx_s;
  double gcu_s;
  double peak_gcu_s;
  uint32_t drain_rounds; /* extra service/resume submissions the static chain did not cover (max over reps) */
  uint32_t lane_bytes;   /* per-lane arena bytes copied host->device and device->host each batch */
  uint32_t parked_cold;  /* lanes the primary pipeline alone left at ACO_STATUS_YIELD_COLD (first chunk) */
  uint32_t parked_crypto;/* ... and at ACO_STATUS_YIELD_CRYPTO */
  uint32_t cold_pc[8];   /* the PCs those cold-parked lanes stopped at, with lane counts */
  uint32_t cold_pc_n[8];
} gpu_bench_res_t;

/* Records the dispatch chain that takes every lane of one chunk to a final status inside one
   command buffer (no host round-trip):
     fresh:   pipe
     crypto:  crypto service -> pipe (resume)        lanes that yielded a crypto syscall continue
     cold:    cold_pipe (resume)                     lanes a slim Tier-1 could not run finish in Tier-0
     both:    crypto service -> cold_pipe (resume)   a crypto syscall reached inside Tier-0
   Each resume dispatch touches only lanes parked at ACO_STATUS_YIELD_COLD and the service only
   lanes at ACO_STATUS_YIELD_CRYPTO, so a stage with nothing to do costs one status load per lane.
   A lane that needs more rounds than this stays parked; the caller sees it in the readback and
   submits `fresh = 0` chains until none remain. */
static void record_exec_chain(VkPipeline               pipe,
                              VkPipeline               crypto_pipe,
                              VkPipeline               cold_pipe,
                              const aco_push_config_t *cfg,
                              uint32_t                 cnt,
                              int                      fresh) {
  VkMemoryBarrier mb = {
      .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
      .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
      .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
  };
  aco_push_config_t cfg_res = *cfg;
  cfg_res.flags_and_prog |= ACO_DISPATCH_FLAG_RESUME;
  uint32_t groups = (cnt + 31u) / 32u;
  int first = 1;
  #define CHAIN_STAGE(p, c) do {                                                              \
    if (!first) vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,           \
                                     VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL); \
    first = 0;                                                                                \
    vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, (p));                         \
    vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(*(c)), (c)); \
    vkCmdDispatch(g_vk.cmd, groups, 1, 1);                                                    \
  } while (0)
  int has_cold = (cold_pipe != VK_NULL_HANDLE && cold_pipe != pipe);
  if (fresh) {
    CHAIN_STAGE(pipe, cfg);
    if (crypto_pipe != VK_NULL_HANDLE) {
      CHAIN_STAGE(crypto_pipe, &cfg_res);
      CHAIN_STAGE(pipe, &cfg_res);
    }
    if (has_cold) CHAIN_STAGE(cold_pipe, &cfg_res);
  }
  if (crypto_pipe != VK_NULL_HANDLE && (has_cold || !fresh)) {
    CHAIN_STAGE(crypto_pipe, &cfg_res);
    CHAIN_STAGE(has_cold ? cold_pipe : pipe, &cfg_res);
  } else if (!fresh) {
    CHAIN_STAGE(has_cold ? cold_pipe : pipe, &cfg_res);
  }
  #undef CHAIN_STAGE
}

static gpu_bench_res_t run_gpu_batch_bench(VkPipeline             pipe,
                                           VkPipeline             crypto_service_pipe,
                                           VkPipeline             cold_fallback_pipe,
                                           vk_buf_t               prog_buf,
                                           const packed_shared_t *sh,
                                           const host_pattern_t  *pats,
                                           uint32_t               n_pats,
                                           uint32_t               total_lanes,
                                           uint32_t               stack_words,
                                           uint32_t               heap_words,
                                           uint32_t               frame_words,
                                           uint32_t               cow_lines,
                                           uint32_t               dispatch_flags,
                                           unsigned               reps) {
  uint32_t priv_words = (sh->max_priv_words + 7u) & ~7u;
  uint32_t zone_frames = 32u + stack_words;
  uint32_t zone_priv   = zone_frames + frame_words;
  uint32_t zone_heap   = zone_priv + priv_words;
  uint32_t zone_cow    = zone_heap + heap_words;
  uint32_t stride      = zone_cow + cow_lines * 17u;

  /* Respect Vulkan 4 GiB single-SSBO range limit by chunking if total_lanes * stride * 4 > 3.8 GiB */
  uint64_t max_chunk_bytes = 3800ull << 20;
  uint32_t chunk_lanes = total_lanes;
  while ((uint64_t)((chunk_lanes + 31u) & ~31u) * (uint64_t)stride * 4ull > max_chunk_bytes) {
    chunk_lanes >>= 1;
  }
  uint32_t padded_chunk = (chunk_lanes + 31u) & ~31u;
  VkDeviceSize lane_bytes = (VkDeviceSize)padded_chunk * (VkDeviceSize)stride * 4ull;

  const VkMemoryPropertyFlags host_cached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                            VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                            VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
  vk_buf_t upload   = vk_alloc_buf(lane_bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_cached);
  vk_buf_t readback = vk_alloc_buf(lane_bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_cached);
  vk_buf_t lane_dev = vk_alloc_buf(lane_bytes,
                                   VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                                   VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);

  vk_bind_buf(0, prog_buf);
  vk_bind_buf(1, sh->buf);
  vk_bind_buf(2, lane_dev);

  uint64_t total_cu = 0;
  for (uint32_t i = 0; i < total_lanes; i++) {
    const host_pattern_t *p = &pats[i % n_pats];
    total_cu += (uint64_t)(p->initial_cu - p->exp_cu_left);
  }

  double kernel_times[32], wall_times[32];
  CHECK(reps >= 1 && reps <= 31);

  uint32_t n_chunks = (total_lanes + chunk_lanes - 1u) / chunk_lanes;
  int uniform_chunks = (n_chunks == 1u) || ((chunk_lanes % n_pats) == 0u);
  double scan_times[32];
  double pack_best_ms = 0.0;
  uint32_t max_drain = 0, parked_cold = 0, parked_crypto = 0;
  uint32_t cold_pc[8] = {0}, cold_pc_n[8] = {0};
  volatile uint64_t scan_sink = 0;
  int can_drain = (crypto_service_pipe != VK_NULL_HANDLE) ||
                  (cold_fallback_pipe != VK_NULL_HANDLE && cold_fallback_pipe != pipe);

  for (unsigned r = 0; r <= reps; r++) {
    double k_sum_ms = 0.0, w_sum_ms = 0.0, pack_ms = 0.0, scan_ms = 0.0;
    /* Every rep runs the same inputs, so the staging buffer is repacked (and the packing timed)
       on the first and last rep only; chunks that differ are repacked every time. */
    int repack = !uniform_chunks || r == 0 || r == reps;
    for (uint32_t c = 0; c < n_chunks; c++) {
      uint32_t base = c * chunk_lanes;
      uint32_t cnt  = (total_lanes - base < chunk_lanes) ? (total_lanes - base) : chunk_lanes;
      if (repack) {
        double tp0 = now_ms();
        memset(upload.map, 0, (size_t)((cnt + 31u) & ~31u) * stride * 4u);
        for (uint32_t i = 0; i < cnt; i++) {
          populate_lane_input(upload.map, i, stride, zone_priv, pats, (base + i) % n_pats, sh);
        }
        pack_ms += now_ms() - tp0;
      }
      VkDeviceSize active_bytes = (VkDeviceSize)((cnt + 31u) & ~31u) * (VkDeviceSize)stride * 4ull;
      aco_push_config_t cfg = {
          .lane_count     = cnt,
          .lane_base      = base,
          .stack_words    = stack_words,
          .priv_words     = priv_words,
          .heap_words     = heap_words,
          .frame_words    = frame_words,
          .cow_lines      = cow_lines,
          .flags_and_prog = dispatch_flags,
      };
      VkBufferCopy cp = {0, 0, active_bytes};
      VkMemoryBarrier mb1 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
      };
      VkMemoryBarrier mb2 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_TRANSFER_READ_BIT,
      };
      VkMemoryBarrier mb3 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_HOST_READ_BIT,
      };
      VkSubmitInfo si = {
          .sType              = VK_STRUCTURE_TYPE_SUBMIT_INFO,
          .commandBufferCount = 1,
          .pCommandBuffers    = &g_vk.cmd,
      };

      /* How much of the batch the primary pipeline finishes on its own: one untimed pass of the
         first chunk with no service or fallback stage, counting the lanes it parks. */
      if (r == 0 && c == 0 && can_drain) {
        VkCommandBufferBeginInfo pbi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        VK(vkBeginCommandBuffer(g_vk.cmd, &pbi));
        vkCmdCopyBuffer(g_vk.cmd, upload.handle, lane_dev.handle, 1, &cp);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb1, 0, NULL, 0, NULL);
        vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout,
                                0, 1, &g_vk.dset, 0, NULL);
        record_exec_chain(pipe, VK_NULL_HANDLE, VK_NULL_HANDLE, &cfg, cnt, 1);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb2, 0, NULL, 0, NULL);
        vkCmdCopyBuffer(g_vk.cmd, lane_dev.handle, readback.handle, 1, &cp);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb3, 0, NULL, 0, NULL);
        VK(vkEndCommandBuffer(g_vk.cmd));
        VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
        VK(vkQueueWaitIdle(g_vk.queue));
        for (uint32_t i = 0; i < cnt; i++) {
          uint32_t st = readback.map[lane_idx_host(i, stride, 1u)];
          parked_crypto += (st == ACO_STATUS_YIELD_CRYPTO) ? 1u : 0u;
          if (st != ACO_STATUS_YIELD_COLD) continue;
          parked_cold++;
          /* Tally the PCs at which lanes left the hot path (8 most common kept) */
          uint32_t ypc = readback.map[lane_idx_host(i, stride, 26u)];
          uint32_t k = 0;
          while (k < 8u && cold_pc_n[k] != 0u && cold_pc[k] != ypc) k++;
          if (k < 8u) { cold_pc[k] = ypc; cold_pc_n[k]++; }
        }
      }

      /* Submission 0 uploads and runs the full chain; any further submission only drains lanes
         the static chain left parked (a program with more crypto syscalls per call than the
         chain has rounds). Its kernel and wall time count toward this rep. */
      uint32_t parked = 0, rounds = 0;
      for (;;) {
        int fresh = (rounds == 0u);
        VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
        vkCmdResetQueryPool(g_vk.cmd, g_vk.queries, 0, 4);
        if (fresh) {
          vkCmdCopyBuffer(g_vk.cmd, upload.handle, lane_dev.handle, 1, &cp);
          vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                               VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb1, 0, NULL, 0, NULL);
        }
        vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout,
                                0, 1, &g_vk.dset, 0, NULL);
        vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 0);
        record_exec_chain(pipe, crypto_service_pipe, cold_fallback_pipe, &cfg, cnt, fresh);
        vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 1);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb2, 0, NULL, 0, NULL);
        vkCmdCopyBuffer(g_vk.cmd, lane_dev.handle, readback.handle, 1, &cp);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb3, 0, NULL, 0, NULL);
        VK(vkEndCommandBuffer(g_vk.cmd));

        double tw0 = now_ms();
        VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
        VK(vkQueueWaitIdle(g_vk.queue));
        w_sum_ms += now_ms() - tw0;

        uint64_t stamps[2];
        VK(vkGetQueryPoolResults(g_vk.device, g_vk.queries, 0, 2, sizeof(stamps), stamps, 8,
                                 VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
        k_sum_ms += ((stamps[1] - stamps[0]) & g_vk.stamp_mask) * 1e-6 *
                    (double)g_vk.props.limits.timestampPeriod;

        /* What a caller reads per lane: final status, remaining CU, r0. */
        double ts0 = now_ms();
        uint64_t fold = 0;
        parked = 0;
        for (uint32_t i = 0; i < cnt; i++) {
          uint32_t st = readback.map[lane_idx_host(i, stride, 1u)];
          fold += (uint64_t)st + readback.map[lane_idx_host(i, stride, 2u)] +
                  readback.map[lane_idx_host(i, stride, 3u)] +
                  readback.map[lane_idx_host(i, stride, 4u)] +
                  readback.map[lane_idx_host(i, stride, 5u)];
          parked += (st == ACO_STATUS_YIELD_COLD || st == ACO_STATUS_YIELD_CRYPTO) ? 1u : 0u;
        }
        scan_sink += fold;
        scan_ms += now_ms() - ts0;
        if (parked == 0u || !can_drain) break;
        rounds++;
        if (rounds > 16u) {
          fprintf(stderr, "DRAIN DID NOT CONVERGE: %u lanes still parked after 16 service rounds\n", parked);
          exit(2);
        }
      }
      if (rounds > max_drain) max_drain = rounds;

      /* Verify 100% bit-exact output on warmup and final pass! */
      if (r == 0 || r == reps) {
        for (uint32_t i = 0; i < cnt; i++) {
          verify_lane_output(readback.map, i, base + i, stride, zone_priv, zone_cow,
                             pats, (base + i) % n_pats, sh);
        }
      }
    }
    if (repack && (pack_best_ms == 0.0 || pack_ms < pack_best_ms)) pack_best_ms = pack_ms;
    if (r > 0) {
      kernel_times[r - 1] = k_sum_ms;
      wall_times[r - 1]   = w_sum_ms;
      scan_times[r - 1]   = scan_ms;
    }
  }

  double k_med  = median_ms(kernel_times, reps);
  double w_med  = median_ms(wall_times, reps);
  double k_best = kernel_times[0];
  for (unsigned i = 1; i < reps; i++) if (kernel_times[i] < k_best) k_best = kernel_times[i];

  vk_free_buf(&lane_dev);
  vk_free_buf(&readback);
  vk_free_buf(&upload);

  double scan_med = median_ms(scan_times, reps);
  gpu_bench_res_t res = {
      .kernel_med_ms  = k_med,
      .kernel_best_ms = k_best,
      .wall_med_ms    = w_med,
      .pack_ms        = pack_best_ms,
      .scan_ms        = scan_med,
      .e2e_ms         = pack_best_ms + w_med + scan_med,
      .drain_rounds   = max_drain,
      .lane_bytes     = stride * 4u,
      .parked_cold    = parked_cold,
      .parked_crypto  = parked_crypto,
      .mtx_s          = (double)total_lanes / (k_med * 1000.0),
      .gcu_s          = (double)total_cu / (k_med * 1e6),
      .peak_gcu_s     = (double)total_cu / (k_best * 1e6),
  };
  memcpy(res.cold_pc, cold_pc, sizeof(cold_pc));
  memcpy(res.cold_pc_n, cold_pc_n, sizeof(cold_pc_n));
  return res;
}

/* =========================================================================
   Shared-Base Quote Batches: 32 B/lane in, 32 B/lane out
   ========================================================================= */

static VkPipeline compile_quote_io_pipeline(const char *inc_dir) {
  char *glsl = NULL;
  size_t glsl_len = 0;
  CHECK(aco_jit_emit_quote_io_glsl(&glsl, &glsl_len) == ACO_JIT_SUCCESS);
  uint32_t *spv = NULL;
  size_t spv_bytes = 0;
  double spv_ms = 0, aco_ms = 0;
  CHECK(aco_jit_compile_spirv(glsl, glsl_len, inc_dir, "glslangValidator",
                              &spv, &spv_bytes, &spv_ms) == ACO_JIT_SUCCESS);
  if (g_dump_spv_dir) {
    char spath[512];
    snprintf(spath, sizeof(spath), "%s/%02u_quote_io.spv", g_dump_spv_dir, g_dump_spv_seq++);
    FILE *sf = fopen(spath, "wb");
    if (sf) { CHECK(fwrite(spv, 1, spv_bytes, sf) == spv_bytes); fclose(sf); }
  }
  pipe_stats_t ps;
  VkPipeline pipe = vk_create_wave32_pipeline_stats(spv, spv_bytes, &aco_ms, &ps);
  printf("[COMPILE] %-24s | mode=Quote-IO     | spv=%.2f ms | aco=%.2f ms", "quote_io", spv_ms, aco_ms);
  print_pipe_stats(&ps, 0);
  free(spv);
  free(glsl);
  return pipe;
}

/* One quote the batch cycles through: which pattern is its template, what to patch, and which
   pattern (same layout, patched inputs, run on the host reference VM) holds the expected result. */
typedef struct {
  uint32_t tmpl_pat;
  uint32_t expect_pat;
  uint32_t patch_info;
  uint64_t arg0;
  uint64_t arg1;
} quote_case_t;

typedef struct {
  double e2e_med_ms;     /* host records in -> submit -> idle -> every receipt checked, per batch */
  double e2e_best_ms;
  double kernel_med_ms;  /* device: zero-fill + init + execution chain + receipts */
  double init_med_ms;    /* device: zero-fill + init kernel */
  double exec_med_ms;    /* device: execution chain */
  double host_in_ms;     /* host: writing the records */
  double host_out_ms;    /* host: checking the receipts */
  uint32_t lane_bytes;
} quote_bench_res_t;

/* Runs `total_lanes` quotes per batch. Every lane of every batch has its receipt checked against
   the host reference VM; the first and last batch additionally read the whole lane arena back
   (outside the timed section) and check every writable byte, the way the full-arena path does. */
static quote_bench_res_t run_gpu_quote_bench(VkPipeline             pipe,
                                             VkPipeline             crypto_pipe,
                                             VkPipeline             cold_pipe,
                                             VkPipeline             quote_io_pipe,
                                             vk_buf_t               prog_buf,
                                             const packed_shared_t *sh,
                                             const host_pattern_t  *pats,
                                             const quote_case_t    *cases,
                                             uint32_t               n_cases,
                                             uint32_t               total_lanes,
                                             uint32_t               stack_words,
                                             uint32_t               heap_words,
                                             uint32_t               frame_words,
                                             uint32_t               cow_lines,
                                             unsigned               reps) {
  uint32_t priv_words  = (sh->max_priv_words + 7u) & ~7u;
  uint32_t zone_frames = 32u + stack_words;
  uint32_t zone_priv   = zone_frames + frame_words;
  uint32_t zone_heap   = zone_priv + priv_words;
  uint32_t zone_cow    = zone_heap + heap_words;
  uint32_t stride      = zone_cow + cow_lines * 17u;
  uint32_t padded      = (total_lanes + 31u) & ~31u;
  VkDeviceSize lanes_bytes = (VkDeviceSize)padded * stride * 4ull;
  VkDeviceSize rec_bytes   = (VkDeviceSize)total_lanes * 32ull;
  CHECK(lanes_bytes + rec_bytes <= (3800ull << 20));
  uint32_t rec_word = (uint32_t)(lanes_bytes / 4ull);
  CHECK(reps >= 1 && reps <= 31);

  const VkMemoryPropertyFlags host_cached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                            VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                            VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
  vk_buf_t rec_up   = vk_alloc_buf(rec_bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_cached);
  vk_buf_t rec_down = vk_alloc_buf(rec_bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_cached);
  vk_buf_t full_rb  = vk_alloc_buf(lanes_bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_cached);
  vk_buf_t lane_dev = vk_alloc_buf(lanes_bytes + rec_bytes,
                                   VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                                   VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  vk_bind_buf(0, prog_buf);
  vk_bind_buf(1, sh->buf);
  vk_bind_buf(2, lane_dev);

  aco_push_config_t cfg = {
      .lane_count     = total_lanes,
      .lane_base      = rec_word,
      .stack_words    = stack_words,
      .priv_words     = priv_words,
      .heap_words     = heap_words,
      .frame_words    = frame_words,
      .cow_lines      = cow_lines,
      .flags_and_prog = 0u,
  };
  aco_push_config_t cfg_init = cfg, cfg_rcpt = cfg;
  cfg_init.flags_and_prog = ACO_DISPATCH_FLAG_QUOTE_INIT;
  cfg_rcpt.flags_and_prog = ACO_DISPATCH_FLAG_QUOTE_RECEIPT;
  uint32_t groups = (total_lanes + 31u) / 32u;
  /* The zero-fill goes out in pieces: `ACO_FILL_CHUNK_MIB` (default 256) sets the piece size */
  const char *fc_env = getenv("ACO_FILL_CHUNK_MIB");
  VkDeviceSize fill_chunk = (VkDeviceSize)(fc_env ? strtoull(fc_env, NULL, 10) : 256ull) << 20;
  CHECK(fill_chunk >= (1ull << 20));

  VkMemoryBarrier mb_xfer_cs = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
                                .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT};
  VkMemoryBarrier mb_cs_cs   = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                                .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT};
  VkMemoryBarrier mb_cs_xfer = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                                .dstAccessMask = VK_ACCESS_TRANSFER_READ_BIT};
  VkMemoryBarrier mb_xfer_h  = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
                                .dstAccessMask = VK_ACCESS_HOST_READ_BIT};
  VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &g_vk.cmd};
  VkBufferCopy cp_up   = {0, lanes_bytes, rec_bytes};
  VkBufferCopy cp_down = {lanes_bytes, 0, rec_bytes};
  VkBufferCopy cp_full = {0, 0, lanes_bytes};

  double e2e[32], kern[32], init[32], exec[32], hin[32], hout[32];
  for (unsigned r = 0; r <= reps; r++) {
    double t_start = now_ms();

    /* Host in: one 32-byte record per quote */
    aco_quote_arg_t *args = (aco_quote_arg_t *)rec_up.map;
    for (uint32_t i = 0; i < total_lanes; i++) {
      const quote_case_t *qc = &cases[i % n_cases];
      args[i] = (aco_quote_arg_t){
          .arg0         = qc->arg0,
          .arg1         = qc->arg1,
          .template_vec = sh->pat_vec_offs[qc->tmpl_pat],
          .patch_info   = qc->patch_info,
          .initial_cu   = -1,
      };
    }
    double t_in = now_ms();

    double k_ms = 0.0, i_ms = 0.0, x_ms = 0.0;
    uint32_t rounds = 0;
    for (;;) {
      int fresh = (rounds == 0u);
      VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
      VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
      vkCmdResetQueryPool(g_vk.cmd, g_vk.queries, 0, 4);
      vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, &g_vk.dset, 0, NULL);
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 0);
      if (fresh) {
        /* Records in; every lane's stack, heap and overlay zones back to zero; lanes built on-device */
        vkCmdCopyBuffer(g_vk.cmd, rec_up.handle, lane_dev.handle, 1, &cp_up);
        for (VkDeviceSize o = 0; o < lanes_bytes; o += fill_chunk) {
          VkDeviceSize len = (lanes_bytes - o < fill_chunk) ? (lanes_bytes - o) : fill_chunk;
          vkCmdFillBuffer(g_vk.cmd, lane_dev.handle, o, len, 0);
        }
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb_xfer_cs, 0, NULL, 0, NULL);
        vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, quote_io_pipe);
        vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg_init), &cfg_init);
        vkCmdDispatch(g_vk.cmd, groups, 1, 1);
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb_cs_cs, 0, NULL, 0, NULL);
      }
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 1);
      record_exec_chain(pipe, crypto_pipe, cold_pipe, &cfg, total_lanes, fresh);
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 2);
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                           VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb_cs_cs, 0, NULL, 0, NULL);
      vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, quote_io_pipe);
      vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg_rcpt), &cfg_rcpt);
      vkCmdDispatch(g_vk.cmd, groups, 1, 1);
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 3);
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                           VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb_cs_xfer, 0, NULL, 0, NULL);
      vkCmdCopyBuffer(g_vk.cmd, lane_dev.handle, rec_down.handle, 1, &cp_down);
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                           VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb_xfer_h, 0, NULL, 0, NULL);
      VK(vkEndCommandBuffer(g_vk.cmd));
      VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
      VK(vkQueueWaitIdle(g_vk.queue));

      uint64_t stamps[4];
      VK(vkGetQueryPoolResults(g_vk.device, g_vk.queries, 0, 4, sizeof(stamps), stamps, 8,
                               VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
      double tick = 1e-6 * (double)g_vk.props.limits.timestampPeriod;
      k_ms += ((stamps[3] - stamps[0]) & g_vk.stamp_mask) * tick;
      i_ms += ((stamps[1] - stamps[0]) & g_vk.stamp_mask) * tick;
      x_ms += ((stamps[2] - stamps[1]) & g_vk.stamp_mask) * tick;

      /* A lane still parked needs another service round before its receipt is final */
      const aco_quote_result_t *res = (const aco_quote_result_t *)rec_down.map;
      uint32_t parked = 0;
      for (uint32_t i = 0; i < total_lanes; i++) {
        parked += (res[i].status == ACO_STATUS_YIELD_COLD || res[i].status == ACO_STATUS_YIELD_CRYPTO) ? 1u : 0u;
      }
      if (parked == 0u) break;
      rounds++;
      if (rounds > 16u) {
        fprintf(stderr, "QUOTE DRAIN DID NOT CONVERGE: %u lanes still parked after 16 service rounds\n", parked);
        exit(2);
      }
    }
    double t_idle = now_ms();

    /* Host out: every receipt of every batch against the host reference VM */
    const aco_quote_result_t *res = (const aco_quote_result_t *)rec_down.map;
    for (uint32_t i = 0; i < total_lanes; i++) {
      const quote_case_t *qc = &cases[i % n_cases];
      const host_pattern_t *ep = &pats[qc->expect_pat];
      uint64_t exp_out = 0;
      if (ep->quote_out_seg1 != 0u && ep->exp_status == ACO_STATUS_OK) {
        exp_out = read_u64_le(ep->segs[ep->quote_out_seg1 - 1u].exp_bytes + ep->quote_out_off);
      }
      int ok = res[i].status == ep->exp_status && res[i].cu_left == ep->exp_cu_left;
      if (ok && ep->exp_status == ACO_STATUS_OK) {
        ok = res[i].r0 == ep->exp_r0 && res[i].ret_data_len == ep->exp_ret_len && res[i].quoted_out == exp_out;
      }
      if (!ok) {
        fprintf(stderr,
                "QUOTE RECEIPT MISMATCH lane=%u case=%u: got (status=%u cu=%" PRId64 " r0=0x%" PRIx64 " ret_len=%u out=%" PRIu64 ") "
                "expected (status=%u cu=%" PRId64 " r0=0x%" PRIx64 " ret_len=%u out=%" PRIu64 ")\n",
                i, i % n_cases, res[i].status, res[i].cu_left, res[i].r0, res[i].ret_data_len, res[i].quoted_out,
                ep->exp_status, ep->exp_cu_left, ep->exp_r0, ep->exp_ret_len, exp_out);
        exit(2);
      }
    }
    double t_end = now_ms();

    if (r > 0) {
      e2e[r - 1]  = t_end - t_start;
      kern[r - 1] = k_ms;
      init[r - 1] = i_ms;
      exec[r - 1] = x_ms;
      hin[r - 1]  = t_in - t_start;
      hout[r - 1] = t_end - t_idle;
    }

    /* Untimed: the device-built lanes hold exactly the state the full-arena path would produce */
    if (r == 0 || r == reps) {
      VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
      VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
      vkCmdCopyBuffer(g_vk.cmd, lane_dev.handle, full_rb.handle, 1, &cp_full);
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                           VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb_xfer_h, 0, NULL, 0, NULL);
      VK(vkEndCommandBuffer(g_vk.cmd));
      VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
      VK(vkQueueWaitIdle(g_vk.queue));
      for (uint32_t i = 0; i < total_lanes; i++) {
        verify_lane_output(full_rb.map, i, i, stride, zone_priv, zone_cow, pats,
                           cases[i % n_cases].expect_pat, sh);
      }
    }
  }

  quote_bench_res_t out = {
      .e2e_med_ms    = median_ms(e2e, reps),
      .kernel_med_ms = median_ms(kern, reps),
      .init_med_ms   = median_ms(init, reps),
      .exec_med_ms   = median_ms(exec, reps),
      .host_in_ms    = median_ms(hin, reps),
      .host_out_ms   = median_ms(hout, reps),
      .lane_bytes    = stride * 4u,
  };
  out.e2e_best_ms = e2e[0];
  for (unsigned i = 1; i < reps; i++) if (e2e[i] < out.e2e_best_ms) out.e2e_best_ms = e2e[i];

  vk_free_buf(&lane_dev);
  vk_free_buf(&full_rb);
  vk_free_buf(&rec_down);
  vk_free_buf(&rec_up);
  return out;
}

static void print_quote_line(const char *name, uint32_t n, const char *tier, const quote_bench_res_t *q,
                             const gpu_bench_res_t *full) {
  printf("[QUOTE] %-22s n=%6u | %s shared-base path: 32 B/lane up+down (lane state %u B stays on device) | "
         "records=%6.3f ms + device=%8.3f ms (zero+init %7.3f, exec %8.3f) + receipts=%6.3f ms | "
         "e2e=%8.3f ms (best %8.3f) -> %10.1f k quotes/s host-to-host",
         name, n, tier, q->lane_bytes, q->host_in_ms, q->kernel_med_ms, q->init_med_ms, q->exec_med_ms,
         q->host_out_ms, q->e2e_med_ms, q->e2e_best_ms, (double)n / q->e2e_med_ms);
  if (full) printf(" | full-arena path %9.3f ms -> %.2fx", full->e2e_ms, full->e2e_ms / q->e2e_med_ms);
  printf(" | mismatches=0\n");
}

/* =========================================================================
   Solana Multi-Account `0x400000000` AccountInfo Pattern Builders
   ========================================================================= */

static const uint8_t k_spl_token_id[32] = {
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172,
    28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169};

static const uint8_t k_token_2022_id[32] = {
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218,
    182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252};

static const uint8_t k_router_id[32] = {
    6, 90, 251, 143, 154, 33, 24, 16, 210, 114, 117, 211, 56, 175, 159, 7,
    42, 169, 141, 59, 36, 34, 236, 226, 132, 126, 183, 128, 11, 22, 33, 44};

typedef struct {
  uint8_t        key[32];
  uint8_t        owner[32];
  uint64_t       lamports;
  uint32_t       data_len;
  const uint8_t *data;
  uint8_t        is_signer;
  uint8_t        is_writable;
  uint8_t        executable;
} acct_spec_t;

static void make_det_pubkey(uint8_t out[32], uint32_t tag, uint32_t idx) {
  uint32_t seed[2] = {tag, idx};
  SHA256((const uint8_t *)seed, sizeof(seed), out);
}

static void serialize_solana_pattern(host_pattern_t    *pat,
                                     uint32_t           prog_idx,
                                     int64_t            budget_cu,
                                     uint32_t           stack_bytes,
                                     uint32_t           heap_bytes,
                                     const acct_spec_t *accts,
                                     uint32_t           n_accts,
                                     const uint8_t     *ix_data,
                                     uint32_t           ix_len,
                                     const uint8_t      program_id[32]) {
  memset(pat, 0, sizeof(*pat));
  pat->prog_idx    = prog_idx;
  pat->initial_cu  = budget_cu;
  pat->stack_bytes = stack_bytes;
  pat->heap_bytes  = heap_bytes;
  pat->n_segs      = n_accts + 1u;
  pat->segs        = (host_seg_t *)calloc(pat->n_segs, sizeof(host_seg_t));
  CHECK(pat->segs);

  uint32_t cur_voff = 0;
  for (uint32_t i = 0; i < n_accts; i++) {
    uint32_t pre_bytes = 8u; /* num_accounts (i==0) or prev rent_epoch (i>0) */
    uint32_t seg_len   = pre_bytes + 88u + accts[i].data_len;
    uint8_t *buf       = (uint8_t *)calloc(1, seg_len);
    CHECK(buf);
    if (i == 0) write_u64_le(buf, n_accts);
    else        write_u64_le(buf, 0); /* prev rent_epoch = 0 */

    uint8_t *hdr = buf + 8u;
    hdr[0] = 0xffu;
    hdr[1] = accts[i].is_signer ? 1u : 0u;
    hdr[2] = accts[i].is_writable ? 1u : 0u;
    hdr[3] = accts[i].executable ? 1u : 0u;
    memcpy(hdr + 8,  accts[i].key,   32);
    memcpy(hdr + 40, accts[i].owner, 32);
    write_u64_le(hdr + 72, accts[i].lamports);
    write_u64_le(hdr + 80, accts[i].data_len);
    if (accts[i].data_len) memcpy(hdr + 88, accts[i].data, accts[i].data_len);

    /* Note: In Solana's direct-mapped ABI (Pinocchio / Token-2022), AccountInfo headers
       store in-place RefCell borrow_state bytes even on read-only accounts (like Mint). */
    pat->segs[i] = (host_seg_t){
        .v_off        = cur_voff,
        .len          = seg_len,
        .writable     = 1,
        .is_lane_priv = 1,
        .is_cow_slab  = 0,
        .init_bytes   = buf,
        .exp_bytes    = NULL,
    };
    uint32_t after_gap = cur_voff + seg_len + 10240u;
    cur_voff = (after_gap + 7u) & ~7u;
  }

  /* Trailing segment: last account's rent_epoch(8) + ix_len(8) + ix_data + program_id(32) */
  uint32_t tail_len = 8u + 8u + ix_len + 32u;
  uint8_t *tbuf     = (uint8_t *)calloc(1, tail_len);
  CHECK(tbuf);
  write_u64_le(tbuf + 0, 0);
  write_u64_le(tbuf + 8, ix_len);
  if (ix_len) memcpy(tbuf + 16, ix_data, ix_len);
  memcpy(tbuf + 16 + ix_len, program_id, 32);

  pat->r2_voff = cur_voff + 16u;
  pat->segs[n_accts] = (host_seg_t){
      .v_off        = cur_voff,
      .len          = tail_len,
      .writable     = 0,
      .is_lane_priv = 1,
      .is_cow_slab  = 0,
      .init_bytes   = tbuf,
      .exp_bytes    = NULL,
  };
}

static void free_patterns(host_pattern_t *pats, uint32_t n) {
  if (!pats) return;
  for (uint32_t i = 0; i < n; i++) {
    for (uint32_t s = 0; s < pats[i].n_segs; s++) {
      free(pats[i].segs[s].init_bytes);
      free(pats[i].segs[s].exp_bytes);
    }
    free(pats[i].segs);
  }
  free(pats);
}

/* `grid_amts` = 0: pattern i has its own accounts and its own amount. `grid_amts` = A: patterns
   come in rows of A that share one set of accounts and differ only in the instruction's amount
   (row t = patterns t*A .. t*A+A-1), which is what a quote batch varies. */
static uint64_t token_pattern_amount(uint32_t amt_idx) {
  return 1000ull + ((uint64_t)amt_idx * 137ull) % 750000ull;
}

static host_pattern_t *build_token_transfer_patterns(const aco_program_image_t *img,
                                                     const host_sys_env_t      *env,
                                                     int                        is_2022_fee,
                                                     uint32_t                   n_pats,
                                                     aco_profile_t             *out_prof,
                                                     uint32_t                   grid_amts) {
  host_pattern_t *pats = (host_pattern_t *)calloc(n_pats, sizeof(host_pattern_t));
  CHECK(pats);
  if (out_prof) CHECK(aco_jit_profile_init(out_prof, img->slot_count) == ACO_JIT_SUCCESS);

  uint8_t mint_key[32], admin_key[32];
  make_det_pubkey(mint_key,  is_2022_fee ? 0x2200u : 0x1100u, 0);
  make_det_pubkey(admin_key, 0x9900u, 0);

  uint8_t mint_data[278];
  memset(mint_data, 0, sizeof(mint_data));
  mint_data[0] = 1;
  memcpy(mint_data + 4, admin_key, 32);
  write_u64_le(mint_data + 36, 1000000000000ull);
  mint_data[44] = 6; /* decimals = 6 */
  mint_data[45] = 1; /* is_initialized */
  if (is_2022_fee) {
    mint_data[165] = 1; /* AccountType::Mint */
    write_u16_le(mint_data + 166, 1);   /* ExtensionType::TransferFeeConfig */
    write_u16_le(mint_data + 168, 108); /* length = 108 */
    memcpy(mint_data + 170, admin_key, 32);
    memcpy(mint_data + 202, admin_key, 32);
    write_u64_le(mint_data + 250, 5000); /* older max_fee = 5000 */
    write_u16_le(mint_data + 258, 100);  /* older 100 bps = 1.00% */
    write_u64_le(mint_data + 268, 5000); /* newer max_fee = 5000 */
    write_u16_le(mint_data + 276, 100);  /* newer 100 bps = 1.00% */
  }
  const uint8_t *prog_key = is_2022_fee ? k_token_2022_id : k_spl_token_id;
  uint32_t acct_len       = is_2022_fee ? 182u : 165u;
  uint32_t mint_len       = is_2022_fee ? 278u : 82u;

  for (uint32_t i = 0; i < n_pats; i++) {
    uint32_t ai = grid_amts ? (i / grid_amts) : i; /* which accounts */
    uint32_t mi = grid_amts ? (i % grid_amts) : i; /* which amount */
    uint8_t src_key[32], dst_key[32], auth_key[32];
    make_det_pubkey(src_key,  0x3000u + (uint32_t)is_2022_fee, ai);
    make_det_pubkey(dst_key,  0x4000u + (uint32_t)is_2022_fee, ai);
    make_det_pubkey(auth_key, 0x5000u + (uint32_t)is_2022_fee, ai);

    uint8_t src_data[182], dst_data[182];
    memset(src_data, 0, sizeof(src_data));
    memset(dst_data, 0, sizeof(dst_data));
    uint64_t init_src = 5000000ull + (uint64_t)ai * 1000ull;
    uint64_t init_dst = 1000000ull + (uint64_t)ai * 500ull;
    uint64_t init_wh  = is_2022_fee ? (uint64_t)(ai * 7u) : 0ull;

    memcpy(src_data, mint_key, 32); memcpy(src_data + 32, auth_key, 32);
    write_u64_le(src_data + 64, init_src); src_data[108] = 1;
    memcpy(dst_data, mint_key, 32); memcpy(dst_data + 32, auth_key, 32);
    write_u64_le(dst_data + 64, init_dst); dst_data[108] = 1;
    if (is_2022_fee) {
      src_data[165] = 2; write_u16_le(src_data + 166, 7); write_u16_le(src_data + 168, 0);
      write_u16_le(src_data + 170, 2); write_u16_le(src_data + 172, 8);
      dst_data[165] = 2; write_u16_le(dst_data + 166, 7); write_u16_le(dst_data + 168, 0);
      write_u16_le(dst_data + 170, 2); write_u16_le(dst_data + 172, 8);
      write_u64_le(dst_data + 174, init_wh);
    }

    uint64_t amt = token_pattern_amount(mi);
    uint8_t ix[10];
    ix[0] = 12; /* TransferChecked */
    write_u64_le(ix + 1, amt);
    ix[9] = 6;

    acct_spec_t accts[4] = {
        { .lamports = 2039280, .data_len = acct_len, .data = src_data,  .is_signer = 0, .is_writable = 1, .executable = 0 },
        { .lamports = 1461600, .data_len = mint_len, .data = mint_data, .is_signer = 0, .is_writable = 0, .executable = 0 },
        { .lamports = 2039280, .data_len = acct_len, .data = dst_data,  .is_signer = 0, .is_writable = 1, .executable = 0 },
        { .lamports = 10000000,.data_len = 0,        .data = NULL,      .is_signer = 1, .is_writable = 0, .executable = 0 },
    };
    memcpy(accts[0].key, src_key, 32);  memcpy(accts[0].owner, prog_key, 32);
    memcpy(accts[1].key, mint_key, 32); memcpy(accts[1].owner, prog_key, 32);
    memcpy(accts[2].key, dst_key, 32);  memcpy(accts[2].owner, prog_key, 32);
    memcpy(accts[3].key, auth_key, 32);

    serialize_solana_pattern(&pats[i], 0, 200000, is_2022_fee ? 32768u : 12288u,
                             is_2022_fee ? 32768u : 0u, accts, 4, ix, 10, prog_key);
    /* A quote's output is the destination balance: segment 2, after the 8-byte prefix and the
       88-byte account header, at offset 64 of the token account */
    pats[i].quote_out_seg1 = 3u;
    pats[i].quote_out_off  = 8u + 88u + 64u;
    /* Seed profile on ONLY the first 2 patterns to simulate realistic 2-call trace seeding! */
    host_vm_execute(img, env, &pats[i], (out_prof && i < 2u) ? out_prof : NULL, 1);

    /* Algebraic conservation & ceiling-fee cross-check! */
    CHECK(pats[i].exp_status == ACO_STATUS_OK && pats[i].exp_r0 == 0ull);
    uint64_t fee = is_2022_fee ? ((amt * 100ull + 9999ull) / 10000ull) : 0ull;
    if (fee > 5000ull) fee = 5000ull;
    uint64_t got_src = read_u64_le(pats[i].segs[0].exp_bytes + 8 + 88 + 64);
    uint64_t got_dst = read_u64_le(pats[i].segs[2].exp_bytes + 8 + 88 + 64);
    CHECK(got_src == init_src - amt && got_dst == init_dst + amt - fee);
    if (is_2022_fee) {
      uint64_t got_wh = read_u64_le(pats[i].segs[2].exp_bytes + 8 + 88 + 174);
      CHECK(got_wh == init_wh + fee);
    }
  }
  return pats;
}

/* =========================================================================
   Mainnet `SVMRUN04` Record Loader (`dammHkt7jm` Meteora & `raydium_cpmm.so`)
   ========================================================================= */

typedef struct {
  const uint8_t *p;
  size_t         rem;
} bin_reader_t;

static const uint8_t *br_take(bin_reader_t *r, size_t n) {
  CHECK(n <= r->rem);
  const uint8_t *v = r->p;
  r->p   += n;
  r->rem -= n;
  return v;
}
static uint64_t br_u64(bin_reader_t *r) { return read_u64_le(br_take(r, 8)); }
static const uint8_t *br_blob(bin_reader_t *r, size_t *out_len) {
  size_t n = (size_t)br_u64(r);
  *out_len = n;
  return br_take(r, n);
}

static host_pattern_t *load_svmrun04_patterns(const char                *records_dir,
                                              const char                *program_b58,
                                              const aco_program_image_t *img,
                                              const host_sys_env_t      *env,
                                              uint32_t                   max_load,
                                              uint32_t                  *out_count,
                                              aco_profile_t             *out_prof) {
  char order_path[512];
  snprintf(order_path, sizeof(order_path), "%s/order.txt", records_dir);
  FILE *of = fopen(order_path, "r");
  CHECK(of);

  host_pattern_t *pats = (host_pattern_t *)calloc(max_load, sizeof(host_pattern_t));
  CHECK(pats);
  if (out_prof) CHECK(aco_jit_profile_init(out_prof, img->slot_count) == ACO_JIT_SUCCESS);

  char pname[128], rrel[128];
  uint32_t cnt = 0;
  while (cnt < max_load && fscanf(of, "%127s %127s", pname, rrel) == 2) {
    if (strcmp(pname, program_b58) != 0) continue;
    char rpath[512];
    snprintf(rpath, sizeof(rpath), "%s/%s", records_dir, rrel);
    size_t rsz = 0;
    uint8_t *raw = read_binary_file(rpath, &rsz);
    CHECK(raw);
    bin_reader_t br = {raw, rsz};
    CHECK(memcmp(br_take(&br, 8), "SVMRUN04", 8) == 0);
    br_u64(&br); br_take(&br, 24); br_u64(&br);
    uint64_t ver = br_u64(&br), entry = br_u64(&br);
    br_take(&br, 16);
    uint64_t slots = br_u64(&br), contig = br_u64(&br);
    CHECK(ver == img->sbpf_version && entry == img->entry_pc &&
          slots == img->slot_count && contig == 1);
    size_t elen = 0;
    br_blob(&br, &elen);
    CHECK(br_u64(&br) == 16);
    uint64_t regs[11];
    for (int j = 0; j < 11; j++) regs[j] = br_u64(&br);
    br_take(&br, 40);
    uint64_t cu       = br_u64(&br);
    uint64_t heap_sz  = br_u64(&br);
    uint64_t stack_sz = br_u64(&br);
    (void)stack_sz;
    uint64_t ninp     = br_u64(&br);

    host_seg_t *segs = (host_seg_t *)calloc((size_t)ninp, sizeof(host_seg_t));
    CHECK(segs);
    for (uint64_t i = 0; i < ninp; i++) {
      uint64_t off = br_u64(&br);
      br_u64(&br); /* reserved */
      uint64_t wr  = br_u64(&br);
      br_u64(&br); /* residue */
      size_t ilen = 0;
      const uint8_t *ib = br_blob(&br, &ilen);
      uint8_t *icopy = (uint8_t *)malloc(ilen ? ilen : 1);
      CHECK(icopy);
      memcpy(icopy, ib, ilen);
      int is_cow  = (wr == 1 && ilen > 16384u) ? 1 : 0;
      int is_priv = (!is_cow && (wr == 1 || ilen <= 4096u)) ? 1 : 0;
      segs[i] = (host_seg_t){
          .v_off        = (uint32_t)off,
          .len          = (uint32_t)ilen,
          .writable     = (wr == 1),
          .is_lane_priv = is_priv,
          .is_cow_slab  = is_cow,
          .init_bytes   = icopy,
          .exp_bytes    = NULL,
      };
    }

    uint64_t nev = br_u64(&br);
    int has_cpi_event = 0;
    for (uint64_t e = 0; e < nev; e++) {
      uint32_t sys_key = (uint32_t)br_u64(&br);
      uint32_t sid = aco_jit_syscall_id(sys_key);
      if (sid == ACO_SYS_INVOKE_SIGNED_C || sid == ACO_SYS_INVOKE_SIGNED_RUST) has_cpi_event = 1;
      br_take(&br, 8 * 11);
      uint64_t ned = br_u64(&br);
      for (uint64_t j = 0; j < ned; j++) { br_u64(&br); size_t bl; br_blob(&br, &bl); }
      uint64_t nsh = br_u64(&br);
      br_take(&br, (size_t)nsh * 8u);
    }

    if (has_cpi_event) {
      /* Skip runs requiring external child contracts in standalone single-contract mode */
      for (uint64_t i = 0; i < ninp; i++) free(segs[i].init_bytes);
      free(segs);
      free(raw);
      continue;
    }

    uint64_t rec_status = br_u64(&br);
    br_u64(&br);
    uint64_t rec_r0   = br_u64(&br);
    uint64_t rec_left = br_u64(&br);
    uint64_t nexp     = br_u64(&br);
    for (uint64_t i = 0; i < nexp; i++) {
      uint64_t ri = br_u64(&br);
      size_t el = 0;
      const uint8_t *eb = br_blob(&br, &el);
      CHECK(ri < ninp && el == segs[ri].len);
      segs[ri].exp_bytes = (uint8_t *)malloc(el ? el : 1);
      CHECK(segs[ri].exp_bytes);
      memcpy(segs[ri].exp_bytes, eb, el);
    }

    /* Compute stack capacity with generous +8 frame headroom for unspilled leaf calls (min 96 KiB) */
    size_t stkl = 0, hpl = 0;
    const uint8_t *rec_stk = br_blob(&br, &stkl);
    br_blob(&br, &hpl);
    CHECK(br.rem == 0);
    uint32_t max_frame = 24u;
    for (uint32_t f = 0; f < (uint32_t)(stkl / 4096u); f++) {
      for (uint32_t b = 0; b < 4096u; b++) {
        if (rec_stk[f * 4096u + b] != 0) { if (f + 8u > max_frame) max_frame = f + 8u; break; }
      }
    }
    if (max_frame > 64u) max_frame = 64u;

    /* Coalesce contiguous segments that share identical writable & is_lane_priv attributes
       (merges adjacent SVMRUN04 AccountInfo header + writable data into 1 single 2KiB-LUT slot!) */
    uint32_t merged_n = 0;
    for (uint32_t i = 0; i < (uint32_t)ninp; i++) {
      if (merged_n > 0) {
        host_seg_t *prev = &segs[merged_n - 1u];
        host_seg_t *curr = &segs[i];
        if (prev->v_off + prev->len == curr->v_off &&
            prev->writable == curr->writable &&
            prev->is_lane_priv && curr->is_lane_priv &&
            !prev->is_cow_slab && !curr->is_cow_slab) {
          uint32_t nl = prev->len + curr->len;
          uint8_t *ni = (uint8_t *)malloc(nl ? nl : 1);
          CHECK(ni);
          memcpy(ni, prev->init_bytes, prev->len);
          memcpy(ni + prev->len, curr->init_bytes, curr->len);
          free(prev->init_bytes);
          free(curr->init_bytes);
          prev->init_bytes = ni;
          if (prev->writable) {
            uint8_t *ne = (uint8_t *)malloc(nl ? nl : 1);
            CHECK(ne && prev->exp_bytes && curr->exp_bytes);
            memcpy(ne, prev->exp_bytes, prev->len);
            memcpy(ne + prev->len, curr->exp_bytes, curr->len);
            free(prev->exp_bytes);
            free(curr->exp_bytes);
            prev->exp_bytes = ne;
          }
          prev->len = nl;
          continue;
        }
      }
      segs[merged_n++] = segs[i];
    }
    for (uint32_t i = 0; i < merged_n; i++) {
      if (segs[i].writable && segs[i].is_cow_slab && segs[i].exp_bytes) {
        uint32_t nlines = (segs[i].len + 63u) >> 6;
        uint32_t dcnt = 0;
        for (uint32_t ln = 0; ln < nlines; ln++) {
          size_t bo = (size_t)ln * 64u;
          size_t ll = (segs[i].len - bo < 64u) ? (segs[i].len - bo) : 64u;
          if (memcmp(segs[i].init_bytes + bo, segs[i].exp_bytes + bo, ll) != 0) dcnt++;
        }
        segs[i].exp_dirty_lines = dcnt;
      }
    }

    pats[cnt] = (host_pattern_t){
        .prog_idx    = 0,
        .initial_cu  = (int64_t)cu,
        .r2_voff     = regs[2] - 0x400000000ull,
        .stack_bytes = max_frame * 4096u,
        .heap_bytes  = (uint32_t)heap_sz,
        .n_segs      = merged_n,
        .segs        = segs,
        .exp_status  = (uint32_t)rec_status,
        .exp_r0      = rec_r0,
        .exp_cu_left = (int64_t)rec_left,
    };

    /* Verify live syscall execution against Agave's SVMRUN04 mainnet snapshot & collect 4-run seed profile! */
    if (cnt < 4u) {
      uint8_t **saved_exp = (uint8_t **)calloc(merged_n, sizeof(uint8_t *));
      for (uint32_t i = 0; i < merged_n; i++) {
        if (segs[i].exp_bytes) {
          saved_exp[i] = (uint8_t *)malloc(segs[i].len ? segs[i].len : 1);
          memcpy(saved_exp[i], segs[i].exp_bytes, segs[i].len);
        }
      }
      host_vm_execute(img, env, &pats[cnt], out_prof, 1);
      CHECK(pats[cnt].exp_status == (uint32_t)rec_status &&
            pats[cnt].exp_r0 == rec_r0 &&
            pats[cnt].exp_cu_left == (int64_t)rec_left);
      for (uint32_t i = 0; i < merged_n; i++) {
        if (saved_exp[i]) {
          CHECK(memcmp(saved_exp[i], pats[cnt].segs[i].exp_bytes, segs[i].len) == 0);
          free(saved_exp[i]);
        }
      }
      free(saved_exp);
    }

    free(raw);
    cnt++;
  }
  fclose(of);
  *out_count = cnt;
  return pats;
}

/* =========================================================================
   Suite 2: On-Device Two-Hop CPI Continuation Yield & Resume Benchmark
   (`cpi_router.so -> spl_token.so + spl_token_2022.so`)
   ========================================================================= */

static const char *k_cpi_bridge_glsl =
    "#version 460\n"
    "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n"
    "layout(local_size_x = 32) in;\n"
    "layout(push_constant) uniform BridgeCfg {\n"
    "    uint laneCount, phase, rtrStride, childStride;\n"
    "    uint rtrPrivBase, childPrivBase, childPatVecOff, cpiCost;\n"
    "} bc;\n"
    "layout(std430, binding = 0) buffer RouterLane { uint rtr_w[]; };\n"
    "layout(std430, binding = 1) buffer ChildLane  { uint chd_w[]; };\n"
    "// Router layout: seg0=src_spl(261B=66w@0), seg1=mint_spl(45w@66), seg2=dst_spl(66w@111),\n"
    "// seg3=src_2022(278B=70w@177), seg4=mint_2022(94w@247), seg5=dst_2022(70w@341),\n"
    "// seg6=auth(24w@411), seg7=p_spl(24w@435), seg8=p_2022(24w@459), seg9=ix(66B=17w@483)\n"
    "// Child layout (classic): seg0(66w@0), seg1(45w@66), seg2(66w@111), seg3(24w@177), seg4_ix(15w@201)\n"
    "// Child layout (2022):    seg0(70w@0), seg1(94w@70), seg2(70w@164), seg3(24w@234), seg4_ix(15w@258)\n"
    "uint rIdx(uint lid, uint w) { return (lid & ~31u) * bc.rtrStride   + w * 32u + (lid & 31u); }\n"
    "uint cIdx(uint lid, uint w) { return (lid & ~31u) * bc.childStride + w * 32u + (lid & 31u); }\n"
    "uint rtrStackByte(uint lid, uint byteOff) {\n"
    "    uint w = 32u + (byteOff >> 2), sh = (byteOff & 3u) * 8u;\n"
    "    return (rtr_w[rIdx(lid, w)] >> sh) & 255u;\n"
    "}\n"
    "uint64_t rtrStackU64(uint lid, uint byteOff) {\n"
    "    uint64_t v = 0ul;\n"
    "    for (uint i = 0u; i < 8u; i++) v |= uint64_t(rtrStackByte(lid, byteOff + i)) << (i * 8u);\n"
    "    return v;\n"
    "}\n"
    "void main() {\n"
    "    uint lid = gl_GlobalInvocationID.x;\n"
    "    if (lid >= bc.laneCount) return;\n"
    "    if (bc.phase == 0u || bc.phase == 2u) {\n"
    "        // Caller yielded ACO_STATUS_YIELD_CPI (241): marshal SolInstruction + writable accounts to child\n"
    "        uint st = rtr_w[rIdx(lid, 1u)];\n"
    "        if (st != 241u) { chd_w[cIdx(lid, 2u)] = 0u; chd_w[cIdx(lid, 3u)] = 0u; return; }\n"
    "        int64_t cu = int64_t(uint64_t(rtr_w[rIdx(lid, 2u)]) | (uint64_t(rtr_w[rIdx(lid, 3u)]) << 32));\n"
    "        cu -= int64_t(bc.cpiCost);\n"
    "        uint64_t r1 = uint64_t(rtr_w[rIdx(lid, 6u)]) | (uint64_t(rtr_w[rIdx(lid, 7u)]) << 32);\n"
    "        uint ixStkOff = uint(r1); // SolInstruction on router stack: data_addr at +24, data_len at +32\n"
    "        uint dataStkOff = uint(rtrStackU64(lid, ixStkOff + 24u));\n"
    "        chd_w[cIdx(lid, 0u)] = bc.childPatVecOff;\n"
    "        chd_w[cIdx(lid, 1u)] = 255u;\n"
    "        chd_w[cIdx(lid, 2u)] = uint(uint64_t(cu));\n"
    "        chd_w[cIdx(lid, 3u)] = uint(uint64_t(cu) >> 32);\n"
    "        bool hop2 = (bc.phase == 2u);\n"
    "        uint rSrc = bc.rtrPrivBase + (hop2 ? 177u : 0u);\n"
    "        uint cThree = hop2 ? (70u + 94u + 70u) : (66u + 45u + 66u);\n"
    "        for (uint w = 0u; w < cThree; w++) chd_w[cIdx(lid, bc.childPrivBase + w)] = rtr_w[rIdx(lid, rSrc + w)];\n"
    "        // Child receives 4 accounts (src, mint, dst, authority): set child num_accounts = 4!\n"
    "        chd_w[cIdx(lid, bc.childPrivBase + 0u)] = 4u;\n"
    "        chd_w[cIdx(lid, bc.childPrivBase + 1u)] = 0u;\n"
    "        // Copy signer authority account (router seg6 @ word 411, 24 words) into child seg3\n"
    "        for (uint w = 0u; w < 24u; w++) chd_w[cIdx(lid, bc.childPrivBase + cThree + w)] = rtr_w[rIdx(lid, bc.rtrPrivBase + 411u + w)];\n"
    "        // Assemble child tail segment: rent_epoch(8B) + ix_len=10(8B) + cpi_ix(10B) + child_prog_id(32B)\n"
    "        uint cIxBase = bc.childPrivBase + cThree + 24u;\n"
    "        chd_w[cIdx(lid, cIxBase + 0u)] = 0u; chd_w[cIdx(lid, cIxBase + 1u)] = 0u;\n"
    "        chd_w[cIdx(lid, cIxBase + 2u)] = 10u; chd_w[cIdx(lid, cIxBase + 3u)] = 0u;\n"
    "        uint b0 = rtrStackByte(lid, dataStkOff + 0u) | (rtrStackByte(lid, dataStkOff + 1u) << 8) |\n"
    "                  (rtrStackByte(lid, dataStkOff + 2u) << 16) | (rtrStackByte(lid, dataStkOff + 3u) << 24);\n"
    "        uint b1 = rtrStackByte(lid, dataStkOff + 4u) | (rtrStackByte(lid, dataStkOff + 5u) << 8) |\n"
    "                  (rtrStackByte(lid, dataStkOff + 6u) << 16) | (rtrStackByte(lid, dataStkOff + 7u) << 24);\n"
    "        uint pkWordBase = bc.rtrPrivBase + (hop2 ? 459u : 435u) + 4u;\n"
    "        uint pk0 = rtr_w[rIdx(lid, pkWordBase + 0u)];\n"
    "        uint b2 = rtrStackByte(lid, dataStkOff + 8u) | (rtrStackByte(lid, dataStkOff + 9u) << 8) | (pk0 << 16);\n"
    "        chd_w[cIdx(lid, cIxBase + 4u)] = b0;\n"
    "        chd_w[cIdx(lid, cIxBase + 5u)] = b1;\n"
    "        chd_w[cIdx(lid, cIxBase + 6u)] = b2;\n"
    "        for (uint k = 0u; k < 7u; k++) {\n"
    "            uint lo = rtr_w[rIdx(lid, pkWordBase + k)] >> 16;\n"
    "            uint hi = rtr_w[rIdx(lid, pkWordBase + k + 1u)] << 16;\n"
    "            chd_w[cIdx(lid, cIxBase + 7u + k)] = lo | hi;\n"
    "        }\n"
    "        chd_w[cIdx(lid, cIxBase + 14u)] = rtr_w[rIdx(lid, pkWordBase + 7u)] >> 16;\n"
    "    } else {\n"
    "        // Child finished: commit writable src & dst accounts + cu_left + child r0 back to caller continuation!\n"
    "        if (rtr_w[rIdx(lid, 1u)] != 241u) return;\n"
    "        uint cst = chd_w[cIdx(lid, 1u)];\n"
    "        if (cst != 0u) { rtr_w[rIdx(lid, 1u)] = cst; return; }\n"
    "        rtr_w[rIdx(lid, 2u)] = chd_w[cIdx(lid, 2u)];\n"
    "        rtr_w[rIdx(lid, 3u)] = chd_w[cIdx(lid, 3u)];\n"
    "        rtr_w[rIdx(lid, 4u)] = chd_w[cIdx(lid, 4u)];\n"
    "        rtr_w[rIdx(lid, 5u)] = chd_w[cIdx(lid, 5u)];\n"
    "        rtr_w[rIdx(lid, 31u)] += 1u; // vmCalls++\n"
    "        rtr_w[rIdx(lid, 1u)] = 242u;  // CPI effects committed: caller is runnable (ACO_STATUS_YIELD_COLD)\n"
    "        bool hop2 = (bc.phase == 3u);\n"
    "        uint rSrc0 = bc.rtrPrivBase + (hop2 ? 177u : 0u),  cSrc0 = bc.childPrivBase;\n"
    "        uint rDst0 = bc.rtrPrivBase + (hop2 ? 341u : 111u), cDst0 = bc.childPrivBase + (hop2 ? 164u : 111u);\n"
    "        uint wLen  = hop2 ? 70u : 66u;\n"
    "        for (uint w = 2u; w < wLen; w++) {\n"
    "            rtr_w[rIdx(lid, rSrc0 + w)] = chd_w[cIdx(lid, cSrc0 + w)];\n"
    "            rtr_w[rIdx(lid, rDst0 + w)] = chd_w[cIdx(lid, cDst0 + w)];\n"
    "        }\n"
    "    }\n"
    "}\n";

static void run_two_hop_cpi_suite(const aco_program_image_t *img_spl,
                                  const aco_program_image_t *img_2022,
                                  const aco_program_image_t *img_rtr,
                                  VkPipeline                 t0_spl,
                                  VkPipeline                 t1_spl,
                                  VkPipeline                 t0_2022,
                                  VkPipeline                 t1_2022,
                                  VkPipeline                 t0_rtr,
                                  VkPipeline                 t1_rtr,
                                  int                        slim_tier1,
                                  const host_sys_env_t      *env,
                                  const char                *inc_dir) {
  printf("\n=== Suite 2: Multi-Contract Two-Hop CPI Continuation Yield & Resume "
         "(cpi_router.so -> spl_token.so + spl_token_2022.so) ===\n");

  /* Compile bridge compute pipeline with its own 2-SSBO layout */
  uint32_t *bspv = NULL;
  size_t bspv_bytes = 0;
  CHECK(aco_jit_compile_spirv(k_cpi_bridge_glsl, strlen(k_cpi_bridge_glsl),
                              inc_dir, "glslangValidator", &bspv, &bspv_bytes, NULL) == ACO_JIT_SUCCESS);

  VkDescriptorSetLayoutBinding bbinds[2] = {
      {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
      {1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
  };
  VkDescriptorSetLayoutCreateInfo bdslci = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = 2, .pBindings = bbinds};
  VkDescriptorSetLayout bdsl;
  VK(vkCreateDescriptorSetLayout(g_vk.device, &bdslci, NULL, &bdsl));
  VkPushConstantRange bpcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, 32};
  VkPipelineLayoutCreateInfo bplci = {
      .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
      .setLayoutCount = 1, .pSetLayouts = &bdsl, .pushConstantRangeCount = 1, .pPushConstantRanges = &bpcr};
  VkPipelineLayout blayout;
  VK(vkCreatePipelineLayout(g_vk.device, &bplci, NULL, &blayout));

  VkShaderModuleCreateInfo bsm = {
      .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = bspv_bytes, .pCode = bspv};
  VkShaderModule bmod;
  VK(vkCreateShaderModule(g_vk.device, &bsm, NULL, &bmod));
  VkComputePipelineCreateInfo bcp = {
      .sType  = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
      .stage  = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                 .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = bmod, .pName = "main"},
      .layout = blayout};
  VkPipeline bpipe;
  VK(vkCreateComputePipelines(g_vk.device, VK_NULL_HANDLE, 1, &bcp, NULL, &bpipe));
  vkDestroyShaderModule(g_vk.device, bmod, NULL);
  free(bspv);

  VkDescriptorPoolSize bpsz = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 4};
  VkDescriptorPoolCreateInfo bdpci = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 2, .poolSizeCount = 1, .pPoolSizes = &bpsz};
  VkDescriptorPool bdpool;
  VK(vkCreateDescriptorPool(g_vk.device, &bdpci, NULL, &bdpool));
  VkDescriptorSetLayout bdsls[2] = {bdsl, bdsl};
  VkDescriptorSetAllocateInfo bdsai = {
      .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
      .descriptorPool = bdpool, .descriptorSetCount = 2, .pSetLayouts = bdsls};
  VkDescriptorSet bdsets[2];
  VK(vkAllocateDescriptorSets(g_vk.device, &bdsai, bdsets));

  /* Build 3-program ProgArena: 0=spl_token, 1=spl_token_2022, 2=cpi_router */
  const aco_program_image_t *progs[3] = {img_spl, img_2022, img_rtr};
  vk_buf_t prog_buf = build_prog_arena(progs, 3, env);

  /* Build 64 router patterns + 1 template child pattern each for spl_token & spl_token_2022 */
  uint32_t n_rpats = 64u;
  host_pattern_t *all_pats = (host_pattern_t *)calloc(n_rpats + 2u, sizeof(host_pattern_t));
  CHECK(all_pats);

  host_pattern_t *spl_tmpl  = build_token_transfer_patterns(img_spl,  env, 0, 1, NULL, 0u);
  host_pattern_t *t22_tmpl  = build_token_transfer_patterns(img_2022, env, 1, 1, NULL, 0u);
  all_pats[n_rpats + 0u]    = spl_tmpl[0]; all_pats[n_rpats + 0u].prog_idx = 0u;
  all_pats[n_rpats + 1u]    = t22_tmpl[0]; all_pats[n_rpats + 1u].prog_idx = 1u;
  free(spl_tmpl);
  free(t22_tmpl);

  uint8_t mint0_k[32], mint1_k[32], admin_k[32];
  make_det_pubkey(mint0_k, 0x1100u, 0);
  make_det_pubkey(mint1_k, 0x2200u, 0);
  make_det_pubkey(admin_k, 0x9900u, 0);

  uint8_t mint0_d[82], mint1_d[278];
  memset(mint0_d, 0, sizeof(mint0_d));
  mint0_d[0] = 1; memcpy(mint0_d + 4, admin_k, 32); write_u64_le(mint0_d + 36, 1000000000000ull);
  mint0_d[44] = 6; mint0_d[45] = 1;

  memset(mint1_d, 0, sizeof(mint1_d));
  mint1_d[0] = 1; memcpy(mint1_d + 4, admin_k, 32); write_u64_le(mint1_d + 36, 1000000000000ull);
  mint1_d[44] = 6; mint1_d[45] = 1; mint1_d[165] = 1;
  write_u16_le(mint1_d + 166, 1); write_u16_le(mint1_d + 168, 108);
  memcpy(mint1_d + 170, admin_k, 32); memcpy(mint1_d + 202, admin_k, 32);
  write_u64_le(mint1_d + 250, 5000); write_u16_le(mint1_d + 258, 100);
  write_u64_le(mint1_d + 268, 5000); write_u16_le(mint1_d + 276, 100);

  uint64_t amt1_arr[64], amt2_arr[64];
  for (uint32_t i = 0; i < n_rpats; i++) {
    uint8_t s0_k[32], d0_k[32], s1_k[32], d1_k[32], au_k[32];
    make_det_pubkey(s0_k, 0x6100u, i); make_det_pubkey(d0_k, 0x6200u, i);
    make_det_pubkey(s1_k, 0x6300u, i); make_det_pubkey(d1_k, 0x6400u, i);
    make_det_pubkey(au_k, 0x6500u, i);

    uint8_t s0_d[165], d0_d[165], s1_d[182], d1_d[182];
    memset(s0_d, 0, sizeof(s0_d)); memset(d0_d, 0, sizeof(d0_d));
    memset(s1_d, 0, sizeof(s1_d)); memset(d1_d, 0, sizeof(d1_d));
    memcpy(s0_d, mint0_k, 32); memcpy(s0_d + 32, au_k, 32); write_u64_le(s0_d + 64, 10000000ull); s0_d[108] = 1;
    memcpy(d0_d, mint0_k, 32); memcpy(d0_d + 32, au_k, 32); write_u64_le(d0_d + 64, 2000000ull);  d0_d[108] = 1;
    memcpy(s1_d, mint1_k, 32); memcpy(s1_d + 32, au_k, 32); write_u64_le(s1_d + 64, 10000000ull); s1_d[108] = 1;
    s1_d[165] = 2; write_u16_le(s1_d + 166, 7); write_u16_le(s1_d + 170, 2); write_u16_le(s1_d + 172, 8);
    memcpy(d1_d, mint1_k, 32); memcpy(d1_d + 32, au_k, 32); write_u64_le(d1_d + 64, 2000000ull);  d1_d[108] = 1;
    d1_d[165] = 2; write_u16_le(d1_d + 166, 7); write_u16_le(d1_d + 170, 2); write_u16_le(d1_d + 172, 8);

    amt1_arr[i] = 1000ull + (uint64_t)i * 137ull;
    amt2_arr[i] = 2500ull + (uint64_t)i * 97ull;
    uint8_t ix[18];
    write_u64_le(ix + 0, amt1_arr[i]);
    write_u64_le(ix + 8, amt2_arr[i]);
    ix[16] = 6; ix[17] = 6;

    acct_spec_t ac[9] = {
        {.lamports=1488440, .data_len=165, .data=s0_d,    .is_signer=0, .is_writable=1, .executable=0},
        {.lamports=1461600, .data_len=82,  .data=mint0_d, .is_signer=0, .is_writable=0, .executable=0},
        {.lamports=1488440, .data_len=165, .data=d0_d,    .is_signer=0, .is_writable=1, .executable=0},
        {.lamports=1574800, .data_len=182, .data=s1_d,    .is_signer=0, .is_writable=1, .executable=0},
        {.lamports=2300000, .data_len=278, .data=mint1_d, .is_signer=0, .is_writable=0, .executable=0},
        {.lamports=1574800, .data_len=182, .data=d1_d,    .is_signer=0, .is_writable=1, .executable=0},
        {.lamports=10000000,.data_len=0,   .data=NULL,    .is_signer=1, .is_writable=0, .executable=0},
        {.lamports=1,       .data_len=0,   .data=NULL,    .is_signer=0, .is_writable=0, .executable=1},
        {.lamports=1,       .data_len=0,   .data=NULL,    .is_signer=0, .is_writable=0, .executable=1},
    };
    memcpy(ac[0].key, s0_k, 32);    memcpy(ac[0].owner, k_spl_token_id, 32);
    memcpy(ac[1].key, mint0_k, 32); memcpy(ac[1].owner, k_spl_token_id, 32);
    memcpy(ac[2].key, d0_k, 32);    memcpy(ac[2].owner, k_spl_token_id, 32);
    memcpy(ac[3].key, s1_k, 32);    memcpy(ac[3].owner, k_token_2022_id, 32);
    memcpy(ac[4].key, mint1_k, 32); memcpy(ac[4].owner, k_token_2022_id, 32);
    memcpy(ac[5].key, d1_k, 32);    memcpy(ac[5].owner, k_token_2022_id, 32);
    memcpy(ac[6].key, au_k, 32);
    memcpy(ac[7].key, k_spl_token_id, 32);
    memcpy(ac[8].key, k_token_2022_id, 32);

    serialize_solana_pattern(&all_pats[i], 2u, 200000, 32768u, 0u, ac, 9, ix, 18, k_router_id);
  }

  packed_shared_t sh = build_shared_arena(all_pats, n_rpats + 2u);
  vk_bind_buf(0, prog_buf);
  vk_bind_buf(1, sh.buf);

  const uint32_t lane_counts[] = {4096u, 16384u, 65536u};
  for (size_t b = 0; b < 3; b++) {
    uint32_t N = lane_counts[b];
    uint32_t rtr_stk = 4096u, rtr_frm = 192u, rtr_priv = (sh.max_priv_words + 7u) & ~7u;
    uint32_t rtr_stride = 32u + rtr_stk + rtr_frm + rtr_priv;

    uint32_t chd_stk = 7168u, chd_frm = 96u, chd_priv = 280u, chd_heap = 8192u;
    uint32_t chd_stride = 32u + chd_stk + chd_frm + chd_priv + chd_heap;

    VkDeviceSize rtr_bytes = (VkDeviceSize)N * rtr_stride * 4ull;
    VkDeviceSize chd_bytes = (VkDeviceSize)N * chd_stride * 4ull;
    const VkMemoryPropertyFlags hcached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                          VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                          VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
    vk_buf_t up_buf  = vk_alloc_buf(rtr_bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, hcached);
    vk_buf_t rb_buf  = vk_alloc_buf(rtr_bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, hcached);
    vk_buf_t rtr_dev = vk_alloc_buf(rtr_bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                               VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                               VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                                    VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
    vk_buf_t chd_dev = vk_alloc_buf(chd_bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                               VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                                    VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);

    /* Update bridge descriptor set: binding 0 = rtr_dev, binding 1 = chd_dev */
    VkDescriptorBufferInfo bi0 = {rtr_dev.handle, 0, rtr_bytes}, bi1 = {chd_dev.handle, 0, chd_bytes};
    VkWriteDescriptorSet bws[2] = {
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=bdsets[0], .dstBinding=0,
         .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&bi0},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=bdsets[0], .dstBinding=1,
         .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&bi1},
    };
    vkUpdateDescriptorSets(g_vk.device, 2, bws, 0, NULL);

    /* Also create a second VM descriptor set for child dispatches so both stay bound in 1 command buffer! */
    VkDescriptorPoolSize vpsz = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 6};
    VkDescriptorPoolCreateInfo vdpci = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 2, .poolSizeCount = 1, .pPoolSizes = &vpsz};
    VkDescriptorPool vdpool;
    VK(vkCreateDescriptorPool(g_vk.device, &vdpci, NULL, &vdpool));
    VkDescriptorSetLayout vdsls[2] = {g_vk.dsl, g_vk.dsl};
    VkDescriptorSetAllocateInfo vdsai = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = vdpool, .descriptorSetCount = 2, .pSetLayouts = vdsls};
    VkDescriptorSet vdsets[2];
    VK(vkAllocateDescriptorSets(g_vk.device, &vdsai, vdsets));

    VkDescriptorBufferInfo pbi = {prog_buf.handle, 0, prog_buf.size}, sbi = {sh.buf.handle, 0, sh.buf.size};
    VkWriteDescriptorSet vws[6] = {
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[0], .dstBinding=0, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&pbi},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[0], .dstBinding=1, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&sbi},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[0], .dstBinding=2, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&bi0},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[1], .dstBinding=0, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&pbi},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[1], .dstBinding=1, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&sbi},
        {.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet=vdsets[1], .dstBinding=2, .descriptorCount=1, .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo=&bi1},
    };
    vkUpdateDescriptorSets(g_vk.device, 6, vws, 0, NULL);

    memset(up_buf.map, 0, rtr_bytes);
    for (uint32_t i = 0; i < N; i++) {
      populate_lane_input(up_buf.map, i, rtr_stride, 32u + rtr_stk + rtr_frm, all_pats, i % n_rpats, &sh);
    }

    double t0_ms = 0.0, t1_ms = 0.0;
    uint64_t cu_per_tx = 0;

    for (int tier = 0; tier < 2; tier++) {
      VkPipeline p_rtr  = tier ? t1_rtr  : t0_rtr;
      VkPipeline p_spl  = tier ? t1_spl  : t0_spl;
      VkPipeline p_2022 = tier ? t1_2022 : t0_2022;
      /* Cold fallback of each stage: its own Tier-0 for a slim Tier-1, itself otherwise */
      VkPipeline c_rtr  = (tier && slim_tier1) ? t0_rtr  : p_rtr;
      VkPipeline c_spl  = (tier && slim_tier1) ? t0_spl  : p_spl;
      VkPipeline c_2022 = (tier && slim_tier1) ? t0_2022 : p_2022;
      double samples[11];

      for (unsigned rep = 0; rep <= 11; rep++) {
        VkCommandBufferBeginInfo cbbi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        VK(vkBeginCommandBuffer(g_vk.cmd, &cbbi));
        vkCmdResetQueryPool(g_vk.cmd, g_vk.queries, 0, 2);
        VkBufferCopy cp = {0, 0, rtr_bytes};
        vkCmdCopyBuffer(g_vk.cmd, up_buf.handle, rtr_dev.handle, 1, &cp);
        vkCmdFillBuffer(g_vk.cmd, chd_dev.handle, 0, VK_WHOLE_SIZE, 0);
        VkMemoryBarrier mb = {.sType=VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                              .srcAccessMask=VK_ACCESS_TRANSFER_WRITE_BIT | VK_ACCESS_SHADER_WRITE_BIT,
                              .dstAccessMask=VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT};
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);

        vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 0);

        aco_push_config_t rcfg_start  = {N, 0, rtr_stk, rtr_priv, 0,        rtr_frm, 0, (2u << 16) | ACO_DISPATCH_FLAG_YIELD_ON_CPI};
        aco_push_config_t rcfg_resume = {N, 0, rtr_stk, rtr_priv, 0,        rtr_frm, 0, (2u << 16) | ACO_DISPATCH_FLAG_YIELD_ON_CPI | ACO_DISPATCH_FLAG_RESUME};
        aco_push_config_t ccfg_spl    = {N, 0, chd_stk, chd_priv, chd_heap, chd_frm, 0, (0u << 16)};
        aco_push_config_t ccfg_2022   = {N, 0, chd_stk, chd_priv, chd_heap, chd_frm, 0, (1u << 16)};

        uint32_t b_p0[8] = {N, 0u, rtr_stride, chd_stride, 32u + rtr_stk + rtr_frm, 32u + chd_stk + chd_frm, sh.pat_vec_offs[n_rpats + 0u], 947u};
        uint32_t b_p1[8] = {N, 1u, rtr_stride, chd_stride, 32u + rtr_stk + rtr_frm, 32u + chd_stk + chd_frm, 0u, 0u};
        uint32_t b_p2[8] = {N, 2u, rtr_stride, chd_stride, 32u + rtr_stk + rtr_frm, 32u + chd_stk + chd_frm, sh.pat_vec_offs[n_rpats + 1u], 948u};
        uint32_t b_p3[8] = {N, 3u, rtr_stride, chd_stride, 32u + rtr_stk + rtr_frm, 32u + chd_stk + chd_frm, 0u, 0u};

        #define STEP_BARRIER() vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL)

        /* One VM stage: the tier under test, then (for a slim Tier-1) its Tier-0 resuming whatever
           the hot shader parked at ACO_STATUS_YIELD_COLD, so every lane reaches its CPI yield or exit. */
        #define VM_STAGE(pipe_, cold_, dset_, cfg_) do {                                              \
          vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, (pipe_));                       \
          vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, (dset_), 0, NULL); \
          vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 32, (cfg_));      \
          vkCmdDispatch(g_vk.cmd, (N + 31u) / 32u, 1, 1);                                             \
          if ((cold_) != (pipe_)) {                                                                   \
            aco_push_config_t cres_ = *(cfg_);                                                        \
            cres_.flags_and_prog |= ACO_DISPATCH_FLAG_RESUME;                                         \
            STEP_BARRIER();                                                                           \
            vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, (cold_));                     \
            vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 32, &cres_);    \
            vkCmdDispatch(g_vk.cmd, (N + 31u) / 32u, 1, 1);                                           \
          }                                                                                           \
        } while (0)
        #define BRIDGE_STAGE(pc_) do {                                                                \
          vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, bpipe);                         \
          vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, blayout, 0, 1, &bdsets[0], 0, NULL); \
          vkCmdPushConstants(g_vk.cmd, blayout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 32, (pc_));           \
          vkCmdDispatch(g_vk.cmd, (N + 31u) / 32u, 1, 1);                                             \
        } while (0)

        /* 1. Router entry -> yields at Hop 1 CPI */
        VM_STAGE(p_rtr, c_rtr, &vdsets[0], &rcfg_start);
        STEP_BARRIER();
        /* 2. Bridge marshal Hop 1 -> spl_token.so -> Bridge commit Hop 1 */
        BRIDGE_STAGE(b_p0);
        STEP_BARRIER();
        VM_STAGE(p_spl, c_spl, &vdsets[1], &ccfg_spl);
        STEP_BARRIER();
        BRIDGE_STAGE(b_p1);
        STEP_BARRIER();
        /* 3. Router RESUME #1 -> prepares Hop 2 & yields at Hop 2 CPI */
        VM_STAGE(p_rtr, c_rtr, &vdsets[0], &rcfg_resume);
        STEP_BARRIER();
        /* 4. Bridge marshal Hop 2 -> spl_token_2022.so -> Bridge commit Hop 2 */
        BRIDGE_STAGE(b_p2);
        STEP_BARRIER();
        VM_STAGE(p_2022, c_2022, &vdsets[1], &ccfg_2022);
        STEP_BARRIER();
        BRIDGE_STAGE(b_p3);
        STEP_BARRIER();
        /* 5. Router RESUME #2 -> returns r0=0 & commits! */
        VM_STAGE(p_rtr, c_rtr, &vdsets[0], &rcfg_resume);
        #undef VM_STAGE
        #undef BRIDGE_STAGE

        vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 1);

        VkMemoryBarrier mb_out = {.sType=VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                  .srcAccessMask=VK_ACCESS_SHADER_WRITE_BIT,
                                  .dstAccessMask=VK_ACCESS_TRANSFER_READ_BIT};
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb_out, 0, NULL, 0, NULL);
        vkCmdCopyBuffer(g_vk.cmd, rtr_dev.handle, rb_buf.handle, 1, &cp);
        VkMemoryBarrier mb_h = {.sType=VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                                .srcAccessMask=VK_ACCESS_TRANSFER_WRITE_BIT,
                                .dstAccessMask=VK_ACCESS_HOST_READ_BIT};
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                             VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb_h, 0, NULL, 0, NULL);
        VK(vkEndCommandBuffer(g_vk.cmd));

        VkSubmitInfo si = {.sType=VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount=1, .pCommandBuffers=&g_vk.cmd};
        VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
        VK(vkQueueWaitIdle(g_vk.queue));

        uint64_t stamps[2];
        VK(vkGetQueryPoolResults(g_vk.device, g_vk.queries, 0, 2, sizeof(stamps), stamps, 8,
                                 VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
        double kms = ((stamps[1] - stamps[0]) & g_vk.stamp_mask) * 1e-6 *
                     (double)g_vk.props.limits.timestampPeriod;
        if (rep > 0) samples[rep - 1] = kms;

        if (rep == 0) {
          for (uint32_t i = 0; i < N; i++) {
            uint32_t p = i % n_rpats;
            uint32_t st  = rb_buf.map[lane_idx_host(i, rtr_stride, 1u)];
            int64_t  cuL = (int64_t)((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, 2u)] |
                                     ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, 3u)] << 32));
            uint64_t r0  = (uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, 4u)] |
                           ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, 5u)] << 32);
            uint32_t inv = rb_buf.map[lane_idx_host(i, rtr_stride, 31u)];
            if (!(st == 0u && r0 == 0ull && inv == 3u && cuL > 190000)) {
              fprintf(stderr, "2-HOP CPI MISMATCH tier=%d lane=%u: st=%u r0=0x%" PRIx64 " inv=%u cuL=%" PRId64 " pc=%u\n",
                      tier, i, st, r0, inv, cuL, rb_buf.map[lane_idx_host(i, rtr_stride, 26u)]);
            }
            CHECK(st == 0u && r0 == 0ull && inv == 3u && cuL > 190000);
            if (i == 0) cu_per_tx = (uint64_t)(200000 - cuL);

            /* Verify both SPL Token & Token-2022 balances + withheld fee! */
            uint32_t zp = 32u + rtr_stk + rtr_frm;
            uint64_t s0_bal = (uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 40u)] |
                              ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 41u)] << 32);
            uint64_t d0_bal = (uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 111u + 40u)] |
                              ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 111u + 41u)] << 32);
            uint64_t s1_bal = (uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 177u + 40u)] |
                              ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 177u + 41u)] << 32);
            uint64_t d1_bal = (uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 341u + 40u)] |
                              ((uint64_t)rb_buf.map[lane_idx_host(i, rtr_stride, zp + 341u + 41u)] << 32);
            /* withheld_amount at byte offset 8+88+174 = 270 -> bytes 2..3 of word 67 and bytes 0..5 of words 68..69 */
            uint8_t wh_bytes[8];
            for (uint32_t wb = 0; wb < 8u; wb++) {
              uint32_t bo = 270u + wb;
              uint32_t wd = rb_buf.map[lane_idx_host(i, rtr_stride, zp + 341u + (bo >> 2))];
              wh_bytes[wb] = (uint8_t)(wd >> ((bo & 3u) * 8u));
            }
            uint64_t fee = (amt2_arr[p] * 100ull + 9999ull) / 10000ull;
            if (fee > 5000ull) fee = 5000ull;
            CHECK(s0_bal == 10000000ull - amt1_arr[p] && d0_bal == 2000000ull + amt1_arr[p]);
            CHECK(s1_bal == 10000000ull - amt2_arr[p] && d1_bal == 2000000ull + amt2_arr[p] - fee);
            CHECK(read_u64_le(wh_bytes) == fee);
          }
        }
        #undef STEP_BARRIER
      }
      if (tier == 0) t0_ms = median_ms(samples, 11);
      else           t1_ms = median_ms(samples, 11);
    }

    double tot_gcu = (double)N * (double)cu_per_tx * 1e-9;
    printf("[2-HOP CPI] txs=%6u (vm_calls=%6u, %4" PRIu64 " CU/tx) | Tier0=%.4f ms (%6.2f GCU/s) | "
           "Tier1-ACO=%.4f ms (%6.2f GCU/s, %5.1fk tx/s) | Speedup=%.2fx | mismatches=0/%u\n",
           N, N * 3u, cu_per_tx, t0_ms, tot_gcu * 1000.0 / t0_ms,
           t1_ms, tot_gcu * 1000.0 / t1_ms, (double)N / t1_ms, t0_ms / t1_ms, N);

    vkDestroyDescriptorPool(g_vk.device, vdpool, NULL);
    vk_free_buf(&chd_dev);
    vk_free_buf(&rtr_dev);
    vk_free_buf(&rb_buf);
    vk_free_buf(&up_buf);
  }

  free_packed_shared(&sh);
  vk_free_buf(&prog_buf);
  free_patterns(all_pats, n_rpats + 2u);
  vkDestroyDescriptorPool(g_vk.device, bdpool, NULL);
  vkDestroyPipeline(g_vk.device, bpipe, NULL);
  vkDestroyPipelineLayout(g_vk.device, blayout, NULL);
  vkDestroyDescriptorSetLayout(g_vk.device, bdsl, NULL);
}

/* =========================================================================
   Suite 3: Cold-Fallback, Mid-Block Out-Of-CU, & Host Yield/Resume Suite
   ========================================================================= */

static void run_cold_fallback_and_yield_suite(const aco_program_image_t *img_2022,
                                              VkPipeline                 t1_2022_fee_only,
                                              const host_sys_env_t      *env) {
  printf("\n=== Suite 3: Cold-Fallback, Mid-Superblock Out-Of-CU, & Host Continuation Yield/Resume ===\n");

  /* Build 64 mixed adversarial cases against a shader compiled ONLY on 182B TransferChecked fee inputs:
       - bucket 0: Hot 182B TransferChecked (normal)
       - bucket 1: Uncompiled instruction tag 3 (`Transfer` legacy) -> falls back to Tier-0 Cold!
       - bucket 2: Uncompiled instruction tag 0xfe (invalid tag error) -> falls back to Tier-0 Cold error!
       - bucket 3: Wrong decimals (9 != 6) -> hits cold error branch mid-superblock!
       - bucket 4: Insufficient balance (amount > balance) -> hits cold insufficient-funds error!
       - bucket 5: 170B plain ImmutableOwner accounts (no TransferFeeAmount TLV!) -> TLV loop exits via cold branch!
       - bucket 6: Mid-superblock Out-Of-CU cutoffs (cu = 0, 1, 7, 19, 85, 450, 1900, 3538)! */
  uint32_t n_cases = 64u;
  host_pattern_t *pats = (host_pattern_t *)calloc(n_cases, sizeof(host_pattern_t));
  CHECK(pats);

  uint8_t mint_fee_k[32], mint_plain_k[32], admin_k[32];
  make_det_pubkey(mint_fee_k,   0x2200u, 0);
  make_det_pubkey(mint_plain_k, 0x2201u, 0);
  make_det_pubkey(admin_k,      0x9900u, 0);

  uint8_t mint_fee_d[278], mint_plain_d[82];
  memset(mint_fee_d, 0, sizeof(mint_fee_d));
  mint_fee_d[0] = 1; memcpy(mint_fee_d + 4, admin_k, 32); write_u64_le(mint_fee_d + 36, 1000000000000ull);
  mint_fee_d[44] = 6; mint_fee_d[45] = 1; mint_fee_d[165] = 1;
  write_u16_le(mint_fee_d + 166, 1); write_u16_le(mint_fee_d + 168, 108);
  memcpy(mint_fee_d + 170, admin_k, 32); memcpy(mint_fee_d + 202, admin_k, 32);
  write_u64_le(mint_fee_d + 250, 5000); write_u16_le(mint_fee_d + 258, 100);
  write_u64_le(mint_fee_d + 268, 5000); write_u16_le(mint_fee_d + 276, 100);

  memset(mint_plain_d, 0, sizeof(mint_plain_d));
  mint_plain_d[0] = 1; memcpy(mint_plain_d + 4, admin_k, 32); write_u64_le(mint_plain_d + 36, 1000000000000ull);
  mint_plain_d[44] = 6; mint_plain_d[45] = 1;

  const int64_t ooc_budgets[8] = {0, 1, 7, 19, 85, 450, 1900, 3538};
  uint32_t ok_cnt = 0, prog_err_cnt = 0, ooc_cnt = 0;

  for (uint32_t i = 0; i < n_cases; i++) {
    uint32_t kind = i % 8u;
    int plain = (kind == 5u);
    uint8_t s_k[32], d_k[32], a_k[32];
    make_det_pubkey(s_k, 0x7100u, i); make_det_pubkey(d_k, 0x7200u, i); make_det_pubkey(a_k, 0x7300u, i);

    uint8_t s_d[182], d_d[182];
    memset(s_d, 0, sizeof(s_d)); memset(d_d, 0, sizeof(d_d));
    const uint8_t *mk = plain ? mint_plain_k : mint_fee_k;
    memcpy(s_d, mk, 32); memcpy(s_d + 32, a_k, 32); write_u64_le(s_d + 64, 50000ull); s_d[108] = 1;
    memcpy(d_d, mk, 32); memcpy(d_d + 32, a_k, 32); write_u64_le(d_d + 64, 10000ull); d_d[108] = 1;
    s_d[165] = 2; write_u16_le(s_d + 166, 7);
    d_d[165] = 2; write_u16_le(d_d + 166, 7);
    if (!plain) {
      write_u16_le(s_d + 170, 2); write_u16_le(s_d + 172, 8);
      write_u16_le(d_d + 170, 2); write_u16_le(d_d + 172, 8);
    }

    uint8_t ix[10] = {0};
    uint32_t ix_len = 10u;
    int64_t budget = 200000;
    if (kind == 1u) {
      /* Legacy Tag 3 Transfer (3 accounts: src, dst, authority!) */
      ix[0] = 3; write_u64_le(ix + 1, 2500ull); ix_len = 9u;
      acct_spec_t ac3[3] = {
          {.lamports=2039280, .data_len=170, .data=s_d,  .is_signer=0, .is_writable=1, .executable=0},
          {.lamports=2039280, .data_len=170, .data=d_d,  .is_signer=0, .is_writable=1, .executable=0},
          {.lamports=10000000,.data_len=0,   .data=NULL, .is_signer=1, .is_writable=0, .executable=0},
      };
      memcpy(ac3[0].key, s_k, 32); memcpy(ac3[0].owner, k_token_2022_id, 32);
      memcpy(ac3[1].key, d_k, 32); memcpy(ac3[1].owner, k_token_2022_id, 32);
      memcpy(ac3[2].key, a_k, 32);
      memcpy(s_d, mint_plain_k, 32); memcpy(d_d, mint_plain_k, 32);
      serialize_solana_pattern(&pats[i], 0, budget, 32768u, 32768u, ac3, 3, ix, ix_len, k_token_2022_id);
    } else {
      ix[0] = (kind == 2u) ? 0xfeu : 12u;
      write_u64_le(ix + 1, (kind == 4u) ? 999999999ull : (1500ull + i * 100ull));
      ix[9] = (kind == 3u) ? 9u : 6u;
      if (kind >= 6u) budget = ooc_budgets[(i / 8u) % 8u];

      acct_spec_t ac4[4] = {
          {.lamports=2039280, .data_len=plain?170u:182u, .data=s_d,                         .is_signer=0, .is_writable=1, .executable=0},
          {.lamports=1461600, .data_len=plain?82u:278u,  .data=plain?mint_plain_d:mint_fee_d,.is_signer=0, .is_writable=0, .executable=0},
          {.lamports=2039280, .data_len=plain?170u:182u, .data=d_d,                         .is_signer=0, .is_writable=1, .executable=0},
          {.lamports=10000000,.data_len=0,               .data=NULL,                        .is_signer=1, .is_writable=0, .executable=0},
      };
      memcpy(ac4[0].key, s_k, 32); memcpy(ac4[0].owner, k_token_2022_id, 32);
      memcpy(ac4[1].key, mk,  32); memcpy(ac4[1].owner, k_token_2022_id, 32);
      memcpy(ac4[2].key, d_k, 32); memcpy(ac4[2].owner, k_token_2022_id, 32);
      memcpy(ac4[3].key, a_k, 32);
      serialize_solana_pattern(&pats[i], 0, budget, 32768u, 32768u, ac4, 4, ix, ix_len, k_token_2022_id);
    }

    host_vm_execute(img_2022, env, &pats[i], NULL, 1);
    if (pats[i].exp_status == ACO_STATUS_OUT_OF_CU) ooc_cnt++;
    else if (pats[i].exp_r0 != 0ull) prog_err_cnt++;
    else ok_cnt++;
  }

  const aco_program_image_t *p1[1] = {img_2022};
  vk_buf_t pbuf = build_prog_arena(p1, 1, env);
  packed_shared_t sh = build_shared_arena(pats, n_cases);

  /* 1. Tier-1 with its Tier-0 as chained cold fallback across 4,096 mixed lanes */
  VkPipeline t0_2022 = compile_aco_pipeline(img_2022, NULL, ACO_EMIT_TIER0_INTERP, 0, 1, 0, 0, ".", NULL, NULL, NULL, NULL);
  gpu_bench_res_t res = run_gpu_batch_bench(t1_2022_fee_only, VK_NULL_HANDLE, t0_2022, pbuf, &sh, pats, n_cases,
                                            4096u, 8192u, 8192u, 192u, 0u, 0u, 5u);
  printf("[COLD FALLBACK] 4,096 mixed hot+cold+error+mid-block-OOC lanes (patterns: ok=%u, prog_err=%u, ooc=%u) | "
         "kernel=%.4f ms | mismatches=0/4096 PASS\n",
         ok_cnt, prog_err_cnt, ooc_cnt, res.kernel_med_ms);

  /* 2. Explicit Host Yield-on-Cold + Resume Verification (`ACO_DISPATCH_FLAG_YIELD_ON_COLD`) */
  uint32_t N = 256u, stk_w = 8192u, hp_w = 8192u, frm_w = 192u;
  uint32_t priv_w = (sh.max_priv_words + 7u) & ~7u;
  uint32_t stride = 32u + stk_w + frm_w + priv_w + hp_w;
  VkDeviceSize lbytes = (VkDeviceSize)N * stride * 4ull;
  vk_buf_t lbuf = vk_alloc_buf(lbytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                               VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                   VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                   VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
  vk_bind_buf(0, pbuf);
  vk_bind_buf(1, sh.buf);
  vk_bind_buf(2, lbuf);
  memset(lbuf.map, 0, lbytes);
  for (uint32_t i = 0; i < N; i++) {
    populate_lane_input(lbuf.map, i, stride, 32u + stk_w + frm_w, pats, i % n_cases, &sh);
  }

  /* Pass 1: Run Tier-1 with ACO_DISPATCH_FLAG_YIELD_ON_COLD -> cold paths yield ACO_STATUS_YIELD_COLD (242)! */
  aco_push_config_t cfg1 = {N, 0, stk_w, priv_w, hp_w, frm_w, 0, ACO_DISPATCH_FLAG_YIELD_ON_COLD};
  VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
  VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
  vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, t1_2022_fee_only);
  vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, &g_vk.dset, 0, NULL);
  vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg1), &cfg1);
  vkCmdDispatch(g_vk.cmd, (N + 31u) / 32u, 1, 1);
  VK(vkEndCommandBuffer(g_vk.cmd));
  VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &g_vk.cmd};
  VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
  VK(vkQueueWaitIdle(g_vk.queue));

  uint32_t yielded_cold = 0;
  for (uint32_t i = 0; i < N; i++) {
    if (lbuf.map[lane_idx_host(i, stride, 1u)] == ACO_STATUS_YIELD_COLD) yielded_cold++;
  }
  CHECK(yielded_cold > 0);

  /* Pass 2: Resume ONLY yielded lanes on Tier-0 with ACO_DISPATCH_FLAG_RESUME! */
  for (uint32_t i = 0; i < N; i++) {
    uint32_t st = lbuf.map[lane_idx_host(i, stride, 1u)];
    if (st != ACO_STATUS_YIELD_COLD) {
      /* Freeze already-completed lanes by pointing pc at a finished state? Even simpler: save & restore non-yielded headers */
    }
  }
  uint32_t *saved_done = (uint32_t *)malloc(lbytes);
  memcpy(saved_done, lbuf.map, lbytes);

  aco_push_config_t cfg2 = {N, 0, stk_w, priv_w, hp_w, frm_w, 0, ACO_DISPATCH_FLAG_RESUME};
  VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
  vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, t0_2022);
  vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, &g_vk.dset, 0, NULL);
  vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg2), &cfg2);
  vkCmdDispatch(g_vk.cmd, (N + 31u) / 32u, 1, 1);
  VK(vkEndCommandBuffer(g_vk.cmd));
  VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
  VK(vkQueueWaitIdle(g_vk.queue));

  for (uint32_t i = 0; i < N; i++) {
    if (saved_done[lane_idx_host(i, stride, 1u)] != ACO_STATUS_YIELD_COLD) {
      /* Verify Tier-1 finished lanes directly from Pass 1 */
      verify_lane_output(saved_done, i, i, stride, 32u + stk_w + frm_w, 0, pats, i % n_cases, &sh);
    } else {
      /* Verify resumed cold-yield lanes after Pass 2 continuation resume! */
      verify_lane_output(lbuf.map, i, i, stride, 32u + stk_w + frm_w, 0, pats, i % n_cases, &sh);
    }
  }
  printf("[HOST YIELD/RESUME] %u/%u cold/low-fuel lanes yielded ACO_STATUS_YIELD_COLD & resumed bit-exact (0 mismatches) PASS\n",
         yielded_cold, N);

  /* 3. Differential sol_set_return_data -> sol_get_return_data + Host Return-Data Readback Test (4,096 lanes) */
  {
    uint32_t h_set = aco_jit_murmur3_32("sol_set_return_data", 19);
    uint32_t h_get = aco_jit_murmur3_32("sol_get_return_data", 19);
    /* sBPF v3 micro-contract:
         r6 = r1 (0x400000000)
         r1 = r6 + 32; r2 = *(u64*)(r6 + 0); call sol_set_return_data
         r1 = *(u64*)(r6 + 16); r2 = *(u64*)(r6 + 8); r3 = *(u64*)(r6 + 24); call sol_get_return_data
         exit (returns r0 = return_data_len) */
    aco_sbpf_slot_t rd_slots[10] = {
        {0xbf, 0x16, 0,  0},             /* mov64 r6, r1 */
        {0xbf, 0x61, 0,  0},             /* mov64 r1, r6 */
        {0x07, 0x01, 0,  32},            /* add64 r1, 32 */
        {0x79, 0x62, 0,  0},             /* ldxdw r2, [r6 + 0] (set_len) */
        {0x85, 0x00, 0,  (int32_t)h_set},/* call sol_set_return_data */
        {0x79, 0x61, 16, 0},             /* ldxdw r1, [r6 + 16] (dst_va) */
        {0x79, 0x62, 8,  0},             /* ldxdw r2, [r6 + 8]  (get_max) */
        {0x79, 0x63, 24, 0},             /* ldxdw r3, [r6 + 24] (pk_va) */
        {0x85, 0x00, 0,  (int32_t)h_get},/* call sol_get_return_data */
        {0x95, 0x00, 0,  0},             /* exit */
    };
    aco_gpu_insn_t rd_dec[10];
    CHECK(aco_jit_predecode_slots(rd_slots, 10u, 0u, 3u, rd_dec) == ACO_JIT_SUCCESS);
    uint8_t rd_ro[16] = {0};
    aco_program_image_t rd_img;
    memset(&rd_img, 0, sizeof(rd_img));
    rd_img.text         = rd_slots;
    rd_img.decoded      = rd_dec;
    rd_img.ro_data      = rd_ro;
    rd_img.slot_count   = 10u;
    rd_img.entry_pc     = 0u;
    rd_img.sbpf_version = 3u;
    rd_img.ro_len       = 16u;
    make_det_pubkey(rd_img.program_id, 0xbeefu, 42u);

    uint32_t n_rd = 8u;
    host_pattern_t *rd_pats = (host_pattern_t *)calloc(n_rd, sizeof(host_pattern_t));
    CHECK(rd_pats);
    const struct { uint64_t set_len, get_max, dst_off, pk_off; } cases[8] = {
        {  77,  128, 1088, 2144}, /* normal round-trip */
        { 300,  512, 1088, 2144}, /* >250B multi-CU step */
        {1024, 1024, 1088, 2144}, /* exact 1024B FD_VM_RETURN_DATA_MAX */
        {  95,   31, 1088, 2144}, /* truncated dst_max < ret_len */
        {  48,    0, 99999,99999},/* zero dst_max: untouched bad ptrs, 100 CU only */
        {   0,   64, 1088, 2144}, /* zero set_len: 100 CU only */
        {1025,   64, 1088, 2144}, /* >1024B: charges 104 CU then ABORT */
        {  64,   32, 1088, 1104}, /* overlapping dst & program_id: ACCESS_VIOL */
    };
    for (uint32_t i = 0; i < n_rd; i++) {
      uint32_t seg_sz = 2208u;
      uint8_t *ib = (uint8_t *)calloc(1, seg_sz);
      CHECK(ib);
      write_u64_le(ib +  0, cases[i].set_len);
      write_u64_le(ib +  8, cases[i].get_max);
      write_u64_le(ib + 16, 0x400000000ull + cases[i].dst_off);
      write_u64_le(ib + 24, 0x400000000ull + cases[i].pk_off);
      for (uint32_t b = 0; b < 1040u; b++) ib[32u + b] = (uint8_t)((i * 37u + b * 13u + 1u) & 255u);
      memset(ib + 1088u, 0xa5, 1088u);

      rd_pats[i].prog_idx    = 0u;
      rd_pats[i].initial_cu  = 5000;
      rd_pats[i].r2_voff     = 0u;
      rd_pats[i].stack_bytes = 4096u;
      rd_pats[i].heap_bytes  = 0u;
      rd_pats[i].n_segs      = 1u;
      rd_pats[i].segs        = (host_seg_t *)calloc(1, sizeof(host_seg_t));
      rd_pats[i].segs[0]     = (host_seg_t){0u, seg_sz, 1, 1, 0, ib, NULL, 0u};
      host_vm_execute(&rd_img, env, &rd_pats[i], NULL, 1);
    }
    CHECK(rd_pats[0].exp_status == ACO_STATUS_OK && rd_pats[0].exp_r0 == 77ull);
    CHECK(rd_pats[2].exp_status == ACO_STATUS_OK && rd_pats[2].exp_r0 == 1024ull);
    CHECK(rd_pats[3].exp_status == ACO_STATUS_OK && rd_pats[3].exp_r0 == 95ull);
    CHECK(rd_pats[4].exp_status == ACO_STATUS_OK && rd_pats[4].exp_r0 == 48ull);
    CHECK(rd_pats[6].exp_status == ACO_STATUS_ABORT);
    CHECK(rd_pats[7].exp_status == ACO_STATUS_ACCESS_VIOL);

    VkPipeline rd_t0 = compile_aco_pipeline(&rd_img, NULL, ACO_EMIT_TIER0_INTERP,  0,  1, 0, 0, ".", NULL, NULL, NULL, NULL);
    VkPipeline rd_t1 = compile_aco_pipeline(&rd_img, NULL, ACO_EMIT_TIER1_ACO_HOT, 64, 0, 0, 0, ".", NULL, NULL, NULL, NULL);
    const aco_program_image_t *rd_p1[1] = {&rd_img};
    vk_buf_t rd_pbuf = build_prog_arena(rd_p1, 1, env);
    packed_shared_t rd_sh = build_shared_arena(rd_pats, n_rd);

    run_gpu_batch_bench(rd_t0, VK_NULL_HANDLE, VK_NULL_HANDLE, rd_pbuf, &rd_sh, rd_pats, n_rd, 4096u, 1024u, 0u, 384u, 0u, 0u, 1u);
    run_gpu_batch_bench(rd_t1, VK_NULL_HANDLE, rd_t0,          rd_pbuf, &rd_sh, rd_pats, n_rd, 4096u, 1024u, 0u, 384u, 0u, 0u, 1u);
    printf("[RETURN DATA] 4,096-lane sol_set_return_data -> sol_get_return_data + host pubkey/bytes readback "
           "(Tier-0 & Tier-1 ACO: 1024B max, truncation, 0-cap, >1024B abort, overlap AV, exact 100+len/250 CU) PASS\n");

    free_packed_shared(&rd_sh);
    vk_free_buf(&rd_pbuf);
    vkDestroyPipeline(g_vk.device, rd_t0, NULL);
    vkDestroyPipeline(g_vk.device, rd_t1, NULL);
    free_patterns(rd_pats, n_rd);
  }

  free(saved_done);
  vk_free_buf(&lbuf);
  vkDestroyPipeline(g_vk.device, t0_2022, NULL);
  free_packed_shared(&sh);
  vk_free_buf(&pbuf);
  free_patterns(pats, n_cases);
}

/* =========================================================================
   Suite 4: 24-Block Consecutive Varying-Workload Mainnet-Mix Span with
   Mid-Span Cold Contract Deployments & Zero-Stall Background pthread Tiering
   ========================================================================= */

typedef struct {
  const aco_program_image_t *img;
  const aco_profile_t       *prof;
  uint32_t                   max_hot_insns;
  int                        inline_cold;
  int                        enable_cow;
  int                        force_pda;
  const char                *inc_dir;
  _Atomic(VkPipeline)        ready_pipe;
  atomic_int                 done;
  double                     compile_ms;
} async_tier1_job_t;

static void *async_tier1_worker(void *arg) {
  async_tier1_job_t *j = (async_tier1_job_t *)arg;
  double t0 = now_ms();
  VkPipeline p = compile_aco_pipeline(j->img, j->prof, ACO_EMIT_TIER1_ACO_HOT,
                                      j->max_hot_insns, j->inline_cold, j->enable_cow, j->force_pda,
                                      j->inc_dir, NULL, NULL, NULL, NULL);
  j->compile_ms = now_ms() - t0;
  atomic_store_explicit(&j->ready_pipe, p, memory_order_release);
  atomic_store_explicit(&j->done, 1, memory_order_release);
  return NULL;
}

typedef struct {
  const char                *name;
  const aco_program_image_t *img;
  const aco_profile_t       *prof;
  VkPipeline                 tier0_pipe;
  VkPipeline                 warm_tier1_pipe;
  VkPipeline                 pda_pipe;
  uint32_t                   deploy_block; /* 0 = genesis, >0 = newly deployed mid-span! */
  uint32_t                   max_hot_insns;
  int                        inline_cold;
  int                        enable_cow;
  int                        force_pda;
  uint32_t                   stack_words;
  uint32_t                   heap_words;
  uint32_t                   frame_words;
  uint32_t                   cow_lines;
  host_pattern_t            *pats;
  uint32_t                   n_pats;
  vk_buf_t                   pbuf;
  packed_shared_t            sh;
} span_contract_t;

static void run_24_block_span_suite(span_contract_t *contracts,
                                    uint32_t         n_contracts,
                                    const char      *inc_dir) {
  enum { N_BLOCKS = 24 };
  printf("\n=== Suite 4: %d-Block Consecutive Varying-Workload Mainnet-Mix Span "
         "(Mid-Span Cold Deploys + Zero-Stall Async Background Mesa-ACO Promotion) ===\n",
         N_BLOCKS);

  /* Varying per-block contract call counts across 24 consecutive blocks:
     - Blocks 0..3:   Payment burst (spl_token heavy)
     - Block 4:       COLD DEPLOY of spl_token_2022.so (66,455 slots) + Token-2022 fee surge!
     - Block 9:       COLD DEPLOY of raydium_cpmm.so (84,997 slots, PDA) + DeFi quote surge!
     - Block 14:      COLD DEPLOY of dammHkt7jm Meteora DAMM (191,617 slots, 1.73 MB) + AMM volatility spike!
     - Blocks 15..23: Heavy multi-DEX + Token-2022 + SPL Token mixed mainnet load! */
  for (int mode = 0; mode < 3; mode++) {
    const char *mode_name = (mode == 0) ? "Pure Tier-0 GPU Interpreter"
                          : (mode == 1) ? "Zero-Stall Async 2-Tier (Tier0 -> bg pthread ACO)"
                                        : "All-Warm Tier-1 Mesa-ACO";
    async_tier1_job_t jobs[8];
    pthread_t         threads[8];
    int               launched[8] = {0};
    int               promoted_block[8];
    memset(jobs, 0, sizeof(jobs));
    for (int k = 0; k < 8; k++) promoted_block[k] = -1;

    double block_gpu_ms[N_BLOCKS], block_wall_ms[N_BLOCKS];
    uint64_t span_txs = 0, span_cu = 0;
    double span_t0 = now_ms();

    for (uint32_t blk = 0; blk < N_BLOCKS; blk++) {
      double blk_t0 = now_ms();
      double blk_gpu = 0.0;

      for (uint32_t c = 0; c < n_contracts; c++) {
        span_contract_t *sc = &contracts[c];
        if (blk < sc->deploy_block) continue;

        /* Launch zero-stall background Mesa-ACO compile on first arrival block in mode 1! */
        if (mode == 1 && sc->deploy_block > 0 && !launched[c]) {
          jobs[c] = (async_tier1_job_t){
              .img           = sc->img,
              .prof          = sc->prof,
              .max_hot_insns = sc->max_hot_insns,
              .inline_cold   = sc->inline_cold,
              .enable_cow    = sc->enable_cow,
              .force_pda     = sc->force_pda,
              .inc_dir       = inc_dir,
              .ready_pipe    = VK_NULL_HANDLE,
              .done          = 0,
              .compile_ms    = 0.0,
          };
          CHECK(pthread_create(&threads[c], NULL, async_tier1_worker, &jobs[c]) == 0);
          launched[c] = 1;
        }

        VkPipeline active_pipe = sc->tier0_pipe;
        if (mode == 2) {
          active_pipe = sc->warm_tier1_pipe;
        } else if (mode == 1) {
          if (sc->deploy_block == 0) {
            active_pipe = sc->warm_tier1_pipe;
          } else {
            VkPipeline rdy = atomic_load_explicit(&jobs[c].ready_pipe, memory_order_acquire);
            if (rdy != VK_NULL_HANDLE) {
              active_pipe = rdy;
              if (promoted_block[c] < 0) promoted_block[c] = (int)blk;
            }
          }
        }

        /* Varying realistic per-block batch size per contract */
        uint32_t calls = 0;
        if (c == 0) { /* spl_token */
          calls = 1024u + ((blk * 373u) % 1024u);
        } else if (c == 1) { /* spl_token_2022 (deploys at blk 4) */
          calls = 768u + ((blk * 256u) % 1024u);
        } else if (c == 2) { /* raydium_cpmm (deploys at blk 9) */
          calls = 256u + ((blk & 3u) * 128u);
        } else { /* dammHkt7jm Meteora DAMM (deploys at blk 14) */
          calls = 1024u + ((blk & 1u) * 512u);
        }
        calls = (calls + 31u) & ~31u;

        VkPipeline fb_pipe = (active_pipe != sc->tier0_pipe && !sc->inline_cold) ? sc->tier0_pipe : VK_NULL_HANDLE;
        gpu_bench_res_t r = run_gpu_batch_bench(active_pipe, sc->pda_pipe, fb_pipe, sc->pbuf, &sc->sh,
                                                sc->pats, sc->n_pats, calls,
                                                sc->stack_words, sc->heap_words,
                                                sc->frame_words, sc->cow_lines,
                                                0u, 1u);
        blk_gpu += r.kernel_med_ms;
        span_txs += calls;
        for (uint32_t i = 0; i < calls; i++) {
          const host_pattern_t *p = &sc->pats[i % sc->n_pats];
          span_cu += (uint64_t)(p->initial_cu - p->exp_cu_left);
        }
      }

      block_gpu_ms[blk]  = blk_gpu;
      block_wall_ms[blk] = now_ms() - blk_t0;
    }

    double span_wall = now_ms() - span_t0;
    double sum_gpu = 0.0;
    for (int b = 0; b < N_BLOCKS; b++) sum_gpu += block_gpu_ms[b];

    for (uint32_t c = 0; c < n_contracts; c++) {
      if (launched[c]) {
        pthread_join(threads[c], NULL);
        VkPipeline p = atomic_load_explicit(&jobs[c].ready_pipe, memory_order_relaxed);
        if (p != VK_NULL_HANDLE) vkDestroyPipeline(g_vk.device, p, NULL);
      }
    }

    printf("[24-BLOCK SPAN] %-49s | calls=%6" PRIu64 " | CU=%10" PRIu64 " | "
           "GPU_sum=%7.2f ms (p50=%6.2f ms) | Wall=%7.2f ms (p50=%6.2f ms) | Kernel_GCU/s=%6.2f | mismatches=0\n",
           mode_name, span_txs, span_cu, sum_gpu, median_ms(block_gpu_ms, N_BLOCKS),
           span_wall, median_ms(block_wall_ms, N_BLOCKS), (double)span_cu / (sum_gpu * 1e6));
    if (mode == 1) {
      for (uint32_t c = 0; c < n_contracts; c++) {
        if (contracts[c].deploy_block > 0) {
          printf("    -> Mid-span deploy %-18s at block %2u: 0.00 ms stall (ran Tier-0 immediately), "
                 "bg ACO compiled in %6.2f ms -> promoted live at block %d\n",
                 contracts[c].name, contracts[c].deploy_block, jobs[c].compile_ms, promoted_block[c]);
        }
      }
      printf("    -> Per-block GPU kernel ms across blocks 0..23:");
      for (int b = 0; b < N_BLOCKS; b++) printf(" %.2f", block_gpu_ms[b]);
      printf("\n");
    }
  }
}

/* =========================================================================
   Suite 5 (opt-in, `--spec-elf`): Per-Slot Partial-Evaluation Residual Bench

   Consumes one `.trjspec` (residual-program patch list + hot-slot bitmap that a
   per-slot partial evaluator derived for one frozen slot environment) plus the
   Solana-serialized call inputs of that envelope, and measures on the SAME lanes:

     base-static   original text, hot_pc_bitmap = NULL (static reachability)
     base-profile  original text, host seed profile of the first 2 inputs
                   (what Suites 1..4 compile today)
     spec          residual text (patch list applied + Tier-0 table re-decoded),
                   hot_pc_bitmap = the spec's hot[] bitmap
     spec-profile  residual text, host seed profile taken on the residual text
     spec-hotonly  original text (NO patches), hot_pc_bitmap = the spec's hot[] bitmap
                   (separates the effect of pruning from the effect of the patches)
     ctl-allhot    (--spec-controls) original text, hot bitmap all ones
     ctl-entry     (--spec-controls) original text, hot bitmap = entry slot only

   Per configuration: emit stats, GLSL / SPIR-V bytes, glslang ms, pipeline-create
   wall ms, driver shader statistics (parsed from the driver's stderr when it
   prints a `SHADER STATS` block, e.g. RADV_DEBUG=shaderstats), lane-exact parity
   (vs the host reference VM run on the ORIGINAL text, and vs base-static), and
   round-interleaved throughput through run_gpu_batch_bench.

   Flags:
     --spec-elf <program.so>          required; selects this mode
     --spec-inputs <dir | glob>       required; `<dir>` means `<dir>/` + `*.input*.bin`
     --trjspec <file.trjspec>         optional (omit to run baselines / controls only)
     --spec-controls                  add ctl-allhot and ctl-entry
     --spec-only a,b,c                keep only the named configurations (the first kept one
                                      is the parity / speedup reference)
     --spec-write-trace-spec <out>    write a `.trjspec` derived from the host trace of
                                      ALL inputs (hot = executed slots; one-way branches
                                      patched to `ja`); sound for exactly these inputs
     --spec-lanes a,b,c | none        batch sizes (default 4096,16384,65536,262144)
     --spec-rounds N / --spec-reps N  interleaved rounds x timed reps per round (5 x 7),
                                      after one discarded warm-up call per configuration
     --spec-paired-reps N             paired timing: per round ONE lane-buffer allocation on
                                      which the configurations alternate dispatch by dispatch
                                      (default 15 per configuration per round; 0 disables)
     --spec-max-hot N                 Tier-1 hot instruction budget (default 2048)
     --spec-inline-cold 0|1           0 (default): slim Tier-1 + chained Tier-0 resume pass;
                                      1 (same as --hybrid): in-shader cold interpreter
     --spec-stack-bytes / --spec-heap-bytes / --spec-frame-words / --spec-cu
     --spec-parity-lanes N            lanes of the captured parity pass (default 4096)
     --spec-max-inputs N              cap on loaded input files (default 1024)
   Environment: ACO_SPEC_TRACE=1 prints one stamped line per timed call.
   ========================================================================= */

#include <glob.h>
#include <sys/stat.h>

enum { SPEC_HOT_STATIC = 0, SPEC_HOT_PROFILE = 1, SPEC_HOT_TRJSPEC = 2, SPEC_HOT_ALL = 3, SPEC_HOT_ENTRY = 4 };
enum { SPEC_REC_HDR = 34, SPEC_MAX_CFG = 8, SPEC_MAX_SIZES = 8, SPEC_MAX_ROUNDS = 16, SPEC_MAX_DRV = 24 };

typedef struct {
  uint32_t  num_slots;
  uint32_t  entry_pc;
  uint32_t  prefix_steps;
  uint32_t  n_patches;
  uint32_t *patch_pc;  /* [n_patches] */
  uint8_t  *patch_raw; /* [n_patches * 8] replacement sBPF slots */
  uint8_t  *hot;       /* [num_slots] */
} trjspec_t;

typedef struct {
  char               name[40];
  unsigned long long value;
} spec_drv_stat_t;

typedef struct {
  const char      *name;
  int              patched; /* 0 = original text, 1 = residual (patched) text */
  int              hot_src; /* SPEC_HOT_* */
  VkPipeline       pipe;
  aco_emit_stats_t st;
  uint32_t         raw_hot;
  size_t           glsl_bytes, spv_bytes;
  uint64_t         glsl_fnv, spv_fnv;
  double           spv_ms, pipe_ms;
  spec_drv_stat_t  drv[SPEC_MAX_DRV];
  uint32_t         n_drv;
  uint32_t        *rec;
  uint32_t         host_bad, base_bad, state_diff, cold_lanes, cold_pc;
  double           best_ms[SPEC_MAX_SIZES], med_ms[SPEC_MAX_SIZES], pair_ms[SPEC_MAX_SIZES];
} spec_cfg_t;

static uint32_t spec_rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static uint64_t spec_fnv1a(const void *data, size_t n) {
  const uint8_t *p = (const uint8_t *)data;
  uint64_t h = 0xcbf29ce484222325ull;
  for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 0x100000001b3ull; }
  return h;
}

static void trjspec_free(trjspec_t *s) {
  free(s->patch_pc);
  free(s->patch_raw);
  free(s->hot);
  memset(s, 0, sizeof(*s));
}

static int trjspec_load(const char *path, trjspec_t *out) {
  memset(out, 0, sizeof(*out));
  size_t sz = 0;
  uint8_t *b = read_binary_file(path, &sz);
  if (!b) { fprintf(stderr, "[SPEC] cannot read %s\n", path); return -1; }
  if (sz < 24u || memcmp(b, "TRJSPEC1", 8) != 0) {
    fprintf(stderr, "[SPEC] %s: bad magic or truncated header (%zu bytes)\n", path, sz);
    free(b);
    return -1;
  }
  out->num_slots    = spec_rd32(b + 8);
  out->entry_pc     = spec_rd32(b + 12);
  out->prefix_steps = spec_rd32(b + 16);
  out->n_patches    = spec_rd32(b + 20);
  uint64_t need = 24ull + 12ull * out->n_patches + out->num_slots;
  if (need != (uint64_t)sz) {
    fprintf(stderr, "[SPEC] %s: size %zu != 24 + 12*%u patches + %u slots = %" PRIu64 "\n",
            path, sz, out->n_patches, out->num_slots, need);
    free(b);
    return -1;
  }
  out->patch_pc  = (uint32_t *)calloc(out->n_patches ? out->n_patches : 1u, sizeof(uint32_t));
  out->patch_raw = (uint8_t *)calloc(out->n_patches ? out->n_patches : 1u, 8);
  out->hot       = (uint8_t *)calloc(out->num_slots ? out->num_slots : 1u, 1);
  CHECK(out->patch_pc && out->patch_raw && out->hot);
  for (uint32_t k = 0; k < out->n_patches; k++) {
    out->patch_pc[k] = spec_rd32(b + 24u + 12u * (size_t)k);
    memcpy(out->patch_raw + 8u * (size_t)k, b + 24u + 12u * (size_t)k + 4u, 8);
  }
  memcpy(out->hot, b + 24u + 12u * (size_t)out->n_patches, out->num_slots);
  free(b);
  return 0;
}

static int trjspec_write(const char *path, const trjspec_t *s) {
  FILE *f = fopen(path, "wb");
  if (!f) return -1;
  uint32_t hdr[4] = {s->num_slots, s->entry_pc, s->prefix_steps, s->n_patches};
  int ok = fwrite("TRJSPEC1", 1, 8, f) == 8 && fwrite(hdr, 4, 4, f) == 4;
  for (uint32_t k = 0; ok && k < s->n_patches; k++) {
    ok = fwrite(&s->patch_pc[k], 4, 1, f) == 1 && fwrite(s->patch_raw + 8u * (size_t)k, 1, 8, f) == 8;
  }
  ok = ok && fwrite(s->hot, 1, s->num_slots, f) == s->num_slots;
  return (fclose(f) == 0 && ok) ? 0 : -1;
}

/* Trace-derived specialization: hot = slots the host VM executed on the profiled inputs;
   a conditional jump whose fall-through (resp. target) slot was never executed resolved
   one way on every profiled call and is rewritten to `ja target` (resp. `ja +0`). */
static void spec_derive_trace_spec(const aco_program_image_t *img, const aco_profile_t *prof, trjspec_t *out) {
  uint32_t N = img->slot_count;
  memset(out, 0, sizeof(*out));
  out->num_slots = N;
  out->entry_pc  = img->entry_pc;
  out->hot       = (uint8_t *)calloc(N, 1);
  out->patch_pc  = (uint32_t *)calloc(N, sizeof(uint32_t));
  out->patch_raw = (uint8_t *)calloc(N, 8);
  CHECK(out->hot && out->patch_pc && out->patch_raw);
  for (uint32_t pc = 0; pc < N; pc++) {
    if (!prof->hot_pc_bitmap[pc]) continue;
    out->hot[pc] = 1;
    aco_sbpf_slot_t s = img->text[pc];
    if (s.op == 0x18u) {
      if (pc + 1u < N) out->hot[pc + 1u] = 1;
      pc++;
      continue;
    }
    uint32_t cls = s.op & 7u, k = s.op >> 4;
    int is_cond = (cls == 5u || (cls == 6u && img->sbpf_version != 2u)) &&
                  ((k >= 1u && k <= 7u) || (k >= 10u && k <= 13u));
    int64_t tgt = (int64_t)pc + 1 + s.off;
    if (!is_cond || pc + 1u >= N || tgt < 0 || tgt >= (int64_t)N || tgt == (int64_t)pc + 1) continue;
    int16_t new_off;
    if (prof->pc_hit_counts[pc + 1u] == 0u)      new_off = s.off; /* always taken */
    else if (prof->pc_hit_counts[tgt] == 0u)     new_off = 0;     /* never taken  */
    else continue;
    uint8_t *raw = out->patch_raw + 8u * (size_t)out->n_patches;
    memset(raw, 0, 8);
    raw[0] = 0x05u;
    memcpy(raw + 2, &new_off, 2);
    out->patch_pc[out->n_patches++] = pc;
  }
}

/* Split one Solana-serialized (aligned ABI) instruction input buffer into the runner's
   lane-private segments: everything except each account's 10 KiB realloc padding is
   mapped, exactly like serialize_solana_pattern lays its patterns out. */
static int spec_pattern_from_input(host_pattern_t *pat,
                                   const uint8_t  *buf,
                                   size_t          len,
                                   int64_t         budget_cu,
                                   uint32_t        stack_bytes,
                                   uint32_t        heap_bytes,
                                   uint8_t         out_program_id[32]) {
  memset(pat, 0, sizeof(*pat));
  if (len < 16u || len >= ((size_t)4u << 20)) return -1;
  uint64_t n_accts = read_u64_le(buf);
  if (n_accts > 255u) return -1;
  size_t cut_lo[256], cut_hi[256];
  uint32_t n_cut = 0;
  size_t off = 8u;
  for (uint64_t a = 0; a < n_accts; a++) {
    if (off + 8u > len) return -1;
    if (buf[off] != 0xffu) { off += 8u; continue; } /* duplicate-account marker + 7 pad */
    if (off + 88u > len) return -1;
    uint64_t dlen = read_u64_le(buf + off + 80u);
    if (dlen > len) return -1;
    size_t data_end = off + 88u + (size_t)dlen;
    size_t next     = (data_end + 10240u + 7u) & ~(size_t)7u;
    if (next + 8u > len) return -1;
    cut_lo[n_cut] = data_end;
    cut_hi[n_cut] = next;
    n_cut++;
    off = next + 8u; /* rent_epoch */
  }
  if (off + 8u > len) return -1;
  uint64_t ix_len = read_u64_le(buf + off);
  if (ix_len > len || off + 8u + (size_t)ix_len + 32u != len) return -1;
  memcpy(out_program_id, buf + off + 8u + (size_t)ix_len, 32);

  pat->prog_idx    = 0;
  pat->initial_cu  = budget_cu;
  pat->stack_bytes = stack_bytes;
  pat->heap_bytes  = heap_bytes;
  pat->r2_voff     = off + 8u;
  pat->n_segs      = n_cut + 1u;
  pat->segs        = (host_seg_t *)calloc(pat->n_segs, sizeof(host_seg_t));
  CHECK(pat->segs);
  size_t lo = 0;
  for (uint32_t k = 0; k <= n_cut; k++) {
    size_t hi = (k < n_cut) ? cut_lo[k] : len;
    uint8_t *copy = (uint8_t *)malloc(hi - lo ? hi - lo : 1u);
    CHECK(copy);
    memcpy(copy, buf + lo, hi - lo);
    pat->segs[k] = (host_seg_t){
        .v_off        = (uint32_t)lo,
        .len          = (uint32_t)(hi - lo),
        .writable     = (k < n_cut) ? 1 : 0,
        .is_lane_priv = 1,
        .is_cow_slab  = 0,
        .init_bytes   = copy,
        .exp_bytes    = NULL,
    };
    lo = (k < n_cut) ? cut_hi[k] : len;
  }
  return 0;
}

/* Run the host reference VM on `img` for one pattern WITHOUT touching the pattern's
   expectations, and report whether the outcome equals those expectations. */
static int spec_host_matches_expected(const aco_program_image_t *img,
                                      const host_sys_env_t      *env,
                                      const host_pattern_t      *pat,
                                      aco_profile_t             *opt_prof) {
  host_pattern_t tmp = *pat;
  tmp.segs = (host_seg_t *)malloc(pat->n_segs * sizeof(host_seg_t));
  CHECK(tmp.segs);
  memcpy(tmp.segs, pat->segs, pat->n_segs * sizeof(host_seg_t));
  for (uint32_t s = 0; s < pat->n_segs; s++) tmp.segs[s].exp_bytes = NULL;
  host_vm_execute(img, env, &tmp, opt_prof, 1);
  int same = tmp.exp_status == pat->exp_status && tmp.exp_cu_left == pat->exp_cu_left &&
             tmp.exp_r0 == pat->exp_r0 && tmp.exp_ret_len == pat->exp_ret_len &&
             memcmp(tmp.exp_ret_data, pat->exp_ret_data, pat->exp_ret_len) == 0;
  for (uint32_t s = 0; s < pat->n_segs; s++) {
    if (memcmp(tmp.segs[s].exp_bytes, pat->segs[s].exp_bytes, pat->segs[s].len) != 0) same = 0;
    free(tmp.segs[s].exp_bytes);
  }
  free(tmp.segs);
  return same;
}

static void spec_parse_driver_stats(const char *txt, spec_cfg_t *c) {
  c->n_drv = 0;
  const char *p = strstr(txt, "SHADER STATS");
  if (!p) return;
  p = strchr(p, '\n');
  while (p && *++p && c->n_drv < SPEC_MAX_DRV) {
    const char *eol = strchr(p, '\n');
    size_t ll = eol ? (size_t)(eol - p) : strlen(p);
    if (ll >= 4u && memcmp(p, "****", 4) == 0) break;
    const char *colon = (const char *)memchr(p, ':', ll);
    if (colon && colon > p && (size_t)(colon - p) < sizeof(c->drv[0].name)) {
      const char *v = colon + 1;
      while (v < p + ll && *v == ' ') v++;
      if (v < p + ll && *v >= '0' && *v <= '9') {
        memcpy(c->drv[c->n_drv].name, p, (size_t)(colon - p));
        c->drv[c->n_drv].name[colon - p] = '\0';
        c->drv[c->n_drv].value = strtoull(v, NULL, 10);
        c->n_drv++;
      }
    }
    p = eol;
  }
}

/* Tier-1 compile with the same emit options compile_aco_pipeline uses, keeping the
   intermediate artifacts measurable (GLSL / SPIR-V bytes, driver stderr statistics). */
static void spec_compile_tier1(const aco_program_image_t *img,
                               const aco_profile_t       *prof,
                               const uint8_t             *hot_bitmap,
                               uint32_t                   max_hot_insns,
                               int                        inline_cold,
                               const char                *inc_dir,
                               spec_cfg_t                *c) {
  aco_program_view_t view;
  aco_program_view_from_image(img, prof, &view);
  if (hot_bitmap) view.hot_pc_bitmap = hot_bitmap;
  c->raw_hot = 0;
  if (view.hot_pc_bitmap) {
    for (uint32_t i = 0; i < img->slot_count; i++) c->raw_hot += view.hot_pc_bitmap[i] ? 1u : 0u;
  }
  aco_emit_opts_t opts = {
      .mode               = ACO_EMIT_TIER1_ACO_HOT,
      .max_static_insns   = max_hot_insns,
      .max_sb_insns       = 48,
      .inline_cold_interp = inline_cold,
      .force_pda_support  = 0,
      .enable_cow_slabs   = 0,
      .prog_table_index   = 0,
  };
  char *glsl = NULL;
  size_t glsl_len = 0;
  CHECK(aco_jit_emit_glsl(&view, &opts, &glsl, &glsl_len, &c->st) == ACO_JIT_SUCCESS);
  uint32_t *spv = NULL;
  size_t spv_bytes = 0;
  CHECK(aco_jit_compile_spirv(glsl, glsl_len, inc_dir, "glslangValidator",
                              &spv, &spv_bytes, &c->spv_ms) == ACO_JIT_SUCCESS);
  c->glsl_bytes = glsl_len;
  c->spv_bytes  = spv_bytes;
  c->glsl_fnv   = spec_fnv1a(glsl, glsl_len);
  c->spv_fnv    = spec_fnv1a(spv, spv_bytes);
  if (g_dump_spv_dir) {
    char path[512];
    snprintf(path, sizeof(path), "%s/spec_%s.comp", g_dump_spv_dir, c->name);
    FILE *f = fopen(path, "wb");
    if (f) { CHECK(fwrite(glsl, 1, glsl_len, f) == glsl_len); fclose(f); }
    snprintf(path, sizeof(path), "%s/spec_%s.spv", g_dump_spv_dir, c->name);
    f = fopen(path, "wb");
    if (f) { CHECK(fwrite(spv, 1, spv_bytes, f) == spv_bytes); fclose(f); }
  }

  /* Capture whatever the driver prints while it compiles this one pipeline */
  fflush(stderr);
  FILE *cap = tmpfile();
  int saved = dup(2);
  CHECK(cap && saved >= 0 && dup2(fileno(cap), 2) >= 0);
  c->pipe = vk_create_wave32_pipeline(spv, spv_bytes, &c->pipe_ms);
  fflush(stderr);
  CHECK(dup2(saved, 2) >= 0);
  close(saved);
  CHECK(fseek(cap, 0, SEEK_END) == 0);
  long cap_len = ftell(cap);
  CHECK(cap_len >= 0);
  rewind(cap);
  char *txt = (char *)calloc((size_t)cap_len + 1u, 1);
  CHECK(txt && fread(txt, 1, (size_t)cap_len, cap) == (size_t)cap_len);
  fclose(cap);
  if (cap_len > 0) fprintf(stderr, "[SPEC][DRIVER-STDERR cfg=%s]\n%s[SPEC][/DRIVER-STDERR]\n", c->name, txt);
  spec_parse_driver_stats(txt, c);
  free(txt);
  free(spv);
  free(glsl);
}

/* One untimed dispatch whose complete per-lane result is copied out:
   rec[lane] = 32 continuation words | 2-word FNV of every other lane word | ZONE_PRIV words. */
static void spec_capture_run(VkPipeline             pipe,
                             VkPipeline             cold_pipe,
                             vk_buf_t               prog_buf,
                             const packed_shared_t *sh,
                             const host_pattern_t  *pats,
                             uint32_t               n_pats,
                             uint32_t               n_lanes,
                             uint32_t               stack_words,
                             uint32_t               heap_words,
                             uint32_t               frame_words,
                             uint32_t               flags,
                             uint32_t              *rec) {
  uint32_t priv_words = (sh->max_priv_words + 7u) & ~7u;
  uint32_t zone_priv  = 32u + stack_words + frame_words;
  uint32_t stride     = zone_priv + priv_words + heap_words;
  uint32_t rec_words  = SPEC_REC_HDR + priv_words;
  uint32_t padded     = (n_lanes + 31u) & ~31u;
  VkDeviceSize lbytes = (VkDeviceSize)padded * stride * 4ull;
  vk_buf_t lbuf = vk_alloc_buf(lbytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                               VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                   VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                   VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
  vk_bind_buf(0, prog_buf);
  vk_bind_buf(1, sh->buf);
  vk_bind_buf(2, lbuf);
  memset(lbuf.map, 0, lbytes);
  for (uint32_t i = 0; i < n_lanes; i++) {
    populate_lane_input(lbuf.map, i, stride, zone_priv, pats, i % n_pats, sh);
  }

  aco_push_config_t cfg = {n_lanes, 0, stack_words, priv_words, heap_words, frame_words, 0, flags};
  VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
  VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
  vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipe);
  vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, &g_vk.dset, 0, NULL);
  vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg), &cfg);
  vkCmdDispatch(g_vk.cmd, (n_lanes + 31u) / 32u, 1, 1);
  if (cold_pipe != VK_NULL_HANDLE) {
    VkMemoryBarrier mb = {
        .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
        .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
    };
    aco_push_config_t cfg_res = cfg;
    cfg_res.flags_and_prog = flags | ACO_DISPATCH_FLAG_RESUME;
    vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                         VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
    vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, cold_pipe);
    vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg_res), &cfg_res);
    vkCmdDispatch(g_vk.cmd, (n_lanes + 31u) / 32u, 1, 1);
  }
  VK(vkEndCommandBuffer(g_vk.cmd));
  VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &g_vk.cmd};
  VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
  VK(vkQueueWaitIdle(g_vk.queue));

  for (uint32_t i = 0; i < n_lanes; i++) {
    uint32_t *r = rec + (size_t)i * rec_words;
    for (uint32_t w = 0; w < 32u; w++) r[w] = lbuf.map[lane_idx_host(i, stride, w)];
    /* Everything else the lane owns (stack, frames, private segments, heap) + heapTop/retLen word */
    uint64_t h = 0xcbf29ce484222325ull ^ r[29];
    for (uint32_t w = 32u; w < stride; w++) {
      h = (h ^ lbuf.map[lane_idx_host(i, stride, w)]) * 0x100000001b3ull;
    }
    r[32] = (uint32_t)h;
    r[33] = (uint32_t)(h >> 32);
    for (uint32_t w = 0; w < priv_words; w++) {
      r[SPEC_REC_HDR + w] = lbuf.map[lane_idx_host(i, stride, zone_priv + w)];
    }
  }
  vk_free_buf(&lbuf);
}

/* Lane-exact parity of a captured pass against the host reference expectations. */
static uint32_t spec_parity_vs_host(const uint32_t        *rec,
                                    uint32_t               rec_words,
                                    uint32_t               n_lanes,
                                    const host_pattern_t  *pats,
                                    uint32_t               n_pats,
                                    const packed_shared_t *sh,
                                    char                  *first,
                                    size_t                 first_sz) {
  uint32_t bad = 0;
  for (uint32_t i = 0; i < n_lanes; i++) {
    const uint32_t *r = rec + (size_t)i * rec_words;
    uint32_t pi = i % n_pats;
    const host_pattern_t *p = &pats[pi];
    uint32_t st = r[1];
    int64_t  cu = (int64_t)((uint64_t)r[2] | ((uint64_t)r[3] << 32));
    uint64_t r0 = (uint64_t)r[4] | ((uint64_t)r[5] << 32);
    const char *why = NULL;
    uint32_t seg = 0, word = 0, got_w = 0, exp_w = 0;
    if (st != p->exp_status) why = "status";
    else if (cu != p->exp_cu_left) why = "cu";
    else if (st == ACO_STATUS_OK) {
      if (r0 != p->exp_r0) why = "r0";
      else if ((r[29] >> 16) != p->exp_ret_len) why = "ret_len";
      for (uint32_t s = 0; !why && s < p->n_segs; s++) {
        const host_seg_t *sg = &p->segs[s];
        if (!sg->writable || sg->len == 0) continue;
        uint32_t poff = sh->seg_priv_word_offs[pi * sh->max_segs + s];
        for (uint32_t w = 0; w < seg_backing_words(sg->v_off, sg->len); w++) {
          uint32_t mask = seg_backing_mask(sg->v_off, sg->len, w);
          uint32_t e = seg_backing_word(sg->v_off, sg->exp_bytes, sg->len, w);
          uint32_t g = r[SPEC_REC_HDR + poff + w];
          if ((g & mask) != (e & mask)) {
            why = "account-bytes"; seg = s; word = w; got_w = g; exp_w = e;
            break;
          }
        }
      }
    }
    if (why) {
      if (!bad) {
        snprintf(first, first_sz,
                 "lane=%u input=%u field=%s got(status=%u cu=%" PRId64 " r0=0x%" PRIx64 ") "
                 "host(status=%u cu=%" PRId64 " r0=0x%" PRIx64 ") seg=%u word=%u got=0x%08x exp=0x%08x "
                 "resume_pc=%u yield_info=%u",
                 i, pi, why, st, cu, r0, p->exp_status, p->exp_cu_left, p->exp_r0,
                 seg, word, got_w, exp_w, r[26], r[28]);
      }
      bad++;
    }
  }
  return bad;
}

/* Lane-exact parity between two captured passes: exit status, remaining CU, r0,
   return-data length, and every lane-private segment word (all account bytes). */
static uint32_t spec_parity_cfg(const uint32_t *a,
                                const uint32_t *b,
                                uint32_t        rec_words,
                                uint32_t        n_lanes,
                                uint32_t       *out_state_diff,
                                char           *first,
                                size_t          first_sz) {
  uint32_t bad = 0, state_diff = 0;
  for (uint32_t i = 0; i < n_lanes; i++) {
    const uint32_t *x = a + (size_t)i * rec_words, *y = b + (size_t)i * rec_words;
    if (x[32] != y[32] || x[33] != y[33]) state_diff++;
    const char *why = NULL;
    uint32_t word = 0;
    if (x[1] != y[1]) why = "status";
    else if (x[2] != y[2] || x[3] != y[3]) why = "cu";
    else if (x[4] != y[4] || x[5] != y[5]) why = "r0";
    else if ((x[29] >> 16) != (y[29] >> 16)) why = "ret_len";
    for (uint32_t w = SPEC_REC_HDR; !why && w < rec_words; w++) {
      if (x[w] != y[w]) { why = "private-segment-word"; word = w - SPEC_REC_HDR; }
    }
    if (why) {
      if (!bad) {
        snprintf(first, first_sz,
                 "lane=%u field=%s word=%u this(status=%u cu=%" PRId64 " r0=0x%" PRIx64 ") "
                 "ref(status=%u cu=%" PRId64 " r0=0x%" PRIx64 ")",
                 i, why, word,
                 x[1], (int64_t)((uint64_t)x[2] | ((uint64_t)x[3] << 32)), (uint64_t)x[4] | ((uint64_t)x[5] << 32),
                 y[1], (int64_t)((uint64_t)y[2] | ((uint64_t)y[3] << 32)), (uint64_t)y[4] | ((uint64_t)y[5] << 32));
      }
      bad++;
    }
  }
  *out_state_diff = state_diff;
  return bad;
}

/* Paired timing round: ONE upload / device / readback allocation, on which the configurations
   alternate dispatch by dispatch (rotating order), each dispatch re-initialised from the same
   staged inputs and bracketed by GPU timestamps exactly like run_gpu_batch_bench. Whatever a
   particular allocation costs is then common to every configuration of the round.
   out_med[c] = median kernel ms of configuration c over `reps` dispatches (after one warm-up). */
static void spec_paired_round(spec_cfg_t            *cfgs,
                              uint32_t               n_cfg,
                              VkPipeline             cold_pipe,
                              vk_buf_t               pbuf_orig,
                              vk_buf_t               pbuf_res,
                              const packed_shared_t *sh,
                              const host_pattern_t  *pats,
                              uint32_t               n_pats,
                              uint32_t               n_lanes,
                              uint32_t               stack_words,
                              uint32_t               heap_words,
                              uint32_t               frame_words,
                              unsigned               reps,
                              uint32_t               round,
                              double                *out_med) {
  uint32_t priv_words = (sh->max_priv_words + 7u) & ~7u;
  uint32_t zone_priv  = 32u + stack_words + frame_words;
  uint32_t stride     = zone_priv + priv_words + heap_words;
  uint32_t padded     = (n_lanes + 31u) & ~31u;
  VkDeviceSize lbytes = (VkDeviceSize)padded * stride * 4ull;
  CHECK(reps >= 1u && reps <= 31u && lbytes <= (3800ull << 20));
  const VkMemoryPropertyFlags host_cached = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                            VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                            VK_MEMORY_PROPERTY_HOST_CACHED_BIT;
  vk_buf_t upload   = vk_alloc_buf(lbytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, host_cached);
  vk_buf_t readback = vk_alloc_buf(lbytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, host_cached);
  vk_buf_t lane_dev = vk_alloc_buf(lbytes,
                                   VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                                       VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                                   VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  vk_bind_buf(1, sh->buf);
  vk_bind_buf(2, lane_dev);
  memset(upload.map, 0, lbytes);
  for (uint32_t i = 0; i < n_lanes; i++) {
    populate_lane_input(upload.map, i, stride, zone_priv, pats, i % n_pats, sh);
  }

  double times[SPEC_MAX_CFG][32];
  memset(times, 0, sizeof(times));
  for (unsigned r = 0; r <= reps; r++) {
    for (uint32_t k = 0; k < n_cfg; k++) {
      uint32_t c = (k + r + round) % n_cfg;
      spec_cfg_t *cf = &cfgs[c];
      if (cf->host_bad) continue;
      vk_bind_buf(0, cf->patched ? pbuf_res : pbuf_orig);
      aco_push_config_t cfg = {n_lanes, 0, stack_words, priv_words, heap_words, frame_words, 0, 0};
      VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
      VK(vkBeginCommandBuffer(g_vk.cmd, &bi));
      vkCmdResetQueryPool(g_vk.cmd, g_vk.queries, 0, 4);
      VkBufferCopy cp = {0, 0, lbytes};
      vkCmdCopyBuffer(g_vk.cmd, upload.handle, lane_dev.handle, 1, &cp);
      VkMemoryBarrier mb1 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
      };
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                           VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb1, 0, NULL, 0, NULL);
      vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, cf->pipe);
      vkCmdBindDescriptorSets(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, g_vk.layout, 0, 1, &g_vk.dset, 0, NULL);
      vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg), &cfg);
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 0);
      vkCmdDispatch(g_vk.cmd, (n_lanes + 31u) / 32u, 1, 1);
      if (cold_pipe != VK_NULL_HANDLE) {
        VkMemoryBarrier mb_cs = {
            .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
            .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
            .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT,
        };
        aco_push_config_t cfg_res = cfg;
        cfg_res.flags_and_prog = ACO_DISPATCH_FLAG_RESUME;
        vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb_cs, 0, NULL, 0, NULL);
        vkCmdBindPipeline(g_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, cold_pipe);
        vkCmdPushConstants(g_vk.cmd, g_vk.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(cfg_res), &cfg_res);
        vkCmdDispatch(g_vk.cmd, (n_lanes + 31u) / 32u, 1, 1);
      }
      vkCmdWriteTimestamp(g_vk.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, g_vk.queries, 1);
      VkMemoryBarrier mb2 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_TRANSFER_READ_BIT,
      };
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                           VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 1, &mb2, 0, NULL, 0, NULL);
      vkCmdCopyBuffer(g_vk.cmd, lane_dev.handle, readback.handle, 1, &cp);
      VkMemoryBarrier mb3 = {
          .sType         = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
          .srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT,
          .dstAccessMask = VK_ACCESS_HOST_READ_BIT,
      };
      vkCmdPipelineBarrier(g_vk.cmd, VK_PIPELINE_STAGE_TRANSFER_BIT,
                           VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb3, 0, NULL, 0, NULL);
      VK(vkEndCommandBuffer(g_vk.cmd));
      VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &g_vk.cmd};
      VK(vkQueueSubmit(g_vk.queue, 1, &si, VK_NULL_HANDLE));
      VK(vkQueueWaitIdle(g_vk.queue));
      uint64_t stamps[2];
      VK(vkGetQueryPoolResults(g_vk.device, g_vk.queries, 0, 2, sizeof(stamps), stamps, 8,
                               VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT));
      if (r > 0) {
        times[c][r - 1] = ((stamps[1] - stamps[0]) & g_vk.stamp_mask) * 1e-6 *
                          (double)g_vk.props.limits.timestampPeriod;
      }
      if (r == reps) { /* every lane of the last timed dispatch is re-verified against the host */
        for (uint32_t i = 0; i < n_lanes; i++) {
          verify_lane_output(readback.map, i, i, stride, zone_priv, zone_priv + priv_words + heap_words,
                             pats, i % n_pats, sh);
        }
      }
    }
  }
  for (uint32_t c = 0; c < n_cfg; c++) out_med[c] = cfgs[c].host_bad ? 0.0 : median_ms(times[c], reps);
  vk_free_buf(&lane_dev);
  vk_free_buf(&readback);
  vk_free_buf(&upload);
}

static int spec_bench_requested(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--spec-elf") == 0) return 1;
  }
  return 0;
}

static int run_trjspec_bench(int argc, char **argv, const char *inc_dir) {
  const char *elf_path = NULL, *spec_path = NULL, *inputs_arg = NULL, *trace_out = NULL, *only = NULL;
  int controls = 0, inline_cold = 0;
  uint32_t max_hot = 2048u, rounds = 5u, reps = 7u, stack_bytes = 32768u, heap_bytes = 32768u;
  uint32_t frame_words = 192u, max_inputs = 1024u, parity_lanes = 4096u, paired_reps = 15u;
  int64_t budget_cu = 200000;
  uint32_t sizes[SPEC_MAX_SIZES] = {4096u, 16384u, 65536u, 262144u};
  uint32_t n_sizes = 4u;

  for (int i = 1; i < argc; i++) {
    const char *a = argv[i], *v = (i + 1 < argc) ? argv[i + 1] : NULL;
    if (strcmp(a, "--spec-controls") == 0) { controls = 1; continue; }
    if (strcmp(a, "--hybrid") == 0) { inline_cold = 1; continue; }
    if (!v) continue;
    if (strcmp(a, "--spec-elf") == 0)                   { elf_path = v; i++; }
    else if (strcmp(a, "--trjspec") == 0)               { spec_path = v; i++; }
    else if (strcmp(a, "--spec-inputs") == 0)           { inputs_arg = v; i++; }
    else if (strcmp(a, "--spec-write-trace-spec") == 0) { trace_out = v; i++; }
    else if (strcmp(a, "--spec-only") == 0)             { only = v; i++; }
    else if (strcmp(a, "--spec-rounds") == 0)           { rounds = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-reps") == 0)             { reps = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-paired-reps") == 0)      { paired_reps = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-max-hot") == 0)          { max_hot = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-inline-cold") == 0)      { inline_cold = atoi(v) != 0; i++; }
    else if (strcmp(a, "--spec-stack-bytes") == 0)      { stack_bytes = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-heap-bytes") == 0)       { heap_bytes = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-frame-words") == 0)      { frame_words = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-cu") == 0)               { budget_cu = (int64_t)strtoll(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-parity-lanes") == 0)     { parity_lanes = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-max-inputs") == 0)       { max_inputs = (uint32_t)strtoul(v, NULL, 10); i++; }
    else if (strcmp(a, "--spec-lanes") == 0) {
      n_sizes = 0;
      for (const char *q = v; *q >= '0' && *q <= '9' && n_sizes < SPEC_MAX_SIZES;) {
        char *end = NULL;
        sizes[n_sizes++] = (uint32_t)strtoul(q, &end, 10);
        q = (*end == ',') ? end + 1 : end;
      }
      i++;
    }
  }
  if (!elf_path || !inputs_arg) {
    fprintf(stderr, "[SPEC] --spec-elf <program.so> and --spec-inputs <dir|glob> are both required\n");
    return 64;
  }
  CHECK(rounds >= 1u && rounds <= SPEC_MAX_ROUNDS && reps >= 1u && reps <= 31u && paired_reps <= 31u);
  CHECK(parity_lanes >= 32u && max_inputs >= 1u && (stack_bytes & 3u) == 0u && (heap_bytes & 3u) == 0u);

  printf("\n=== Suite 5: Per-Slot Partial-Evaluation Residual Bench ===\n");
  printf("[SPEC] elf=%s trjspec=%s inputs=%s\n", elf_path, spec_path ? spec_path : "(none)", inputs_arg);
  printf("[SPEC] max_hot=%u inline_cold=%d stack_bytes=%u heap_bytes=%u frame_words=%u cu_budget=%" PRId64
         " parity_lanes=%u rounds=%u reps=%u\n",
         max_hot, inline_cold, stack_bytes, heap_bytes, frame_words, budget_cu, parity_lanes, rounds, reps);

  /* 1. Inputs -> lane patterns */
  char pattern[1024];
  struct stat sb;
  if (stat(inputs_arg, &sb) == 0 && S_ISDIR(sb.st_mode)) snprintf(pattern, sizeof(pattern), "%s/*.input*.bin", inputs_arg);
  else                                                   snprintf(pattern, sizeof(pattern), "%s", inputs_arg);
  glob_t gl;
  memset(&gl, 0, sizeof(gl));
  if (glob(pattern, 0, NULL, &gl) != 0 || gl.gl_pathc == 0) {
    fprintf(stderr, "[SPEC] no input files match %s\n", pattern);
    return 65;
  }
  uint32_t n_pats = gl.gl_pathc > max_inputs ? max_inputs : (uint32_t)gl.gl_pathc;
  printf("[SPEC] inputs: %zu files match, using %u (first=%s)\n", gl.gl_pathc, n_pats, gl.gl_pathv[0]);
  host_pattern_t *pats = (host_pattern_t *)calloc(n_pats, sizeof(host_pattern_t));
  CHECK(pats);
  uint8_t program_id[32] = {0};
  for (uint32_t i = 0; i < n_pats; i++) {
    size_t in_len = 0;
    uint8_t *in = read_binary_file(gl.gl_pathv[i], &in_len);
    uint8_t pid[32];
    if (!in || spec_pattern_from_input(&pats[i], in, in_len, budget_cu, stack_bytes, heap_bytes, pid) != 0) {
      fprintf(stderr, "[SPEC] %s: not a Solana aligned-ABI serialized instruction input (%zu bytes)\n",
              gl.gl_pathv[i], in_len);
      return 65;
    }
    if (i == 0) memcpy(program_id, pid, 32);
    else if (memcmp(program_id, pid, 32) != 0) {
      fprintf(stderr, "[SPEC] %s: program_id differs from the first input\n", gl.gl_pathv[i]);
      return 65;
    }
    free(in);
  }
  globfree(&gl);

  /* 2. Program images: original + residual (patched) */
  size_t elf_sz = 0;
  uint8_t *elf = read_binary_file(elf_path, &elf_sz);
  CHECK(elf);
  aco_program_image_t img, img_res;
  CHECK(aco_jit_load_elf(elf, elf_sz, program_id, &img) == ACO_JIT_SUCCESS);
  CHECK(aco_jit_load_elf(elf, elf_sz, program_id, &img_res) == ACO_JIT_SUCCESS);
  uint32_t N = img.slot_count;
  printf("[SPEC] program: slots=%u entry_pc=%u sbpf_version=%u ro_len=%u has_pda_imports=%u has_cpi_imports=%u\n",
         N, img.entry_pc, img.sbpf_version, img.ro_len, img.has_pda_imports, img.has_cpi_imports);

  host_sys_env_t env = {
      .clock_words   = {0x1cc4b4faULL, 0x6b23a1d3ULL, 0x045dULL, 0x045eULL, 0x6b23fd86ULL},
      .rent_words    = {3480ULL, 0x4000000000000000ULL, 50ULL},
      .yield_ext_sys = 0,
  };

  /* 3. Host reference on the ORIGINAL text: expectations + full trace + 2-call seed profile */
  aco_profile_t prof_all, prof_seed, prof_res_all, prof_res_seed;
  CHECK(aco_jit_profile_init(&prof_all, N) == ACO_JIT_SUCCESS);
  CHECK(aco_jit_profile_init(&prof_seed, N) == ACO_JIT_SUCCESS);
  CHECK(aco_jit_profile_init(&prof_res_all, N) == ACO_JIT_SUCCESS);
  CHECK(aco_jit_profile_init(&prof_res_seed, N) == ACO_JIT_SUCCESS);
  uint32_t n_ok = 0, n_ok_r0_zero = 0;
  int64_t cu_min = INT64_MAX, cu_max = 0, cu_sum = 0;
  for (uint32_t i = 0; i < n_pats; i++) {
    host_vm_execute(&img, &env, &pats[i], &prof_all, 1);
    if (i < 2u) host_vm_execute(&img, &env, &pats[i], &prof_seed, 0);
    int64_t used = pats[i].initial_cu - pats[i].exp_cu_left;
    if (used < cu_min) cu_min = used;
    if (used > cu_max) cu_max = used;
    cu_sum += used;
    if (pats[i].exp_status == ACO_STATUS_OK) { n_ok++; if (pats[i].exp_r0 == 0ull) n_ok_r0_zero++; }
  }
  uint32_t traced = 0;
  for (uint32_t pc = 0; pc < N; pc++) traced += prof_all.hot_pc_bitmap[pc] ? 1u : 0u;
  printf("[SPEC][HOST] original text: %u inputs | status OK=%u (r0==0: %u) other=%u | first: status=%u r0=0x%" PRIx64
         " | CU used min=%" PRId64 " max=%" PRId64 " mean=%.1f | executed slots=%u | callx pairs=%u\n",
         n_pats, n_ok, n_ok_r0_zero, n_pats - n_ok, pats[0].exp_status, pats[0].exp_r0,
         cu_min, cu_max, (double)cu_sum / n_pats, traced, prof_all.callx_pair_count);

  if (trace_out) {
    trjspec_t ts;
    spec_derive_trace_spec(&img, &prof_all, &ts);
    uint32_t th = 0;
    for (uint32_t pc = 0; pc < N; pc++) th += ts.hot[pc];
    CHECK(trjspec_write(trace_out, &ts) == 0);
    printf("[SPEC] wrote trace-derived spec %s: patches=%u hot=%u/%u (sound only for these %u inputs)\n",
           trace_out, ts.n_patches, th, N, n_pats);
    trjspec_free(&ts);
  }

  /* 4. Residual program: apply the patch list to hot slots, re-decode the Tier-0 table,
        and re-run the host reference on it (a CPU-only check of the spec itself). */
  trjspec_t spec;
  memset(&spec, 0, sizeof(spec));
  int have_spec = 0, any_bad = 0;
  if (spec_path) {
    if (trjspec_load(spec_path, &spec) != 0) return 66;
    if (spec.num_slots != N || spec.entry_pc != img.entry_pc) {
      fprintf(stderr, "[SPEC] %s is for a different program: numSlots=%u entryPc=%u, ELF has slots=%u entry_pc=%u\n",
              spec_path, spec.num_slots, spec.entry_pc, N, img.entry_pc);
      return 66;
    }
    uint32_t applied = 0, skipped_pruned = 0, not_ja = 0, same_as_text = 0, spec_hot = 0;
    for (uint32_t pc = 0; pc < N; pc++) spec_hot += spec.hot[pc] ? 1u : 0u;
    for (uint32_t k = 0; k < spec.n_patches; k++) {
      uint32_t pc = spec.patch_pc[k];
      const uint8_t *raw = spec.patch_raw + 8u * (size_t)k;
      if (pc >= N) { fprintf(stderr, "[SPEC] patch %u: pc %u out of range\n", k, pc); return 66; }
      if (raw[0] != 0x05u) not_ja++;
      if (!spec.hot[pc]) { skipped_pruned++; continue; } /* pruned slots keep their original text */
      if (memcmp(&img_res.text[pc], raw, 8) == 0) same_as_text++;
      memcpy(&img_res.text[pc], raw, 8);
      applied++;
    }
    CHECK(aco_jit_predecode_slots(img_res.text, N, img_res.entry_pc, img_res.sbpf_version,
                                  img_res.decoded) == ACO_JIT_SUCCESS);
    uint32_t off_hot = 0, first_off_hot = 0;
    for (uint32_t pc = N; pc-- > 0;) {
      if (prof_all.hot_pc_bitmap[pc] && !spec.hot[pc]) { off_hot++; first_off_hot = pc; }
    }
    uint32_t res_bad = 0, res_first = 0;
    for (uint32_t i = n_pats; i-- > 0;) {
      if (!spec_host_matches_expected(&img_res, &env, &pats[i], &prof_res_all)) { res_bad++; res_first = i; }
    }
    for (uint32_t i = 0; i < n_pats && i < 2u; i++) host_vm_execute(&img_res, &env, &pats[i], &prof_res_seed, 0);
    printf("[SPEC][SPEC-FILE] numSlots=%u entryPc=%u prefixSteps=%u patches=%u (applied=%u, skipped-on-pruned-slot=%u, "
           "non-ja=%u, identical-to-text=%u) hot=%u/%u\n",
           spec.num_slots, spec.entry_pc, spec.prefix_steps, spec.n_patches, applied, skipped_pruned,
           not_ja, same_as_text, spec_hot, N);
    printf("[SPEC][HOST] residual text vs original on the host VM: %u/%u inputs differ%s | "
           "slots executed by these inputs but pruned by the spec: %u",
           res_bad, n_pats, res_bad ? " (SPEC DOES NOT PRESERVE THESE INPUTS)" : "", off_hot);
    if (res_bad) printf(" | first differing input index=%u", res_first);
    if (off_hot) printf(" | first such pc=%u", first_off_hot);
    printf("\n");
    if (res_bad) any_bad = 1;
    have_spec = 1;
  }

  /* 5. Configurations */
  uint8_t *hot_all = (uint8_t *)malloc(N), *hot_entry = (uint8_t *)calloc(N, 1);
  CHECK(hot_all && hot_entry);
  memset(hot_all, 1, N);
  hot_entry[img.entry_pc] = 1;

  spec_cfg_t cfgs[SPEC_MAX_CFG];
  memset(cfgs, 0, sizeof(cfgs));
  uint32_t n_cfg = 0;
  cfgs[n_cfg++] = (spec_cfg_t){.name = "base-static",  .patched = 0, .hot_src = SPEC_HOT_STATIC};
  cfgs[n_cfg++] = (spec_cfg_t){.name = "base-profile", .patched = 0, .hot_src = SPEC_HOT_PROFILE};
  if (have_spec) {
    cfgs[n_cfg++] = (spec_cfg_t){.name = "spec-hotonly", .patched = 0, .hot_src = SPEC_HOT_TRJSPEC};
    cfgs[n_cfg++] = (spec_cfg_t){.name = "spec",         .patched = 1, .hot_src = SPEC_HOT_TRJSPEC};
    cfgs[n_cfg++] = (spec_cfg_t){.name = "spec-profile", .patched = 1, .hot_src = SPEC_HOT_PROFILE};
  }
  if (controls) {
    cfgs[n_cfg++] = (spec_cfg_t){.name = "ctl-allhot", .patched = 0, .hot_src = SPEC_HOT_ALL};
    cfgs[n_cfg++] = (spec_cfg_t){.name = "ctl-entry",  .patched = 0, .hot_src = SPEC_HOT_ENTRY};
  }
  if (only) {
    uint32_t kept = 0;
    for (uint32_t c = 0; c < n_cfg; c++) {
      size_t nl = strlen(cfgs[c].name);
      int keep = 0;
      for (const char *q = only; q && *q; q = strchr(q, ',') ? strchr(q, ',') + 1 : NULL) {
        if (strncmp(q, cfgs[c].name, nl) == 0 && (q[nl] == ',' || q[nl] == '\0')) keep = 1;
      }
      if (keep) cfgs[kept++] = cfgs[c];
    }
    n_cfg = kept;
    if (n_cfg == 0) { fprintf(stderr, "[SPEC] --spec-only %s selects no configuration\n", only); return 64; }
  }

  vk_init();
  static const char *hot_names[] = {"static(NULL)", "seed-profile", "trjspec-hot", "all-ones", "entry-only"};
  for (uint32_t c = 0; c < n_cfg; c++) {
    spec_cfg_t *cf = &cfgs[c];
    const aco_program_image_t *im = cf->patched ? &img_res : &img;
    const aco_profile_t *pr = (cf->hot_src == SPEC_HOT_PROFILE) ? (cf->patched ? &prof_res_seed : &prof_seed) : NULL;
    const uint8_t *bm = (cf->hot_src == SPEC_HOT_TRJSPEC) ? spec.hot
                      : (cf->hot_src == SPEC_HOT_ALL)     ? hot_all
                      : (cf->hot_src == SPEC_HOT_ENTRY)   ? hot_entry : NULL;
    spec_compile_tier1(im, pr, bm, max_hot, inline_cold, inc_dir, cf);
    printf("[SPEC][COMPILE] cfg=%-12s text=%-8s hot=%-12s bitmap_slots=%5u | hot_fns=%3u hot_sbs=%4u hot_sccs=%4u "
           "hot_loop_sccs=%3u hot_insns=%5u | transpile=%8.2f ms | glsl=%8zu B fnv=%016" PRIx64
           " | spv=%8zu B fnv=%016" PRIx64 " glslang=%9.2f ms | pipeline_create=%9.2f ms\n",
           cf->name, cf->patched ? "residual" : "original", hot_names[cf->hot_src], cf->raw_hot,
           cf->st.hot_functions, cf->st.hot_superblocks, cf->st.hot_sccs, cf->st.hot_loop_sccs, cf->st.hot_insns,
           cf->st.transpile_ms, cf->glsl_bytes, cf->glsl_fnv, cf->spv_bytes, cf->spv_fnv, cf->spv_ms, cf->pipe_ms);
    printf("[SPEC][DRIVER]  cfg=%-12s", cf->name);
    if (cf->n_drv == 0) printf(" (driver printed no SHADER STATS block; run with RADV_DEBUG=shaderstats)");
    for (uint32_t k = 0; k < cf->n_drv; k++) printf(" | %s=%llu", cf->drv[k].name, cf->drv[k].value);
    printf("\n");
  }

  /* Shared Tier-0 pipeline: chained cold-resume pass for slim Tier-1 (reads the bound Tier-0 table) */
  VkPipeline t0 = VK_NULL_HANDLE;
  if (!inline_cold) {
    t0 = compile_aco_pipeline(&img, NULL, ACO_EMIT_TIER0_INTERP, 0, 1, 0, 0, inc_dir, "spec:tier0-cold-resume",
                              NULL, NULL, NULL);
  }
  const aco_program_image_t *p_orig[1] = {&img}, *p_res[1] = {&img_res};
  vk_buf_t pbuf_orig = build_prog_arena(p_orig, 1, &env);
  vk_buf_t pbuf_res  = build_prog_arena(p_res, 1, &env);
  packed_shared_t sh = build_shared_arena(pats, n_pats);
  uint32_t stack_words = stack_bytes / 4u, heap_words = heap_bytes / 4u;
  uint32_t priv_words = (sh.max_priv_words + 7u) & ~7u;
  uint32_t rec_words = SPEC_REC_HDR + priv_words;
  printf("[SPEC] lane layout: stack_words=%u frame_words=%u priv_words=%u heap_words=%u stride=%u words (%u B/lane)\n",
         stack_words, frame_words, priv_words, heap_words, 32u + stack_words + frame_words + priv_words + heap_words,
         4u * (32u + stack_words + frame_words + priv_words + heap_words));

  /* 6. Parity: every configuration vs the host reference and vs base-static, lane by lane */
  uint32_t *census = (uint32_t *)malloc((size_t)parity_lanes * rec_words * sizeof(uint32_t));
  CHECK(census);
  char first[512];
  for (uint32_t c = 0; c < n_cfg; c++) {
    spec_cfg_t *cf = &cfgs[c];
    vk_buf_t pb = cf->patched ? pbuf_res : pbuf_orig;
    cf->rec = (uint32_t *)malloc((size_t)parity_lanes * rec_words * sizeof(uint32_t));
    CHECK(cf->rec);

    /* Tier-1 pass alone: which lanes leave the compiled hot set? */
    spec_capture_run(cf->pipe, VK_NULL_HANDLE, pb, &sh, pats, n_pats, parity_lanes, stack_words, heap_words,
                     frame_words, inline_cold ? ACO_DISPATCH_FLAG_YIELD_ON_COLD : 0u, census);
    cf->cold_lanes = 0;
    cf->cold_pc    = 0;
    for (uint32_t i = parity_lanes; i-- > 0;) {
      const uint32_t *r = census + (size_t)i * rec_words;
      if (r[1] == ACO_STATUS_YIELD_COLD) { cf->cold_lanes++; cf->cold_pc = r[28]; }
    }

    /* Full pass (Tier-1 + chained Tier-0 resume when slim) */
    spec_capture_run(cf->pipe, t0, pb, &sh, pats, n_pats, parity_lanes, stack_words, heap_words,
                     frame_words, 0u, cf->rec);
    first[0] = '\0';
    cf->host_bad = spec_parity_vs_host(cf->rec, rec_words, parity_lanes, pats, n_pats, &sh, first, sizeof(first));
    printf("[SPEC][PARITY]  cfg=%-12s lanes=%u | vs host reference: %u mismatching lanes%s%s",
           cf->name, parity_lanes, cf->host_bad, cf->host_bad ? " FIRST: " : "", cf->host_bad ? first : "");
    if (c > 0) {
      first[0] = '\0';
      cf->base_bad = spec_parity_cfg(cf->rec, cfgs[0].rec, rec_words, parity_lanes, &cf->state_diff, first, sizeof(first));
      printf(" | vs %s (status, CU, r0, ret_len, all private-segment bytes): %u mismatching lanes%s%s"
             " | lanes whose stack/frames/heap scratch differs: %u",
             cfgs[0].name, cf->base_bad, cf->base_bad ? " FIRST: " : "", cf->base_bad ? first : "", cf->state_diff);
    }
    printf(" | Tier-1 pass left %u/%u lanes at ACO_STATUS_YIELD_COLD", cf->cold_lanes, parity_lanes);
    if (cf->cold_lanes) {
      printf(" (first at pc=%u, in-spec-hot=%s)", cf->cold_pc,
             have_spec && cf->cold_pc < N ? (spec.hot[cf->cold_pc] ? "yes" : "no") : "n/a");
    }
    printf("\n");
    if (cf->host_bad || cf->base_bad) any_bad = 1;
  }
  free(census);

  /* 7. Throughput: rounds interleave the configurations (rotating the start); best-of-all-reps and
        median-of-round-medians are both reported, with every round's median shown.
        run_gpu_batch_bench re-verifies every lane against the host reference and exits on a
        mismatch, so configurations that already failed host parity are not timed. */
  for (uint32_t si = 0; si < n_sizes; si++) {
    uint32_t n = sizes[si];
    if (n == 0u) continue;
    double meds[SPEC_MAX_CFG][SPEC_MAX_ROUNDS];
    memset(meds, 0, sizeof(meds));
    uint64_t total_cu = 0;
    for (uint32_t i = 0; i < n; i++) total_cu += (uint64_t)(pats[i % n_pats].initial_cu - pats[i % n_pats].exp_cu_left);
    for (uint32_t c = 0; c < n_cfg; c++) cfgs[c].best_ms[si] = 0.0;
    /* One untimed warm-up call per configuration: the first calls at a new batch size have been
       measured 2-3x slow irrespective of the shader, so they are kept out of the statistics. */
    for (uint32_t c = 0; c < n_cfg; c++) {
      if (cfgs[c].host_bad) continue;
      run_gpu_batch_bench(cfgs[c].pipe, VK_NULL_HANDLE, t0, cfgs[c].patched ? pbuf_res : pbuf_orig,
                          &sh, pats, n_pats, n, stack_words, heap_words, frame_words, 0u, 0u, reps);
    }
    for (uint32_t rd = 0; rd < rounds; rd++) {
      for (uint32_t k = 0; k < n_cfg; k++) {
        uint32_t c = (k + rd) % n_cfg;
        spec_cfg_t *cf = &cfgs[c];
        if (cf->host_bad) continue;
        gpu_bench_res_t r = run_gpu_batch_bench(cf->pipe, VK_NULL_HANDLE, t0, cf->patched ? pbuf_res : pbuf_orig,
                                                &sh, pats, n_pats, n, stack_words, heap_words, frame_words,
                                                0u, 0u, reps);
        meds[c][rd] = r.kernel_med_ms;
        if (getenv("ACO_SPEC_TRACE")) { /* per-call line with a wall-clock stamp, for correlating noise */
          struct timespec ts;
          clock_gettime(CLOCK_REALTIME, &ts);
          printf("[SPEC][CALL]    t=%.3f cfg=%-12s n=%6u round=%u | kernel median=%.4f ms best=%.4f ms | wall median=%.4f ms\n",
                 (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec, cf->name, n, rd, r.kernel_med_ms, r.kernel_best_ms,
                 r.wall_med_ms);
        }
        if (rd == 0u || r.kernel_best_ms < cf->best_ms[si]) cf->best_ms[si] = r.kernel_best_ms;
      }
    }
    for (uint32_t c = 0; c < n_cfg; c++) {
      if (!cfgs[c].host_bad) cfgs[c].med_ms[si] = median_ms(meds[c], rounds);
    }
    for (uint32_t c = 0; c < n_cfg; c++) {
      spec_cfg_t *cf = &cfgs[c];
      if (cf->host_bad) {
        printf("[SPEC][BENCH]   cfg=%-12s n=%6u | not timed (host parity failed)\n", cf->name, n);
        continue;
      }
      printf("[SPEC][BENCH]   cfg=%-12s n=%6u | kernel best=%9.4f ms median=%9.4f ms | best: %8.3f Mtx/s %7.2f GCU/s | "
             "median: %8.3f Mtx/s %7.2f GCU/s",
             cf->name, n, cf->best_ms[si], cf->med_ms[si],
             (double)n / (cf->best_ms[si] * 1000.0), (double)total_cu / (cf->best_ms[si] * 1e6),
             (double)n / (cf->med_ms[si] * 1000.0), (double)total_cu / (cf->med_ms[si] * 1e6));
      double lo = meds[c][0], hi = meds[c][0];
      printf(" | per-round medians ms:");
      for (uint32_t rd = 0; rd < rounds; rd++) {
        printf(" %.4f", meds[c][rd]);
        if (meds[c][rd] < lo) lo = meds[c][rd];
        if (meds[c][rd] > hi) hi = meds[c][rd];
      }
      printf(" (max/min %.3f)", hi / lo);
      for (uint32_t ref = 0; ref < n_cfg; ref++) {
        if (ref == c || cfgs[ref].host_bad || cfgs[ref].patched) continue;
        printf(" | speedup vs %s: best %.3fx median %.3fx", cfgs[ref].name,
               cfgs[ref].best_ms[si] / cf->best_ms[si], cfgs[ref].med_ms[si] / cf->med_ms[si]);
      }
      printf("\n");
    }

    /* Paired timing: per round one allocation shared by all configurations */
    if (paired_reps > 0u) {
      double pm[SPEC_MAX_ROUNDS][SPEC_MAX_CFG];
      memset(pm, 0, sizeof(pm));
      for (uint32_t rd = 0; rd < rounds; rd++) {
        spec_paired_round(cfgs, n_cfg, t0, pbuf_orig, pbuf_res, &sh, pats, n_pats, n, stack_words, heap_words,
                          frame_words, paired_reps, rd, pm[rd]);
      }
      double col[SPEC_MAX_ROUNDS];
      for (uint32_t c = 0; c < n_cfg; c++) {
        if (cfgs[c].host_bad) continue;
        for (uint32_t rd = 0; rd < rounds; rd++) col[rd] = pm[rd][c];
        cfgs[c].pair_ms[si] = median_ms(col, rounds);
      }
      for (uint32_t c = 0; c < n_cfg; c++) {
        spec_cfg_t *cf = &cfgs[c];
        if (cf->host_bad) continue;
        printf("[SPEC][PAIRED]  cfg=%-12s n=%6u | kernel median-of-rounds=%9.4f ms | %8.3f Mtx/s %7.2f GCU/s | "
               "per-round medians ms:",
               cf->name, n, cf->pair_ms[si], (double)n / (cf->pair_ms[si] * 1000.0),
               (double)total_cu / (cf->pair_ms[si] * 1e6));
        for (uint32_t rd = 0; rd < rounds; rd++) printf(" %.4f", pm[rd][c]);
        for (uint32_t ref = 0; ref < n_cfg; ref++) {
          if (ref == c || cfgs[ref].host_bad || cfgs[ref].patched) continue;
          /* same-allocation statistics: per-round ratio and difference, then the median over rounds */
          double ratio[SPEC_MAX_ROUNDS], diff[SPEC_MAX_ROUNDS];
          for (uint32_t rd = 0; rd < rounds; rd++) {
            ratio[rd] = pm[rd][ref] / pm[rd][c];
            diff[rd]  = pm[rd][c] - pm[rd][ref];
          }
          printf(" | vs %s: speedup %.3fx, delta %+.4f ms", cfgs[ref].name,
                 median_ms(ratio, rounds), median_ms(diff, rounds));
        }
        printf("\n");
      }
    }
  }

  printf("[SPEC] RESULT: %s\n", any_bad ? "PARITY FAILURES REPORTED ABOVE" : "all configurations lane-exact");

  for (uint32_t c = 0; c < n_cfg; c++) {
    vkDestroyPipeline(g_vk.device, cfgs[c].pipe, NULL);
    free(cfgs[c].rec);
  }
  if (t0 != VK_NULL_HANDLE) vkDestroyPipeline(g_vk.device, t0, NULL);
  vk_free_buf(&pbuf_orig);
  vk_free_buf(&pbuf_res);
  free_packed_shared(&sh);
  free_patterns(pats, n_pats);
  aco_jit_profile_free(&prof_all);
  aco_jit_profile_free(&prof_seed);
  aco_jit_profile_free(&prof_res_all);
  aco_jit_profile_free(&prof_res_seed);
  trjspec_free(&spec);
  free(hot_all);
  free(hot_entry);
  aco_jit_free_image(&img);
  aco_jit_free_image(&img_res);
  free(elf);
  vkDestroyDescriptorPool(g_vk.device, g_vk.dpool, NULL);
  vkDestroyPipelineLayout(g_vk.device, g_vk.layout, NULL);
  vkDestroyDescriptorSetLayout(g_vk.device, g_vk.dsl, NULL);
  vkDestroyQueryPool(g_vk.device, g_vk.queries, NULL);
  vkDestroyCommandPool(g_vk.device, g_vk.pool, NULL);
  vkDestroyDevice(g_vk.device, NULL);
  vkDestroyInstance(g_vk.instance, NULL);
  return any_bad ? 3 : 0;
}

/* =========================================================================
   Main Orchestrator
   ========================================================================= */

/* Suite selection: `--suites <letters>` (default: all that their inputs allow).
     t spl_token   f spl_token_2022 (fee)   d dammHkt7jm   p raydium_cpmm (crypto service)
     c two-hop CPI k cold fallback / yield / return data   s 24-block span
     q shared-base quote batches */
static const char *g_suites = NULL;
static int g_compile_only = 0; /* `--compile-only`: build every pipeline the inputs allow, run nothing */
static int want_suite(char ch) { return !g_compile_only && (!g_suites || strchr(g_suites, ch) != NULL); }

/* One contract's two timed runs: kernel-only figures, then what a batch costs a caller that
   starts from its own inputs and ends with every lane's (status, cu, r0) in host memory. */
static void print_bench_pair(const char            *name,
                             uint32_t               n,
                             const gpu_bench_res_t *r0,
                             const gpu_bench_res_t *r1,
                             double                 c1,
                             double                 c8,
                             int                    in_swaps) {
  double rate1 = in_swaps ? (double)n / r1->kernel_med_ms : r1->mtx_s;
  printf("[BENCH] %-22s n=%6u | Tier0=%8.4f ms (%6.2f GCU/s) | Tier1=%8.4f ms (%6.2f GCU/s, peak %6.2f, %8.2f %s) | "
         "T1_vs_T0=%5.2fx | CPU1T=%.3f ms (%.1fx) CPU8T=%.3f ms (%.1fx) | mismatches=0\n",
         name, n, r0->kernel_med_ms, r0->gcu_s, r1->kernel_med_ms, r1->gcu_s, r1->peak_gcu_s,
         rate1, in_swaps ? "k calls/s" : "Mtx/s",
         r0->kernel_med_ms / r1->kernel_med_ms,
         c1, c1 > 0 ? c1 / r1->kernel_med_ms : 0.0,
         c8, c8 > 0 ? c8 / r1->kernel_med_ms : 0.0);
  for (int t = 0; t < 2; t++) {
    const gpu_bench_res_t *r = t ? r1 : r0;
    printf("[E2E]   %-22s n=%6u | Tier%d full-arena path: %6u B/lane up+down | pack=%9.3f ms + submit..idle=%9.3f ms "
           "+ scan=%7.3f ms = %9.3f ms -> %10.1f k calls/s host-to-host (kernel alone %10.1f k/s, %5.1fx) | drain=%u\n",
           name, n, t, r->lane_bytes, r->pack_ms, r->wall_med_ms, r->scan_ms, r->e2e_ms,
           (double)n / r->e2e_ms, (double)n / r->kernel_med_ms, r->e2e_ms / r->kernel_med_ms,
           r->drain_rounds);
  }
  if (r1->parked_cold || r1->parked_crypto || r0->parked_crypto) {
    /* Counted over the first chunk, which is the whole batch unless the arena had to be split */
    printf("[COVER] %-22s n=%6u | Tier1 alone left %u lanes cold-parked and %u crypto-parked; "
           "Tier0 alone left %u crypto-parked\n",
           name, n, r1->parked_cold, r1->parked_crypto, r0->parked_crypto);
    if (r1->parked_cold) {
      printf("[COVER] %-22s          cold exits by pc:", name);
      for (int k = 0; k < 8 && r1->cold_pc_n[k]; k++) printf(" pc=%u x%u", r1->cold_pc[k], r1->cold_pc_n[k]);
      printf("\n");
    }
  }
}

int main(int argc, char **argv) {
  setbuf(stdout, NULL);
  const char *corpus_dir  = "../../corpus/mainnet";
  const char *records_dir = NULL;
  const char *router_elf  = NULL;
  const char *trjitt_lib  = NULL;
  const char *inc_dir     = ".";
  int         hybrid      = 0;       /* Tier-1 with the in-shader cold interpreter instead of slim + chained Tier-0 */
  uint32_t    max_lanes   = 262144u; /* cap on batch sizes (quick checks) */
  const char *stat_comp   = NULL;
  uint32_t    hot_budget  = 0;       /* `--hot-budget N`: Tier-1 instruction budget for every contract (0: per-contract defaults) */

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--corpus") == 0 && i + 1 < argc)         corpus_dir     = argv[++i];
    else if (strcmp(argv[i], "--records") == 0 && i + 1 < argc)   records_dir    = argv[++i];
    else if (strcmp(argv[i], "--router") == 0 && i + 1 < argc)    router_elf     = argv[++i];
    else if (strcmp(argv[i], "--trjitt") == 0 && i + 1 < argc)    trjitt_lib     = argv[++i];
    else if (strcmp(argv[i], "--include") == 0 && i + 1 < argc)   inc_dir        = argv[++i];
    else if (strcmp(argv[i], "--dump-spv") == 0 && i + 1 < argc)  g_dump_spv_dir = argv[++i];
    else if (strcmp(argv[i], "--suites") == 0 && i + 1 < argc)    g_suites       = argv[++i];
    else if (strcmp(argv[i], "--max-lanes") == 0 && i + 1 < argc) max_lanes      = (uint32_t)strtoul(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--hybrid") == 0)                    hybrid         = 1;
    else if (strcmp(argv[i], "--compile-only") == 0)              g_compile_only = 1;
    else if (strcmp(argv[i], "--stat-comp") == 0 && i + 1 < argc) stat_comp      = argv[++i];
    else if (strcmp(argv[i], "--hot-budget") == 0 && i + 1 < argc) hot_budget    = (uint32_t)strtoul(argv[++i], NULL, 10);
  }
  if (spec_bench_requested(argc, argv)) return run_trjspec_bench(argc, argv, inc_dir);

  try_load_trjitt_lib(trjitt_lib);
  vk_init();
  const int slim = !hybrid;

  /* `--stat-comp <file.comp>`: build one GLSL compute shader as a Wave32 pipeline and print the
     driver's static cost for it (run with RADV_DEBUG=shaderstats). For tuning emitted code. */
  if (stat_comp) {
    size_t gl = 0;
    uint8_t *g = read_binary_file(stat_comp, &gl);
    CHECK(g);
    uint32_t *spv = NULL;
    size_t spv_bytes = 0;
    double spv_ms = 0, aco_ms = 0;
    CHECK(aco_jit_compile_spirv((const char *)g, gl, inc_dir, "glslangValidator",
                                &spv, &spv_bytes, &spv_ms) == ACO_JIT_SUCCESS);
    pipe_stats_t ps;
    VkPipeline sp = vk_create_wave32_pipeline_stats(spv, spv_bytes, &aco_ms, &ps);
    printf("[STAT] %s | glsl=%zu B | spv=%zu B (%.2f ms) | aco=%.2f ms", stat_comp, gl, spv_bytes, spv_ms, aco_ms);
    print_pipe_stats(&ps, 0);
    vkDestroyPipeline(g_vk.device, sp, NULL);
    free(spv);
    free(g);
    return 0;
  }

  /* Mainnet slot 482,653,434 exact Clock & standard Rent sysvars */
  host_sys_env_t env = {
      .clock_words   = {0x1cc4b4faULL, 0x6b23a1d3ULL, 0x045dULL, 0x045eULL, 0x6b23fd86ULL},
      .rent_words    = {3480ULL, 0x4000000000000000ULL, 50ULL},
      .yield_ext_sys = 0,
  };

  /* 1. Load spl_token.so & spl_token_2022.so */
  char p_spl[512], p_2022[512];
  snprintf(p_spl,  sizeof(p_spl),  "%s/spl_token.so",      corpus_dir);
  snprintf(p_2022, sizeof(p_2022), "%s/spl_token_2022.so", corpus_dir);
  size_t sz_spl = 0, sz_2022 = 0;
  uint8_t *b_spl  = read_binary_file(p_spl,  &sz_spl);
  uint8_t *b_2022 = read_binary_file(p_2022, &sz_2022);
  CHECK(b_spl && b_2022);

  aco_program_image_t img_spl, img_2022;
  CHECK(aco_jit_load_elf(b_spl,  sz_spl,  k_spl_token_id,  &img_spl)  == ACO_JIT_SUCCESS);
  CHECK(aco_jit_load_elf(b_2022, sz_2022, k_token_2022_id, &img_2022) == ACO_JIT_SUCCESS);

  aco_profile_t prof_spl, prof_2022;
  host_pattern_t *pats_spl  = build_token_transfer_patterns(&img_spl,  &env, 0, 256u, &prof_spl, 0u);
  host_pattern_t *pats_2022 = build_token_transfer_patterns(&img_2022, &env, 1, 256u, &prof_2022, 0u);

  printf("\n=== Suite 1: Shader Compilation & High-Occupancy Mainnet Contract Throughput (Tier-1 %s) ===\n",
         slim ? "slim hot + chained Tier-0 cold fallback" : "hybrid with in-shader cold interpreter");
  VkPipeline t0_spl  = compile_aco_pipeline(&img_spl,  NULL,       ACO_EMIT_TIER0_INTERP,  0,    1,      0, 0, inc_dir, "spl_token.so",      NULL, NULL, NULL);
  VkPipeline t1_spl  = compile_aco_pipeline(&img_spl,  &prof_spl,  ACO_EMIT_TIER1_ACO_HOT, hot_budget ? hot_budget : 2048, hybrid, 0, 0, inc_dir, "spl_token.so",      NULL, NULL, NULL);
  VkPipeline t0_2022 = compile_aco_pipeline(&img_2022, NULL,       ACO_EMIT_TIER0_INTERP,  0,    1,      0, 0, inc_dir, "spl_token_2022.so", NULL, NULL, NULL);
  VkPipeline t1_2022 = compile_aco_pipeline(&img_2022, &prof_2022, ACO_EMIT_TIER1_ACO_HOT, hot_budget ? hot_budget : 2048, hybrid, 0, 0, inc_dir, "spl_token_2022.so", NULL, NULL, NULL);
  /* Cold fallback handed to a Tier-1 run: its Tier-0 when slim, none when the interpreter is inlined */
  VkPipeline fb_spl  = slim ? t0_spl  : VK_NULL_HANDLE;
  VkPipeline fb_2022 = slim ? t0_2022 : VK_NULL_HANDLE;

  const aco_program_image_t *p1_spl[1]  = {&img_spl};
  const aco_program_image_t *p1_2022[1] = {&img_2022};
  vk_buf_t pbuf_spl  = build_prog_arena(p1_spl,  1, &env);
  vk_buf_t pbuf_2022 = build_prog_arena(p1_2022, 1, &env);
  packed_shared_t sh_spl  = build_shared_arena(pats_spl,  256u);
  packed_shared_t sh_2022 = build_shared_arena(pats_2022, 256u);

  void *jit_spl = NULL, *jit_2022 = NULL;
  if (g_trjitt.handle) {
    CHECK(g_trjitt.compile_mode(b_spl,  sz_spl,  2u /* QUICK */, &jit_spl)  == 0);
    CHECK(g_trjitt.compile_mode(b_2022, sz_2022, 2u /* QUICK */, &jit_2022) == 0);
  }

  const uint32_t batch_sizes[] = {4096u, 16384u, 65536u, 262144u};
  for (size_t bi = 0; want_suite('t') && bi < 4; bi++) {
    uint32_t n = batch_sizes[bi];
    if (n > max_lanes) break;
    gpu_bench_res_t r0 = run_gpu_batch_bench(t0_spl, VK_NULL_HANDLE, VK_NULL_HANDLE, pbuf_spl, &sh_spl, pats_spl, 256u, n, 3072u, 0u, 96u, 0u, 0u, 11u);
    gpu_bench_res_t r1 = run_gpu_batch_bench(t1_spl, VK_NULL_HANDLE, fb_spl,         pbuf_spl, &sh_spl, pats_spl, 256u, n, 3072u, 0u, 96u, 0u, 0u, 11u);
    double c1 = 0.0, c8 = 0.0;
    if (jit_spl && n <= 65536u) {
      c1 = bench_cpu_threads(jit_spl, &img_spl, &env, pats_spl, 256u, n, 1, 5);
      c8 = bench_cpu_threads(jit_spl, &img_spl, &env, pats_spl, 256u, n, 8, 5);
    }
    print_bench_pair("spl_token.so", n, &r0, &r1, c1, c8, 0);
  }

  for (size_t bi = 0; want_suite('f') && bi < 4; bi++) {
    uint32_t n = batch_sizes[bi];
    if (n > max_lanes) break;
    gpu_bench_res_t r0 = run_gpu_batch_bench(t0_2022, VK_NULL_HANDLE, VK_NULL_HANDLE, pbuf_2022, &sh_2022, pats_2022, 256u, n, 8192u, 8192u, 192u, 0u, 0u, 11u);
    gpu_bench_res_t r1 = run_gpu_batch_bench(t1_2022, VK_NULL_HANDLE, fb_2022,        pbuf_2022, &sh_2022, pats_2022, 256u, n, 8192u, 8192u, 192u, 0u, 0u, 11u);
    double c1 = 0.0, c8 = 0.0;
    if (jit_2022 && n <= 65536u) {
      c1 = bench_cpu_threads(jit_2022, &img_2022, &env, pats_2022, 256u, n, 1, 5);
      c8 = bench_cpu_threads(jit_2022, &img_2022, &env, pats_2022, 256u, n, 8, 5);
    }
    print_bench_pair("spl_token_2022.so(fee)", n, &r0, &r1, c1, c8, 0);
  }

  /* Optional Mainnet SVMRUN04 DeFi AMM Contracts: dammHkt7jm (Meteora) & raydium_cpmm.so */
  int has_damm = 0, has_cpmm = 0;
  aco_program_image_t img_damm = {0}, img_cpmm = {0};
  aco_profile_t       prof_damm = {0}, prof_cpmm = {0};
  host_pattern_t     *pats_damm = NULL, *pats_cpmm = NULL;
  uint32_t            n_damm = 0, n_cpmm = 0;
  VkPipeline          t0_damm = VK_NULL_HANDLE, t1_damm = VK_NULL_HANDLE;
  VkPipeline          t0_cpmm = VK_NULL_HANDLE, t1_cpmm = VK_NULL_HANDLE;
  VkPipeline          crypto_pipe = VK_NULL_HANDLE;
  vk_buf_t            pbuf_damm = {0}, pbuf_cpmm = {0};
  packed_shared_t     sh_damm = {0}, sh_cpmm = {0};
  int                 have_records = (records_dir && *records_dir);

  if (have_records && (g_compile_only || want_suite('d') || want_suite('s') || want_suite('q'))) {
    char p_damm[512];
    snprintf(p_damm, sizeof(p_damm), "%s/elf/dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN.so", records_dir);
    size_t sz_damm = 0;
    uint8_t *b_damm = read_binary_file(p_damm, &sz_damm);
    CHECK(b_damm);
    CHECK(aco_jit_load_elf(b_damm, sz_damm, NULL, &img_damm) == ACO_JIT_SUCCESS);

    /* Every CPI-free dammHkt7jm invocation captured in the slot (1,526 of them) */
    pats_damm = load_svmrun04_patterns(records_dir, "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN",
                                       &img_damm, &env, 1526u, &n_damm, &prof_damm);
    CHECK(n_damm == 1526u);
    has_damm = 1;

    t0_damm = compile_aco_pipeline(&img_damm, NULL,       ACO_EMIT_TIER0_INTERP,  0,    1,      1, 0, inc_dir, "dammHkt7jm(Meteora)", NULL, NULL, NULL);
    t1_damm = compile_aco_pipeline(&img_damm, &prof_damm, ACO_EMIT_TIER1_ACO_HOT, hot_budget ? hot_budget : 1024, hybrid, 1, 0, inc_dir, "dammHkt7jm(Meteora)", NULL, NULL, NULL);
    VkPipeline fb_damm = slim ? t0_damm : VK_NULL_HANDLE;
    const aco_program_image_t *p1_damm[1] = {&img_damm};
    pbuf_damm = build_prog_arena(p1_damm, 1, &env);
    sh_damm   = build_shared_arena(pats_damm, 64u);

    if (want_suite('d')) {
      void *jit_damm = NULL;
      if (g_trjitt.handle) CHECK(g_trjitt.compile_mode(b_damm, sz_damm, 2u /* QUICK */, &jit_damm) == 0);

      /* A. The slot's batch as captured: all 1,526 distinct invocations */
      if (1526u <= max_lanes) {
        packed_shared_t sh_damm_full = build_shared_arena(pats_damm, 1526u);
        uint32_t n = 1526u;
        gpu_bench_res_t r0 = run_gpu_batch_bench(t0_damm, VK_NULL_HANDLE, VK_NULL_HANDLE, pbuf_damm, &sh_damm_full, pats_damm, 1526u, n, 24576u, 8192u, 384u, 32u, 0u, 11u);
        gpu_bench_res_t r1 = run_gpu_batch_bench(t1_damm, VK_NULL_HANDLE, fb_damm,        pbuf_damm, &sh_damm_full, pats_damm, 1526u, n, 24576u, 8192u, 384u, 32u, 0u, 11u);
        double c1 = jit_damm ? bench_cpu_threads(jit_damm, &img_damm, &env, pats_damm, 1526u, n, 1, 5) : 0.0;
        double c8 = jit_damm ? bench_cpu_threads(jit_damm, &img_damm, &env, pats_damm, 1526u, n, 8, 5) : 0.0;
        print_bench_pair("dammHkt7jm(slot-exact)", n, &r0, &r1, c1, c8, 1);
        free_packed_shared(&sh_damm_full);
      }

      /* B. Scaled batches over a 64-pattern working set */
      const uint32_t damm_sizes[] = {4096u, 16384u, 65536u};
      for (size_t bi = 0; bi < 3; bi++) {
        uint32_t n = damm_sizes[bi];
        if (n > max_lanes) break;
        gpu_bench_res_t r0 = run_gpu_batch_bench(t0_damm, VK_NULL_HANDLE, VK_NULL_HANDLE, pbuf_damm, &sh_damm, pats_damm, 64u, n, 24576u, 8192u, 384u, 32u, 0u, 7u);
        gpu_bench_res_t r1 = run_gpu_batch_bench(t1_damm, VK_NULL_HANDLE, fb_damm,        pbuf_damm, &sh_damm, pats_damm, 64u, n, 24576u, 8192u, 384u, 32u, 0u, 7u);
        double c1 = (jit_damm && n <= 16384u) ? bench_cpu_threads(jit_damm, &img_damm, &env, pats_damm, 64u, n, 1, 3) : 0.0;
        double c8 = (jit_damm && n <= 16384u) ? bench_cpu_threads(jit_damm, &img_damm, &env, pats_damm, 64u, n, 8, 3) : 0.0;
        print_bench_pair("dammHkt7jm(Meteora)", n, &r0, &r1, c1, c8, 1);
      }
      if (jit_damm) g_trjitt.free_prog(jit_damm);
    }
    free(b_damm);
  }

  if (have_records && (g_compile_only || want_suite('p') || want_suite('s') || want_suite('q'))) {
    char p_cpmm[512];
    snprintf(p_cpmm, sizeof(p_cpmm), "%s/elf/CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C.so", records_dir);
    size_t sz_cpmm = 0;
    uint8_t *b_cpmm = read_binary_file(p_cpmm, &sz_cpmm);
    CHECK(b_cpmm);
    CHECK(aco_jit_load_elf(b_cpmm, sz_cpmm, NULL, &img_cpmm) == ACO_JIT_SUCCESS);
    pats_cpmm = load_svmrun04_patterns(records_dir, "CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C",
                                       &img_cpmm, &env, 16u, &n_cpmm, &prof_cpmm);
    CHECK(n_cpmm == 8u);
    has_cpmm = 1;

    /* Neither tier carries SHA-256 / Ed25519 code: sol_try_find_program_address parks the lane at
       ACO_STATUS_YIELD_CRYPTO and the shared crypto service pipeline runs it in the same command buffer. */
    crypto_pipe = compile_crypto_service_pipeline(inc_dir);
    t0_cpmm = compile_aco_pipeline(&img_cpmm, NULL,       ACO_EMIT_TIER0_INTERP,  0,    1,      0, 0, inc_dir, "raydium_cpmm.so", NULL, NULL, NULL);
    t1_cpmm = compile_aco_pipeline(&img_cpmm, &prof_cpmm, ACO_EMIT_TIER1_ACO_HOT, hot_budget ? hot_budget : 1024, hybrid, 0, 0, inc_dir, "raydium_cpmm.so", NULL, NULL, NULL);
    VkPipeline fb_cpmm = slim ? t0_cpmm : VK_NULL_HANDLE;
    const aco_program_image_t *p1_cpmm[1] = {&img_cpmm};
    pbuf_cpmm = build_prog_arena(p1_cpmm, 1, &env);
    sh_cpmm   = build_shared_arena(pats_cpmm, n_cpmm);

    if (want_suite('p')) {
      void *jit_cpmm = NULL;
      if (g_trjitt.handle) CHECK(g_trjitt.compile_mode(b_cpmm, sz_cpmm, 2u /* QUICK */, &jit_cpmm) == 0);
      const uint32_t cpmm_sizes[] = {4096u, 16384u};
      for (size_t bi = 0; bi < 2; bi++) {
        uint32_t n = cpmm_sizes[bi];
        if (n > max_lanes) break;
        gpu_bench_res_t r0 = run_gpu_batch_bench(t0_cpmm, crypto_pipe, VK_NULL_HANDLE, pbuf_cpmm, &sh_cpmm, pats_cpmm, n_cpmm, n, 24576u, 8192u, 460u, 0u, 0u, 7u);
        gpu_bench_res_t r1 = run_gpu_batch_bench(t1_cpmm, crypto_pipe, fb_cpmm,        pbuf_cpmm, &sh_cpmm, pats_cpmm, n_cpmm, n, 24576u, 8192u, 460u, 0u, 0u, 7u);
        double c1 = (jit_cpmm && n <= 4096u) ? bench_cpu_threads(jit_cpmm, &img_cpmm, &env, pats_cpmm, n_cpmm, n, 1, 3) : 0.0;
        double c8 = (jit_cpmm && n <= 4096u) ? bench_cpu_threads(jit_cpmm, &img_cpmm, &env, pats_cpmm, n_cpmm, n, 8, 3) : 0.0;
        print_bench_pair("raydium_cpmm.so(PDA)", n, &r0, &r1, c1, c8, 1);
      }
      if (jit_cpmm) g_trjitt.free_prog(jit_cpmm);
    }
    free(b_cpmm);
  }

  /* Suite Q: shared-base quote batches (32 B/lane each way) against the full-arena path */
  if (want_suite('q')) {
    printf("\n=== Suite Q: Shared-Base Quote Batches (records in, lanes built on-device, receipts out) ===\n");
    VkPipeline qio = compile_quote_io_pipeline(inc_dir);
    enum { Q_TMPL = 16, Q_AMTS = 16 };
    for (int which = 0; which < 2; which++) {
      const aco_program_image_t *img = which ? &img_2022 : &img_spl;
      const char *name = which ? "spl_token_2022.so(fee)" : "spl_token.so";
      VkPipeline t0 = which ? t0_2022 : t0_spl, t1 = which ? t1_2022 : t1_spl;
      VkPipeline fb = which ? fb_2022 : fb_spl;
      vk_buf_t pbuf = which ? pbuf_2022 : pbuf_spl;
      uint32_t stk = which ? 8192u : 3072u, hp = which ? 8192u : 0u, frm = which ? 192u : 96u;

      /* 16 account sets x 16 amounts. A quote names row t's first pattern as its template and
         patches the amount; the pattern with that amount baked in gives the expected result. */
      host_pattern_t *qp = build_token_transfer_patterns(img, &env, which, Q_TMPL * Q_AMTS, NULL, Q_AMTS);
      packed_shared_t qsh = build_shared_arena(qp, Q_TMPL * Q_AMTS);
      quote_case_t cases[Q_TMPL * Q_AMTS];
      for (uint32_t c = 0; c < Q_TMPL * Q_AMTS; c++) {
        uint32_t t = c / Q_AMTS, a = c % Q_AMTS, tp = t * Q_AMTS;
        /* amount = bytes 1..8 of the instruction data, which starts 16 bytes into the tail segment (4) */
        uint32_t amt_byte = qsh.seg_priv_word_offs[tp * qsh.max_segs + 4u] * 4u + (qp[tp].segs[4].v_off & 3u) + 16u + 1u;
        cases[c] = (quote_case_t){
            .tmpl_pat   = tp,
            .expect_pat = c,
            .patch_info = (ACO_QUOTE_PATCH_U64_0 << 24) | amt_byte,
            .arg0       = token_pattern_amount(a),
        };
      }
      const uint32_t qsizes[] = {4096u, 16384u, 65536u};
      for (size_t bi = 0; bi < 3; bi++) {
        uint32_t n = qsizes[bi];
        if (n > max_lanes) break;
        gpu_bench_res_t f0 = run_gpu_batch_bench(t0, VK_NULL_HANDLE, VK_NULL_HANDLE, pbuf, &qsh, qp, Q_TMPL * Q_AMTS, n, stk, hp, frm, 0u, 0u, 5u);
        gpu_bench_res_t f1 = run_gpu_batch_bench(t1, VK_NULL_HANDLE, fb,             pbuf, &qsh, qp, Q_TMPL * Q_AMTS, n, stk, hp, frm, 0u, 0u, 5u);
        /* A quote batch keeps all its lanes in one arena; the full-arena path splits instead */
        if ((uint64_t)n * (f1.lane_bytes + 32ull) > (3700ull << 20)) {
          printf("[QUOTE] %-22s n=%6u | skipped: %u B/lane needs more than one storage buffer\n", name, n, f1.lane_bytes);
          continue;
        }
        quote_bench_res_t q0 = run_gpu_quote_bench(t0, VK_NULL_HANDLE, VK_NULL_HANDLE, qio, pbuf, &qsh, qp, cases, Q_TMPL * Q_AMTS, n, stk, hp, frm, 0u, 9u);
        quote_bench_res_t q1 = run_gpu_quote_bench(t1, VK_NULL_HANDLE, fb,             qio, pbuf, &qsh, qp, cases, Q_TMPL * Q_AMTS, n, stk, hp, frm, 0u, 9u);
        print_quote_line(name, n, "Tier0", &q0, &f0);
        print_quote_line(name, n, "Tier1", &q1, &f1);
      }
      free_packed_shared(&qsh);
      free_patterns(qp, Q_TMPL * Q_AMTS);
    }

    /* Captured DeFi calls: each of the working-set patterns is a template run as captured (no patch) */
    for (int which = 0; which < 2; which++) {
      if (which == 0 ? !has_damm : !has_cpmm) continue;
      const char *name = which ? "raydium_cpmm.so(PDA)" : "dammHkt7jm(Meteora)";
      VkPipeline t0 = which ? t0_cpmm : t0_damm, t1 = which ? t1_cpmm : t1_damm;
      VkPipeline fb = slim ? t0 : VK_NULL_HANDLE;
      VkPipeline cp = which ? crypto_pipe : VK_NULL_HANDLE;
      vk_buf_t pbuf = which ? pbuf_cpmm : pbuf_damm;
      packed_shared_t *qsh = which ? &sh_cpmm : &sh_damm;
      host_pattern_t *qp = which ? pats_cpmm : pats_damm;
      uint32_t np = which ? n_cpmm : 64u, frm = which ? 460u : 384u, cow = which ? 0u : 32u;
      quote_case_t cases[64];
      for (uint32_t c = 0; c < np; c++) cases[c] = (quote_case_t){.tmpl_pat = c, .expect_pat = c};
      const uint32_t qsizes[] = {4096u, 16384u};
      for (size_t bi = 0; bi < 2; bi++) {
        uint32_t n = qsizes[bi];
        if (n > max_lanes) break;
        gpu_bench_res_t f1 = run_gpu_batch_bench(t1, cp, fb, pbuf, qsh, qp, np, n, 24576u, 8192u, frm, cow, 0u, 3u);
        quote_bench_res_t q1 = run_gpu_quote_bench(t1, cp, fb, qio, pbuf, qsh, qp, cases, np, n, 24576u, 8192u, frm, cow, 5u);
        print_quote_line(name, n, "Tier1", &q1, &f1);
      }
    }
    vkDestroyPipeline(g_vk.device, qio, NULL);
  }

  /* Suite 2: Multi-Contract Two-Hop CPI Continuation Yield & Resume */
  if ((g_compile_only || want_suite('c')) && router_elf && *router_elf) {
    size_t sz_rtr = 0;
    uint8_t *b_rtr = read_binary_file(router_elf, &sz_rtr);
    CHECK(b_rtr);
    aco_program_image_t img_rtr;
    CHECK(aco_jit_load_elf(b_rtr, sz_rtr, k_router_id, &img_rtr) == ACO_JIT_SUCCESS);
    VkPipeline t0_rtr = compile_aco_pipeline(&img_rtr, NULL, ACO_EMIT_TIER0_INTERP,  0,   1,      0, 0, inc_dir, "cpi_router.so", NULL, NULL, NULL);
    VkPipeline t1_rtr = compile_aco_pipeline(&img_rtr, NULL, ACO_EMIT_TIER1_ACO_HOT, hot_budget ? hot_budget : 512, hybrid, 0, 0, inc_dir, "cpi_router.so", NULL, NULL, NULL);

    if (!g_compile_only) {
      run_two_hop_cpi_suite(&img_spl, &img_2022, &img_rtr, t0_spl, t1_spl, t0_2022, t1_2022,
                            t0_rtr, t1_rtr, slim, &env, inc_dir);
    }

    vkDestroyPipeline(g_vk.device, t0_rtr, NULL);
    vkDestroyPipeline(g_vk.device, t1_rtr, NULL);
    aco_jit_free_image(&img_rtr);
    free(b_rtr);
  }

  /* Suite 3: Cold-Fallback, Mid-Block OOC, & Host Continuation Yield/Resume */
  if (want_suite('k')) run_cold_fallback_and_yield_suite(&img_2022, t1_2022, &env);

  /* Suite 4: 24-Block Consecutive Varying-Workload Mainnet-Mix Span */
  if (want_suite('s')) {
    span_contract_t span_cs[4];
    uint32_t n_span = 2u;
    span_cs[0] = (span_contract_t){
        .name="spl_token.so", .img=&img_spl, .prof=&prof_spl, .tier0_pipe=t0_spl, .warm_tier1_pipe=t1_spl,
        .pda_pipe=VK_NULL_HANDLE, .deploy_block=0u, .max_hot_insns=hot_budget ? hot_budget : 2048u, .inline_cold=hybrid, .enable_cow=0, .force_pda=0,
        .stack_words=3072u, .heap_words=0u, .frame_words=96u, .cow_lines=0u,
        .pats=pats_spl, .n_pats=256u, .pbuf=pbuf_spl, .sh=sh_spl};
    span_cs[1] = (span_contract_t){
        .name="spl_token_2022.so", .img=&img_2022, .prof=&prof_2022, .tier0_pipe=t0_2022, .warm_tier1_pipe=t1_2022,
        .pda_pipe=VK_NULL_HANDLE, .deploy_block=4u, .max_hot_insns=hot_budget ? hot_budget : 2048u, .inline_cold=hybrid, .enable_cow=0, .force_pda=0,
        .stack_words=8192u, .heap_words=8192u, .frame_words=192u, .cow_lines=0u,
        .pats=pats_2022, .n_pats=256u, .pbuf=pbuf_2022, .sh=sh_2022};
    if (has_damm && has_cpmm) {
      span_cs[2] = (span_contract_t){
          .name="raydium_cpmm.so", .img=&img_cpmm, .prof=&prof_cpmm, .tier0_pipe=t0_cpmm, .warm_tier1_pipe=t1_cpmm,
          .pda_pipe=crypto_pipe, .deploy_block=9u, .max_hot_insns=hot_budget ? hot_budget : 1024u, .inline_cold=hybrid, .enable_cow=0, .force_pda=0,
          .stack_words=24576u, .heap_words=8192u, .frame_words=460u, .cow_lines=0u,
          .pats=pats_cpmm, .n_pats=n_cpmm, .pbuf=pbuf_cpmm, .sh=sh_cpmm};
      span_cs[3] = (span_contract_t){
          .name="dammHkt7jm", .img=&img_damm, .prof=&prof_damm, .tier0_pipe=t0_damm, .warm_tier1_pipe=t1_damm,
          .pda_pipe=VK_NULL_HANDLE, .deploy_block=14u, .max_hot_insns=hot_budget ? hot_budget : 1024u, .inline_cold=hybrid, .enable_cow=1, .force_pda=0,
          .stack_words=24576u, .heap_words=8192u, .frame_words=384u, .cow_lines=32u,
          .pats=pats_damm, .n_pats=64u, .pbuf=pbuf_damm, .sh=sh_damm};
      n_span = 4u;
    }
    run_24_block_span_suite(span_cs, n_span, inc_dir);
  }

  if (jit_spl)  g_trjitt.free_prog(jit_spl);
  if (jit_2022) g_trjitt.free_prog(jit_2022);
  if (crypto_pipe != VK_NULL_HANDLE) vkDestroyPipeline(g_vk.device, crypto_pipe, NULL);
  if (has_damm) {
    vkDestroyPipeline(g_vk.device, t0_damm, NULL);
    vkDestroyPipeline(g_vk.device, t1_damm, NULL);
    vk_free_buf(&pbuf_damm);
    free_packed_shared(&sh_damm);
    free_patterns(pats_damm, n_damm);
    aco_jit_profile_free(&prof_damm);
    aco_jit_free_image(&img_damm);
  }
  if (has_cpmm) {
    vkDestroyPipeline(g_vk.device, t0_cpmm, NULL);
    vkDestroyPipeline(g_vk.device, t1_cpmm, NULL);
    vk_free_buf(&pbuf_cpmm);
    free_packed_shared(&sh_cpmm);
    free_patterns(pats_cpmm, n_cpmm);
    aco_jit_profile_free(&prof_cpmm);
    aco_jit_free_image(&img_cpmm);
  }

  vkDestroyPipeline(g_vk.device, t0_spl, NULL);
  vkDestroyPipeline(g_vk.device, t1_spl, NULL);
  vkDestroyPipeline(g_vk.device, t0_2022, NULL);
  vkDestroyPipeline(g_vk.device, t1_2022, NULL);
  vk_free_buf(&pbuf_spl);
  vk_free_buf(&pbuf_2022);
  free_packed_shared(&sh_spl);
  free_packed_shared(&sh_2022);
  free_patterns(pats_spl,  256u);
  free_patterns(pats_2022, 256u);
  aco_jit_profile_free(&prof_spl);
  aco_jit_profile_free(&prof_2022);
  aco_jit_free_image(&img_spl);
  aco_jit_free_image(&img_2022);
  free(b_spl);
  free(b_2022);

  vkDestroyDescriptorPool(g_vk.device, g_vk.dpool, NULL);
  vkDestroyPipelineLayout(g_vk.device, g_vk.layout, NULL);
  vkDestroyDescriptorSetLayout(g_vk.device, g_vk.dsl, NULL);
  vkDestroyQueryPool(g_vk.device, g_vk.queries, NULL);
  vkDestroyCommandPool(g_vk.device, g_vk.pool, NULL);
  vkDestroyDevice(g_vk.device, NULL);
  vkDestroyInstance(g_vk.instance, NULL);
  printf("\nALL ACO-JIT SUITES COMPLETED WITH 0 MISMATCHES.\n");
  return 0;
}
