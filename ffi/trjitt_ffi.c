#include "../include/lean_svm_jit.h"
#include "../include/trjitt_host.h"
#include "../include/trjitt_wx_internal.h"
#include "fast_mem.h"

#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#if defined(__linux__) && defined(__x86_64__)
/* Only the untouched RW suffix belongs to the pool. Hand out whole pages,
 * so sealing, releasing or failing one publication cannot affect another.
 * No lock is held during the copy, mprotect, execution or unmap. */
#define TRJITT_HUGE_SIZE (2U * 1024U * 1024U)
static pthread_mutex_t wx_pool_lock = PTHREAD_MUTEX_INITIALIZER;
static uint8_t *wx_next;
static size_t wx_left;

/* The order of destructors is not ours to choose: a background compiler may still run until
 * `cabi_caches_teardown` joins it. Leave the pool empty, so that it maps pages of its own. */
__attribute__((destructor))
static void trjitt_wx_pool_teardown(void) {
    pthread_mutex_lock(&wx_pool_lock);
    if (wx_left) munmap(wx_next, wx_left);
    wx_left = 0;
    pthread_mutex_unlock(&wx_pool_lock);
}

static void *trjitt_map_rw(size_t len) {
    return mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
}

void *trjitt_wx_take_pages(size_t len, size_t page) {
    if (TRJITT_HUGE_SIZE % page != 0) return trjitt_map_rw(len);
    if (len < TRJITT_HUGE_SIZE) {
        pthread_mutex_lock(&wx_pool_lock);
        if (len > wx_left) {
            if (wx_left) munmap(wx_next, wx_left);
            wx_left = 0;
            wx_next = trjitt_map_rw(TRJITT_HUGE_SIZE);
            if (wx_next == MAP_FAILED || !trjitt_wx_ptr_below_la48(wx_next, TRJITT_HUGE_SIZE)) {
                if (wx_next != MAP_FAILED) munmap(wx_next, TRJITT_HUGE_SIZE);
                pthread_mutex_unlock(&wx_pool_lock);
                return trjitt_map_rw(len);
            }
            wx_left = TRJITT_HUGE_SIZE;
        }
        void *mem = wx_next;
        wx_next += len;
        wx_left -= len;
        pthread_mutex_unlock(&wx_pool_lock);
        return mem;
    }

    /* Align large images without charging each handle for a partly used
     * final huge page. Fall back to a plain mapping under address pressure. */
    size_t extra = TRJITT_HUGE_SIZE - page;
    if (len > SIZE_MAX - extra) return trjitt_map_rw(len);
    uint8_t *base = trjitt_map_rw(len + extra);
    if (base == MAP_FAILED) return trjitt_map_rw(len);
    size_t prefix = (-(uintptr_t)base) & (TRJITT_HUGE_SIZE - 1);
    uint8_t *mem = base + prefix;
    if (prefix) munmap(base, prefix);
    if (extra > prefix) munmap(mem + len, extra - prefix);
    return mem;
}
#endif

/*
 * Single-source native ABI structs (`TrjittNativeCtx`, `TrjittExtRegion`, `TrjittHostConfig`,
 * `LeanSvmJitContext`) are included directly from `include/trjitt_host.h` and
 * `include/lean_svm_jit.h` above. `TrjittNativeCtx` (`0x918` = 2328 B) is distinct from
 * `LeanSvmJitContext` (`0xCC0` = 3264 B); they share only the 0x68-byte prefix (`regs[11]`,
 * `cu`, `exit_code`, `syscall_id`) and diverge at +0x68.
 */
typedef trjitt_host_syscall_cb_t trjitt_syscall_cb_t;

_Static_assert(offsetof(TrjittNativeCtx, regs) == 0x00, "TrjittNativeCtx.regs offset");
_Static_assert(offsetof(TrjittNativeCtx, cu) == 0x58, "TrjittNativeCtx.cu offset");
_Static_assert(offsetof(TrjittNativeCtx, exit_code) == 0x60, "TrjittNativeCtx.exit_code offset");
_Static_assert(offsetof(TrjittNativeCtx, syscall_id) == 0x64, "TrjittNativeCtx.syscall_id offset");
_Static_assert(offsetof(TrjittNativeCtx, rodata_ptr) == 0x68, "TrjittNativeCtx.rodata_ptr offset");
_Static_assert(offsetof(TrjittNativeCtx, input_len) == 0xA0, "TrjittNativeCtx.input_len offset");
_Static_assert(offsetof(TrjittNativeCtx, rodata_vaddr) == 0xA8, "TrjittNativeCtx.rodata_vaddr offset");
_Static_assert(offsetof(TrjittNativeCtx, syscall_trampoline) == 0xB0, "TrjittNativeCtx.syscall_trampoline offset");
_Static_assert(offsetof(TrjittNativeCtx, user_data) == 0xB8, "TrjittNativeCtx.user_data offset");
_Static_assert(offsetof(TrjittNativeCtx, halt_pc) == 0xC0, "TrjittNativeCtx.halt_pc offset");
_Static_assert(offsetof(TrjittNativeCtx, stack_wptr) == 0xC8, "TrjittNativeCtx.stack_wptr offset");
_Static_assert(offsetof(TrjittNativeCtx, heap_wptr) == 0xD8, "TrjittNativeCtx.heap_wptr offset");
_Static_assert(offsetof(TrjittNativeCtx, input_wlen) == 0xF0, "TrjittNativeCtx.input_wlen offset");
_Static_assert(offsetof(TrjittNativeCtx, fault_vaddr) == 0xF8, "TrjittNativeCtx.fault_vaddr offset");
_Static_assert(offsetof(TrjittNativeCtx, fault_len) == 0x100, "TrjittNativeCtx.fault_len offset");
_Static_assert(offsetof(TrjittNativeCtx, fault_kind) == 0x104, "TrjittNativeCtx.fault_kind offset");
_Static_assert(offsetof(TrjittNativeCtx, ext_regions_ptr) == 0x108, "TrjittNativeCtx.ext_regions_ptr offset");
_Static_assert(offsetof(TrjittNativeCtx, ext_regions_count) == 0x110, "TrjittNativeCtx.ext_regions_count offset");
_Static_assert(offsetof(TrjittNativeCtx, region_guess) == 0x118, "TrjittNativeCtx.region_guess offset");
_Static_assert(sizeof(TrjittNativeCtx) == 0x918, "TrjittNativeCtx size == 2328");
_Static_assert(sizeof(TrjittExtRegion) == 0x20, "TrjittExtRegion size == 32");
_Static_assert(sizeof(TrjittHostConfig) == 0x20, "TrjittHostConfig size == 32");

_Static_assert(offsetof(LeanSvmJitContext, regs) == 0x00, "LeanSvmJitContext.regs offset");
_Static_assert(offsetof(LeanSvmJitContext, cu_remaining) == 0x58, "LeanSvmJitContext.cu_remaining offset");
_Static_assert(offsetof(LeanSvmJitContext, exit_code) == 0x60, "LeanSvmJitContext.exit_code offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_id) == 0x64, "LeanSvmJitContext.syscall_id offset");
_Static_assert(offsetof(LeanSvmJitContext, rodata_ptr) == 0x78, "LeanSvmJitContext.rodata_ptr offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_trampoline) == 0xB8, "LeanSvmJitContext.syscall_trampoline offset");
_Static_assert(offsetof(LeanSvmJitContext, call_frames) == 0xC0, "LeanSvmJitContext.call_frames offset");
_Static_assert(sizeof(LeanSvmJitContext) == 0xCC0, "LeanSvmJitContext size == 0xCC0 (3264 bytes)");

/* The ONLY layout the two context ABIs share: the 0x68-byte register/CU/exit/syscall prefix. */
_Static_assert(offsetof(TrjittNativeCtx, regs) == offsetof(LeanSvmJitContext, regs), "shared prefix: regs");
_Static_assert(offsetof(TrjittNativeCtx, cu) == offsetof(LeanSvmJitContext, cu_remaining), "shared prefix: cu");
_Static_assert(offsetof(TrjittNativeCtx, exit_code) == offsetof(LeanSvmJitContext, exit_code), "shared prefix: exit_code");
_Static_assert(offsetof(TrjittNativeCtx, syscall_id) == offsetof(LeanSvmJitContext, syscall_id), "shared prefix: syscall_id");
_Static_assert(offsetof(TrjittNativeCtx, rodata_ptr) == 0x68 && offsetof(LeanSvmJitContext, next_pc) == 0x68,
               "ABIs diverge at +0x68 (rodata_ptr vs next_pc)");

typedef int64_t (*lean_svm_syscall_cb_t)(LeanSvmJitContext *);

/* Exit code constants matching Trjitt.Sbpf.ExitCode.toUInt32 */
#define TRJITT_EXIT_OK              0U
#define TRJITT_EXIT_OOC             1U
#define TRJITT_EXIT_DIV_ZERO        2U
#define TRJITT_EXIT_ACCESS_VIOL     3U
#define TRJITT_EXIT_CALL_DEPTH      4U
#define TRJITT_EXIT_INVALID_CALL    5U
#define TRJITT_EXIT_OVERRUN         6U
#define TRJITT_EXIT_SYSCALL_ABORT   7U

/* Canonical Solana Murmur3-32 syscall hashes (match Trjitt.SvmSyscalls) */
#define TRJITT_SYS_ABORT                 0xb6fc1a11U
#define TRJITT_SYS_SOL_PANIC             0x686093bbU
#define TRJITT_SYS_SOL_LOG               0x207559bdU
#define TRJITT_SYS_SOL_LOG_64            0x5c2a3178U
#define TRJITT_SYS_SOL_LOG_COMPUTE_UNITS 0x52ba5096U
#define TRJITT_SYS_SOL_MEMCPY            0x717cc4a3U
#define TRJITT_SYS_SOL_MEMMOVE           0x434371f8U
#define TRJITT_SYS_SOL_MEMSET            0x3770fb22U
#define TRJITT_SYS_SOL_MEMCMP            0x5fdcde31U
#define TRJITT_SYS_SOL_GET_CLOCK_SYSVAR  0xd56b5fe9U
#define TRJITT_SYS_SOL_GET_RENT_SYSVAR   0xbf7188f6U
#define TRJITT_SYS_SOL_GET_SYSVAR        0x13c1b505U
#define TRJITT_SYS_SOL_SHA256            0x11f49d86U
#define TRJITT_SYS_SOL_SET_RETURN_DATA   0xa226d3ebU
#define TRJITT_SYS_SOL_GET_RETURN_DATA   0x5d2245e4U
#define TRJITT_SYS_SOL_LOG_PUBKEY        0x7ef088caU
#define TRJITT_SYS_SOL_LOG_DATA          0x7317b434U
#define TRJITT_SYS_SOL_GET_STACK_HEIGHT  0x85532d94U

#define TRJITT_MAX_RETURN_DATA           1024ULL
#define TRJITT_MAX_LOG_DATA_SLICES       10000ULL
#define TRJITT_MAX_SHA256_SLICES         20000ULL

static const uint8_t TRJITT_SYSVAR_RENT_ID[32] = {
    0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51,
    0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f,
    0x58, 0xda, 0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44,
    0xe3, 0xdb, 0xd9, 0x8a, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_SYSVAR_CLOCK_ID[32] = {
    0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9,
    0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
    0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c,
    0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_DEFAULT_RENT_IN_MEM[24] = {
    0x98, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
    0x32, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_DEFAULT_CLOCK_BYTES[40] = {
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
};

#define TRJITT_MM_RODATA_DEFAULT 0x100000000ULL
#define TRJITT_MM_STACK_START    0x200000000ULL
#define TRJITT_MM_HEAP_START     0x300000000ULL
#define TRJITT_MM_INPUT_START    0x400000000ULL

static inline uint64_t trjitt_abs_diff_u64(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (b - a);
}

static inline uint64_t trjitt_read_u64_le(const uint8_t *p) {
    return (uint64_t)p[0]
         | ((uint64_t)p[1] << 8)
         | ((uint64_t)p[2] << 16)
         | ((uint64_t)p[3] << 24)
         | ((uint64_t)p[4] << 32)
         | ((uint64_t)p[5] << 40)
         | ((uint64_t)p[6] << 48)
         | ((uint64_t)p[7] << 56);
}

static inline void trjitt_write_u64_le(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v & 0xFFULL);
    p[1] = (uint8_t)((v >> 8) & 0xFFULL);
    p[2] = (uint8_t)((v >> 16) & 0xFFULL);
    p[3] = (uint8_t)((v >> 24) & 0xFFULL);
    p[4] = (uint8_t)((v >> 32) & 0xFFULL);
    p[5] = (uint8_t)((v >> 40) & 0xFFULL);
    p[6] = (uint8_t)((v >> 48) & 0xFFULL);
    p[7] = (uint8_t)((v >> 56) & 0xFFULL);
}

/* Thread-local per-execution return data slot (`sol_set_return_data` / `sol_get_return_data`). */
typedef struct {
    uint8_t  data[TRJITT_MAX_RETURN_DATA];
    uint64_t len;
    uint8_t  prog_id[32];
} TrjittReturnData;

static _Thread_local TrjittReturnData g_trjitt_retdata;

static inline void trjitt_reset_retdata(void) {
    g_trjitt_retdata.len = 0ULL;
    memset(g_trjitt_retdata.prog_id, 0, sizeof(g_trjitt_retdata.prog_id));
}

/* Strict RFC 3629 UTF-8 validator (matches `Trjitt.SvmSyscalls.isValidUtf8Slice` & Agave `sol_log_`). */
static int trjitt_is_valid_utf8(const uint8_t *buf, uint64_t len) {
    uint64_t i = 0;
    while (i < len) {
        uint8_t b0 = buf[i];
        if (b0 <= 0x7FU) {
            i += 1ULL;
        } else if (b0 >= 0xC2U && b0 <= 0xDFU) {
            if (i + 1ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL];
            if ((b1 & 0xC0U) != 0x80U) return 0;
            i += 2ULL;
        } else if (b0 == 0xE0U) {
            if (i + 2ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL];
            if (b1 < 0xA0U || b1 > 0xBFU || (b2 & 0xC0U) != 0x80U) return 0;
            i += 3ULL;
        } else if ((b0 >= 0xE1U && b0 <= 0xECU) || (b0 >= 0xEEU && b0 <= 0xEFU)) {
            if (i + 2ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL];
            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U) return 0;
            i += 3ULL;
        } else if (b0 == 0xEDU) {
            if (i + 2ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL];
            if (b1 < 0x80U || b1 > 0x9FU || (b2 & 0xC0U) != 0x80U) return 0;
            i += 3ULL;
        } else if (b0 == 0xF0U) {
            if (i + 3ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL], b3 = buf[i + 3ULL];
            if (b1 < 0x90U || b1 > 0xBFU || (b2 & 0xC0U) != 0x80U || (b3 & 0xC0U) != 0x80U) return 0;
            i += 4ULL;
        } else if (b0 >= 0xF1U && b0 <= 0xF3U) {
            if (i + 3ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL], b3 = buf[i + 3ULL];
            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U || (b3 & 0xC0U) != 0x80U) return 0;
            i += 4ULL;
        } else if (b0 == 0xF4U) {
            if (i + 3ULL >= len) return 0;
            uint8_t b1 = buf[i + 1ULL], b2 = buf[i + 2ULL], b3 = buf[i + 3ULL];
            if (b1 < 0x80U || b1 > 0x8FU || (b2 & 0xC0U) != 0x80U || (b3 & 0xC0U) != 0x80U) return 0;
            i += 4ULL;
        } else {
            return 0;
        }
    }
    return 1;
}

/* Pure FIPS 180-4 SHA-256 implementation (matches `Trjitt.SvmSyscalls.sha256` bit-for-bit). */
static const uint32_t TRJITT_SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

typedef struct {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t  buf[64];
    size_t   buf_len;
} TrjittSha256Ctx;

static inline uint32_t trjitt_rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32U - n));
}

static void trjitt_sha256_init(TrjittSha256Ctx *ctx) {
    ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
    ctx->total_len = 0ULL;
    ctx->buf_len = 0U;
}

static void trjitt_sha256_compress(TrjittSha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i * 4] << 24)
             | ((uint32_t)block[i * 4 + 1] << 16)
             | ((uint32_t)block[i * 4 + 2] << 8)
             | (uint32_t)block[i * 4 + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = trjitt_rotr32(w[i - 15], 7U) ^ trjitt_rotr32(w[i - 15], 18U) ^ (w[i - 15] >> 3);
        uint32_t s1 = trjitt_rotr32(w[i - 2], 17U) ^ trjitt_rotr32(w[i - 2], 19U) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = trjitt_rotr32(e, 6U) ^ trjitt_rotr32(e, 11U) ^ trjitt_rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + TRJITT_SHA256_K[i] + w[i];
        uint32_t S0 = trjitt_rotr32(a, 2U) ^ trjitt_rotr32(a, 13U) ^ trjitt_rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void trjitt_sha256_update(TrjittSha256Ctx *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += (uint64_t)len;
    size_t i = 0;
    if (ctx->buf_len > 0) {
        size_t need = 64U - ctx->buf_len;
        if (len < need) {
            memcpy(ctx->buf + ctx->buf_len, data, len);
            ctx->buf_len += len;
            return;
        }
        memcpy(ctx->buf + ctx->buf_len, data, need);
        trjitt_sha256_compress(ctx, ctx->buf);
        ctx->buf_len = 0;
        i = need;
    }
    while (i + 64U <= len) {
        trjitt_sha256_compress(ctx, data + i);
        i += 64U;
    }
    if (i < len) {
        ctx->buf_len = len - i;
        memcpy(ctx->buf, data + i, ctx->buf_len);
    }
}

static void trjitt_sha256_final(TrjittSha256Ctx *ctx, uint8_t out[32]) {
    uint64_t total_bits = ctx->total_len * 8ULL;
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56U) {
        memset(ctx->buf + ctx->buf_len, 0, 64U - ctx->buf_len);
        trjitt_sha256_compress(ctx, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56U - ctx->buf_len);
    for (int i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)((total_bits >> ((7 - i) * 8)) & 0xFFULL);
    }
    trjitt_sha256_compress(ctx, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[i * 4 + 0] = (uint8_t)((ctx->h[i] >> 24) & 0xFFU);
        out[i * 4 + 1] = (uint8_t)((ctx->h[i] >> 16) & 0xFFU);
        out[i * 4 + 2] = (uint8_t)((ctx->h[i] >> 8) & 0xFFU);
        out[i * 4 + 3] = (uint8_t)(ctx->h[i] & 0xFFU);
    }
}

static inline uint64_t trjitt_mem_op_cu_cost(uint64_t len) {
    uint64_t scaled = len / 250ULL;
    return (scaled >= 10ULL) ? scaled : 10ULL;
}

static inline int trjitt_consume_cu(TrjittNativeCtx *ctx, uint64_t cost) {
    if (ctx->cu < 0 || cost > (uint64_t)ctx->cu) {
        ctx->cu = -1;
        ctx->exit_code = TRJITT_EXIT_OOC;
        return 0;
    }
    ctx->cu = (int64_t)((uint64_t)ctx->cu - cost);
    return 1;
}

static inline int trjitt_translate_region_slice(
    uint64_t base_vaddr,
    uint8_t *host_ptr,
    uint64_t region_len,
    uint64_t vaddr,
    uint64_t len,
    uint8_t **out_ptr
) {
    if (vaddr < base_vaddr) return 0;
    uint64_t off = vaddr - base_vaddr;
    if (off > region_len || len > region_len - off) return 0;
    if (len == 0) {
        /* Zero-length slice: never form `host_ptr + off` (`NULL + 0` is undefined in C). */
        *out_ptr = NULL;
        return 1;
    }
    if (host_ptr == NULL) return 0;
    *out_ptr = host_ptr + off;
    return 1;
}

/* Priority order matches Trjitt.SvmSyscalls.readGuestSlice: stack -> input -> heap -> rodata -> ext_regions. */
static inline int trjitt_translate_read(
    const TrjittNativeCtx *ctx,
    uint64_t vaddr,
    uint64_t len,
    const uint8_t **out_ptr
) {
    uint8_t *p = NULL;
    if (trjitt_translate_region_slice(TRJITT_MM_STACK_START, ctx->stack_ptr, ctx->stack_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_INPUT_START, ctx->input_ptr, ctx->input_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_HEAP_START,  ctx->heap_ptr,  ctx->heap_len,  vaddr, len, &p) ||
        trjitt_translate_region_slice(ctx->rodata_vaddr,     ctx->rodata_ptr, ctx->rodata_len, vaddr, len, &p)) {
        *out_ptr = p;
        return 1;
    }
    if (ctx->ext_regions_ptr != NULL && ctx->ext_regions_count > 0ULL) {
        for (uint64_t i = 0; i < ctx->ext_regions_count; i++) {
            const TrjittExtRegion *r = &ctx->ext_regions_ptr[i];
            if (trjitt_translate_region_slice(r->vm_addr, r->host_ptr, r->len, vaddr, len, &p)) {
                *out_ptr = p;
                return 1;
            }
        }
    }
    return 0;
}

/* Priority order matches Trjitt.SvmSyscalls.writeGuestSlice: stack -> input -> heap -> ext_regions (writable views ONLY!).
 * Always uses `*_wptr` / `*_wlen` (`0xC8..0xF0`) so read-only regions (`*_wlen == 0`) are never writable. */
static inline int trjitt_translate_write(
    const TrjittNativeCtx *ctx,
    uint64_t vaddr,
    uint64_t len,
    uint8_t **out_ptr
) {
    uint8_t *p = NULL;
    if ((ctx->stack_wlen > 0ULL &&
         trjitt_translate_region_slice(TRJITT_MM_STACK_START, ctx->stack_wptr, ctx->stack_wlen, vaddr, len, &p)) ||
        (ctx->input_wlen > 0ULL &&
         trjitt_translate_region_slice(TRJITT_MM_INPUT_START, ctx->input_wptr, ctx->input_wlen, vaddr, len, &p)) ||
        (ctx->heap_wlen > 0ULL &&
         trjitt_translate_region_slice(TRJITT_MM_HEAP_START,  ctx->heap_wptr,  ctx->heap_wlen,  vaddr, len, &p))) {
        *out_ptr = p;
        return 1;
    }
    if (ctx->ext_regions_ptr != NULL && ctx->ext_regions_count > 0ULL) {
        for (uint64_t i = 0; i < ctx->ext_regions_count; i++) {
            const TrjittExtRegion *r = &ctx->ext_regions_ptr[i];
            if ((r->flags & TRJITT_EXT_REGION_WRITABLE) != 0U && r->len > 0ULL &&
                trjitt_translate_region_slice(r->vm_addr, r->host_ptr, r->len, vaddr, len, &p)) {
                *out_ptr = p;
                return 1;
            }
        }
    }
    return 0;
}

static inline int64_t trjitt_record_av(
    TrjittNativeCtx *ctx,
    uint64_t vaddr,
    uint64_t len,
    uint32_t fault_kind
) {
    ctx->exit_code   = TRJITT_EXIT_ACCESS_VIOL;
    ctx->fault_vaddr = vaddr;
    ctx->fault_len   = (len > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)len;
    ctx->fault_kind  = fault_kind;
    return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
}

/*
 * Native Solana built-in syscall trampoline matching `Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler`
 * bit-for-bit across registers, CU accounting, overlap enforcement, exit codes, and guest memory.
 */
static int64_t trjitt_solana_builtin(TrjittNativeCtx *ctx) {
    uint32_t hash = ctx->syscall_id;
    uint64_t r1 = ctx->regs[1];
    uint64_t r2 = ctx->regs[2];
    uint64_t r3 = ctx->regs[3];
    uint64_t r4 = ctx->regs[4];

    switch (hash) {
    case TRJITT_SYS_ABORT:
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;

    case TRJITT_SYS_SOL_PANIC: {
        if (!trjitt_consume_cu(ctx, r2)) return (int64_t)TRJITT_EXIT_OOC;
        if (r2 > 0ULL) {
            const uint8_t *msg_ptr = NULL;
            if (!trjitt_translate_read(ctx, r1, r2, &msg_ptr)) {
                return trjitt_record_av(ctx, r1, r2, TRJITT_FAULT_LOAD_AV);
            }
        }
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
    }

    case TRJITT_SYS_SOL_LOG: {
        uint64_t cost = (r2 >= 100ULL) ? r2 : 100ULL;
        if (!trjitt_consume_cu(ctx, cost)) return (int64_t)TRJITT_EXIT_OOC;
        if (r2 > 0ULL) {
            const uint8_t *msg_ptr = NULL;
            if (!trjitt_translate_read(ctx, r1, r2, &msg_ptr)) {
                return trjitt_record_av(ctx, r1, r2, TRJITT_FAULT_LOAD_AV);
            }
            if (!trjitt_is_valid_utf8(msg_ptr, r2)) {
                ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
                return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
            }
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_LOG_64:
    case TRJITT_SYS_SOL_LOG_COMPUTE_UNITS:
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;

    case TRJITT_SYS_SOL_MEMCPY: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0 && trjitt_abs_diff_u64(r1, r2) < r3) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        if (r3 > 0) {
            const uint8_t *src = NULL;
            uint8_t *dst = NULL;
            if (!trjitt_translate_read(ctx, r2, r3, &src)) {
                return trjitt_record_av(ctx, r2, r3, TRJITT_FAULT_LOAD_AV);
            }
            if (!trjitt_translate_write(ctx, r1, r3, &dst)) {
                return trjitt_record_av(ctx, r1, r3, TRJITT_FAULT_STORE_AV);
            }
            memcpy(dst, src, (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMMOVE: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0) {
            const uint8_t *src = NULL;
            uint8_t *dst = NULL;
            if (!trjitt_translate_read(ctx, r2, r3, &src)) {
                return trjitt_record_av(ctx, r2, r3, TRJITT_FAULT_LOAD_AV);
            }
            if (!trjitt_translate_write(ctx, r1, r3, &dst)) {
                return trjitt_record_av(ctx, r1, r3, TRJITT_FAULT_STORE_AV);
            }
            memmove(dst, src, (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMSET: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0) {
            uint8_t *dst = NULL;
            if (!trjitt_translate_write(ctx, r1, r3, &dst)) {
                return trjitt_record_av(ctx, r1, r3, TRJITT_FAULT_STORE_AV);
            }
            memset(dst, (int)(uint8_t)(r2 & 0xFFULL), (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMCMP: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        const uint8_t *p1 = NULL;
        const uint8_t *p2 = NULL;
        if (r3 > 0) {
            if (!trjitt_translate_read(ctx, r1, r3, &p1)) {
                return trjitt_record_av(ctx, r1, r3, TRJITT_FAULT_LOAD_AV);
            }
            if (!trjitt_translate_read(ctx, r2, r3, &p2)) {
                return trjitt_record_av(ctx, r2, r3, TRJITT_FAULT_LOAD_AV);
            }
        }
        uint8_t *out_res = NULL;
        if (!trjitt_translate_write(ctx, r4, 4ULL, &out_res)) {
            return trjitt_record_av(ctx, r4, 4ULL, TRJITT_FAULT_STORE_AV);
        }
        int32_t diff = 0;
        for (uint64_t i = 0; i < r3; i++) {
            if (p1[i] != p2[i]) {
                diff = (int32_t)p1[i] - (int32_t)p2[i];
                break;
            }
        }
        uint32_t diff_le = (uint32_t)diff;
        out_res[0] = (uint8_t)(diff_le & 0xFFU);
        out_res[1] = (uint8_t)((diff_le >> 8) & 0xFFU);
        out_res[2] = (uint8_t)((diff_le >> 16) & 0xFFU);
        out_res[3] = (uint8_t)((diff_le >> 24) & 0xFFU);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_RENT_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 124ULL)) return (int64_t)TRJITT_EXIT_OOC;
        if ((r1 & 7ULL) != 0ULL) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        uint8_t *dst = NULL;
        if (!trjitt_translate_write(ctx, r1, 24ULL, &dst)) {
            return trjitt_record_av(ctx, r1, 24ULL, TRJITT_FAULT_STORE_AV);
        }
        memcpy(dst, TRJITT_DEFAULT_RENT_IN_MEM, 24);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_CLOCK_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 140ULL)) return (int64_t)TRJITT_EXIT_OOC;
        if ((r1 & 7ULL) != 0ULL) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        uint8_t *dst = NULL;
        if (!trjitt_translate_write(ctx, r1, 40ULL, &dst)) {
            return trjitt_record_av(ctx, r1, 40ULL, TRJITT_FAULT_STORE_AV);
        }
        memcpy(dst, TRJITT_DEFAULT_CLOCK_BYTES, 40);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 100ULL + trjitt_mem_op_cu_cost(r4))) {
            return (int64_t)TRJITT_EXIT_OOC;
        }
        const uint8_t *id_ptr = NULL;
        if (!trjitt_translate_read(ctx, r1, 32ULL, &id_ptr)) {
            return trjitt_record_av(ctx, r1, 32ULL, TRJITT_FAULT_LOAD_AV);
        }
        uint8_t *dst = NULL;
        if ((r4 > 0 && !trjitt_translate_write(ctx, r2, r4, &dst)) || (r3 + r4 < r3)) {
            return trjitt_record_av(ctx, r2, r4, TRJITT_FAULT_STORE_AV);
        }
        const uint8_t *whole = NULL;
        uint64_t whole_len = 0;
        if (memcmp(id_ptr, TRJITT_SYSVAR_RENT_ID, 32) == 0) {
            whole = TRJITT_DEFAULT_RENT_IN_MEM;
            whole_len = 17ULL;
        } else if (memcmp(id_ptr, TRJITT_SYSVAR_CLOCK_ID, 32) == 0) {
            whole = TRJITT_DEFAULT_CLOCK_BYTES;
            whole_len = 40ULL;
        }
        if (whole_len == 0) {
            ctx->regs[0] = 2;
        } else if (r3 + r4 > whole_len) {
            ctx->regs[0] = 1;
        } else {
            if (r4 > 0) memcpy(dst, whole + r3, (size_t)r4);
            ctx->regs[0] = 0;
        }
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_LOG_PUBKEY: {
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        const uint8_t *pk_ptr = NULL;
        if (!trjitt_translate_read(ctx, r1, 32ULL, &pk_ptr)) {
            return trjitt_record_av(ctx, r1, 32ULL, TRJITT_FAULT_LOAD_AV);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_LOG_DATA: {
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        if (r2 > TRJITT_MAX_LOG_DATA_SLICES) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        const uint8_t *descs = NULL;
        if (r2 > 0ULL && !trjitt_translate_read(ctx, r1, r2 * 16ULL, &descs)) {
            return trjitt_record_av(ctx, r1, r2 * 16ULL, TRJITT_FAULT_LOAD_AV);
        }
        uint64_t total_bytes = 0ULL;
        for (uint64_t i = 0; i < r2; i++) {
            uint64_t slen = trjitt_read_u64_le(descs + i * 16ULL + 8ULL);
            if (slen > UINT64_MAX - total_bytes) {
                ctx->cu = -1;
                ctx->exit_code = TRJITT_EXIT_OOC;
                return (int64_t)TRJITT_EXIT_OOC;
            }
            total_bytes += slen;
        }
        uint64_t base_slices_cost = r2 * 100ULL;
        if (total_bytes > UINT64_MAX - base_slices_cost) {
            ctx->cu = -1;
            ctx->exit_code = TRJITT_EXIT_OOC;
            return (int64_t)TRJITT_EXIT_OOC;
        }
        if (!trjitt_consume_cu(ctx, base_slices_cost + total_bytes)) {
            return (int64_t)TRJITT_EXIT_OOC;
        }
        for (uint64_t i = 0; i < r2; i++) {
            uint64_t sptr = trjitt_read_u64_le(descs + i * 16ULL);
            uint64_t slen = trjitt_read_u64_le(descs + i * 16ULL + 8ULL);
            if (slen > 0ULL) {
                const uint8_t *sp = NULL;
                if (!trjitt_translate_read(ctx, sptr, slen, &sp)) {
                    return trjitt_record_av(ctx, sptr, slen, TRJITT_FAULT_LOAD_AV);
                }
            }
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_STACK_HEIGHT:
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        ctx->regs[0] = 1ULL; /* TRANSACTION_LEVEL_STACK_HEIGHT */
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;

    case TRJITT_SYS_SOL_SET_RETURN_DATA: {
        uint64_t cost = r2 / 250ULL + 100ULL;
        if (!trjitt_consume_cu(ctx, cost)) return (int64_t)TRJITT_EXIT_OOC;
        if (r2 > TRJITT_MAX_RETURN_DATA) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        if (r2 > 0ULL) {
            const uint8_t *src = NULL;
            if (!trjitt_translate_read(ctx, r1, r2, &src)) {
                return trjitt_record_av(ctx, r1, r2, TRJITT_FAULT_LOAD_AV);
            }
            memcpy(g_trjitt_retdata.data, src, (size_t)r2);
        }
        g_trjitt_retdata.len = r2;
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_RETURN_DATA: {
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        uint64_t avail = g_trjitt_retdata.len;
        uint64_t copy_len = (avail < r2) ? avail : r2;
        if (copy_len > 0ULL) {
            if (!trjitt_consume_cu(ctx, (copy_len + 32ULL) / 250ULL)) {
                return (int64_t)TRJITT_EXIT_OOC;
            }
            uint8_t *dst_data = NULL;
            uint8_t *dst_pid = NULL;
            if (!trjitt_translate_write(ctx, r1, copy_len, &dst_data)) {
                return trjitt_record_av(ctx, r1, copy_len, TRJITT_FAULT_STORE_AV);
            }
            if (!trjitt_translate_write(ctx, r3, 32ULL, &dst_pid)) {
                return trjitt_record_av(ctx, r3, 32ULL, TRJITT_FAULT_STORE_AV);
            }
            memcpy(dst_data, g_trjitt_retdata.data, (size_t)copy_len);
            memcpy(dst_pid, g_trjitt_retdata.prog_id, 32U);
        }
        ctx->regs[0] = avail;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_SHA256: {
        if (r2 > TRJITT_MAX_SHA256_SLICES) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        if (!trjitt_consume_cu(ctx, 85ULL)) return (int64_t)TRJITT_EXIT_OOC;
        uint8_t *out_hash = NULL;
        if (!trjitt_translate_write(ctx, r3, 32ULL, &out_hash)) {
            return trjitt_record_av(ctx, r3, 32ULL, TRJITT_FAULT_STORE_AV);
        }
        const uint8_t *descs = NULL;
        if (r2 > 0ULL && !trjitt_translate_read(ctx, r1, r2 * 16ULL, &descs)) {
            return trjitt_record_av(ctx, r1, r2 * 16ULL, TRJITT_FAULT_LOAD_AV);
        }
        TrjittSha256Ctx sha;
        trjitt_sha256_init(&sha);
        for (uint64_t i = 0; i < r2; i++) {
            uint64_t sptr = trjitt_read_u64_le(descs + i * 16ULL);
            uint64_t slen = trjitt_read_u64_le(descs + i * 16ULL + 8ULL);
            uint64_t scost = (slen / 2ULL >= 10ULL) ? (slen / 2ULL) : 10ULL;
            if (!trjitt_consume_cu(ctx, scost)) {
                return (int64_t)TRJITT_EXIT_OOC;
            }
            if (slen > 0ULL) {
                const uint8_t *sp = NULL;
                if (!trjitt_translate_read(ctx, sptr, slen, &sp)) {
                    return trjitt_record_av(ctx, sptr, slen, TRJITT_FAULT_LOAD_AV);
                }
                trjitt_sha256_update(&sha, sp, (size_t)slen);
            }
        }
        trjitt_sha256_final(&sha, out_hash);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    default:
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
    }
}

#if TRJITT_MEM_LEAF
static void *trjitt_inline_mem_entry(void) {
#if defined(__x86_64__)
    if (__builtin_cpu_supports("avx2")) return (void *)&trjitt_mem_avx2;
#endif
    return (void *)&trjitt_mem_leaf;
}
#endif

LEAN_EXPORT int trjitt_host_enable_inline_mem(TrjittNativeCtx *ctx) {
#if TRJITT_MEM_LEAF
    if (!ctx || !ctx->syscall_trampoline || ctx->ext_regions_count ||
        ctx->ext_regions_ptr || ctx->user_data) return 0;
    ctx->user_data = trjitt_inline_mem_entry();
    ctx->ext_regions_ptr = (const TrjittExtRegion *)UINTPTR_MAX;
    return 1;
#else
    (void)ctx;
    return 0;
#endif
}

LEAN_EXPORT int trjitt_host_enable_inline_mem_ctx(TrjittHostCtx *h) {
#if TRJITT_MEM_LEAF
    if (!h || !h->native.syscall_trampoline || h->native.ext_regions_count) return 0;
    void *entry = trjitt_inline_mem_entry();
    if (h->native.user_data && h->native.user_data != entry) h->host_data = h->native.user_data;
    h->native.user_data = entry;
    h->native.ext_regions_ptr = (const TrjittExtRegion *)UINTPTR_MAX;
    return 1;
#else
    (void)h;
    return 0;
#endif
}

/* Builtins only change guest data, registers, metering and fault details. */
static int64_t trjitt_solana_builtin_trampoline(TrjittNativeCtx *ctx) {
    int64_t rc = trjitt_solana_builtin(ctx);
    if (rc == 0) trjitt_host_regions_unchanged(ctx);
    return rc;
}

/*
 * Explicit `LeanSvmJitContext` (0xCC0) <-> `TrjittNativeCtx` (0xF8) conversion for the
 * `lean_svm_jit.h` drop-in shim (`ffi/lean_svm_jit_cabi.c`) and external syscall callbacks.
 *
 * Round-trip contract (`from` then native run then `to` on the SAME `LeanSvmJitContext`):
 *   - fields native code can change (`regs`, `cu`, `exit_code`, `syscall_id`) are written back;
 *   - every `LeanSvmJitContext` field `TrjittNativeCtx` does not model (`next_pc`, `call_depth`,
 *     `call_frames`, the region pointer/length fields) is never written by `to`, so it survives the
 *     round trip bit-for-bit. Trjitt native code runs a whole program to `exit` and keeps its call
 *     frames on the host stack, so it has no suspended `next_pc` / shadow-stack state to report;
 *   - `cu` is transferred as raw 64-bit two's-complement bits in both directions;
 *   - `exit_code` maps onto the coarser `LEAN_SVM_EXIT_*` enum: `INVALID_CALL` and `OVERRUN` both
 *     become `LEAN_SVM_EXIT_INVALID_OP` (the header has no finer code for them).
 */
static int64_t trjitt_lean_svm_cb_adapter(TrjittNativeCtx *ctx) {
    LeanSvmJitContext *svm = (LeanSvmJitContext *)ctx->user_data;
    if (!svm || svm->syscall_trampoline == 0) {
        return trjitt_solana_builtin_trampoline(ctx);
    }
    memcpy(svm->regs, ctx->regs, sizeof(ctx->regs));
    svm->cu_remaining = (uint64_t)ctx->cu;
    svm->exit_code = 0;
    svm->syscall_id = ctx->syscall_id;
    lean_svm_syscall_cb_t cb = (lean_svm_syscall_cb_t)(uintptr_t)svm->syscall_trampoline;
    int64_t rc = cb(svm);
    memcpy(ctx->regs, svm->regs, sizeof(ctx->regs));
    ctx->cu = (int64_t)svm->cu_remaining;
    if (rc == 0 && svm->exit_code == 0) {
        /* Only registers and CU are copied back from the shim. */
        trjitt_host_regions_unchanged(ctx);
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }
    switch (svm->exit_code) {
    case 1: ctx->exit_code = TRJITT_EXIT_OOC; break;
    case 2: ctx->exit_code = TRJITT_EXIT_DIV_ZERO; break;
    case 3: ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL; break;
    case 4: ctx->exit_code = TRJITT_EXIT_CALL_DEPTH; break;
    case 6: ctx->exit_code = TRJITT_EXIT_OVERRUN; break;
    default: ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT; break;
    }
    return (int64_t)ctx->exit_code;
}

void trjitt_from_lean_svm_ctx(
    TrjittNativeCtx *dst,
    LeanSvmJitContext *src,
    uint64_t rodata_vaddr
) {
    trjitt_reset_retdata();
    memset(dst, 0, sizeof(*dst));
    memcpy(dst->regs, src->regs, sizeof(dst->regs));
    dst->cu = (int64_t)src->cu_remaining;
    dst->exit_code = 0;
    dst->syscall_id = src->syscall_id;
    dst->rodata_ptr = (uint8_t *)(uintptr_t)src->rodata_ptr;
    dst->rodata_len = src->rodata_len;
    dst->stack_ptr  = (uint8_t *)(uintptr_t)src->stack_ptr;
    dst->stack_len  = src->stack_len;
    dst->heap_ptr   = (uint8_t *)(uintptr_t)src->heap_ptr;
    dst->heap_len   = src->heap_len;
    dst->input_ptr  = (uint8_t *)(uintptr_t)src->input_ptr;
    dst->input_len  = src->input_len;
    /* `lean_svm_jit.h` regions are all writable except rodata. */
    dst->stack_wptr = dst->stack_ptr;
    dst->stack_wlen = dst->stack_len;
    dst->heap_wptr  = dst->heap_ptr;
    dst->heap_wlen  = dst->heap_len;
    dst->input_wptr = dst->input_ptr;
    dst->input_wlen = dst->input_len;
    dst->rodata_vaddr = rodata_vaddr;
    dst->user_data = src->syscall_trampoline ? src : NULL;
    dst->syscall_trampoline = src->syscall_trampoline
        ? trjitt_lean_svm_cb_adapter
        : trjitt_solana_builtin_trampoline;
    if (!src->syscall_trampoline) trjitt_host_enable_inline_mem(dst);
}

void trjitt_to_lean_svm_ctx(
    LeanSvmJitContext *dst,
    const TrjittNativeCtx *src
) {
    /* Writes ONLY the shared mutable prefix; see the round-trip contract above. */
    memcpy(dst->regs, src->regs, sizeof(dst->regs));
    dst->cu_remaining = (uint64_t)src->cu;
    dst->syscall_id = src->syscall_id;
    switch (src->exit_code) {
    case TRJITT_EXIT_OK:            dst->exit_code = 0; break; /* LEAN_SVM_EXIT_OK            */
    case TRJITT_EXIT_OOC:           dst->exit_code = 1; break; /* LEAN_SVM_EXIT_OOC           */
    case TRJITT_EXIT_DIV_ZERO:      dst->exit_code = 2; break; /* LEAN_SVM_EXIT_DIV_ZERO      */
    case TRJITT_EXIT_ACCESS_VIOL:   dst->exit_code = 3; break; /* LEAN_SVM_EXIT_MEM_VIOLATION */
    case TRJITT_EXIT_CALL_DEPTH:    dst->exit_code = 4; break; /* LEAN_SVM_EXIT_CALL_DEPTH    */
    case TRJITT_EXIT_SYSCALL_ABORT: dst->exit_code = 5; break; /* LEAN_SVM_EXIT_SYSCALL       */
    default:                        dst->exit_code = 6; break; /* LEAN_SVM_EXIT_INVALID_OP    */
    }
}

LEAN_EXPORT uint64_t trjitt_lean_svm_ctx_size(void) {
    return (uint64_t)sizeof(LeanSvmJitContext);
}

LEAN_EXPORT uint32_t trjitt_host_arch(void) {
    return trjitt_wx_host_arch();
}

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static lean_obj_res mk_la48_error(const char *label, uint64_t addr, size_t len) {
    char msg[256];
    snprintf(msg, sizeof(msg),
             "trjitt_exec_native: %s buffer [0x%llx, +0x%zx) violates canonical LA48 (< 2^47) user-VA guard",
             label, (unsigned long long)addr, len);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res trjitt_exec_core(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    size_t code_len = lean_sarray_size(code_ba);
    if (code_len == 0 || entry_off >= (uint64_t)code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: empty code buffer or out-of-bounds entry_off")));
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((entry_off & 3ULL) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: unaligned AArch64 entry_off (must be 4-byte aligned)")));
    }
#endif

    void *mem = NULL;
    size_t map_len = 0;
    uint64_t bad_addr = 0;
    int map_rc = trjitt_wx_map_code(lean_sarray_cptr(code_ba), code_len, &mem, &map_len, &bad_addr);
    if (map_rc == TRJITT_WX_ERR_LA48) {
        return mk_la48_error("code", bad_addr, map_len);
    } else if (map_rc == TRJITT_WX_ERR_MPROTECT) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: W^X mprotect(PROT_READ|PROT_EXEC) failed")));
    } else if (map_rc == TRJITT_WX_ERR_ARGS) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: code buffer length overflow")));
    } else if (map_rc != TRJITT_WX_OK) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: W^X code mmap failed")));
    }

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    uint8_t *st_buf = st_len ? (uint8_t *)malloc(st_len) : NULL;
    uint8_t *hp_buf = hp_len ? (uint8_t *)malloc(hp_len) : NULL;
    uint8_t *in_buf = in_len ? (uint8_t *)malloc(in_len) : NULL;

    if ((st_len && !st_buf) || (hp_len && !hp_buf) || (in_len && !in_buf)) {
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: guest buffer allocation failed")));
    }

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));

    if (!trjitt_wx_ptr_below_la48(&ctx, sizeof(ctx))) {
        uint64_t bad = (uint64_t)(uintptr_t)&ctx;
        trjitt_wx_unmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("ctx", bad, sizeof(ctx));
    }
    if (!trjitt_wx_ptr_below_la48(ro_src, ro_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)ro_src;
        trjitt_wx_unmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("rodata", bad, ro_len);
    }
    if (!trjitt_wx_ptr_below_la48(st_buf, st_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)st_buf;
        trjitt_wx_unmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("stack", bad, st_len);
    }
    if (!trjitt_wx_ptr_below_la48(hp_buf, hp_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)hp_buf;
        trjitt_wx_unmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("heap", bad, hp_len);
    }
    if (!trjitt_wx_ptr_below_la48(in_buf, in_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)in_buf;
        trjitt_wx_unmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("input", bad, in_len);
    }

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    ctx.syscall_id = 0;
    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;
    ctx.stack_wptr = ctx.stack_ptr;
    ctx.stack_wlen = ctx.stack_len;
    ctx.heap_wptr  = ctx.heap_ptr;
    ctx.heap_wlen  = ctx.heap_len;
    ctx.input_wptr = ctx.input_ptr;
    ctx.input_wlen = ctx.input_len;
    ctx.rodata_vaddr = rodata_vaddr;
    ctx.syscall_trampoline = enable_syscalls ? trjitt_solana_builtin_trampoline : NULL;
    if (enable_syscalls) trjitt_host_enable_inline_mem(&ctx);

    trjitt_fn_t fn = (trjitt_fn_t)((uint8_t *)mem + entry_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    const int reset_st = (st_len != 0) && ((dirty_mask & 1U) != 0);
    const int reset_hp = (hp_len != 0) && ((dirty_mask & 2U) != 0);
    const int reset_in = (in_len != 0) && ((dirty_mask & 4U) != 0);
    const int any_mem_reset = reset_st | reset_hp | reset_in;

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        if (any_mem_reset && it > 0) {
            if (reset_st) memcpy(st_buf, st_src, st_len);
            if (reset_hp) memcpy(hp_buf, hp_src, hp_len);
            if (reset_in) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        ctx.syscall_id = 0;
        ctx.halt_pc = UINT64_MAX;
        ctx.fault_vaddr = 0;
        ctx.fault_len = 0;
        ctx.fault_kind = TRJITT_FAULT_NONE;
        if (enable_syscalls) trjitt_reset_retdata();
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;

    lean_object *out_stack = NULL;
    lean_object *out_heap  = NULL;
    lean_object *out_input = NULL;
    if (return_mem) {
        out_stack = trjitt_mk_lean_byte_array(st_buf, st_len);
        out_heap  = trjitt_mk_lean_byte_array(hp_buf, hp_len);
        out_input = trjitt_mk_lean_byte_array(in_buf, in_len);
    }

    trjitt_wx_unmap(mem, map_len);
    free(st_buf);
    free(hp_buf);
    free(in_buf);

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(12));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }
    /* Full results carry `halt_pc` as a 12th element (solana-sbpf's `registers[11]`). */
    if (return_mem) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.halt_pc));
    }

    if (!return_mem) {
        /* Build nested pair: (exit_code, (out_regs, (cu_bits, elapsed))) */
        lean_object *p3 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
        lean_ctor_set(p3, 1, lean_box_uint64(elapsed));

        lean_object *p2 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p2, 0, out_regs);
        lean_ctor_set(p2, 1, p3);

        lean_object *p1 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
        lean_ctor_set(p1, 1, p2);

        return lean_io_result_mk_ok(p1);
    }

    /* Build nested pair: (exit_code, (out_regs, (cu_bits, (elapsed, (out_stack, (out_heap, out_input)))))) */
    lean_object *pm2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm2, 0, out_heap);
    lean_ctor_set(pm2, 1, out_input);

    lean_object *pm1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm1, 0, out_stack);
    lean_ctor_set(pm1, 1, pm2);

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(elapsed));
    lean_ctor_set(p4, 1, pm1);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, out_regs);
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

/*
 * Backwards-compatible FFI entry:
 * `IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))` = `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, 7U, iters, 0);
}

/*
 * Masked multi-iteration native entry: resets only guest buffers selected by `dirty_mask`
 * (bit 0 = stack, bit 1 = heap, bit 2 = input) between iterations, avoiding wasted `memcpy`
 * resets on regions statically proven read-only.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_masked(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, dirty_mask, iters, 0);
}

/*
 * Full readback FFI entry: returns final writable guest memory buffers `(stack, heap, input)`
 * in addition to `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_full(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, 7U, iters, 1);
}

/*
 * SVM-enabled FFI entrypoints with explicit `.rodata` virtual base and built-in Solana syscall trampoline.
 * `dirty_mask` selects which guest buffers are reset between timed iterations (bit 0 = stack,
 * bit 1 = heap, bit 2 = input); callers that cannot prove a region read-only pass `7`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_svm(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, rodata_vaddr,
                            stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_exec_native_svm_full(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, rodata_vaddr,
                            stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, 7U, iters, 1);
}

/* ============================================================================
 * Zero-Alloc Persistent W^X Native Arena (`TrjittArena`)
 *
 * Allocates ONE upfront W^X code region (MAP_JIT on Apple Silicon; RX arena on
 * Linux) and ONE upfront contiguous guest memory slab (both LA48-verified once
 * at creation). Warm `execSlot` calls perform:
 *   - 0 mmap / munmap syscalls
 *   - 0 mprotect / pthread_jit_write_protect_np transitions
 *   - 0 I-cache flushes
 *   - 0 malloc / free heap allocations
 *
 * Slot discipline: `install_code` bump-allocates and NEVER wraps; a full arena returns an explicit
 * out-of-capacity error. Every successful install is recorded in a slot table `(offset, code_len)`
 * and returns an opaque handle `(generation << 32) | slot_index`. The table holds the slots of the
 * current generation only: `reset` empties it by setting its length to zero and moving to the next
 * generation, whatever its length was. `exec_slot` rejects handles that were never issued, belong
 * to an earlier generation, or whose `entry_off` lies outside that slot's own installed code bytes.
 * Generations start at 1, so the zero handle is never valid.
 *
 * Concurrency: one mutex per arena serializes install / reset / stats / exec, because execution
 * shares the guest slabs and (on Linux) installs re-`mprotect` code pages other slots live on.
 * ============================================================================ */

typedef struct {
    size_t   offset;
    size_t   code_len;
} TrjittArenaSlot;

typedef struct {
    pthread_mutex_t lock;
    uint8_t *code_base;
    size_t   code_cap;
    size_t   code_used;
    size_t   page_sz;
    uint8_t *mem_slab;
    size_t   mem_slab_len;
    uint8_t *stack_buf;
    size_t   stack_cap;
    uint8_t *heap_buf;
    size_t   heap_cap;
    uint8_t *input_buf;
    size_t   input_cap;
    TrjittArenaSlot *slots;
    uint32_t slot_count;
    uint32_t slot_cap;
    uint32_t generation;
    uint64_t install_count;
    uint64_t exec_count;
} TrjittArena;

static lean_external_class *g_trjitt_arena_class = NULL;
static pthread_once_t g_trjitt_arena_once = PTHREAD_ONCE_INIT;

static void trjitt_arena_finalizer(void *ptr) {
    TrjittArena *a = (TrjittArena *)ptr;
    if (!a) return;
    trjitt_wx_unmap(a->code_base, a->code_cap);
    trjitt_wx_unmap(a->mem_slab, a->mem_slab_len);
    free(a->slots);
    pthread_mutex_destroy(&a->lock);
    free(a);
}

static void trjitt_arena_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_trjitt_arena_class(void) {
    g_trjitt_arena_class = lean_register_external_class(
        trjitt_arena_finalizer, trjitt_arena_foreach);
}

static lean_external_class *get_trjitt_arena_class(void) {
    pthread_once(&g_trjitt_arena_once, init_trjitt_arena_class);
    return g_trjitt_arena_class;
}

LEAN_EXPORT lean_obj_res trjitt_arena_create(
    uint64_t code_cap_req,
    uint64_t stack_cap_req,
    uint64_t heap_cap_req,
    uint64_t input_cap_req
) {
    size_t page_sz = trjitt_wx_page_size();

    size_t code_req = (code_cap_req == 0) ? page_sz : (size_t)code_cap_req;
    size_t code_cap = 0;
    if (!trjitt_wx_round_up_checked(code_req, page_sz, &code_cap) || code_cap == 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: code capacity overflow")));
    }

    size_t st_cap = (size_t)stack_cap_req;
    size_t hp_cap = (size_t)heap_cap_req;
    size_t in_cap = (size_t)input_cap_req;
    size_t st_aligned = 0, hp_aligned = 0, in_aligned = 0;
    if (!trjitt_wx_round_up_checked(st_cap, 16U, &st_aligned) ||
        !trjitt_wx_round_up_checked(hp_cap, 16U, &hp_aligned) ||
        !trjitt_wx_round_up_checked(in_cap, 16U, &in_aligned)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest buffer capacity overflow")));
    }
    if (st_aligned > SIZE_MAX - hp_aligned ||
        st_aligned + hp_aligned > SIZE_MAX - in_aligned) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest slab size overflow")));
    }
    size_t raw_slab = st_aligned + hp_aligned + in_aligned;
    size_t slab_len = 0;
    if (!trjitt_wx_round_up_checked(raw_slab > 0 ? raw_slab : page_sz, page_sz, &slab_len)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest slab page-alignment overflow")));
    }

    void *code_mem = NULL;
    uint64_t bad_code = 0;
    int code_rc = trjitt_wx_alloc_arena(code_cap, &code_mem, &bad_code);
    if (code_rc == TRJITT_WX_ERR_LA48) {
        return mk_la48_error("arena-code", bad_code, code_cap);
    } else if (code_rc != TRJITT_WX_OK) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: W^X code arena mmap failed")));
    }

    void *slab_mem = mmap(NULL, slab_len, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (slab_mem == MAP_FAILED) {
        trjitt_wx_unmap(code_mem, code_cap);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest memory slab mmap failed")));
    }
    if (!trjitt_wx_ptr_below_la48(slab_mem, slab_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)slab_mem;
        trjitt_wx_unmap(code_mem, code_cap);
        trjitt_wx_unmap(slab_mem, slab_len);
        return mk_la48_error("arena-slab", bad, slab_len);
    }

    TrjittArena *a = (TrjittArena *)calloc(1, sizeof(TrjittArena));
    if (!a) {
        munmap(code_mem, code_cap);
        munmap(slab_mem, slab_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: arena struct allocation failed")));
    }
    if (pthread_mutex_init(&a->lock, NULL) != 0) {
        free(a);
        munmap(code_mem, code_cap);
        munmap(slab_mem, slab_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: arena mutex initialization failed")));
    }

    a->code_base     = (uint8_t *)code_mem;
    a->code_cap      = code_cap;
    a->code_used     = 0;
    a->page_sz       = page_sz;
    a->mem_slab      = (uint8_t *)slab_mem;
    a->mem_slab_len  = slab_len;
    a->stack_buf     = (uint8_t *)slab_mem;
    a->stack_cap     = st_cap;
    a->heap_buf      = (uint8_t *)slab_mem + st_aligned;
    a->heap_cap      = hp_cap;
    a->input_buf     = (uint8_t *)slab_mem + st_aligned + hp_aligned;
    a->input_cap     = in_cap;
    a->slots         = NULL;
    a->slot_count    = 0;
    a->slot_cap      = 0;
    a->generation    = 1;
    a->install_count = 0;
    a->exec_count    = 0;

    lean_object *ext = lean_alloc_external(get_trjitt_arena_class(), a);
    return lean_io_result_mk_ok(ext);
}

static lean_obj_res trjitt_arena_err(TrjittArena *a, const char *msg) {
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

LEAN_EXPORT lean_obj_res trjitt_arena_install_code(
    b_lean_obj_arg arena_obj,
    b_lean_obj_arg code_ba
) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    size_t code_len = lean_sarray_size(code_ba);
    pthread_mutex_lock(&a->lock);
    if (code_len == 0 || code_len > a->code_cap) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: empty code buffer or exceeds arena capacity");
    }

    size_t aligned_len = 0;
    if (!trjitt_wx_round_up_checked(code_len, 16U, &aligned_len) || aligned_len > a->code_cap) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: aligned code length exceeds arena capacity");
    }

    /* Bump-allocate a 16-byte-aligned slot. A full arena is an explicit error: never wrap and
     * silently overwrite code that live slot handles still denote. */
    if (aligned_len > a->code_cap - a->code_used) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "trjitt_arena_install_code: arena out of code capacity (need %zu B, %zu of %zu B used); "
                 "Arena.reset invalidates all slots and reclaims the arena",
                 aligned_len, a->code_used, a->code_cap);
        return trjitt_arena_err(a, msg);
    }
    if (a->slot_count == UINT32_MAX) {
        return trjitt_arena_err(a, "trjitt_arena_install_code: slot table index space exhausted");
    }
    if (a->slot_count == a->slot_cap) {
        uint32_t new_cap = (a->slot_cap == 0) ? 16U
                         : (a->slot_cap > UINT32_MAX / 2U ? UINT32_MAX : a->slot_cap * 2U);
        TrjittArenaSlot *grown =
            (TrjittArenaSlot *)realloc(a->slots, (size_t)new_cap * sizeof(TrjittArenaSlot));
        if (!grown) {
            return trjitt_arena_err(a, "trjitt_arena_install_code: slot table allocation failed");
        }
        a->slots = grown;
        a->slot_cap = new_cap;
    }
    size_t slot_off = a->code_used;
    uint8_t *dst = a->code_base + slot_off;

    if (trjitt_wx_arena_publish(dst, lean_sarray_cptr(code_ba), code_len, a->page_sz) != TRJITT_WX_OK) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: W^X arena slot publish failed");
    }

    uint32_t idx = a->slot_count;
    a->slots[idx].offset     = slot_off;
    a->slots[idx].code_len   = code_len;
    a->slot_count = idx + 1;
    a->code_used = slot_off + aligned_len;
    a->install_count += 1;
    uint64_t handle = ((uint64_t)a->generation << 32) | (uint64_t)idx;
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_ok(lean_box_uint64(handle));
}

LEAN_EXPORT lean_obj_res trjitt_arena_reset(b_lean_obj_arg arena_obj) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    if (a->generation == UINT32_MAX) {
        return trjitt_arena_err(a, "trjitt_arena_reset: slot generation space exhausted");
    }
    /* Every handle of this generation dies with it: no slot needs a mark of its own. */
    a->slot_count = 0;
    a->code_used = 0;
    a->generation += 1;
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res trjitt_arena_stats(b_lean_obj_arg arena_obj) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    uint64_t used = (uint64_t)a->code_used;
    uint64_t cap = (uint64_t)a->code_cap;
    uint64_t installs = a->install_count;
    uint64_t execs = a->exec_count;
    uint64_t slots = (uint64_t)a->slot_count;
    uint64_t gen = (uint64_t)a->generation;
    pthread_mutex_unlock(&a->lock);

    /* (used, (cap, (installs, (execs, (slots, generation))))) */
    lean_object *p5 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p5, 0, lean_box_uint64(slots));
    lean_ctor_set(p5, 1, lean_box_uint64(gen));

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(execs));
    lean_ctor_set(p4, 1, p5);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64(installs));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, lean_box_uint64(cap));
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint64(used));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

/* Caller holds `a->lock`; every return path below leaves it held. */
static lean_obj_res trjitt_arena_exec_under_lock(
    TrjittArena *a,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    uint32_t slot_gen = (uint32_t)(slot_handle >> 32);
    uint32_t slot_idx = (uint32_t)(slot_handle & 0xFFFFFFFFULL);
    if (slot_gen != a->generation || slot_idx >= a->slot_count) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: stale, reset, or never-installed arena slot handle")));
    }
    const TrjittArenaSlot *slot = &a->slots[slot_idx];
    if (entry_off >= (uint64_t)slot->code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: entryOff outside the slot's installed code bytes")));
    }
    uint64_t total_off = (uint64_t)slot->offset + entry_off;
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((total_off & 3ULL) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: unaligned AArch64 entry offset (must be 4-byte aligned)")));
    }
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    if (st_len > a->stack_cap || hp_len > a->heap_cap || in_len > a->input_cap) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: guest memory buffer exceeds persistent arena slab capacity")));
    }

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    if (!trjitt_wx_ptr_below_la48(&ctx, sizeof(ctx))) {
        return mk_la48_error("arena-ctx", (uint64_t)(uintptr_t)&ctx, sizeof(ctx));
    }
    if (!trjitt_wx_ptr_below_la48(ro_src, ro_len)) {
        return mk_la48_error("arena-rodata", (uint64_t)(uintptr_t)ro_src, ro_len);
    }

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    uint8_t *st_buf = st_len ? a->stack_buf : NULL;
    uint8_t *hp_buf = hp_len ? a->heap_buf  : NULL;
    uint8_t *in_buf = in_len ? a->input_buf : NULL;

    ctx.syscall_id = 0;
    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;
    ctx.stack_wptr = ctx.stack_ptr;
    ctx.stack_wlen = ctx.stack_len;
    ctx.heap_wptr  = ctx.heap_ptr;
    ctx.heap_wlen  = ctx.heap_len;
    ctx.input_wptr = ctx.input_ptr;
    ctx.input_wlen = ctx.input_len;
    ctx.rodata_vaddr = rodata_vaddr;
    ctx.syscall_trampoline = enable_syscalls ? trjitt_solana_builtin_trampoline : NULL;
    if (enable_syscalls) trjitt_host_enable_inline_mem(&ctx);

    trjitt_fn_t fn = (trjitt_fn_t)(a->code_base + total_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    const int reset_st = (st_len != 0) && ((dirty_mask & 1U) != 0);
    const int reset_hp = (hp_len != 0) && ((dirty_mask & 2U) != 0);
    const int reset_in = (in_len != 0) && ((dirty_mask & 4U) != 0);
    const int any_mem_reset = reset_st | reset_hp | reset_in;

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        if (any_mem_reset && it > 0) {
            if (reset_st) memcpy(st_buf, st_src, st_len);
            if (reset_hp) memcpy(hp_buf, hp_src, hp_len);
            if (reset_in) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        ctx.syscall_id = 0;
        ctx.halt_pc = UINT64_MAX;
        ctx.fault_vaddr = 0;
        ctx.fault_len = 0;
        ctx.fault_kind = TRJITT_FAULT_NONE;
        if (enable_syscalls) trjitt_reset_retdata();
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;
    a->exec_count += iters;

    lean_object *out_stack = NULL;
    lean_object *out_heap  = NULL;
    lean_object *out_input = NULL;
    if (return_mem) {
        out_stack = trjitt_mk_lean_byte_array(st_buf, st_len);
        out_heap  = trjitt_mk_lean_byte_array(hp_buf, hp_len);
        out_input = trjitt_mk_lean_byte_array(in_buf, in_len);
    }

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(12));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }
    /* Full results carry `halt_pc` as a 12th element (solana-sbpf's `registers[11]`). */
    if (return_mem) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.halt_pc));
    }

    if (!return_mem) {
        lean_object *p3 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
        lean_ctor_set(p3, 1, lean_box_uint64(elapsed));

        lean_object *p2 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p2, 0, out_regs);
        lean_ctor_set(p2, 1, p3);

        lean_object *p1 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
        lean_ctor_set(p1, 1, p2);

        return lean_io_result_mk_ok(p1);
    }

    lean_object *pm2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm2, 0, out_heap);
    lean_ctor_set(pm2, 1, out_input);

    lean_object *pm1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm1, 0, out_stack);
    lean_ctor_set(pm1, 1, pm2);

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(elapsed));
    lean_ctor_set(p4, 1, pm1);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, out_regs);
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

static lean_obj_res trjitt_arena_exec_core(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    lean_obj_res r = trjitt_arena_exec_under_lock(a, slot_handle, entry_off, init_regs, init_cu_bits,
                                              rodata_ba, rodata_vaddr, stack_ba, heap_ba, input_ba,
                                              enable_syscalls, dirty_mask, iters, return_mem);
    pthread_mutex_unlock(&a->lock);
    return r;
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, 7U, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_masked(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_full(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, 7U, iters, 1);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_svm(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, rodata_vaddr,
                                  stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_svm_full(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, rodata_vaddr,
                                  stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, 7U, iters, 1);
}

/*
 * Zero-allocation flat 112-byte unboxed `ByteArray` I/O slab execution path:
 * Layout (`14 × uint64_t` little-endian = 112 bytes):
 *   0x00..0x57 (bytes   0.. 87): `regs[0..10]` (IN: initial regs; OUT: final regs)
 *   0x58..0x5F (bytes  88.. 95): `cu_rem`      (OUT: signed `int64_t` remaining CU bits)
 *   0x60..0x67 (bytes  96..103): `exit_code`   (OUT: `uint32_t` exit code zero-extended to u64)
 *   0x68..0x6F (bytes 104..111): `halt_pc`     (OUT: halting sBPF PC)
 *
 * When `lean_is_exclusive(io_buf)` (`RC == 1`), C reads/writes `lean_sarray_cptr(io_buf)` directly
 * in-place, allocating ZERO `lean_box_uint64`s, ZERO `Array`s, and ZERO nested `Prod` ctors!
 */
#define TRJITT_RAW_EXEC_BUF_BYTES 112U

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_raw_buf(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    lean_obj_arg io_buf,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters
) {
    if (lean_sarray_size(io_buf) < TRJITT_RAW_EXEC_BUF_BYTES) {
        lean_dec_ref(io_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot_raw_buf: io_buf must be at least 112 bytes")));
    }

    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);

    uint32_t slot_gen = (uint32_t)(slot_handle >> 32);
    uint32_t slot_idx = (uint32_t)(slot_handle & 0xFFFFFFFFULL);
    if (slot_gen != a->generation || slot_idx >= a->slot_count) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot_raw_buf: stale, reset, or never-installed arena slot handle")));
    }
    const TrjittArenaSlot *slot = &a->slots[slot_idx];
    if (entry_off >= (uint64_t)slot->code_len) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot_raw_buf: entryOff outside the slot's installed code bytes")));
    }
    uint64_t total_off = (uint64_t)slot->offset + entry_off;
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((total_off & 3ULL) != 0ULL) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot_raw_buf: unaligned AArch64 entry offset")));
    }
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);
    if (st_len > a->stack_cap || hp_len > a->heap_cap || in_len > a->input_cap) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot_raw_buf: guest buffer exceeds persistent arena slab capacity")));
    }

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    if (!trjitt_wx_ptr_below_la48(&ctx, sizeof(ctx))) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return mk_la48_error("arena-raw-ctx", (uint64_t)(uintptr_t)&ctx, sizeof(ctx));
    }
    if (!trjitt_wx_ptr_below_la48(ro_src, ro_len)) {
        pthread_mutex_unlock(&a->lock);
        lean_dec_ref(io_buf);
        return mk_la48_error("arena-raw-rodata", (uint64_t)(uintptr_t)ro_src, ro_len);
    }

    const uint8_t *in_slab = lean_sarray_cptr(io_buf);
    uint64_t seed_regs[11];
    for (size_t i = 0; i < 11; i++) {
        seed_regs[i] = trjitt_read_u64_le(in_slab + i * 8U);
    }

    uint8_t *st_buf = st_len ? a->stack_buf : NULL;
    uint8_t *hp_buf = hp_len ? a->heap_buf  : NULL;
    uint8_t *in_buf = in_len ? a->input_buf : NULL;

    ctx.syscall_id = 0;
    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;
    ctx.stack_wptr = ctx.stack_ptr;
    ctx.stack_wlen = ctx.stack_len;
    ctx.heap_wptr  = ctx.heap_ptr;
    ctx.heap_wlen  = ctx.heap_len;
    ctx.input_wptr = ctx.input_ptr;
    ctx.input_wlen = ctx.input_len;
    ctx.rodata_vaddr = rodata_vaddr;
    ctx.syscall_trampoline = enable_syscalls ? trjitt_solana_builtin_trampoline : NULL;
    if (enable_syscalls) trjitt_host_enable_inline_mem(&ctx);

    trjitt_fn_t fn = (trjitt_fn_t)(a->code_base + total_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    const int reset_st = (st_len != 0) && ((dirty_mask & 1U) != 0);
    const int reset_hp = (hp_len != 0) && ((dirty_mask & 2U) != 0);
    const int reset_in = (in_len != 0) && ((dirty_mask & 4U) != 0);
    const int any_mem_reset = reset_st | reset_hp | reset_in;

    for (uint64_t it = 0; it < iters; it++) {
        if (any_mem_reset && it > 0) {
            if (reset_st) memcpy(st_buf, st_src, st_len);
            if (reset_hp) memcpy(hp_buf, hp_src, hp_len);
            if (reset_in) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        ctx.syscall_id = 0;
        ctx.halt_pc = UINT64_MAX;
        ctx.fault_vaddr = 0;
        ctx.fault_len = 0;
        ctx.fault_kind = TRJITT_FAULT_NONE;
        if (enable_syscalls) trjitt_reset_retdata();
        fn(&ctx);
    }
    a->exec_count += iters;
    pthread_mutex_unlock(&a->lock);

    lean_object *out_buf = io_buf;
    if (!lean_is_exclusive(out_buf)) {
        size_t sz = lean_sarray_size(io_buf);
        out_buf = lean_alloc_sarray(1, sz, sz);
        memcpy(lean_sarray_cptr(out_buf), lean_sarray_cptr(io_buf), sz);
        lean_dec_ref(io_buf);
    }
    uint8_t *dst = lean_sarray_cptr(out_buf);
    for (size_t i = 0; i < 11; i++) {
        trjitt_write_u64_le(dst + i * 8U, ctx.regs[i]);
    }
    trjitt_write_u64_le(dst + 88U,  (uint64_t)ctx.cu);
    trjitt_write_u64_le(dst + 96U,  (uint64_t)ctx.exit_code);
    trjitt_write_u64_le(dst + 104U, ctx.halt_pc);
    return lean_io_result_mk_ok(out_buf);
}


/* Match lean_mk_empty_byte_array for unrepresentable capacities. The scalar
 * bound (SIZE_MAX >> 1) leaves room for the header, and lean_alloc_sarray
 * checks both the product and sum before requesting memory. */
LEAN_EXPORT lean_obj_res trjitt_zero_byte_array(b_lean_obj_arg n_obj) {
    if (!lean_is_scalar(n_obj)) {
        lean_internal_panic_out_of_memory();
    }
    size_t n = lean_unbox(n_obj);
    lean_object *res = lean_alloc_sarray(1, n, n);
    if (n > 0) {
        memset(lean_sarray_cptr(res), 0, n);
    }
    return res;
}

/*
 * Fast in-place (when RC == 1) `memset` backing `Trjitt.SvmSyscalls.fillBytes`.
 * Semantics match `fillBytesSpec`: fills `[off, min(off + len, dst.size))` with `val`,
 * strictly preserving `dst.size`.
 */
LEAN_EXPORT lean_obj_res trjitt_fill_bytes(
    lean_obj_arg dst,
    b_lean_obj_arg off_obj,
    b_lean_obj_arg len_obj,
    uint8_t val
) {
    size_t sz = lean_sarray_size(dst);
    if (!lean_is_scalar(off_obj)) {
        return dst;
    }
    size_t off = lean_unbox(off_obj);
    size_t len = lean_is_scalar(len_obj) ? lean_unbox(len_obj) : SIZE_MAX; /* 2^63 and more: to the end */
    if (len == 0 || off >= sz) {
        return dst;
    }
    size_t avail = sz - off;
    if (len > avail) len = avail;

    lean_object *out = dst;
    if (!lean_is_exclusive(out)) {
        out = lean_alloc_sarray(1, sz, sz);
        memcpy(lean_sarray_cptr(out), lean_sarray_cptr(dst), sz);
        lean_dec_ref(dst);
    }
    memset(lean_sarray_cptr(out) + off, (int)val, len);
    return out;
}

/*
 * 1-instruction little-endian unboxed ByteArray slab readers/writers
 * backing `Trjitt.FastByteSlab` (`baReadU{16,32,64}LE` / `baWriteU{16,32,64}LE`).
 *
 * - Readers return `0` when `!lean_is_scalar(off_obj)` or `off + width > size`,
 *   otherwise perform a single unaligned LE load via `memcpy` (1 `MOVZX`/`MOV`/`LDR`).
 * - Writers return `ba` unchanged when OOB, otherwise call `lean_sarray_ensure_exclusive(ba)`
 *   ONCE and execute a single LE store via `memcpy`.
 */

/* Detect native order without comparing optional preprocessor macros
 * (two undefined macros both evaluate to zero). Compilers fold the probe.
 * Byte access via unsigned char permits aliasing and needs no alignment. */
static inline int trjitt_slab_big_endian(void) {
    const uint16_t one = 1;
    return *(const unsigned char *)&one == 0;
}

/* CodeBuf.appendFixup. A shared or full slab uses Lean's normal copy and
 * growth path. The common exclusive case writes one complete record. */
LEAN_EXPORT lean_obj_res trjitt_ba_push_fixup(
    lean_obj_arg ba, uint32_t pos, uint32_t target, uint8_t kind
) {
    size_t n = lean_sarray_size(ba);
    if (lean_is_exclusive(ba) && lean_sarray_capacity(ba) - n >= 9U) {
        uint8_t *dst = lean_sarray_cptr(ba) + n;
        if (trjitt_slab_big_endian()) {
            pos = __builtin_bswap32(pos);
            target = __builtin_bswap32(target);
        }
        memcpy(dst, &pos, 4);
        memcpy(dst + 4, &target, 4);
        dst[8] = kind;
        lean_sarray_set_size(ba, n + 9U);
        return ba;
    }
    for (unsigned i = 0; i < 32; i += 8) ba = lean_byte_array_push(ba, (uint8_t)(pos >> i));
    for (unsigned i = 0; i < 32; i += 8) ba = lean_byte_array_push(ba, (uint8_t)(target >> i));
    return lean_byte_array_push(ba, kind);
}

/* The shared or growing case uses Lean's own copy and growth policy. */
static inline lean_obj_res trjitt_append_bytes(lean_obj_arg ba, const uint8_t *src, size_t len) {
    size_t n = lean_sarray_size(ba);
    if (lean_is_exclusive(ba) && lean_sarray_capacity(ba) - n >= len) {
        memcpy(lean_sarray_cptr(ba) + n, src, len);
        lean_sarray_set_size(ba, n + len);
        return ba;
    }
    for (size_t i = 0; i < len; ++i) ba = lean_byte_array_push(ba, src[i]);
    return ba;
}

LEAN_EXPORT lean_obj_res trjitt_ba_push_pair(lean_obj_arg ba, uint8_t a, uint8_t b) {
    const uint8_t bytes[] = {a, b};
    return trjitt_append_bytes(ba, bytes, sizeof bytes);
}

LEAN_EXPORT lean_obj_res trjitt_ba_push_triple(lean_obj_arg ba, uint8_t a, uint8_t b, uint8_t c) {
    const uint8_t bytes[] = {a, b, c};
    return trjitt_append_bytes(ba, bytes, sizeof bytes);
}

LEAN_EXPORT lean_obj_res trjitt_ba_push_u32_le(lean_obj_arg ba, uint32_t v) {
    if (trjitt_slab_big_endian()) v = __builtin_bswap32(v);
    return trjitt_append_bytes(ba, (const uint8_t *)&v, sizeof v);
}

LEAN_EXPORT lean_obj_res trjitt_ba_push_u64_le(lean_obj_arg ba, uint64_t v) {
    if (trjitt_slab_big_endian()) v = __builtin_bswap64(v);
    return trjitt_append_bytes(ba, (const uint8_t *)&v, sizeof v);
}

/* X64CodeBuf.pushPacked: the low n bytes of w, lowest first. Past the eighth byte the reference shifts in zeros. */
LEAN_EXPORT lean_obj_res trjitt_ba_push_packed(lean_obj_arg ba, uint64_t w, uint8_t n) {
    size_t size = lean_sarray_size(ba);
    if (n <= 8U && lean_is_exclusive(ba) && lean_sarray_capacity(ba) - size >= 8U) {
        if (trjitt_slab_big_endian()) w = __builtin_bswap64(w);
        memcpy(lean_sarray_cptr(ba) + size, &w, 8);
        lean_sarray_set_size(ba, size + n);
        return ba;
    }
    for (unsigned i = 0; i < n; ++i, w >>= 8) ba = lean_byte_array_push(ba, (uint8_t)w);
    return ba;
}

/* The same function under the name that trjitt_inline.h compiles in place (X64Word.pushHere). */
LEAN_EXPORT lean_obj_res trjitt_ba_push_packed_here(lean_obj_arg ba, uint64_t w, uint8_t n) {
    return trjitt_ba_push_packed(ba, w, n);
}

LEAN_EXPORT uint16_t trjitt_ba_read_u16_le(b_lean_obj_arg ba, b_lean_obj_arg off_obj) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return 0U;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 2U)) return 0U;
    uint16_t v = 0;
    memcpy(&v, lean_sarray_cptr(ba) + off, 2U);
    if (trjitt_slab_big_endian()) v = __builtin_bswap16(v);
    return v;
}

LEAN_EXPORT uint32_t trjitt_ba_read_u32_le(b_lean_obj_arg ba, b_lean_obj_arg off_obj) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return 0U;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 4U)) return 0U;
    uint32_t v = 0;
    memcpy(&v, lean_sarray_cptr(ba) + off, 4U);
    if (trjitt_slab_big_endian()) v = __builtin_bswap32(v);
    return v;
}

LEAN_EXPORT uint64_t trjitt_ba_read_u64_le(b_lean_obj_arg ba, b_lean_obj_arg off_obj) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return 0ULL;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 8U)) return 0ULL;
    uint64_t v = 0;
    memcpy(&v, lean_sarray_cptr(ba) + off, 8U);
    if (trjitt_slab_big_endian()) v = __builtin_bswap64(v);
    return v;
}

LEAN_EXPORT lean_obj_res trjitt_ba_write_u16_le(lean_obj_arg ba, b_lean_obj_arg off_obj, uint16_t v) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return ba;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 2U)) return ba;
    lean_object *out = lean_sarray_ensure_exclusive(ba);
    if (trjitt_slab_big_endian()) v = __builtin_bswap16(v);
    memcpy(lean_sarray_cptr(out) + off, &v, 2U);
    return out;
}

LEAN_EXPORT lean_obj_res trjitt_ba_write_u32_le(lean_obj_arg ba, b_lean_obj_arg off_obj, uint32_t v) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return ba;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 4U)) return ba;
    lean_object *out = lean_sarray_ensure_exclusive(ba);
    if (trjitt_slab_big_endian()) v = __builtin_bswap32(v);
    memcpy(lean_sarray_cptr(out) + off, &v, 4U);
    return out;
}

LEAN_EXPORT lean_obj_res trjitt_ba_write_u64_le(lean_obj_arg ba, b_lean_obj_arg off_obj, uint64_t v) {
    if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return ba;
    size_t off = lean_unbox(off_obj);
    size_t sz  = lean_sarray_size(ba);
    if (LEAN_UNLIKELY(off > sz || sz - off < 8U)) return ba;
    lean_object *out = lean_sarray_ensure_exclusive(ba);
    if (trjitt_slab_big_endian()) v = __builtin_bswap64(v);
    memcpy(lean_sarray_cptr(out) + off, &v, 8U);
    return out;
}

/* Trjitt/ByteBounds.lean: the caller has proved that the word lies inside the array. */
LEAN_EXPORT uint32_t trjitt_ba_get_u32_le(b_lean_obj_arg ba, size_t off) {
    assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= 4U);
    uint32_t v = 0;
    memcpy(&v, lean_sarray_cptr(ba) + off, 4U);
    if (trjitt_slab_big_endian()) v = __builtin_bswap32(v);
    return v;
}

LEAN_EXPORT lean_obj_res trjitt_ba_set_u32_le(lean_obj_arg ba, size_t off, uint32_t v) {
    assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= 4U);
    lean_object *out = lean_sarray_ensure_exclusive(ba);
    if (trjitt_slab_big_endian()) v = __builtin_bswap32(v);
    memcpy(lean_sarray_cptr(out) + off, &v, 4U);
    return out;
}

LEAN_EXPORT uint64_t trjitt_ba_get_u64_le(b_lean_obj_arg ba, size_t off) {
    assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= 8U);
    uint64_t v = 0;
    memcpy(&v, lean_sarray_cptr(ba) + off, 8U);
    if (trjitt_slab_big_endian()) v = __builtin_bswap64(v);
    return v;
}

LEAN_EXPORT lean_obj_res trjitt_ba_set_u64_le(lean_obj_arg ba, size_t off, uint64_t v) {
    assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= 8U);
    lean_object *out = lean_sarray_ensure_exclusive(ba);
    if (trjitt_slab_big_endian()) v = __builtin_bswap64(v);
    memcpy(lean_sarray_cptr(out) + off, &v, 8U);
    return out;
}

/* ============================================================================
 * Executable Formal Semantics Host Bridge (`Trjitt.ExecSemHost`)
 *
 * Bridges live `TrjittNativeCtx *` buffers and host `syscall_trampoline`
 * callbacks into unmodified `Trjitt.Sbpf.runFuel` (`SBPF_JIT_BACKEND=trjitt-sem`).
 * ============================================================================ */

static lean_obj_res trjitt_sem_copy_region_ba(const uint8_t *ptr, uint64_t len) {
    if (len == 0ULL || ptr == NULL) {
        return lean_alloc_sarray(1, 0, 0);
    }
    return trjitt_mk_lean_byte_array(ptr, (size_t)len);
}

static lean_obj_res trjitt_sem_snapshot_ctx(const TrjittNativeCtx *ctx, uint8_t lower_rodata) {
    uint64_t ext_count = (ctx->ext_regions_ptr != NULL) ? ctx->ext_regions_count : 0ULL;
    int any_cow = 0;

    lean_object *ext_meta = lean_mk_empty_array_with_capacity(lean_box((size_t)(ext_count * 2ULL)));
    lean_object *ext_data = lean_mk_empty_array_with_capacity(lean_box((size_t)ext_count));
    for (uint64_t i = 0ULL; i < ext_count; i++) {
        const TrjittExtRegion *r = &ctx->ext_regions_ptr[i];
        if ((r->flags & (TRJITT_EXT_REGION_COW | TRJITT_EXT_REGION_GROWABLE |
                         TRJITT_EXT_REGION_LAZY_READ)) != 0U) {
            any_cow = 1;
        }
        ext_meta = lean_array_push(ext_meta, lean_box_uint64(r->vm_addr));
        ext_meta = lean_array_push(ext_meta, lean_box_uint64((uint64_t)r->flags));
        ext_data = lean_array_push(ext_data, trjitt_sem_copy_region_ba(r->host_ptr, r->len));
    }

    uint64_t flags_mask = 0ULL;
    if (ctx->stack_wlen > 0ULL && ctx->stack_wptr != NULL) flags_mask |= 1ULL;
    if (ctx->heap_wlen  > 0ULL && ctx->heap_wptr  != NULL) flags_mask |= 2ULL;
    if (ctx->input_wlen > 0ULL && ctx->input_wptr != NULL) flags_mask |= 4ULL;
    if (ctx->syscall_trampoline != NULL)                   flags_mask |= 8ULL;
    if (any_cow)                                           flags_mask |= 16ULL;

    uint64_t ro_vaddr = lower_rodata ? 0ULL : ctx->rodata_vaddr;
    uint64_t fault_packed = (uint64_t)ctx->fault_len |
                            (((uint64_t)(ctx->fault_kind & 0xFFU)) << 32);

    lean_object *meta_u64 = lean_mk_empty_array_with_capacity(lean_box(17));
    for (size_t i = 0; i < 11U; i++) {
        meta_u64 = lean_array_push(meta_u64, lean_box_uint64(ctx->regs[i]));
    }
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64((uint64_t)ctx->cu));
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64(ro_vaddr));
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64(flags_mask));
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64((uint64_t)ctx->exit_code));
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64(ctx->fault_vaddr));
    meta_u64 = lean_array_push(meta_u64, lean_box_uint64(fault_packed));

    lean_object *rodata_ba = trjitt_sem_copy_region_ba(ctx->rodata_ptr, ctx->rodata_len);
    lean_object *stack_ba  = trjitt_sem_copy_region_ba(ctx->stack_ptr,  ctx->stack_len);
    lean_object *heap_ba   = trjitt_sem_copy_region_ba(ctx->heap_ptr,   ctx->heap_len);
    lean_object *input_ba  = trjitt_sem_copy_region_ba(ctx->input_ptr,  ctx->input_len);

    lean_object *p_ext = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p_ext, 0, ext_meta);
    lean_ctor_set(p_ext, 1, ext_data);

    lean_object *p_in = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p_in, 0, input_ba);
    lean_ctor_set(p_in, 1, p_ext);

    lean_object *p_hp = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p_hp, 0, heap_ba);
    lean_ctor_set(p_hp, 1, p_in);

    lean_object *p_st = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p_st, 0, stack_ba);
    lean_ctor_set(p_st, 1, p_hp);

    lean_object *p_ro = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p_ro, 0, rodata_ba);
    lean_ctor_set(p_ro, 1, p_st);

    lean_object *snap = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(snap, 0, meta_u64);
    lean_ctor_set(snap, 1, p_ro);
    return snap;
}

static void trjitt_sem_flush_writable_mem(
    TrjittNativeCtx *ctx,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    b_lean_obj_arg ext_data
) {
    if (ctx->stack_wlen > 0ULL && ctx->stack_wptr != NULL) {
        size_t n = lean_sarray_size(stack_ba);
        if ((uint64_t)n > ctx->stack_wlen) n = (size_t)ctx->stack_wlen;
        if (n > 0U) memcpy(ctx->stack_wptr, lean_sarray_cptr(stack_ba), n);
    }
    if (ctx->heap_wlen > 0ULL && ctx->heap_wptr != NULL) {
        size_t n = lean_sarray_size(heap_ba);
        if ((uint64_t)n > ctx->heap_wlen) n = (size_t)ctx->heap_wlen;
        if (n > 0U) memcpy(ctx->heap_wptr, lean_sarray_cptr(heap_ba), n);
    }
    if (ctx->input_wlen > 0ULL && ctx->input_wptr != NULL) {
        size_t n = lean_sarray_size(input_ba);
        if ((uint64_t)n > ctx->input_wlen) n = (size_t)ctx->input_wlen;
        if (n > 0U) memcpy(ctx->input_wptr, lean_sarray_cptr(input_ba), n);
    }
    if (ctx->ext_regions_ptr != NULL && ctx->ext_regions_count > 0ULL) {
        size_t n_ext = lean_array_size(ext_data);
        uint64_t limit = ((uint64_t)n_ext < ctx->ext_regions_count)
                             ? (uint64_t)n_ext : ctx->ext_regions_count;
        for (uint64_t i = 0ULL; i < limit; i++) {
            const TrjittExtRegion *r = &ctx->ext_regions_ptr[i];
            if ((r->flags & TRJITT_EXT_REGION_WRITABLE) != 0U &&
                r->len > 0ULL && r->host_ptr != NULL) {
                lean_object *ba = lean_array_get_core(ext_data, (size_t)i);
                size_t n = lean_sarray_size(ba);
                if ((uint64_t)n > r->len) n = (size_t)r->len;
                if (n > 0U) memcpy(r->host_ptr, lean_sarray_cptr(ba), n);
            }
        }
    }
}

LEAN_EXPORT lean_obj_res trjitt_sem_load_ctx(uint64_t ctx_ptr, uint8_t lower_rodata) {
    if (ctx_ptr == 0ULL) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_sem_load_ctx: null TrjittNativeCtx pointer")));
    }
    const TrjittNativeCtx *ctx = (const TrjittNativeCtx *)(uintptr_t)ctx_ptr;
    return lean_io_result_mk_ok(trjitt_sem_snapshot_ctx(ctx, lower_rodata));
}

LEAN_EXPORT lean_obj_res trjitt_sem_store_ctx(
    uint64_t ctx_ptr,
    b_lean_obj_arg regs,
    uint64_t cu_bits,
    uint32_t exit_code,
    uint64_t halt_pc,
    uint64_t fault_vaddr,
    uint32_t fault_len,
    uint8_t fault_kind,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    b_lean_obj_arg ext_data
) {
    if (ctx_ptr == 0ULL) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_sem_store_ctx: null TrjittNativeCtx pointer")));
    }
    TrjittNativeCtx *ctx = (TrjittNativeCtx *)(uintptr_t)ctx_ptr;
    size_t n_regs = lean_array_size(regs);
    for (size_t i = 0; i < 11U && i < n_regs; i++) {
        ctx->regs[i] = lean_unbox_uint64(lean_array_get_core(regs, i));
    }
    ctx->cu          = (int64_t)cu_bits;
    ctx->exit_code   = exit_code;
    ctx->halt_pc     = halt_pc;
    ctx->fault_vaddr = fault_vaddr;
    ctx->fault_len   = fault_len;
    ctx->fault_kind  = (uint32_t)fault_kind;
    trjitt_sem_flush_writable_mem(ctx, stack_ba, heap_ba, input_ba, ext_data);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res trjitt_sem_host_syscall(
    uint64_t ctx_ptr,
    uint32_t syscall_id,
    uint8_t lower_rodata,
    b_lean_obj_arg regs,
    uint64_t cu_bits,
    uint64_t fault_vaddr,
    uint32_t fault_len,
    uint8_t fault_kind,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    b_lean_obj_arg ext_data
) {
    if (ctx_ptr == 0ULL) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_sem_host_syscall: null TrjittNativeCtx pointer")));
    }
    TrjittNativeCtx *ctx = (TrjittNativeCtx *)(uintptr_t)ctx_ptr;
    size_t n_regs = lean_array_size(regs);
    for (size_t i = 0; i < 11U && i < n_regs; i++) {
        ctx->regs[i] = lean_unbox_uint64(lean_array_get_core(regs, i));
    }
    ctx->cu          = (int64_t)cu_bits;
    ctx->syscall_id  = syscall_id;
    ctx->exit_code   = 0U;
    ctx->fault_vaddr = fault_vaddr;
    ctx->fault_len   = fault_len;
    ctx->fault_kind  = (uint32_t)fault_kind;
    trjitt_sem_flush_writable_mem(ctx, stack_ba, heap_ba, input_ba, ext_data);

    int64_t cb_rc;
    if (ctx->syscall_trampoline == NULL) {
        ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        cb_rc = (int64_t)TRJITT_HOST_EXIT_SYSCALL_ABORT;
    } else {
        cb_rc = ctx->syscall_trampoline(ctx);
    }

    lean_object *snap = trjitt_sem_snapshot_ctx(ctx, lower_rodata);
    lean_object *out  = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(out, 0, lean_box_uint64((uint64_t)cb_rc));
    lean_ctor_set(out, 1, snap);
    return lean_io_result_mk_ok(out);
}
