/*
 * sim/trjitt_sim_engine.c
 * Provider simulation engine (see `include/trjitt_sim_engine.h`): immutable slot snapshot,
 * per-thread epoch-tagged overlay of 64-byte lines, staged or copy-on-write mapped account
 * input, ordered bundle simulation, RPC observables, and the batched quote router.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "../include/trjitt_sim_engine.h"
#include "trjitt_sim_crypto.h"

#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#if defined(__linux__)
#include <sys/random.h>
#endif

#if defined(_WIN32)
#define TRJITT_SIM_API __declspec(dllexport)
#else
#define TRJITT_SIM_API __attribute__((visibility("default")))
#endif

/* ============================================================================
 * 1. Canonical Solana Builtin IDs, Murmur3-32 Syscall Hashes & LA48 Allocator
 * ============================================================================ */

static const uint8_t SIM_SYSTEM_PROGRAM_ID[32] = { 0 };

/* ComputeBudget111111111111111111111111111111 */
static const uint8_t SIM_COMPUTE_BUDGET_ID[32] = {
    0x03,0x06,0x46,0x6f,0xe5,0x21,0x17,0x32,0xff,0xec,0xad,0xba,0x72,0xc3,0x9b,0xe7,
    0xbc,0x8c,0xe5,0xbb,0xc5,0xf7,0x12,0x6b,0x2c,0x43,0x9b,0x3a,0x40,0x00,0x00,0x00
};

/* SysvarC1ock11111111111111111111111111111111 */
static const uint8_t SIM_SYSVAR_CLOCK_ID[32] = {
    0x06,0xa7,0xd5,0x17,0x18,0xc7,0x74,0xc9,0x28,0x56,0x63,0x98,0x69,0x1d,0x5e,0xb6,
    0x8b,0x5e,0xb8,0xa3,0x9b,0x4b,0x6d,0x5c,0x73,0x55,0x5b,0x21,0x00,0x00,0x00,0x00
};
/* SysvarRent111111111111111111111111111111111 */
static const uint8_t SIM_SYSVAR_LAST_RESTART_SLOT_ID[32] = { /* SysvarLastRestartS1ot1111111111111111111111 */
    0x06, 0xa7, 0xd5, 0x17, 0x19, 0x06, 0xdd, 0xe1, 0xcd, 0x3f, 0x94, 0x7d, 0xca, 0xb4, 0xc8, 0xf4,
    0xf4, 0xf5, 0x1b, 0xad, 0x0f, 0x98, 0x13, 0xb8, 0x00, 0xd2, 0x89, 0x47, 0x1f, 0xc0, 0x00, 0x00
};
static const uint8_t SIM_SYSVAR_RECENT_BLOCKHASHES_ID[32] = { /* SysvarRecentB1ockHashes11111111111111111111 */
    0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x56, 0x8e, 0xe0, 0x8a, 0x84, 0x5f, 0x73, 0xd2, 0x97, 0x88,
    0xcf, 0x03, 0x5c, 0x31, 0x45, 0xb2, 0x1a, 0xb3, 0x44, 0xd8, 0x06, 0x2e, 0xa9, 0x40, 0x00, 0x00
};
static const uint8_t SIM_SYSVAR_RENT_ID[32] = {
    0x06,0xa7,0xd5,0x17,0x19,0x2c,0x5c,0x51,0x21,0x8c,0xc9,0x4c,0x3d,0x4a,0xf1,0x7f,
    0x58,0xda,0xee,0x08,0x9b,0xa1,0xfd,0x44,0xe3,0xdb,0xd9,0x8a,0x00,0x00,0x00,0x00
};
/* SysvarEpochSchedu1e111111111111111111111111 */
static const uint8_t SIM_SYSVAR_EPOCH_SCHED_ID[32] = {
    0x06,0xa7,0xd5,0x17,0x18,0xdc,0x3f,0xee,0x02,0xd3,0xe4,0x7f,0x01,0x00,0xf8,0xb0,
    0x54,0xf7,0x94,0x2e,0x60,0x59,0x1e,0x3f,0x50,0x87,0x19,0xa8,0x05,0x00,0x00,0x00
};

/* `sol_get_sysvar` reads these three from Agave's cache, and no snapshot has them. */
static const uint8_t SIM_SYSVARS_WITHOUT_SOURCE[3][32] = {
    { /* SysvarEpochRewards1111111111111111111111111 */
    0x06,0xa7,0xd5,0x17,0x18,0xdc,0x3f,0xee,0x02,0xa5,0x58,0xbf,0x83,0xce,0x66,0xe1,
    0x44,0x42,0x2a,0x1c,0x34,0x95,0x0b,0x27,0xc1,0x86,0x9b,0x5a,0x9c,0x00,0x00,0x00 },
    { /* SysvarS1otHashes111111111111111111111111111 */
    0x06,0xa7,0xd5,0x17,0x19,0x2f,0x0a,0xaf,0xc6,0xf2,0x65,0xe3,0xfb,0x77,0xcc,0x7a,
    0xda,0x82,0xc5,0x29,0xd0,0xbe,0x3b,0x13,0x6e,0x2d,0x00,0x55,0x20,0x00,0x00,0x00 },
    { /* SysvarStakeHistory1111111111111111111111111 */
    0x06,0xa7,0xd5,0x17,0x19,0x35,0x84,0xd0,0xfe,0xed,0x9b,0xb3,0x43,0x1d,0x13,0x20,
    0x6b,0xe5,0x44,0x28,0x1b,0x57,0xb8,0x56,0x6c,0xc5,0x37,0x5f,0xf4,0x00,0x00,0x00 },
};

/* Canonical Murmur3-32 Solana syscall hashes */
#define SIM_SYS_ABORT                 0xb6fc1a11U
#define SIM_SYS_PANIC                 0x686093bbU
#define SIM_SYS_LOG                   0x207559bdU
#define SIM_SYS_LOG_64                0x5c2a3178U
#define SIM_SYS_LOG_PUBKEY            0x7ef088caU
#define SIM_SYS_LOG_CU                0x52ba5096U
#define SIM_SYS_LOG_DATA              0x7317b434U
#define SIM_SYS_MEMCPY                0x717cc4a3U
#define SIM_SYS_MEMMOVE               0x434371f8U
#define SIM_SYS_MEMSET                0x3770fb22U
#define SIM_SYS_MEMCMP                0x5fdcde31U
#define SIM_SYS_ALLOC_FREE            0x83f00e8fU
#define SIM_SYS_SHA256                0x11f49d86U
#define SIM_SYS_KECCAK256             0xd7793abbU
#define SIM_SYS_BLAKE3                0x174c5122U
#define SIM_SYS_CREATE_PDA            0x9377323cU
#define SIM_SYS_TRY_FIND_PDA          0x48504a38U
#define SIM_SYS_GET_CLOCK             0xd56b5fe9U
#define SIM_SYS_GET_RENT              0xbf7188f6U
#define SIM_SYS_GET_EPOCH_SCHEDULE    0x0729f1aaU
#define SIM_SYS_GET_SYSVAR            0x13c1b505U
#define SIM_SYS_SET_RETURN_DATA       0xa226d3ebU
#define SIM_SYS_GET_RETURN_DATA       0x5d2245e4U
#define SIM_SYS_GET_STACK_HEIGHT      0x85532d94U
#define SIM_SYS_GET_LAST_RESTART_SLOT 0x188a0031U
#define SIM_SYS_SHA512                0x9229cdccU
#define SIM_SYS_CURVE_MSM             0x60a40880U
#define SIM_SYS_CURVE_VALIDATE        0xaa2607caU
#define SIM_SYS_INVOKE_SIGNED_C       0xa22b9c85U
#define SIM_SYS_INVOKE_SIGNED_RUST    0xd7449092U

static inline void sim_wr32_le(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void sim_wr64_le(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static inline uint64_t sim_monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t sim_mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t sim_hash_pubkey(const uint8_t pk[32]) {
    uint64_t w0 = sim_rd64_le(pk + 0);
    uint64_t w1 = sim_rd64_le(pk + 8);
    uint64_t w2 = sim_rd64_le(pk + 16);
    uint64_t w3 = sim_rd64_le(pk + 24);
    return sim_mix64(w0 ^ (w1 * 0x9e3779b97f4a7c15ULL) ^
                     (w2 * 0xc2b2ae3d27d4eb4fULL) ^ (w3 * 0x165667b19e3779f9ULL));
}

/* Zeros behind the end of every mapped account: its growth window, and all of an account a
 * transaction created. One span covers the largest account, so such an account is one region.
 * Only ever mapped copy-on-write. It is mapped read-only, so a store that misses the copy
 * faults instead of changing every account's zeros, and when the library is loaded: a host may let
 * no such call through later (a worker is made to record a path, in a process with a filter). */
#define SIM_ZERO_BYTES ((size_t)TRJITT_SIM_MAX_ACCOUNT_BYTES + TRJITT_SIM_MAX_DATA_GROWTH + 64U)
static uint8_t *g_sim_zero_page;

static int sim_zero_page_ready(void) {
    if (__atomic_load_n(&g_sim_zero_page, __ATOMIC_ACQUIRE)) return 1;
    void *m = mmap(NULL, SIM_ZERO_BYTES, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) return 0;
    uint8_t *first = NULL;
    if (!__atomic_compare_exchange_n(&g_sim_zero_page, &first, (uint8_t *)m, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
        munmap(m, SIM_ZERO_BYTES);
    return 1;
}
__attribute__((constructor)) static void sim_zero_page_load(void) { (void)sim_zero_page_ready(); }

/* Accounts up to this many data bytes are staged: copied into the frame's contiguous input
 * image, which the JIT addresses with its inline window guard. Larger ones stay mapped onto the
 * snapshot copy-on-write, at the price of a region search per access. */
#define SIM_STAGE_MAX_ACCT   32768U
#define SIM_STAGE_MAX_INLINE 131072U  /* the same for programs that live off the native memory leaf */
#define SIM_IMAGE_BYTES      (2U << 20)
#define SIM_STACK_BYTES      262144U
#define SIM_HEAP_BYTES       262144U
#define SIM_STACK_WIN_START  16384U
#define SIM_GUEST_FRAME      4096U
#define SIM_GUEST_FRAMES     (SIM_STACK_BYTES / SIM_GUEST_FRAME)
#define SIM_JSTACK_BYTES     65536U   /* native stack a frame's code runs on; 64 calls take 8 KiB */
#define SIM_MAX_IX_DATA      1536U    /* instruction data bytes a frame's trailer has room for */

/* Zero every 64 B line of `[p, p + len)` that holds a non-zero byte (`p` 64-byte aligned, `len`
 * a multiple of 64). Guest stack and heap are handed to a program all-zero; this restores that
 * after a run by reading the region once and writing only the lines the run dirtied. */
static void sim_sweep_clear_portable(uint8_t *p, size_t len) {
    for (size_t off = 0U; off < len; off += 64U) {
        uint64_t q[8];
        memcpy(q, p + off, 64U);
        if ((q[0] | q[1] | q[2] | q[3] | q[4] | q[5] | q[6] | q[7]) != 0ULL) {
            memset(p + off, 0, 64U);
        }
    }
}

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
__attribute__((target("avx512f")))
static void sim_sweep_clear_avx512(uint8_t *p, size_t len) {
    const __m512i zero = _mm512_setzero_si512();
    /* Clean memory is the common case: test four lines per branch. */
    size_t off = 0U;
    for (; off + 256U <= len; off += 256U) {
        __m512i a = _mm512_load_si512((const void *)(p + off));
        __m512i b = _mm512_load_si512((const void *)(p + off + 64U));
        __m512i c = _mm512_load_si512((const void *)(p + off + 128U));
        __m512i d = _mm512_load_si512((const void *)(p + off + 192U));
        __m512i any = _mm512_or_si512(_mm512_or_si512(a, b), _mm512_or_si512(c, d));
        if (_mm512_test_epi64_mask(any, any) != 0U) {
            if (_mm512_test_epi64_mask(a, a) != 0U) _mm512_store_si512((void *)(p + off), zero);
            if (_mm512_test_epi64_mask(b, b) != 0U) _mm512_store_si512((void *)(p + off + 64U), zero);
            if (_mm512_test_epi64_mask(c, c) != 0U) _mm512_store_si512((void *)(p + off + 128U), zero);
            if (_mm512_test_epi64_mask(d, d) != 0U) _mm512_store_si512((void *)(p + off + 192U), zero);
        }
    }
    for (; off < len; off += 64U) {
        __m512i v = _mm512_load_si512((const void *)(p + off));
        if (_mm512_test_epi64_mask(v, v) != 0U) {
            _mm512_store_si512((void *)(p + off), zero);
        }
    }
}
__attribute__((target("avx2")))
static void sim_sweep_clear_avx2(uint8_t *p, size_t len) {
    const __m256i zero = _mm256_setzero_si256();
    for (size_t off = 0U; off < len; off += 64U) {
        __m256i a = _mm256_load_si256((const __m256i *)(const void *)(p + off));
        __m256i b = _mm256_load_si256((const __m256i *)(const void *)(p + off + 32U));
        __m256i o = _mm256_or_si256(a, b);
        if (!_mm256_testz_si256(o, o)) {
            _mm256_store_si256((__m256i *)(void *)(p + off), zero);
            _mm256_store_si256((__m256i *)(void *)(p + off + 32U), zero);
        }
    }
}
static void sim_sweep_clear_first(uint8_t *p, size_t len);
static void (*g_sim_sweep_clear)(uint8_t *, size_t) = sim_sweep_clear_first;
static void sim_sweep_clear_first(uint8_t *p, size_t len) {
    void (*fn)(uint8_t *, size_t) = sim_sweep_clear_portable;
    if (trjitt_simd_has_avx512())    fn = sim_sweep_clear_avx512;
    else if (trjitt_simd_has_avx2()) fn = sim_sweep_clear_avx2;
    __atomic_store_n(&g_sim_sweep_clear, fn, __ATOMIC_RELAXED);
    fn(p, len);
}
static inline void sim_sweep_clear(uint8_t *p, size_t len) {
    __atomic_load_n(&g_sim_sweep_clear, __ATOMIC_RELAXED)(p, len);
}
#else
#define sim_sweep_clear sim_sweep_clear_portable
#endif

/* Allocate 64-byte-aligned memory guaranteed below LA48 (`2^47`) for `trjitt` native code. */
typedef struct SimLa48AllocHdr {
    uint64_t is_mmap;
    uint64_t map_size;
    uint8_t  pad[48];
} SimLa48AllocHdr;
_Static_assert(sizeof(SimLa48AllocHdr) == 64U, "64-byte aligned header");

/* `zeroed` allocations come from fresh anonymous pages, which the kernel zero-fills on first
 * touch: a worker's CPI frames it never enters cost no memory and no `memset`. */
#define SIM_LA48_PIECE 2ULL     /* `is_mmap` of a part of a larger allocation; `map_size` is then the address of its count of parts */
static void *sim_alloc_la48(size_t size, int zeroed) {
    size_t total = size + sizeof(SimLa48AllocHdr);
    void *ptr = NULL;
    if (!zeroed && posix_memalign(&ptr, 64U, total) == 0 && ptr != NULL) {
        uintptr_t end = (uintptr_t)ptr + total;
        if (end < (1ULL << 47)) {
            SimLa48AllocHdr *hdr = (SimLa48AllocHdr *)ptr;
            hdr->is_mmap = 0ULL;
            hdr->map_size = total;
            return (uint8_t *)ptr + sizeof(SimLa48AllocHdr);
        }
        free(ptr);
    }
    size_t page_sz = 4096U;
    size_t map_sz  = (total + page_sz - 1U) & ~(page_sz - 1U);
    void *m = mmap((void *)0x10000000000ULL, map_sz, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED || ((uintptr_t)m + map_sz) >= (1ULL << 47)) {
        if (m != MAP_FAILED) munmap(m, map_sz);
        return NULL;
    }
    SimLa48AllocHdr *hdr = (SimLa48AllocHdr *)m;
    hdr->is_mmap  = 1ULL;
    hdr->map_size = map_sz;
    return (uint8_t *)m + sizeof(SimLa48AllocHdr);
}

static void sim_free_la48(void *p) {
    if (!p) return;
    SimLa48AllocHdr *hdr = (SimLa48AllocHdr *)((uint8_t *)p - sizeof(SimLa48AllocHdr));
    if (hdr->is_mmap == SIM_LA48_PIECE) {
        /* part of an allocation that goes when its last part does */
        uint64_t *left = (uint64_t *)(uintptr_t)hdr->map_size;
        if (__atomic_sub_fetch(left, 1ULL, __ATOMIC_ACQ_REL) == 0ULL) sim_free_la48(left);
    } else if (hdr->is_mmap) {
        munmap(hdr, (size_t)hdr->map_size);
    } else {
        free(hdr);
    }
}

TRJITT_SIM_API void trjitt_sim_base58_encode32(const uint8_t key[32], char out_b58[45]) {
    sim_base58_encode(key, 32U, out_b58, 45U);
}

/* ============================================================================
 * 2. Compiled-Program Store and Slot Snapshots
 * ============================================================================ */

/* One compiled program. It depends on the ELF bytes and the JIT mode and on nothing in a
 * snapshot, so every snapshot (and every program id) with the same bytes shares it. What the
 * engine learns from running it lives here too and therefore survives a new slot tip. */
struct TrjittSimProgram {
    uint32_t                refs;       /* atomic: table entries, caller handles, a store's own */
    int32_t                 state;      /* under the store's lock: 0 compiling, 1 ready, < 0 failed */
    uint32_t                jit_mode;
    uint8_t                 elf_sha256[32];
    struct TrjittSimProgram *next;      /* store bucket chain */
    LeanSvmCompiledProgram *jit_prog;
    TrjittSimdProgram      *simd_prog;
    /* Native 8-lane AVX-512 image, compiled the first time a quote batch asks for Gear 1
     * (atomic: 0 not tried, 1 unavailable, else a `TrjittSimd8Program *`). */
    uintptr_t               simd8_state;
    uint8_t                *elf;        /* owned copy, for that compile */
    uint64_t                elf_len;
    uint32_t                sbpf_ver;
    /* Learned from earlier runs (all atomic, all monotone): */
    uint32_t                stack_win;  /* store window fixed-frame runs start with */
    uint32_t                heap_writes;/* 1 once a run stored to its heap */
    uint32_t                inline_mem; /* SIM_INLINE_* where the native memory leaf pays for itself */
    uint64_t                pad_slots;  /* account slots whose growth window a run stored to */
    uint32_t                frames_seen;/* 1: a run shows how deep it called (`sim_frames_used`) */
};

#define SIM_INLINE_ALWAYS 1U            /* in any run */
#define SIM_INLINE_STREAK 2U            /* in a frame that keeps running the same call */
#define SIM_STORE_BUCKETS 256U

struct TrjittSimProgramStore {
    uint32_t          refs;       /* atomic: the creator and every snapshot built on it */
    uint32_t          keep;       /* 1: programs stay until trimmed; 0: until no snapshot uses them */
    pthread_mutex_t   mu;
    pthread_cond_t    built;
    uint32_t          count;
    uint64_t          compiles;
    uint64_t          hits;
    TrjittSimProgram *buckets[SIM_STORE_BUCKETS];
};

/* One account version. Immutable once a sealed snapshot can see it; shared by every snapshot
 * derived from the one that introduced it. The data follows the header in the same block. */
typedef struct SimAcctRec {
    uint8_t  pubkey[32];
    uint8_t  owner[32];
    uint64_t lamports;
    uint64_t data_len;
    uint64_t rent_epoch;
    uint8_t  executable;
    uint8_t *data;      /* 64-byte aligned, below LA48 (`NULL` if len == 0) */
} SimAcctRec;

/* Reference counts of the account versions of one family of snapshots (a snapshot and all that
 * derive from it). They sit in one dense array beside the records rather than inside them, so
 * deriving or freeing a snapshot walks 4 bytes per account and touches no account. */
typedef struct SimAcctPool {
    uint32_t        refs;       /* atomic: snapshots of the family */
    pthread_mutex_t mu;         /* everything below */
    uint32_t       *rec_refs;
    SimAcctRec    **recs;
    uint32_t       *free_ids;
    uint32_t        free_count;
    uint32_t        used;
    uint32_t        cap;
} SimAcctPool;

/* Pubkey -> account index, open addressed. Shared until a snapshot adds a new pubkey. */
typedef struct SimPkIndex {
    uint32_t refs;              /* atomic */
    uint32_t cap;               /* power of 2 */
    uint32_t slots[];           /* UINT32_MAX = empty, else index in `accounts` */
} SimPkIndex;

typedef struct SimSnapProg {
    uint8_t           program_id[32];
    char              program_id_b58[45];
    TrjittSimProgram *p;        /* one reference */
} SimSnapProg;

typedef struct SimAltTable {
    uint32_t refs;              /* atomic */
    uint32_t addr_count;
    uint8_t  addresses[][32];
} SimAltTable;

typedef struct SimSnapAlt {
    uint8_t      table_key[32];
    SimAltTable *t;             /* one reference */
} SimSnapAlt;

struct TrjittSimSnapshot {
    uint64_t slot;
    uint64_t last_valid_block_height;
    int      sealed;

    /* Sysvars (both raw serialized bytes and padded C/Rust structs) */
    TrjittSimClock         clock;
    TrjittSimRent          rent;
    TrjittSimEpochSchedule epoch_sched;
    uint8_t                sysvar_clock_raw[40];
    uint8_t                sysvar_rent_raw[17];
    uint8_t                sysvar_rent_padded[24];
    uint8_t                sysvar_epoch_raw[33];
    uint8_t                sysvar_epoch_padded[40];

    /* Recent blockhash ring (up to 151 entries; latest is `blockhashes[bh_count - 1]`) */
    uint8_t  blockhashes[152][32];
    uint32_t bh_count;

    /* Account table: record pointers, and the pool ids that count them */
    SimAcctPool *pool;
    SimAcctRec **accounts;
    uint32_t    *acct_rec_ids;
    uint32_t     acct_count;
    uint32_t     acct_cap;
    uint32_t     acct_closed;   /* entries with zero lamports: reclaimed when a child compacts */
    SimPkIndex  *pk_index;

    /* Program table and its open-addressed index (UINT32_MAX = empty) */
    TrjittSimProgramStore *store;
    SimSnapProg *progs;
    uint32_t     prog_count;
    uint32_t     prog_cap;
    uint32_t    *prog_slots;
    uint32_t     prog_slots_cap;

    /* Address Lookup Tables (ALTs) */
    SimSnapAlt  *alts;
    uint32_t     alt_count;
    uint32_t     alt_cap;
};

static void sim_snap_refresh_sysvar_bytes(TrjittSimSnapshot *s) {
    /* Clock: 40 bytes */
    sim_wr64_le(s->sysvar_clock_raw + 0,  s->clock.slot);
    sim_wr64_le(s->sysvar_clock_raw + 8,  (uint64_t)s->clock.epoch_start_timestamp);
    sim_wr64_le(s->sysvar_clock_raw + 16, s->clock.epoch);
    sim_wr64_le(s->sysvar_clock_raw + 24, s->clock.leader_schedule_epoch);
    sim_wr64_le(s->sysvar_clock_raw + 32, (uint64_t)s->clock.unix_timestamp);

    /* Rent: 17 bytes raw, 24 bytes padded */
    memset(s->sysvar_rent_padded, 0, sizeof(s->sysvar_rent_padded));
    sim_wr64_le(s->sysvar_rent_raw + 0, s->rent.lamports_per_byte_year);
    memcpy(s->sysvar_rent_raw + 8, &s->rent.exemption_threshold, 8);
    s->sysvar_rent_raw[16] = s->rent.burn_percent;
    memcpy(s->sysvar_rent_padded, s->sysvar_rent_raw, 17U);

    /* EpochSchedule: 33 bytes raw, 40 bytes padded (7 zero pad bytes at [17..24)) */
    memset(s->sysvar_epoch_padded, 0, sizeof(s->sysvar_epoch_padded));
    sim_wr64_le(s->sysvar_epoch_raw + 0,  s->epoch_sched.slots_per_epoch);
    sim_wr64_le(s->sysvar_epoch_raw + 8,  s->epoch_sched.leader_schedule_slot_offset);
    s->sysvar_epoch_raw[16] = s->epoch_sched.warmup ? 1U : 0U;
    sim_wr64_le(s->sysvar_epoch_raw + 17, s->epoch_sched.first_normal_epoch);
    sim_wr64_le(s->sysvar_epoch_raw + 25, s->epoch_sched.first_normal_slot);

    memcpy(s->sysvar_epoch_padded + 0,  s->sysvar_epoch_raw + 0,  17U);
    memcpy(s->sysvar_epoch_padded + 24, s->sysvar_epoch_raw + 17, 16U);
}

/* ---- compiled programs ---- */

static void sim_program_destroy(TrjittSimProgram *p) {
    if (p->jit_prog)  lean_svm_jit_free_program(p->jit_prog);
    if (p->simd_prog) trjitt_simd_free(p->simd_prog);
    if (p->simd8_state > 1U) trjitt_host_free_simd8((TrjittSimd8Program *)p->simd8_state);
    free(p->elf);
    free(p);
}

TRJITT_SIM_API void trjitt_sim_program_release(TrjittSimProgram *p) {
    if (p && __atomic_sub_fetch(&p->refs, 1U, __ATOMIC_ACQ_REL) == 0U) sim_program_destroy(p);
}

TRJITT_SIM_API void trjitt_sim_program_retain(TrjittSimProgram *p) {
    if (p) __atomic_fetch_add(&p->refs, 1U, __ATOMIC_RELAXED);
}

TRJITT_SIM_API const uint8_t *trjitt_sim_program_elf(const TrjittSimProgram *p, uint64_t *len, const uint8_t **sha256) {
    if (len) *len = p ? p->elf_len : 0ULL;
    if (sha256) *sha256 = p ? p->elf_sha256 : NULL;
    return p ? p->elf : NULL;
}

static inline TrjittSimProgram *sim_program_retain(TrjittSimProgram *p) {
    __atomic_fetch_add(&p->refs, 1U, __ATOMIC_RELAXED);
    return p;
}

static void sim_measure_program(TrjittSimProgram *p);

/* Compile into the shell `p` (nobody else reads it yet). Returns 0, -1, -2 (JIT) or -3 (SIMD). */
static int sim_program_build(TrjittSimProgram *p, const uint8_t *elf, uint64_t elf_len) {
    p->stack_win = SIM_STACK_WIN_START;
    p->elf = (uint8_t *)malloc((size_t)elf_len);
    if (!p->elf) return -1;
    memcpy(p->elf, elf, (size_t)elf_len);
    p->elf_len   = elf_len;
    if (p->jit_mode == TRJITT_SIM_MODE_INTERPRET) {
        p->simd8_state = 1U;        /* nothing will be compiled later either */
        if (trjitt_simd_compile_elf(p->elf, elf_len, NULL, &p->simd_prog) != 0 || !p->simd_prog) return -3;
        p->sbpf_ver = trjitt_simd_program_version(p->simd_prog);
        return 0;
    }
    if (lean_svm_jit_compile_program_with_mode(p->elf, elf_len, p->jit_mode, &p->jit_prog) != 0 ||
        !p->jit_prog) {
        return -2;
    }
    if (trjitt_simd_compile_elf(p->elf, elf_len, NULL, &p->simd_prog) != 0 || !p->simd_prog) return -3;
    p->sbpf_ver = trjitt_simd_program_version(p->simd_prog);
    sim_measure_program(p);
    return 0;
}

TRJITT_SIM_API TrjittSimProgramStore *trjitt_sim_program_store_new(void) {
    TrjittSimProgramStore *st = (TrjittSimProgramStore *)calloc(1, sizeof(*st));
    if (!st) return NULL;
    st->refs = 1U;
    st->keep = 1U;
    pthread_mutex_init(&st->mu, NULL);
    pthread_cond_init(&st->built, NULL);
    return st;
}

/* Drop every program that only the store itself still references. Such a program cannot gain a
 * reference meanwhile: new ones are handed out under the lock. */
TRJITT_SIM_API uint32_t trjitt_sim_program_store_trim(TrjittSimProgramStore *st) {
    if (!st) return 0U;
    TrjittSimProgram *dead = NULL;
    uint32_t n = 0U;
    pthread_mutex_lock(&st->mu);
    for (uint32_t b = 0U; b < SIM_STORE_BUCKETS; b++) {
        TrjittSimProgram **link = &st->buckets[b];
        while (*link) {
            TrjittSimProgram *p = *link;
            if (__atomic_load_n(&p->refs, __ATOMIC_ACQUIRE) == 1U) {
                *link   = p->next;
                p->next = dead;
                dead    = p;
                st->count--;
                n++;
            } else {
                link = &p->next;
            }
        }
    }
    pthread_mutex_unlock(&st->mu);
    while (dead) {
        TrjittSimProgram *p = dead;
        dead = p->next;
        trjitt_sim_program_release(p);
    }
    return n;
}

TRJITT_SIM_API void trjitt_sim_program_store_free(TrjittSimProgramStore *st) {
    if (!st || __atomic_sub_fetch(&st->refs, 1U, __ATOMIC_ACQ_REL) != 0U) return;
    for (uint32_t b = 0U; b < SIM_STORE_BUCKETS; b++) {
        while (st->buckets[b]) {
            TrjittSimProgram *p = st->buckets[b];
            st->buckets[b] = p->next;
            trjitt_sim_program_release(p);
        }
    }
    pthread_cond_destroy(&st->built);
    pthread_mutex_destroy(&st->mu);
    free(st);
}

TRJITT_SIM_API void trjitt_sim_program_store_stats(TrjittSimProgramStore *st,
                                                   TrjittSimProgramStoreStats *out) {
    if (!out) return;
    memset(out, 0, sizeof(*out));
    if (!st) return;
    pthread_mutex_lock(&st->mu);
    out->programs = st->count;
    out->compiles = st->compiles;
    out->hits     = st->hits;
    pthread_mutex_unlock(&st->mu);
}

/* The process-wide store behind `trjitt_sim_snapshot_new`: it shares programs between live
 * snapshots and keeps none that no snapshot uses. */
static TrjittSimProgramStore g_sim_default_store = {
    .refs = 1U, .keep = 0U, .mu = PTHREAD_MUTEX_INITIALIZER, .built = PTHREAD_COND_INITIALIZER
};

TRJITT_SIM_API int trjitt_sim_program_store_get(TrjittSimProgramStore *st, const uint8_t *elf,
                                                uint64_t elf_len, uint32_t jit_mode,
                                                TrjittSimProgram **out) {
    if (out) *out = NULL;
    if (!st || !elf || !out || elf_len < 64ULL) return -1;

    uint8_t   digest[32];
    SimSha256 sha;
    sim_sha256_init(&sha);
    sim_sha256_update(&sha, elf, (size_t)elf_len);
    sim_sha256_final(&sha, digest);
    TrjittSimProgram **bucket = &st->buckets[digest[0]];

    pthread_mutex_lock(&st->mu);
    TrjittSimProgram *p = *bucket;
    while (p && !(p->jit_mode == jit_mode && memcmp(p->elf_sha256, digest, 32U) == 0)) p = p->next;
    if (p) {
        /* Compiled already, or being compiled by another thread: that compile serves both. */
        (void)sim_program_retain(p);
        while (p->state == 0) pthread_cond_wait(&st->built, &st->mu);
        int rc = (p->state == 1) ? 0 : p->state;
        if (rc == 0) st->hits++;
        pthread_mutex_unlock(&st->mu);
        if (rc != 0) {
            trjitt_sim_program_release(p);
            return rc;
        }
        *out = p;
        return 0;
    }
    p = (TrjittSimProgram *)calloc(1, sizeof(*p));
    if (!p) {
        pthread_mutex_unlock(&st->mu);
        return -1;
    }
    p->refs     = 2U;           /* the store's and the caller's */
    p->jit_mode = jit_mode;
    memcpy(p->elf_sha256, digest, 32U);
    p->next = *bucket;
    *bucket = p;
    st->count++;
    pthread_mutex_unlock(&st->mu);

    int rc = sim_program_build(p, elf, elf_len);

    pthread_mutex_lock(&st->mu);
    p->state = (rc == 0) ? 1 : rc;
    if (rc == 0) {
        st->compiles++;
    } else {
        TrjittSimProgram **link = bucket;
        while (*link != p) link = &(*link)->next;
        *link = p->next;
        st->count--;
    }
    pthread_cond_broadcast(&st->built);
    pthread_mutex_unlock(&st->mu);
    if (rc != 0) {
        trjitt_sim_program_release(p);
        trjitt_sim_program_release(p);
        return rc;
    }
    *out = p;
    return 0;
}

/* The program's native 8-lane image, compiling it on first request. NULL when the CPU lacks
 * AVX-512 or the 8-lane compiler does not accept the program. */
static const TrjittSimd8Program *sim_prog_simd8(TrjittSimProgram *sp) {
    uintptr_t st = __atomic_load_n(&sp->simd8_state, __ATOMIC_ACQUIRE);
    if (st == 0U) {
        TrjittSimd8Program *p = NULL;
        uintptr_t val = 1U;
        if (trjitt_host_simd8_available() &&
            trjitt_host_compile_simd8_elf(sp->elf, sp->elf_len, &p) == 0 && p != NULL) {
            val = (uintptr_t)p;
        }
        if (__atomic_compare_exchange_n(&sp->simd8_state, &st, val, 0,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            st = val;
        } else if (p != NULL) {
            trjitt_host_free_simd8(p);   /* another thread published first */
        }
    }
    return (st > 1U) ? (const TrjittSimd8Program *)st : NULL;
}

/* The LastRestartSlot sysvar, from its account; 0 when the snapshot has none. */
static int32_t sim_snap_lookup_acct(const TrjittSimSnapshot *s, const uint8_t pk[32]);
static void sim_last_restart_slot(const TrjittSimSnapshot *s, uint8_t out[8]) {
    const int32_t i = sim_snap_lookup_acct(s, SIM_SYSVAR_LAST_RESTART_SLOT_ID);
    memset(out, 0, 8U);
    if (i >= 0 && s->accounts[i]->data_len >= 8ULL) memcpy(out, s->accounts[i]->data, 8U);
}

/* ---- account records ---- */

static SimAcctPool *sim_pool_new(void) {
    SimAcctPool *pool = (SimAcctPool *)calloc(1, sizeof(*pool));
    if (!pool) return NULL;
    pool->refs = 1U;
    pthread_mutex_init(&pool->mu, NULL);
    return pool;
}

static void sim_pool_release(SimAcctPool *pool) {
    if (!pool || __atomic_sub_fetch(&pool->refs, 1U, __ATOMIC_ACQ_REL) != 0U) return;
    pthread_mutex_destroy(&pool->mu);
    free(pool->rec_refs);
    free(pool->recs);
    free(pool->free_ids);
    free(pool);
}

/* Room for `n` more records (under the pool's lock). */
static int sim_pool_reserve(SimAcctPool *pool, size_t n) {
    if (n <= (size_t)pool->free_count + (size_t)(pool->cap - pool->used)) return 0;
    size_t ncap = pool->cap ? (size_t)pool->cap * 2U : 256U;
    while (ncap - pool->used < n) ncap *= 2U;
    if (ncap >= UINT32_MAX) return -1;
    uint32_t *r = (uint32_t *)realloc(pool->rec_refs, ncap * sizeof(*r));
    if (!r) return -1;
    pool->rec_refs = r;
    SimAcctRec **p = (SimAcctRec **)realloc(pool->recs, ncap * sizeof(*p));
    if (!p) return -1;
    pool->recs = p;
    uint32_t *f = (uint32_t *)realloc(pool->free_ids, ncap * sizeof(*f));
    if (!f) return -1;
    pool->free_ids = f;
    pool->cap = (uint32_t)ncap;
    return 0;
}

/* Enter `rec` with one reference (under the lock, after `sim_pool_reserve`). */
static uint32_t sim_pool_enter(SimAcctPool *pool, SimAcctRec *rec) {
    uint32_t id = pool->free_count ? pool->free_ids[--pool->free_count] : pool->used++;
    pool->recs[id]     = rec;
    pool->rec_refs[id] = 1U;
    return id;
}

/* Drop one reference (under the lock); returns the record when it was the last. */
static SimAcctRec *sim_pool_drop(SimAcctPool *pool, uint32_t id) {
    if (--pool->rec_refs[id] != 0U) return NULL;
    pool->free_ids[pool->free_count++] = id;
    return pool->recs[id];
}

#define SIM_ACCT_REC_HDR ((sizeof(SimAcctRec) + 63U) & ~(size_t)63U)
static inline size_t sim_acct_rec_size(uint64_t data_len) {
    return SIM_ACCT_REC_HDR + (((size_t)data_len + 63U) & ~(size_t)63U);
}
static void sim_acct_rec_init(SimAcctRec *r, const uint8_t pubkey[32], const uint8_t owner[32],
                              uint64_t lamports, const uint8_t *data, uint64_t data_len,
                              uint8_t executable, uint64_t rent_epoch) {
    const size_t hdr = SIM_ACCT_REC_HDR, padded = sim_acct_rec_size(data_len) - hdr;
    memcpy(r->pubkey, pubkey, 32U);
    memcpy(r->owner,  owner,  32U);
    r->lamports   = lamports;
    r->data_len   = data_len;
    r->rent_epoch = rent_epoch;
    r->executable = executable ? 1U : 0U;
    r->data       = data_len ? (uint8_t *)r + hdr : NULL;
    if (data_len) {
        memcpy(r->data, data, (size_t)data_len);
        memset(r->data + data_len, 0, padded - (size_t)data_len);
    }
}
static SimAcctRec *sim_acct_rec_new(const uint8_t pubkey[32], const uint8_t owner[32],
                                    uint64_t lamports, const uint8_t *data, uint64_t data_len,
                                    uint8_t executable, uint64_t rent_epoch) {
    SimAcctRec *r = (SimAcctRec *)sim_alloc_la48(sim_acct_rec_size(data_len), 0);
    if (r) sim_acct_rec_init(r, pubkey, owner, lamports, data, data_len, executable, rent_epoch);
    return r;
}

static inline const SimAcctRec *sim_snap_acct(const TrjittSimSnapshot *s, uint32_t acct_id) {
    return s->accounts[acct_id];
}

/* ---- pubkey and program indexes ---- */

static void sim_pk_index_release(SimPkIndex *ix) {
    if (ix && __atomic_sub_fetch(&ix->refs, 1U, __ATOMIC_ACQ_REL) == 0U) free(ix);
}

static int sim_snap_rehash(TrjittSimSnapshot *s, uint32_t new_cap) {
    SimPkIndex *ix = (SimPkIndex *)malloc(sizeof(SimPkIndex) + (size_t)new_cap * sizeof(uint32_t));
    if (!ix) return -1;
    ix->refs = 1U;
    ix->cap  = new_cap;
    memset(ix->slots, 0xFF, (size_t)new_cap * sizeof(uint32_t));
    uint32_t mask = new_cap - 1U;
    for (uint32_t i = 0U; i < s->acct_count; i++) {
        uint32_t slot = (uint32_t)sim_hash_pubkey(s->accounts[i]->pubkey) & mask;
        while (ix->slots[slot] != UINT32_MAX) slot = (slot + 1U) & mask;
        ix->slots[slot] = i;
    }
    sim_pk_index_release(s->pk_index);
    s->pk_index = ix;
    return 0;
}

static int32_t sim_snap_lookup_acct(const TrjittSimSnapshot *s, const uint8_t pk[32]) {
    if (!s || !s->pk_index) return -1;
    const SimPkIndex *ix = s->pk_index;
    uint32_t mask = ix->cap - 1U;
    uint32_t slot = (uint32_t)sim_hash_pubkey(pk) & mask;
    for (;;) {
        uint32_t idx = ix->slots[slot];
        if (idx == UINT32_MAX) return -1;
        if (memcmp(s->accounts[idx]->pubkey, pk, 32U) == 0) return (int32_t)idx;
        slot = (slot + 1U) & mask;
    }
}

static int32_t sim_snap_lookup_prog(const TrjittSimSnapshot *s, const uint8_t pid[32]) {
    if (s->prog_slots_cap == 0U) return -1;
    uint32_t mask = s->prog_slots_cap - 1U;
    uint32_t slot = (uint32_t)sim_hash_pubkey(pid) & mask;
    for (;;) {
        uint32_t idx = s->prog_slots[slot];
        if (idx == UINT32_MAX) return -1;
        if (memcmp(s->progs[idx].program_id, pid, 32U) == 0) return (int32_t)idx;
        slot = (slot + 1U) & mask;
    }
}

/* Append a program-table entry (without its program) and index it. */
static int32_t sim_snap_push_prog(TrjittSimSnapshot *s, const uint8_t program_id[32]) {
    if (s->prog_count == s->prog_cap) {
        uint32_t ncap = s->prog_cap ? s->prog_cap * 2U : 16U;
        SimSnapProg *np = (SimSnapProg *)realloc(s->progs, (size_t)ncap * sizeof(SimSnapProg));
        if (!np) return -1;
        s->progs    = np;
        s->prog_cap = ncap;
    }
    if ((s->prog_count + 1U) * 2U >= s->prog_slots_cap) {
        uint32_t ncap = s->prog_slots_cap ? s->prog_slots_cap * 2U : 32U;
        uint32_t *ns = (uint32_t *)malloc((size_t)ncap * sizeof(uint32_t));
        if (!ns) return -1;
        memset(ns, 0xFF, (size_t)ncap * sizeof(uint32_t));
        for (uint32_t i = 0U; i < s->prog_count; i++) {
            uint32_t slot = (uint32_t)sim_hash_pubkey(s->progs[i].program_id) & (ncap - 1U);
            while (ns[slot] != UINT32_MAX) slot = (slot + 1U) & (ncap - 1U);
            ns[slot] = i;
        }
        free(s->prog_slots);
        s->prog_slots     = ns;
        s->prog_slots_cap = ncap;
    }
    uint32_t idx = s->prog_count++;
    SimSnapProg *e = &s->progs[idx];
    memcpy(e->program_id, program_id, 32U);
    trjitt_sim_base58_encode32(program_id, e->program_id_b58);
    e->p = NULL;
    uint32_t mask = s->prog_slots_cap - 1U;
    uint32_t slot = (uint32_t)sim_hash_pubkey(program_id) & mask;
    while (s->prog_slots[slot] != UINT32_MAX) slot = (slot + 1U) & mask;
    s->prog_slots[slot] = idx;
    return (int32_t)idx;
}

TRJITT_SIM_API TrjittSimSnapshot *trjitt_sim_snapshot_new(uint64_t slot,
                                                          uint64_t last_valid_block_height) {
    return trjitt_sim_snapshot_new_in_store(&g_sim_default_store, slot, last_valid_block_height);
}

TRJITT_SIM_API TrjittSimSnapshot *trjitt_sim_snapshot_new_in_store(TrjittSimProgramStore *store,
                                                                   uint64_t slot,
                                                                   uint64_t last_valid_block_height) {
    if (!store) return NULL;
    TrjittSimSnapshot *s = (TrjittSimSnapshot *)calloc(1, sizeof(TrjittSimSnapshot));
    if (!s) return NULL;
    __atomic_fetch_add(&store->refs, 1U, __ATOMIC_RELAXED);
    s->store = store;
    s->pool  = sim_pool_new();
    s->slot = slot;
    s->last_valid_block_height = last_valid_block_height;

    s->clock.slot = slot;
    s->clock.epoch = slot / 432000ULL;
    s->clock.leader_schedule_epoch = s->clock.epoch;
    s->clock.unix_timestamp = 1766000000LL;

    s->rent.lamports_per_byte_year = 3480ULL;
    s->rent.exemption_threshold    = 2.0;
    s->rent.burn_percent           = 50U;

    s->epoch_sched.slots_per_epoch = 432000ULL;
    s->epoch_sched.leader_schedule_slot_offset = 432000ULL;
    s->epoch_sched.warmup = 0U;
    s->epoch_sched.first_normal_epoch = 0ULL;
    s->epoch_sched.first_normal_slot  = 0ULL;
    sim_snap_refresh_sysvar_bytes(s);

    /* Default recent blockhash derived deterministically from `slot` */
    uint8_t default_bh[32];
    memset(default_bh, 0, 32U);
    sim_wr64_le(default_bh + 0, 0x53494d4248415348ULL);
    sim_wr64_le(default_bh + 8, slot);
    memcpy(s->blockhashes[0], default_bh, 32U);
    s->bh_count = 1U;

    if (!s->pool || !s->store || sim_snap_rehash(s, 256U) != 0) {
        trjitt_sim_snapshot_free(s);
        return NULL;
    }

    /* Pre-populate SystemProgram & ComputeBudget builtin executable accounts */
    uint8_t native_loader[32];
    memset(native_loader, 0, 32U);
    (void)trjitt_sim_snapshot_add_account(s, SIM_SYSTEM_PROGRAM_ID, native_loader,
                                          1ULL, NULL, 0ULL, 1U, UINT64_MAX);
    (void)trjitt_sim_snapshot_add_account(s, SIM_COMPUTE_BUDGET_ID, native_loader,
                                          1ULL, NULL, 0ULL, 1U, UINT64_MAX);
    return s;
}

TRJITT_SIM_API void trjitt_sim_snapshot_free(TrjittSimSnapshot *s) {
    if (!s) return;
    if (s->pool) {
        /* Unlink under the lock, free outside it. The dropped ids collect at the front of this
         * snapshot's own pointer table, which nobody else reads. */
        uint32_t n_dead = 0U;
        pthread_mutex_lock(&s->pool->mu);
        for (uint32_t i = 0U; i < s->acct_count; i++) {
            SimAcctRec *dead = sim_pool_drop(s->pool, s->acct_rec_ids[i]);
            if (dead) s->accounts[n_dead++] = dead;
        }
        pthread_mutex_unlock(&s->pool->mu);
        for (uint32_t i = 0U; i < n_dead; i++) sim_free_la48(s->accounts[i]);
        sim_pool_release(s->pool);
    }
    free(s->accounts);
    free(s->acct_rec_ids);
    sim_pk_index_release(s->pk_index);
    for (uint32_t i = 0U; i < s->prog_count; i++) trjitt_sim_program_release(s->progs[i].p);
    free(s->progs);
    free(s->prog_slots);
    for (uint32_t i = 0U; i < s->alt_count; i++) {
        SimAltTable *t = s->alts[i].t;
        if (t && __atomic_sub_fetch(&t->refs, 1U, __ATOMIC_ACQ_REL) == 0U) free(t);
    }
    free(s->alts);
    if (s->store) {
        if (!s->store->keep && s->prog_count) (void)trjitt_sim_program_store_trim(s->store);
        trjitt_sim_program_store_free(s->store);
    }
    free(s);
}

TRJITT_SIM_API int trjitt_sim_snapshot_set_clock(TrjittSimSnapshot *s, const TrjittSimClock *c) {
    if (!s || !c || s->sealed) return -1;
    s->clock = *c;
    s->slot  = c->slot;
    sim_snap_refresh_sysvar_bytes(s);
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_set_rent(TrjittSimSnapshot *s, const TrjittSimRent *r) {
    if (!s || !r || s->sealed) return -1;
    s->rent = *r;
    sim_snap_refresh_sysvar_bytes(s);
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_get_clock(const TrjittSimSnapshot *s, TrjittSimClock *out) {
    if (!s || !out) return -1;
    *out = s->clock;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_get_rent(const TrjittSimSnapshot *s, TrjittSimRent *out) {
    if (!s || !out) return -1;
    *out = s->rent;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_set_epoch_schedule(TrjittSimSnapshot *s,
                                                          const TrjittSimEpochSchedule *es) {
    if (!s || !es || s->sealed) return -1;
    s->epoch_sched = *es;
    sim_snap_refresh_sysvar_bytes(s);
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_blockhash(TrjittSimSnapshot *s, const uint8_t bh[32]) {
    if (!s || !bh || s->sealed) return -1;
    if (s->bh_count >= 151U) {
        memmove(s->blockhashes[0], s->blockhashes[1], 150U * 32U);
        s->bh_count = 150U;
    }
    memcpy(s->blockhashes[s->bh_count++], bh, 32U);
    return 0;
}

/* Put `rec` (owned by the call) into the table, replacing the entry with its pubkey if there is
 * one. Called with the pool locked and room for one record reserved. Returns -1 when the table
 * or index cannot grow; `rec` is then not consumed. `*out_dead` receives a record to free. */
static int sim_snap_put_rec(TrjittSimSnapshot *s, SimAcctRec *rec, SimAcctRec **out_dead) {
    *out_dead = NULL;
    int32_t existing = sim_snap_lookup_acct(s, rec->pubkey);
    if (existing >= 0) {
        s->acct_closed += (rec->lamports == 0ULL) ? 1U : 0U;
        s->acct_closed -= (s->accounts[existing]->lamports == 0ULL) ? 1U : 0U;
        *out_dead = sim_pool_drop(s->pool, s->acct_rec_ids[existing]);
        s->acct_rec_ids[existing] = sim_pool_enter(s->pool, rec);
        s->accounts[existing]     = rec;
        return 0;
    }
    if (s->acct_count == s->acct_cap) {
        uint32_t ncap = s->acct_cap ? s->acct_cap + (s->acct_cap >> 1) + 16U : 128U;
        SimAcctRec **na = (SimAcctRec **)realloc(s->accounts, (size_t)ncap * sizeof(*na));
        if (!na) return -1;
        s->accounts = na;
        uint32_t *ni = (uint32_t *)realloc(s->acct_rec_ids, (size_t)ncap * sizeof(*ni));
        if (!ni) return -1;
        s->acct_rec_ids = ni;
        s->acct_cap     = ncap;
    }
    if ((s->acct_count + 1U) * 2U >= s->pk_index->cap) {
        if (sim_snap_rehash(s, s->pk_index->cap * 2U) != 0) return -1;
    } else if (__atomic_load_n(&s->pk_index->refs, __ATOMIC_ACQUIRE) != 1U) {
        /* The index is another snapshot's too: take a copy before the first new pubkey. */
        size_t bytes = sizeof(SimPkIndex) + (size_t)s->pk_index->cap * sizeof(uint32_t);
        SimPkIndex *own = (SimPkIndex *)malloc(bytes);
        if (!own) return -1;
        own->refs = 1U;
        own->cap  = s->pk_index->cap;
        memcpy(own->slots, s->pk_index->slots, (size_t)own->cap * sizeof(uint32_t));
        sim_pk_index_release(s->pk_index);
        s->pk_index = own;
    }
    uint32_t idx = s->acct_count++;
    s->accounts[idx]     = rec;
    s->acct_rec_ids[idx] = sim_pool_enter(s->pool, rec);
    s->acct_closed      += (rec->lamports == 0ULL) ? 1U : 0U;
    uint32_t mask = s->pk_index->cap - 1U;
    uint32_t slot = (uint32_t)sim_hash_pubkey(rec->pubkey) & mask;
    while (s->pk_index->slots[slot] != UINT32_MAX) slot = (slot + 1U) & mask;
    s->pk_index->slots[slot] = idx;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_account(TrjittSimSnapshot *s,
                                                   const uint8_t pubkey[32],
                                                   const uint8_t owner[32],
                                                   uint64_t lamports,
                                                   const uint8_t *data,
                                                   uint64_t data_len,
                                                   uint8_t executable,
                                                   uint64_t rent_epoch) {
    if (!s || !pubkey || !owner || s->sealed || data_len > TRJITT_SIM_MAX_ACCOUNT_BYTES) return -1;
    if (data_len > 0ULL && data == NULL) return -1;
    SimAcctRec *rec = sim_acct_rec_new(pubkey, owner, lamports, data, data_len, executable, rent_epoch);
    if (!rec) return -1;
    SimAcctRec *dead = NULL;
    pthread_mutex_lock(&s->pool->mu);
    int rc = sim_pool_reserve(s->pool, 1U);
    if (rc == 0) rc = sim_snap_put_rec(s, rec, &dead);
    pthread_mutex_unlock(&s->pool->mu);
    if (rc != 0) dead = rec;
    if (dead) sim_free_la48(dead);
    return rc;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_accounts(TrjittSimSnapshot *s,
                                                    const TrjittSimAccountUpdate *accts, size_t count, int borrow) {
    if (!s || s->sealed || (count && !accts) || count > (UINT32_MAX >> 3)) return -1;
    size_t total = 64U;
    for (size_t i = 0U; i < count; i++) {
        const TrjittSimAccountUpdate *u = &accts[i];
        if (!u->pubkey || !u->owner || u->data_len > TRJITT_SIM_MAX_ACCOUNT_BYTES || (u->data_len && !u->data)) return -1;
        if (borrow && u->data_len && (((uintptr_t)u->data & 63U) || (uintptr_t)u->data + u->data_len + 64U >= (1ULL << 47))) return -1;
        total += sizeof(SimLa48AllocHdr) + sim_acct_rec_size(borrow ? 0ULL : u->data_len);
    }
    if (!count) return 0;
    uint32_t cap = s->pk_index->cap;
    while (((size_t)s->acct_count + count + 1U) * 2U >= cap) cap *= 2U;
    if (cap != s->pk_index->cap && sim_snap_rehash(s, cap) != 0) return -1;

    /* All records in one allocation, behind the count of those still in use. The call itself holds
     * one more, so that the allocation outlives it. */
    uint64_t *left = (uint64_t *)sim_alloc_la48(total, 0);
    if (!left) return -1;
    *left = 1ULL;
    uint8_t *at = (uint8_t *)left + 64U;
    int rc = 0;
    pthread_mutex_lock(&s->pool->mu);
    rc = sim_pool_reserve(s->pool, count);
    for (size_t i = 0U; i < count && rc == 0; i++) {
        const TrjittSimAccountUpdate *u = &accts[i];
        if (i + 8U < count) {
            __builtin_prefetch(accts[i + 8U].pubkey); __builtin_prefetch(accts[i + 8U].owner);
            __builtin_prefetch(&s->pk_index->slots[(uint32_t)sim_hash_pubkey(accts[i + 4U].pubkey) & (s->pk_index->cap - 1U)]);
        }
        SimLa48AllocHdr *hdr = (SimLa48AllocHdr *)at;
        SimAcctRec *rec = (SimAcctRec *)(at + sizeof(SimLa48AllocHdr)), *dead = NULL;
        at += sizeof(SimLa48AllocHdr) + sim_acct_rec_size(borrow ? 0ULL : u->data_len);
        hdr->is_mmap = SIM_LA48_PIECE; hdr->map_size = (uint64_t)(uintptr_t)left;
        sim_acct_rec_init(rec, u->pubkey, u->owner, u->lamports, u->data, borrow ? 0ULL : u->data_len, u->executable, u->rent_epoch);
        if (borrow && u->data_len) { rec->data = (uint8_t *)(uintptr_t)u->data; rec->data_len = u->data_len; }
        __atomic_fetch_add(left, 1ULL, __ATOMIC_RELAXED);
        rc = sim_snap_put_rec(s, rec, &dead);
        if (rc != 0) dead = rec;
        if (dead) sim_free_la48(dead);
    }
    pthread_mutex_unlock(&s->pool->mu);
    if (__atomic_sub_fetch(left, 1ULL, __ATOMIC_ACQ_REL) == 0ULL) sim_free_la48(left);
    return rc;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_program_ref(TrjittSimSnapshot *s,
                                                       const uint8_t program_id[32],
                                                       TrjittSimProgram *prog) {
    if (!s || !program_id || !prog || s->sealed) return -1;

    /* The program's account must exist and be executable. */
    int32_t aidx = sim_snap_lookup_acct(s, program_id);
    if (aidx < 0) {
        uint8_t bpf_loader[32];
        memset(bpf_loader, 0x02, 32U);
        if (trjitt_sim_snapshot_add_account(s, program_id, bpf_loader,
                                            1141440ULL, NULL, 0ULL, 1U, UINT64_MAX) != 0) {
            return -1;
        }
    } else {
        const SimAcctRec *a = sim_snap_acct(s, (uint32_t)aidx);
        if (!a->executable || a->lamports == 0ULL) {
            if (trjitt_sim_snapshot_add_account(s, program_id, a->owner,
                                                a->lamports ? a->lamports : 1ULL, a->data, a->data_len,
                                                1U, a->rent_epoch) != 0) {
                return -1;
            }
        }
    }
    int32_t pidx = sim_snap_lookup_prog(s, program_id);
    if (pidx < 0) pidx = sim_snap_push_prog(s, program_id);
    if (pidx < 0) return -1;
    (void)sim_program_retain(prog);
    trjitt_sim_program_release(s->progs[pidx].p);
    s->progs[pidx].p = prog;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_program(TrjittSimSnapshot *s,
                                                   const uint8_t program_id[32],
                                                   const uint8_t *elf,
                                                   uint64_t elf_len,
                                                   uint32_t jit_mode) {
    if (!s || !program_id || !elf || elf_len < 64ULL || s->sealed) return -1;
    TrjittSimProgram *prog = NULL;
    int rc = trjitt_sim_program_store_get(s->store, elf, elf_len, jit_mode, &prog);
    if (rc != 0) return rc;
    rc = trjitt_sim_snapshot_add_program_ref(s, program_id, prog);
    trjitt_sim_program_release(prog);
    return rc;
}

TRJITT_SIM_API int trjitt_sim_snapshot_add_alt(TrjittSimSnapshot *s,
                                               const uint8_t table_key[32],
                                               const uint8_t (*addresses)[32],
                                               uint32_t addr_count) {
    if (!s || !table_key || s->sealed || (addr_count > 0U && !addresses)) return -1;
    SimAltTable *t = (SimAltTable *)malloc(sizeof(SimAltTable) + (size_t)addr_count * 32U);
    if (!t) return -1;
    t->refs       = 1U;
    t->addr_count = addr_count;
    if (addr_count > 0U) memcpy(t->addresses, addresses, (size_t)addr_count * 32U);

    for (uint32_t i = 0U; i < s->alt_count; i++) {
        if (memcmp(s->alts[i].table_key, table_key, 32U) != 0) continue;
        SimAltTable *old = s->alts[i].t;
        s->alts[i].t = t;
        if (__atomic_sub_fetch(&old->refs, 1U, __ATOMIC_ACQ_REL) == 0U) free(old);
        return 0;
    }
    if (s->alt_count == s->alt_cap) {
        uint32_t ncap = (s->alt_cap == 0U) ? 8U : (s->alt_cap * 2U);
        SimSnapAlt *na = (SimSnapAlt *)realloc(s->alts, (size_t)ncap * sizeof(SimSnapAlt));
        if (!na) { free(t); return -1; }
        s->alts    = na;
        s->alt_cap = ncap;
    }
    SimSnapAlt *alt = &s->alts[s->alt_count++];
    memcpy(alt->table_key, table_key, 32U);
    alt->t = t;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_snapshot_set_last_valid_block_height(TrjittSimSnapshot *s,
                                                                   uint64_t height) {
    if (!s || s->sealed) return -1;
    s->last_valid_block_height = height;
    return 0;
}

/* A closed account keeps its table entry until this many have piled up and they are at least a
 * quarter of the table; the next derived snapshot then rebuilds the table without them. */
#define SIM_COMPACT_MIN_CLOSED 4096U

TRJITT_SIM_API TrjittSimSnapshot *trjitt_sim_snapshot_derive_delta(
    const TrjittSimSnapshot *parent, const TrjittSimAccountUpdate *changed, size_t count) {
    if (!parent || !parent->sealed || (count > 0U && !changed) || count > (UINT32_MAX >> 2)) return NULL;
    for (size_t i = 0U; i < count; i++) {
        if (!changed[i].pubkey || (changed[i].lamports != 0ULL &&
            (!changed[i].owner || changed[i].data_len > TRJITT_SIM_MAX_ACCOUNT_BYTES ||
             (changed[i].data_len > 0ULL && !changed[i].data)))) {
            return NULL;
        }
    }

    TrjittSimSnapshot *s = (TrjittSimSnapshot *)malloc(sizeof(*s));
    if (!s) return NULL;
    *s = *parent;       /* slot, sysvars, blockhashes, counts */
    s->sealed       = 0;
    s->pool         = NULL;
    s->accounts     = NULL;
    s->acct_rec_ids = NULL;
    s->acct_count   = 0U;
    s->pk_index     = NULL;
    s->progs        = NULL;
    s->prog_slots   = NULL;
    s->prog_count   = 0U;
    s->prog_cap     = 0U;
    s->alts         = NULL;
    s->alt_count    = 0U;
    s->alt_cap      = 0U;
    __atomic_fetch_add(&s->store->refs, 1U, __ATOMIC_RELAXED);

    /* Programs and lookup tables: one reference each. */
    if (parent->prog_count) {
        s->progs      = (SimSnapProg *)malloc((size_t)parent->prog_count * sizeof(SimSnapProg));
        s->prog_slots = (uint32_t *)malloc((size_t)parent->prog_slots_cap * sizeof(uint32_t));
        if (!s->progs || !s->prog_slots) goto fail;
        memcpy(s->progs, parent->progs, (size_t)parent->prog_count * sizeof(SimSnapProg));
        memcpy(s->prog_slots, parent->prog_slots, (size_t)parent->prog_slots_cap * sizeof(uint32_t));
        s->prog_count = s->prog_cap = parent->prog_count;
        for (uint32_t i = 0U; i < s->prog_count; i++) (void)sim_program_retain(s->progs[i].p);
    }
    if (parent->alt_count) {
        s->alts = (SimSnapAlt *)malloc((size_t)parent->alt_count * sizeof(SimSnapAlt));
        if (!s->alts) goto fail;
        memcpy(s->alts, parent->alts, (size_t)parent->alt_count * sizeof(SimSnapAlt));
        s->alt_count = s->alt_cap = parent->alt_count;
        for (uint32_t i = 0U; i < s->alt_count; i++) {
            __atomic_fetch_add(&s->alts[i].t->refs, 1U, __ATOMIC_RELAXED);
        }
    }

    /* The account table: the parent's pointers, with one more reference on each record. */
    size_t want = (size_t)parent->acct_count + count + 16U;
    if (want >= UINT32_MAX) goto fail;
    s->acct_cap     = (uint32_t)want;
    s->accounts     = (SimAcctRec **)malloc(want * sizeof(SimAcctRec *));
    s->acct_rec_ids = (uint32_t *)malloc(want * sizeof(uint32_t));
    if (!s->accounts || !s->acct_rec_ids) goto fail;

    const int compact = parent->acct_closed >= SIM_COMPACT_MIN_CLOSED &&
                        parent->acct_closed >= parent->acct_count / 4U;
    if (!compact) {
        memcpy(s->accounts, parent->accounts, (size_t)parent->acct_count * sizeof(SimAcctRec *));
        memcpy(s->acct_rec_ids, parent->acct_rec_ids, (size_t)parent->acct_count * sizeof(uint32_t));
        s->acct_count = parent->acct_count;
        __atomic_fetch_add(&parent->pk_index->refs, 1U, __ATOMIC_RELAXED);
        s->pk_index = parent->pk_index;
    } else {
        for (uint32_t i = 0U; i < parent->acct_count; i++) {
            if (parent->accounts[i]->lamports == 0ULL) continue;
            s->accounts[s->acct_count]     = parent->accounts[i];
            s->acct_rec_ids[s->acct_count] = parent->acct_rec_ids[i];
            s->acct_count++;
        }
        s->acct_closed = 0U;
        uint32_t cap = 256U;
        while (cap <= (s->acct_count + 1U) * 2U) cap *= 2U;
        if (sim_snap_rehash(s, cap) != 0) { s->acct_count = 0U; goto fail; }
    }
    s->pool = parent->pool;
    __atomic_fetch_add(&s->pool->refs, 1U, __ATOMIC_RELAXED);
    pthread_mutex_lock(&s->pool->mu);
    {
        uint32_t *rr = s->pool->rec_refs;
        for (uint32_t i = 0U; i < s->acct_count; i++) rr[s->acct_rec_ids[i]]++;
    }
    pthread_mutex_unlock(&s->pool->mu);

    /* The changed accounts. Copying their bytes happens outside the pool's lock. */
    if (count > 0U) {
        SimAcctRec **recs = (SimAcctRec **)calloc(count, sizeof(SimAcctRec *));
        int rc = recs ? 0 : -1;
        for (size_t i = 0U; i < count && rc == 0; i++) {
            const TrjittSimAccountUpdate *u = &changed[i];
            /* Zero lamports is how a closed account arrives: it owns nothing and holds nothing. */
            recs[i] = (u->lamports == 0ULL)
                ? sim_acct_rec_new(u->pubkey, SIM_SYSTEM_PROGRAM_ID, 0ULL, NULL, 0ULL, 0U, UINT64_MAX)
                : sim_acct_rec_new(u->pubkey, u->owner, u->lamports, u->data, u->data_len,
                                   u->executable, u->rent_epoch);
            if (!recs[i]) rc = -1;
        }
        size_t placed = 0U;
        if (rc == 0) {
            pthread_mutex_lock(&s->pool->mu);
            rc = sim_pool_reserve(s->pool, count);
            for (; placed < count && rc == 0; placed++) {
                SimAcctRec *dead = NULL;
                rc = sim_snap_put_rec(s, recs[placed], &dead);
                if (rc != 0) break;
                recs[placed] = dead;    /* a key listed twice: the later update wins */
            }
            pthread_mutex_unlock(&s->pool->mu);
        }
        for (size_t i = 0U; recs && i < count; i++) if (recs[i]) sim_free_la48(recs[i]);
        free(recs);
        if (rc != 0) goto fail;
    }
    return s;

fail:
    if (!s->pool) s->acct_count = 0U;   /* no references were taken */
    trjitt_sim_snapshot_free(s);
    return NULL;
}

TRJITT_SIM_API int trjitt_sim_snapshot_seal(TrjittSimSnapshot *s) {
    if (!s) return -1;
    s->sealed = 1;
    return 0;
}

TRJITT_SIM_API uint32_t trjitt_sim_snapshot_account_count(const TrjittSimSnapshot *s) {
    return s ? s->acct_count : 0U;
}

TRJITT_SIM_API uint32_t trjitt_sim_snapshot_program_count(const TrjittSimSnapshot *s) {
    return s ? s->prog_count : 0U;
}

TRJITT_SIM_API const uint8_t *trjitt_sim_snapshot_program_sha256(const TrjittSimSnapshot *s, const uint8_t program_id[32]) {
    const int32_t i = (s && program_id) ? sim_snap_lookup_prog(s, program_id) : -1;
    const uint8_t *sha = NULL;
    if (i >= 0) (void)trjitt_sim_program_elf(s->progs[i].p, NULL, &sha);
    return sha;
}

TRJITT_SIM_API int trjitt_sim_snapshot_get_account(const TrjittSimSnapshot *s,
                                                   const uint8_t pubkey[32],
                                                   TrjittSimAccountView *out_view) {
    if (!s || !pubkey || !out_view) return -1;
    int32_t idx = sim_snap_lookup_acct(s, pubkey);
    if (idx < 0) return -1;
    const SimAcctRec *a = s->accounts[idx];
    memcpy(out_view->pubkey, a->pubkey, 32U);
    memcpy(out_view->owner,  a->owner,  32U);
    out_view->lamports   = a->lamports;
    out_view->data_len   = a->data_len;
    out_view->rent_epoch = a->rent_epoch;
    out_view->executable = a->executable;
    out_view->data       = a->data;
    return 0;
}

TRJITT_SIM_API void trjitt_sim_snapshot_find_accounts(const TrjittSimSnapshot *s,
                                                      const uint8_t *const *pubkeys, size_t n,
                                                      TrjittSimAccountRef *out) {
    enum { GROUP = 32 };
    const SimPkIndex *ix = s ? s->pk_index : NULL;
    for (size_t at = 0U; at < n; at += GROUP) {
        const size_t m = (n - at < GROUP) ? n - at : GROUP;
        uint32_t slot[GROUP], idx[GROUP];
        for (size_t k = 0U; k < m && ix; k++) {
            slot[k] = (uint32_t)sim_hash_pubkey(pubkeys[at + k]) & (ix->cap - 1U);
            __builtin_prefetch(&ix->slots[slot[k]]);
        }
        for (size_t k = 0U; k < m && ix; k++) {
            idx[k] = ix->slots[slot[k]];
            if (idx[k] != UINT32_MAX) __builtin_prefetch(&s->accounts[idx[k]]);
        }
        for (size_t k = 0U; k < m && ix; k++) {
            if (idx[k] == UINT32_MAX) continue;
            const char *r = (const char *)s->accounts[idx[k]];
            __builtin_prefetch(r); __builtin_prefetch(r + 64); __builtin_prefetch(r + 128); __builtin_prefetch(r + 256);
        }
        for (size_t k = 0U; k < m; k++) {
            TrjittSimAccountRef *o = &out[at + k];
            const SimAcctRec *a = NULL;
            while (ix && idx[k] != UINT32_MAX) {
                a = s->accounts[idx[k]];
                if (memcmp(a->pubkey, pubkeys[at + k], 32U) == 0) break;
                a = NULL;
                slot[k] = (slot[k] + 1U) & (ix->cap - 1U);
                idx[k] = ix->slots[slot[k]];
            }
            if (!a) { memset(o, 0, sizeof(*o)); continue; }
            o->owner = a->owner; o->data = a->data;
            o->lamports = a->lamports; o->data_len = a->data_len; o->rent_epoch = a->rent_epoch;
            o->executable = a->executable;
        }
    }
}

/* ============================================================================
 * 3. Live Mainnet Fixture Loader (`285.bin`, `fee.bin`, `tx40.bin`, `tx49.bin`, etc.)
 * ============================================================================ */

static uint8_t *sim_read_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(f); return NULL; }
    if (fread(buf, 1U, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

#define SIM_FIXTURE_MAX_IXS 64U

typedef struct SimFixtureBacking {
    uint8_t            (*accts)[32];
    TrjittSimCompiledIx *ixs;
    uint8_t             *acct_idx_pool;
    uint8_t             *data_pool;
} SimFixtureBacking;

TRJITT_SIM_API int trjitt_sim_load_live_fixture(const char *fixture_bin_path,
                                                const char *elf_dir_path,
                                                uint32_t jit_mode,
                                                TrjittSimLoadedFixture *out_fix) {
    if (!fixture_bin_path || !elf_dir_path || !out_fix) return -1;
    memset(out_fix, 0, sizeof(*out_fix));

    size_t flen = 0U;
    uint8_t *buf = sim_read_file(fixture_bin_path, &flen);
    if (!buf || flen < 164U) { free(buf); return -1; }

    uint32_t n_progs     = sim_rd32_le(buf + 0);
    uint32_t n_accts     = sim_rd32_le(buf + 4);
    uint32_t state_bytes = sim_rd32_le(buf + 8);
    uint32_t budget      = sim_rd32_le(buf + 12);
    uint32_t expected_cu = sim_rd32_le(buf + 16);

    size_t bank_off = 164U + (size_t)n_progs * 32U;
    if (n_progs == 0U || n_progs >= 253U || n_accts > TRJITT_SIM_MAX_TX_ACCOUNTS - 4U ||
        state_bytes < n_accts * 96U ||
        bank_off + (size_t)state_bytes > flen) {
        free(buf);
        return -2;
    }
    /* One record per instruction: 288 bytes, or the larger multiple in its third word */
    const uint8_t *recs[SIM_FIXTURE_MAX_IXS];
    uint32_t n_stages = 0U;
    for (size_t at = bank_off + (size_t)state_bytes; at < flen;) {
        const uint8_t *r = buf + at;
        uint32_t size = (flen - at >= 288U) ? sim_rd32_le(r + 8) : 0U;
        if (size == UINT32_MAX) size = 288U;
        if (size == 0U || size % 288U != 0U || size > flen - at || n_stages == SIM_FIXTURE_MAX_IXS ||
            sim_rd32_le(r + 4) > TRJITT_SIM_MAX_IX_ACCOUNTS || sim_rd32_le(r + 12) > size ||
            40ULL + 4ULL * sim_rd32_le(r + 4) + sim_rd32_le(r + 12) > size ||
            (sim_rd32_le(r) >= n_progs && sim_rd32_le(r) != 253U && sim_rd32_le(r) != 254U)) {
            free(buf);
            return -2;
        }
        recs[n_stages++] = r;
        at += size;
    }
    if (n_stages == 0U) { free(buf); return -2; }
#define SIM_FIXTURE_END(r) (sim_rd32_le((r) + 8) == UINT32_MAX ? 288U : sim_rd32_le((r) + 8))

    TrjittSimClock clk;
    clk.slot                  = sim_rd64_le(buf + 20);
    clk.epoch_start_timestamp = (int64_t)sim_rd64_le(buf + 28);
    clk.epoch                 = sim_rd64_le(buf + 36);
    clk.leader_schedule_epoch = sim_rd64_le(buf + 44);
    clk.unix_timestamp        = (int64_t)sim_rd64_le(buf + 52);

    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(clk.slot, clk.slot + 150ULL);
    if (!snap) { free(buf); return -1; }
    (void)trjitt_sim_snapshot_set_clock(snap, &clk);

    /* Rent (17 bytes) and epoch schedule (33) of the fixture's sysvar block, as values: the raw bytes are made
     * from them again whenever a sysvar is set, in snapshots derived from this one too */
    TrjittSimRent rent;
    rent.lamports_per_byte_year = sim_rd64_le(buf + 68);
    memcpy(&rent.exemption_threshold, buf + 76, 8U);
    rent.burn_percent           = buf[84];
    TrjittSimEpochSchedule es;
    es.slots_per_epoch             = sim_rd64_le(buf + 116);
    es.leader_schedule_slot_offset = sim_rd64_le(buf + 124);
    es.warmup                      = buf[132];
    es.first_normal_epoch          = sim_rd64_le(buf + 133);
    es.first_normal_slot           = sim_rd64_le(buf + 141);
    (void)trjitt_sim_snapshot_set_rent(snap, &rent);
    (void)trjitt_sim_snapshot_set_epoch_schedule(snap, &es);

    /* Load all referenced sBPF ELFs (`<elf_dir_path>/<base58>.so`) */
    for (uint32_t p = 0U; p < n_progs; p++) {
        const uint8_t *pk = buf + 164U + (size_t)p * 32U;
        char b58[45], path[1024];
        trjitt_sim_base58_encode32(pk, b58);
        snprintf(path, sizeof(path), "%s/%s.so", elf_dir_path, b58);
        size_t elen = 0U;
        uint8_t *elf = sim_read_file(path, &elen);
        if (!elf) {
            snprintf(path, sizeof(path), "%s/elf/%s.so", elf_dir_path, b58);
            elf = sim_read_file(path, &elen);
        }
        if (!elf) {
            trjitt_sim_snapshot_free(snap);
            free(buf);
            return -3;
        }
        int prc = trjitt_sim_snapshot_add_program(snap, pk, elf, (uint64_t)elen, jit_mode);
        free(elf);
        if (prc != 0) {
            trjitt_sim_snapshot_free(snap);
            free(buf);
            return -4;
        }
    }

    /* Dedicated funded fee payer `[77; 32]` matching `cpu/main.rs` so snapshot signer balances stay exact */
    uint8_t payer_pk[32];
    memset(payer_pk, 77, 32U);
    (void)trjitt_sim_snapshot_add_account(snap, payer_pk, SIM_SYSTEM_PROGRAM_ID,
                                          1000000000ULL, NULL, 0ULL, 0U, UINT64_MAX);

    const uint8_t *bank = buf + bank_off;
    for (uint32_t i = 0U; i < n_accts; i++) {
        const uint8_t *h = bank + (size_t)i * 96U;
        uint64_t lamports = sim_rd64_le(h + 64);
        uint32_t dlen     = sim_rd32_le(h + 72);
        uint32_t exec_fl  = sim_rd32_le(h + 76);
        uint32_t off_w    = sim_rd32_le(h + 80);
        if ((size_t)off_w * 4U + (size_t)dlen > (size_t)state_bytes) {
            trjitt_sim_snapshot_free(snap);
            free(buf);
            return -2;
        }
        /* Preserve exact account payload & length even on executable program accounts
         * (e.g. BPFLoader2 `Memo` 74,800 B = 299 CU SIMD-0339 CPI serialization cost!) */
        (void)trjitt_sim_snapshot_add_account(snap, h + 0, h + 32, lamports,
                                              bank + (size_t)off_w * 4U, (uint64_t)dlen,
                                              exec_fl ? 1U : 0U, UINT64_MAX);
        /* Its first entry is the hash a nonce advances to. */
        if (dlen >= 48U && memcmp(h, SIM_SYSVAR_RECENT_BLOCKHASHES_ID, 32U) == 0) {
            (void)trjitt_sim_snapshot_add_blockhash(snap, bank + (size_t)off_w * 4U + 8U);
        }
    }

    /* Inspect packet stages to build a canonical Solana message account order:
     *   [0: payer (writable signer)]
     *   [other writable signers]
     *   [readonly signers]
     *   [writable non-signers]
     *   [readonly non-signers + invoked programs + ComputeBudget if budget != 200k/heap != 32k] */
    uint32_t req_heap = sim_rd32_le(recs[0] + SIM_FIXTURE_END(recs[0]) - 4U);
    int has_cb_ix = 0;
    for (uint32_t s = 0U; s < n_stages; s++) {
        if (sim_rd32_le(recs[s]) == 253U) has_cb_ix = 1;
    }
    uint32_t extra_cb_ixs = 0U;
    if (!has_cb_ix) {
        if (budget != 200000U * n_stages) extra_cb_ixs++;
        if (req_heap > 32768U) extra_cb_ixs++;
    }

    uint8_t cand_keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    uint8_t cand_sig[TRJITT_SIM_MAX_TX_ACCOUNTS], cand_wr[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint32_t n_cand = 0U;
    memset(cand_sig, 0, sizeof(cand_sig));
    memset(cand_wr,  0, sizeof(cand_wr));

    /* Slot 0 = fee payer */
    memcpy(cand_keys[0], payer_pk, 32U);
    cand_sig[0] = 1U;
    cand_wr[0]  = 1U;
    n_cand      = 1U;

    /* Helper macro-like loop to merge account flags */
    for (uint32_t s = 0U; s < n_stages; s++) {
        const uint8_t *pkt = recs[s];
        uint32_t prog_sel = sim_rd32_le(pkt + 0);
        uint32_t nm       = sim_rd32_le(pkt + 4);
        const uint8_t *pid = (prog_sel == 253U) ? SIM_COMPUTE_BUDGET_ID
                           : (prog_sel == 254U) ? SIM_SYSTEM_PROGRAM_ID
                           : (buf + 164U + (size_t)prog_sel * 32U);
        int found_p = -1;
        for (uint32_t c = 0U; c < n_cand; c++) {
            if (memcmp(cand_keys[c], pid, 32U) == 0) { found_p = (int)c; break; }
        }
        if (found_p < 0 && n_cand < TRJITT_SIM_MAX_TX_ACCOUNTS) {
            memcpy(cand_keys[n_cand], pid, 32U);
            n_cand++;
        }
        for (uint32_t m = 0U; m < nm; m++) {
            uint32_t mv = sim_rd32_le(pkt + 32U + m * 4U);
            uint32_t bi = mv & 0xFFFFFFU;
            if (bi >= n_accts) { trjitt_sim_snapshot_free(snap); free(buf); return -2; }
            const uint8_t *ak = bank + (size_t)bi * 96U;
            uint8_t is_wr  = (mv & (1U << 24)) ? 1U : 0U;
            uint8_t is_sig = (mv & (2U << 24)) ? 1U : 0U;
            int found = -1;
            for (uint32_t c = 0U; c < n_cand; c++) {
                if (memcmp(cand_keys[c], ak, 32U) == 0) { found = (int)c; break; }
            }
            if (found >= 0) {
                cand_wr[found]  |= is_wr;
                cand_sig[found] |= is_sig;
            } else if (n_cand < TRJITT_SIM_MAX_TX_ACCOUNTS) {
                memcpy(cand_keys[n_cand], ak, 32U);
                cand_wr[n_cand]  = is_wr;
                cand_sig[n_cand] = is_sig;
                n_cand++;
            }
        }
    }
    if (extra_cb_ixs > 0U) {
        int found_cb = -1;
        for (uint32_t c = 0U; c < n_cand; c++) {
            if (memcmp(cand_keys[c], SIM_COMPUTE_BUDGET_ID, 32U) == 0) { found_cb = (int)c; break; }
        }
        if (found_cb < 0 && n_cand < TRJITT_SIM_MAX_TX_ACCOUNTS) {
            memcpy(cand_keys[n_cand++], SIM_COMPUTE_BUDGET_ID, 32U);
        }
    }

    /* Partition accounts into the 4 canonical Solana header buckets */
    SimFixtureBacking *bk = (SimFixtureBacking *)calloc(1, sizeof(SimFixtureBacking));
    uint32_t total_ixs = n_stages + extra_cb_ixs;
    bk->accts         = (uint8_t (*)[32])calloc(n_cand, 32U);
    bk->ixs           = (TrjittSimCompiledIx *)calloc(total_ixs, sizeof(TrjittSimCompiledIx));
    bk->acct_idx_pool = (uint8_t *)calloc((size_t)total_ixs * TRJITT_SIM_MAX_IX_ACCOUNTS, 1U);
    bk->data_pool     = (uint8_t *)calloc(flen + 16U, 1U);

    uint32_t out_n = 0U;
    uint8_t n_req_sig = 0U, n_ro_sig = 0U, n_ro_unsig = 0U;
    for (int bucket = 0; bucket < 4; bucket++) {
        for (uint32_t c = 0U; c < n_cand; c++) {
            int b = cand_sig[c] ? (cand_wr[c] ? 0 : 1) : (cand_wr[c] ? 2 : 3);
            if (b != bucket) continue;
            memcpy(bk->accts[out_n++], cand_keys[c], 32U);
            if (bucket == 0) n_req_sig++;
            else if (bucket == 1) { n_req_sig++; n_ro_sig++; }
            else if (bucket == 3) n_ro_unsig++;
        }
    }

    /* Emit packet instructions FIRST (so ix 0 is the target swap for `TrjittSimQuotePatch`),
     * followed by any synthesized ComputeBudget instructions (Agave pre-scans ComputeBudget
     * across ALL message instructions before executing ix 0!). */
    uint32_t ix_pos = 0U;
    size_t idx_off = 0U, dat_off = 0U;
    for (uint32_t s = 0U; s < n_stages; s++) {
        const uint8_t *pkt = recs[s];
        uint32_t prog_sel = sim_rd32_le(pkt + 0);
        uint32_t nm       = sim_rd32_le(pkt + 4);
        uint32_t dlen     = sim_rd32_le(pkt + 12);
        const uint8_t *pid = (prog_sel == 253U) ? SIM_COMPUTE_BUDGET_ID
                           : (prog_sel == 254U) ? SIM_SYSTEM_PROGRAM_ID
                           : (buf + 164U + (size_t)prog_sel * 32U);
        uint8_t pid_idx = 0U;
        for (uint32_t c = 0U; c < out_n; c++) {
            if (memcmp(bk->accts[c], pid, 32U) == 0) { pid_idx = (uint8_t)c; break; }
        }
        uint8_t *ix_accts = bk->acct_idx_pool + idx_off;
        idx_off += nm;
        for (uint32_t m = 0U; m < nm; m++) {
            uint32_t mv = sim_rd32_le(pkt + 32U + m * 4U);
            const uint8_t *ak = bank + (size_t)(mv & 0xFFFFFFU) * 96U;
            for (uint32_t c = 0U; c < out_n; c++) {
                if (memcmp(bk->accts[c], ak, 32U) == 0) { ix_accts[m] = (uint8_t)c; break; }
            }
        }
        uint32_t width = ((dlen + 3U) & ~3U);
        if (width < 88U) width = 88U;
        const uint8_t *src_data = pkt + (SIM_FIXTURE_END(pkt) - 8U - width);
        uint8_t *dst_data = bk->data_pool + dat_off;
        memcpy(dst_data, src_data, dlen);
        dat_off += dlen;

        bk->ixs[ix_pos].program_id_index = pid_idx;
        bk->ixs[ix_pos].accounts         = ix_accts;
        bk->ixs[ix_pos].accounts_len     = nm;
        bk->ixs[ix_pos].data             = dst_data;
        bk->ixs[ix_pos].data_len         = dlen;
        ix_pos++;
    }

    if (extra_cb_ixs > 0U) {
        uint8_t cb_idx = 0U;
        for (uint32_t c = 0U; c < out_n; c++) {
            if (memcmp(bk->accts[c], SIM_COMPUTE_BUDGET_ID, 32U) == 0) { cb_idx = (uint8_t)c; break; }
        }
        /* Compensate for the 150 CU per synthesized ComputeBudget instruction so total
         * budget matches `LiteSVM` (`cpu/main.rs` sets default/tx budget = `hdr.budget`). */
        uint32_t adj_budget = budget + 150U * extra_cb_ixs;
        if (!has_cb_ix && budget != 200000U * n_stages) {
            uint8_t *d = bk->data_pool + dat_off;
            d[0] = 2U; /* SetComputeUnitLimit */
            sim_wr32_le(d + 1, adj_budget);
            dat_off += 5U;
            bk->ixs[ix_pos++] = (TrjittSimCompiledIx){ cb_idx, NULL, 0U, d, 5U };
        }
        if (!has_cb_ix && req_heap > 32768U) {
            uint8_t *d = bk->data_pool + dat_off;
            d[0] = 1U; /* RequestHeapFrame */
            sim_wr32_le(d + 1, req_heap);
            dat_off += 5U;
            bk->ixs[ix_pos++] = (TrjittSimCompiledIx){ cb_idx, NULL, 0U, d, 5U };
        }
    }

    (void)trjitt_sim_snapshot_seal(snap);
    out_fix->snapshot                       = snap;
    out_fix->expected_cu                    = (extra_cb_ixs > 0U && expected_cu > 0U)
                                                  ? (expected_cu + 150U * extra_cb_ixs)
                                                  : expected_cu;
    /* Keep exact un-padded expected_cu accessible if caller sets default_cu_limit = budget! */
    if (extra_cb_ixs == 1U && req_heap <= 32768U) {
        ix_pos--;
        out_fix->expected_cu = expected_cu;
    }
    out_fix->default_cu_limit               = budget;
    memcpy(out_fix->payer_pubkey, payer_pk, 32U);
    out_fix->tx.num_required_signatures     = n_req_sig;
    out_fix->tx.num_readonly_signed         = n_ro_sig;
    out_fix->tx.num_readonly_unsigned       = n_ro_unsig;
    out_fix->tx.static_accounts_len         = (uint8_t)out_n;
    out_fix->tx.static_accounts             = (const uint8_t (*)[32])bk->accts;
    memcpy(out_fix->tx.recent_blockhash, snap->blockhashes[0], 32U);
    out_fix->tx.instructions                = bk->ixs;
    out_fix->tx.instructions_len            = ix_pos;
    out_fix->owned_backing                  = bk;

    free(buf);
    return 0;
}

TRJITT_SIM_API void trjitt_sim_loaded_fixture_free(TrjittSimLoadedFixture *fix) {
    if (!fix) return;
    if (fix->snapshot) trjitt_sim_snapshot_free(fix->snapshot);
    if (fix->owned_backing) {
        SimFixtureBacking *bk = (SimFixtureBacking *)fix->owned_backing;
        free(bk->accts);
        free(bk->ixs);
        free(bk->acct_idx_pool);
        free(bk->data_pool);
        free(bk);
    }
    memset(fix, 0, sizeof(*fix));
}

/* ============================================================================
 * 4. Per-Thread `64 B` Sparse-CoW Worker (`O(1)` `< 30 ns` `sim_epoch++` Reset!)
 * ============================================================================ */

#define SIM_META_HASH_CAP  1024U  /* Power of 2: open-addressed per-epoch account metadata overlay */
#define SIM_META_LIVE_MAX  768U   /* Live entries per epoch before the overlay reports capacity */
#define SIM_COW_HASH_CAP   8192U  /* Power of 2: open-addressed 64B dirty-line index */
#define SIM_COW_ARENA_CAP  4096U  /* 4096 x 64B = 256 KiB L2-resident CoW dirty-line arena */
#define SIM_COW_ACCT_CAP   1024U  /* Power of 2: per-epoch accounts that own dirty lines */
#define SIM_COW_ACCT_MAX   768U
#define SIM_MAX_UNDO_CAP   8192U
#define SIM_MAX_EXT_REGS   512U
#define SIM_COW_NONE       UINT32_MAX
#define SIM_PDA_CACHE_CAP  1024U  /* Power of 2: remembered "is this hash off the curve" answers */
#define SIM_PDA_MEMO_CAP        256U  /* Power of 2: remembered program-address derivations */
#define SIM_PDA_MEMO_MAX_SEEDS  8U
#define SIM_PDA_MEMO_MAX_BYTES  128U
#define SIM_PDA_MEMO_FIND       1U    /* `bump` 1..255, or 0 when no bump gives an address */
#define SIM_PDA_MEMO_CREATE     2U    /* `bump` 1 when the hash is an address, 0 when it is a curve point */

/* Everything a program-address derivation depends on. Unused bytes are zero, so two keys are
 * equal exactly when their bytes are. */
typedef struct SimPdaKey {
    uint8_t program_id[32];
    uint8_t seeds[SIM_PDA_MEMO_MAX_BYTES];     /* seed bytes, concatenated */
    uint8_t seed_lens[SIM_PDA_MEMO_MAX_SEEDS];
    uint8_t seeds_cnt;
    uint8_t seeds_total;
    uint8_t kind;                              /* SIM_PDA_MEMO_*; 0 marks an empty slot */
    uint8_t pad[5];
} SimPdaKey;

typedef struct SimPdaMemo {
    SimPdaKey key;
    uint8_t   addr[32];
    uint8_t   bump;
    uint8_t   pad[7];
} SimPdaMemo;

/* Dynamic resolved account slot for the active transaction / bundle */
typedef struct SimMetaEntry {
    uint64_t epoch;
    uint32_t acct_key_id; /* 0..snap->acct_count-1, or 0x80000000|dyn_id for new accounts */
    uint8_t  pubkey[32];
    uint8_t  owner[32];
    uint64_t lamports;
    uint64_t data_len;
    uint64_t rent_epoch;
    uint8_t  executable;
} SimMetaEntry;

typedef struct SimCowHashEntry {
    uint64_t epoch;
    uint64_t key;        /* ((uint64_t)acct_key_id << 32) | line_idx */
    uint32_t arena_slot; /* Index in `worker->cow_lines[][64]` */
    uint32_t pad;
} SimCowHashEntry;

/* Per-epoch head of one account's dirty lines, kept sorted by line index so a frame's
 * region table is rebuilt in time proportional to the lines that are dirty. */
typedef struct SimCowAcct {
    uint64_t epoch;
    uint32_t acct_key_id;
    uint32_t head;  /* arena slot of the lowest dirty line, SIM_COW_NONE when empty */
    uint32_t tail;  /* arena slot of the highest dirty line */
    uint32_t count;
} SimCowAcct;

typedef enum SimUndoKind {
    SIM_UNDO_META_NEW = 1,
    SIM_UNDO_META_MOD = 2,
    SIM_UNDO_COW_NEW  = 3,
    SIM_UNDO_COW_LINE = 4
} SimUndoKind;

typedef struct SimUndoEntry {
    uint8_t         kind;
    uint32_t        slot;
    SimMetaEntry    prev_meta;
    SimCowHashEntry prev_cow;
    uint8_t         prev_bytes[64];
} SimUndoEntry;

/* Per-instruction account binding inside a CPI frame */
typedef struct SimIxAcctSlot {
    uint32_t acct_key_id;
    uint8_t  tx_acct_idx;
    uint8_t  is_signer;
    uint8_t  is_writable;
    uint8_t  executable;
    uint8_t  is_dup;
    uint8_t  dup_of;
    uint8_t  caller_slot; /* Slot in parent frame when depth > 1 */
    uint8_t  pad;
    uint64_t vm_base;
    uint64_t payload_va;
    uint64_t payload_cap;
    uint64_t entry_lamports;
    uint64_t snap_lamports;
    uint64_t entry_len;
    uint64_t snap_len;
    uint8_t  snap_owner[32];
    uint64_t parent_len_va; /* Guest vaddr in parent frame where resized length is written back */
    uint8_t  pubkey[32];
    uint8_t  staged;        /* payload lives in the frame image (else mapped copy-on-write) */
    uint8_t  pad_open;      /* staged: the growth window behind the data may be stored to */
    const SimAcctRec *clean_rec; /* staged: the image equals this snapshot record, as last compared */
    uint8_t  data_changed;  /* this frame, or a callee, changed the account's data or length */
    /* Serialized pieces of this account inside the frame image: */
    uint8_t *abi_hdr;       /* 88 B header, or the 8 B duplicate marker when `is_dup` */
    uint8_t *img_data;      /* staged payload (`payload_cap` bytes), NULL when mapped */
    uint8_t *rent_buf;      /* 8 B rent epoch */
} SimIxAcctSlot;

#define SIM_STREAK_MIN 3U

typedef struct SimCallFrame {
    uint32_t        depth;           /* 1 .. 9 */
    uint32_t        outer_ix_index;
    TrjittSimProgram *prog;          /* NULL for a builtin (or a program the snapshot lacks) */
    const SimSnapProg *prog_entry;   /* its table entry (id in base58) */
    uint8_t         program_id[32];
    uint32_t        n_accts;
    SimIxAcctSlot   accts[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t        *trailer_buf;     /* inside `image` */
    uint32_t        image_len;       /* bytes of `image` this frame's layout uses; the rest are zero */
    uint32_t        small_mem;       /* memory syscalls the native leaf would have served */
    uint32_t        n_mapped;        /* accounts mapped rather than staged */
    uint32_t        n_closed_pads;   /* growth windows closed at entry */
    uint32_t        mapped_max;      /* data length of the longest mapped account */
    uint32_t        mapped_bytes;    /* data bytes of the mapped accounts, saturating */
    uint8_t         streak;          /* runs in a row of the same program with as many accounts */
    uint8_t         clean_known;     /* the last run ended well: `clean_rec` of its slots holds */
    uint64_t        trailer_va;
    uint64_t        trailer_len;
    uint64_t        ix_data_va;
    uint64_t        heap_bump;
    uint32_t        stack_dirty_len; /* bytes of `stack_mem` a run may have written (64 B multiple) */
    uint32_t        heap_dirty_len;  /* bytes of `heap_mem` a run may have written */
    uint32_t        stack_win;       /* store window of the current run */
    uint32_t        heap_win;        /* heap bytes the current run may store to (0 or the heap size) */
    uint32_t        n_signers_pda;
    uint8_t         signers_pda[16][32];
    TrjittExtRegion ext_regs[SIM_MAX_EXT_REGS];
    uint32_t        ext_reg_count;
    uint64_t        flat_len;        /* leading input bytes contiguous in `image` */
    TrjittHostCtx   host;            /* `host.host_data` is the worker */
    void           *host_sp;         /* the host's stack while native code runs on `jstack` */
    trjitt_host_syscall_cb_t host_cb; /* what its callbacks reach there */
    uint32_t        jstack_filled;
    uint8_t         jstack[SIM_JSTACK_BYTES]   __attribute__((aligned(64)));
    uint8_t         image[SIM_IMAGE_BYTES]     __attribute__((aligned(64)));
    uint8_t         stack_mem[SIM_STACK_BYTES] __attribute__((aligned(64)));
    uint8_t         heap_mem[SIM_HEAP_BYTES]   __attribute__((aligned(64)));
} SimCallFrame;

/* A transaction after validation: the one form every gear executes. Nothing downstream reads a
 * length, an index or a ComputeBudget field from the message without it having been checked
 * here (`sim_parse_tx`). */
typedef struct SimParsedTx {
    uint32_t n_accts;                       /* static accounts, then lookup-table accounts */
    uint32_t n_sigs;
    uint32_t heap_bytes;                    /* 32..256 KiB in 1 KiB steps */
    uint32_t cu_limit;                      /* at most 1,400,000 */
    uint32_t root_depth;                    /* stack height of the instructions: 1, but for a TRJITT_SIM_HOST_CALL */
    uint64_t cu_price_micro;
    uint8_t  keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    uint32_t snap_ids[TRJITT_SIM_MAX_TX_ACCOUNTS]; /* snapshot account, or SIM_COW_NONE */
    uint8_t  sig[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t  wr[TRJITT_SIM_MAX_TX_ACCOUNTS];
} SimParsedTx;

struct TrjittSimWorker {
    const TrjittSimSnapshot *snap;
    uint64_t                 sim_epoch;

    /* Epoch-tagged `64 B` Sparse-CoW hash & L2-resident 64B dirty-line arena */
    SimMetaEntry    meta_hash[SIM_META_HASH_CAP];
    SimCowHashEntry cow_hash[SIM_COW_HASH_CAP];
    uint8_t         cow_lines[SIM_COW_ARENA_CAP][64] __attribute__((aligned(64)));
    SimCowAcct      cow_accts[SIM_COW_ACCT_CAP];
    uint32_t        cow_line_no[SIM_COW_ARENA_CAP]; /* line index of each arena slot */
    uint32_t        cow_next[SIM_COW_ARENA_CAP];    /* next higher dirty line of the same account */
    uint32_t        cow_prev[SIM_COW_ARENA_CAP];
    uint16_t        cow_owner[SIM_COW_ARENA_CAP];   /* slot in `cow_accts` */
    uint32_t        cow_lines_used;
    uint32_t        cow_acct_live;
    uint32_t        meta_live;
    uint32_t        dirty_acct_count;
    uint32_t        dyn_acct_next;
    uint32_t        overlay_full;   /* set when a table or the line arena ran out this epoch */
    uint32_t        engine_fail;    /* set when native code could not be run at all this epoch */

    /* LIFO Undo Log for atomic intra-tx & failed-bundle-tx rollback */
    SimUndoEntry   *undo_log;
    uint32_t        undo_count;
    uint32_t        undo_cap;
    int             record_undo;

    /* Active transaction execution state */
    uint32_t        cur_depth;       /* 0 when outside VM, 1..9 inside VM/CPI */
    uint32_t        root_depth;      /* of the message's own instructions */
    uint32_t        is_simd_mode;    /* 1 when running inside `trjitt_simd_exec_batch` */
    uint32_t        tx_heap_size;
    int64_t         tx_cu_remaining;
    uint64_t        tx_cu_limit;
    int64_t         tx_resize_delta; /* net change of all account lengths so far in this tx */
    uint32_t        pending_ix_err;
    uint32_t        pending_custom_code;
    int             commit_rc;       /* the last committed frame's `sim_commit_frame_changes` */
    uint32_t        stack_win_miss;  /* a host-side write landed past the frame's stack store window */
    uint32_t        heap_win_miss;   /* a host-side write landed on a heap the frame holds read-only */

    /* Resolved transaction accounts for the currently executing tx */
    uint32_t        tx_acct_ids[TRJITT_SIM_MAX_TX_ACCOUNTS];
    SimParsedTx     parsed;          /* for transactions that arrive one at a time */

    /* Observables collector pointers (bound to active `TrjittSimResult`) */
    TrjittSimResult *active_res;
    uint8_t          collect_logs;
    uint8_t          collect_inner_ixs;
    uint8_t          collect_return_data;
    size_t           log_buf_used;
    uint32_t         inner_ix_cap;

    uint8_t          pda_cache_key[SIM_PDA_CACHE_CAP][32];
    uint8_t          pda_cache_val[SIM_PDA_CACHE_CAP]; /* 0 empty, 1 off curve, 2 on curve */
    SimPdaMemo       pda_memo[SIM_PDA_MEMO_CAP];       /* direct mapped by `sim_pda_key_hash` */
    uint64_t         pda_memo_hits;                    /* derivations answered from `pda_memo` */

    /* Pre-allocated CPI frame stack (depths 1..9 => zero malloc during CPI!) */
    SimCallFrame    frames[TRJITT_SIM_MAX_CPI_DEPTH];

    /* `trjitt_sim_transaction_blind`: what is hidden, by position in the transaction */
    const TrjittSimHole *holes;
    uint32_t             n_holes;
    uint32_t             saw_hole;   /* an access found no memory, or a builtin looked at an account with a hole */

    TrjittSimExecHooks hooks;        /* all NULL unless `trjitt_sim_worker_set_exec_hooks` */
    TrjittSimFrameAcct (*hook_accts)[TRJITT_SIM_MAX_IX_ACCOUNTS]; /* one table per depth, with hooks */
};

static void sim_worker_hard_clear_epochs(TrjittSimWorker *w) {
    for (uint32_t i = 0U; i < SIM_META_HASH_CAP; i++) w->meta_hash[i].epoch = 0ULL;
    for (uint32_t i = 0U; i < SIM_COW_HASH_CAP; i++)  w->cow_hash[i].epoch  = 0ULL;
    for (uint32_t i = 0U; i < SIM_COW_ACCT_CAP; i++)  w->cow_accts[i].epoch = 0ULL;
    w->sim_epoch = 1ULL;
}

TRJITT_SIM_API TrjittSimWorker *trjitt_sim_worker_new(const TrjittSimSnapshot *snap) {
    if (!sim_zero_page_ready()) return NULL;
    TrjittSimWorker *w = (TrjittSimWorker *)sim_alloc_la48(sizeof(TrjittSimWorker), 1);
    if (!w) return NULL;
    w->snap      = snap;
    w->sim_epoch = 1ULL;
    w->undo_cap  = SIM_MAX_UNDO_CAP;
    w->undo_log  = (SimUndoEntry *)malloc((size_t)w->undo_cap * sizeof(SimUndoEntry));
    if (!w->undo_log) {
        sim_free_la48(w);
        return NULL;
    }
    return w;
}

TRJITT_SIM_API void trjitt_sim_worker_free(TrjittSimWorker *w) {
    if (!w) return;
    free(w->undo_log);
    free(w->hook_accts);
    sim_free_la48(w);
}

TRJITT_SIM_API void trjitt_sim_worker_set_exec_hooks(TrjittSimWorker *w, const TrjittSimExecHooks *hooks) {
    if (!w) return;
    if (hooks && !w->hook_accts) {
        w->hook_accts = calloc(TRJITT_SIM_MAX_CPI_DEPTH, sizeof(*w->hook_accts));
        if (!w->hook_accts) return;
    }
    if (hooks) w->hooks = *hooks;
    else memset(&w->hooks, 0, sizeof(w->hooks));
}

TRJITT_SIM_API uint64_t trjitt_sim_worker_pda_memo_hits(const TrjittSimWorker *w) {
    return w ? w->pda_memo_hits : 0ULL;
}

TRJITT_SIM_API int trjitt_sim_worker_bind_snapshot(TrjittSimWorker *w,
                                                   const TrjittSimSnapshot *snap) {
    if (!w || !snap || !snap->sealed) return -1;
    /* A record of the old snapshot may be freed and its address used again. */
    for (uint32_t d = 0U; d < TRJITT_SIM_MAX_CPI_DEPTH; d++) w->frames[d].clean_known = 0U;
    w->snap = snap;
    trjitt_sim_worker_reset(w);
    return 0;
}

/* `< 30 ns` `O(1)` Epoch Reset (`0` `free()`, `0` `memset()`)! */
TRJITT_SIM_API void trjitt_sim_worker_reset(TrjittSimWorker *w) {
    if (!w) return;
    if (__builtin_expect(++w->sim_epoch == 0ULL, 0)) {
        sim_worker_hard_clear_epochs(w);
    }
    w->cow_lines_used   = 0U;
    w->cow_acct_live    = 0U;
    w->meta_live        = 0U;
    w->dirty_acct_count = 0U;
    w->dyn_acct_next    = 0U;
    w->overlay_full     = 0U;
    w->engine_fail      = 0U;
    w->undo_count       = 0U;
}

TRJITT_SIM_API uint64_t trjitt_sim_worker_epoch(const TrjittSimWorker *w) {
    return w ? w->sim_epoch : 0ULL;
}

static inline void sim_result_reset_fast(TrjittSimResult *res) {
    res->err = (TrjittSimErr){ 0U, 0U, 0U };
    res->units_consumed            = 0ULL;
    res->fee_lamports              = 0ULL;
    res->has_replacement_blockhash = 0U;
    res->last_valid_block_height   = 0ULL;
    res->log_count                 = 0U;
    res->logs_truncated            = 0U;
    res->return_data.present       = 0U;
    res->return_data.len           = 0U;
    res->inner_ix_count            = 0U;
    res->inner_ix_cap              = 0U;
    res->inner_ixs                 = NULL;
    res->post_account_count        = 0U;
    res->post_accounts             = NULL;
    res->cow_lines_dirtied         = 0U;
    res->cow_bytes_materialized    = 0ULL;
}

TRJITT_SIM_API void trjitt_sim_result_clear(TrjittSimResult *res) {
    if (!res) return;
    if (res->inner_ixs && res->inner_ixs != res->inline_inner_ixs) {
        free(res->inner_ixs);
    }
    if (res->post_accounts) {
        for (uint32_t i = 0U; i < res->post_account_count; i++) {
            free(res->post_accounts[i].data);
        }
        free(res->post_accounts);
    }
    sim_result_reset_fast(res);
}

/* ============================================================================
 * 5. `64 B` Sparse-CoW Overlay Operations & LIFO Undo Rollback
 * ============================================================================ */

typedef struct SimUndoMark {
    uint32_t undo_pos;
    uint32_t cow_used;
    uint32_t dirty_accts;
} SimUndoMark;

static inline SimUndoMark sim_undo_mark(const TrjittSimWorker *w) {
    SimUndoMark m = { w->undo_count, w->cow_lines_used, w->dirty_acct_count };
    return m;
}

static void sim_undo_push(TrjittSimWorker *w, const SimUndoEntry *e) {
    if (!w->record_undo) return;
    if (w->undo_count == w->undo_cap) {
        uint32_t ncap = w->undo_cap * 2U;
        SimUndoEntry *nl = (SimUndoEntry *)realloc(w->undo_log, (size_t)ncap * sizeof(SimUndoEntry));
        if (!nl) {
            w->overlay_full = 1U;   /* an unlogged change: the transaction cannot be kept */
            return;
        }
        w->undo_log = nl;
        w->undo_cap = ncap;
    }
    w->undo_log[w->undo_count++] = *e;
}

/* Find the dirty-line chain of `acct_id` in this epoch (NULL when it has none). */
static inline SimCowAcct *sim_cow_acct_find(TrjittSimWorker *w, uint32_t acct_id) {
    uint32_t mask = SIM_COW_ACCT_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(acct_id) & mask;
    while (w->cow_accts[slot].epoch == w->sim_epoch) {
        if (w->cow_accts[slot].acct_key_id == acct_id) return &w->cow_accts[slot];
        slot = (slot + 1U) & mask;
    }
    return NULL;
}

static inline SimCowAcct *sim_cow_acct_get(TrjittSimWorker *w, uint32_t acct_id) {
    uint32_t mask = SIM_COW_ACCT_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(acct_id) & mask;
    while (w->cow_accts[slot].epoch == w->sim_epoch) {
        if (w->cow_accts[slot].acct_key_id == acct_id) return &w->cow_accts[slot];
        slot = (slot + 1U) & mask;
    }
    if (w->cow_acct_live >= SIM_COW_ACCT_MAX) return NULL;
    w->cow_acct_live++;
    SimCowAcct *ca = &w->cow_accts[slot];
    ca->epoch       = w->sim_epoch;
    ca->acct_key_id = acct_id;
    ca->head        = SIM_COW_NONE;
    ca->tail        = SIM_COW_NONE;
    ca->count       = 0U;
    return ca;
}

/* Link arena slot `aslot` (holding line `line_idx`) into its account's sorted chain. */
static inline void sim_cow_chain_insert(TrjittSimWorker *w, SimCowAcct *ca,
                                        uint32_t aslot, uint32_t line_idx) {
    w->cow_line_no[aslot] = line_idx;
    w->cow_owner[aslot]   = (uint16_t)(ca - w->cow_accts);
    if (ca->count == 0U) {
        w->cow_prev[aslot] = SIM_COW_NONE;
        w->cow_next[aslot] = SIM_COW_NONE;
        ca->head = ca->tail = aslot;
    } else if (line_idx > w->cow_line_no[ca->tail]) {
        w->cow_prev[aslot] = ca->tail;
        w->cow_next[aslot] = SIM_COW_NONE;
        w->cow_next[ca->tail] = aslot;
        ca->tail = aslot;
    } else {
        uint32_t at = ca->head;
        while (w->cow_line_no[at] < line_idx) at = w->cow_next[at];
        uint32_t before = w->cow_prev[at];
        w->cow_prev[aslot] = before;
        w->cow_next[aslot] = at;
        w->cow_prev[at]    = aslot;
        if (before == SIM_COW_NONE) ca->head = aslot;
        else                        w->cow_next[before] = aslot;
    }
    ca->count++;
}

static inline void sim_cow_chain_unlink(TrjittSimWorker *w, uint32_t aslot) {
    SimCowAcct *ca = &w->cow_accts[w->cow_owner[aslot]];
    uint32_t before = w->cow_prev[aslot], after = w->cow_next[aslot];
    if (before == SIM_COW_NONE) ca->head = after;
    else                        w->cow_next[before] = after;
    if (after == SIM_COW_NONE)  ca->tail = before;
    else                        w->cow_prev[after] = before;
    ca->count--;
}

static void sim_undo_rollback(TrjittSimWorker *w, SimUndoMark m) {
    while (w->undo_count > m.undo_pos) {
        const SimUndoEntry *e = &w->undo_log[--w->undo_count];
        switch ((SimUndoKind)e->kind) {
            case SIM_UNDO_META_NEW:
                w->meta_live--;
                w->meta_hash[e->slot] = e->prev_meta;
                break;
            case SIM_UNDO_META_MOD:
                w->meta_hash[e->slot] = e->prev_meta;
                break;
            case SIM_UNDO_COW_NEW:
                sim_cow_chain_unlink(w, w->cow_hash[e->slot].arena_slot);
                w->cow_hash[e->slot] = e->prev_cow;
                break;
            case SIM_UNDO_COW_LINE:
                memcpy(w->cow_lines[e->slot], e->prev_bytes, 64U);
                break;
        }
    }
    w->cow_lines_used   = m.cow_used;
    w->dirty_acct_count = m.dirty_accts;
}

/* Resolve `pubkey` to an `acct_key_id`:
 *   - `0 .. snap->acct_count - 1` if present in `snap` (`snap_id`, looked up by the parser), or
 *   - `0x80000000U | dyn_id` for freshly referenced zero-lamport accounts in the tx, or
 *   - `SIM_COW_NONE`, with `overlay_full` set, when the overlay has no entry left. */
static uint32_t sim_resolve_acct_id(TrjittSimWorker *w, const uint8_t pk[32], uint32_t snap_id) {
    if (snap_id != SIM_COW_NONE) return snap_id;

    /* Accounts created earlier in this epoch are found by their dynamic id. */
    uint32_t mask = SIM_META_HASH_CAP - 1U;
    for (uint32_t d = 0U; d < w->dyn_acct_next; d++) {
        uint32_t did = 0x80000000U | d;
        uint32_t ds  = (uint32_t)sim_mix64(did) & mask;
        while (w->meta_hash[ds].epoch == w->sim_epoch) {
            if (w->meta_hash[ds].acct_key_id == did) {
                if (memcmp(w->meta_hash[ds].pubkey, pk, 32U) == 0) return did;
                break;
            }
            ds = (ds + 1U) & mask;
        }
    }
    if (w->meta_live >= SIM_META_LIVE_MAX) {
        w->overlay_full = 1U;
        return SIM_COW_NONE;
    }
    w->meta_live++;
    uint32_t id = 0x80000000U | (w->dyn_acct_next++);
    uint32_t slot = (uint32_t)sim_mix64(id) & mask;
    while (w->meta_hash[slot].epoch == w->sim_epoch) slot = (slot + 1U) & mask;

    SimUndoEntry ue;
    memset(&ue, 0, sizeof(ue));
    ue.kind      = SIM_UNDO_META_NEW;
    ue.slot      = slot;
    ue.prev_meta = w->meta_hash[slot];
    sim_undo_push(w, &ue);

    SimMetaEntry *me = &w->meta_hash[slot];
    me->epoch       = w->sim_epoch;
    me->acct_key_id = id;
    memcpy(me->pubkey, pk, 32U);
    memset(me->owner, 0, 32U);
    me->lamports    = 0ULL;
    me->data_len    = 0ULL;
    me->rent_epoch  = UINT64_MAX;
    me->executable  = 0U;
    return id;
}

static void sim_read_acct_meta(const TrjittSimWorker *w,
                               uint32_t acct_id,
                               uint8_t out_pk[32],
                               uint8_t out_owner[32],
                               uint64_t *out_lamports,
                               uint64_t *out_len,
                               uint64_t *out_rent_epoch,
                               uint8_t *out_exec) {
    uint32_t mask = SIM_META_HASH_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(acct_id) & mask;
    while (w->meta_hash[slot].epoch == w->sim_epoch) {
        if (w->meta_hash[slot].acct_key_id == acct_id) {
            const SimMetaEntry *m = &w->meta_hash[slot];
            if (out_pk)         memcpy(out_pk, m->pubkey, 32U);
            if (out_owner)      memcpy(out_owner, m->owner, 32U);
            if (out_lamports)   *out_lamports   = m->lamports;
            if (out_len)        *out_len        = m->data_len;
            if (out_rent_epoch) *out_rent_epoch = m->rent_epoch;
            if (out_exec)       *out_exec       = m->executable;
            return;
        }
        slot = (slot + 1U) & mask;
    }
    const SimAcctRec *a = sim_snap_acct(w->snap, acct_id);
    if (out_pk)         memcpy(out_pk, a->pubkey, 32U);
    if (out_owner)      memcpy(out_owner, a->owner, 32U);
    if (out_lamports)   *out_lamports   = a->lamports;
    if (out_len)        *out_len        = a->data_len;
    if (out_rent_epoch) *out_rent_epoch = a->rent_epoch;
    if (out_exec)       *out_exec       = a->executable;
}

static SimMetaEntry *sim_ensure_acct_meta_mut(TrjittSimWorker *w, uint32_t acct_id) {
    uint32_t mask = SIM_META_HASH_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(acct_id) & mask;
    while (w->meta_hash[slot].epoch == w->sim_epoch) {
        if (w->meta_hash[slot].acct_key_id == acct_id) {
            if (w->record_undo) {
                SimUndoEntry ue;
                memset(&ue, 0, sizeof(ue));
                ue.kind      = SIM_UNDO_META_MOD;
                ue.slot      = slot;
                ue.prev_meta = w->meta_hash[slot];
                sim_undo_push(w, &ue);
            }
            return &w->meta_hash[slot];
        }
        slot = (slot + 1U) & mask;
    }
    if (w->meta_live >= SIM_META_LIVE_MAX) {
        w->overlay_full = 1U;
        return NULL;
    }
    w->meta_live++;
    SimUndoEntry ue;
    memset(&ue, 0, sizeof(ue));
    ue.kind      = SIM_UNDO_META_NEW;
    ue.slot      = slot;
    ue.prev_meta = w->meta_hash[slot];
    sim_undo_push(w, &ue);

    SimMetaEntry *m = &w->meta_hash[slot];
    const SimAcctRec *a = sim_snap_acct(w->snap, acct_id);
    m->epoch       = w->sim_epoch;
    m->acct_key_id = acct_id;
    memcpy(m->pubkey, a->pubkey, 32U);
    memcpy(m->owner,  a->owner,  32U);
    m->lamports    = a->lamports;
    m->data_len    = a->data_len;
    m->rent_epoch  = a->rent_epoch;
    m->executable  = a->executable;
    w->dirty_acct_count++;
    return m;
}

/* Lookup a `64 B` dirty CoW line `(acct_id, line_idx)` in `O(1)`. Returns NULL on clean miss. */
static inline const uint8_t *sim_cow_lookup_line(const TrjittSimWorker *w,
                                                 uint32_t acct_id,
                                                 uint32_t line_idx) {
    uint64_t key  = ((uint64_t)acct_id << 32) | (uint64_t)line_idx;
    uint32_t mask = SIM_COW_HASH_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(key) & mask;
    while (w->cow_hash[slot].epoch == w->sim_epoch) {
        if (w->cow_hash[slot].key == key) {
            return w->cow_lines[w->cow_hash[slot].arena_slot];
        }
        slot = (slot + 1U) & mask;
    }
    return NULL;
}

/* Materialize or fetch a writable `64 B` dirty CoW line `(acct_id, line_idx)`. */
static uint8_t *sim_cow_materialize_line(TrjittSimWorker *w,
                                         uint32_t acct_id,
                                         uint32_t line_idx,
                                         int record_line_undo) {
    uint64_t key  = ((uint64_t)acct_id << 32) | (uint64_t)line_idx;
    uint32_t mask = SIM_COW_HASH_CAP - 1U;
    uint32_t slot = (uint32_t)sim_mix64(key) & mask;
    while (w->cow_hash[slot].epoch == w->sim_epoch) {
        if (w->cow_hash[slot].key == key) {
            uint32_t aslot = w->cow_hash[slot].arena_slot;
            if (record_line_undo && w->record_undo) {
                SimUndoEntry ue;
                memset(&ue, 0, sizeof(ue));
                ue.kind = SIM_UNDO_COW_LINE;
                ue.slot = aslot;
                memcpy(ue.prev_bytes, w->cow_lines[aslot], 64U);
                sim_undo_push(w, &ue);
            }
            return w->cow_lines[aslot];
        }
        slot = (slot + 1U) & mask;
    }
    SimCowAcct *ca = (w->cow_lines_used < SIM_COW_ARENA_CAP) ? sim_cow_acct_get(w, acct_id) : NULL;
    if (!ca) {
        w->overlay_full = 1U;
        return NULL;
    }
    uint32_t aslot = w->cow_lines_used++;
    uint8_t *dst   = w->cow_lines[aslot];
    sim_cow_chain_insert(w, ca, aslot, line_idx);

    /* Copy initial `64 B` from immutable snapshot (or zero-fill beyond `orig_len`) */
    if ((acct_id & 0x80000000U) == 0U) {
        const SimAcctRec *sa = sim_snap_acct(w->snap, acct_id);
        uint64_t byte_off = (uint64_t)line_idx * 64ULL;
        if (byte_off < sa->data_len) {
            uint64_t avail = sa->data_len - byte_off;
            if (avail >= 64ULL) {
                memcpy(dst, sa->data + byte_off, 64U);
            } else {
                memcpy(dst, sa->data + byte_off, (size_t)avail);
                memset(dst + avail, 0, (size_t)(64ULL - avail));
            }
        } else {
            memset(dst, 0, 64U);
        }
    } else {
        memset(dst, 0, 64U);
    }

    if (w->record_undo) {
        SimUndoEntry ue;
        memset(&ue, 0, sizeof(ue));
        ue.kind     = SIM_UNDO_COW_NEW;
        ue.slot     = slot;
        ue.prev_cow = w->cow_hash[slot];
        sim_undo_push(w, &ue);
    }

    w->cow_hash[slot].epoch      = w->sim_epoch;
    w->cow_hash[slot].key        = key;
    w->cow_hash[slot].arena_slot = aslot;
    return dst;
}

/* Read `len` bytes from account `acct_id` at `offset` combining `SimBankSnapshot` + `64 B` CoW */
static void sim_cow_read_acct_bytes(const TrjittSimWorker *w,
                                    uint32_t acct_id,
                                    uint64_t offset,
                                    uint8_t *dst,
                                    size_t len) {
    const SimAcctRec *sa = ((acct_id & 0x80000000U) == 0U) ? sim_snap_acct(w->snap, acct_id) : NULL;
    size_t done = 0U;
    while (done < len) {
        uint64_t cur = offset + (uint64_t)done;
        uint32_t lidx = (uint32_t)(cur >> 6);
        size_t in_line = (size_t)(cur & 63ULL);
        size_t chunk = 64U - in_line;
        if (chunk > len - done) chunk = len - done;

        const uint8_t *dirty = sim_cow_lookup_line(w, acct_id, lidx);
        if (dirty) {
            memcpy(dst + done, dirty + in_line, chunk);
        } else if (sa && cur < sa->data_len) {
            size_t avail = (sa->data_len - cur > (uint64_t)chunk)
                               ? chunk : (size_t)(sa->data_len - cur);
            memcpy(dst + done, sa->data + cur, avail);
            if (avail < chunk) memset(dst + done + avail, 0, chunk - avail);
        } else {
            memset(dst + done, 0, chunk);
        }
        done += chunk;
    }
}

/* ============================================================================
 * 6. Zero-Clone ABIv1 `TrjittExtRegion` Table Builder & Logging Helpers
 * ============================================================================ */

static void sim_append_log(TrjittSimWorker *w, const char *fmt, ...) {
    if (!w->collect_logs || !w->active_res) return;
    TrjittSimResult *res = w->active_res;
    if (res->logs_truncated || res->log_count >= TRJITT_SIM_MAX_LOG_LINES) {
        res->logs_truncated = 1U;
        return;
    }
    char line[1024];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(line, sizeof(line), fmt, ap);
    va_end(ap);
    if (n < 0) return;
    size_t slen = (size_t)n;
    if (slen >= sizeof(line)) slen = sizeof(line) - 1U;

    if (w->log_buf_used + slen + 1U > TRJITT_SIM_MAX_LOG_BYTES) {
        static const char TRUNC[] = "Log truncated";
        if (res->log_count < TRJITT_SIM_MAX_LOG_LINES) {
            char *p = res->log_buf + w->log_buf_used;
            memcpy(p, TRUNC, sizeof(TRUNC));
            res->logs[res->log_count++] = p;
            w->log_buf_used += sizeof(TRUNC);
        }
        res->logs_truncated = 1U;
        return;
    }
    char *dst = res->log_buf + w->log_buf_used;
    memcpy(dst, line, slen + 1U);
    res->logs[res->log_count++] = dst;
    w->log_buf_used += slen + 1U;
}

/* Zero `[p, p + len)`, writing only the 64 B lines that are not already zero. */
static void sim_zero_span(uint8_t *p, size_t len) {
    size_t head = (size_t)((64U - ((uintptr_t)p & 63U)) & 63U);
    if (head > len) head = len;
    if (head) memset(p, 0, head);
    p += head;
    len -= head;
    size_t mid = len & ~(size_t)63U;
    if (mid) sim_sweep_clear(p, mid);
    if (len > mid) memset(p + mid, 0, len - mid);
}

/* The snapshot's version of the slot's account, NULL for one created since. */
static inline const SimAcctRec *sim_slot_rec(const TrjittSimWorker *w, const SimIxAcctSlot *s) {
    return ((s->acct_key_id & 0x80000000U) == 0U) ? sim_snap_acct(w->snap, s->acct_key_id) : NULL;
}

/* Copy the current bytes `[0, dlen)` of the slot's account (snapshot plus dirty lines) into
 * its staged payload. */
static void sim_stage_in(TrjittSimWorker *w, const SimIxAcctSlot *s, uint64_t dlen) {
    const SimAcctRec *sa = sim_slot_rec(w, s);
    uint64_t from_snap = (sa && sa->data_len < dlen) ? sa->data_len : (sa ? dlen : 0ULL);
    if (from_snap) memcpy(s->img_data, sa->data, (size_t)from_snap);
    if (dlen > from_snap) memset(s->img_data + from_snap, 0, (size_t)(dlen - from_snap));
    if (w->cow_lines_used == 0U) return;
    const SimCowAcct *ca = sim_cow_acct_find(w, s->acct_key_id);
    for (uint32_t node = ca ? ca->head : SIM_COW_NONE; node != SIM_COW_NONE; node = w->cow_next[node]) {
        uint64_t off = (uint64_t)w->cow_line_no[node] << 6;
        if (off >= dlen) break;
        size_t take = (dlen - off >= 64ULL) ? 64U : (size_t)(dlen - off);
        memcpy(s->img_data + off, w->cow_lines[node], take);
    }
}

/* Write the staged payload `[0, new_len)` of slot `s` back to the overlay: every 64 B line that
 * differs from the account's current bytes becomes a dirty line. A difference on an account the
 * program may not write is the instruction error Agave reports when it deserializes the input
 * buffer. Returns 0, or -1 with `pending_ix_err` set. */
static int sim_stage_flush(TrjittSimWorker *w, SimCallFrame *f, SimIxAcctSlot *s, uint64_t new_len) {
    const SimAcctRec *sa = sim_slot_rec(w, s);
    uint64_t orig_len = sa ? sa->data_len : 0ULL;
    const SimCowAcct *ca = (w->cow_lines_used != 0U) ? sim_cow_acct_find(w, s->acct_key_id) : NULL;
    uint32_t node = ca ? ca->head : SIM_COW_NONE;

    s->clean_rec = NULL;
    if (new_len == 0ULL) return 0;
    if (node == SIM_COW_NONE && new_len <= orig_len &&
        memcmp(s->img_data, sa->data, (size_t)new_len) == 0) {
        if (new_len == orig_len) s->clean_rec = sa;
        return 0;
    }

    uint16_t changed[(SIM_STAGE_MAX_INLINE + TRJITT_SIM_MAX_DATA_GROWTH + 63U) / 64U];
    uint32_t n_changed = 0U;
    uint32_t n_lines = (uint32_t)((new_len + 63ULL) >> 6);
    for (uint32_t L = 0U; L < n_lines; L++) {
        uint64_t off  = (uint64_t)L << 6;
        size_t   take = (new_len - off >= 64ULL) ? 64U : (size_t)(new_len - off);
        const uint8_t *img = s->img_data + off;
        int differs;
        if (node != SIM_COW_NONE && w->cow_line_no[node] == L) {
            differs = (memcmp(img, w->cow_lines[node], take) != 0);
            node = w->cow_next[node];
        } else {
            size_t have = (off < orig_len) ? ((orig_len - off >= (uint64_t)take) ? take : (size_t)(orig_len - off)) : 0U;
            differs = (have && memcmp(img, sa->data + off, have) != 0);
            for (size_t k = have; k < take && !differs; k++) differs = (img[k] != 0U);
        }
        if (differs) changed[n_changed++] = (uint16_t)L;
    }
    if (n_changed == 0U) return 0;

    if (!s->is_writable || s->executable) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED;
        return -1;
    }
    if (memcmp(s->snap_owner, f->program_id, 32U) != 0) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED;
        return -1;
    }
    for (uint32_t k = 0U; k < n_changed; k++) {
        uint64_t off  = (uint64_t)changed[k] << 6;
        size_t   take = (new_len - off >= 64ULL) ? 64U : (size_t)(new_len - off);
        uint8_t *dl = sim_cow_materialize_line(w, s->acct_key_id, changed[k], 1);
        if (!dl) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
            return -1;
        }
        memcpy(dl, s->img_data + off, take);
        if (take < 64U) memset(dl + take, 0, 64U - take);
    }
    s->data_changed = 1U;
    return 0;
}

/* Hand `f->ext_regs` (the frame's whole input, sorted) to native code.
 *
 * Loads use one flat window over the leading run of the image, `flat_len` bytes, whatever the
 * store rights inside it. Stores use the flat window only up to the first growth window that is
 * closed; past it they are looked up in the region table, where a closed growth window is
 * copy-on-write: a store to it calls `sim_handle_cow_fault`, which opens it. The bytes a load
 * finds through the window and through the table are the same bytes. With every growth window
 * open there is one region, no table, and the native memory leaf can serve the frame. */
static inline void sim_expose_regions(SimCallFrame *f) {
    TrjittNativeCtx *c = &f->host.native;
    c->input_ptr  = f->ext_regs[0].host_ptr;
    c->input_len  = f->flat_len;
    c->input_wptr = c->input_ptr;
    c->input_wlen = f->ext_regs[0].len;
    c->ext_regions_ptr   = (f->ext_reg_count > 1U) ? f->ext_regs : NULL;
    c->ext_regions_count = (f->ext_reg_count > 1U) ? f->ext_reg_count : 0U;
    trjitt_host_guess_regions(c);
    if (f->ext_reg_count == 1U) (void)trjitt_host_enable_inline_mem_ctx(&f->host);
}

static int sim_patch_dirty_line_region(TrjittSimWorker *w, SimCallFrame *f, const SimIxAcctSlot *s,
                                       uint32_t slot_idx, uint32_t line_idx, uint8_t *line_ptr);

/* The holes of the account in slot `s`, or 0. */
static uint32_t sim_slot_holes(const TrjittSimWorker *w, const SimIxAcctSlot *s, const TrjittSimHole **first) {
    uint32_t lo = 0U, n = 0U;
    while (lo < w->n_holes && w->holes[lo].account < s->tx_acct_idx) lo++;
    while (lo + n < w->n_holes && w->holes[lo + n].account == s->tx_acct_idx) n++;
    *first = w->holes + lo;
    return n;
}

/* Take `[lo, hi)` out of the frame's region table. */
static int sim_cut_region(TrjittSimWorker *w, SimCallFrame *f, uint64_t lo, uint64_t hi) {
    if (lo >= hi) return 0;
    if (lo - 0x400000000ULL < f->flat_len) f->flat_len = lo - 0x400000000ULL;
    for (uint32_t k = 0U; k < f->ext_reg_count; k++) {
        TrjittExtRegion *r = &f->ext_regs[k];
        const uint64_t a = r->vm_addr, e = a + r->len;
        if (e <= lo) continue;
        if (a >= hi) break;
        if (a < lo && e > hi) {
            if (f->ext_reg_count == SIM_MAX_EXT_REGS) { w->overlay_full = 1U; return -1; }
            memmove(r + 1, r, (size_t)(f->ext_reg_count - k) * sizeof(*r));
            f->ext_reg_count++;
            r[0].len = lo - a;
            r[1].vm_addr = hi; r[1].len = e - hi; r[1].host_ptr += hi - a;
            break;
        }
        if (a < lo) r->len = lo - a;
        else if (e > hi) { r->vm_addr = hi; r->len = e - hi; r->host_ptr += hi - a; }
        else {
            memmove(r, r + 1, (size_t)(f->ext_reg_count - k - 1U) * sizeof(*r));
            f->ext_reg_count--; k--;
        }
    }
    return 0;
}
static int sim_cut_holes(TrjittSimWorker *w, SimCallFrame *f) {
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        const SimIxAcctSlot *s = &f->accts[i];
        const TrjittSimHole *h;
        if (s->is_dup) continue;
        for (uint32_t n = sim_slot_holes(w, s, &h); n; n--, h++) {
            const uint64_t from = h->off, to = from + h->len;
            if (from < 8ULL && sim_cut_region(w, f, s->vm_base + 72ULL + from, s->vm_base + 72ULL + (to < 8ULL ? to : 8ULL)) != 0) return -1;
            if (to > 8ULL && sim_cut_region(w, f, s->payload_va + (from > 8ULL ? from - 8ULL : 0ULL), s->payload_va + to - 8ULL) != 0) return -1;
        }
    }
    return 0;
}

/* Rebuild `frame->ext_regs[]` sorted by `vm_addr`, merging adjacent contiguous host spans
 * so native x86-64 JIT (`X64EmitOps.lean`) and `AVX-512 SIMD-8` see minimal, contiguous
 * zero-copy `TRJITT_EXT_REGION_COW` & `TRJITT_EXT_REGION_WRITABLE` regions! */
static int sim_rebuild_frame_ext_regions(TrjittSimWorker *w, SimCallFrame *f) {
    uint32_t cnt = 0U;
    f->flat_len = 0ULL;
    #define EMIT_REG(VA, LEN, PTR, FLG, RIDX)                                      \
        do {                                                                       \
            uint64_t _va = (VA), _len = (LEN);                                     \
            uint8_t *_ptr = (uint8_t *)(uintptr_t)(PTR);                           \
            uint32_t _fl = (FLG), _ri = (RIDX);                                    \
            if (_len == 0ULL) break;                                               \
            if (cnt > 0U &&                                                        \
                f->ext_regs[cnt - 1U].vm_addr + f->ext_regs[cnt - 1U].len == _va &&\
                f->ext_regs[cnt - 1U].host_ptr + f->ext_regs[cnt - 1U].len == _ptr &&\
                f->ext_regs[cnt - 1U].flags == _fl &&                              \
                f->ext_regs[cnt - 1U].region_index == _ri) {                       \
                f->ext_regs[cnt - 1U].len += _len;                                 \
            } else {                                                               \
                if (cnt >= SIM_MAX_EXT_REGS) { w->overlay_full = 1U; return -1; }  \
                f->ext_regs[cnt++] = (TrjittExtRegion){                            \
                    .vm_addr = _va, .len = _len, .host_ptr = _ptr,                 \
                    .flags = _fl, .region_index = _ri                              \
                };                                                                 \
            }                                                                      \
        } while (0)

    /* 1. `[0x400000000, +8)`: `u64 n_accts` */
    EMIT_REG(0x400000000ULL, 8ULL, f->image, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);

    /* 2. Each account slot in `0 .. f->n_accts - 1`. Image-backed pieces that are adjacent in
     *    guest and host memory merge, so a frame whose accounts are all staged is one region. */
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        if (s->is_dup) {
            EMIT_REG(s->vm_base, 8ULL, s->abi_hdr, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
            continue;
        }
        EMIT_REG(s->vm_base, 88ULL, s->abi_hdr, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
        if (s->staged) {
            if (s->pad_open) {
                EMIT_REG(s->payload_va, s->payload_cap, s->img_data, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
            } else {
                uint64_t used = s->payload_cap - TRJITT_SIM_MAX_DATA_GROWTH;
                EMIT_REG(s->payload_va, used, s->img_data, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
                /* A store that starts in the data and ends in the growth window is offered to
                 * the host as well. */
                f->ext_regs[cnt - 1U].flags |= TRJITT_EXT_REGION_GROWABLE;
                EMIT_REG(s->payload_va + used, TRJITT_SIM_MAX_DATA_GROWTH, s->img_data + used,
                         TRJITT_EXT_REGION_COW, i);
            }
            EMIT_REG(s->payload_va + s->payload_cap, 8ULL, s->rent_buf,
                     TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
            continue;
        }

        if (f->flat_len == 0ULL) f->flat_len = s->payload_va - 0x400000000ULL;

        /* Payload + `10,240 B` growth window (`[s->payload_va, +s->payload_cap)`): dirty lines
         * come from the account's sorted chain, clean spans in between map the snapshot bytes
         * and, past the snapshot length, the shared zero page. */
        const SimAcctRec *sa = sim_slot_rec(w, s);
        uint64_t orig_len = sa ? sa->data_len : 0ULL;
        uint32_t ridx = i;
        const SimCowAcct *ca = (w->cow_lines_used != 0U) ? sim_cow_acct_find(w, s->acct_key_id) : NULL;
        uint32_t node = ca ? ca->head : SIM_COW_NONE;

        uint64_t pos = 0ULL;
        for (;;) {
            uint64_t stop = s->payload_cap;
            if (node != SIM_COW_NONE) {
                uint64_t lpos = (uint64_t)w->cow_line_no[node] << 6;
                if (lpos < stop) stop = lpos; else node = SIM_COW_NONE;
            }
            if (pos < stop && pos < orig_len) {
                uint64_t end_orig = (stop < orig_len) ? stop : orig_len;
                EMIT_REG(s->payload_va + pos, end_orig - pos, sa->data + pos,
                         TRJITT_EXT_REGION_COW, ridx);
                pos = end_orig;
            }
            while (pos < stop) {
                uint64_t chunk = stop - pos;
                if (chunk > SIM_ZERO_BYTES) chunk = SIM_ZERO_BYTES;
                EMIT_REG(s->payload_va + pos, chunk, g_sim_zero_page,
                         TRJITT_EXT_REGION_COW, ridx);
                pos += chunk;
            }
            if (node == SIM_COW_NONE) break;
            uint64_t take = (s->payload_cap - pos >= 64ULL) ? 64ULL : (s->payload_cap - pos);
            EMIT_REG(s->payload_va + pos, take, w->cow_lines[node], TRJITT_EXT_REGION_WRITABLE, ridx);
            pos += take;
            node = w->cow_next[node];
        }

        EMIT_REG(s->payload_va + s->payload_cap, 8ULL, s->rent_buf,
                 TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
    }

    /* 3. Instruction trailer + SIMD-0449 account pointers */
    EMIT_REG(f->trailer_va, f->trailer_len, f->trailer_buf, TRJITT_EXT_REGION_WRITABLE, 0xFFFFU);
    #undef EMIT_REG
    if (f->flat_len == 0ULL) f->flat_len = f->trailer_va + f->trailer_len - 0x400000000ULL;

    f->ext_reg_count = cnt;
    if (w->n_holes && sim_cut_holes(w, f) != 0) return -1;
    sim_expose_regions(f);
    return 0;
}

/* Turn the 64 B line `line_idx` of mapped account slot `slot_idx`, just copied to `line_ptr`,
 * from copy-on-write into writable in `f->ext_regs`, splitting the region that covered it and
 * merging with a neighbour that continues it in guest and host memory (the table the full
 * rebuild would produce). Returns 0, or -1 when the caller must rebuild instead. */
static int sim_patch_dirty_line_region(TrjittSimWorker *w, SimCallFrame *f, const SimIxAcctSlot *s,
                                       uint32_t slot_idx, uint32_t line_idx, uint8_t *line_ptr) {
    uint64_t loff = (uint64_t)line_idx << 6;
    if (loff >= s->payload_cap) return -1;
    uint64_t va   = s->payload_va + loff;
    uint64_t take = (s->payload_cap - loff >= 64ULL) ? 64ULL : (s->payload_cap - loff);

    uint32_t lo = 0U, hi = f->ext_reg_count;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (f->ext_regs[mid].vm_addr <= va) lo = mid + 1U; else hi = mid;
    }
    if (lo == 0U) return -1;
    uint32_t ri = lo - 1U;
    TrjittExtRegion old = f->ext_regs[ri];
    if ((old.flags & TRJITT_EXT_REGION_COW) == 0U || old.region_index != slot_idx ||
        va + take > old.vm_addr + old.len) {
        return -1;
    }

    TrjittExtRegion parts[3];
    uint32_t n = 0U;
    if (va > old.vm_addr) {
        parts[n] = old;
        parts[n].len = va - old.vm_addr;
        n++;
    }
    parts[n++] = (TrjittExtRegion){ .vm_addr = va, .len = take, .host_ptr = line_ptr,
                                    .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = slot_idx };
    if (va + take < old.vm_addr + old.len) {
        parts[n] = old;
        parts[n].vm_addr  = va + take;
        parts[n].len      = old.vm_addr + old.len - (va + take);
        parts[n].host_ptr = old.host_ptr + (va + take - old.vm_addr);
        n++;
    }
    /* The dirty line continues a writable neighbour when both are consecutive arena slots. */
    uint32_t mid_i = (va > old.vm_addr) ? 1U : 0U;
    if (mid_i == 0U && ri > 0U) {
        TrjittExtRegion *pv = &f->ext_regs[ri - 1U];
        if (pv->flags == TRJITT_EXT_REGION_WRITABLE && pv->region_index == slot_idx &&
            pv->vm_addr + pv->len == va && pv->host_ptr + pv->len == line_ptr) {
            pv->len += take;
            memmove(&parts[0], &parts[1], (size_t)(n - 1U) * sizeof(TrjittExtRegion));
            n--;
            mid_i = UINT32_MAX;
        }
    }
    if (n == mid_i + 1U && mid_i != UINT32_MAX && ri + 1U < f->ext_reg_count) {
        TrjittExtRegion *nx = &f->ext_regs[ri + 1U];
        if (nx->flags == TRJITT_EXT_REGION_WRITABLE && nx->region_index == slot_idx &&
            va + take == nx->vm_addr && line_ptr + take == nx->host_ptr) {
            nx->vm_addr   = va;
            nx->host_ptr  = line_ptr;
            nx->len      += take;
            n--;
        }
    }
    if (f->ext_reg_count - 1U + n > SIM_MAX_EXT_REGS) {
        w->overlay_full = 1U;
        return -1;
    }
    memmove(&f->ext_regs[ri + n], &f->ext_regs[ri + 1U],
            (size_t)(f->ext_reg_count - ri - 1U) * sizeof(TrjittExtRegion));
    if (n) memcpy(&f->ext_regs[ri], parts, (size_t)n * sizeof(TrjittExtRegion));
    f->ext_reg_count = f->ext_reg_count - 1U + n;
    return 0;
}

/* ============================================================================
 * 7. Guest Virtual Memory Read/Write Helpers (Across Stack, Heap, Rodata & CoW)
 * ============================================================================ */

static int sim_check_cow_write_perm(TrjittSimWorker *w, SimCallFrame *f, SimIxAcctSlot *s) {
    if (!s->is_writable || s->executable) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED;
        return 0;
    }
    const uint8_t *cur_owner = s->abi_hdr + 40U;
    if (memcmp(cur_owner, f->program_id, 32U) != 0) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED;
        return 0;
    }
    return 1;
}

/* An access found no memory at an address of the input: it may have been a hole. */
static const TrjittExtRegion *sim_no_region(const SimCallFrame *f) {
    ((TrjittSimWorker *)f->host.host_data)->saw_hole = 1U;
    return NULL;
}

/* The region of `f->ext_regs` that holds `va`, or NULL. */
static inline const TrjittExtRegion *sim_region_at(const SimCallFrame *f, uint64_t va) {
    uint32_t lo = 0U, hi = f->ext_reg_count;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (f->ext_regs[mid].vm_addr <= va) lo = mid + 1U;
        else hi = mid;
    }
    if (lo == 0U) return sim_no_region(f);
    const TrjittExtRegion *r = &f->ext_regs[lo - 1U];
    return (va - r->vm_addr < r->len) ? r : sim_no_region(f);
}

/* Host address of `[va, va + len)` when one contiguous host span backs all of it, else NULL.
 * For a store the span must be plainly writable. NULL is not a fault: the piecewise walkers
 * below decide that, and open copy-on-write spans. */
static uint8_t *sim_vm_span(const SimCallFrame *f, uint64_t va, size_t len, int store) {
    const TrjittNativeCtx *c = &f->host.native;
    uint8_t *base = NULL;
    uint64_t cap = 0ULL, off = va & 0xFFFFFFFFULL;
    switch (va >> 32) {
        case 2U: base = c->stack_ptr; cap = store ? c->stack_wlen : c->stack_len; break;
        case 3U: base = c->heap_ptr;  cap = store ? c->heap_wlen  : c->heap_len;  break;
        case 4U: base = c->input_ptr; cap = store ? c->input_wlen : c->input_len; break;
        default: return NULL;
    }
    if (off <= cap && (uint64_t)len <= cap - off) return base + off;
    if ((va >> 32) != 4U) return NULL;
    const TrjittExtRegion *r = sim_region_at(f, va);
    if (!r || (uint64_t)len > r->len - (va - r->vm_addr)) return NULL;
    if (store && (r->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) !=
                     TRJITT_EXT_REGION_WRITABLE) {
        return NULL;
    }
    return r->host_ptr + (va - r->vm_addr);
}

/* A store reached `[va, va + width)`, which native code or a syscall could not write directly:
 * a clean line of a mapped account, which is copied to the overlay, or the closed growth window
 * of a staged one, which opens. Returns 0 when the store can be retried. */
static int sim_handle_cow_fault(TrjittSimWorker *w, SimCallFrame *f, uint64_t va, uint32_t width) {
    /* With holes a store may be to one: it has no memory then, and gets none. */
    if (w->n_holes && (!sim_region_at(f, va) || !sim_region_at(f, va + (width ? width - 1U : 0U)))) return -1;
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        if (s->is_dup) continue;
        if (s->staged) {
            uint64_t end = s->payload_va + s->payload_cap;
            if (s->pad_open || va >= end || va + (uint64_t)width <= end - TRJITT_SIM_MAX_DATA_GROWTH) {
                continue;
            }
            if (va + (uint64_t)width < va || va < s->vm_base) return -1;
            s->pad_open = 1U;
            __atomic_fetch_or(&f->prog->pad_slots, 1ULL << (i & 63U), __ATOMIC_RELAXED);
            return sim_rebuild_frame_ext_regions(w, f);
        }
        if (va >= s->payload_va && va < s->payload_va + s->payload_cap) {
            uint64_t off = va - s->payload_va;
            if (off + (uint64_t)width > s->payload_cap) return -1;
            if (!sim_check_cow_write_perm(w, f, s)) return -1;
            s->data_changed = 1U;

            /* In native x86-64 JIT mode (`!w->is_simd_mode`), small/medium accounts (`<= 2048 B`,
             * e.g. Token `165 B`, Token-2022 `182 B`, Whirlpool `653 B`) materialize their
             * `(cur_len + 63) >> 6` `64 B` lines contiguously so unaligned packed Borsh `u128`
             * loads/stores straddling byte 64 execute in 1 native x86 instruction with 0 splits!
             * Huge accounts (`> 2048 B`, up to `10 MiB`!) materialize ONLY the touched `64 B`
             * line(s) (`1` line, or `2` adjacent lines if `(off & 63) + width > 64`)! */
            uint64_t cur_len = sim_rd64_le(s->abi_hdr + 80U);
            uint32_t lo_line = (uint32_t)(off >> 6);
            uint32_t hi_line = (uint32_t)((off + (uint64_t)(width > 0U ? width - 1U : 0U)) >> 6);
            if (!w->is_simd_mode && cur_len > 0ULL && cur_len <= 2048ULL && off < cur_len) {
                lo_line = 0U;
                hi_line = (uint32_t)((cur_len - 1ULL) >> 6);
            }
            /* One or two freshly dirtied lines are patched into the region table in place; a
             * whole-account upgrade rebuilds it. */
            int patch = (hi_line - lo_line <= 1U);
            for (uint32_t L = lo_line; L <= hi_line; L++) {
                int fresh = (sim_cow_lookup_line(w, s->acct_key_id, L) == NULL);
                uint8_t *dl = sim_cow_materialize_line(w, s->acct_key_id, L, 1);
                if (!dl) return -1;
                if (patch && fresh && sim_patch_dirty_line_region(w, f, s, i, L, dl) != 0) patch = 0;
            }
            if (!patch) return sim_rebuild_frame_ext_regions(w, f);
            sim_expose_regions(f);
            return 0;
        }
    }
    return -1;
}

static int sim_vm_read(TrjittSimWorker *w, SimCallFrame *f, uint64_t va, uint8_t *dst, size_t len) {
    (void)w;
    if (len == 0U) return 1;
    TrjittNativeCtx *c = &f->host.native;
    const uint8_t *span = sim_vm_span(f, va, len, 0);
    if (span) {
        memcpy(dst, span, len);
        return 1;
    }
    if (va >= 0x200000000ULL && va < 0x300000000ULL) {
        uint64_t off = va - 0x200000000ULL;
        if (off <= c->stack_len && len <= c->stack_len - off) {
            memcpy(dst, c->stack_ptr + off, len);
            return 1;
        }
        return 0;
    }
    if (va >= 0x300000000ULL && va < 0x400000000ULL) {
        uint64_t off = va - 0x300000000ULL;
        if (off <= c->heap_len && len <= c->heap_len - off) {
            memcpy(dst, c->heap_ptr + off, len);
            return 1;
        }
        return 0;
    }
    if (c->rodata_ptr && va >= c->rodata_vaddr && va < 0x200000000ULL) {
        uint64_t off = va - c->rodata_vaddr;
        if (off <= c->rodata_len && len <= c->rodata_len - off) {
            memcpy(dst, c->rodata_ptr + off, len);
            return 1;
        }
    }
    if (va >= 0x400000000ULL) {
        /* Piecewise walk across sorted `f->ext_regs` */
        size_t done = 0U;
        while (done < len) {
            uint64_t cur = va + (uint64_t)done;
            const TrjittExtRegion *r = sim_region_at(f, cur);
            if (!r) return 0;
            uint64_t off = cur - r->vm_addr;
            size_t avail = (r->len - off > (uint64_t)(len - done))
                               ? (len - done) : (size_t)(r->len - off);
            memcpy(dst + done, r->host_ptr + off, avail);
            done += avail;
        }
        return 1;
    }
    return 0;
}

static int sim_vm_check_readable(TrjittSimWorker *w, SimCallFrame *f, uint64_t va, size_t len) {
    if (len == 0U) return 1;
    TrjittNativeCtx *c = &f->host.native;
    if (va >= 0x200000000ULL && va < 0x300000000ULL) {
        uint64_t off = va - 0x200000000ULL;
        return off <= c->stack_len && len <= c->stack_len - off;
    }
    if (va >= 0x300000000ULL && va < 0x400000000ULL) {
        uint64_t off = va - 0x300000000ULL;
        return off <= c->heap_len && len <= c->heap_len - off;
    }
    if (c->rodata_ptr && va >= c->rodata_vaddr && va < 0x200000000ULL) {
        uint64_t off = va - c->rodata_vaddr;
        if (off <= c->rodata_len && len <= c->rodata_len - off) return 1;
    }
    if (va >= 0x400000000ULL) {
        size_t done = 0U;
        while (done < len) {
            uint64_t cur = va + (uint64_t)done;
            const TrjittExtRegion *r = sim_region_at(f, cur);
            if (!r) return 0;
            uint64_t off = cur - r->vm_addr;
            size_t avail = (r->len - off > (uint64_t)(len - done))
                               ? (len - done) : (size_t)(r->len - off);
            done += avail;
        }
        return 1;
    }
    (void)w;
    return 0;
}

/* Are the bytes UTF-8 (RFC 3629), as `sol_log_` demands? They are readable. */
static int sim_vm_utf8(TrjittSimWorker *w, SimCallFrame *f, uint64_t va, size_t len) {
    uint8_t  b[256];
    uint32_t need = 0U;                 /* continuation bytes to come, */
    uint8_t  lo = 0x80U, hi = 0xBFU;    /* and what the next may be */
    for (size_t at = 0U; at < len;) {
        const size_t n = (len - at < sizeof(b)) ? len - at : sizeof(b);
        if (!sim_vm_read(w, f, va + at, b, n)) return 0;
        for (size_t i = 0U; i < n; i++) {
            const uint8_t c = b[i];
            if (need) {
                if (c < lo || c > hi) return 0;
                need--; lo = 0x80U; hi = 0xBFU;
            } else if (c >= 0x80U) {
                if (c < 0xC2U || c > 0xF4U) return 0;
                need = (c < 0xE0U) ? 1U : (c < 0xF0U) ? 2U : 3U;
                if (c == 0xE0U) lo = 0xA0U;
                else if (c == 0xEDU) hi = 0x9FU;
                else if (c == 0xF0U) lo = 0x90U;
                else if (c == 0xF4U) hi = 0x8FU;
            }
        }
        at += n;
    }
    return need == 0U;
}

static int sim_vm_write(TrjittSimWorker *w, SimCallFrame *f,
                        const uint8_t *src, uint64_t va, size_t len,
                        int *out_regions_mutated) {
    if (len == 0U) return 1;
    TrjittNativeCtx *c = &f->host.native;
    if (va >= 0x200000000ULL && va < 0x300000000ULL) {
        uint64_t off = va - 0x200000000ULL;
        if (off <= c->stack_wlen && len <= c->stack_wlen - off) {
            if (src) memcpy(c->stack_wptr + off, src, len);
            return 1;
        }
        if (off <= c->stack_len && len <= c->stack_len - off) w->stack_win_miss = 1U;
        return 0;
    }
    if (va >= 0x300000000ULL && va < 0x400000000ULL) {
        uint64_t off = va - 0x300000000ULL;
        if (off <= c->heap_wlen && len <= c->heap_wlen - off) {
            if (src) memcpy(c->heap_wptr + off, src, len);
            return 1;
        }
        if (off <= c->heap_len && len <= c->heap_len - off) w->heap_win_miss = 1U;
        return 0;
    }
    if (va >= 0x400000000ULL) {
        /* First pass: validate & materialize any needed `64 B` CoW lines */
        size_t done = 0U;
        while (done < len) {
            uint64_t cur = va + (uint64_t)done;
            const TrjittExtRegion *r = sim_region_at(f, cur);
            if (!r) return 0;
            uint64_t off = cur - r->vm_addr;
            size_t avail = (r->len - off > (uint64_t)(len - done))
                               ? (len - done) : (size_t)(r->len - off);
            if ((r->flags & TRJITT_EXT_REGION_COW) != 0U) {
                uint32_t step = (avail > 64U) ? 64U : (uint32_t)avail;
                if (sim_handle_cow_fault(w, f, cur, step) != 0) return 0;
                if (out_regions_mutated) *out_regions_mutated = 1;
                continue; /* Re-probe upgraded `ext_regs` */
            }
            if ((r->flags & TRJITT_EXT_REGION_WRITABLE) == 0U) return 0;
            done += avail;
        }
        if (!src) return 1;
        /* Second pass: commit bytes */
        done = 0U;
        while (done < len) {
            uint64_t cur = va + (uint64_t)done;
            const TrjittExtRegion *r = sim_region_at(f, cur);
            uint64_t off = cur - r->vm_addr;
            size_t avail = (r->len - off > (uint64_t)(len - done))
                               ? (len - done) : (size_t)(r->len - off);
            memcpy(r->host_ptr + off, src + done, avail);
            done += avail;
        }
        return 1;
    }
    return 0;
}

/* ============================================================================
 * 8. Solana Post-Invocation Conservation Verifier, Builtins & Syscall/CPI Host
 * ============================================================================ */

static int sim_exec_frame(TrjittSimWorker *w,
                          uint32_t depth,
                          uint32_t outer_ix_index,
                          const uint8_t program_id[32],
                          uint32_t n_accts,
                          const uint32_t *acct_ids,
                          const uint8_t *tx_indices,
                          const uint8_t *is_sig,
                          const uint8_t *is_wr,
                          const uint8_t *caller_slots,
                          const uint64_t *parent_len_vas,
                          const uint8_t *ix_data,
                          uint32_t ix_len);

/* The transaction asks for something that a validator does and this engine does not: a syscall, a
 * builtin program, more bytes than a buffer holds. What it would do on chain is not known here, so
 * the simulation ends in `TRJITT_SIM_ERR_ENGINE`, which is no transaction outcome, and never in an
 * instruction error. Returns -1. */
static int sim_beyond_engine(TrjittSimWorker *w) {
    w->engine_fail    = 1U;
    w->pending_ix_err = TRJITT_SIM_ERR_ENGINE;
    return -1;
}

/* The same inside a syscall. The run stops. */
static int sim_syscall_beyond(TrjittSimWorker *w, TrjittNativeCtx *c) {
    c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    (void)sim_beyond_engine(w);
    return 1;
}

/* What `sim_verify_frame_changes` and the commits below enforce on account lengths (Agave 4.3,
 * `solana-transaction-context` and `serialization.rs`):
 *   - no account is ever longer than 10 MiB (`InvalidRealloc`);
 *   - a program's own frame ends with no account more than 10,240 bytes longer than it was when
 *     that frame was entered (`InvalidRealloc`). The next instruction starts from the new length.
 *     Builtins resize accounts directly and have no such limit;
 *   - after a CPI, no account of the call is more than 10,240 bytes longer than when the *caller*
 *     was entered (`InvalidRealloc`, raised in the caller by `sim_handle_cpi`);
 *   - the net growth of all accounts over the transaction, shrinking counted as negative, stays
 *     within 20 MiB (`MaxAccountsDataAllocationsExceeded`). */
#define SIM_MAX_TX_RESIZE ((int64_t)TRJITT_SIM_MAX_ACCOUNT_BYTES * 2)

/* Check what the frame left in its account headers and staged data: address and rent epoch
 * untouched, owner, data and lamport changes only by those allowed to make them, lamports
 * conserved, lengths within the limits above. Changed staged data is written to the overlay. */
static int sim_verify_frame_changes(TrjittSimWorker *w, SimCallFrame *f) {
    __extension__ typedef unsigned __int128 u128;
    u128 debit = 0, credit = 0;
    int64_t resize_delta = w->tx_resize_delta;

    for (uint32_t i = 0U; i < f->n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        if (s->is_dup) continue;

        const uint8_t *hdr = s->abi_hdr;
        int writable = (s->is_writable != 0U && s->executable == 0U);
        int mine     = (memcmp(s->snap_owner, f->program_id, 32U) == 0);

        if (memcmp(hdr + 8U, s->pubkey, 32U) != 0) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID;
            return -1;
        }
        if (sim_rd64_le(s->rent_buf) != UINT64_MAX) {
            const SimAcctRec *sa = sim_slot_rec(w, s);
            uint64_t exp_rent = sa ? sa->rent_epoch : UINT64_MAX;
            if (sim_rd64_le(s->rent_buf) != exp_rent) {
                w->pending_ix_err = TRJITT_SIM_IX_ERR_RENT_EPOCH_MODIFIED;
                return -1;
            }
        }

        int reassigned = (memcmp(hdr + 40U, s->snap_owner, 32U) != 0);
        uint64_t new_len = sim_rd64_le(hdr + 80U);
        if (w->n_holes && (reassigned || new_len != s->snap_len)) {
            const TrjittSimHole *h;
            if (sim_slot_holes(w, s, &h)) w->saw_hole = 1U;     /* its bytes are looked at below */
        }

        if (new_len > TRJITT_SIM_MAX_ACCOUNT_BYTES ||
            (f->prog && new_len > s->entry_len + TRJITT_SIM_MAX_DATA_GROWTH)) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_REALLOC;
            return -1;
        }
        if (new_len != s->snap_len) {
            resize_delta += (int64_t)new_len - (int64_t)s->snap_len;
            if (resize_delta > SIM_MAX_TX_RESIZE) {
                w->pending_ix_err = TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED;
                return -1;
            }
            if (!mine || !writable) {
                w->pending_ix_err = !writable ? TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED
                                              : TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED;
                return -1;
            }
        }
        /* Zero newly shortened tail bytes so later regrowth within the tx sees clean zeros */
        if (new_len < s->snap_len) {
            uint64_t zlen = s->snap_len - new_len;
            for (uint64_t zpos = new_len; zpos < new_len + zlen; ) {
                uint32_t lidx = (uint32_t)(zpos >> 6);
                size_t in_l   = (size_t)(zpos & 63ULL);
                size_t chunk  = 64U - in_l;
                if ((uint64_t)chunk > (new_len + zlen) - zpos) {
                    chunk = (size_t)((new_len + zlen) - zpos);
                }
                uint8_t *dl = sim_cow_materialize_line(w, s->acct_key_id, lidx, 1);
                if (dl) memset(dl + in_l, 0, chunk);
                zpos += (uint64_t)chunk;
            }
        }
        if (new_len != s->snap_len) s->data_changed = 1U;
        if (s->staged && sim_stage_flush(w, f, s, new_len) != 0) return -1;
        if (reassigned) {
            if (!mine || !writable) {
                w->pending_ix_err = TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID;
                return -1;
            }
            /* Reassigned account payload must be all zeros */
            uint8_t chunk[64];
            for (uint64_t off = 0ULL; off < new_len; off += 64ULL) {
                size_t take = (new_len - off > 64ULL) ? 64U : (size_t)(new_len - off);
                sim_cow_read_acct_bytes(w, s->acct_key_id, off, chunk, take);
                for (size_t k = 0U; k < take; k++) {
                    if (chunk[k] != 0U) {
                        w->pending_ix_err = TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID;
                        return -1;
                    }
                }
            }
            memcpy(s->snap_owner, hdr + 40U, 32U);
        }

        uint64_t before = s->snap_lamports;
        uint64_t after  = sim_rd64_le(hdr + 72U);
        if (before != after) {
            if (!writable) {
                w->pending_ix_err = TRJITT_SIM_IX_ERR_READONLY_LAMPORT_CHANGE;
                return -1;
            }
            if (before > after && !mine) {
                w->pending_ix_err = TRJITT_SIM_IX_ERR_EXTERNAL_LAMPORT_SPEND;
                return -1;
            }
            if (before > after) debit  += (u128)(before - after);
            else                credit += (u128)(after - before);
        }
    }

    if (debit != credit) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION;
        return -1;
    }
    return 0;
}

/* Write one account's lamports, length and owner to the overlay if they differ from what the
 * overlay holds *now*. The value an account had when the frame was entered, or in the snapshot,
 * says nothing about that: an earlier instruction or a CPI may have changed it since, and a
 * change back to the old value is still a change. */
static void sim_put_acct_meta(TrjittSimWorker *w, uint32_t acct_id, uint64_t lamports, uint64_t len,
                              const uint8_t owner[32]) {
    uint8_t  cur_owner[32];
    uint64_t cur_lamports = 0ULL, cur_len = 0ULL;
    sim_read_acct_meta(w, acct_id, NULL, cur_owner, &cur_lamports, &cur_len, NULL, NULL);
    if (lamports == cur_lamports && len == cur_len && memcmp(owner, cur_owner, 32U) == 0) return;
    SimMetaEntry *me = sim_ensure_acct_meta_mut(w, acct_id);
    if (!me) return;                /* `overlay_full` is set */
    w->tx_resize_delta += (int64_t)len - (int64_t)cur_len;
    me->lamports = lamports;
    me->data_len = len;
    memcpy(me->owner, owner, 32U);
}

/* Before a CPI the callee must see what the caller did to its accounts. Data was flushed by
 * `sim_verify_frame_changes`; lamports, length and owner are written through here. */
static void sim_sync_caller_meta(TrjittSimWorker *w, SimCallFrame *f) {
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        if (s->is_dup || !s->is_writable) continue;
        s->snap_len = sim_rd64_le(s->abi_hdr + 80U);
        sim_put_acct_meta(w, s->acct_key_id, sim_rd64_le(s->abi_hdr + 72U), s->snap_len,
                          s->abi_hdr + 40U);
    }
}

/* Keep a verified frame's changes, and show them to its caller. Returns -1 when the callee grew
 * an account past what the caller's frame can hold; that is the caller's error to report. */
static int sim_commit_frame_changes(TrjittSimWorker *w, SimCallFrame *f) {
    int rc = 0;
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        if (s->is_dup || !s->is_writable) continue;

        uint64_t new_lamports = sim_rd64_le(s->abi_hdr + 72U);
        uint64_t new_len      = sim_rd64_le(s->abi_hdr + 80U);
        const uint8_t *new_ow = s->abi_hdr + 40U;
        sim_put_acct_meta(w, s->acct_key_id, new_lamports, new_len, new_ow);

        s->snap_lamports = new_lamports;
        s->snap_len      = new_len;
        memcpy(s->snap_owner, new_ow, 32U);

        /* Propagate child mutations back into parent CPI frame (`accounts.glsl:120-137`!) */
        if (f->depth > w->root_depth) {
            SimCallFrame *pf = &w->frames[f->depth - 2U];
            for (uint32_t p = 0U; p < pf->n_accts; p++) {
                SimIxAcctSlot *ps = &pf->accts[p];
                if (ps->is_dup || ps->acct_key_id != s->acct_key_id) continue;
                if (new_len != ps->snap_len && new_len > ps->entry_len + TRJITT_SIM_MAX_DATA_GROWTH) {
                    rc = -1;
                    continue;
                }
                if (s->data_changed) {
                    /* The callee changed the data: the caller's staged copy is refreshed from
                     * the overlay, and the change keeps travelling up when the caller returns. */
                    ps->data_changed = 1U;
                    if (ps->staged) {
                        /* Data that now reaches into the growth window makes it the caller's to
                         * write, and no longer zero. */
                        if (new_len > ps->payload_cap - TRJITT_SIM_MAX_DATA_GROWTH) ps->pad_open = 1U;
                        sim_stage_in(w, ps, new_len);
                        if (new_len < ps->snap_len) {
                            memset(ps->img_data + new_len, 0, (size_t)(ps->snap_len - new_len));
                        }
                    }
                }
                /* Use immutable `s->entry_lamports` so grandchild wrapped-SOL transfers aren't lost! */
                int64_t delta = (int64_t)(new_lamports - s->entry_lamports);
                ps->snap_lamports = (uint64_t)((int64_t)ps->snap_lamports + delta);
                sim_wr64_le(ps->abi_hdr + 72U, new_lamports);
                memcpy(ps->abi_hdr + 40U, new_ow, 32U);
                memcpy(ps->snap_owner, new_ow, 32U);
                if (ps->snap_len != new_len) {
                    ps->snap_len = new_len;
                    sim_wr64_le(ps->abi_hdr + 80U, new_len);
                }
            }
            if (s->parent_len_va != 0ULL) {
                uint8_t lb[8];
                sim_wr64_le(lb, new_len);
                (void)sim_vm_write(w, pf, lb, s->parent_len_va, 8U, NULL);
            }
        }
    }
    if (rc != 0) return -1;
    /* The child may have dirtied lines of accounts the parent maps: one rebuild covers all. */
    if (f->depth > w->root_depth) (void)sim_rebuild_frame_ext_regions(w, &w->frames[f->depth - 2U]);
    return 0;
}

/* `SystemError` codes, reported as custom program errors. */
#define SIM_SYSERR_ALREADY_IN_USE             0U
#define SIM_SYSERR_NEGATIVE_LAMPORTS          1U
#define SIM_SYSERR_INVALID_DATA_LENGTH        3U
#define SIM_SYSERR_ADDRESS_WITH_SEED_MISMATCH 5U
#define SIM_SYSERR_NONCE_NO_BLOCKHASHES       6U
#define SIM_SYSERR_NONCE_NOT_EXPIRED          7U

static int sim_system_error(TrjittSimWorker *w, uint32_t kind, uint32_t code) {
    w->pending_ix_err      = kind;
    w->pending_custom_code = code;
    return -1;
}

static inline SimIxAcctSlot *sim_first_slot(SimCallFrame *f, uint32_t i) {
    return f->accts[i].is_dup ? &f->accts[f->accts[i].dup_of] : &f->accts[i];
}

static int sim_frame_has_signer(SimCallFrame *f, const uint8_t key[32]) {
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        if (f->accts[i].is_signer && memcmp(sim_first_slot(f, i)->pubkey, key, 32U) == 0) return 1;
    }
    return 0;
}

/* `AdvanceNonceAccount(4)`: [nonce account, RecentBlockhashes sysvar, authority] */
static int sim_system_advance_nonce(TrjittSimWorker *w, SimCallFrame *f) {
    if (f->n_accts < 2U) return sim_system_error(w, TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS, 0U);
    SimIxAcctSlot *s = sim_first_slot(f, 0U);
    if (memcmp(sim_first_slot(f, 1U)->pubkey, SIM_SYSVAR_RECENT_BLOCKHASHES_ID, 32U) != 0) {
        return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U);
    }
    if (w->snap->bh_count == 0U) return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_NONCE_NO_BLOCKHASHES);
    if (!f->accts[0].is_writable) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U);

    /* version u32, state u32, authority, durable nonce, lamports per signature u64 */
    uint8_t d[80];
    if (sim_rd64_le(s->abi_hdr + 80U) < sizeof(d)) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA, 0U);
    sim_cow_read_acct_bytes(w, s->acct_key_id, 0ULL, d, sizeof(d));
    if (sim_rd32_le(d) > 1U || sim_rd32_le(d + 4U) != 1U) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA, 0U);
    if (!sim_frame_has_signer(f, d + 8U)) return sim_system_error(w, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U);

    uint8_t   next[32];
    SimSha256 sha;
    sim_sha256_init(&sha);
    sim_sha256_update(&sha, (const uint8_t *)"DURABLE_NONCE", 13U);
    sim_sha256_update(&sha, w->snap->blockhashes[w->snap->bh_count - 1U], 32U);
    sim_sha256_final(&sha, next);
    if (memcmp(next, d + 40U, 32U) == 0) {
        return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_NONCE_NOT_EXPIRED);
    }
    if (memcmp(s->abi_hdr + 40U, SIM_SYSTEM_PROGRAM_ID, 32U) != 0) {
        return sim_system_error(w, TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED, 0U);
    }
    sim_wr32_le(d, 1U);
    memcpy(d + 40U, next, 32U);
    sim_wr64_le(d + 72U, 5000ULL);
    uint8_t *l0 = sim_cow_materialize_line(w, s->acct_key_id, 0U, 1);
    if (l0) memcpy(l0, d, 64U);
    uint8_t *l1 = sim_cow_materialize_line(w, s->acct_key_id, 1U, 1);
    if (l1) memcpy(l1, d + 64U, 16U);
    if (!l0 || !l1) return -1;          /* `overlay_full` is set */
    s->data_changed = 1U;
    return sim_verify_frame_changes(w, f);
}

/* `AllocateWithSeed(9)` and `AssignWithSeed(10)`: [account, base]; base, seed, (space,) owner.
 * `TransferWithSeed(11)`: [from, base, to]; lamports, seed, owner of `from`'s address. */
static int sim_system_with_seed(TrjittSimWorker *w, SimCallFrame *f, uint32_t op,
                                const uint8_t *data, uint32_t len) {
    const uint32_t seed_at = (op == 11U) ? 12U : 36U, fixed = (op == 9U) ? 40U : 32U;
    if (len < seed_at + 8U) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA, 0U);
    const uint64_t seed_len = sim_rd64_le(data + seed_at);
    if (seed_len > (uint64_t)len || (uint64_t)len < seed_at + 8ULL + seed_len + fixed) {
        return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA, 0U);
    }
    if (f->n_accts < ((op == 11U) ? 3U : 1U)) return sim_system_error(w, TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS, 0U);
    SimIxAcctSlot *s = sim_first_slot(f, 0U);
    const uint8_t *seed  = data + seed_at + 8U;
    const uint8_t *owner = seed + seed_len + (fixed - 32U);
    const uint8_t *base  = (op == 11U) ? sim_first_slot(f, 1U)->pubkey : data + 4U;

    if (op == 11U && !f->accts[1].is_signer) return sim_system_error(w, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U);
    if (seed_len > 32ULL) return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, 0U); /* PubkeyError::MaxSeedLengthExceeded */
    uint8_t   derived[32];
    SimSha256 sha;
    sim_sha256_init(&sha);
    sim_sha256_update(&sha, base, 32U);
    sim_sha256_update(&sha, seed, (size_t)seed_len);
    sim_sha256_update(&sha, owner, 32U);
    sim_sha256_final(&sha, derived);
    if (memcmp(derived, s->pubkey, 32U) != 0) {
        return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_ADDRESS_WITH_SEED_MISMATCH);
    }

    if (op == 11U) {
        SimIxAcctSlot *to = sim_first_slot(f, 2U);
        const uint64_t amount = sim_rd64_le(data + 4U);
        const uint64_t b0 = sim_rd64_le(s->abi_hdr + 72U), b1 = sim_rd64_le(to->abi_hdr + 72U);
        if (sim_rd64_le(s->abi_hdr + 80U) != 0ULL) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U);
        if (b0 < amount) return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_NEGATIVE_LAMPORTS);
        if (UINT64_MAX - b1 < amount) return sim_system_error(w, TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, 0U);
        if (s != to) {
            sim_wr64_le(s->abi_hdr + 72U, b0 - amount);
            sim_wr64_le(to->abi_hdr + 72U, b1 + amount);
        }
        return sim_verify_frame_changes(w, f);
    }

    const int system_owned = memcmp(s->abi_hdr + 40U, SIM_SYSTEM_PROGRAM_ID, 32U) == 0;
    const int has_base     = sim_frame_has_signer(f, base);
    if (op == 9U) {
        const uint64_t space = sim_rd64_le(seed + seed_len);
        if (!has_base) return sim_system_error(w, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U);
        if (sim_rd64_le(s->abi_hdr + 80U) != 0ULL || !system_owned) {
            return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_ALREADY_IN_USE);
        }
        if (space > TRJITT_SIM_MAX_ACCOUNT_BYTES) {
            return sim_system_error(w, TRJITT_SIM_IX_ERR_CUSTOM, SIM_SYSERR_INVALID_DATA_LENGTH);
        }
        sim_wr64_le(s->abi_hdr + 80U, space);
        s->data_changed = 1U;
    }
    if (sim_verify_frame_changes(w, f) != 0) return -1;
    if (memcmp(s->abi_hdr + 40U, owner, 32U) != 0) {
        if (!has_base) return sim_system_error(w, TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG, 0U);
        if (!system_owned || !f->accts[0].is_writable) {
            return sim_system_error(w, TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID, 0U);
        }
        memcpy(s->abi_hdr + 40U, owner, 32U);
        memcpy(s->snap_owner,    owner, 32U);
    }
    return 0;
}

/* Native System Program (`150` CU): `CreateAccount(0)`, `Assign(1)`, `Transfer(2)`,
 * `CreateAccountWithSeed(3)`, `AdvanceNonceAccount(4)`, `Allocate(8)` and the `WithSeed` forms
 * 9 to 11. */
static int sim_exec_system_program(TrjittSimWorker *w, SimCallFrame *f,
                                   const uint8_t *data, uint32_t len) {
    if (w->tx_cu_remaining < 150) {
        w->tx_cu_remaining = 0;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
        return -1;
    }
    w->tx_cu_remaining -= 150;
    for (uint32_t i = 0U; w->n_holes && i < f->n_accts; i++) {
        const TrjittSimHole *h;
        if (!f->accts[i].is_dup && sim_slot_holes(w, &f->accts[i], &h)) w->saw_hole = 1U;
    }

    if (len < 4U) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
        return -1;
    }
    uint32_t op = sim_rd32_le(data);
    int is_create   = (op == 0U || op == 3U);
    int is_seeded   = (op == 3U);
    int is_allocate = (op == 8U || is_create);
    int is_assign   = (op == 1U || is_create);
    if (op == 4U || (op >= 9U && op <= 11U)) {
        if ((op == 4U ? sim_system_advance_nonce(w, f) : sim_system_with_seed(w, f, op, data, len)) != 0) return -1;
        w->commit_rc = sim_commit_frame_changes(w, f);
        return 0;
    }
    /* The rest of the nonce instructions, and 13, which SIMD-0312 adds. */
    if ((op >= 5U && op <= 7U) || op == 12U || op == 13U) return sim_beyond_engine(w);
    if (!is_assign && !is_allocate && op != 2U) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
        return -1;
    }

    uint32_t target_i = is_create ? 1U : 0U;
    if (target_i >= f->n_accts || ((is_create || op == 2U) && f->n_accts < 2U)) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS;
        return -1;
    }
    SimIxAcctSlot *ts = f->accts[target_i].is_dup
                            ? &f->accts[f->accts[target_i].dup_of]
                            : &f->accts[target_i];

    uint32_t skip = 0U;
    if (is_seeded) {
        if (len < 92U || !f->accts[1].is_writable) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return -1;
        }
        uint64_t seed_len = sim_rd64_le(data + 36U);
        if (seed_len > 32ULL || (uint64_t)len < 92ULL + seed_len) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
            return -1;
        }
        skip = 40U + (uint32_t)seed_len;
        uint32_t base_i = (f->n_accts > 2U) ? 2U : 0U;
        SimIxAcctSlot *bs = f->accts[base_i].is_dup ? &f->accts[f->accts[base_i].dup_of] : &f->accts[base_i];
        if (!f->accts[base_i].is_signer || memcmp(data + 4U, bs->pubkey, 32U) != 0) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG;
            return -1;
        }
        SimSha256 sha;
        uint8_t derived[32];
        sim_sha256_init(&sha);
        sim_sha256_update(&sha, data + 4U, 32U);
        sim_sha256_update(&sha, data + 44U, (size_t)seed_len);
        sim_sha256_update(&sha, data + 20U + skip, 32U);
        sim_sha256_final(&sha, derived);
        if (memcmp(ts->pubkey, derived, 32U) != 0) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_CUSTOM;
            w->pending_custom_code = SIM_SYSERR_ADDRESS_WITH_SEED_MISMATCH;
            return -1;
        }
    }

    if (is_allocate || is_assign) {
        if (!f->accts[target_i].is_writable || (!is_seeded && !f->accts[target_i].is_signer)) {
            w->pending_ix_err = !f->accts[target_i].is_signer
                                    ? TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG
                                    : TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return -1;
        }
        if (memcmp(ts->abi_hdr + 40U, SIM_SYSTEM_PROGRAM_ID, 32U) != 0) {
            w->pending_ix_err = is_allocate ? TRJITT_SIM_IX_ERR_CUSTOM : TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID;
            w->pending_custom_code = is_allocate ? SIM_SYSERR_ALREADY_IN_USE : 0U;
            return -1;
        }
    }

    if (is_create || op == 2U) {
        if (len < 12U + skip) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
            return -1;
        }
        if (!f->accts[0].is_writable || !f->accts[0].is_signer || !f->accts[1].is_writable) {
            w->pending_ix_err = !f->accts[0].is_signer
                                    ? TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG
                                    : TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return -1;
        }
        SimIxAcctSlot *s0 = &f->accts[0];
        SimIxAcctSlot *s1 = f->accts[1].is_dup ? &f->accts[f->accts[1].dup_of] : &f->accts[1];
        uint64_t amount = sim_rd64_le(data + 4U + skip);
        uint64_t b0 = sim_rd64_le(s0->abi_hdr + 72U);
        uint64_t b1 = sim_rd64_le(s1->abi_hdr + 72U);
        if (sim_rd64_le(s0->abi_hdr + 80U) != 0ULL ||
            memcmp(s0->abi_hdr + 40U, SIM_SYSTEM_PROGRAM_ID, 32U) != 0) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return -1;
        }
        if (is_create && b1 != 0ULL) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_CUSTOM;
            w->pending_custom_code = SIM_SYSERR_ALREADY_IN_USE;
            return -1;
        }
        if (b0 < amount) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_CUSTOM;
            w->pending_custom_code = SIM_SYSERR_NEGATIVE_LAMPORTS;
            return -1;
        }
        if (UINT64_MAX - b1 < amount) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return -1;
        }
        if (s0 != s1) {
            sim_wr64_le(s0->abi_hdr + 72U, b0 - amount);
            sim_wr64_le(s1->abi_hdr + 72U, b1 + amount);
        }
    }

    if (is_allocate) {
        if (len < (is_create ? 20U : 12U) + skip) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
            return -1;
        }
        uint64_t space = sim_rd64_le(data + (is_create ? 12U : 4U) + skip);
        if (sim_rd64_le(ts->abi_hdr + 80U) != 0ULL || space > TRJITT_SIM_MAX_ACCOUNT_BYTES) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_CUSTOM;
            w->pending_custom_code = (space > TRJITT_SIM_MAX_ACCOUNT_BYTES &&
                                      sim_rd64_le(ts->abi_hdr + 80U) == 0ULL)
                                         ? SIM_SYSERR_INVALID_DATA_LENGTH : SIM_SYSERR_ALREADY_IN_USE;
            return -1;
        }
        /* The new bytes need no overlay lines: past an account's length both the snapshot and
         * the overlay read as zeros (`sim_verify_frame_changes` clears what a shrink gives up). */
        sim_wr64_le(ts->abi_hdr + 80U, space);
        ts->data_changed = 1U;
    }

    if (sim_verify_frame_changes(w, f) != 0) return -1;

    if (is_assign) {
        uint32_t start = (is_create ? 20U : 4U) + skip;
        if (len < start + 32U) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
            return -1;
        }
        memcpy(ts->abi_hdr + 40U, data + start, 32U);
        memcpy(ts->snap_owner,    data + start, 32U);
    }

    w->commit_rc = sim_commit_frame_changes(w, f);
    return 0;
}

/* Derive PDA from guest slice vector `seeds_va[0..seeds_cnt)` + optional `bump` + `prog_id` */
static int sim_derive_pda_from_vm(TrjittSimWorker *w,
                                  SimCallFrame *f,
                                  uint64_t seeds_va,
                                  uint64_t seeds_cnt,
                                  const uint8_t prog_id[32],
                                  int is_syscall,
                                  const uint8_t *opt_bump,
                                  uint8_t out_pda[32],
                                  int *out_fatal) {
    *out_fatal = 0;
    if (seeds_cnt > 16ULL) {
        *out_fatal = 1;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
        return 0;
    }
    uint8_t vec_raw[16 * 16];
    if (seeds_cnt > 0ULL && !sim_vm_read(w, f, seeds_va, vec_raw, (size_t)seeds_cnt * 16U)) {
        *out_fatal = 1;
        return 0;
    }
    uint8_t seed_bufs[16][32];
    uint64_t seed_lens[16];
    for (uint64_t i = 0ULL; i < seeds_cnt; i++) {
        uint64_t ptr = sim_rd64_le(vec_raw + i * 16U);
        uint64_t sz  = sim_rd64_le(vec_raw + i * 16U + 8U);
        if (sz > 32ULL && is_syscall) {
            *out_fatal = 1;
            return 0;
        }
        seed_lens[i] = sz;
        if (sz <= 32ULL && sz > 0ULL) {
            if (!sim_vm_read(w, f, ptr, seed_bufs[i], (size_t)sz)) {
                *out_fatal = 1;
                return 0;
            }
        } else if (sz > 32ULL) {
            if (!sim_vm_check_readable(w, f, ptr, (size_t)sz)) {
                *out_fatal = 1;
                return 0;
            }
        }
    }
    if (seeds_cnt + (opt_bump ? 1ULL : 0ULL) > 16ULL) {
        return 0; /* Non-fatal InvalidSeeds inside try_find loop! */
    }
    for (uint64_t i = 0ULL; i < seeds_cnt; i++) {
        if (seed_lens[i] > 32ULL) {
            *out_fatal = 1;
            return 0;
        }
    }

    static const uint8_t PDA_MARKER[21] = {
        'P','r','o','g','r','a','m','D','e','r','i','v','e','d','A','d','d','r','e','s','s'
    };
    SimSha256 sha;
    sim_sha256_init(&sha);
    for (uint64_t i = 0ULL; i < seeds_cnt; i++) {
        if (seed_lens[i] > 0ULL) {
            sim_sha256_update(&sha, seed_bufs[i], (size_t)seed_lens[i]);
        }
    }
    if (opt_bump) sim_sha256_update(&sha, opt_bump, 1U);
    sim_sha256_update(&sha, prog_id, 32U);
    sim_sha256_update(&sha, PDA_MARKER, 21U);
    sim_sha256_final(&sha, out_pda);

    /* Whether a 32-byte hash decodes to a curve point never changes; the same pools derive the
     * same addresses on every simulation, so the answer is remembered per worker. */
    uint32_t slot = (uint32_t)sim_rd64_le(out_pda) & (SIM_PDA_CACHE_CAP - 1U);
    if (w->pda_cache_val[slot] != 0U && memcmp(w->pda_cache_key[slot], out_pda, 32U) == 0) {
        return w->pda_cache_val[slot] == 1U;
    }
    int off_curve = sim_ed25519_is_off_curve(out_pda);
    memcpy(w->pda_cache_key[slot], out_pda, 32U);
    w->pda_cache_val[slot] = off_curve ? 1U : 2U;
    return off_curve;
}

/* ----------------------------------------------------------------------------
 * Program-address memo
 *
 * `sol_create_program_address` and `sol_try_find_program_address` compute a function of the
 * seed count, the seed lengths, the seed bytes and the program id and of nothing else: no
 * account, sysvar or slot enters it. A worker remembers the answers it has computed, keyed
 * by those inputs byte for byte, so the associated-token-account and pool-vault addresses a
 * transaction mix keeps asking for cost one table probe instead of a run of SHA-256 and
 * curve-decompression attempts.
 *
 * A remembered answer replaces the search only. The reads of the seed vector and of every
 * seed, the compute units (1500 for the call plus 1500 for each bump tried before the one
 * that succeeds), the writes of the address and the bump and their order are those of the
 * search. When the remaining units do not cover the bumps the search would try, or the call
 * lies outside the key (more than 8 seeds, more than 128 seed bytes, a seed that cannot be
 * read), the search itself runs and fails where it always has.
 * ---------------------------------------------------------------------------- */

/* Fill `k` from guest memory. Returns 0 when the call cannot be keyed. */
static int sim_pda_key_from_vm(TrjittSimWorker *w, SimCallFrame *f, uint64_t seeds_va,
                               uint64_t seeds_cnt, const uint8_t prog_id[32], uint8_t kind,
                               SimPdaKey *k) {
    if (seeds_cnt > SIM_PDA_MEMO_MAX_SEEDS) return 0;
    uint8_t vec_raw[SIM_PDA_MEMO_MAX_SEEDS * 16U];
    if (seeds_cnt > 0ULL && !sim_vm_read(w, f, seeds_va, vec_raw, (size_t)seeds_cnt * 16U)) return 0;
    memset(k, 0, sizeof(*k));
    size_t total = 0U;
    for (uint64_t i = 0ULL; i < seeds_cnt; i++) {
        uint64_t ptr = sim_rd64_le(vec_raw + i * 16U);
        uint64_t sz  = sim_rd64_le(vec_raw + i * 16U + 8U);
        if (sz > 32ULL || total + (size_t)sz > SIM_PDA_MEMO_MAX_BYTES) return 0;
        if (sz > 0ULL && !sim_vm_read(w, f, ptr, k->seeds + total, (size_t)sz)) return 0;
        k->seed_lens[i] = (uint8_t)sz;
        total += (size_t)sz;
    }
    memcpy(k->program_id, prog_id, 32U);
    k->seeds_cnt   = (uint8_t)seeds_cnt;
    k->seeds_total = (uint8_t)total;
    k->kind        = kind;
    return 1;
}

static inline uint64_t sim_pda_key_hash(const SimPdaKey *k) {
    const uint8_t *p = (const uint8_t *)k;
    size_t used = 32U + (((size_t)k->seeds_total + 7U) & ~(size_t)7U);
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    for (size_t i = 0U; i < used; i += 8U) {
        h = (h ^ sim_rd64_le(p + i)) * 0xFF51AFD7ED558CCDULL;
        h ^= h >> 29;
    }
    h = (h ^ sim_rd64_le(k->seed_lens)) * 0xC4CEB9FE1A85EC53ULL;
    h ^= h >> 32;
    h = (h ^ sim_rd64_le(&k->seeds_cnt)) * 0xFF51AFD7ED558CCDULL;
    return h ^ (h >> 31);
}

static inline const SimPdaMemo *sim_pda_memo_find(const TrjittSimWorker *w, const SimPdaKey *k) {
    const SimPdaMemo *m = &w->pda_memo[sim_pda_key_hash(k) & (SIM_PDA_MEMO_CAP - 1U)];
    return memcmp(&m->key, k, sizeof(*k)) == 0 ? m : NULL;
}

static inline void sim_pda_memo_put(TrjittSimWorker *w, const SimPdaKey *k,
                                    const uint8_t *addr, uint8_t bump) {
    SimPdaMemo *m = &w->pda_memo[sim_pda_key_hash(k) & (SIM_PDA_MEMO_CAP - 1U)];
    m->key  = *k;
    m->bump = bump;
    if (addr) memcpy(m->addr, addr, 32U);
    else      memset(m->addr, 0, 32U);
}

/* Handle `sol_invoke_signed_rust` (`is_rust = 1`) and `sol_invoke_signed_c` (`is_rust = 0`) */
static int sim_handle_cpi(TrjittSimWorker *w, SimCallFrame *f, TrjittNativeCtx *c, int is_rust) {
    /* 1. SIMD-0339 CPI base cost = 946 CU */
    if (c->cu < 946) {
        c->cu = 0;
        c->exit_code = TRJITT_HOST_EXIT_OOC;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
        return 1;
    }
    c->cu -= 946;

    if (f->depth >= TRJITT_SIM_MAX_CPI_DEPTH) {
        c->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_CALL_DEPTH;
        return 1;
    }

    uint64_t ix_va    = c->regs[1];
    uint64_t infos_va = c->regs[2];
    uint64_t infos_n  = c->regs[3];
    uint64_t seeds_va = c->regs[4];
    uint64_t seeds_n  = c->regs[5];

    if (infos_n > TRJITT_SIM_MAX_IX_ACCOUNTS || seeds_n > 16ULL) {
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
        return 1;
    }

    /* Derive PDA signers (`0 .. seeds_n - 1`) */
    f->n_signers_pda = 0U;
    if (seeds_n > 0ULL) {
        uint8_t outer_slices[16 * 16];
        if (!sim_vm_read(w, f, seeds_va, outer_slices, (size_t)seeds_n * 16U)) {
            c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return 1;
        }
        for (uint64_t s = 0ULL; s < seeds_n; s++) {
            uint64_t ptr = sim_rd64_le(outer_slices + s * 16U);
            uint64_t cnt = sim_rd64_le(outer_slices + s * 16U + 8U);
            int fatal = 0;
            if (!sim_derive_pda_from_vm(w, f, ptr, cnt, f->program_id, 0, NULL,
                                        f->signers_pda[s], &fatal) || fatal) {
                c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
                return 1;
            }
            f->n_signers_pda++;
        }
    }

    /* Validate caller's current frame state BEFORE entering child CPI (`invoke.glsl:24`) */
    uint8_t ix_hdr[80];
    size_t ix_hdr_sz = is_rust ? 80U : 40U;
    if (!sim_vm_read(w, f, ix_va, ix_hdr, ix_hdr_sz) ||
        !sim_vm_check_readable(w, f, infos_va, (size_t)infos_n * (is_rust ? 48U : 56U))) {
        c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
        return 1;
    }
    if (sim_verify_frame_changes(w, f) != 0) {
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return 1;
    }
    sim_sync_caller_meta(w, f);

    uint8_t child_pid[32];
    uint64_t metas_va = 0ULL, metas_n = 0ULL, data_va = 0ULL, data_len = 0ULL;
    if (is_rust) {
        /* Rust `Instruction`: accounts Vec (ptr@0, cap@8, len@16), data Vec (ptr@24, cap@32, len@40), program_id@48 */
        metas_va = sim_rd64_le(ix_hdr + 0U);
        metas_n  = sim_rd64_le(ix_hdr + 16U);
        data_va  = sim_rd64_le(ix_hdr + 24U);
        data_len = sim_rd64_le(ix_hdr + 40U);
        memcpy(child_pid, ix_hdr + 48U, 32U);
    } else {
        /* C `SolInstruction`: program_id_addr@0, accounts_addr@8, account_len@16, data_addr@24, data_len@32 */
        uint64_t pid_va = sim_rd64_le(ix_hdr + 0U);
        metas_va = sim_rd64_le(ix_hdr + 8U);
        metas_n  = sim_rd64_le(ix_hdr + 16U);
        data_va  = sim_rd64_le(ix_hdr + 24U);
        data_len = sim_rd64_le(ix_hdr + 32U);
        if (!sim_vm_read(w, f, pid_va, child_pid, 32U)) {
            c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return 1;
        }
    }

    /* Agave takes up to 10 KiB of data here. */
    if (metas_n <= TRJITT_SIM_MAX_IX_ACCOUNTS && data_len > 1024ULL && data_len <= 10240ULL) return sim_syscall_beyond(w, c);
    if (metas_n > TRJITT_SIM_MAX_IX_ACCOUNTS || data_len > 1024ULL) {
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
        return 1;
    }
    uint8_t child_data[1024];
    if (data_len > 0ULL && !sim_vm_read(w, f, data_va, child_data, (size_t)data_len)) {
        c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
        return 1;
    }

    /* Check `child_pid` is present in caller's accounts and executable */
    int prog_caller_slot = -1;
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        const SimIxAcctSlot *cs = f->accts[i].is_dup ? &f->accts[f->accts[i].dup_of] : &f->accts[i];
        if (memcmp(cs->pubkey, child_pid, 32U) == 0) { prog_caller_slot = (int)i; break; }
    }
    if (prog_caller_slot < 0) {
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS;
        return 1;
    }
    const SimIxAcctSlot *pcs = f->accts[prog_caller_slot].is_dup
                                   ? &f->accts[f->accts[prog_caller_slot].dup_of]
                                   : &f->accts[prog_caller_slot];
    if (!pcs->executable) {
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID;
        return 1;
    }

    /* Charge SIMD-0339 CPI translation overhead (`invoke.glsl:40`) */
    uint64_t trans_cost = data_len / 250ULL + (metas_n * 34ULL) / 250ULL + (infos_n * 80ULL) / 250ULL;
    if (c->cu < (int64_t)trans_cost) {
        c->cu = 0;
        c->exit_code = TRJITT_HOST_EXIT_OOC;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
        return 1;
    }
    c->cu -= (int64_t)trans_cost;

    uint32_t child_acct_ids[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t  child_tx_idxs[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t  child_sig[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t  child_wr[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t  child_cslot[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint64_t child_plen_va[TRJITT_SIM_MAX_IX_ACCOUNTS];

    for (uint32_t i = 0U; i < (uint32_t)metas_n; i++) {
        uint8_t m_pk[32];
        uint8_t m_is_sig = 0U, m_is_wr = 0U;
        if (is_rust) {
            /* Rust `AccountMeta` (34 B): pubkey[32]@0, is_signer@32, is_writable@33 */
            uint8_t raw[34];
            if (!sim_vm_read(w, f, metas_va + (uint64_t)i * 34ULL, raw, 34U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            memcpy(m_pk, raw, 32U);
            m_is_sig = raw[32];
            m_is_wr  = raw[33];
        } else {
            /* C `SolAccountMeta` (16 B): pubkey_addr@0, is_writable@8, is_signer@9 */
            uint8_t raw[16];
            if (!sim_vm_read(w, f, metas_va + (uint64_t)i * 16ULL, raw, 16U) ||
                !sim_vm_read(w, f, sim_rd64_le(raw), m_pk, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            m_is_wr  = raw[8];
            m_is_sig = raw[9];
        }
        if (m_is_sig > 1U || m_is_wr > 1U) {
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return 1;
        }

        int k = -1;
        for (uint32_t s = 0U; s < f->n_accts; s++) {
            const SimIxAcctSlot *cs = f->accts[s].is_dup ? &f->accts[f->accts[s].dup_of] : &f->accts[s];
            if (memcmp(cs->pubkey, m_pk, 32U) == 0) { k = (int)(f->accts[s].is_dup ? f->accts[s].dup_of : s); break; }
        }
        if (k < 0) {
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS;
            return 1;
        }
        /* Merge caller privileges across any duplicate entries in `f` */
        uint8_t caller_wr = 0U, caller_sig = 0U;
        for (uint32_t s = 0U; s < f->n_accts; s++) {
            uint32_t u = f->accts[s].is_dup ? f->accts[s].dup_of : s;
            if (u == (uint32_t)k) {
                caller_wr  |= f->accts[s].is_writable;
                caller_sig |= f->accts[s].is_signer;
            }
        }
        if (m_is_wr && !caller_wr) {
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION;
            return 1;
        }
        if (m_is_sig && !caller_sig) {
            int pda_ok = 0;
            for (uint32_t p = 0U; p < f->n_signers_pda; p++) {
                if (memcmp(f->signers_pda[p], m_pk, 32U) == 0) { pda_ok = 1; break; }
            }
            if (!pda_ok) {
                c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                w->pending_ix_err = TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION;
                return 1;
            }
        }

        /* Verify `AccountInfo` is supplied in `infos_va[0..infos_n)` (`supplied()` in `invoke.glsl`) */
        const SimIxAcctSlot *ks = &f->accts[k];
        uint64_t addr = ks->vm_base;
        uint64_t cur_k_len = sim_rd64_le(ks->abi_hdr + 80U);
        uint64_t len_ref_va = 0ULL;
        int found_info = 0;
        for (uint32_t j = 0U; j < (uint32_t)infos_n; j++) {
            uint8_t info_raw[56];
            size_t isz = is_rust ? 48U : 56U;
            uint64_t q = infos_va + (uint64_t)j * (uint64_t)isz;
            if (!sim_vm_read(w, f, q, info_raw, isz)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            if (sim_rd64_le(info_raw + 0U) != addr + 8ULL) continue;
            if (is_rust) {
                uint64_t lam_rc   = sim_rd64_le(info_raw + 8U);
                uint64_t slice_rc = sim_rd64_le(info_raw + 16U);
                uint64_t owner_va = sim_rd64_le(info_raw + 24U);
                uint8_t lam_box[8], slice_box[16];
                if (!sim_vm_read(w, f, lam_rc + 24ULL, lam_box, 8U) ||
                    !sim_vm_read(w, f, slice_rc + 24ULL, slice_box, 16U)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
                if (sim_rd64_le(lam_box) == addr + 72ULL &&
                    sim_rd64_le(slice_box) == addr + 88ULL &&
                    owner_va == addr + 40ULL &&
                    sim_rd64_le(slice_box + 8U) == cur_k_len) {
                    len_ref_va = slice_rc + 32ULL;
                    found_info = 1;
                    break;
                }
            } else {
                if (sim_rd64_le(info_raw + 8U)  == addr + 72ULL &&
                    sim_rd64_le(info_raw + 16U) == cur_k_len &&
                    sim_rd64_le(info_raw + 24U) == addr + 88ULL &&
                    sim_rd64_le(info_raw + 32U) == addr + 40ULL) {
                    len_ref_va = q + 16ULL;
                    found_info = 1;
                    break;
                }
            }
        }
        if (!found_info) {
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_ARGUMENT;
            return 1;
        }

        int unique = 1;
        for (uint32_t prev = 0U; prev < i; prev++) {
            if (child_acct_ids[prev] == ks->acct_key_id) {
                child_wr[prev]  |= m_is_wr;
                child_sig[prev] |= m_is_sig;
                m_is_wr  = child_wr[prev];
                m_is_sig = child_sig[prev];
                unique = 0;
            }
        }
        if (unique) {
            uint64_t acct_charge = cur_k_len / 250ULL;
            if (c->cu < (int64_t)acct_charge) {
                c->cu = 0;
                c->exit_code = TRJITT_HOST_EXIT_OOC;
                w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
                return 1;
            }
            c->cu -= (int64_t)acct_charge;
        }

        child_acct_ids[i] = ks->acct_key_id;
        child_tx_idxs[i]  = ks->tx_acct_idx;
        child_sig[i]      = m_is_sig;
        child_wr[i]       = m_is_wr;
        child_cslot[i]    = (uint8_t)k;
        child_plen_va[i]  = len_ref_va;
    }

    /* Record CPI `innerInstructions` entry in exact pre-order (`stackHeight = f->depth + 1`)
     * using inline storage for `<= 4` CPIs (`0` heap/mmap allocations on 95%+ of txs!) */
    if (w->collect_inner_ixs && w->active_res &&
        w->active_res->inner_ix_count < TRJITT_SIM_MAX_INNER_IXS) {
        TrjittSimResult *ar = w->active_res;
        if (!ar->inner_ixs) {
            ar->inner_ixs = ar->inline_inner_ixs;
            ar->inner_ix_cap = 4U;
        } else if (ar->inner_ix_count >= ar->inner_ix_cap) {
            uint32_t ncap = (ar->inner_ix_cap < 16U) ? 16U : TRJITT_SIM_MAX_INNER_IXS;
            TrjittSimInnerIx *nb = (TrjittSimInnerIx *)malloc(
                (size_t)ncap * sizeof(TrjittSimInnerIx));
            if (nb) {
                memcpy(nb, ar->inner_ixs, (size_t)ar->inner_ix_count * sizeof(TrjittSimInnerIx));
                if (ar->inner_ixs != ar->inline_inner_ixs) free(ar->inner_ixs);
                ar->inner_ixs    = nb;
                ar->inner_ix_cap = ncap;
            }
        }
        if (ar->inner_ixs && ar->inner_ix_count < ar->inner_ix_cap) {
            TrjittSimInnerIx *rec = &ar->inner_ixs[ar->inner_ix_count++];
            rec->outer_ix_index = (uint16_t)f->outer_ix_index;
            rec->stack_height   = (uint16_t)(f->depth + 1U);
            memcpy(rec->program_id, child_pid, 32U);
            rec->program_id_index = pcs->tx_acct_idx;
            rec->accounts_len     = (uint8_t)metas_n;
            memcpy(rec->accounts, child_tx_idxs, (size_t)metas_n);
            rec->data_len         = (uint16_t)data_len;
            if (data_len > 0ULL) memcpy(rec->data, child_data, (size_t)data_len);
        }
    }

    /* Clear `returnData` before entering child CPI (`invoke.glsl:86`) */
    if (w->active_res) {
        w->active_res->return_data.present = 0U;
        w->active_res->return_data.len     = 0U;
    }

    /* Sync `w->tx_cu_remaining` with caller's `c->cu` and execute child CPI synchronously */
    w->tx_cu_remaining = c->cu;
    int child_rc = sim_exec_frame(w, f->depth + 1U, f->outer_ix_index, child_pid,
                                  (uint32_t)metas_n, child_acct_ids, child_tx_idxs,
                                  child_sig, child_wr, child_cslot, child_plen_va,
                                  child_data, (uint32_t)data_len);
    w->cur_depth = f->depth;
    c->cu = w->tx_cu_remaining;

    if (child_rc != 0) {
        c->exit_code = (w->tx_cu_remaining <= 0 &&
                        w->pending_ix_err == TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET)
                           ? TRJITT_HOST_EXIT_OOC
                           : TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return 1;
    }
    if (w->commit_rc != 0) {
        /* The callee succeeded; taking over what it did is where the caller fails. */
        sim_append_log(w, "Account data size realloc limited to %u in inner instructions",
                       TRJITT_SIM_MAX_DATA_GROWTH);
        w->commit_rc      = 0;
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_REALLOC;
        c->exit_code      = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return 1;
    }
    c->regs[0] = 0ULL;
    return 0; /* Notice: NO `regions_unchanged` hint because child CPI may have upgraded CoW regions! */
}

/* One memory syscall that reached the host only because the frame has closed growth windows
 * (`sim_learn_frame` weighs the two against each other). */
static inline void sim_count_small_mem(SimCallFrame *f, uint64_t n) {
    if (n <= 128ULL) f->small_mem++;
}

/* Keep one chunk pending until another byte arrives. Only the last chunk
 * can be a single-chunk root, and only the last parent gets the root flag.
 * Each set bit of chunks represents a complete subtree on the stack. */
typedef struct SimBlake3Stream {
    uint8_t chunk[1024];
    uint32_t stack[64][8];
    uint64_t chunks;
    size_t used, depth;
} SimBlake3Stream;

static const uint32_t sim_b3_iv[8] = {
    0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
    0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
};

static void sim_b3_parent(SimBlake3Stream *s, uint32_t cv[8], int final) {
    uint32_t m[16];
    memcpy(m, s->stack[--s->depth], 32);
    memcpy(m + 8, cv, 32);
    memcpy(cv, sim_b3_iv, 32);
    sim_blake3_compress(cv, m, 0, 64, 4U | (final && !s->depth ? 8U : 0U));
}

/* Nonempty leaf of a multi-chunk message. Fold equal-sized siblings on
 * push, or the entire left frontier on the final leaf. */
static void sim_b3_chunk(SimBlake3Stream *s, uint8_t *out) {
    uint32_t cv[8];
    memcpy(cv, sim_b3_iv, 32);
    for (size_t off = 0; off < s->used; off += 64) {
        size_t n = s->used - off;
        if (n > 64) n = 64;
        if (n < 64) memset(s->chunk + off + n, 0, 64 - n);
        uint32_t m[16];
        for (unsigned j = 0; j < 16; j++) m[j] = sim_rd32_le(s->chunk + off + 4 * j);
        uint32_t flags = (off == 0 ? 1U : 0U) | (off + n == s->used ? 2U : 0U);
        sim_blake3_compress(cv, m, s->chunks, (uint32_t)n, flags);
    }
    if (out) {
        while (s->depth) sim_b3_parent(s, cv, 1);
        memcpy(out, cv, 32);
    } else {
        for (uint64_t n = ++s->chunks; !(n & 1U); n >>= 1) sim_b3_parent(s, cv, 0);
        memcpy(s->stack[s->depth++], cv, 32);
        s->used = 0;
    }
}

static void sim_b3_final(SimBlake3Stream *s, uint8_t out[32]) {
    if (!s->chunks) sim_blake3_hash(s->chunk, s->used, out);
    else sim_b3_chunk(s, out);
}

/* Syscall and store-fault handler behind `TrjittNativeCtx.syscall_trampoline`. */
static int64_t sim_syscall_dispatch(TrjittNativeCtx *c) {
    TrjittSimWorker *w = (TrjittSimWorker *)trjitt_host_ctx_data(c);
    SimCallFrame    *f = &w->frames[w->cur_depth - 1U];

    /* 1. Handle `64 B` Sparse-CoW store trap-and-retry (`TRJITT_FAULT_STORE_AV`)! */
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        if (sim_handle_cow_fault(w, f, c->fault_vaddr, c->fault_len ? c->fault_len : 1U) == 0) {
            c->fault_vaddr = 0ULL;
            c->fault_len   = 0U;
            c->fault_kind  = 0U;
            c->exit_code   = 0U;
            return 0;
        }
        c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
        return (int64_t)c->exit_code;
    }

    int regions_mutated = 0;

    switch (c->syscall_id) {
        case SIM_SYS_MEMCPY:
        case SIM_SYS_MEMMOVE: {
            uint64_t dst = c->regs[1], src = c->regs[2], n = c->regs[3];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (c->syscall_id == SIM_SYS_MEMCPY && n > 0ULL && dst < src + n && src < dst + n) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            if (c->syscall_id == SIM_SYS_MEMCPY) sim_count_small_mem(f, n);
            uint8_t       *dp = (n > 0ULL) ? sim_vm_span(f, dst, (size_t)n, 1) : NULL;
            const uint8_t *sp = dp ? sim_vm_span(f, src, (size_t)n, 0) : NULL;
            if (sp) {
                memmove(dp, sp, (size_t)n);
            } else if (n > 0ULL) {
                uint8_t stack_tmp[2048];
                /* What is readable is there, so `n` is no longer than the guest's memory. */
                if (!sim_vm_check_readable(w, f, src, (size_t)n)) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                uint8_t *tmp = (n <= sizeof(stack_tmp)) ? stack_tmp : (uint8_t *)malloc((size_t)n);
                if (!tmp) return sim_syscall_beyond(w, c);
                int ok = sim_vm_read(w, f, src, tmp, (size_t)n) &&
                         sim_vm_write(w, f, tmp, dst, (size_t)n, &regions_mutated);
                if (tmp != stack_tmp) free(tmp);
                if (!ok) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_MEMSET: {
            uint64_t dst = c->regs[1], val = c->regs[2], n = c->regs[3];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            sim_count_small_mem(f, n);
            uint8_t *dp = (n > 0ULL) ? sim_vm_span(f, dst, (size_t)n, 1) : NULL;
            if (dp) {
                memset(dp, (int)(val & 0xFFULL), (size_t)n);
            } else if (n > 0ULL) {
                uint8_t fill[512];
                memset(fill, (int)(val & 0xFFULL), (n < sizeof(fill)) ? (size_t)n : sizeof(fill));
                uint64_t done = 0ULL;
                while (done < n) {
                    size_t chunk = (n - done > sizeof(fill)) ? sizeof(fill) : (size_t)(n - done);
                    if (!sim_vm_write(w, f, fill, dst + done, chunk, &regions_mutated)) {
                        c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        return 1;
                    }
                    done += (uint64_t)chunk;
                }
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_MEMCMP: {
            uint64_t s1 = c->regs[1], s2 = c->regs[2], n = c->regs[3], res_va = c->regs[4];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (!sim_vm_write(w, f, NULL, res_va, 4U, &regions_mutated)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            sim_count_small_mem(f, n);
            int32_t diff = 0;
            uint64_t done = 0ULL;
            uint8_t b1[512], b2[512];
            while (done < n) {
                size_t chunk = (n - done > sizeof(b1)) ? sizeof(b1) : (size_t)(n - done);
                const uint8_t *p1 = sim_vm_span(f, s1 + done, chunk, 0);
                const uint8_t *p2 = sim_vm_span(f, s2 + done, chunk, 0);
                if (!p1) { if (!sim_vm_read(w, f, s1 + done, b1, chunk)) goto cmp_fault; p1 = b1; }
                if (!p2) { if (!sim_vm_read(w, f, s2 + done, b2, chunk)) goto cmp_fault; p2 = b2; }
                if (diff == 0 && memcmp(p1, p2, chunk) != 0) {
                    size_t k = 0U;
                    while (p1[k] == p2[k]) k++;
                    diff = (int32_t)p1[k] - (int32_t)p2[k];
                }
                done += (uint64_t)chunk;
                continue;
            cmp_fault:
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            uint8_t rb[4];
            memcpy(rb, &diff, 4U);
            if (!sim_vm_write(w, f, rb, res_va, 4U, &regions_mutated)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_ALLOC_FREE: {
            uint64_t sz = c->regs[1], free_va = c->regs[2];
            if (free_va == 0ULL) {
                uint64_t aligned = (f->heap_bump + 7ULL) & ~7ULL;
                if (sz <= c->heap_len && aligned <= c->heap_len - sz) {
                    c->regs[0]   = 0x300000000ULL + aligned;
                    f->heap_bump = aligned + sz;
                } else {
                    c->regs[0] = 0ULL;
                }
            } else {
                c->regs[0] = 0ULL;
            }
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_GET_STACK_HEIGHT: {
            if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 100;
            c->regs[0] = (uint64_t)f->depth;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_LOG: {
            uint64_t msg_va = c->regs[1], len = c->regs[2];
            uint64_t cost = (len > 100ULL) ? len : 100ULL;
            if (c->cu < 0 || (uint64_t)c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (!sim_vm_check_readable(w, f, msg_va, (size_t)len)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            if (!sim_vm_utf8(w, f, msg_va, (size_t)len)) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
            if (w->collect_logs) {
                char msg[960];
                size_t cp = (len < sizeof(msg) - 1U) ? (size_t)len : (sizeof(msg) - 1U);
                if (cp > 0U) (void)sim_vm_read(w, f, msg_va, (uint8_t *)msg, cp);
                msg[cp] = '\0';
                sim_append_log(w, "Program log: %s", msg);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_LOG_64: {
            if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 100;
            if (w->collect_logs) {
                sim_append_log(w, "Program log: 0x%" PRIx64 ", 0x%" PRIx64 ", 0x%" PRIx64
                               ", 0x%" PRIx64 ", 0x%" PRIx64,
                               c->regs[1], c->regs[2], c->regs[3], c->regs[4], c->regs[5]);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_LOG_PUBKEY: {
            if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 100;
            uint8_t pk[32];
            if (!sim_vm_read(w, f, c->regs[1], pk, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            if (w->collect_logs) {
                char b58[45];
                trjitt_sim_base58_encode32(pk, b58);
                sim_append_log(w, "Program log: %s", b58);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_LOG_CU: {
            if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 100;
            if (w->collect_logs) {
                sim_append_log(w, "Program consumption: %" PRId64 " units remaining", c->cu);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_LOG_DATA: {
            uint64_t arr_va = c->regs[1], cnt = c->regs[2];
            if (cnt > 64ULL || !sim_vm_check_readable(w, f, arr_va, (size_t)cnt * 16U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            uint64_t base_cost = 100ULL + 100ULL * cnt;
            if (c->cu < (int64_t)base_cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)base_cost;

            char log_line[1000];
            size_t lpos = (size_t)snprintf(log_line, sizeof(log_line), "Program data:");
            for (uint64_t i = 0ULL; i < cnt; i++) {
                uint8_t sl[16];
                (void)sim_vm_read(w, f, arr_va + i * 16ULL, sl, 16U);
                uint64_t ptr = sim_rd64_le(sl), sz = sim_rd64_le(sl + 8U);
                if (!sim_vm_check_readable(w, f, ptr, (size_t)sz)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
                if (c->cu < (int64_t)sz) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
                c->cu -= (int64_t)sz;
                if (w->collect_logs && sz <= 512ULL && lpos + 8U < sizeof(log_line)) {
                    uint8_t raw[512];
                    if (sz > 0ULL) (void)sim_vm_read(w, f, ptr, raw, (size_t)sz);
                    log_line[lpos++] = ' ';
                    sim_base64_encode(raw, (size_t)sz, log_line + lpos, sizeof(log_line) - lpos);
                    lpos += strlen(log_line + lpos);
                }
            }
            if (w->collect_logs) sim_append_log(w, "%s", log_line);
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_GET_CLOCK:
        case SIM_SYS_GET_RENT:
        case SIM_SYS_GET_LAST_RESTART_SLOT:
        case SIM_SYS_GET_EPOCH_SCHEDULE: {
            const uint8_t *src = NULL;
            uint8_t restart[8];
            size_t sz = 0U;
            if (c->syscall_id == SIM_SYS_GET_CLOCK) {
                src = w->snap->sysvar_clock_raw; sz = 40U;
            } else if (c->syscall_id == SIM_SYS_GET_RENT) {
                src = w->snap->sysvar_rent_padded; sz = 24U;
            } else if (c->syscall_id == SIM_SYS_GET_LAST_RESTART_SLOT) {
                sim_last_restart_slot(w->snap, restart);
                src = restart; sz = 8U;
            } else {
                src = w->snap->sysvar_epoch_padded; sz = 40U;
            }
            int64_t cost = 100 + (int64_t)sz;
            if (c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= cost;
            if (!sim_vm_write(w, f, src, c->regs[1], sz, &regions_mutated)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_GET_SYSVAR: {
            uint64_t id_va = c->regs[1], dst_va = c->regs[2], off = c->regs[3], len = c->regs[4];
            uint64_t extra = (len / 250ULL > 10ULL) ? (len / 250ULL) : 10ULL;
            if (c->cu < (int64_t)(100ULL + extra)) {
                c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1;
            }
            c->cu -= (int64_t)(100ULL + extra);
            uint8_t sys_pk[32];
            if (!sim_vm_read(w, f, id_va, sys_pk, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            const uint8_t *raw = NULL;
            uint8_t restart[8];
            uint64_t raw_len = 0ULL;
            if (memcmp(sys_pk, SIM_SYSVAR_LAST_RESTART_SLOT_ID, 32U) == 0) {
                sim_last_restart_slot(w->snap, restart);
                raw = restart; raw_len = 8ULL;
            } else if (memcmp(sys_pk, SIM_SYSVAR_CLOCK_ID, 32U) == 0) {
                raw = w->snap->sysvar_clock_raw; raw_len = 40ULL;
            } else if (memcmp(sys_pk, SIM_SYSVAR_RENT_ID, 32U) == 0) {
                raw = w->snap->sysvar_rent_raw; raw_len = 17ULL;
            } else if (memcmp(sys_pk, SIM_SYSVAR_EPOCH_SCHED_ID, 32U) == 0) {
                raw = w->snap->sysvar_epoch_raw; raw_len = 33ULL;
            } else {
                for (uint32_t k = 0U; k < 3U; k++) {
                    if (memcmp(sys_pk, SIM_SYSVARS_WITHOUT_SOURCE[k], 32U) == 0) return sim_syscall_beyond(w, c);
                }
                c->regs[0] = 2ULL; /* Sysvar not found */
                trjitt_host_regions_unchanged(c);
                return 0;
            }
            if (off > raw_len || len > raw_len - off) {
                c->regs[0] = 1ULL; /* Offset+length out of sysvar bounds */
                trjitt_host_regions_unchanged(c);
                return 0;
            }
            if (len > 0ULL && !sim_vm_write(w, f, raw + off, dst_va, (size_t)len, &regions_mutated)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_SET_RETURN_DATA: {
            uint64_t ptr = c->regs[1], len = c->regs[2];
            if (len > TRJITT_SIM_MAX_RETURN_DATA) {
                c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                return 1;
            }
            int64_t cost = 100 + (int64_t)(len / 250ULL);
            if (c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= cost;
            uint8_t tmp[TRJITT_SIM_MAX_RETURN_DATA];
            if (len > 0ULL && !sim_vm_read(w, f, ptr, tmp, (size_t)len)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            if (w->active_res) {
                w->active_res->return_data.present = 1U;
                w->active_res->return_data.len     = (uint16_t)len;
                memcpy(w->active_res->return_data.program_id, f->program_id, 32U);
                if (len > 0ULL) memcpy(w->active_res->return_data.data, tmp, (size_t)len);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_GET_RETURN_DATA: {
            uint64_t dst_va = c->regs[1], cap = c->regs[2], pid_va = c->regs[3];
            uint64_t rlen = (w->active_res && w->active_res->return_data.present)
                                ? (uint64_t)w->active_res->return_data.len : 0ULL;
            uint64_t n = (cap < rlen) ? cap : rlen;
            int64_t cost = 100 + (int64_t)((n + 32ULL) / 250ULL);
            if (c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= cost;
            if (n > 0ULL) {
                if (!sim_vm_write(w, f, w->active_res->return_data.data, dst_va,
                                  (size_t)n, &regions_mutated) ||
                    !sim_vm_write(w, f, w->active_res->return_data.program_id, pid_va,
                                  32U, &regions_mutated)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
            }
            c->regs[0] = rlen;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_SHA256:
        case SIM_SYS_SHA512:
        case SIM_SYS_KECCAK256:
        case SIM_SYS_BLAKE3: {
            uint64_t arr_va = c->regs[1], cnt = c->regs[2], out_va = c->regs[3];
            if (c->cu < 85) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 85;
            if (cnt > 20000ULL || !sim_vm_check_readable(w, f, arr_va, (size_t)cnt * 16U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            union {
                SimSha256 sha;
                SimSha512 sha512;
                SimKeccak256 kec;
                SimBlake3Stream b3;
            } hash;
            if (c->syscall_id == SIM_SYS_SHA256) sim_sha256_init(&hash.sha);
            else if (c->syscall_id == SIM_SYS_SHA512) sim_sha512_init(&hash.sha512);
            else if (c->syscall_id == SIM_SYS_KECCAK256) sim_keccak256_init(&hash.kec);
            else hash.b3.chunks = hash.b3.used = hash.b3.depth = 0;

            for (uint64_t i = 0ULL; i < cnt; i++) {
                uint8_t sl[16];
                (void)sim_vm_read(w, f, arr_va + i * 16ULL, sl, 16U);
                uint64_t ptr = sim_rd64_le(sl), sz = sim_rd64_le(sl + 8U);
                if (!sim_vm_check_readable(w, f, ptr, (size_t)sz)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
                uint64_t scost = (sz / 2ULL > 10ULL) ? (sz / 2ULL) : 10ULL;
                if (c->cu < (int64_t)scost) {
                    c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1;
                }
                c->cu -= (int64_t)scost;

                uint8_t chunk[512];
                uint64_t done = 0ULL;
                while (done < sz) {
                    if (c->syscall_id == SIM_SYS_BLAKE3) {
                        if (hash.b3.used == sizeof(hash.b3.chunk)) sim_b3_chunk(&hash.b3, NULL);
                        size_t take = sizeof(hash.b3.chunk) - hash.b3.used;
                        if (take > sz - done) take = (size_t)(sz - done);
                        (void)sim_vm_read(w, f, ptr + done, hash.b3.chunk + hash.b3.used, take);
                        hash.b3.used += take;
                        done += take;
                        continue;
                    }
                    size_t take = (sz - done > sizeof(chunk)) ? sizeof(chunk) : (size_t)(sz - done);
                    (void)sim_vm_read(w, f, ptr + done, chunk, take);
                    if (c->syscall_id == SIM_SYS_SHA256) {
                        sim_sha256_update(&hash.sha, chunk, take);
                    } else if (c->syscall_id == SIM_SYS_SHA512) {
                        sim_sha512_update(&hash.sha512, chunk, take);
                    } else if (c->syscall_id == SIM_SYS_KECCAK256) {
                        sim_keccak256_update(&hash.kec, chunk, take);
                    }
                    done += (uint64_t)take;
                }
            }
            uint8_t digest[64];
            const size_t digest_len = (c->syscall_id == SIM_SYS_SHA512) ? 64U : 32U;
            if (c->syscall_id == SIM_SYS_SHA256) sim_sha256_final(&hash.sha, digest);
            else if (c->syscall_id == SIM_SYS_SHA512) sim_sha512_final(&hash.sha512, digest);
            else if (c->syscall_id == SIM_SYS_KECCAK256) sim_keccak256_final(&hash.kec, digest);
            else sim_b3_final(&hash.b3, digest);

            if (!sim_vm_write(w, f, digest, out_va, digest_len, &regions_mutated)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            c->regs[0] = 0ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_CREATE_PDA: {
            if (c->cu < 1500) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 1500;
            uint8_t pid[32], derived[32];
            if (!sim_vm_read(w, f, c->regs[3], pid, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            int fatal = 0;
            int ok;
            SimPdaKey key;
            int keyed = sim_pda_key_from_vm(w, f, c->regs[1], c->regs[2], pid,
                                            SIM_PDA_MEMO_CREATE, &key);
            const SimPdaMemo *memo = keyed ? sim_pda_memo_find(w, &key) : NULL;
            if (memo) {
                ok = memo->bump != 0U;
                memcpy(derived, memo->addr, 32U);
                w->pda_memo_hits++;
            } else {
                ok = sim_derive_pda_from_vm(w, f, c->regs[1], c->regs[2], pid, 1,
                                            NULL, derived, &fatal);
                if (fatal) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
                if (keyed) sim_pda_memo_put(w, &key, ok ? derived : NULL, ok ? 1U : 0U);
            }
            if (!ok) {
                c->regs[0] = 1ULL;
            } else {
                if (!sim_vm_write(w, f, derived, c->regs[4], 32U, &regions_mutated)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
                c->regs[0] = 0ULL;
            }
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_TRY_FIND_PDA: {
            if (c->cu < 1500) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 1500;
            uint8_t pid[32], derived[32];
            if (c->regs[2] > 16ULL || !sim_vm_check_readable(w, f, c->regs[1], (size_t)c->regs[2] * 16U) ||
                !sim_vm_read(w, f, c->regs[3], pid, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                return 1;
            }
            SimPdaKey key;
            int keyed = sim_pda_key_from_vm(w, f, c->regs[1], c->regs[2], pid,
                                            SIM_PDA_MEMO_FIND, &key);
            const SimPdaMemo *memo = keyed ? sim_pda_memo_find(w, &key) : NULL;
            /* Bumps 255 down to `first` are still to be tried. A remembered answer starts at
             * the bump that succeeds, after paying for the ones above it; with no bump that
             * succeeds it pays for all 255 and reports failure. */
            int first = 255;
            if (memo) {
                int64_t skipped = (int64_t)(255U - (uint32_t)memo->bump) * 1500;
                if (c->cu >= skipped) {
                    c->cu -= skipped;
                    first = (int)memo->bump;
                    w->pda_memo_hits++;
                } else {
                    memo = NULL; /* not enough units to get there: the search runs out where it always did */
                }
            }
            for (int b = first; b >= 1; b--) {
                uint8_t bump = (uint8_t)b;
                int fatal = 0;
                int ok;
                if (memo && b == first) {
                    ok = 1;
                    memcpy(derived, memo->addr, 32U);
                } else {
                    ok = sim_derive_pda_from_vm(w, f, c->regs[1], c->regs[2], pid, 1,
                                                &bump, derived, &fatal);
                }
                if (fatal) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
                if (ok) {
                    if (keyed && !memo) sim_pda_memo_put(w, &key, derived, bump);
                    if (!sim_vm_write(w, f, derived, c->regs[4], 32U, &regions_mutated) ||
                        !sim_vm_write(w, f, &bump,   c->regs[5], 1U,  &regions_mutated)) {
                        c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        return 1;
                    }
                    c->regs[0] = 0ULL;
                    if (!regions_mutated) trjitt_host_regions_unchanged(c);
                    return 0;
                }
                if (c->cu < 1500) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
                c->cu -= 1500;
            }
            if (keyed && !memo) sim_pda_memo_put(w, &key, NULL, 0U);
            c->regs[0] = 1ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_CURVE_VALIDATE: {
            uint8_t point[32];
            if (c->regs[1] != 0ULL) return sim_syscall_beyond(w, c);
            if (c->cu < 159) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 159;
            if (!sim_vm_read(w, f, c->regs[2], point, 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            SimGe25519 p;
            c->regs[0] = sim_ed25519_decompress_any(point, &p) ? 0ULL : 1ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_CURVE_MSM: {
            const uint64_t curve = c->regs[1], scalars_va = c->regs[2], points_va = c->regs[3], n = c->regs[4];
            if (n > 512ULL) {
                c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
                return 1;
            }
            if (curve != 0ULL) return sim_syscall_beyond(w, c);
            const int64_t cost = 2273 + 758 * (int64_t)(n > 0ULL ? n - 1ULL : 0ULL);
            if (c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= cost;
            if (!sim_vm_check_readable(w, f, scalars_va, (size_t)n * 32U) ||
                !sim_vm_check_readable(w, f, points_va, (size_t)n * 32U)) {
                c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                return 1;
            }
            SimGe25519 sum = { sim_fe_zero(), sim_fe_one(), sim_fe_one(), sim_fe_zero() };
            int ok = 1;
            for (uint64_t i = 0ULL; i < n && ok; i++) {
                uint8_t scalar[32], point[32];
                SimGe25519 p;
                (void)sim_vm_read(w, f, scalars_va + i * 32ULL, scalar, 32U);
                (void)sim_vm_read(w, f, points_va + i * 32ULL, point, 32U);
                ok = sim_sc_is_canonical(scalar) && sim_ed25519_decompress_any(point, &p);
                if (ok) sum = sim_ge_add(sum, sim_ge_scalarmult(p, scalar, 32U));
            }
            if (ok) {
                uint8_t out[32];
                sim_ge_compress(sum, out);
                if (!sim_vm_write(w, f, out, c->regs[5], 32U, &regions_mutated)) {
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return 1;
                }
            }
            c->regs[0] = ok ? 0ULL : 1ULL;
            if (!regions_mutated) trjitt_host_regions_unchanged(c);
            return 0;
        }

        case SIM_SYS_INVOKE_SIGNED_RUST:
            return sim_handle_cpi(w, f, c, 1);

        case SIM_SYS_INVOKE_SIGNED_C:
            return sim_handle_cpi(w, f, c, 0);

        case SIM_SYS_ABORT:
        case SIM_SYS_PANIC:
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
            return 1;

        default:
            return sim_syscall_beyond(w, c);
    }
}

/* `TrjittNativeCtx.syscall_trampoline`, shared by native code and the lockstep interpreter.
 * Running out of compute units inside a syscall is `ComputationalBudgetExceeded`; the VM's own
 * meter running out between syscalls is reported differently (`sim_finish_sbpf_frame`). */
static int64_t sim_host_syscall_trampoline(TrjittNativeCtx *c) {
    TrjittSimWorker *w = (TrjittSimWorker *)trjitt_host_ctx_data(c);
    int64_t rc = sim_syscall_dispatch(c);
    if (c->exit_code == TRJITT_HOST_EXIT_OOC && w->pending_ix_err == TRJITT_SIM_OK) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
    }
    return rc;
}

/* ============================================================================
 * 9. Frame Preparation, Execution & Multi-Instruction Transaction Driver
 * ============================================================================ */

/* A byte range of a frame image. */
typedef struct SimSpan { uint32_t lo, hi; } SimSpan;
#define SIM_MAX_SPANS (2U * TRJITT_SIM_MAX_IX_ACCOUNTS + 2U)

/* The image bytes the frame's last layout and run may have left non-zero, ascending: all of the
 * layout except the growth windows nothing could store to. Every other image byte is zero. */
static uint32_t sim_image_spans(const SimCallFrame *f, SimSpan out[SIM_MAX_SPANS]) {
    if (f->image_len == 0U) return 0U;
    uint32_t n = 0U;
    out[n++] = (SimSpan){ 0U, 8U };
    for (uint32_t i = 0U; i <= f->n_accts; i++) {
        SimSpan part[2];
        uint32_t np = 0U;
        if (i == f->n_accts) {
            part[np++] = (SimSpan){ (uint32_t)(f->trailer_buf - f->image), f->image_len };
        } else {
            const SimIxAcctSlot *s = &f->accts[i];
            uint32_t at = (uint32_t)(s->abi_hdr - f->image);
            if (s->is_dup) {
                part[np++] = (SimSpan){ at, at + 8U };
            } else {
                uint32_t body = 88U;
                if (s->staged) {
                    body += (uint32_t)s->payload_cap - (s->pad_open ? 0U : TRJITT_SIM_MAX_DATA_GROWTH);
                }
                uint32_t rent = (uint32_t)(s->rent_buf - f->image);
                part[np++] = (SimSpan){ at, at + body };
                part[np++] = (SimSpan){ rent, rent + 8U };
            }
        }
        for (uint32_t k = 0U; k < np; k++) {
            if (part[k].lo <= out[n - 1U].hi) out[n - 1U].hi = part[k].hi;
            else                              out[n++] = part[k];
        }
    }
    return n;
}

/* Zero what `[lo, hi)` shares with the spans. Calls come in ascending order; `*k` remembers how
 * far the list is used up. */
static void sim_clear_spans(uint8_t *image, const SimSpan *sp, uint32_t n, uint32_t *k,
                            uint32_t lo, uint32_t hi) {
    while (*k < n && sp[*k].hi <= lo) (*k)++;
    for (uint32_t i = *k; i < n && sp[i].lo < hi; i++) {
        uint32_t a = (sp[i].lo > lo) ? sp[i].lo : lo;
        uint32_t b = (sp[i].hi < hi) ? sp[i].hi : hi;
        sim_zero_span(image + a, (size_t)(b - a));
    }
}

static int sim_prepare_frame(TrjittSimWorker *w,
                             uint32_t depth,
                             uint32_t outer_ix_index,
                             const uint8_t program_id[32],
                             uint32_t n_accts,
                             const uint32_t *acct_ids,
                             const uint8_t *tx_indices,
                             const uint8_t *is_sig,
                             const uint8_t *is_wr,
                             const uint8_t *caller_slots,
                             const uint64_t *parent_len_vas,
                             const uint8_t *ix_data,
                             uint32_t ix_len,
                             SimCallFrame **out_frame) {
    if (ix_len > SIM_MAX_IX_DATA) return sim_beyond_engine(w);
    if (depth < 1U || depth > TRJITT_SIM_MAX_CPI_DEPTH || n_accts > TRJITT_SIM_MAX_IX_ACCOUNTS) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA;
        return -1;
    }
    SimCallFrame *f = &w->frames[depth - 1U];
    SimSpan  old[SIM_MAX_SPANS];
    uint32_t n_old = sim_image_spans(f, old), old_at = 0U;

    const uint32_t last_n_accts = f->n_accts;
    f->depth          = depth;
    f->outer_ix_index = outer_ix_index;
    memcpy(f->program_id, program_id, 32U);
    f->n_accts        = n_accts;
    f->heap_bump      = 0ULL;
    f->n_signers_pda  = 0U;
    f->small_mem      = 0U;
    f->n_mapped       = 0U;
    f->n_closed_pads  = 0U;
    f->mapped_max     = 0U;
    f->mapped_bytes   = 0U;
    /* Slots past the last run's own accounts describe some older layout. */
    const uint32_t n_known = f->clean_known ? last_n_accts : 0U;
    f->clean_known    = 0U;
    int32_t prog_idx  = sim_snap_lookup_prog(w->snap, program_id);
    f->prog_entry     = (prog_idx >= 0) ? &w->snap->progs[prog_idx] : NULL;
    const TrjittSimProgram *last_prog = f->prog;    /* compared, never followed */
    f->prog           = f->prog_entry ? f->prog_entry->p : NULL;
    f->streak         = (f->prog != last_prog || n_accts != last_n_accts) ? 0U
                      : (f->streak < UINT8_MAX) ? (uint8_t)(f->streak + 1U) : UINT8_MAX;

    /* Lay the serialized instruction input out in the frame image. Headers, duplicate markers,
     * rent epochs and the trailer always live there. An account's payload (data plus the 10,240 B
     * growth window) is staged into the image when it is small enough and the image has room;
     * otherwise it stays mapped copy-on-write and the image simply continues after it. Builtins
     * never read payloads, so their frames stage none.
     *
     * A staged account's growth window has to read as zeros. It starts closed to stores, and a
     * window that was closed during the last run needs no look at all: only the parts of it that
     * the last layout used for something else are cleared (`sim_clear_spans`). A window opens
     * when a program stores to it, and from then on starts open for that account slot of that
     * program. */
    const int stage_payloads = (f->prog != NULL);
    const int lockstep_lane  = (w->is_simd_mode && depth == 1U);
    const int inline_mem     = f->prog && (__atomic_load_n(&f->prog->inline_mem, __ATOMIC_RELAXED) &
                                           (f->streak >= SIM_STREAK_MIN
                                                ? (SIM_INLINE_ALWAYS | SIM_INLINE_STREAK)
                                                : SIM_INLINE_ALWAYS)) != 0U;
    const int all_open       = lockstep_lane || inline_mem;
    const uint64_t stage_max = (inline_mem && !lockstep_lane) ? SIM_STAGE_MAX_INLINE : SIM_STAGE_MAX_ACCT;
    const uint64_t open_slots = f->prog ? __atomic_load_n(&f->prog->pad_slots, __ATOMIC_RELAXED) : 0ULL;
    uint64_t image_room = (uint64_t)SIM_IMAGE_BYTES - 8ULL - (uint64_t)n_accts * 104ULL - 2048ULL;
    uint8_t *img = f->image;
    sim_wr64_le(img, (uint64_t)n_accts);
    img += 8U;
    uint64_t va_cur = 0x400000008ULL;

    for (uint32_t i = 0U; i < n_accts; i++) {
        SimIxAcctSlot *s = &f->accts[i];
        /* What the last run left at this slot's place in the image, if it is known to be a
         * snapshot record's bytes. Nothing written so far reaches past `img`. */
        const SimAcctRec *left_rec  = (i < n_known && s->staged) ? s->clean_rec : NULL;
        const uint8_t    *left_data = s->img_data;
        memset(s, 0, sizeof(*s));
        s->acct_key_id   = acct_ids[i];
        s->tx_acct_idx   = tx_indices ? tx_indices[i] : (uint8_t)i;
        s->is_signer     = is_sig[i] ? 1U : 0U;
        s->is_writable   = is_wr[i]  ? 1U : 0U;
        s->caller_slot   = caller_slots ? caller_slots[i] : 0U;
        s->parent_len_va = parent_len_vas ? parent_len_vas[i] : 0ULL;
        s->vm_base       = va_cur;
        s->abi_hdr       = img;

        int dup_j = -1;
        for (uint32_t j = 0U; j < i; j++) {
            if (f->accts[j].acct_key_id == acct_ids[i]) { dup_j = (int)j; break; }
        }
        if (dup_j >= 0) {
            s->is_dup = 1U;
            s->dup_of = (uint8_t)dup_j;
            sim_wr64_le(img, (uint64_t)dup_j);
            img    += 8U;
            va_cur += 8ULL;
            continue;
        }

        uint64_t lam = 0ULL, dlen = 0ULL, rent_ep = UINT64_MAX;
        uint8_t  exec_fl = 0U;
        sim_read_acct_meta(w, acct_ids[i], s->pubkey, s->snap_owner,
                           &lam, &dlen, &rent_ep, &exec_fl);
        s->executable     = exec_fl;
        s->entry_lamports = lam;
        s->snap_lamports  = lam;
        s->entry_len      = dlen;
        s->snap_len       = dlen;
        s->payload_va     = va_cur + 88ULL;
        s->payload_cap    = ((dlen + 7ULL) & ~7ULL) + TRJITT_SIM_MAX_DATA_GROWTH;

        img[0] = 0xFFU;
        img[1] = s->is_signer;
        img[2] = s->is_writable;
        img[3] = s->executable;
        sim_wr32_le(img + 4U, 0U);
        memcpy(img + 8U,  s->pubkey,     32U);
        memcpy(img + 40U, s->snap_owner, 32U);
        sim_wr64_le(img + 72U, lam);
        sim_wr64_le(img + 80U, dlen);
        img += 88U;

        if (stage_payloads && dlen <= stage_max && s->payload_cap <= image_room) {
            uint64_t used = s->payload_cap - TRJITT_SIM_MAX_DATA_GROWTH;
            uint32_t pad  = (uint32_t)(img - f->image) + (uint32_t)used;
            s->staged   = 1U;
            s->pad_open = (all_open || ((open_slots >> (i & 63U)) & 1ULL)) ? 1U : 0U;
            s->img_data = img;
            /* Batches of quotes lay the same accounts out in the same places. */
            if (!(left_rec && left_data == img && left_rec == sim_slot_rec(w, s) &&
                  dlen == left_rec->data_len &&
                  (w->cow_lines_used == 0U || !sim_cow_acct_find(w, s->acct_key_id)))) {
                sim_stage_in(w, s, dlen);
            }
            if (used > dlen) memset(img + dlen, 0, (size_t)(used - dlen));
            sim_clear_spans(f->image, old, n_old, &old_at, pad, pad + TRJITT_SIM_MAX_DATA_GROWTH);
            f->n_closed_pads += s->pad_open ? 0U : 1U;
            img        += s->payload_cap;
            image_room -= s->payload_cap;
        } else {
            f->n_mapped++;
            uint32_t d32 = (uint32_t)dlen;
            if (d32 > f->mapped_max) f->mapped_max = d32;
            f->mapped_bytes = (f->mapped_bytes > UINT32_MAX - d32) ? UINT32_MAX : f->mapped_bytes + d32;
        }
        s->rent_buf = img;
        sim_wr64_le(img, rent_ep);
        img += 8U;

        va_cur += 88ULL + s->payload_cap + 8ULL;
    }

    /* Build instruction trailer + SIMD-0449 account base pointers */
    f->trailer_va  = va_cur;
    f->ix_data_va  = va_cur + 8ULL;
    f->trailer_buf = img;
    size_t tpos = 0U;
    sim_wr64_le(f->trailer_buf + tpos, (uint64_t)ix_len);
    tpos += 8U;
    if (ix_len > 0U) {
        memcpy(f->trailer_buf + tpos, ix_data, ix_len);
        tpos += ix_len;
    }
    memcpy(f->trailer_buf + tpos, program_id, 32U);
    tpos += 32U;
    size_t aligned_tpos = (tpos + 7U) & ~(size_t)7U;
    if (aligned_tpos > tpos) memset(f->trailer_buf + tpos, 0, aligned_tpos - tpos);
    tpos = aligned_tpos;
    for (uint32_t i = 0U; i < n_accts; i++) {
        uint64_t abase = f->accts[i].is_dup
                             ? f->accts[f->accts[i].dup_of].vm_base
                             : f->accts[i].vm_base;
        sim_wr64_le(f->trailer_buf + tpos, abase);
        tpos += 8U;
    }
    f->trailer_len = (uint64_t)tpos;

    /* Everything of this layout outside the growth windows was written above; what the last
     * layout used past the end of this one is cleared here. */
    f->image_len = (uint32_t)((size_t)(img - f->image) + tpos);
    sim_clear_spans(f->image, old, n_old, &old_at, f->image_len, UINT32_MAX);

    /* Initialize `TrjittNativeCtx` */
    TrjittNativeCtx *c = &f->host.native;
    /* Guesses are checked on every hit and reseeded for the new map.
     * Reset all other native and host fields, including the callback state. */
    const size_t guesses = offsetof(TrjittHostCtx, native.region_guess);
    const size_t after = guesses + sizeof(c->region_guess);
    memset(&f->host, 0, guesses);
    memset((uint8_t *)&f->host + after, 0, sizeof(f->host) - after);
    uint32_t sbpf_ver = f->prog ? f->prog->sbpf_ver : 0U;
    c->regs[1]  = 0x400000000ULL;
    c->regs[2]  = f->ix_data_va; /* SIMD-0449 fast instruction-data pointer! */
    c->regs[10] = 0x200000000ULL + ((sbpf_ver == 1U || sbpf_ver == 2U) ? 262144ULL : 4096ULL);
    c->cu       = w->tx_cu_remaining;

    /* Stack and heap are all-zero at entry. Whatever the previous run at this depth may have
     * written is swept back to zero, and this run's writable extent is recorded for the next.
     * Fixed-frame programs (v0, v3) grow the stack upward from offset 0, so their stores are
     * confined to a window that starts small: a store past it faults and the frame is re-run
     * with a larger one (`sim_exec_frame`). The one store native code makes without asking for
     * the window is to the running function's own frame, through r10; `sim_exec_native` adds
     * the frames a run reached to what it may have written. Dynamic-frame programs (v1, v2)
     * start at the top and get the whole stack. The heap starts read-only and becomes writable, for this program
     * from then on, the first time a run stores to it. Loads may read all of both: the parts a
     * run cannot store to are zero. */
    uint32_t stack_win = 0U;
    uint32_t heap_len  = 0U;
    uint32_t heap_win  = 0U;
    if (f->prog) {
        const TrjittSimProgram *sp = f->prog;
        stack_win = (sbpf_ver == 1U || sbpf_ver == 2U)
                        ? SIM_STACK_BYTES
                        : __atomic_load_n(&sp->stack_win, __ATOMIC_RELAXED);
        heap_len = w->tx_heap_size;
        heap_win = __atomic_load_n(&sp->heap_writes, __ATOMIC_RELAXED) ? heap_len : 0U;
        /* A used stack window is dense with writes: clear it outright. Use of the frames past it
         * and of the heap (a bump pointer at the bottom, allocations at the top) is sparse:
         * rewrite only the dirty lines. */
        uint32_t dense = (f->stack_win < f->stack_dirty_len) ? f->stack_win : f->stack_dirty_len;
        if (dense) memset(f->stack_mem, 0, dense);
        if (f->stack_dirty_len > dense) sim_sweep_clear(f->stack_mem + dense, f->stack_dirty_len - dense);
        if (f->heap_dirty_len)  sim_sweep_clear(f->heap_mem,  f->heap_dirty_len);
        f->stack_dirty_len = stack_win;
        f->heap_dirty_len  = (heap_win + 63U) & ~63U;
    }
    f->stack_win  = stack_win;
    f->heap_win   = heap_win;
    c->stack_ptr  = f->stack_mem;
    c->stack_len  = sizeof(f->stack_mem);
    c->stack_wptr = f->stack_mem;
    c->stack_wlen = stack_win;
    c->heap_ptr   = f->heap_mem;
    c->heap_len   = heap_len;
    c->heap_wptr  = f->heap_mem;
    c->heap_wlen  = heap_win;
    c->syscall_trampoline = sim_host_syscall_trampoline;
    f->host.host_data     = w;

    /* A builtin works on the image headers and the overlay; only guest code needs a memory map. */
    if (f->prog && sim_rebuild_frame_ext_regions(w, f) != 0) {
        w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
        return -1;
    }
    *out_frame = f;
    return 0;
}

/* ---- how deep a run called ----
 *
 * Every guest call pushes a native frame, of one of two sizes, that holds the callee's r10.
 * Native code runs on a stack of its own, filled beforehand with a random word, and its callbacks
 * run on the host's stack. A word that differs from the fill was written, whatever was written
 * over it since, and the furthest one bounds the call depth. Only words out of reach of a run
 * that stays inside its store window are looked at and filled again: two cache lines for most. */
#if defined(__linux__) && defined(__x86_64__)
#define SIM_HOST_SP_OFF 2384
#define SIM_HOST_CB_OFF 2392
_Static_assert(offsetof(SimCallFrame, host_sp) - offsetof(SimCallFrame, host) == SIM_HOST_SP_OFF, "host_sp");
_Static_assert(offsetof(SimCallFrame, host_cb) - offsetof(SimCallFrame, host) == SIM_HOST_CB_OFF, "host_cb");
#define SIM_STR_(x) #x
#define SIM_STR(x)  SIM_STR_(x)

typedef int64_t (*SimExecFn)(const LeanSvmCompiledProgram *, TrjittNativeCtx *);

/* `fn(prog, ctx)` with the stack pointer at `top`; the caller's goes to the frame's `host_sp`. */
__attribute__((naked, noinline)) static int64_t sim_call_on_stack(
    const LeanSvmCompiledProgram *prog __attribute__((unused)),
    TrjittNativeCtx *ctx __attribute__((unused)),
    void *top __attribute__((unused)), SimExecFn fn __attribute__((unused))) {
    __asm__("push %rbp\n\t"
            ".cfi_adjust_cfa_offset 8\n\t"
            ".cfi_offset %rbp, -16\n\t"
            "mov %rsp, %rbp\n\t"
            ".cfi_def_cfa_register %rbp\n\t"
            "mov %rsp, " SIM_STR(SIM_HOST_SP_OFF) "(%rsi)\n\t"
            "mov %rdx, %rsp\n\t"
            "call *%rcx\n\t"
            "mov %rbp, %rsp\n\t"
            "pop %rbp\n\t"
            ".cfi_def_cfa %rsp, 8\n\t"
            "ret");
}

/* What native code calls back into: `host_cb(ctx)` on the stack `host_sp` points to. */
__attribute__((naked, noinline)) static int64_t sim_callback_on_host_stack(
    TrjittNativeCtx *ctx __attribute__((unused))) {
    __asm__("push %rbp\n\t"
            ".cfi_adjust_cfa_offset 8\n\t"
            ".cfi_offset %rbp, -16\n\t"
            "mov %rsp, %rbp\n\t"
            ".cfi_def_cfa_register %rbp\n\t"
            "mov " SIM_STR(SIM_HOST_SP_OFF) "(%rdi), %rsp\n\t"
            "call *" SIM_STR(SIM_HOST_CB_OFF) "(%rdi)\n\t"
            "mov %rbp, %rsp\n\t"
            "pop %rbp\n\t"
            ".cfi_def_cfa %rsp, 8\n\t"
            "ret");
}

static int64_t sim_exec_on_jstack(SimCallFrame *f, const LeanSvmCompiledProgram *prog) {
    TrjittNativeCtx *c = &f->host.native;
    const trjitt_host_syscall_cb_t cb = c->syscall_trampoline;
    f->host_cb            = cb;
    c->syscall_trampoline = sim_callback_on_host_stack;
    int64_t rc = sim_call_on_stack(prog, c, f->jstack + SIM_JSTACK_BYTES, trjitt_host_exec_program);
    c->syscall_trampoline = cb;
    return rc;
}

/* Entry r10 of a fixed-frame program; the callee at depth k has it plus k frames. */
#define SIM_ENTRY_R10 (0x200000000ULL + SIM_GUEST_FRAME)

/* A program that calls itself r1 times, by turns directly and through a register. */
static LeanSvmCompiledProgram *sim_compile_call_probe(uint32_t ver, uint32_t jit_mode) {
    static const uint64_t code[11] = {
        0x00000001000009b7ULL,      /*  0: mov64 r9, 1               */
        0x0000002000000967ULL,      /*  1: lsh64 r9, 32  (this text) */
        0x0000000000070115ULL,      /*  2: jeq r1, 0 -> 10           */
        0xffffffff00000107ULL,      /*  3: add64 r1, -1              */
        0x00000000000012bfULL,      /*  4: mov64 r2, r1              */
        0x0000000100000257ULL,      /*  5: and64 r2, 1               */
        0x0000000000020215ULL,      /*  6: jeq r2, 0 -> 9            */
        0xfffffff800001085ULL,      /*  7: call 0                    */
        0x0000000000000095ULL,      /*  8: exit                      */
        0x000000000000098dULL,      /*  9: callx r9 (v3 form)        */
        0x0000000000000095ULL,      /* 10: exit                      */
    };
    uint8_t elf[64 + 56 + sizeof(code)] = { 0x7f, 'E', 'L', 'F', 2, 1, 1 };
    elf[16] = 3U; elf[18] = 247U; elf[20] = 1U;
    sim_wr64_le(elf + 24, 0x100000000ULL);                /* e_entry */
    sim_wr64_le(elf + 32, 64ULL);                         /* e_phoff */
    sim_wr32_le(elf + 48, ver);
    elf[52] = 64U; elf[54] = 56U; elf[56] = 1U;
    sim_wr32_le(elf + 64, 1U); sim_wr32_le(elf + 68, 1U); /* PT_LOAD, PF_X */
    sim_wr64_le(elf + 72, 120ULL);
    sim_wr64_le(elf + 80, 0x100000000ULL); sim_wr64_le(elf + 88, 0x100000000ULL);
    sim_wr64_le(elf + 96, sizeof(code));   sim_wr64_le(elf + 104, sizeof(code));
    memcpy(elf + 120, code, sizeof(code));
    if (ver == 0U) sim_wr64_le(elf + 120 + 9U * 8U, 0x000000090000008dULL);  /* register in imm */
    LeanSvmCompiledProgram *p = NULL;
    return lean_svm_jit_compile_program_with_mode(elf, sizeof(elf), jit_mode, &p) == 0 ? p : NULL;
}

/* Written once, by `sim_measure_call_frames`, before any program that uses them is published. */
static uint32_t g_sim_entry_off;     /* the entry frame's r10 is this far below the stack's top */
static uint32_t g_sim_call_min;      /* the smaller of the two native call frame sizes */
static uint64_t g_sim_fill;

#define SIM_CALL_RET    32U          /* a call's return address is this far below its r10 */
#define SIM_JSTACK_SCAN 8192U        /* fill and scan this much: 64 calls and the entry fit */

static void sim_fill_jstack(uint8_t *lo, uint8_t *hi) {
    for (; lo < hi; lo += 8U) sim_wr64_le(lo, g_sim_fill);
}

/* Run the probe to the deepest call and look for each depth's r10. The entry's must be in the
 * same place in both tiers and both frame layouts, and no two calls further apart than the two
 * lines `sim_frames_used` takes for the end of what was written. */
static void sim_measure_call_frames(void) {
    static const uint32_t modes[2] = { LEAN_SVM_MODE_QUICK, LEAN_SVM_MODE_FULL };
    SimCallFrame *f = (SimCallFrame *)sim_alloc_la48(sizeof(SimCallFrame), 1);
    if (!f) return;
    uint32_t entry = 0U, least = UINT32_MAX, most = 0U;
    int ok = getrandom(&g_sim_fill, sizeof(g_sim_fill), 0) == (ssize_t)sizeof(g_sim_fill);
    for (uint32_t v = 0U; ok && v < 4U; v++) {
        LeanSvmCompiledProgram *p = sim_compile_call_probe((v & 1U) ? 3U : 0U, modes[v >> 1]);
        if (!p) { ok = 0; break; }
        TrjittNativeCtx *c = &f->host.native;
        memset(&f->host, 0, sizeof(f->host));
        memset(f->jstack, 0, sizeof(f->jstack));
        c->regs[1]    = SIM_GUEST_FRAMES - 1U;
        c->regs[10]   = SIM_ENTRY_R10;
        c->cu         = 100000;
        c->stack_ptr  = c->stack_wptr = f->stack_mem;
        c->stack_len  = c->stack_wlen = sizeof(f->stack_mem);
        ok = sim_exec_on_jstack(f, p) == 0 && c->exit_code == 0U;
        lean_svm_jit_free_program(p);
        uint32_t at[SIM_GUEST_FRAMES] = { 0U };       /* distance below the top, 0: not found */
        for (uint32_t off = 8U; off <= SIM_JSTACK_SCAN; off += 8U) {
            uint64_t k = sim_rd64_le(f->jstack + SIM_JSTACK_BYTES - off) - SIM_ENTRY_R10;
            if (k % SIM_GUEST_FRAME == 0U && k / SIM_GUEST_FRAME < SIM_GUEST_FRAMES &&
                at[k / SIM_GUEST_FRAME] == 0U) {
                at[k / SIM_GUEST_FRAME] = off;
            }
        }
        if (v == 0U) entry = at[0];
        ok = ok && entry != 0U && at[0] == entry;
        for (uint32_t k = 1U; ok && k < SIM_GUEST_FRAMES; k++) {
            ok = at[k] > at[k - 1U] &&
                 sim_rd64_le(f->jstack + SIM_JSTACK_BYTES - at[k] - SIM_CALL_RET) != 0ULL;
            if (at[k] - at[k - 1U] < least) least = at[k] - at[k - 1U];
            if (at[k] - at[k - 1U] > most)  most  = at[k] - at[k - 1U];
        }
    }
    sim_free_la48(f);
    if (ok && most <= 128U) { g_sim_entry_off = entry; g_sim_call_min = least; }
}

static void sim_measure_program(TrjittSimProgram *p) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    if ((p->sbpf_ver != 0U && p->sbpf_ver != 3U) ||
        (p->jit_mode != LEAN_SVM_MODE_QUICK && p->jit_mode != LEAN_SVM_MODE_FULL)) {
        return;     /* no fixed frames, or code that is compiled while it runs */
    }
    pthread_once(&once, sim_measure_call_frames);
    p->frames_seen = (g_sim_call_min != 0U) ? 1U : 0U;
}

static int64_t sim_run_native(SimCallFrame *f) {
    if (!f->prog->frames_seen) return trjitt_host_exec_program(f->prog->jit_prog, &f->host.native);
    uint8_t *top = f->jstack + SIM_JSTACK_BYTES;
    if (!f->jstack_filled) {
        sim_fill_jstack(top - SIM_JSTACK_SCAN, top);
        f->jstack_filled = 1U;
    }
    sim_wr64_le(top - g_sim_entry_off, g_sim_fill);
    return sim_exec_on_jstack(f, f->prog->jit_prog);
}

/* A bound on the guest frames the run entered, or `first` when it entered no more than those. */
static uint32_t sim_frames_used(SimCallFrame *f, uint32_t first) {
    uint8_t *top = f->jstack + SIM_JSTACK_BYTES;
    /* The entry frame's word tells that this run's frames lie where the measured ones did. */
    if (!f->prog->frames_seen || sim_rd64_le(top - g_sim_entry_off) != SIM_ENTRY_R10) {
        return SIM_GUEST_FRAMES;
    }
    /* Depth k puts a return address at least `k * g_sim_call_min` below where the entry's would
     * be, and every call on the way one within 128 bytes of the last: two untouched lines end
     * the search. */
    const uint32_t base = g_sim_entry_off + SIM_CALL_RET;
    uint32_t used = 0U, clean = 0U;
    for (uint32_t off = (base + first * g_sim_call_min + 63U) & ~63U;
         clean < 2U && off <= SIM_JSTACK_SCAN; off += 64U) {
        uint8_t *line = top - off;
        uint32_t i = 0U;
        while (i < 64U && sim_rd64_le(line + i) == g_sim_fill) i += 8U;
        if (i == 64U) {
            clean++;
        } else {
            clean = 0U;
            used  = off - i;
            sim_fill_jstack(line, line + 64U);
        }
    }
    if (used < base + first * g_sim_call_min) return first;
    uint32_t frames = 1U + (used - base) / g_sim_call_min;
    return (frames < SIM_GUEST_FRAMES) ? frames : SIM_GUEST_FRAMES;
}
#else
static void sim_measure_program(TrjittSimProgram *p) { (void)p; }
static int64_t sim_run_native(SimCallFrame *f) {
    return trjitt_host_exec_program(f->prog->jit_prog, &f->host.native);
}
static uint32_t sim_frames_used(SimCallFrame *f, uint32_t first) {
    (void)f; (void)first;
    return SIM_GUEST_FRAMES;
}
#endif

/* Run a prepared frame's native code and record what the next run has to sweep: the store window
 * and every guest frame entered. A window that is the whole stack leaves nothing to add. */
static int64_t sim_exec_native(SimCallFrame *f) {
    int64_t rc = sim_run_native(f);
    if (f->stack_dirty_len < SIM_STACK_BYTES) {
        uint32_t used = sim_frames_used(f, f->stack_dirty_len / SIM_GUEST_FRAME) * SIM_GUEST_FRAME;
        if (used > f->stack_dirty_len) f->stack_dirty_len = used;
    }
#ifdef SIM_STACK_SWEEP_CHECK   /* test builds: nothing may be dirty past the bound */
    for (uint32_t i = f->stack_dirty_len; i < SIM_STACK_BYTES; i++) {
        if (f->stack_mem[i]) {
            fprintf(stderr, "stack byte %u dirty, bound %u\n", i, f->stack_dirty_len);
            abort();
        }
    }
#endif
    return rc;
}

/* Observables a frame appends to; restored when the frame is re-run. `returnData` is empty at
 * every frame entry (cleared before each outer instruction and before each CPI). */
typedef struct SimObsMark {
    uint32_t log_count;
    uint32_t inner_ix_count;
    size_t   log_buf_used;
    uint8_t  logs_truncated;
} SimObsMark;

static inline SimObsMark sim_obs_mark(const TrjittSimWorker *w) {
    SimObsMark m = { 0U, 0U, w->log_buf_used, 0U };
    if (w->active_res) {
        m.log_count      = w->active_res->log_count;
        m.inner_ix_count = w->active_res->inner_ix_count;
        m.logs_truncated = w->active_res->logs_truncated;
    }
    return m;
}

static inline void sim_obs_restore(TrjittSimWorker *w, SimObsMark m) {
    w->log_buf_used = m.log_buf_used;
    if (w->active_res) {
        w->active_res->log_count           = m.log_count;
        w->active_res->inner_ix_count      = m.inner_ix_count;
        w->active_res->logs_truncated      = m.logs_truncated;
        w->active_res->return_data.present = 0U;
        w->active_res->return_data.len     = 0U;
    }
}

/* True when the frame halted because a store (guest code or a syscall writing on its behalf)
 * fell on stack bytes past the frame's store window, or on a heap it holds read-only. */
static int sim_frame_missed_store_window(const TrjittSimWorker *w, const SimCallFrame *f) {
    const TrjittNativeCtx *c = &f->host.native;
    const int store_av = (c->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL &&
                          c->fault_kind == TRJITT_FAULT_STORE_AV);
    uint64_t len = c->fault_len ? c->fault_len : 1U;
    if (f->stack_win < SIM_STACK_BYTES) {
        if (w->stack_win_miss) return 1;
        if (store_av && c->fault_vaddr >= 0x200000000ULL) {
            uint64_t off = c->fault_vaddr - 0x200000000ULL;
            if (off < SIM_STACK_BYTES && off + len <= SIM_STACK_BYTES && off + len > f->stack_win) return 1;
        }
    }
    if (f->heap_win < c->heap_len) {
        if (w->heap_win_miss) return 1;
        if (store_av && c->fault_vaddr >= 0x300000000ULL) {
            uint64_t off = c->fault_vaddr - 0x300000000ULL;
            if (off < c->heap_len && off + len <= c->heap_len) return 1;
        }
    }
    return 0;
}

/* Record, for every later run of this program, the wider window the missed store needs. */
static void sim_grow_store_window(TrjittSimWorker *w, const SimCallFrame *f) {
    TrjittSimProgram *sp = f->prog;
    const TrjittNativeCtx *c = &f->host.native;
    const int store_av = (c->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL &&
                          c->fault_kind == TRJITT_FAULT_STORE_AV);
    if (w->heap_win_miss ||
        (store_av && c->fault_vaddr >= 0x300000000ULL && c->fault_vaddr < 0x400000000ULL)) {
        __atomic_store_n(&sp->heap_writes, 1U, __ATOMIC_RELAXED);
        if (!w->stack_win_miss) return;
    }
    /* A faulting store names the frame it needs: grant it and one spare frame. A syscall that
     * could not write names nothing, so the window doubles. */
    uint32_t want = f->stack_win * 2U;
    if (!w->stack_win_miss && store_av) {
        want = (uint32_t)(((c->fault_vaddr - 0x200000000ULL) + 2ULL * 4096ULL) & ~4095ULL);
    }
    if (want > SIM_STACK_BYTES) want = SIM_STACK_BYTES;
    uint32_t cur = __atomic_load_n(&sp->stack_win, __ATOMIC_RELAXED);
    while (cur < want &&
           !__atomic_compare_exchange_n(&sp->stack_win, &cur, want, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
    }
}

/* What a program's non-zero return value means: a custom code in the low half, or one of
 * `ProgramError`'s own values in the high half with nothing below it. */
static TrjittSimErr sim_program_error(uint64_t r0) {
    static const uint8_t builtin[] = {
        TRJITT_SIM_IX_ERR_INVALID_ERROR, TRJITT_SIM_IX_ERR_CUSTOM,
        TRJITT_SIM_IX_ERR_INVALID_ARGUMENT,
        TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA,
        TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA,
        TRJITT_SIM_IX_ERR_ACCOUNT_DATA_TOO_SMALL,
        TRJITT_SIM_IX_ERR_INSUFFICIENT_FUNDS,
        TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID,
        TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG,
        TRJITT_SIM_IX_ERR_ACCOUNT_ALREADY_INIT,
        TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT,
        TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS,
        TRJITT_SIM_IX_ERR_ACCOUNT_BORROW_FAILED,
        TRJITT_SIM_IX_ERR_MAX_SEED_LENGTH_EXCEEDED,
        TRJITT_SIM_IX_ERR_INVALID_SEEDS,
        TRJITT_SIM_IX_ERR_BORSH_IO,
        TRJITT_SIM_IX_ERR_ACCOUNT_NOT_RENT_EXEMPT,
        TRJITT_SIM_IX_ERR_UNSUPPORTED_SYSVAR,
        TRJITT_SIM_IX_ERR_ILLEGAL_OWNER,
        TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED,
        TRJITT_SIM_IX_ERR_INVALID_REALLOC,
        TRJITT_SIM_IX_ERR_MAX_TRACE_LENGTH_EXCEEDED,
        TRJITT_SIM_IX_ERR_BUILTINS_MUST_CONSUME_CU,
        TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_OWNER,
        TRJITT_SIM_IX_ERR_ARITHMETIC_OVERFLOW,
        TRJITT_SIM_IX_ERR_IMMUTABLE,
        TRJITT_SIM_IX_ERR_INCORRECT_AUTHORITY
    };
    TrjittSimErr e = { TRJITT_SIM_IX_ERR_INVALID_ERROR, 0U, 0U };
    if ((r0 >> 32) == 0ULL) {
        e.kind        = TRJITT_SIM_IX_ERR_CUSTOM;
        e.custom_code = (uint32_t)r0;
    } else if ((uint32_t)r0 == 0U && (r0 >> 32) < sizeof(builtin)) {
        e.kind = builtin[r0 >> 32];
    }
    return e;
}

/* The text Agave's `InstructionError` displays, as it appears after "Program <id> failed: ". */
static const char *sim_ix_err_display(uint32_t kind) {
    switch ((TrjittSimErrKind)kind) {
        case TRJITT_SIM_IX_ERR_INVALID_ARGUMENT:           return "invalid program argument";
        case TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA:   return "invalid instruction data";
        case TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA:       return "invalid account data for instruction";
        case TRJITT_SIM_IX_ERR_ACCOUNT_DATA_TOO_SMALL:     return "account data too small for instruction";
        case TRJITT_SIM_IX_ERR_INSUFFICIENT_FUNDS:         return "insufficient funds for instruction";
        case TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID:       return "incorrect program id for instruction";
        case TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG:       return "missing required signature for instruction";
        case TRJITT_SIM_IX_ERR_ACCOUNT_ALREADY_INIT:       return "instruction requires an uninitialized account";
        case TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT:      return "instruction requires an initialized account";
        case TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION:     return "sum of account balances before and after instruction do not match";
        case TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID:        return "instruction illegally modified the program id of an account";
        case TRJITT_SIM_IX_ERR_EXTERNAL_LAMPORT_SPEND:     return "instruction spent from the balance of an account it does not own";
        case TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED:     return "instruction modified data of an account it does not own";
        case TRJITT_SIM_IX_ERR_READONLY_LAMPORT_CHANGE:    return "instruction changed the balance of a read-only account";
        case TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED:     return "instruction modified data of a read-only account";
        case TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION:       return "Cross-program invocation with unauthorized signer or writable account";
        case TRJITT_SIM_IX_ERR_EXECUTABLE_MODIFIED:        return "instruction changed executable bit of an account";
        case TRJITT_SIM_IX_ERR_RENT_EPOCH_MODIFIED:        return "instruction modified rent epoch of an account";
        case TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS:    return "insufficient account keys for instruction";
        case TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED: return "Accounts data allocations exceeded the maximum allowed per transaction";
        case TRJITT_SIM_IX_ERR_INVALID_REALLOC:            return "Failed to reallocate account data";
        case TRJITT_SIM_IX_ERR_CALL_DEPTH:                 return "Cross-program invocation call depth too deep";
        case TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET:       return "Computational budget exceeded";
        case TRJITT_SIM_IX_ERR_UNSUPPORTED_PROGRAM:        return "Unsupported program id";
        case TRJITT_SIM_IX_ERR_ACCOUNT_BORROW_FAILED:           return "instruction tries to borrow reference for an account which is already borrowed";
        case TRJITT_SIM_IX_ERR_MAX_SEED_LENGTH_EXCEEDED:        return "Length of the seed is too long for address generation";
        case TRJITT_SIM_IX_ERR_INVALID_SEEDS:                   return "Provided seeds do not result in a valid address";
        case TRJITT_SIM_IX_ERR_BORSH_IO:                        return "Failed to serialize or deserialize account data";
        case TRJITT_SIM_IX_ERR_ACCOUNT_NOT_RENT_EXEMPT:         return "An account does not have enough lamports to be rent-exempt";
        case TRJITT_SIM_IX_ERR_UNSUPPORTED_SYSVAR:              return "Unsupported sysvar";
        case TRJITT_SIM_IX_ERR_ILLEGAL_OWNER:                   return "Provided owner is not allowed";
        case TRJITT_SIM_IX_ERR_MAX_TRACE_LENGTH_EXCEEDED:       return "Max instruction trace length exceeded";
        case TRJITT_SIM_IX_ERR_BUILTINS_MUST_CONSUME_CU:        return "Builtin programs must consume compute units";
        case TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_OWNER:           return "Invalid account owner";
        case TRJITT_SIM_IX_ERR_ARITHMETIC_OVERFLOW:             return "Program arithmetic overflowed";
        case TRJITT_SIM_IX_ERR_IMMUTABLE:                       return "Account is immutable";
        case TRJITT_SIM_IX_ERR_INCORRECT_AUTHORITY:             return "Incorrect authority provided";
        case TRJITT_SIM_IX_ERR_INVALID_ERROR:                   return "program returned invalid error code";
        default:                                           return "Program failed to complete";
    }
}

/* "Program <id> failed: ..." for the error pending on `w`. */
static void sim_log_program_failure(TrjittSimWorker *w, const char *pid_b58, const char *vm_reason) {
    if (vm_reason) {
        sim_append_log(w, "Program %s failed: %s", pid_b58, vm_reason);
    } else if (w->pending_ix_err == TRJITT_SIM_IX_ERR_CUSTOM) {
        sim_append_log(w, "Program %s failed: custom program error: 0x%x", pid_b58, w->pending_custom_code);
    } else {
        sim_append_log(w, "Program %s failed: %s", pid_b58, sim_ix_err_display(w->pending_ix_err));
    }
}

/* Agave logs the units a program consumed and then, whenever the transaction's return data is
 * non-empty at that point (whichever program set it), a "Program return:" line naming the
 * program that just finished. */
static void sim_log_consumed_and_return(TrjittSimWorker *w, const SimCallFrame *f, uint64_t consumed,
                                        int64_t entry_cu, const char *pid_b58) {
    sim_append_log(w, "Program %s consumed %" PRIu64 " of %" PRId64 " compute units",
                   pid_b58, consumed, entry_cu);
    (void)f;
    if (w->active_res && w->active_res->return_data.present && w->active_res->return_data.len > 0U) {
        char b64[1400];
        sim_base64_encode(w->active_res->return_data.data,
                          w->active_res->return_data.len, b64, sizeof(b64));
        sim_append_log(w, "Program return: %s %s", pid_b58, b64);
    }
}

static int sim_finish_sbpf_frame(TrjittSimWorker *w, SimCallFrame *f, int64_t entry_cu, const char *pid_b58) {
    TrjittNativeCtx *c = &f->host.native;
    w->tx_cu_remaining = c->cu;
    if (c->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL) w->saw_hole = 1U;
    uint64_t consumed = (entry_cu > c->cu) ? (uint64_t)(entry_cu - c->cu) : 0ULL;

    if (c->exit_code != 0U || c->regs[0] != 0ULL) {
        /* A fault of the program itself, not an error a syscall returned, costs the transaction all it
         * had left (SIMD-0182); the log still says what the program itself consumed. */
        if (c->exit_code != 0U && c->exit_code != TRJITT_HOST_EXIT_SYSCALL_ABORT) w->tx_cu_remaining = 0;
        /* The VM's instruction meter running out is `ProgramFailedToComplete` with its own log
         * text; a syscall (or a callee) that ran out left `ComputationalBudgetExceeded` pending. */
        const char *vm_reason = NULL;
        if (c->exit_code == TRJITT_HOST_EXIT_OOC && w->pending_ix_err == TRJITT_SIM_OK) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
            vm_reason = "exceeded CUs meter at BPF instruction";
        } else if (c->exit_code == TRJITT_HOST_EXIT_CALL_DEPTH && w->pending_ix_err == TRJITT_SIM_OK) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_CALL_DEPTH;
        } else if (c->exit_code == 0U && c->regs[0] != 0ULL) {
            const TrjittSimErr e = sim_program_error(c->regs[0]);
            w->pending_ix_err      = e.kind;
            w->pending_custom_code = e.custom_code;
        } else if (w->pending_ix_err == TRJITT_SIM_OK) {
            w->pending_ix_err = TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
        }
        if (w->collect_logs) {
            sim_log_consumed_and_return(w, f, consumed, entry_cu, pid_b58);
            sim_log_program_failure(w, pid_b58, vm_reason);
        }
        return -1;
    }

    if (sim_verify_frame_changes(w, f) != 0) {
        if (w->collect_logs) {
            sim_log_consumed_and_return(w, f, consumed, entry_cu, pid_b58);
            sim_log_program_failure(w, pid_b58, NULL);
        }
        return -1;
    }

    f->clean_known = 1U;

    /* A callee's own frame succeeds even when its caller cannot take over the result. */
    if (w->collect_logs) {
        sim_log_consumed_and_return(w, f, consumed, entry_cu, pid_b58);
        sim_append_log(w, "Program %s success", pid_b58);
    }
    w->commit_rc = sim_commit_frame_changes(w, f);
    return 0;
}

/* What a run teaches later runs of the same program: whether to give it one flat, writable
 * input, which the native memory leaf needs to serve `sol_memcpy_`, `sol_memset_` and
 * `sol_memcmp_` up to 128 bytes. The price is a sweep of every growth window before each run
 * and, for accounts otherwise mapped, a comparison of all their bytes after it; and a copy of
 * them before it unless the image still holds them, as it does when the same call repeats (a
 * batch of quotes) but not when other instructions or CPIs use the frame in between. A program
 * for which it pays only without that copy gets it in streaks only. Accounts past
 * `SIM_STAGE_MAX_INLINE` stay mapped, and one mapped account is enough to rule the leaf out.
 * Nanoseconds, measured on a 4 GHz Zen 5 core. */
#define SIM_MEM_LEAF_NS  18U
#define SIM_PAD_SWEEP_NS 75U
#define SIM_CMP_BYTES_PER_NS 48U
#define SIM_COPY_BYTES_PER_NS 24U
static inline void sim_learn_frame(const SimCallFrame *f) {
    if (f->small_mem == 0U || f->mapped_max > SIM_STAGE_MAX_INLINE ||
        (uint64_t)f->mapped_bytes + (uint64_t)f->image_len +
            (uint64_t)f->n_mapped * TRJITT_SIM_MAX_DATA_GROWTH > SIM_IMAGE_BYTES / 2U) {
        return;
    }
    uint64_t cost = (uint64_t)(f->n_closed_pads + f->n_mapped) * SIM_PAD_SWEEP_NS +
                    f->mapped_bytes / SIM_CMP_BYTES_PER_NS;
    uint64_t gain = (uint64_t)f->small_mem * SIM_MEM_LEAF_NS;
    uint32_t bits = (gain > cost + f->mapped_bytes / SIM_COPY_BYTES_PER_NS) ? SIM_INLINE_ALWAYS
                  : (gain > cost) ? SIM_INLINE_STREAK : 0U;
    if (bits) (void)__atomic_fetch_or(&f->prog->inline_mem, bits, __ATOMIC_RELAXED);
}

/* A prepared frame as an executor hook sees it. */
static void sim_frame_info(const TrjittSimWorker *w, SimCallFrame *f, uint32_t ix_len,
                           TrjittSimFrameInfo *fi, TrjittSimFrameAcct *accts) {
    memset(fi, 0, sizeof(*fi));
    fi->elf_sha256     = f->prog ? f->prog->elf_sha256 : NULL;
    fi->image          = f->prog;
    fi->cu_limit       = w->tx_cu_limit;
    fi->fee_lamports   = w->active_res ? w->active_res->fee_lamports : 0ULL;
    fi->depth          = f->depth;
    fi->outer_ix_index = f->outer_ix_index;
    fi->n_accts        = f->n_accts;
    fi->ix_len         = ix_len;
    fi->program_id     = f->program_id;
    fi->program        = f->prog ? f->prog->simd_prog : NULL;
    fi->ix_data_va     = f->ix_data_va;
    fi->ix_data        = f->trailer_buf + 8U;
    fi->ctx            = &f->host.native;
    fi->accts          = accts;
    fi->no_native      = (f->prog && !f->prog->jit_prog) ? 1U : 0U;
    for (uint32_t i = 0U; i < f->n_accts; i++) {
        const SimIxAcctSlot *s = &f->accts[i];
        TrjittSimFrameAcct *a = &accts[i];
        memset(a, 0, sizeof(*a));
        a->hdr_va      = s->vm_base;
        a->hdr         = s->abi_hdr;
        a->tx_index    = s->tx_acct_idx;
        a->is_signer   = s->is_signer;
        a->is_writable = s->is_writable;
        a->is_dup      = s->is_dup;
        a->dup_of      = s->dup_of;
        if (s->is_dup) continue;
        a->data_va     = s->payload_va;
        a->data_cap    = s->payload_cap;
        a->entry_len   = s->entry_len;
        a->executable  = s->executable;
        a->owned       = (memcmp(s->snap_owner, f->program_id, 32U) == 0) ? 1U : 0U;
    }
}

/* Offer a prepared sBPF frame to the worker's `run` hook. The hook stores to the whole stack and
 * heap: everything past the frame's dirty extents is zero, so no store window is needed, and what
 * the hook reports having dirtied is swept before the frame's next run. Returns 1 when the hook
 * ran the frame, 0 (with the frame as prepared) when it declined. */
static int sim_run_hooked_frame(TrjittSimWorker *w, SimCallFrame *f, uint32_t ix_len) {
    TrjittNativeCtx *c = &f->host.native;
    const uint64_t stack_wlen = c->stack_wlen, heap_wlen = c->heap_wlen;
    const uint32_t stack_win = f->stack_win, heap_win = f->heap_win;
    TrjittSimFrameInfo fi;
    sim_frame_info(w, f, ix_len, &fi, w->hook_accts[f->depth - 1U]);
    c->stack_wlen = sizeof(f->stack_mem);
    c->heap_wlen  = c->heap_len;
    f->stack_win  = SIM_STACK_BYTES;
    f->heap_win   = (uint32_t)c->heap_len;
    if (w->hooks.run(w->hooks.user, &fi) < 0) {
        c->stack_wlen = stack_wlen;
        c->heap_wlen  = heap_wlen;
        f->stack_win  = stack_win;
        f->heap_win   = heap_win;
        return 0;
    }
    uint32_t sd = (fi.stack_dirty > SIM_STACK_BYTES) ? SIM_STACK_BYTES : ((fi.stack_dirty + 63U) & ~63U);
    uint32_t hd = (fi.heap_dirty > (uint32_t)c->heap_len) ? (uint32_t)c->heap_len : fi.heap_dirty;
    hd = (hd + 63U) & ~63U;
    if (sd > f->stack_dirty_len) f->stack_dirty_len = sd;
    if (hd > f->heap_dirty_len)  f->heap_dirty_len  = hd;
    return 1;
}

static int sim_exec_frame(TrjittSimWorker *w,
                          uint32_t depth,
                          uint32_t outer_ix_index,
                          const uint8_t program_id[32],
                          uint32_t n_accts,
                          const uint32_t *acct_ids,
                          const uint8_t *tx_indices,
                          const uint8_t *is_sig,
                          const uint8_t *is_wr,
                          const uint8_t *caller_slots,
                          const uint64_t *parent_len_vas,
                          const uint8_t *ix_data,
                          uint32_t ix_len) {
    /* Builtin 1: ComputeBudget (`150` CU) */
    if (memcmp(program_id, SIM_COMPUTE_BUDGET_ID, 32U) == 0) {
        static const char CB_B58[] = "ComputeBudget111111111111111111111111111111";
        if (w->collect_logs) sim_append_log(w, "Program %s invoke [%u]", CB_B58, depth);
        if (w->tx_cu_remaining < 150) {
            w->tx_cu_remaining = 0;
            w->pending_ix_err = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
            return -1;
        }
        w->tx_cu_remaining -= 150;
        if (w->collect_logs) sim_append_log(w, "Program %s success", CB_B58);
        return 0;
    }

    SimCallFrame *f = NULL;
    if (sim_prepare_frame(w, depth, outer_ix_index, program_id, n_accts,
                          acct_ids, tx_indices, is_sig, is_wr,
                          caller_slots, parent_len_vas, ix_data, ix_len, &f) != 0) {
        return -1;
    }

    const char *pid_b58 = "";
    char pid_b58_buf[45];
    if (w->collect_logs) {
        if (f->prog_entry) {
            pid_b58 = f->prog_entry->program_id_b58;
        } else if (memcmp(program_id, SIM_SYSTEM_PROGRAM_ID, 32U) == 0) {
            pid_b58 = "11111111111111111111111111111111";
        } else {
            trjitt_sim_base58_encode32(program_id, pid_b58_buf);
            pid_b58 = pid_b58_buf;
        }
        sim_append_log(w, "Program %s invoke [%u]", pid_b58, depth);
    }

    /* Builtin 2: System Program (`150` CU) */
    if (memcmp(program_id, SIM_SYSTEM_PROGRAM_ID, 32U) == 0) {
        TrjittSimFrameInfo hook_fi;
        if (w->hooks.builtin) {
            sim_frame_info(w, f, ix_len, &hook_fi, w->hook_accts[depth - 1U]);
            w->hooks.builtin(w->hooks.user, &hook_fi, 0, 0);
        }
        int rc = sim_exec_system_program(w, f, ix_data, ix_len);
        if (w->hooks.builtin) w->hooks.builtin(w->hooks.user, &hook_fi, 1, rc == 0);
        if (w->collect_logs) {
            if (rc == 0) sim_append_log(w, "Program %s success", pid_b58);
            else         sim_log_program_failure(w, pid_b58, NULL);
        }
        return rc;
    }

    /* A builtin or precompile that the engine lacks, or a program that the snapshot was not given */
    if (!f->prog) return sim_beyond_engine(w);

    /* sBPF Program via `trjitt` native machine code */

    int64_t entry_cu = w->tx_cu_remaining;
    const SimUndoMark   entry_mark = sim_undo_mark(w);
    const SimObsMark    entry_obs  = sim_obs_mark(w);
    const int64_t       entry_resize = w->tx_resize_delta;
    for (;;) {
        w->cur_depth      = depth;
        w->stack_win_miss = 0U;
        w->heap_win_miss  = 0U;
        if (w->hooks.run && f->prog->simd_prog && sim_run_hooked_frame(w, f, ix_len)) break;
        if (!f->prog->jit_prog || sim_exec_native(f) < 0) {
            /* Not a guest outcome: the code did not run, or stopped for want of memory for more
             * code. `exit_code` and the registers mean nothing. */
            w->engine_fail    = 1U;
            w->pending_ix_err = TRJITT_SIM_ERR_ENGINE;
            return -1;
        }
        if (!sim_frame_missed_store_window(w, f)) break;

        /* The run stored outside a window it was given. Undo everything it did, widen the
         * window for this program and run the frame again from its entry state. */
        sim_undo_rollback(w, entry_mark);
        sim_obs_restore(w, entry_obs);
        sim_grow_store_window(w, f);
        w->tx_cu_remaining     = entry_cu;
        w->tx_resize_delta     = entry_resize;
        w->commit_rc           = 0;
        w->pending_ix_err      = TRJITT_SIM_OK;
        w->pending_custom_code = 0U;
        if (sim_prepare_frame(w, depth, outer_ix_index, program_id, n_accts,
                              acct_ids, tx_indices, is_sig, is_wr,
                              caller_slots, parent_len_vas, ix_data, ix_len, &f) != 0) {
            return -1;
        }
    }
    sim_learn_frame(f);
    return sim_finish_sbpf_frame(w, f, entry_cu, pid_b58);
}

/* One instruction of a message replaced for this run (a counterfactual quote). */
typedef struct SimIxPatch {
    uint32_t            ix_index;
    TrjittSimCompiledIx ix;
} SimIxPatch;

static inline const TrjittSimCompiledIx *sim_tx_ix(const TrjittSimTx *tx, const SimIxPatch *patch,
                                                   uint32_t ix) {
    return (patch && patch->ix_index == ix) ? &patch->ix : &tx->instructions[ix];
}

#define SIM_REJECT(KIND, IX)                                                     \
    do { *err = (TrjittSimErr){ (KIND), (IX), 0U }; return -1; } while (0)

/* The header and the accounts of a message, those from lookup tables as well: `n_sigs`, `n_accts`,
 * `keys`, `sig` and `wr` of `pt`. Returns 0, or -1 with the error in `*err`. */
static int sim_parse_accounts(const TrjittSimSnapshot *snap, const TrjittSimTx *tx, SimParsedTx *pt, TrjittSimErr *err) {
    /* Header */
    const uint32_t n_static = tx->static_accounts_len;
    const uint32_t n_sigs   = tx->num_required_signatures;
    if (n_static == 0U || n_static > TRJITT_SIM_MAX_TX_ACCOUNTS || !tx->static_accounts ||
        n_sigs == 0U || n_sigs > n_static ||
        tx->num_readonly_signed > n_sigs || tx->num_readonly_unsigned > n_static - n_sigs ||
        (tx->instructions_len > 0U && !tx->instructions) ||
        (tx->address_table_lookups_len > 0U && !tx->address_table_lookups)) {
        SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
    }
    const uint32_t n_wr_signed = n_sigs - (uint32_t)tx->num_readonly_signed;
    const uint32_t wr_unsig_end = n_static - (uint32_t)tx->num_readonly_unsigned;
    pt->n_sigs = n_sigs;

    /* Static accounts, then each lookup table's writable and read-only addresses */
    uint32_t n = 0U;
    for (; n < n_static; n++) {
        memcpy(pt->keys[n], tx->static_accounts[n], 32U);
        pt->sig[n] = (n < n_sigs) ? 1U : 0U;
        pt->wr[n]  = (n < n_wr_signed || (n >= n_sigs && n < wr_unsig_end)) ? 1U : 0U;
    }
    /* A message counts the writable addresses of all its tables first, then the read-only ones of all. */
    for (int writable = 1; writable >= 0; writable--) {
        for (uint32_t l = 0U; l < tx->address_table_lookups_len; l++) {
            const TrjittSimAltLookup *lu = &tx->address_table_lookups[l];
            const SimAltTable *alt = NULL;
            for (uint32_t a = 0U; a < snap->alt_count && !alt; a++) {
                if (memcmp(snap->alts[a].table_key, lu->account_key, 32U) == 0) alt = snap->alts[a].t;
            }
            if (!alt) SIM_REJECT(TRJITT_SIM_ERR_ADDRESS_LOOKUP_NOT_FOUND, 0U);
            const uint8_t *indexes = writable ? lu->writable_indexes : lu->readonly_indexes;
            const uint32_t count   = writable ? lu->writable_count   : lu->readonly_count;
            if (count > 0U && !indexes) SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
            for (uint32_t k = 0U; k < count; k++) {
                if (indexes[k] >= alt->addr_count) SIM_REJECT(TRJITT_SIM_ERR_ADDRESS_LOOKUP_INVALID_INDEX, 0U);
                /* As with too many static accounts. No validator locks more than 128 either. */
                if (n >= TRJITT_SIM_MAX_TX_ACCOUNTS) SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
                memcpy(pt->keys[n], alt->addresses[indexes[k]], 32U);
                pt->sig[n] = 0U;
                pt->wr[n]  = (uint8_t)writable;
                n++;
            }
        }
    }
    pt->n_accts = n;
    return 0;
}

TRJITT_SIM_API int trjitt_sim_tx_resolve(const TrjittSimSnapshot *snap, const TrjittSimTx *tx, TrjittSimTx *out,
                                         uint8_t pos[TRJITT_SIM_MAX_TX_ACCOUNTS], TrjittSimErr *err) {
    TrjittSimErr none;
    if (!err) err = &none;
    memset(err, 0, sizeof(*err));
    if (!snap || !tx || !out) SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
    memset(out, 0, sizeof(*out));
    SimParsedTx *pt = (SimParsedTx *)malloc(sizeof(SimParsedTx));
    if (!pt) SIM_REJECT(TRJITT_SIM_ERR_ENGINE, 0U);
    if (sim_parse_accounts(snap, tx, pt, err) != 0) { free(pt); return -1; }
    const uint32_t n = pt->n_accts;
    size_t refs = 0U;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        const TrjittSimCompiledIx *c = &tx->instructions[k];
        int bad = c->program_id_index >= n || (c->accounts_len > 0U && !c->accounts);
        for (uint32_t q = 0U; q < c->accounts_len && !bad; q++) bad = c->accounts[q] >= n;
        if (bad) { free(pt); SIM_REJECT(TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS, k); }
        refs += c->accounts_len;
    }
    /* one block: instructions, addresses, indices */
    const size_t at_keys = (size_t)tx->instructions_len * sizeof(TrjittSimCompiledIx), at_refs = at_keys + (size_t)n * 32U;
    uint8_t *mem = (uint8_t *)malloc(at_refs + refs + 1U), own[TRJITT_SIM_MAX_TX_ACCOUNTS];
    if (!mem) { free(pt); SIM_REJECT(TRJITT_SIM_ERR_ENGINE, 0U); }
    uint32_t m = 0U, n_ro = 0U;
    /* signers stand first as they are; of the others the writable ones come before the rest */
    for (; m < pt->n_sigs; m++) own[m] = (uint8_t)m;
    for (int wr = 1; wr >= 0; wr--) for (uint32_t a = pt->n_sigs; a < n; a++) if ((pt->wr[a] != 0U) == wr) { own[a] = (uint8_t)m++; n_ro += !wr; }
    for (uint32_t a = 0U; a < n; a++) memcpy(mem + at_keys + (size_t)own[a] * 32U, pt->keys[a], 32U);
    TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)(void *)mem;
    uint8_t *r = mem + at_refs;
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        ix[k] = tx->instructions[k];
        ix[k].program_id_index = own[tx->instructions[k].program_id_index];
        ix[k].accounts = r;
        for (uint32_t q = 0U; q < ix[k].accounts_len; q++) *r++ = own[tx->instructions[k].accounts[q]];
    }
    *out = *tx;
    out->num_readonly_unsigned = (uint8_t)n_ro;
    out->static_accounts_len = (uint8_t)n;
    out->static_accounts = (const uint8_t (*)[32])(void *)(mem + at_keys);
    out->instructions = ix;
    out->address_table_lookups = NULL; out->address_table_lookups_len = 0U;
    if (pos) memcpy(pos, own, n);
    free(pt);
    return 0;
}
TRJITT_SIM_API void trjitt_sim_tx_resolve_free(TrjittSimTx *out) {
    if (!out) return;
    free((void *)(uintptr_t)out->instructions);
    memset(out, 0, sizeof(*out));
}

/* Does the message name an account twice, itself or through a lookup table? */
static int sim_names_twice(const SimParsedTx *pt) {
    uint64_t seen[16] = { 0 };          /* by ten bits of the address: most messages are done with that */
    for (uint32_t i = 0U; i < pt->n_accts; i++) {
        const uint32_t h = sim_rd32_le(pt->keys[i]) & 1023U;
        if ((seen[h >> 6] >> (h & 63U)) & 1ULL) {
            for (uint32_t j = 0U; j < i; j++) if (memcmp(pt->keys[j], pt->keys[i], 32U) == 0) return 1;
        }
        seen[h >> 6] |= 1ULL << (h & 63U);
    }
    return 0;
}

/* Validate a message against `snap` and resolve it into `pt`: the header, the lookup tables, every
 * instruction's program, account indices and data length, and the ComputeBudget instructions.
 * Returns 0, or -1 with the transaction's error in `*err`; nothing has been executed then. */
static int sim_parse_tx(const TrjittSimSnapshot *snap, const TrjittSimTx *tx, const SimIxPatch *patch,
                        uint32_t default_cu_limit, SimParsedTx *pt, TrjittSimErr *err) {
    if (sim_parse_accounts(snap, tx, pt, err) != 0) return -1;
    if (sim_names_twice(pt)) SIM_REJECT(TRJITT_SIM_ERR_ACCOUNT_LOADED_TWICE, 0U);
    const uint32_t n = pt->n_accts;
    for (uint32_t i = 0U; i < n; i++) {
        int32_t sidx = sim_snap_lookup_acct(snap, pt->keys[i]);
        pt->snap_ids[i] = (sidx >= 0) ? (uint32_t)sidx : SIM_COW_NONE;
    }

    /* Instructions */
    pt->root_depth     = 1U;
    if (TRJITT_SIM_HOST_CALL_OF(tx->host_rules)) {
        pt->root_depth = TRJITT_SIM_HOST_CALL_OF(tx->host_rules);
        if (pt->root_depth > TRJITT_SIM_MAX_CPI_DEPTH || tx->instructions_len != 1U) SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
    }
    pt->heap_bytes     = 32768U;
    pt->cu_price_micro = 0ULL;
    uint32_t cu_limit = 0U, non_cb_ixs = 0U;
    int      has_cu_limit = 0;
    uint8_t  seen_tag[5] = { 0 };
    for (uint32_t ix = 0U; ix < tx->instructions_len; ix++) {
        const TrjittSimCompiledIx *ci = sim_tx_ix(tx, patch, ix);
        if (ci->program_id_index >= n) SIM_REJECT(TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS, ix);
        if ((ci->accounts_len > 0U && !ci->accounts) || (ci->data_len > 0U && !ci->data)) {
            SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, ix);
        }
        if (ci->accounts_len > TRJITT_SIM_MAX_IX_ACCOUNTS) SIM_REJECT(TRJITT_SIM_IX_ERR_INVALID_ARGUMENT, ix);
        if (ci->data_len > SIM_MAX_IX_DATA) SIM_REJECT(TRJITT_SIM_ERR_ENGINE, ix);   /* more than a frame has room for */
        for (uint32_t k = 0U; k < ci->accounts_len; k++) {
            if (ci->accounts[k] >= n) SIM_REJECT(TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS, ix);
        }
        if (memcmp(pt->keys[ci->program_id_index], SIM_COMPUTE_BUDGET_ID, 32U) != 0) {
            non_cb_ixs++;
            continue;
        }
        if (tx->host_rules & TRJITT_SIM_HOST_LIMITS) continue;
        const uint32_t tag = (ci->data_len > 0U) ? ci->data[0] : 0U;
        if (tag < 1U || tag > 4U || ci->data_len < ((tag == 3U) ? 9U : 5U) /* more is ignored */) {
            SIM_REJECT(TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA, ix);
        }
        if (seen_tag[tag]) SIM_REJECT(TRJITT_SIM_ERR_DUPLICATE_INSTRUCTION, ix);
        seen_tag[tag] = 1U;
        if (tag == 1U) {            /* RequestHeapFrame */
            uint32_t req = sim_rd32_le(ci->data + 1U);
            if (req < 32768U || req > SIM_HEAP_BYTES || (req % 1024U) != 0U) {
                SIM_REJECT(TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA, ix);
            }
            pt->heap_bytes = req;
        } else if (tag == 2U) {     /* SetComputeUnitLimit */
            cu_limit     = sim_rd32_le(ci->data + 1U);
            has_cu_limit = 1;
        } else if (tag == 3U) {     /* SetComputeUnitPrice */
            pt->cu_price_micro = sim_rd64_le(ci->data + 1U);
        }                           /* 4: SetLoadedAccountsDataSizeLimit */
    }
    if (!has_cu_limit) {
        cu_limit = default_cu_limit ? default_cu_limit
                 : (non_cb_ixs == 0U) ? 200000U
                 : (non_cb_ixs >= 7U) ? 1400000U : non_cb_ixs * 200000U;
    }
    if (tx->host_rules & TRJITT_SIM_HOST_LIMITS) {
        if (tx->heap_bytes < 32768U || tx->heap_bytes > SIM_HEAP_BYTES || (tx->heap_bytes % 1024U) != 0U) SIM_REJECT(TRJITT_SIM_ERR_INVALID_PARAMS, 0U);
        cu_limit       = tx->cu_limit;
        pt->heap_bytes = tx->heap_bytes;
    }
    pt->cu_limit = (cu_limit > 1400000U) ? 1400000U : cu_limit;
    return 0;
}
#undef SIM_REJECT

/* The worker state every execution of a parsed transaction starts from. */
static void sim_begin_tx(TrjittSimWorker *w, const SimParsedTx *pt, TrjittSimResult *res) {
    w->active_res          = res;
    w->root_depth          = pt->root_depth;
    w->log_buf_used        = 0U;
    w->tx_heap_size        = pt->heap_bytes;
    w->tx_cu_limit         = pt->cu_limit;
    w->tx_cu_remaining     = (int64_t)pt->cu_limit;
    w->tx_resize_delta     = 0;
    w->commit_rc           = 0;
    w->is_simd_mode        = 0U;
    w->pending_ix_err      = TRJITT_SIM_OK;
    w->pending_custom_code = 0U;
    w->stack_win_miss      = 0U;
    w->heap_win_miss       = 0U;
}

/* Overlay ids of the transaction's accounts. Returns -1 when the overlay is full: an id is
 * missing then, and none may be used. */
static int sim_resolve_accts(TrjittSimWorker *w, const SimParsedTx *pt) {
    for (uint32_t i = 0U; i < pt->n_accts; i++) {
        w->tx_acct_ids[i] = sim_resolve_acct_id(w, pt->keys[i], pt->snap_ids[i]);
        if (w->tx_acct_ids[i] == SIM_COW_NONE) return -1;
    }
    return 0;
}

/* The engine's own limits override whatever outcome they produced. */
static int sim_engine_limit_hit(const TrjittSimWorker *w, TrjittSimErr *err) {
    if (w->overlay_full)     *err = (TrjittSimErr){ TRJITT_SIM_ERR_OVERLAY_CAPACITY, 0U, 0U };
    else if (w->engine_fail) *err = (TrjittSimErr){ TRJITT_SIM_ERR_ENGINE, 0U, 0U };
    else return 0;
    return 1;
}

/* Execute a parsed transaction on `w`'s current epoch. `patch` must be the one it was parsed
 * with. `atomic_rollback_on_err` undoes the fee as well when the transaction fails. */
static int sim_exec_parsed(TrjittSimWorker *w,
                           const TrjittSimTx *tx,
                           const SimParsedTx *pt,
                           const SimIxPatch *patch,
                           const TrjittSimOptions *opts,
                           int atomic_rollback_on_err,
                           TrjittSimResult *out_res) {
    /* Resolve accounts and debit the fee payer BEFORE instruction execution
     * (fee debit persists if instructions fail in single-tx view, while in a Jito bundle
     *  a failed tx rolls back cleanly if `atomic_rollback_on_err` wraps the whole tx!). */
    int prev_rec = w->record_undo;
    w->record_undo = atomic_rollback_on_err ? 1 : prev_rec;
    SimUndoMark tx_mark = sim_undo_mark(w);
    uint32_t cow_before = w->cow_lines_used;
    if (sim_resolve_accts(w, pt) != 0) {
        sim_undo_rollback(w, tx_mark);
        w->record_undo = prev_rec;
        (void)sim_engine_limit_hit(w, &out_res->err);
        return 0;
    }

    /* Fee payer validation & fee debit (account 0) */
    uint64_t total_fee = 0ULL;
    if (opts->lamports_per_signature != UINT64_MAX && !(tx->host_rules & TRJITT_SIM_HOST_FEE)) {
        uint64_t per_sig = opts->lamports_per_signature ? opts->lamports_per_signature : 5000ULL;
        /* ceil(limit x price / 10^6), with whole lamports per unit split off so that only a price
         * no balance could pay overflows; that saturates. */
        uint64_t sigs = 0ULL, whole = 0ULL;
        uint64_t part = (pt->cu_limit * (pt->cu_price_micro % 1000000ULL) + 999999ULL) / 1000000ULL;
        if (__builtin_mul_overflow(per_sig, (uint64_t)pt->n_sigs, &sigs) ||
            __builtin_mul_overflow((uint64_t)pt->cu_limit, pt->cu_price_micro / 1000000ULL, &whole) ||
            __builtin_add_overflow(sigs, whole, &total_fee) ||
            __builtin_add_overflow(total_fee, part, &total_fee)) {
            total_fee = UINT64_MAX;
        }
    }
    if (total_fee > 0ULL) {
        uint8_t p_owner[32];
        uint64_t p_lam = 0ULL, p_len = 0ULL;
        uint8_t p_exec = 0U;
        sim_read_acct_meta(w, w->tx_acct_ids[0], NULL, p_owner, &p_lam, &p_len, NULL, &p_exec);
        uint32_t bad = (p_lam == 0ULL) ? TRJITT_SIM_ERR_ACCOUNT_NOT_FOUND
                     : (p_exec || p_len != 0ULL || memcmp(p_owner, SIM_SYSTEM_PROGRAM_ID, 32U) != 0)
                         ? TRJITT_SIM_ERR_INVALID_ACCOUNT_FOR_FEE
                     : (p_lam < total_fee) ? TRJITT_SIM_ERR_INSUFFICIENT_FUNDS_FOR_FEE : TRJITT_SIM_OK;
        if (bad != TRJITT_SIM_OK) {
            if (atomic_rollback_on_err) sim_undo_rollback(w, tx_mark);
            w->record_undo = prev_rec;
            out_res->err.kind = bad;
            return 0;
        }
        SimMetaEntry *pm = sim_ensure_acct_meta_mut(w, w->tx_acct_ids[0]);
        if (pm) pm->lamports = p_lam - total_fee;
    }
    out_res->fee_lamports = total_fee;

    /* Undo mark AFTER fee debit so failed instruction execution rolls back instruction writes
     * while preserving fee payer debit in single-tx post-account inspection (matching Agave!),
     * whereas bundle-level failure also rolls back `tx_mark`. */
    w->record_undo = 1;
    SimUndoMark ix_body_mark = sim_undo_mark(w);

    sim_begin_tx(w, pt, out_res);
    w->collect_logs        = opts->collect_logs;
    w->collect_inner_ixs   = opts->collect_inner_ixs;
    w->collect_return_data = opts->collect_return_data;

    /* Execute top-level instructions sequentially */
    int tx_failed = 0;
    for (uint32_t ix = 0U; ix < tx->instructions_len; ix++) {
        const TrjittSimCompiledIx *ci = sim_tx_ix(tx, patch, ix);
        uint32_t ix_aids[TRJITT_SIM_MAX_IX_ACCOUNTS];
        uint8_t  ix_sig[TRJITT_SIM_MAX_IX_ACCOUNTS];
        uint8_t  ix_wr[TRJITT_SIM_MAX_IX_ACCOUNTS];
        for (uint32_t k = 0U; k < ci->accounts_len; k++) {
            uint8_t ti = ci->accounts[k];
            ix_aids[k] = w->tx_acct_ids[ti];
            ix_sig[k]  = pt->sig[ti];
            ix_wr[k]   = pt->wr[ti];
        }
        /* Clear returnData at start of each outer instruction matching Agave `InvokeContext` */
        out_res->return_data.present = 0U;
        out_res->return_data.len     = 0U;

        int rc = sim_exec_frame(w, pt->root_depth, ix, pt->keys[ci->program_id_index],
                                ci->accounts_len, ix_aids, ci->accounts, ix_sig, ix_wr,
                                NULL, NULL, ci->data, ci->data_len);
        if (rc != 0) {
            out_res->err.kind        = (w->pending_ix_err != TRJITT_SIM_OK)
                                           ? w->pending_ix_err
                                           : TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE;
            out_res->err.ix_index    = ix;
            out_res->err.custom_code = w->pending_custom_code;
            tx_failed = 1;
            break;
        }
    }

    w->cur_depth = 0U;
    out_res->units_consumed = (w->tx_cu_remaining >= 0 && (uint64_t)w->tx_cu_remaining <= pt->cu_limit)
                                  ? (pt->cu_limit - (uint64_t)w->tx_cu_remaining)
                                  : pt->cu_limit;
    if (!opts->collect_return_data) {
        out_res->return_data.present = 0U;
        out_res->return_data.len     = 0U;
    }

    if (sim_engine_limit_hit(w, &out_res->err)) tx_failed = 1;
    if (tx_failed) {
        /* Roll back uncommitted instruction mutations */
        sim_undo_rollback(w, atomic_rollback_on_err ? tx_mark : ix_body_mark);
    }
    w->record_undo = prev_rec;

    uint32_t lines_delta = (w->cow_lines_used >= cow_before) ? (w->cow_lines_used - cow_before) : 0U;
    out_res->cow_lines_dirtied      = lines_delta;
    out_res->cow_bytes_materialized = (uint64_t)lines_delta * 64ULL;

    /* 7. Materialize requested post-simulation `accounts[]` snapshots */
    if (opts->requested_accounts_len > 0U && opts->requested_accounts != NULL) {
        out_res->post_accounts = (TrjittSimAccountPost *)calloc(
            opts->requested_accounts_len, sizeof(TrjittSimAccountPost));
        if (out_res->post_accounts) {
            out_res->post_account_count = opts->requested_accounts_len;
            for (uint32_t r = 0U; r < opts->requested_accounts_len; r++) {
                TrjittSimAccountPost *pa = &out_res->post_accounts[r];
                memcpy(pa->pubkey, opts->requested_accounts[r], 32U);
                int32_t sidx = sim_snap_lookup_acct(w->snap, pa->pubkey);
                uint32_t aid = UINT32_MAX;
                if (sidx >= 0) {
                    aid = (uint32_t)sidx;
                } else {
                    for (uint32_t m = 0U; m < SIM_META_HASH_CAP; m++) {
                        if (w->meta_hash[m].epoch == w->sim_epoch &&
                            memcmp(w->meta_hash[m].pubkey, pa->pubkey, 32U) == 0) {
                            aid = w->meta_hash[m].acct_key_id;
                            break;
                        }
                    }
                }
                if (aid == UINT32_MAX) {
                    pa->exists = 0U;
                    continue;
                }
                sim_read_acct_meta(w, aid, NULL, pa->owner, &pa->lamports,
                                   &pa->data_len, &pa->rent_epoch, &pa->executable);
                if (pa->lamports == 0ULL && !pa->executable) {
                    pa->exists   = 0U;
                    pa->data_len = 0ULL;
                    continue;
                }
                pa->exists = 1U;
                if (pa->data_len > 0ULL) {
                    pa->data = (uint8_t *)malloc((size_t)pa->data_len);
                    if (pa->data) {
                        sim_cow_read_acct_bytes(w, aid, 0ULL, pa->data, (size_t)pa->data_len);
                    }
                }
            }
        }
    }

    w->active_res = NULL;
    return 0;
}

/* One transaction as an RPC request states it: signatures, blockhash, validation, execution. */
static int sim_run_tx_on_epoch(TrjittSimWorker *w,
                               const TrjittSimTx *tx,
                               const TrjittSimOptions *opts,
                               int atomic_rollback_on_err,
                               TrjittSimResult *out_res) {
    static const TrjittSimOptions DEFAULT_OPTS = {
        .collect_logs = 1U, .collect_inner_ixs = 1U, .collect_return_data = 1U
    };
    if (!opts) opts = &DEFAULT_OPTS;
    sim_result_reset_fast(out_res);

    /* Agave RPC rule: `sigVerify && replaceRecentBlockhash` is rejected */
    if (opts->sig_verify && opts->replace_recent_blockhash) {
        out_res->err.kind = TRJITT_SIM_ERR_INVALID_PARAMS;
        return 0;
    }
    if (opts->sig_verify) {
        if (tx->num_required_signatures == 0U ||
            tx->signatures_len < tx->num_required_signatures ||
            !tx->signatures || !tx->message_bytes || !tx->static_accounts ||
            tx->num_required_signatures > tx->static_accounts_len) {
            out_res->err.kind = TRJITT_SIM_ERR_SIGNATURE_FAILURE;
            return 0;
        }
        for (uint8_t s = 0U; s < tx->num_required_signatures; s++) {
            if (!sim_ed25519_verify(tx->signatures[s], tx->static_accounts[s],
                                    tx->message_bytes, tx->message_bytes_len)) {
                out_res->err.kind = TRJITT_SIM_ERR_SIGNATURE_FAILURE;
                return 0;
            }
        }
    }
    if (opts->replace_recent_blockhash) {
        out_res->has_replacement_blockhash = 1U;
        memcpy(out_res->replacement_blockhash,
               w->snap->blockhashes[w->snap->bh_count - 1U], 32U);
        out_res->last_valid_block_height = w->snap->last_valid_block_height;
    } else if (opts->check_blockhash) {
        int bh_found = 0;
        for (uint32_t b = 0U; b < w->snap->bh_count && !bh_found; b++) {
            bh_found = memcmp(w->snap->blockhashes[b], tx->recent_blockhash, 32U) == 0;
        }
        if (!bh_found) {
            out_res->err.kind = TRJITT_SIM_ERR_BLOCKHASH_NOT_FOUND;
            return 0;
        }
    }
    if (sim_parse_tx(w->snap, tx, NULL, opts->default_cu_limit, &w->parsed, &out_res->err) != 0) return 0;
    return sim_exec_parsed(w, tx, &w->parsed, NULL, opts, atomic_rollback_on_err, out_res);
}

TRJITT_SIM_API int trjitt_sim_transaction(TrjittSimWorker *w,
                                          const TrjittSimTx *tx,
                                          const TrjittSimOptions *opts,
                                          TrjittSimResult *out_res) {
    if (!w || !w->snap || !w->snap->sealed || !tx || !out_res) return -1;
    trjitt_sim_worker_reset(w);
    return sim_run_tx_on_epoch(w, tx, opts, 0, out_res);
}

TRJITT_SIM_API int trjitt_sim_transaction_blind(TrjittSimWorker *w,
                                                const TrjittSimTx *tx,
                                                const TrjittSimOptions *opts,
                                                const TrjittSimHole *holes,
                                                size_t n_holes,
                                                TrjittSimResult *out_res,
                                                int *saw) {
    if (!w || !w->snap || !w->snap->sealed || !tx || !out_res || !saw || (n_holes > 0U && !holes) || n_holes > SIM_MAX_EXT_REGS) return -1;
    trjitt_sim_worker_reset(w);
    w->holes = holes; w->n_holes = (uint32_t)n_holes; w->saw_hole = 0U;
    const int rc = sim_run_tx_on_epoch(w, tx, opts, 0, out_res);
    *saw = w->saw_hole != 0U;
    w->holes = NULL; w->n_holes = 0U;
    return rc;
}

/* Make `u` what the current epoch reads for its account. */
static int sim_overlay_account(TrjittSimWorker *w, const TrjittSimAccountUpdate *u) {
    static const uint8_t zero_owner[32] = { 0 };
    int32_t  sidx = sim_snap_lookup_acct(w->snap, u->pubkey);
    uint32_t aid  = sim_resolve_acct_id(w, u->pubkey, (sidx >= 0) ? (uint32_t)sidx : SIM_COW_NONE);
    if (aid == SIM_COW_NONE) return -1;
    uint64_t old_len = 0ULL;
    sim_read_acct_meta(w, aid, NULL, NULL, NULL, &old_len, NULL, NULL);
    const uint64_t new_len = (u->lamports == 0ULL) ? 0ULL : u->data_len;
    if (new_len > TRJITT_SIM_MAX_ACCOUNT_BYTES || (new_len > 0ULL && !u->data)) return -1;
    SimMetaEntry *me = sim_ensure_acct_meta_mut(w, aid);
    if (!me) return -1;
    me->lamports   = u->lamports;
    me->data_len   = new_len;
    me->executable = (u->lamports == 0ULL) ? 0U : u->executable;
    memcpy(me->owner, (u->lamports == 0ULL || !u->owner) ? zero_owner : u->owner, 32U);
    if (u->lamports != 0ULL) me->rent_epoch = u->rent_epoch;
    /* Past an account's length the overlay reads as zeros. */
    const uint64_t span = (old_len > new_len) ? old_len : new_len;
    for (uint64_t off = 0ULL; off < span; off += 64ULL) {
        uint8_t cur[64], want[64];
        const size_t take = (span - off > 64ULL) ? 64U : (size_t)(span - off);
        sim_cow_read_acct_bytes(w, aid, off, cur, take);
        memset(want, 0, sizeof(want));
        if (off < new_len) {
            memcpy(want, u->data + off, (new_len - off > (uint64_t)take) ? take : (size_t)(new_len - off));
        }
        if (memcmp(cur, want, take) == 0) continue;
        uint8_t *line = sim_cow_materialize_line(w, aid, (uint32_t)(off >> 6), 0);
        if (!line) return -1;
        memcpy(line, want, take);
    }
    return 0;
}

TRJITT_SIM_API int trjitt_sim_transaction_with_state(TrjittSimWorker *w,
                                                     const TrjittSimTx *tx,
                                                     const TrjittSimOptions *opts,
                                                     const TrjittSimAccountUpdate *state,
                                                     size_t n_state,
                                                     TrjittSimResult *out_res) {
    if (!w || !w->snap || !w->snap->sealed || !tx || !out_res || (n_state > 0U && !state)) return -1;
    trjitt_sim_worker_reset(w);
    const int prev_rec = w->record_undo;
    w->record_undo = 0;
    int bad = 0;
    for (size_t i = 0U; i < n_state && !bad; i++) {
        if (!state[i].pubkey) return -1;
        bad = sim_overlay_account(w, &state[i]) != 0;
    }
    w->record_undo = prev_rec;
    if (bad) {
        sim_result_reset_fast(out_res);
        out_res->err.kind = TRJITT_SIM_ERR_OVERLAY_CAPACITY;
        return 0;
    }
    return sim_run_tx_on_epoch(w, tx, opts, 0, out_res);
}

TRJITT_SIM_API int trjitt_sim_bundle(TrjittSimWorker *w,
                                     const TrjittSimTx *txs,
                                     size_t tx_count,
                                     const TrjittSimOptions *per_tx_opts,
                                     TrjittSimResult *out_tx_results,
                                     TrjittSimBundleResult *out_bundle) {
    if (!w || !w->snap || !w->snap->sealed || !out_bundle) return -1;
    if (tx_count > 0U && (!txs || !out_tx_results)) return -1;

    memset(out_bundle, 0, sizeof(*out_bundle));
    out_bundle->tx_count   = (uint32_t)tx_count;
    out_bundle->tx_results = out_tx_results;
    out_bundle->succeeded  = 1U;

    /* Reset once at bundle start: all `tx_1 .. tx_N` share ONE cumulative `sim_epoch`! */
    trjitt_sim_worker_reset(w);

    for (size_t i = 0U; i < tx_count; i++) {
        const TrjittSimOptions *opt = per_tx_opts ? &per_tx_opts[i] : NULL;
        int rc = sim_run_tx_on_epoch(w, &txs[i], opt, 1 /* rollback whole failed tx */,
                                     &out_tx_results[i]);
        if (rc != 0) return rc;
        out_bundle->executed_count++;
        out_bundle->total_units_consumed += out_tx_results[i].units_consumed;
        if (out_tx_results[i].err.kind != TRJITT_SIM_OK) {
            out_bundle->succeeded       = 0U;
            out_bundle->failed_tx_index = (uint32_t)i;
            out_bundle->first_err       = out_tx_results[i].err;
            break;
        }
    }

    /* Reset the entire N-tx bundle overlay in 1 `sim_epoch++` (`< 30 ns`)! */
    trjitt_sim_worker_reset(w);
    return 0;
}

/* ============================================================================
 * 10. Helius / Solana JSON-RPC `simulateTransaction` Formatter
 * ============================================================================ */

typedef struct SimJsonBuf {
    char  *buf;
    size_t cap;
    size_t len;
} SimJsonBuf;

static void sim_json_printf(SimJsonBuf *jb, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    char tmp[2048];
    int n = vsnprintf(tmp, sizeof(tmp), fmt, ap);
    va_end(ap);
    if (n <= 0) return;
    size_t slen = (size_t)n;
    if (slen >= sizeof(tmp)) slen = sizeof(tmp) - 1U;
    if (jb->buf && jb->len + slen < jb->cap) {
        memcpy(jb->buf + jb->len, tmp, slen);
        jb->buf[jb->len + slen] = '\0';
    }
    jb->len += slen;
}

static void sim_json_escaped_str(SimJsonBuf *jb, const char *s) {
    sim_json_printf(jb, "\"");
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '"' || *p == '\\') sim_json_printf(jb, "\\%c", *p);
        else if (*p == '\n') sim_json_printf(jb, "\\n");
        else if (*p == '\r') sim_json_printf(jb, "\\r");
        else if (*p == '\t') sim_json_printf(jb, "\\t");
        else if (*p < 0x20U) sim_json_printf(jb, "\\u%04x", (unsigned)*p);
        else sim_json_printf(jb, "%c", (char)*p);
    }
    sim_json_printf(jb, "\"");
}

static const char *sim_ix_err_name(uint32_t kind) {
    switch ((TrjittSimErrKind)kind) {
        case TRJITT_SIM_IX_ERR_INVALID_ARGUMENT:           return "InvalidArgument";
        case TRJITT_SIM_IX_ERR_INVALID_INSTRUCTION_DATA:   return "InvalidInstructionData";
        case TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_DATA:       return "InvalidAccountData";
        case TRJITT_SIM_IX_ERR_ACCOUNT_DATA_TOO_SMALL:     return "AccountDataTooSmall";
        case TRJITT_SIM_IX_ERR_INSUFFICIENT_FUNDS:         return "InsufficientFunds";
        case TRJITT_SIM_IX_ERR_INCORRECT_PROGRAM_ID:       return "IncorrectProgramId";
        case TRJITT_SIM_IX_ERR_MISSING_REQUIRED_SIG:       return "MissingRequiredSignature";
        case TRJITT_SIM_IX_ERR_ACCOUNT_ALREADY_INIT:       return "AccountAlreadyInitialized";
        case TRJITT_SIM_IX_ERR_UNINITIALIZED_ACCOUNT:      return "UninitializedAccount";
        case TRJITT_SIM_IX_ERR_UNBALANCED_INSTRUCTION:     return "UnbalancedInstruction";
        case TRJITT_SIM_IX_ERR_MODIFIED_PROGRAM_ID:        return "ModifiedProgramId";
        case TRJITT_SIM_IX_ERR_EXTERNAL_LAMPORT_SPEND:     return "ExternalAccountLamportSpend";
        case TRJITT_SIM_IX_ERR_EXTERNAL_DATA_MODIFIED:     return "ExternalAccountDataModified";
        case TRJITT_SIM_IX_ERR_READONLY_LAMPORT_CHANGE:    return "ReadonlyLamportChange";
        case TRJITT_SIM_IX_ERR_READONLY_DATA_MODIFIED:     return "ReadonlyDataModified";
        case TRJITT_SIM_IX_ERR_PRIVILEGE_ESCALATION:       return "PrivilegeEscalation";
        case TRJITT_SIM_IX_ERR_EXECUTABLE_MODIFIED:        return "ExecutableModified";
        case TRJITT_SIM_IX_ERR_RENT_EPOCH_MODIFIED:        return "RentEpochModified";
        case TRJITT_SIM_IX_ERR_NOT_ENOUGH_ACCOUNT_KEYS:    return "NotEnoughAccountKeys";
        case TRJITT_SIM_IX_ERR_MAX_DATA_INCREASE_EXCEEDED: return "MaxAccountsDataAllocationsExceeded";
        case TRJITT_SIM_IX_ERR_INVALID_REALLOC:            return "InvalidRealloc";
        case TRJITT_SIM_IX_ERR_CALL_DEPTH:                 return "CallDepth";
        case TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET:       return "ComputationalBudgetExceeded";
        case TRJITT_SIM_IX_ERR_UNSUPPORTED_PROGRAM:        return "UnsupportedProgramId";
        case TRJITT_SIM_IX_ERR_ACCOUNT_BORROW_FAILED:           return "AccountBorrowFailed";
        case TRJITT_SIM_IX_ERR_MAX_SEED_LENGTH_EXCEEDED:        return "MaxSeedLengthExceeded";
        case TRJITT_SIM_IX_ERR_INVALID_SEEDS:                   return "InvalidSeeds";
        case TRJITT_SIM_IX_ERR_BORSH_IO:                        return "BorshIoError";
        case TRJITT_SIM_IX_ERR_ACCOUNT_NOT_RENT_EXEMPT:         return "AccountNotRentExempt";
        case TRJITT_SIM_IX_ERR_UNSUPPORTED_SYSVAR:              return "UnsupportedSysvar";
        case TRJITT_SIM_IX_ERR_ILLEGAL_OWNER:                   return "IllegalOwner";
        case TRJITT_SIM_IX_ERR_MAX_TRACE_LENGTH_EXCEEDED:       return "MaxInstructionTraceLengthExceeded";
        case TRJITT_SIM_IX_ERR_BUILTINS_MUST_CONSUME_CU:        return "BuiltinProgramsMustConsumeComputeUnits";
        case TRJITT_SIM_IX_ERR_INVALID_ACCOUNT_OWNER:           return "InvalidAccountOwner";
        case TRJITT_SIM_IX_ERR_ARITHMETIC_OVERFLOW:             return "ArithmeticOverflow";
        case TRJITT_SIM_IX_ERR_IMMUTABLE:                       return "Immutable";
        case TRJITT_SIM_IX_ERR_INCORRECT_AUTHORITY:             return "IncorrectAuthority";
        case TRJITT_SIM_IX_ERR_INVALID_ERROR:                   return "InvalidError";
        default:                                           return "ProgramFailedToComplete";
    }
}

TRJITT_SIM_API size_t trjitt_sim_format_rpc_json(const TrjittSimSnapshot *snap,
                                                 const TrjittSimResult *res,
                                                 char *buf,
                                                 size_t buf_cap) {
    if (!res) return 0U;
    SimJsonBuf jb = { buf, buf_cap, 0U };
    if (buf && buf_cap > 0U) buf[0] = '\0';

    uint64_t slot = snap ? snap->slot : 0ULL;
    sim_json_printf(&jb, "{\"context\":{\"slot\":%" PRIu64 "},\"value\":{\"err\":", slot);
    if (res->err.kind == TRJITT_SIM_OK) {
        sim_json_printf(&jb, "null");
    } else if (res->err.kind == TRJITT_SIM_IX_ERR_CUSTOM) {
        sim_json_printf(&jb, "{\"InstructionError\":[%u,{\"Custom\":%u}]}",
                        res->err.ix_index, res->err.custom_code);
    } else if (res->err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY) {
        sim_json_printf(&jb, "\"TrjittOverlayCapacity\"");
    } else if (res->err.kind == TRJITT_SIM_ERR_ENGINE) {
        sim_json_printf(&jb, "\"TrjittEngineUnavailable\"");
    } else if (res->err.kind == TRJITT_SIM_ERR_ACCOUNT_LOADED_TWICE) {
        sim_json_printf(&jb, "\"AccountLoadedTwice\"");
    } else if (res->err.kind >= 10U) {
        sim_json_printf(&jb, "{\"InstructionError\":[%u,\"%s\"]}",
                        res->err.ix_index, sim_ix_err_name(res->err.kind));
    } else {
        const char *tname =
            (res->err.kind == TRJITT_SIM_ERR_SIGNATURE_FAILURE)          ? "SignatureFailure" :
            (res->err.kind == TRJITT_SIM_ERR_BLOCKHASH_NOT_FOUND)        ? "BlockhashNotFound" :
            (res->err.kind == TRJITT_SIM_ERR_ACCOUNT_NOT_FOUND)          ? "AccountNotFound" :
            (res->err.kind == TRJITT_SIM_ERR_INSUFFICIENT_FUNDS_FOR_FEE) ? "InsufficientFundsForFee" :
            (res->err.kind == TRJITT_SIM_ERR_INVALID_ACCOUNT_FOR_FEE)    ? "InvalidAccountForFee" :
            (res->err.kind == TRJITT_SIM_ERR_ADDRESS_LOOKUP_NOT_FOUND)   ? "AddressLookupTableNotFound" :
            (res->err.kind == TRJITT_SIM_ERR_ADDRESS_LOOKUP_INVALID_INDEX)? "InvalidAddressLookupTableIndex" :
            (res->err.kind == TRJITT_SIM_ERR_DUPLICATE_INSTRUCTION)      ? "DuplicateInstruction" :
                                                                           "InvalidParams";
        sim_json_printf(&jb, "\"%s\"", tname);
    }

    /* logs[] */
    sim_json_printf(&jb, ",\"logs\":[");
    for (uint32_t i = 0U; i < res->log_count; i++) {
        if (i > 0U) sim_json_printf(&jb, ",");
        sim_json_escaped_str(&jb, res->logs[i]);
    }
    sim_json_printf(&jb, "]");

    /* unitsConsumed */
    sim_json_printf(&jb, ",\"unitsConsumed\":%" PRIu64, res->units_consumed);

    /* returnData */
    sim_json_printf(&jb, ",\"returnData\":");
    if (!res->return_data.present) {
        sim_json_printf(&jb, "null");
    } else {
        char b58[45], b64[1400];
        trjitt_sim_base58_encode32(res->return_data.program_id, b58);
        sim_base64_encode(res->return_data.data, res->return_data.len, b64, sizeof(b64));
        sim_json_printf(&jb, "{\"programId\":\"%s\",\"data\":[\"%s\",\"base64\"]}", b58, b64);
    }

    /* innerInstructions */
    sim_json_printf(&jb, ",\"innerInstructions\":");
    if (!res->inner_ixs && res->inner_ix_count == 0U) {
        sim_json_printf(&jb, "[]");
    } else {
        sim_json_printf(&jb, "[");
        uint32_t idx = 0U;
        int first_group = 1;
        while (idx < res->inner_ix_count) {
            uint16_t outer = res->inner_ixs[idx].outer_ix_index;
            if (!first_group) sim_json_printf(&jb, ",");
            first_group = 0;
            sim_json_printf(&jb, "{\"index\":%u,\"instructions\":[", (unsigned)outer);
            int first_in = 1;
            while (idx < res->inner_ix_count && res->inner_ixs[idx].outer_ix_index == outer) {
                const TrjittSimInnerIx *in = &res->inner_ixs[idx++];
                if (!first_in) sim_json_printf(&jb, ",");
                first_in = 0;
                char d58[1500];
                sim_base58_encode(in->data, in->data_len, d58, sizeof(d58));
                sim_json_printf(&jb, "{\"programIdIndex\":%u,\"stackHeight\":%u,\"accounts\":[",
                                (unsigned)in->program_id_index, (unsigned)in->stack_height);
                for (uint8_t k = 0U; k < in->accounts_len; k++) {
                    if (k > 0U) sim_json_printf(&jb, ",");
                    sim_json_printf(&jb, "%u", (unsigned)in->accounts[k]);
                }
                sim_json_printf(&jb, "],\"data\":\"%s\"}", d58);
            }
            sim_json_printf(&jb, "]}");
        }
        sim_json_printf(&jb, "]");
    }

    /* post-sim accounts[] */
    sim_json_printf(&jb, ",\"accounts\":");
    if (res->post_account_count == 0U || !res->post_accounts) {
        sim_json_printf(&jb, "null");
    } else {
        sim_json_printf(&jb, "[");
        for (uint32_t a = 0U; a < res->post_account_count; a++) {
            if (a > 0U) sim_json_printf(&jb, ",");
            const TrjittSimAccountPost *pa = &res->post_accounts[a];
            if (!pa->exists) {
                sim_json_printf(&jb, "null");
                continue;
            }
            char ow58[45];
            trjitt_sim_base58_encode32(pa->owner, ow58);
            size_t b64_cap = ((size_t)pa->data_len / 3U + 2U) * 4U + 8U;
            char *b64 = (char *)malloc(b64_cap);
            if (b64) {
                sim_base64_encode(pa->data, (size_t)pa->data_len, b64, b64_cap);
            }
            sim_json_printf(&jb,
                            "{\"lamports\":%" PRIu64 ",\"owner\":\"%s\",\"data\":[\"%s\",\"base64\"],"
                            "\"executable\":%s,\"rentEpoch\":%" PRIu64 ",\"space\":%" PRIu64 "}",
                            pa->lamports, ow58, b64 ? b64 : "",
                            pa->executable ? "true" : "false", pa->rent_epoch, pa->data_len);
            free(b64);
        }
        sim_json_printf(&jb, "]");
    }

    /* replacementBlockhash */
    if (res->has_replacement_blockhash) {
        char bh58[45];
        trjitt_sim_base58_encode32(res->replacement_blockhash, bh58);
        sim_json_printf(&jb, ",\"replacementBlockhash\":{\"blockhash\":\"%s\","
                        "\"lastValidBlockHeight\":%" PRIu64 "}",
                        bh58, res->last_valid_block_height);
    }

    sim_json_printf(&jb, "}}");
    return jb.len;
}

/* ============================================================================
 * 11. Multi-Core Engine & Adaptive 3-Gear Counterfactual Router
 * ============================================================================ */

typedef enum SimPoolJobKind {
    SIM_JOB_NONE        = 0,
    SIM_JOB_TX_BATCH    = 1,
    SIM_JOB_QUOTE_GEAR1 = 2,
    SIM_JOB_QUOTE_GEAR2 = 3,
    SIM_JOB_QUOTE_HYBRID = 4, /* Gear 2 from the back of a batch the GPU takes from the front */
    SIM_JOB_STOP        = 5
} SimPoolJobKind;

/* What a helper needs to decide whether it takes part in a job, in one word: generation, thread
 * count and kind. The caller waits only for the helpers a job names, so a helper it does not
 * name may still be looking at job N when job N + 1 is published. Were kind and thread count
 * separate fields, it could pair N's generation with N + 1's fields, run N + 1, and then run it
 * again under its own generation. The other `job_*` fields are read by participants only, and
 * the caller does not touch them while one is running. */
#define SIM_JOB_WORD(gen, threads, kind) (((uint64_t)(gen) << 16) | ((uint64_t)(threads) << 4) | (uint64_t)(kind))
#define SIM_JOB_GEN(word)     ((word) >> 16)
#define SIM_JOB_THREADS(word) ((uint32_t)((word) >> 4) & 0xFFFU)
#define SIM_JOB_KIND(word)    ((SimPoolJobKind)((word) & 0xFU))

typedef struct SimThreadStats {
    uint64_t cu;
    uint64_t cow_lines;
    uint64_t bcasts;
    uint64_t retired;
    uint64_t busy_ns;
    uint8_t  pad[24];
} __attribute__((aligned(64))) SimThreadStats;

struct TrjittSimEngine {
    const TrjittSimSnapshot  *snap;
    uint32_t                  num_workers;
    TrjittSimWorker         **workers;         /* Main worker per thread (`[0 .. num_workers-1]`) */
    TrjittSimWorker         **simd_subworkers; /* 7 more lanes per thread, each allocated on first Gear 1 use */
    pthread_t                *threads;         /* `num_workers - 1` helper pthreads */
    uint32_t                 *thread_ids;

    struct SimGpu            *gpu;             /* Gear 3; NULL until enabled */
    uint64_t                  snap_seq;        /* counts the snapshots the engine was bound to */

    /* Persistent fork-join pool. Helpers spin briefly on `job_word` before parking on
     * `cv_start`, so back-to-back batches do not pay a futex wake per helper. */
    pthread_mutex_t           mu;
    pthread_cond_t            cv_start;
    pthread_cond_t            cv_done;
    uint64_t                  job_word;         /* atomic: `SIM_JOB_WORD` of the latest job */
    uint32_t                  sleepers;         /* helpers parked on `cv_start` (under `mu`) */
    uint32_t                  started_helpers;
    uint64_t                  gpu_item_ns;      /* the same for a quote of a hybrid batch's GPU share */
    uint64_t                  item_ns_kind[6];  /* per-item cost of recent batches, by job kind */

    size_t                    job_chunk;
    size_t                    job_count;
    const TrjittSimTx        *job_txs;
    const TrjittSimOptions   *job_opts;
    TrjittSimResult          *job_tx_results;

    uint32_t                  job_gear1_native; /* Gear 1 batch runs the native 8-lane image */
    const TrjittSimTx        *job_base_tx;
    SimParsedTx               job_parsed;       /* `job_base_tx`, validated once per batch */
    TrjittSimErr              job_parse_err;    /* why it was rejected, if it was */
    const TrjittSimQuotePatch*job_patches;
    const size_t             *job_index;       /* Gear 2: the quotes to run, NULL for all */
    TrjittSimQuoteOut        *job_quote_outs;

    /* Per-thread telemetry, one cache line each */
    struct SimThreadStats    *thr;

    /* Written by every participating thread: kept off the read-mostly lines above. */
    size_t                    job_cursor     __attribute__((aligned(64)));
    uint64_t                  job_span       __attribute__((aligned(64))); /* hybrid: unclaimed quotes [low half, high half) */
    uint32_t                  active_helpers __attribute__((aligned(64)));
    uint8_t                   tail_pad[60];
};

/* Build the instruction `patch` asks for: the base instruction with some of its data bytes
 * replaced, in `buf`. `out->ix_index` is UINT32_MAX when the quote leaves the message as it is
 * (`data_len == 0`). Returns -1 when the patch does not fit the message. */
static int sim_apply_quote_patch(const TrjittSimTx *tx, uint32_t n_accts,
                                 const TrjittSimQuotePatch *patch, uint8_t buf[SIM_MAX_IX_DATA],
                                 SimIxPatch *out) {
    out->ix_index = UINT32_MAX;
    if ((patch->probe_src_acct != 0xFFU && patch->probe_src_acct >= n_accts) ||
        (patch->probe_dst_acct != 0xFFU && patch->probe_dst_acct >= n_accts)) {
        return -1;
    }
    if (patch->data_len == 0U) return 0;
    if (patch->ix_index >= tx->instructions_len || patch->data_len > sizeof(patch->bytes)) return -1;
    const TrjittSimCompiledIx *orig = &tx->instructions[patch->ix_index];
    if (orig->data_len > SIM_MAX_IX_DATA || patch->data_offset > orig->data_len ||
        patch->data_len > orig->data_len - patch->data_offset) {
        return -1;
    }
    memcpy(buf, orig->data, orig->data_len);
    memcpy(buf + patch->data_offset, patch->bytes, patch->data_len);
    out->ix_index = patch->ix_index;
    out->ix       = *orig;
    out->ix.data  = buf;
    return 0;
}

/* A little-endian u64 of account `ti` as the run left it, 0 past the account's end. */
static uint64_t sim_probe_u64(const TrjittSimWorker *w, uint32_t acct_id, uint32_t off) {
    uint64_t len = 0ULL;
    uint8_t  b[8];
    sim_read_acct_meta(w, acct_id, NULL, NULL, NULL, &len, NULL, NULL);
    if ((uint64_t)off + 8ULL > len) return 0ULL;
    sim_cow_read_acct_bytes(w, acct_id, off, b, 8U);
    return sim_rd64_le(b);
}

static void sim_extract_quote_out(const TrjittSimWorker *w,
                                  const TrjittSimQuotePatch *patch,
                                  const TrjittSimResult *res,
                                  TrjittSimQuoteOut *out) {
    memset(out, 0, sizeof(*out));
    out->err            = res->err;
    out->units_consumed = res->units_consumed;
    if (res->return_data.present && res->return_data.len >= 8U) {
        out->return_data_u64 = sim_rd64_le(res->return_data.data);
    }
    if (res->err.kind != TRJITT_SIM_OK) return;

    const uint32_t boff = patch->balance_offset ? patch->balance_offset : 64U;
    if (patch->probe_src_acct != 0xFFU) {
        out->post_src_balance = sim_probe_u64(w, w->tx_acct_ids[patch->probe_src_acct], boff);
    }
    if (patch->probe_dst_acct != 0xFFU) {
        const uint32_t id = w->tx_acct_ids[patch->probe_dst_acct];
        uint64_t pre = 0ULL;
        if ((id & 0x80000000U) == 0U) {
            const SimAcctRec *sa = sim_snap_acct(w->snap, id);
            if ((uint64_t)boff + 8ULL <= sa->data_len) pre = sim_rd64_le(sa->data + boff);
        }
        out->post_dst_balance = sim_probe_u64(w, id, boff);
        if (out->post_dst_balance >= pre) out->amount_out_delta = out->post_dst_balance - pre;
        if (patch->withheld_offset > 0U) out->withheld_fee = sim_probe_u64(w, id, patch->withheld_offset);
    }
}

/* Counterfactual quotes pay no fee and collect nothing but return data. */
static const TrjittSimOptions SIM_QUOTE_OPTS = {
    .collect_return_data    = 1U,
    .lamports_per_signature = UINT64_MAX
};

/* One quote on native `trjitt` code. The base transaction was parsed once for the whole batch;
 * only a quote that patches a ComputeBudget instruction is parsed again. */
static void sim_run_gear2_cow_item(TrjittSimEngine *eng, uint32_t tid, size_t idx) {
    TrjittSimWorker *w = eng->workers[tid];
    const TrjittSimTx *btx = eng->job_base_tx;
    const TrjittSimQuotePatch *patch = &eng->job_patches[idx];
    TrjittSimQuoteOut *out = &eng->job_quote_outs[idx];

    if (eng->job_parse_err.kind != TRJITT_SIM_OK) {
        memset(out, 0, sizeof(*out));
        out->err = eng->job_parse_err;
        return;
    }
    uint8_t    buf[SIM_MAX_IX_DATA];
    SimIxPatch ip;
    const SimParsedTx *pt = &eng->job_parsed;
    TrjittSimErr perr = { TRJITT_SIM_ERR_INVALID_PARAMS, patch->ix_index, 0U };
    int rc = sim_apply_quote_patch(btx, pt->n_accts, patch, buf, &ip);
    if (rc == 0 && ip.ix_index != UINT32_MAX &&
        memcmp(pt->keys[ip.ix.program_id_index], SIM_COMPUTE_BUDGET_ID, 32U) == 0) {
        rc = sim_parse_tx(w->snap, btx, &ip, 0U, &w->parsed, &perr);
        pt = &w->parsed;
    }
    if (rc != 0) {
        memset(out, 0, sizeof(*out));
        out->err = perr;
        return;
    }

    TrjittSimResult res;
    sim_result_reset_fast(&res);
    trjitt_sim_worker_reset(w);
    (void)sim_exec_parsed(w, btx, pt, &ip, &SIM_QUOTE_OPTS, 0, &res);
    sim_extract_quote_out(w, patch, &res, out);
    eng->thr[tid].cu        += res.units_consumed;
    eng->thr[tid].cow_lines += res.cow_lines_dirtied;
    trjitt_sim_result_clear(&res);
}

#include "trjitt_sim_gpu.h"

/* The lane workers of thread `tid`, allocated the first time the thread runs Gear 1. */
static int sim_gear1_workers(TrjittSimEngine *eng, uint32_t tid, uint32_t lanes, TrjittSimWorker *out[8]) {
    out[0] = eng->workers[tid];
    for (uint32_t l = 1U; l < lanes; l++) {
        TrjittSimWorker **sub = &eng->simd_subworkers[(size_t)tid * 7U + (l - 1U)];
        if (!*sub) *sub = trjitt_sim_worker_new(eng->snap);
        if (!*sub) return -1;
        out[l] = *sub;
    }
    return 0;
}

/* Execute up to 8 quotes of a transaction with one sBPF instruction (first, then ComputeBudget
 * instructions only) in lockstep. Whatever does not fit the lockstep form, down to a single
 * lane that cannot be set up, sends the chunk to Gear 2, which reports it per quote. */
static void sim_run_gear1_simd_chunk(TrjittSimEngine *eng,
                                     uint32_t tid,
                                     size_t base_idx,
                                     uint32_t chunk_n) {
    const TrjittSimTx *btx = eng->job_base_tx;
    const SimParsedTx *pt  = &eng->job_parsed;
    const TrjittSimCompiledIx *ci = &btx->instructions[0];
    TrjittSimWorker *lanes_w[8]   = {0};
    TrjittNativeCtx *lane_ctxs[8] = {0};
    TrjittSimResult  lane_res[8];
    uint8_t          patched_data[8][SIM_MAX_IX_DATA];

    int fits = pt->root_depth == 1U && sim_gear1_workers(eng, tid, chunk_n, lanes_w) == 0;
    for (uint32_t l = 0U; l < chunk_n && fits; l++) {
        SimIxPatch ip;
        fits = sim_apply_quote_patch(btx, pt->n_accts, &eng->job_patches[base_idx + l],
                                     patched_data[l], &ip) == 0;
        if (fits && ip.ix_index == UINT32_MAX && ci->data_len) {
            memcpy(patched_data[l], ci->data, ci->data_len);
        }
    }

again:
    for (uint32_t l = 0U; l < chunk_n && fits; l++) {
        TrjittSimWorker *w = lanes_w[l];
        trjitt_sim_worker_reset(w);
        sim_result_reset_fast(&lane_res[l]);
        sim_begin_tx(w, pt, &lane_res[l]);
        w->collect_logs        = 0U;
        w->collect_inner_ixs   = 0U;
        w->collect_return_data = 1U;
        w->is_simd_mode        = 1U;
        w->record_undo         = 1;   /* nested CPI frames may be re-run (`sim_exec_frame`) */
        w->cur_depth           = 1U;

        uint32_t ix_aids[TRJITT_SIM_MAX_IX_ACCOUNTS];
        uint8_t  ix_sig[TRJITT_SIM_MAX_IX_ACCOUNTS];
        uint8_t  ix_wr[TRJITT_SIM_MAX_IX_ACCOUNTS];
        SimCallFrame *f = NULL;
        fits = sim_resolve_accts(w, pt) == 0;
        for (uint32_t k = 0U; k < ci->accounts_len && fits; k++) {
            uint8_t ti = ci->accounts[k];
            ix_aids[k] = w->tx_acct_ids[ti];
            ix_sig[k]  = pt->sig[ti];
            ix_wr[k]   = pt->wr[ti];
        }
        fits = fits && sim_prepare_frame(w, 1U, 0U, pt->keys[ci->program_id_index], ci->accounts_len,
                                         ix_aids, ci->accounts, ix_sig, ix_wr,
                                         NULL, NULL, patched_data[l], ci->data_len, &f) == 0;
        if (fits) lane_ctxs[l] = &f->host.native;
    }

    TrjittSimProgram *prog = fits ? lanes_w[0]->frames[0].prog : NULL;
    TrjittSimdStats simd_st;
    memset(&simd_st, 0, sizeof(simd_st));
    if (fits) {
        const TrjittSimd8Program *simd8_prog = eng->job_gear1_native ? sim_prog_simd8(prog) : NULL;
        if (simd8_prog != NULL) {
            fits = trjitt_host_exec_simd8(simd8_prog, lane_ctxs, chunk_n, NULL) == 0;
        } else {
            fits = trjitt_simd_exec_batch(prog->simd_prog, lane_ctxs, chunk_n,
                                          TRJITT_SIMD_BACKEND_AUTO, &simd_st) == 0;
        }
    }
    if (!fits) {
        for (uint32_t l = 0U; l < chunk_n; l++) {
            if (lanes_w[l]) {
                lanes_w[l]->active_res = NULL;
                lanes_w[l]->cur_depth  = 0U;
            }
        }
        for (uint32_t l = 0U; l < chunk_n; l++) sim_run_gear2_cow_item(eng, tid, base_idx + l);
        return;
    }
    /* A lane that stored outside a window it was given widens it; every lane starts over from
     * a fresh epoch, so the whole chunk is simply run again. */
    for (uint32_t l = 0U; l < chunk_n; l++) {
        if (sim_frame_missed_store_window(lanes_w[l], &lanes_w[l]->frames[0])) {
            sim_grow_store_window(lanes_w[l], &lanes_w[l]->frames[0]);
            goto again;
        }
    }
    eng->thr[tid].bcasts  += simd_st.broadcast_loads;
    eng->thr[tid].retired += simd_st.lane_insns_retired;

    for (uint32_t l = 0U; l < chunk_n; l++) {
        TrjittSimWorker *w = lanes_w[l];
        int rc = sim_finish_sbpf_frame(w, &w->frames[0], (int64_t)pt->cu_limit, "");
        uint32_t failed_ix = 0U;
        /* The ComputeBudget instructions behind it: 150 units each. */
        for (uint32_t ix = 1U; ix < btx->instructions_len && rc == 0; ix++) {
            if (w->tx_cu_remaining < 150) {
                w->tx_cu_remaining = 0;
                w->pending_ix_err  = TRJITT_SIM_IX_ERR_COMPUTATIONAL_BUDGET;
                failed_ix = ix;
                rc = -1;
            } else {
                w->tx_cu_remaining -= 150;
                lane_res[l].return_data.present = 0U;
                lane_res[l].return_data.len     = 0U;
            }
        }
        w->cur_depth  = 0U;
        w->active_res = NULL;
        lane_res[l].units_consumed = (w->tx_cu_remaining >= 0)
                                         ? pt->cu_limit - (uint64_t)w->tx_cu_remaining : pt->cu_limit;
        if (!sim_engine_limit_hit(w, &lane_res[l].err) && rc != 0) {
            lane_res[l].err = (TrjittSimErr){
                (w->pending_ix_err != TRJITT_SIM_OK) ? w->pending_ix_err
                                                     : (uint32_t)TRJITT_SIM_IX_ERR_PROGRAM_FAILED_TO_COMPLETE,
                failed_ix, w->pending_custom_code
            };
        }
        sim_extract_quote_out(w, &eng->job_patches[base_idx + l],
                              &lane_res[l], &eng->job_quote_outs[base_idx + l]);
        eng->thr[tid].cu        += lane_res[l].units_consumed;
        eng->thr[tid].cow_lines += w->cow_lines_used;
    }
}

/* Claim up to `want` quotes of a hybrid batch from its front or its back; 0 when none are left. */
static size_t sim_span_take(TrjittSimEngine *eng, size_t want, int front, size_t *base) {
    uint64_t span = __atomic_load_n(&eng->job_span, __ATOMIC_RELAXED);
    for (;;) {
        const uint32_t lo = (uint32_t)span, hi = (uint32_t)(span >> 32);
        if (lo >= hi || want == 0U) return 0U;
        const uint32_t n = (want < hi - lo) ? (uint32_t)want : hi - lo;
        const uint64_t next = front ? (((uint64_t)hi << 32) | (lo + n)) : (((uint64_t)(hi - n) << 32) | lo);
        if (__atomic_compare_exchange_n(&eng->job_span, &span, next, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            *base = front ? lo : hi - n;
            return n;
        }
    }
}

static void sim_worker_exec_job(TrjittSimEngine *eng, uint32_t tid, SimPoolJobKind kind) {
    eng->thr[tid].cu        = 0ULL;
    eng->thr[tid].cow_lines = 0ULL;
    eng->thr[tid].bcasts    = 0ULL;
    eng->thr[tid].retired   = 0ULL;

    const size_t chunk = eng->job_chunk;
    uint64_t t_busy0 = sim_monotonic_ns();
    if (kind == SIM_JOB_TX_BATCH) {
        for (;;) {
            size_t base = __atomic_fetch_add(&eng->job_cursor, chunk, __ATOMIC_RELAXED);
            if (base >= eng->job_count) break;
            size_t lim = (base + chunk < eng->job_count) ? (base + chunk) : eng->job_count;
            for (size_t i = base; i < lim; i++) {
                (void)trjitt_sim_transaction(eng->workers[tid], &eng->job_txs[i],
                                             eng->job_opts, &eng->job_tx_results[i]);
                eng->thr[tid].cu        += eng->job_tx_results[i].units_consumed;
                eng->thr[tid].cow_lines += eng->job_tx_results[i].cow_lines_dirtied;
            }
        }
    } else if (kind == SIM_JOB_QUOTE_GEAR1) {
        uint32_t vec_w = trjitt_simd_best_width();
        for (;;) {
            size_t base = __atomic_fetch_add(&eng->job_cursor, chunk, __ATOMIC_RELAXED);
            if (base >= eng->job_count) break;
            size_t lim = (base + chunk < eng->job_count) ? (base + chunk) : eng->job_count;
            for (size_t b = base; b < lim; b += vec_w) {
                uint32_t n = (lim - b >= vec_w) ? vec_w : (uint32_t)(lim - b);
                sim_run_gear1_simd_chunk(eng, tid, b, n);
            }
        }
    } else if (kind == SIM_JOB_QUOTE_GEAR2) {
        for (;;) {
            size_t base = __atomic_fetch_add(&eng->job_cursor, chunk, __ATOMIC_RELAXED);
            if (base >= eng->job_count) break;
            size_t lim = (base + chunk < eng->job_count) ? (base + chunk) : eng->job_count;
            for (size_t i = base; i < lim; i++) {
                sim_run_gear2_cow_item(eng, tid, eng->job_index ? eng->job_index[i] : i);
            }
        }
    } else if (kind == SIM_JOB_QUOTE_HYBRID) {
        size_t base = 0U, n;
        while ((n = sim_span_take(eng, chunk, 0, &base)) != 0U) {
            for (size_t i = base; i < base + n; i++) sim_run_gear2_cow_item(eng, tid, i);
        }
    }
    eng->thr[tid].busy_ns = sim_monotonic_ns() - t_busy0;
}

typedef struct SimThreadArg {
    TrjittSimEngine *eng;
    uint32_t         tid;
} SimThreadArg;

#if defined(__x86_64__) || defined(__i386__)
#define SIM_CPU_RELAX() __builtin_ia32_pause()
#elif defined(__aarch64__)
#define SIM_CPU_RELAX() __asm__ __volatile__("yield")
#else
#define SIM_CPU_RELAX() ((void)0)
#endif

/* About 100 us of polling on a 4 GHz core before a helper parks. */
#define SIM_POOL_SPIN_ITERS 20000U

/* A test build (`-DSIM_POOL_TEST_DELAY_US=<n>`) holds helpers up between noticing a job and acting
 * on it, which is where a stale helper meets the next job. */
#ifdef SIM_POOL_TEST_DELAY_US
#define SIM_POOL_TEST_DELAY(tid)                                                          \
    do {                                                                                  \
        struct timespec _d = { 0, (long)(((tid) % 4U) * (SIM_POOL_TEST_DELAY_US) * 1000L) }; \
        nanosleep(&_d, NULL);                                                             \
    } while (0)
#else
#define SIM_POOL_TEST_DELAY(tid) ((void)(tid))
#endif

static void *sim_pool_thread_main(void *arg) {
    SimThreadArg *ta = (SimThreadArg *)arg;
    TrjittSimEngine *eng = ta->eng;
    uint32_t tid = ta->tid;
    free(ta);

    uint64_t seen = 0ULL;
    for (;;) {
        uint64_t word = seen;
        for (uint32_t spin = 0U; spin < SIM_POOL_SPIN_ITERS; spin++) {
            word = __atomic_load_n(&eng->job_word, __ATOMIC_ACQUIRE);
            if (word != seen) break;
            SIM_CPU_RELAX();
        }
        if (word == seen) {
            pthread_mutex_lock(&eng->mu);
            eng->sleepers++;
            while ((word = __atomic_load_n(&eng->job_word, __ATOMIC_ACQUIRE)) == seen) {
                pthread_cond_wait(&eng->cv_start, &eng->mu);
            }
            eng->sleepers--;
            pthread_mutex_unlock(&eng->mu);
        }
        seen = word;
        SIM_POOL_TEST_DELAY(tid);
        if (SIM_JOB_KIND(word) == SIM_JOB_STOP) break;
        if (tid < SIM_JOB_THREADS(word)) {
            sim_worker_exec_job(eng, tid, SIM_JOB_KIND(word));
            if (__atomic_sub_fetch(&eng->active_helpers, 1U, __ATOMIC_ACQ_REL) == 0U) {
                pthread_mutex_lock(&eng->mu);
                pthread_cond_signal(&eng->cv_done);
                pthread_mutex_unlock(&eng->mu);
            }
        }
    }
    return NULL;
}

TRJITT_SIM_API TrjittSimEngine *trjitt_sim_engine_new(const TrjittSimSnapshot *snap,
                                                      uint32_t num_workers) {
    if (!snap || !snap->sealed) return NULL;
    if (num_workers == 0U) num_workers = 1U;
    if (num_workers > 256U) num_workers = 256U;

    void *eng_mem = NULL;
    if (posix_memalign(&eng_mem, 64U, sizeof(TrjittSimEngine)) != 0 || !eng_mem) return NULL;
    TrjittSimEngine *eng = (TrjittSimEngine *)eng_mem;
    memset(eng, 0, sizeof(*eng));
    pthread_mutex_init(&eng->mu, NULL);
    pthread_cond_init(&eng->cv_start, NULL);
    pthread_cond_init(&eng->cv_done, NULL);
    eng->snap           = snap;
    eng->snap_seq       = 1ULL;
    eng->num_workers    = num_workers;
    eng->workers        = (TrjittSimWorker **)calloc(num_workers, sizeof(TrjittSimWorker *));
    eng->simd_subworkers= (TrjittSimWorker **)calloc((size_t)num_workers * 7U, sizeof(TrjittSimWorker *));
    void *thr_mem = NULL;
    if (posix_memalign(&thr_mem, 64U, (size_t)num_workers * sizeof(SimThreadStats)) == 0 && thr_mem) {
        eng->thr = (SimThreadStats *)thr_mem;
        memset(eng->thr, 0, (size_t)num_workers * sizeof(SimThreadStats));
    }

    if (!eng->workers || !eng->simd_subworkers || !eng->thr) {
        trjitt_sim_engine_free(eng);
        return NULL;
    }

    for (uint32_t i = 0U; i < num_workers; i++) {
        eng->workers[i] = trjitt_sim_worker_new(snap);
        if (!eng->workers[i]) {
            trjitt_sim_engine_free(eng);
            return NULL;
        }
    }

    if (num_workers > 1U) {
        eng->threads = (pthread_t *)calloc(num_workers - 1U, sizeof(pthread_t));
        if (!eng->threads) {
            trjitt_sim_engine_free(eng);
            return NULL;
        }
        for (uint32_t i = 1U; i < num_workers; i++) {
            SimThreadArg *ta = (SimThreadArg *)malloc(sizeof(SimThreadArg));
            if (!ta || (ta->eng = eng, ta->tid = i,
                        pthread_create(&eng->threads[i - 1U], NULL, sim_pool_thread_main, ta)) != 0) {
                free(ta);
                eng->started_helpers = i - 1U;
                trjitt_sim_engine_free(eng);
                return NULL;
            }
        }
        eng->started_helpers = num_workers - 1U;
    }
    return eng;
}

TRJITT_SIM_API void trjitt_sim_engine_free(TrjittSimEngine *eng) {
    if (!eng) return;
    if (eng->threads) {
        pthread_mutex_lock(&eng->mu);
        __atomic_store_n(&eng->job_word,
                         SIM_JOB_WORD(SIM_JOB_GEN(eng->job_word) + 1ULL, 0U, SIM_JOB_STOP), __ATOMIC_RELEASE);
        pthread_cond_broadcast(&eng->cv_start);
        pthread_mutex_unlock(&eng->mu);
        for (uint32_t i = 0U; i < eng->started_helpers; i++) {
            pthread_join(eng->threads[i], NULL);
        }
        free(eng->threads);
    }
    pthread_cond_destroy(&eng->cv_done);
    pthread_cond_destroy(&eng->cv_start);
    pthread_mutex_destroy(&eng->mu);
    if (eng->workers) {
        for (uint32_t i = 0U; i < eng->num_workers; i++) {
            trjitt_sim_worker_free(eng->workers[i]);
        }
        free(eng->workers);
    }
    if (eng->simd_subworkers) {
        for (size_t i = 0U; i < (size_t)eng->num_workers * 7U; i++) {
            trjitt_sim_worker_free(eng->simd_subworkers[i]);
        }
        free(eng->simd_subworkers);
    }
    sim_gpu_free(eng->gpu);
    free(eng->thr);
    free(eng);
}

TRJITT_SIM_API int trjitt_sim_engine_set_affinity(TrjittSimEngine *eng,
                                                  const uint32_t *cpus, uint32_t cpu_count) {
    if (!eng || !cpus || cpu_count == 0U) return -1;
#if defined(__linux__)
    for (uint32_t i = 0U; i < eng->started_helpers; i++) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(cpus[(i + 1U) % cpu_count], &set);
        if (pthread_setaffinity_np(eng->threads[i], sizeof(set), &set) != 0) return -1;
    }
    return 0;
#else
    return -1;
#endif
}

TRJITT_SIM_API int trjitt_sim_engine_update_snapshot(TrjittSimEngine *eng,
                                                     const TrjittSimSnapshot *snap) {
    if (!eng || !snap || !snap->sealed) return -1;
    eng->snap = snap;
    eng->snap_seq++;
    for (uint32_t i = 0U; i < eng->num_workers; i++) {
        (void)trjitt_sim_worker_bind_snapshot(eng->workers[i], snap);
        for (uint32_t l = 0U; l < 7U; l++) {
            TrjittSimWorker *sub = eng->simd_subworkers[(size_t)i * 7U + l];
            if (sub) (void)trjitt_sim_worker_bind_snapshot(sub, snap);
        }
    }
    return 0;
}

TRJITT_SIM_API int trjitt_sim_engine_enable_gpu(TrjittSimEngine *eng, const TrjittSimGpuOptions *opts) {
    if (!eng) return -1;
    sim_gpu_free(eng->gpu);
    eng->gpu = sim_gpu_new(opts);
    return (eng->gpu && eng->gpu->q) ? 0 : -1;
}

TRJITT_SIM_API void trjitt_sim_engine_disable_gpu(TrjittSimEngine *eng) {
    if (!eng) return;
    sim_gpu_free(eng->gpu);
    eng->gpu = NULL;
}

TRJITT_SIM_API const char *trjitt_sim_engine_gpu_info(const TrjittSimEngine *eng) {
    return (eng && eng->gpu) ? eng->gpu->info : "no GPU: not enabled";
}

TRJITT_SIM_API int trjitt_sim_engine_compile_gpu(TrjittSimEngine *eng, const TrjittSimTx *const *txs,
                                                 const TrjittSimQuotePatch *samples, uint32_t count) {
    trjitt_gpu_quote_req_t reqs[32];
    uint32_t n = 0U;
    if (!eng || !eng->gpu || !eng->gpu->q || !txs || !samples || count > 32U) return -1;
    SimGpu *g = eng->gpu;
    for (int again = 0; again < 2; again++) {
        /* A template that needs a fresh context invalidates the ones before it: go round once more. */
        trjitt_gpu_quote_t *q = g->q;
        n = 0U;
        for (uint32_t i = 0U; i < count && g->q; i++) {
            SimParsedTx *pt = &eng->job_parsed;
            if (!txs[i] || sim_parse_tx(eng->snap, txs[i], NULL, 0U, pt, &eng->job_parse_err) != 0) continue;
            const TrjittSimQuotePatch *p = &samples[i];
            const uint32_t ix = sim_gpu_varied_ix(eng, txs[i], pt, p, 1U);
            if (ix >= txs[i]->instructions_len ||
                (p->probe_src_acct != 0xFFU && p->probe_src_acct >= pt->n_accts) ||
                (p->probe_dst_acct != 0xFFU && p->probe_dst_acct >= pt->n_accts)) {
                continue;
            }
            SimGpuTemplate *t = sim_gpu_template(g, eng, txs[i], pt, ix, p);
            if (t && sim_gpu_request(t, txs[i], p, &reqs[n]) == 0) n++;
        }
        if (g->q == q) break;
    }
    if (n == 0U || !g->q) return -1;
    return g->api.compile(g->q, reqs, n, NULL) == TRJITT_GPU_OK ? 0 : -1;
}

/* Hand the job to helpers 1 .. use_threads - 1 */
static void sim_pool_start(TrjittSimEngine *eng, SimPoolJobKind kind, uint32_t use_threads) {
    pthread_mutex_lock(&eng->mu);
    __atomic_store_n(&eng->active_helpers, use_threads - 1U, __ATOMIC_RELEASE);
    __atomic_store_n(&eng->job_word,
                     SIM_JOB_WORD(SIM_JOB_GEN(eng->job_word) + 1ULL, use_threads, kind), __ATOMIC_RELEASE);
    if (eng->sleepers > 0U) pthread_cond_broadcast(&eng->cv_start);
    pthread_mutex_unlock(&eng->mu);
}

/* Wait for every helper of the job */
static void sim_pool_join(TrjittSimEngine *eng) {
    for (uint32_t spin = 0U; spin < SIM_POOL_SPIN_ITERS; spin++) {
        if (__atomic_load_n(&eng->active_helpers, __ATOMIC_ACQUIRE) == 0U) return;
        SIM_CPU_RELAX();
    }
    pthread_mutex_lock(&eng->mu);
    while (__atomic_load_n(&eng->active_helpers, __ATOMIC_ACQUIRE) != 0U) {
        pthread_cond_wait(&eng->cv_done, &eng->mu);
    }
    pthread_mutex_unlock(&eng->mu);
}

/* Run `eng->job_count` items of `kind`. A helper is only woken when its share of the batch is
 * worth more than the wake itself, judged from the per-item cost of earlier batches of this
 * kind; `max_threads` caps the fan-out. Returns the number of threads that took part. */
static uint32_t sim_dispatch_pool(TrjittSimEngine *eng, SimPoolJobKind kind, uint32_t max_threads,
                                  size_t items_per_step) {
    const uint64_t wake_worth_ns = 100000ULL;
    uint64_t item_ns = eng->item_ns_kind[kind] ? eng->item_ns_kind[kind] : 4000ULL;
    uint64_t batch_ns = item_ns * (uint64_t)eng->job_count;
    uint32_t use_threads = (uint32_t)(batch_ns / wake_worth_ns);
    if (use_threads > max_threads)      use_threads = max_threads;
    if (use_threads > eng->num_workers) use_threads = eng->num_workers;
    if (use_threads < 1U)               use_threads = 1U;

    /* Eight claims per thread keeps the tail balanced without bouncing the cursor line. */
    size_t chunk = eng->job_count / ((size_t)use_threads * 8U);
    if (chunk > 64U) chunk = 64U;
    chunk -= chunk % items_per_step;
    if (chunk < items_per_step) chunk = items_per_step;
    eng->job_chunk  = chunk;
    eng->job_cursor = 0U;

    if (use_threads == 1U) {
        sim_worker_exec_job(eng, 0U, kind);
    } else {
        sim_pool_start(eng, kind, use_threads);
        sim_worker_exec_job(eng, 0U, kind);
        sim_pool_join(eng);
    }

    uint64_t busy = 0ULL;
    for (uint32_t i = 0U; i < use_threads; i++) busy += eng->thr[i].busy_ns;
    uint64_t seen = busy / (uint64_t)eng->job_count;
    if (seen == 0ULL) seen = 1ULL;
    eng->item_ns_kind[kind] = eng->item_ns_kind[kind]
                                  ? (eng->item_ns_kind[kind] * 3ULL + seen) / 4ULL : seen;
    return use_threads;
}

TRJITT_SIM_API int trjitt_sim_batch_transactions(TrjittSimEngine *eng,
                                                 const TrjittSimTx *txs,
                                                 const TrjittSimOptions *opts,
                                                 size_t count,
                                                 TrjittSimResult *out_results,
                                                 TrjittSimBatchStats *out_stats) {
    if (out_stats) memset(out_stats, 0, sizeof(*out_stats));
    if (!eng || (count > 0U && (!txs || !out_results))) return -1;
    if (count == 0U) return 0;

    uint64_t t0 = sim_monotonic_ns();
    eng->job_count      = count;
    eng->job_txs        = txs;
    eng->job_opts       = opts;
    eng->job_tx_results = out_results;

    uint32_t use_t = sim_dispatch_pool(eng, SIM_JOB_TX_BATCH, eng->num_workers, 1U);
    uint64_t dt = sim_monotonic_ns() - t0;

    if (out_stats) {
        out_stats->selected_gear       = TRJITT_SIM_GEAR_2_MULTICORE_COW;
        out_stats->worker_threads_used = use_t;
        out_stats->simd_vector_width   = 1U;
        out_stats->elapsed_ns          = dt;
        for (uint32_t i = 0U; i < use_t; i++) {
            out_stats->total_units_consumed    += eng->thr[i].cu;
            out_stats->total_cow_lines_dirtied += eng->thr[i].cow_lines;
        }
    }
    return 0;
}

/* The calling thread feeds the GPU slices from the front of the batch while the helpers run Gear 2
 * from its back, until the two meet. A slice is the GPU's share of what is left, by the cost per quote
 * each side showed last time, in whole device batches while there are that many. Fills `left` with the
 * quotes the GPU handed back and returns how many; `*on_gpu` counts the ones it answered. */
static size_t sim_hybrid_quotes(TrjittSimEngine *eng, size_t count, size_t *left, uint64_t *on_gpu, uint64_t *units) {
    SimGpu *g = eng->gpu;
    const size_t lanes = g->opts.max_lanes ? g->opts.max_lanes : 16384U;
    size_t n_left = 0U, base = 0U, n;
    eng->job_chunk = 16U;
    __atomic_store_n(&eng->job_span, (uint64_t)count << 32, __ATOMIC_RELAXED);
    sim_pool_start(eng, SIM_JOB_QUOTE_HYBRID, eng->num_workers);
    for (;;) {
        const uint64_t span = __atomic_load_n(&eng->job_span, __ATOMIC_RELAXED);
        const uint64_t rest = (span >> 32) > (uint32_t)span ? (span >> 32) - (uint32_t)span : 0ULL;
        const uint64_t cpu_ns = eng->item_ns_kind[SIM_JOB_QUOTE_GEAR2] / (eng->num_workers - 1U);
        uint64_t want = lanes;
        if (eng->gpu_item_ns != 0ULL && cpu_ns != 0ULL) {
            want = rest * cpu_ns / (cpu_ns + eng->gpu_item_ns);
            if (want > lanes) want -= want % lanes;
            if (want < lanes / 8U) break; /* not worth a round trip: finish on the CPU */
        }
        if ((n = sim_span_take(eng, (size_t)want, 1, &base)) == 0U) break;
        const uint64_t t0 = sim_monotonic_ns();
        const size_t back = sim_gpu_quotes(g, eng, eng->job_base_tx, &eng->job_parsed, eng->job_patches + base, n,
                                           eng->job_quote_outs + base, units);
        for (size_t k = 0U; k < back; k++) left[n_left++] = base + (back < n ? g->pending[k] : k);
        *on_gpu += n - back;
        if (back > n / 4U) break; /* the GPU is no help with this one */
        const uint64_t ns = (sim_monotonic_ns() - t0) / n + 1ULL;
        eng->gpu_item_ns = eng->gpu_item_ns ? (eng->gpu_item_ns + ns) / 2ULL : ns;
    }
    sim_worker_exec_job(eng, 0U, SIM_JOB_QUOTE_HYBRID);
    sim_pool_join(eng);

    const uint64_t on_cpu = (uint64_t)count - *on_gpu - n_left;
    uint64_t busy = 0ULL;
    for (uint32_t i = 0U; i < eng->num_workers; i++) busy += eng->thr[i].busy_ns;
    if (on_cpu >= 64ULL) {
        const uint64_t seen = busy / on_cpu + 1ULL, was = eng->item_ns_kind[SIM_JOB_QUOTE_GEAR2];
        eng->item_ns_kind[SIM_JOB_QUOTE_GEAR2] = was ? (was * 3ULL + seen) / 4ULL : seen;
    }
    return n_left;
}

/* Gear 1 takes one sBPF instruction followed by ComputeBudget instructions only. */
static int sim_fits_gear1(const TrjittSimSnapshot *snap, const TrjittSimTx *tx, const SimParsedTx *pt) {
    if (tx->instructions_len == 0U) return 0;
    if (sim_snap_lookup_prog(snap, pt->keys[tx->instructions[0].program_id_index]) < 0) return 0;
    for (uint32_t i = 1U; i < tx->instructions_len; i++) {
        if (memcmp(pt->keys[tx->instructions[i].program_id_index], SIM_COMPUTE_BUDGET_ID, 32U) != 0) return 0;
    }
    return 1;
}

TRJITT_SIM_API int trjitt_sim_quote_batch(TrjittSimEngine *eng,
                                          const TrjittSimTx *base_tx,
                                          const TrjittSimQuotePatch *patches,
                                          size_t count,
                                          uint32_t gear_hint,
                                          TrjittSimQuoteOut *out_quotes,
                                          TrjittSimBatchStats *out_stats) {
    if (out_stats) memset(out_stats, 0, sizeof(*out_stats));
    if (!eng || !base_tx || (count > 0U && (!patches || !out_quotes))) return -1;
    if (count == 0U) return 0;

    /* No job is running here, so the job fields are this call's to write. */
    eng->job_parse_err = (TrjittSimErr){ 0U, 0U, 0U };
    int can_gear1 = sim_parse_tx(eng->snap, base_tx, NULL, 0U, &eng->job_parsed, &eng->job_parse_err) == 0 &&
                    sim_fits_gear1(eng->snap, base_tx, &eng->job_parsed);
    for (size_t i = 0U; i < count && can_gear1; i++) {
        if (patches[i].ix_index != 0U) can_gear1 = 0;
    }

    uint32_t gear = gear_hint;
    if (gear == TRJITT_SIM_GEAR_AUTO) {
        /* Gear 1 is chosen only where this engine has measured it cheaper per quote than the
         * native JIT (both gears record their per-item cost whenever they run). */
        uint64_t g1_ns = eng->item_ns_kind[SIM_JOB_QUOTE_GEAR1];
        uint64_t g2_ns = eng->item_ns_kind[SIM_JOB_QUOTE_GEAR2];
        if (eng->job_parse_err.kind == TRJITT_SIM_OK &&
            sim_gpu_wants(eng->gpu, eng, base_tx, &eng->job_parsed, patches, count)) {
            gear = TRJITT_SIM_GEAR_3_GPU;
        } else if (can_gear1 && g1_ns != 0ULL && g2_ns != 0ULL && g1_ns < g2_ns) {
            gear = TRJITT_SIM_GEAR_1_SIMD;
        } else {
            gear = TRJITT_SIM_GEAR_2_MULTICORE_COW;
        }
    } else if ((gear == TRJITT_SIM_GEAR_1_SIMD || gear == TRJITT_SIM_GEAR_1_LOCKSTEP) && !can_gear1) {
        gear = TRJITT_SIM_GEAR_2_MULTICORE_COW;
    }
    /* Gear 1 runs the native 8-lane image when the program has one (compiled here, once, on the
     * calling thread) and the lockstep interpreter otherwise or when asked for by name. */
    uint32_t gear1_native = 0U;
    if (gear == TRJITT_SIM_GEAR_1_SIMD) {
        int32_t pidx = sim_snap_lookup_prog(
            eng->snap, eng->job_parsed.keys[base_tx->instructions[0].program_id_index]);
        gear1_native = (pidx >= 0 && sim_prog_simd8(eng->snap->progs[pidx].p) != NULL) ? 1U : 0U;
    } else if (gear == TRJITT_SIM_GEAR_1_LOCKSTEP) {
        gear = TRJITT_SIM_GEAR_1_SIMD;
    }

    uint64_t t0 = sim_monotonic_ns();
    size_t   to_run    = count;
    uint64_t gpu_units = 0ULL;
    eng->job_index = NULL;
    if (gear == TRJITT_SIM_GEAR_HYBRID) {
        size_t *left = NULL;
        if (eng->job_parse_err.kind == TRJITT_SIM_OK && eng->gpu && eng->gpu->q && eng->num_workers > 1U &&
            count <= UINT32_MAX) {
            left = (size_t *)malloc(count * sizeof(*left));
        }
        gear = TRJITT_SIM_GEAR_2_MULTICORE_COW;
        if (left) {
            uint64_t on_gpu = 0ULL, units = 0ULL, cow = 0ULL;
            eng->job_count      = count;
            eng->job_base_tx    = base_tx;
            eng->job_patches    = patches;
            eng->job_quote_outs = out_quotes;
            const size_t n_left = sim_hybrid_quotes(eng, count, left, &on_gpu, &units);
            for (uint32_t i = 0U; i < eng->num_workers; i++) {
                units += eng->thr[i].cu;
                cow   += eng->thr[i].cow_lines;
            }
            uint32_t used = eng->num_workers;
            if (n_left != 0U) {
                eng->job_count = n_left;
                eng->job_index = left;
                const uint32_t t = sim_dispatch_pool(eng, SIM_JOB_QUOTE_GEAR2, eng->num_workers, 1U);
                for (uint32_t i = 0U; i < t; i++) {
                    units += eng->thr[i].cu;
                    cow   += eng->thr[i].cow_lines;
                }
                eng->job_index = NULL;
            }
            free(left);
            if (out_stats) {
                out_stats->selected_gear           = on_gpu ? TRJITT_SIM_GEAR_HYBRID : gear;
                out_stats->worker_threads_used     = used;
                out_stats->simd_vector_width       = 1U;
                out_stats->elapsed_ns              = sim_monotonic_ns() - t0;
                out_stats->gpu_quotes              = on_gpu;
                out_stats->total_units_consumed    = units;
                out_stats->total_cow_lines_dirtied = cow;
            }
            return 0;
        }
    }
    if (gear == TRJITT_SIM_GEAR_3_GPU) {
        /* What the GPU leaves, up to the whole batch, is Gear 2's. */
        if (eng->job_parse_err.kind == TRJITT_SIM_OK) {
            to_run = sim_gpu_quotes(eng->gpu, eng, base_tx, &eng->job_parsed, patches, count, out_quotes, &gpu_units);
        }
        if (to_run < count) eng->job_index = eng->gpu->pending;
        else gear = TRJITT_SIM_GEAR_2_MULTICORE_COW;
        if (to_run == 0U) {
            if (out_stats) {
                out_stats->selected_gear        = gear;
                out_stats->elapsed_ns           = sim_monotonic_ns() - t0;
                out_stats->total_units_consumed = gpu_units;
                out_stats->gpu_quotes           = count;
            }
            return 0;
        }
    }

    eng->job_count        = to_run;
    eng->job_gear1_native = gear1_native;
    eng->job_base_tx      = base_tx;
    eng->job_patches      = patches;
    eng->job_quote_outs   = out_quotes;

    uint32_t vec_w = (gear == TRJITT_SIM_GEAR_1_SIMD) ? trjitt_simd_best_width() : 1U;
    uint32_t use_t = sim_dispatch_pool(
        eng, (gear == TRJITT_SIM_GEAR_1_SIMD) ? SIM_JOB_QUOTE_GEAR1 : SIM_JOB_QUOTE_GEAR2,
        eng->num_workers, vec_w);
    uint64_t dt = sim_monotonic_ns() - t0;

    if (out_stats) {
        out_stats->selected_gear       = gear;
        out_stats->worker_threads_used = use_t;
        out_stats->simd_vector_width   = vec_w;
        out_stats->gear1_native        = gear1_native;
        out_stats->elapsed_ns          = dt;
        out_stats->gpu_quotes          = count - to_run;
        out_stats->total_units_consumed = gpu_units;
        for (uint32_t i = 0U; i < use_t; i++) {
            out_stats->total_units_consumed    += eng->thr[i].cu;
            out_stats->total_cow_lines_dirtied += eng->thr[i].cow_lines;
            out_stats->simd_broadcast_loads    += eng->thr[i].bcasts;
            out_stats->simd_lane_insns_retired += eng->thr[i].retired;
        }
    }
    return 0;
}
