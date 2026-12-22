/*
 * ffi/trjitt_simd8.c
 * Runtime of the native 8-lane AVX-512 lockstep sBPF backend.
 *
 * `Trjitt.Backend.X64Simd8Emit` (Lean) emits the machine code and the tables in an image; this
 * file loads the image, owns the per-thread state the code runs against (`TrjittSimd8Rt`), and
 * provides the three functions the code calls:
 *
 *   s8_fn_step  run `count` straight-line instructions for the current lanes with the scalar
 *               semantics (instructions the emitter leaves to the runtime, and accesses that
 *               miss the transposed arena);
 *   s8_fn_cu    finish lanes that lack the compute units for a whole block;
 *   s8_fn_term  execute a call, `exit`, syscall or other control instruction for the current
 *               lanes and record which block each lane continues in.
 *
 * Guest memory. Each lane's memory lives in the host's buffers (`TrjittNativeCtx`). The arena is
 * a cache of it in transposed layout: guest word `w` of a region is the 64-byte line
 * `arena + 64 * (aoff + w)`, one quadword per lane. A tile is 64 guest bytes (8 lines).
 * `meta[2 * tile]` is the set of lanes whose column of the tile is present; `meta[2 * tile + 1]`
 * the lanes whose column may be stored to directly (the backing bytes are plainly writable) and
 * may therefore be newer than the host buffer. Before the host gets control for a lane (syscall
 * or copy-on-write callback) that lane's newer columns are written back, and afterwards its
 * columns are dropped, since the host may have changed anything.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "trjitt_simd8.h"
#include "../include/trjitt_wx_internal.h"

#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__) && (defined(__linux__) || defined(__APPLE__))
#define S8_NATIVE 1
#include <pthread.h>
#include <sys/mman.h>
#else
#define S8_NATIVE 0
#endif

#define S8_API __attribute__((visibility("default")))

/* ------------------------------------------------------------------------------------------
 * Image layout (see `X64Simd8Emit.compile`)
 * ------------------------------------------------------------------------------------------ */

#define S8_IMAGE_MAGIC 0x3144384d49535254ULL
#define S8_HDR_LEN     88U
#define S8_NO_BLOCK    0xFFFFFFFFU

typedef struct S8Insn {
    uint8_t  kind;    /* TrjittSimdKind */
    uint8_t  subop;   /* AluOp / JmpCond / EndianKind / width */
    uint8_t  dst;
    uint8_t  src;
    int16_t  off;
    uint16_t flags;   /* bit 0: basic-block leader */
    int32_t  imm32;
    uint32_t aux;     /* branch or call target pc, or syscall hash */
    uint64_t imm64;   /* sign-extended immediate, or the LDDW constant */
} S8Insn;
_Static_assert(sizeof(S8Insn) == 24, "S8Insn is 24 bytes");

/* Call-frame record `d` is six lines (384 bytes) at `frames + 384 * d`: `r6..r9`, `r10` and the
 * return pc, one quadword per lane. Emitted code pushes and pops whole records. */
#define S8_FRAME_BYTES 384U

struct TrjittSimd8Rt;
typedef void (*s8_entry_t)(struct TrjittSimd8Rt *, uint32_t start_block);

struct TrjittSimd8Program {
    void           *map;          /* RX mapping: code, then the constant pool */
    size_t          map_len;
    s8_entry_t      entry;
    const uint64_t *pool;
    uint64_t       *blk_addr;     /* [nb + 1] address of each block's split head */
    uint32_t       *pc_blk;       /* [num_slots] block starting at pc, or S8_NO_BLOCK */
    uint64_t       *pc_uni;       /* [num_slots] address of the unified head of that block, or 0 */
    S8Insn         *desc;         /* [num_slots] */
    uint32_t        nb;
    uint32_t        num_slots;
    uint32_t        entry_pc;
    uint32_t        ver;
    uint32_t        max_call_depth;
    uint64_t        text_vaddr;
    uint64_t        frame_bump;
    uint64_t        code_len;
    uint8_t        *rodata;
    uint64_t        rodata_len;
    uint64_t        rodata_vaddr;
    TrjittSimdProgram memcfg;     /* version and stack-gap configuration for guest access */
};

/* ------------------------------------------------------------------------------------------
 * Runtime structure. The first part is read by the emitted code (`X64Simd8Emit.Rt`).
 * ------------------------------------------------------------------------------------------ */

#define S8_GUARD 65536ULL          /* guest bytes of always-absent tiles around each region */
#define S8_MAX_SPAN (1ULL << 28)   /* largest region the arena caches (256 MiB) */

typedef struct TrjittSimd8Rt {
    uint64_t reg[12][8];           /* 0x000: r0..r10, cu; lane-major spill area */
    uint64_t tmp[4][8];            /* 0x300 */
    uint8_t  shuf_be16[64];        /* 0x400 */
    uint8_t  shuf_be32[64];        /* 0x440 */
    uint8_t  shuf_be64[64];        /* 0x480 */
    uint8_t *pend;                 /* 0x4C0: lanes waiting at each block */
    uint8_t *sum;                  /* 0x4C8: bit per block: pend[block] may be non-zero */
    uint8_t *arena;                /* 0x4D0 */
    uint8_t *meta;                 /* 0x4D8 */
    const uint64_t *pool;          /* 0x4E0 */
    const uint64_t *blk_tab;       /* 0x4E8 */
    void    *fn_step;              /* 0x4F0 */
    void    *fn_term;              /* 0x4F8 */
    void    *fn_cu;                /* 0x500 */
    uint64_t live;                 /* 0x508: lanes still running */
    uint64_t cur;                  /* 0x510: lanes of the current block (split mode) */
    uint64_t n_sum_words;          /* 0x518 */
    uint64_t span[3];              /* 0x520: stack, heap, input: guest bytes covered by tiles */
    uint64_t aoff[3];              /* 0x538: arena guest-byte offset of each region */
    uint64_t c_m32;                /* 0x550 */
    uint64_t c_63;                 /* 0x558 */
    uint64_t c_m8;                 /* 0x560 */
    uint64_t c_m16;                /* 0x568 */
    uint64_t arg_mask;             /* 0x570: lanes short of compute units, for s8_fn_cu */
    void    *fn_fill;              /* 0x578 */
    int64_t  udepth;               /* 0x580: call depth shared by all running lanes, or -1 */
    uint64_t max_depth;            /* 0x588 */
    uint64_t *frames;              /* 0x590: [frames_cap] records of S8_FRAME_BYTES */
    const uint64_t *pc_uni;        /* 0x598 */
    uint64_t n_dispatch;           /* 0x5A0: dispatcher entries (split-mode block transitions) */

    /* Not read by emitted code. */
    const TrjittSimd8Program *prog;
    TrjittNativeCtx *ctx[8];
    trjitt_host_syscall_cb_t host_cb[8];
    uint32_t  depth[8];            /* per-lane call depth, authoritative while udepth < 0 */
    uint32_t  frames_cap;
    uint64_t  arena_cap;           /* guest bytes the arena, meta and listed arrays cover */
    uint8_t  *listed;              /* tile is in `touched` */
    uint32_t *touched;
    uint32_t  n_touched;
    uint32_t  touched_cap;
    uint64_t  pend_cap;            /* blocks the pend / sum arrays cover */
    uint64_t  halted;              /* lanes halted since their columns were last written back */
    int       busy;
    struct TrjittSimd8Rt *outer;   /* enclosing execution on this thread */
    TrjittSimd8Stats stats;
} __attribute__((aligned(64))) TrjittSimd8Rt;

_Static_assert(offsetof(TrjittSimd8Rt, tmp) == 0x300, "Rt.tmp");
_Static_assert(offsetof(TrjittSimd8Rt, shuf_be16) == 0x400, "Rt.shufBe16");
_Static_assert(offsetof(TrjittSimd8Rt, shuf_be32) == 0x440, "Rt.shufBe32");
_Static_assert(offsetof(TrjittSimd8Rt, shuf_be64) == 0x480, "Rt.shufBe64");
_Static_assert(offsetof(TrjittSimd8Rt, pend) == 0x4C0, "Rt.pend");
_Static_assert(offsetof(TrjittSimd8Rt, sum) == 0x4C8, "Rt.sum");
_Static_assert(offsetof(TrjittSimd8Rt, arena) == 0x4D0, "Rt.arena");
_Static_assert(offsetof(TrjittSimd8Rt, meta) == 0x4D8, "Rt.tileMeta");
_Static_assert(offsetof(TrjittSimd8Rt, pool) == 0x4E0, "Rt.pool");
_Static_assert(offsetof(TrjittSimd8Rt, blk_tab) == 0x4E8, "Rt.blkTab");
_Static_assert(offsetof(TrjittSimd8Rt, fn_step) == 0x4F0, "Rt.fnStep");
_Static_assert(offsetof(TrjittSimd8Rt, fn_term) == 0x4F8, "Rt.fnTerm");
_Static_assert(offsetof(TrjittSimd8Rt, fn_cu) == 0x500, "Rt.fnCu");
_Static_assert(offsetof(TrjittSimd8Rt, live) == 0x508, "Rt.live");
_Static_assert(offsetof(TrjittSimd8Rt, cur) == 0x510, "Rt.cur");
_Static_assert(offsetof(TrjittSimd8Rt, n_sum_words) == 0x518, "Rt.nSumW");
_Static_assert(offsetof(TrjittSimd8Rt, span) == 0x520, "Rt.span");
_Static_assert(offsetof(TrjittSimd8Rt, aoff) == 0x538, "Rt.aoff");
_Static_assert(offsetof(TrjittSimd8Rt, c_m32) == 0x550, "Rt.cM32");
_Static_assert(offsetof(TrjittSimd8Rt, c_63) == 0x558, "Rt.c63");
_Static_assert(offsetof(TrjittSimd8Rt, c_m8) == 0x560, "Rt.cM8");
_Static_assert(offsetof(TrjittSimd8Rt, c_m16) == 0x568, "Rt.cM16");
_Static_assert(offsetof(TrjittSimd8Rt, arg_mask) == 0x570, "Rt.argMask");
_Static_assert(offsetof(TrjittSimd8Rt, fn_fill) == 0x578, "Rt.fnFill");
_Static_assert(offsetof(TrjittSimd8Rt, udepth) == 0x580, "Rt.uDepth");
_Static_assert(offsetof(TrjittSimd8Rt, max_depth) == 0x588, "Rt.maxDepth");
_Static_assert(offsetof(TrjittSimd8Rt, frames) == 0x590, "Rt.frames");
_Static_assert(offsetof(TrjittSimd8Rt, pc_uni) == 0x598, "Rt.pcUTab");
_Static_assert(offsetof(TrjittSimd8Rt, n_dispatch) == 0x5A0, "Rt.nDispatch");

#if S8_NATIVE

#define S8_STACK_START 0x200000000ULL
#define S8_HEAP_START  0x300000000ULL
#define S8_INPUT_START 0x400000000ULL

static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

/* ------------------------------------------------------------------------------------------
 * Host capability
 * ------------------------------------------------------------------------------------------ */

S8_API int trjitt_host_simd8_available(void) {
    static int cached = -1;
    int c = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (c < 0) {
        __builtin_cpu_init();
        c = __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq") &&
            __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vl") &&
            __builtin_cpu_supports("bmi");
        __atomic_store_n(&cached, c, __ATOMIC_RELAXED);
    }
    return c;
}

/* ------------------------------------------------------------------------------------------
 * Image loading
 * ------------------------------------------------------------------------------------------ */

int64_t trjitti_simd8_load_image(const uint8_t *image, size_t image_len,
                                 const uint8_t *rodata, uint64_t rodata_len,
                                 uint64_t rodata_vaddr, TrjittSimd8Program **out) {
    if (out) *out = NULL;
    if (!image || !out || image_len < S8_HDR_LEN || rd64(image) != S8_IMAGE_MAGIC) return -1;
    const uint8_t *h = image + 8;
    uint32_t code_off = rd32(h + 0), code_len = rd32(h + 4), pool_off = rd32(h + 8);
    uint32_t pool_n = rd32(h + 12), nb = rd32(h + 16), blk_off = rd32(h + 20);
    uint32_t pcblk_off = rd32(h + 24), desc_off = rd32(h + 28), num_slots = rd32(h + 32);
    uint32_t blku_off = rd32(h + 56);
    uint64_t end = (uint64_t)blku_off + 4ULL * (nb + 1ULL);
    if (code_off != S8_HDR_LEN || code_len == 0 || pool_off < code_off + code_len ||
        blk_off != pool_off + 8ULL * pool_n || pcblk_off != blk_off + 4ULL * (nb + 1ULL) ||
        desc_off != pcblk_off + 4ULL * num_slots || blku_off != desc_off + 24ULL * num_slots ||
        end != image_len || num_slots == 0) {
        return -1;
    }

    TrjittSimd8Program *p = (TrjittSimd8Program *)calloc(1, sizeof(*p));
    if (!p) return -10;
    p->nb = nb;
    p->num_slots = num_slots;
    p->entry_pc = rd32(h + 36);
    p->ver = rd32(h + 40);
    p->max_call_depth = rd32(h + 44);
    p->text_vaddr = rd64(h + 64);
    p->frame_bump = rd64(h + 72);
    p->code_len = code_len;
    p->memcfg.sbpf_ver = p->ver;
    p->memcfg.stack_frame_size = rd32(h + 48);
    p->memcfg.enable_stack_frame_gaps = rd32(h + 52);
    p->memcfg.max_call_depth = p->max_call_depth;
    p->memcfg.text_vaddr = p->text_vaddr;
    p->memcfg.num_slots = num_slots;

    /* Code and pool share one RX mapping; the pool keeps its image-relative alignment. */
    size_t blob_len = (size_t)(blk_off - code_off);
    uint64_t bad = 0;
    if (trjitt_wx_map_code(image + code_off, blob_len, &p->map, &p->map_len, &bad) != TRJITT_WX_OK) {
        free(p);
        return -10;
    }
    p->entry = (s8_entry_t)p->map;
    p->pool = (const uint64_t *)((uint8_t *)p->map + (pool_off - code_off));

    p->blk_addr = (uint64_t *)malloc(sizeof(uint64_t) * (nb + 1ULL));
    p->pc_blk = (uint32_t *)malloc(sizeof(uint32_t) * (size_t)num_slots);
    p->pc_uni = (uint64_t *)calloc((size_t)num_slots, sizeof(uint64_t));
    p->desc = (S8Insn *)malloc(sizeof(S8Insn) * (size_t)num_slots);
    if (rodata && rodata_len) p->rodata = (uint8_t *)malloc((size_t)rodata_len);
    if (!p->blk_addr || !p->pc_blk || !p->pc_uni || !p->desc || (rodata && rodata_len && !p->rodata)) {
        trjitt_host_free_simd8(p);
        return -10;
    }
    for (uint32_t b = 0; b <= nb; b++) {
        uint32_t off = rd32(image + blk_off + 4ULL * b);
        if (off >= code_len) { trjitt_host_free_simd8(p); return -1; }
        p->blk_addr[b] = (uint64_t)(uintptr_t)p->map + off;
    }
    memcpy(p->pc_blk, image + pcblk_off, 4ULL * num_slots);
    memcpy(p->desc, image + desc_off, 24ULL * num_slots);
    for (uint32_t pc = 0; pc < num_slots; pc++) {
        uint32_t b = p->pc_blk[pc];
        if (b == S8_NO_BLOCK) continue;
        uint32_t off = b < nb ? rd32(image + blku_off + 4ULL * b) : code_len;
        if (off >= code_len) { trjitt_host_free_simd8(p); return -1; }
        p->pc_uni[pc] = (uint64_t)(uintptr_t)p->map + off;
    }
    if (p->rodata) {
        memcpy(p->rodata, rodata, (size_t)rodata_len);
        p->rodata_len = rodata_len;
        p->rodata_vaddr = rodata_vaddr;
    }
    *out = p;
    return 0;
}

S8_API void trjitt_host_free_simd8(TrjittSimd8Program *p) {
    if (!p) return;
    if (p->map) trjitt_wx_unmap(p->map, p->map_len);
    free(p->blk_addr);
    free(p->pc_blk);
    free(p->pc_uni);
    free(p->desc);
    free(p->rodata);
    free(p);
}

S8_API uint64_t trjitt_host_simd8_code_len(const TrjittSimd8Program *p) { return p ? p->code_len : 0; }
S8_API uint32_t trjitt_host_simd8_version(const TrjittSimd8Program *p) { return p ? p->ver : 0; }
S8_API uint64_t trjitt_host_simd8_entry_pc(const TrjittSimd8Program *p) { return p ? p->entry_pc : 0; }
S8_API const uint8_t *trjitt_host_simd8_rodata(const TrjittSimd8Program *p, uint64_t *len, uint64_t *vaddr) {
    if (len) *len = p ? p->rodata_len : 0;
    if (vaddr) *vaddr = p ? p->rodata_vaddr : 0;
    return p ? p->rodata : NULL;
}

/* ------------------------------------------------------------------------------------------
 * Arena
 * ------------------------------------------------------------------------------------------ */

static inline uint8_t *s8_meta(TrjittSimd8Rt *rt, uint64_t tile) { return rt->meta + 2 * tile; }

/* Arena byte holding guest byte `a` (an arena guest offset) of lane `L`. */
static inline uint8_t *s8_abyte(TrjittSimd8Rt *rt, uint64_t a, unsigned L) {
    return rt->arena + ((a >> 3) << 6) + 8 * L + (a & 7);
}

static inline int s8_region(uint64_t va) {
    uint64_t hi = va >> 32;
    return (hi >= 2 && hi <= 4) ? (int)hi - 2 : -1;
}

static const TrjittExtRegion *s8_find_ext(const TrjittNativeCtx *c, uint64_t va, uint64_t len) {
    if (c->ext_regions_count == 0 || !c->ext_regions_ptr ||
        (uintptr_t)c->ext_regions_ptr == UINTPTR_MAX) {
        return NULL;
    }
    const TrjittExtRegion *tbl = c->ext_regions_ptr;
    uint64_t n = c->ext_regions_count, lo = 0, hi = n;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        if (tbl[mid].vm_addr <= va) lo = mid + 1; else hi = mid;
    }
    if (lo > 0) {
        const TrjittExtRegion *r = &tbl[lo - 1];
        uint64_t off = va - r->vm_addr;
        if (off <= r->len && len <= r->len - off) return r;
    }
    for (uint64_t i = 0; i < n; i++) {   /* tables that are not sorted */
        const TrjittExtRegion *r = &tbl[i];
        if (va >= r->vm_addr && va - r->vm_addr <= r->len && len <= r->len - (va - r->vm_addr)) return r;
    }
    return NULL;
}

/* Host address of the 8 guest bytes at region offset `ro` of lane context `c`, or NULL when they
 * are not all mapped (for `write`: not all plainly writable). Follows the region priority of
 * `trjitti_guest_load` / `trjitti_guest_store` for stack, heap and input addresses. */
static uint8_t *s8_word_host(const TrjittSimd8Program *p, const TrjittNativeCtx *c, int r,
                             uint64_t ro, int write) {
    if (r == 0) {
        uint64_t phys = ro;
        uint64_t fsz = p->memcfg.stack_frame_size;
        if (p->memcfg.enable_stack_frame_gaps && fsz != 0) {
            uint64_t fidx = ro / fsz, in_f = ro % fsz;
            if ((fidx & 1) != 0 || in_f + 8 > fsz) return NULL;
            phys = (fidx >> 1) * fsz + in_f;
        }
        if (write) return (c->stack_wptr && phys + 8 <= c->stack_wlen) ? c->stack_wptr + phys : NULL;
        return (c->stack_ptr && phys + 8 <= c->stack_len) ? c->stack_ptr + phys : NULL;
    }
    if (r == 1) {
        if (write) return (c->heap_wptr && ro + 8 <= c->heap_wlen && ro + 8 <= c->heap_len) ? c->heap_wptr + ro : NULL;
        return (c->heap_ptr && ro + 8 <= c->heap_len) ? c->heap_ptr + ro : NULL;
    }
    if (c->input_ptr && ro + 8 <= c->input_len) {
        if (write) return (c->input_wptr && ro + 8 <= c->input_wlen) ? c->input_wptr + ro : NULL;
        return c->input_ptr + ro;
    }
    const TrjittExtRegion *e = s8_find_ext(c, S8_INPUT_START + ro, 8);
    if (!e || !e->host_ptr) return NULL;
    if (write && (e->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) != TRJITT_EXT_REGION_WRITABLE) {
        return NULL;
    }
    return e->host_ptr + (S8_INPUT_START + ro - e->vm_addr);
}

/* Region and region offset of the tile at arena guest offset `a` (64-aligned). */
static int s8_tile_region(const TrjittSimd8Rt *rt, uint64_t a, uint64_t *ro) {
    for (int r = 2; r >= 0; r--) {
        if (a >= rt->aoff[r]) {
            if (a - rt->aoff[r] >= rt->span[r]) return -1;
            *ro = a - rt->aoff[r];
            return r;
        }
    }
    return -1;
}

static void s8_touch(TrjittSimd8Rt *rt, uint64_t tile) {
    if (rt->listed[tile]) return;
    if (rt->n_touched == rt->touched_cap) {
        uint32_t cap = rt->touched_cap ? rt->touched_cap * 2 : 256;
        uint32_t *t = (uint32_t *)realloc(rt->touched, sizeof(uint32_t) * cap);
        if (!t) return;   /* the tile stays unlisted: it is never marked, so it stays absent */
        rt->touched = t;
        rt->touched_cap = cap;
    }
    rt->listed[tile] = 1;
    rt->touched[rt->n_touched++] = (uint32_t)tile;
}

/* Make lane `L`'s column of the tile at region `r`, offset `ro` (64-aligned) present, and
 * storable when `want_store` and its bytes are plainly writable. */
static void s8_fill_tile(TrjittSimd8Rt *rt, int r, uint64_t ro, unsigned L, int want_store) {
    if (ro >= rt->span[r]) return;
    uint64_t a = rt->aoff[r] + ro, tile = a >> 6;
    uint8_t *m = s8_meta(rt, tile), bit = (uint8_t)(1U << L);
    const TrjittNativeCtx *c = rt->ctx[L];
    if (!(m[0] & bit)) {
        const uint8_t *src[8];
        for (int w = 0; w < 8; w++) {
            src[w] = s8_word_host(rt->prog, c, r, ro + 8ULL * w, 0);
            if (!src[w]) return;
        }
        s8_touch(rt, tile);
        if (!rt->listed[tile]) return;
        uint8_t *line = rt->arena + (a << 3) + 8 * L;
        for (int w = 0; w < 8; w++) memcpy(line + 64 * w, src[w], 8);
        m[0] |= bit;
        rt->stats.tile_fills++;
    }
    if (want_store && !(m[1] & bit)) {
        for (int w = 0; w < 8; w++) {
            if (!s8_word_host(rt->prog, c, r, ro + 8ULL * w, 1)) return;
        }
        m[1] |= bit;
    }
}

/* Write lane `L`'s storable columns back to the host buffers. */
static void s8_flush_lane(TrjittSimd8Rt *rt, unsigned L) {
    uint8_t bit = (uint8_t)(1U << L);
    const TrjittNativeCtx *c = rt->ctx[L];
    for (uint32_t i = 0; i < rt->n_touched; i++) {
        uint64_t tile = rt->touched[i];
        uint8_t *m = s8_meta(rt, tile);
        if (!(m[1] & bit)) continue;
        uint64_t a = tile << 6, ro = 0;
        int r = s8_tile_region(rt, a, &ro);
        const uint8_t *line = rt->arena + (a << 3) + 8 * L;
        for (int w = 0; r >= 0 && w < 8; w++) {
            uint8_t *dst = s8_word_host(rt->prog, c, r, ro + 8ULL * w, 1);
            if (dst) memcpy(dst, line + 64 * w, 8);
        }
        m[1] &= (uint8_t)~bit;
    }
}

/* Forget lane `L`'s columns (after `s8_flush_lane`). */
static void s8_invalidate_lane(TrjittSimd8Rt *rt, unsigned L) {
    uint8_t keep = (uint8_t)~(1U << L);
    for (uint32_t i = 0; i < rt->n_touched; i++) {
        uint8_t *m = s8_meta(rt, rt->touched[i]);
        m[0] &= keep;
        m[1] &= keep;
    }
}

/* Write back and forget the columns of the lanes that halted since the last call. A halted
 * lane's buffers are not looked at again before the batch returns, so one pass over the touched
 * tiles at the end of each runtime entry serves every lane that halted in it. */
static void s8_sync_halted(TrjittSimd8Rt *rt) {
    uint8_t hm = (uint8_t)rt->halted;
    if (!hm) return;
    rt->halted = 0;
    for (uint32_t i = 0; i < rt->n_touched; i++) {
        uint64_t tile = rt->touched[i];
        uint8_t *m = s8_meta(rt, tile);
        uint8_t dirty = m[1] & hm;
        if (dirty) {
            uint64_t a = tile << 6, ro = 0;
            int r = s8_tile_region(rt, a, &ro);
            for (uint8_t d = dirty; r >= 0 && d; d &= (uint8_t)(d - 1)) {
                unsigned L = (unsigned)__builtin_ctz(d);
                const uint8_t *line = rt->arena + (a << 3) + 8 * L;
                for (int w = 0; w < 8; w++) {
                    uint8_t *dst = s8_word_host(rt->prog, rt->ctx[L], r, ro + 8ULL * w, 1);
                    if (dst) memcpy(dst, line + 64 * w, 8);
                }
            }
        }
        m[0] &= (uint8_t)~hm;
        m[1] &= (uint8_t)~hm;
    }
}

static void s8_reset_tiles(TrjittSimd8Rt *rt) {
    for (uint32_t i = 0; i < rt->n_touched; i++) {
        uint64_t tile = rt->touched[i];
        uint8_t *m = s8_meta(rt, tile);
        m[0] = 0;
        m[1] = 0;
        rt->listed[tile] = 0;
    }
    rt->n_touched = 0;
}

/* ------------------------------------------------------------------------------------------
 * Host callbacks: the host sees current memory and may change any of it.
 * ------------------------------------------------------------------------------------------ */

static __thread TrjittSimd8Rt *s8_tls_rt;

static int64_t s8_host_cb(TrjittNativeCtx *ctx) {
    TrjittSimd8Rt *rt = s8_tls_rt;
    for (; rt; rt = rt->outer) {
        for (unsigned L = 0; L < 8; L++) {
            if (rt->ctx[L] != ctx) continue;
            s8_flush_lane(rt, L);
            trjitt_host_syscall_cb_t cb = rt->host_cb[L];
            ctx->syscall_trampoline = cb;
            int64_t rc = cb(ctx);
            if (ctx->syscall_trampoline != cb) rt->host_cb[L] = ctx->syscall_trampoline;
            ctx->syscall_trampoline = rt->host_cb[L] ? s8_host_cb : NULL;
            /* Dropping the lane's columns costs a refill only for tiles used again. Recopying
             * every present tile here instead measured 1.7x slower on Token-2022 transfers. */
            s8_invalidate_lane(rt, L);
            rt->stats.host_callbacks++;
            return rc;
        }
    }
    return -1;
}

/* ------------------------------------------------------------------------------------------
 * Scalar semantics (`Trjitt.Sbpf.stepInsn`)
 * ------------------------------------------------------------------------------------------ */

static void s8_halt(TrjittSimd8Rt *rt, unsigned L, uint32_t code, uint64_t pc, int64_t cu,
                    uint32_t fault_kind, uint64_t fault_vaddr, uint32_t fault_len) {
    TrjittNativeCtx *c = rt->ctx[L];
    rt->halted |= 1ULL << L;
    for (int r = 0; r < 11; r++) c->regs[r] = rt->reg[r][L];
    c->cu = cu;
    c->exit_code = code;
    c->halt_pc = pc;
    c->fault_kind = fault_kind;
    c->fault_vaddr = fault_vaddr;
    c->fault_len = fault_len;
    rt->live &= ~(1ULL << L);
    rt->cur &= ~(1ULL << L);
}

/* Arena range of `[va, va + w)`, or 0 when it is outside the cached spans. */
static inline int s8_arange(const TrjittSimd8Rt *rt, uint64_t va, unsigned w, int *r, uint64_t *ro) {
    *r = s8_region(va);
    if (*r < 0) return 0;
    *ro = va & 0xFFFFFFFFULL;
    return *ro + w <= rt->span[*r];
}

/* Before lane `L`'s host buffer is used for `[a, a + w)`: if a tile of the range is newer in
 * the arena, write the lane's newer columns back. */
static inline void s8_sync(TrjittSimd8Rt *rt, unsigned L, uint64_t a, unsigned w) {
    if ((s8_meta(rt, a >> 6)[1] | s8_meta(rt, (a + w - 1) >> 6)[1]) & (1U << L)) s8_flush_lane(rt, L);
}

static int s8_load(TrjittSimd8Rt *rt, unsigned L, uint64_t va, unsigned w, uint64_t *val, uint8_t *fk) {
    int r;
    uint64_t ro;
    uint8_t bit = (uint8_t)(1U << L);
    if (s8_arange(rt, va, w, &r, &ro)) {
        uint64_t a = rt->aoff[r] + ro;
        if ((s8_meta(rt, a >> 6)[0] & bit) && (s8_meta(rt, (a + w - 1) >> 6)[0] & bit)) {
            uint64_t v = 0;
            for (unsigned b = 0; b < w; b++) v |= (uint64_t)*s8_abyte(rt, a + b, L) << (8 * b);
            *val = v;
            return 1;
        }
        s8_sync(rt, L, a, w);
    }
    if (!trjitti_guest_load(&rt->prog->memcfg, rt->ctx[L], va, (uint8_t)w, val, fk)) return 0;
    if (r >= 0) {
        s8_fill_tile(rt, r, ro & ~63ULL, L, 0);
        if (((ro + w - 1) & ~63ULL) != (ro & ~63ULL)) s8_fill_tile(rt, r, (ro + w - 1) & ~63ULL, L, 0);
    }
    return 1;
}

static int s8_store(TrjittSimd8Rt *rt, unsigned L, uint64_t va, unsigned w, uint64_t val,
                    int64_t *cu, uint8_t *fk) {
    int r;
    uint64_t ro;
    uint8_t bit = (uint8_t)(1U << L);
    int cached = s8_arange(rt, va, w, &r, &ro);
    uint64_t a = cached ? rt->aoff[r] + ro : 0;
    if (cached && (s8_meta(rt, a >> 6)[1] & bit) && (s8_meta(rt, (a + w - 1) >> 6)[1] & bit)) {
        for (unsigned b = 0; b < w; b++) *s8_abyte(rt, a + b, L) = (uint8_t)(val >> (8 * b));
        return 1;
    }
    /* The store goes to the host buffer (after any newer columns of the range are written
     * back) and is mirrored into present columns. A copy-on-write callback inside the store
     * flushes and drops the lane's columns first (`s8_host_cb`), after which nothing of this
     * lane is cached. */
    if (cached) s8_sync(rt, L, a, w);
    uint64_t lregs[11];
    for (int i = 0; i < 11; i++) lregs[i] = rt->reg[i][L];
    if (!trjitti_guest_store(&rt->prog->memcfg, rt->ctx[L], lregs, cu, va, (uint8_t)w, val, fk)) return 0;
    if (cached) {
        for (unsigned b = 0; b < w; b++) {
            if (s8_meta(rt, (a + b) >> 6)[0] & bit) *s8_abyte(rt, a + b, L) = (uint8_t)(val >> (8 * b));
        }
        s8_fill_tile(rt, r, ro & ~63ULL, L, 1);
        if (((ro + w - 1) & ~63ULL) != (ro & ~63ULL)) s8_fill_tile(rt, r, (ro + w - 1) & ~63ULL, L, 1);
    }
    return 1;
}

static inline uint64_t s8_sext32(uint32_t x) { return (uint64_t)(int64_t)(int32_t)x; }

static inline uint64_t s8_bswap32(uint64_t x) { return (uint64_t)__builtin_bswap32((uint32_t)x); }

/* `evalAlu64`. Returns 0 on a division fault. */
static int s8_alu64(uint32_t ver, unsigned op, int is_imm, uint64_t a, uint64_t b, uint64_t *out) {
    const int v2 = (ver == 2);
    switch (op) {
        case SIMD_ALU_ADD: *out = a + b; return 1;
        case SIMD_ALU_SUB: *out = (is_imm && v2) ? b - a : a - b; return 1;
        case SIMD_ALU_MUL: *out = a * b; return 1;
        case SIMD_ALU_DIV:
        case SIMD_ALU_MOD: {
            uint64_t d = (is_imm && v2) ? (b & 0xFFFFFFFFULL) : b;
            if (d == 0) return 0;
            *out = (op == SIMD_ALU_DIV) ? a / d : a % d;
            return 1;
        }
        case SIMD_ALU_SDIV:
        case SIMD_ALU_SMOD:
            if (b == 0 || (a == 0x8000000000000000ULL && b == UINT64_MAX)) return 0;
            *out = (op == SIMD_ALU_SDIV) ? (uint64_t)((int64_t)a / (int64_t)b)
                                         : (uint64_t)((int64_t)a % (int64_t)b);
            return 1;
        case SIMD_ALU_OR:  *out = a | b; return 1;
        case SIMD_ALU_AND: *out = a & b; return 1;
        case SIMD_ALU_LSH: *out = a << (b & 63); return 1;
        case SIMD_ALU_RSH: *out = a >> (b & 63); return 1;
        case SIMD_ALU_NEG: *out = 0 - a; return 1;
        case SIMD_ALU_XOR: *out = a ^ b; return 1;
        case SIMD_ALU_MOV: *out = b; return 1;
        case SIMD_ALU_ARSH: *out = (uint64_t)((int64_t)a >> (b & 63)); return 1;
        case SIMD_ALU_UHMUL: {
            uint64_t d = is_imm ? (b & 0xFFFFFFFFULL) : b;
            *out = (uint64_t)(((unsigned __int128)a * d) >> 64);
            return 1;
        }
        case SIMD_ALU_SHMUL:
            *out = (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64);
            return 1;
        case SIMD_ALU_HOR64: *out = a | ((b & 0xFFFFFFFFULL) << 32); return 1;
        default: return 0;
    }
}

/* `evalAlu32`. Returns 0 on a division fault (and for the 64-bit-only operations). */
static int s8_alu32(uint32_t ver, unsigned op, int is_imm, uint64_t a, uint64_t b, uint64_t *out) {
    const int v2 = (ver == 2);
    uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b;
#define S8_EXT(r) (v2 ? (uint64_t)(uint32_t)(r) : s8_sext32((uint32_t)(r)))
    switch (op) {
        case SIMD_ALU_ADD: *out = S8_EXT(a32 + b32); return 1;
        case SIMD_ALU_SUB: *out = S8_EXT((is_imm && v2) ? b32 - a32 : a32 - b32); return 1;
        case SIMD_ALU_MUL: *out = v2 ? (uint64_t)(uint32_t)(a32 * b32) : S8_EXT(a32 * b32); return 1;
        case SIMD_ALU_DIV: if (b32 == 0) return 0; *out = a32 / b32; return 1;
        case SIMD_ALU_MOD: if (b32 == 0) return 0; *out = a32 % b32; return 1;
        case SIMD_ALU_SDIV:
        case SIMD_ALU_SMOD:
            if (b32 == 0 || (a32 == 0x80000000U && b32 == 0xFFFFFFFFU)) return 0;
            *out = (op == SIMD_ALU_SDIV) ? (uint64_t)(uint32_t)((int32_t)a32 / (int32_t)b32)
                                         : (uint64_t)(uint32_t)((int32_t)a32 % (int32_t)b32);
            return 1;
        case SIMD_ALU_OR:  *out = a32 | b32; return 1;
        case SIMD_ALU_AND: *out = a32 & b32; return 1;
        case SIMD_ALU_LSH: *out = (uint32_t)(a32 << (b32 & 31)); return 1;
        case SIMD_ALU_RSH: *out = a32 >> (b32 & 31); return 1;
        case SIMD_ALU_NEG: *out = (uint32_t)(0U - a32); return 1;
        case SIMD_ALU_XOR: *out = a32 ^ b32; return 1;
        case SIMD_ALU_MOV: *out = (!is_imm && v2) ? s8_sext32(b32) : (uint64_t)b32; return 1;
        case SIMD_ALU_ARSH: *out = (uint64_t)(uint32_t)((int32_t)a32 >> (b & 31)); return 1;
        default: return 0;
    }
#undef S8_EXT
}

static int s8_cond(int is64, unsigned c, uint64_t a, uint64_t b) {
    if (is64) {
        switch (c) {
            case SIMD_COND_EQ: return a == b;
            case SIMD_COND_GT: return a > b;
            case SIMD_COND_GE: return a >= b;
            case SIMD_COND_SET: return (a & b) != 0;
            case SIMD_COND_NE: return a != b;
            case SIMD_COND_SGT: return (int64_t)a > (int64_t)b;
            case SIMD_COND_SGE: return (int64_t)a >= (int64_t)b;
            case SIMD_COND_LT: return a < b;
            case SIMD_COND_LE: return a <= b;
            case SIMD_COND_SLT: return (int64_t)a < (int64_t)b;
            default: return (int64_t)a <= (int64_t)b;
        }
    }
    uint32_t x = (uint32_t)a, y = (uint32_t)b;
    switch (c) {
        case SIMD_COND_EQ: return x == y;
        case SIMD_COND_GT: return x > y;
        case SIMD_COND_GE: return x >= y;
        case SIMD_COND_SET: return (x & y) != 0;
        case SIMD_COND_NE: return x != y;
        case SIMD_COND_SGT: return (int32_t)x > (int32_t)y;
        case SIMD_COND_SGE: return (int32_t)x >= (int32_t)y;
        case SIMD_COND_LT: return x < y;
        case SIMD_COND_LE: return x <= y;
        case SIMD_COND_SLT: return (int32_t)x < (int32_t)y;
        default: return (int32_t)x <= (int32_t)y;
    }
}

static inline int s8_is_body(unsigned kind) { return kind >= SIMD_OP_ALU64_IMM && kind <= SIMD_OP_ST_IMM; }

/* Execute the straight-line instruction at `pc` for lane `L`. `*cu` is the lane's meter with
 * this instruction already charged. Returns 1 when the lane halted. */
static int s8_body_insn(TrjittSimd8Rt *rt, unsigned L, uint64_t pc, const S8Insn *ins, int64_t *cu) {
    const uint32_t ver = rt->prog->ver;
    uint64_t (*R)[8] = rt->reg;
    switch (ins->kind) {
        case SIMD_OP_ALU64_IMM:
        case SIMD_OP_ALU64_REG:
        case SIMD_OP_ALU32_IMM:
        case SIMD_OP_ALU32_REG: {
            int is_imm = (ins->kind == SIMD_OP_ALU64_IMM || ins->kind == SIMD_OP_ALU32_IMM);
            int is64 = (ins->kind == SIMD_OP_ALU64_IMM || ins->kind == SIMD_OP_ALU64_REG);
            uint64_t a = R[ins->dst][L], b = is_imm ? ins->imm64 : R[ins->src][L], v = 0;
            int ok = is64 ? s8_alu64(ver, ins->subop, is_imm, a, b, &v)
                          : s8_alu32(ver, ins->subop, is_imm, a, b, &v);
            if (!ok) {
                int sgn = (ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD);
                int ovf = sgn && (is64 ? (a == 0x8000000000000000ULL && b == UINT64_MAX)
                                       : ((uint32_t)a == 0x80000000U && (uint32_t)b == 0xFFFFFFFFU));
                s8_halt(rt, L, TRJITT_HOST_EXIT_DIV_ZERO, pc, *cu,
                        ovf ? TRJITT_FAULT_DIV_OVERFLOW : TRJITT_FAULT_DIV_BY_ZERO, 0, 0);
                return 1;
            }
            R[ins->dst][L] = v;
            return 0;
        }
        case SIMD_OP_ENDIAN: {
            uint64_t x = R[ins->dst][L];
            switch (ins->subop) {
                case SIMD_END_LE16: x &= 0xFFFFULL; break;
                case SIMD_END_LE32: x &= 0xFFFFFFFFULL; break;
                case SIMD_END_LE64: break;
                case SIMD_END_BE16: x = ((x & 0xFF) << 8) | ((x & 0xFF00) >> 8); break;
                case SIMD_END_BE32: x = s8_bswap32(x); break;
                default: x = __builtin_bswap64(x); break;
            }
            R[ins->dst][L] = x;
            return 0;
        }
        case SIMD_OP_LDDW:
            R[ins->dst][L] = ins->imm64;
            return 0;
        case SIMD_OP_LDX: {
            uint64_t va = R[ins->src][L] + (uint64_t)(int64_t)ins->off, v = 0;
            uint8_t fk = TRJITT_FAULT_LOAD_AV;
            if (!s8_load(rt, L, va, ins->subop, &v, &fk)) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_ACCESS_VIOL, pc, *cu, fk, va, ins->subop);
                return 1;
            }
            R[ins->dst][L] = v;
            return 0;
        }
        default: {   /* STX, ST_IMM */
            uint64_t va = R[ins->dst][L] + (uint64_t)(int64_t)ins->off;
            uint64_t v = (ins->kind == SIMD_OP_ST_IMM) ? ins->imm64 : R[ins->src][L];
            uint8_t fk = TRJITT_FAULT_STORE_AV;
            if (!s8_store(rt, L, va, ins->subop, v, cu, &fk)) {
                uint32_t host_code = rt->ctx[L]->exit_code;
                s8_halt(rt, L, host_code ? host_code : TRJITT_HOST_EXIT_ACCESS_VIOL, pc, *cu, fk,
                        va, ins->subop);
                return 1;
            }
            return 0;
        }
    }
}

/* Quadword `k` (0..3: r6..r9, 4: r10, 5: return pc) of lane `L` in frame record `d`. */
static inline uint64_t *s8_frame(TrjittSimd8Rt *rt, uint32_t d, unsigned k, unsigned L) {
    return &rt->frames[(size_t)d * (S8_FRAME_BYTES / 8) + 8 * k + L];
}

/* Emitted code tracks one call depth while all running lanes share it (`udepth >= 0`). The
 * runtime works on per-lane depths: `s8_depth_split` before it changes any, `s8_depth_join`
 * after. */
static void s8_depth_split(TrjittSimd8Rt *rt) {
    if (rt->udepth < 0) return;
    for (unsigned L = 0; L < 8; L++) rt->depth[L] = (uint32_t)rt->udepth;
    rt->udepth = -1;
}

static void s8_depth_join(TrjittSimd8Rt *rt) {
    if (rt->udepth >= 0) return;
    uint64_t m = rt->live;
    if (!m) { rt->udepth = 0; return; }
    uint32_t d = rt->depth[__builtin_ctzll(m)];
    for (m &= m - 1; m; m &= m - 1) {
        if (rt->depth[__builtin_ctzll(m)] != d) return;
    }
    rt->udepth = d;
}

static int s8_push_frame(TrjittSimd8Rt *rt, unsigned L, uint64_t pc, int64_t cu) {
    if (rt->depth[L] + 1U >= rt->prog->max_call_depth || rt->depth[L] >= rt->frames_cap) {
        s8_halt(rt, L, TRJITT_HOST_EXIT_CALL_DEPTH, pc, cu, 0, 0, 0);
        return 0;
    }
    uint32_t d = rt->depth[L]++;
    for (unsigned k = 0; k < 5; k++) *s8_frame(rt, d, k, L) = rt->reg[6 + k][L];
    *s8_frame(rt, d, 5, L) = pc + 1;
    rt->reg[10][L] += rt->prog->frame_bump;
    return 1;
}

/* Execute the control instruction at `pc` for lane `L` (already charged; `*cu` is the meter).
 * Returns 1 when the lane halted, else stores the next pc. */
static int s8_ctrl_insn(TrjittSimd8Rt *rt, unsigned L, uint64_t pc, const S8Insn *ins, int64_t *cu,
                        uint64_t *next) {
    const TrjittSimd8Program *p = rt->prog;
    uint64_t (*R)[8] = rt->reg;
    switch (ins->kind) {
        case SIMD_OP_JA:
            *next = ins->aux;
            return 0;
        case SIMD_OP_JCC64_IMM:
        case SIMD_OP_JCC64_REG:
        case SIMD_OP_JCC32_IMM:
        case SIMD_OP_JCC32_REG: {
            int is_imm = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC32_IMM);
            int is64 = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG);
            uint64_t b = is_imm ? ins->imm64 : R[ins->src][L];
            *next = s8_cond(is64, ins->subop, R[ins->dst][L], b) ? ins->aux : pc + 1;
            return 0;
        }
        case SIMD_OP_CALL_IMM: {
            uint64_t tgt = ins->aux;
            if (tgt >= p->num_slots || p->desc[tgt].kind == SIMD_OP_LDDW_HI) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_INVALID_CALL, pc, *cu, TRJITT_FAULT_UNSUPPORTED_INSN, 0, 0);
                return 1;
            }
            if (!s8_push_frame(rt, L, pc, *cu)) return 1;
            *next = tgt;
            return 0;
        }
        case SIMD_OP_CALL_REG: {
            if (rt->depth[L] + 1U >= p->max_call_depth || rt->depth[L] >= rt->frames_cap) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_CALL_DEPTH, pc, *cu, 0, 0, 0);
                return 1;
            }
            uint64_t va = R[ins->src][L];
            if (va < p->text_vaddr || (va - p->text_vaddr) / 8 >= p->num_slots) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_INVALID_CALL, pc, *cu, 0, 0, 0);
                return 1;
            }
            (void)s8_push_frame(rt, L, pc, *cu);
            *next = (va - p->text_vaddr) / 8;
            return 0;
        }
        case SIMD_OP_CALL_SYS: {
            TrjittNativeCtx *c = rt->ctx[L];
            if (!c->syscall_trampoline) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_SYSCALL_ABORT, pc, *cu, 0, 0, 0);
                return 1;
            }
            for (int r = 0; r < 11; r++) c->regs[r] = R[r][L];
            c->cu = *cu;
            c->syscall_id = ins->aux;
            c->exit_code = 0;
            c->fault_vaddr = 0;
            c->fault_len = 0;
            c->fault_kind = 0;
            (void)c->syscall_trampoline(c);
            if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) c->fault_kind = 0;
            for (int r = 0; r < 11; r++) R[r][L] = c->regs[r];
            *cu = c->cu;
            rt->stats.syscalls++;
            if (c->exit_code != 0) {
                /* The host's exit code, registers, meter and fault fields stand. */
                c->halt_pc = pc;
                rt->live &= ~(1ULL << L);
                rt->cur &= ~(1ULL << L);
                return 1;
            }
            *next = pc + 1;
            return 0;
        }
        case SIMD_OP_EXIT: {
            if (rt->depth[L] == 0) {
                s8_halt(rt, L, TRJITT_HOST_EXIT_OK, pc, *cu, 0, 0, 0);
                return 1;
            }
            uint32_t d = --rt->depth[L];
            for (unsigned k = 0; k < 5; k++) R[6 + k][L] = *s8_frame(rt, d, k, L);
            *next = *s8_frame(rt, d, 5, L);
            return 0;
        }
        default:   /* LDDW second slot, or an instruction the verifier did not classify */
            s8_halt(rt, L, TRJITT_HOST_EXIT_INVALID_CALL, pc, *cu, TRJITT_FAULT_UNSUPPORTED_INSN, 0, 0);
            return 1;
    }
}

static inline int s8_is_block_start(const TrjittSimd8Program *p, uint64_t pc) {
    return pc >= p->num_slots || p->pc_blk[pc] != S8_NO_BLOCK;
}

/* Run lane `L` from `pc`, charging and checking each instruction, until it halts or arrives at
 * the start of a block after at least one instruction. Returns 1 with the pc, 0 if halted. */
static int s8_run_scalar(TrjittSimd8Rt *rt, unsigned L, uint64_t pc, uint64_t *out_pc) {
    const TrjittSimd8Program *p = rt->prog;
    for (;;) {
        int64_t cu = (int64_t)rt->reg[11][L];
        if (cu <= 0) { s8_halt(rt, L, TRJITT_HOST_EXIT_OOC, pc, cu, 0, 0, 0); return 0; }
        cu -= 1;
        if (pc >= p->num_slots) { s8_halt(rt, L, TRJITT_HOST_EXIT_OVERRUN, pc, cu, 0, 0, 0); return 0; }
        const S8Insn *ins = &p->desc[pc];
        rt->stats.scalar_insns++;
        if (s8_is_body(ins->kind)) {
            if (s8_body_insn(rt, L, pc, ins, &cu)) return 0;
            pc += (ins->kind == SIMD_OP_LDDW) ? 2 : 1;
        } else {
            uint64_t next = 0;
            if (s8_ctrl_insn(rt, L, pc, ins, &cu, &next)) return 0;
            pc = next;
        }
        rt->reg[11][L] = (uint64_t)cu;
        if (s8_is_block_start(p, pc)) { *out_pc = pc; return 1; }
    }
}

/* Record that lane `L` continues at `pc`. */
static void s8_route(TrjittSimd8Rt *rt, unsigned L, uint64_t pc, uint32_t *min_blk) {
    const TrjittSimd8Program *p = rt->prog;
    if (!s8_is_block_start(p, pc) && !s8_run_scalar(rt, L, pc, &pc)) return;
    uint32_t b = pc >= p->num_slots ? p->nb : p->pc_blk[pc];
    rt->pend[b] |= (uint8_t)(1U << L);
    rt->sum[b >> 3] |= (uint8_t)(1U << (b & 7));
    if (b < *min_blk) *min_blk = b;
}

/* ------------------------------------------------------------------------------------------
 * Entry points called by emitted code
 * ------------------------------------------------------------------------------------------ */

/* Run `count` straight-line instructions from `pc` for the current lanes. The block's compute
 * units are already charged; `cu_fix` is the number of the block's instructions after `pc`. */
static uint64_t s8_fn_step(TrjittSimd8Rt *rt, uint32_t pc0, uint32_t cu_fix, uint32_t uni, uint32_t count) {
    const TrjittSimd8Program *p = rt->prog;
    uint64_t mask = uni ? rt->live : (rt->cur & rt->live);
    rt->stats.runtime_steps++;
    for (uint64_t m = mask; m; m &= m - 1) {
        unsigned L = (unsigned)__builtin_ctzll(m);
        uint64_t pc = pc0;
        int64_t fix = (int64_t)cu_fix;
        for (uint32_t j = 0; j < count; j++, fix--) {
            const S8Insn *ins = &p->desc[pc];
            int64_t cu = (int64_t)rt->reg[11][L] + fix;
            rt->stats.scalar_insns++;
            if (s8_body_insn(rt, L, pc, ins, &cu)) break;
            rt->reg[11][L] = (uint64_t)(cu - fix);
            pc += (ins->kind == SIMD_OP_LDDW) ? 2 : 1;
        }
    }
    rt->cur &= rt->live;
    s8_sync_halted(rt);
    return 0;
}

/* Finish the lanes of `arg_mask`, which cannot pay for the block starting at `pc`. */
static uint64_t s8_fn_cu(TrjittSimd8Rt *rt, uint32_t pc, uint32_t unused, uint32_t uni) {
    (void)unused; (void)uni;
    uint32_t min_blk = UINT32_MAX;
    s8_depth_split(rt);
    for (uint64_t m = rt->arg_mask & rt->live; m; m &= m - 1) {
        unsigned L = (unsigned)__builtin_ctzll(m);
        uint64_t at = pc;
        rt->cur &= ~(1ULL << L);
        if (s8_run_scalar(rt, L, pc, &at)) s8_route(rt, L, at, &min_blk);
    }
    rt->cur &= rt->live;
    s8_depth_join(rt);
    s8_sync_halted(rt);
    return 0;
}

/* Execute the control instruction at `pc` (already charged) for the current lanes and return
 * the block from which the dispatcher scans. `pc == num_slots` is running off the end. */
static uint64_t s8_fn_term(TrjittSimd8Rt *rt, uint32_t pc, uint32_t unused, uint32_t uni) {
    (void)unused;
    const TrjittSimd8Program *p = rt->prog;
    uint64_t mask = uni ? rt->live : (rt->cur & rt->live);
    uint32_t min_blk = UINT32_MAX;
    rt->stats.runtime_terms++;
    s8_depth_split(rt);
    for (uint64_t m = mask; m; m &= m - 1) {
        unsigned L = (unsigned)__builtin_ctzll(m);
        uint64_t next = 0;
        if (pc >= p->num_slots) {
            if (s8_run_scalar(rt, L, pc, &next)) s8_route(rt, L, next, &min_blk);
            continue;
        }
        int64_t cu = (int64_t)rt->reg[11][L];
        rt->stats.scalar_insns++;
        if (s8_ctrl_insn(rt, L, pc, &p->desc[pc], &cu, &next)) continue;
        rt->reg[11][L] = (uint64_t)cu;
        s8_route(rt, L, next, &min_blk);
    }
    rt->cur = 0;
    s8_depth_join(rt);
    s8_sync_halted(rt);
    if (min_blk == UINT32_MAX) return 0;
    if (uni) return min_blk;
    uint32_t here = pc >= p->num_slots ? p->nb : 0;
    if (pc < p->num_slots) {
        /* block containing `pc`: the nearest block start at or before it */
        uint32_t q = pc;
        while (q > 0 && p->pc_blk[q] == S8_NO_BLOCK) q--;
        here = p->pc_blk[q] == S8_NO_BLOCK ? 0 : p->pc_blk[q];
    }
    return min_blk < here + 1 ? min_blk : here + 1;
}

/* Make the tile at arena offset `a` present (and storable when `want_store`) for the lanes of
 * `mask`, when their bytes come from the flat stack, heap or input buffer. Returns 1 when every
 * lane of `mask` now has the needed bit, so the access can be retried; 0 sends the access to
 * `s8_fn_step`. Emitted code calls this without saving vector or opmask registers, so it must
 * not use any and must not call out. */
__attribute__((target("general-regs-only"), noinline))
static uint64_t s8_fn_fill(TrjittSimd8Rt *rt, uint64_t a, uint32_t want_store, uint32_t mask) {
    int r;
    a &= ~63ULL;
    if (a >= rt->aoff[2]) r = 2;
    else if (a >= rt->aoff[1]) r = 1;
    else if (a >= rt->aoff[0]) r = 0;
    else return 0;
    uint64_t ro = a - rt->aoff[r];
    if (ro + 64 > rt->span[r]) return 0;
    if (r == 0 && rt->prog->memcfg.enable_stack_frame_gaps) return 0;
    uint64_t tile = a >> 6;
    uint8_t *m = rt->meta + 2 * tile;
    if (!rt->listed[tile]) {
        if (rt->n_touched == rt->touched_cap) return 0;
        rt->listed[tile] = 1;
        rt->touched[rt->n_touched++] = (uint32_t)tile;
    }
    uint64_t *line = (uint64_t *)(void *)(rt->arena + (a << 3));
    for (uint32_t mm = mask & (uint32_t)rt->live; mm; mm &= mm - 1) {
        unsigned L = (unsigned)__builtin_ctz(mm);
        uint8_t bit = (uint8_t)(1U << L);
        const TrjittNativeCtx *c = rt->ctx[L];
        const uint8_t *src, *wp;
        uint64_t len, wlen;
        if (r == 0) { src = c->stack_ptr; len = c->stack_len; wp = c->stack_wptr; wlen = c->stack_wlen; }
        else if (r == 1) { src = c->heap_ptr; len = c->heap_len; wp = c->heap_wptr; wlen = c->heap_wlen; }
        else { src = c->input_ptr; len = c->input_len; wp = c->input_wptr; wlen = c->input_wlen; }
        if (!src || ro + 64 > len) return 0;
        if (!(m[0] & bit)) {
            for (unsigned w = 0; w < 8; w++) {
                uint64_t v;
                __builtin_memcpy(&v, src + ro + 8 * w, 8);
                line[8 * w + L] = v;
            }
            m[0] |= bit;
            rt->stats.tile_fills++;
        }
        if (want_store) {
            if (!wp || ro + 64 > wlen) return 0;
            m[1] |= bit;
        }
    }
    return 1;
}

/* ------------------------------------------------------------------------------------------
 * Per-thread state
 * ------------------------------------------------------------------------------------------ */

static void s8_rt_free(TrjittSimd8Rt *rt) {
    if (!rt) return;
    if (rt->arena) munmap(rt->arena, (size_t)(rt->arena_cap * 8));
    free(rt->meta);
    free(rt->listed);
    free(rt->touched);
    free(rt->pend);
    free(rt->sum);
    free(rt->frames);
    free(rt);
}

static pthread_key_t s8_key;
static pthread_once_t s8_key_once = PTHREAD_ONCE_INIT;
static void s8_key_dtor(void *v) { s8_rt_free((TrjittSimd8Rt *)v); }
static void s8_key_init(void) { (void)pthread_key_create(&s8_key, s8_key_dtor); }

static TrjittSimd8Rt *s8_rt_new(void) {
    TrjittSimd8Rt *rt = NULL;
    if (posix_memalign((void **)&rt, 64, sizeof(*rt)) != 0) return NULL;
    memset(rt, 0, sizeof(*rt));
    for (int i = 0; i < 64; i++) {
        int q = i & 7, base = i & ~7;
        rt->shuf_be64[i] = (uint8_t)(base + 7 - q);
        rt->shuf_be32[i] = q < 4 ? (uint8_t)(base + 3 - q) : 0x80;
        rt->shuf_be16[i] = q < 2 ? (uint8_t)(base + 1 - q) : 0x80;
    }
    /* vpshufb indexes within each 128-bit lane */
    for (int i = 0; i < 64; i++) {
        if (rt->shuf_be64[i] != 0x80) rt->shuf_be64[i] &= 15;
        if (rt->shuf_be32[i] != 0x80) rt->shuf_be32[i] &= 15;
        if (rt->shuf_be16[i] != 0x80) rt->shuf_be16[i] &= 15;
    }
    rt->c_m32 = 0xFFFFFFFFULL;
    rt->c_63 = 63;
    rt->c_m8 = 0xFF;
    rt->c_m16 = 0xFFFF;
    rt->fn_step = (void *)s8_fn_step;
    rt->fn_term = (void *)s8_fn_term;
    rt->fn_cu = (void *)s8_fn_cu;
    rt->fn_fill = (void *)s8_fn_fill;
    return rt;
}

/* Size the arena, tile metadata, pending tables and call frames for this execution. */
static int s8_rt_prepare(TrjittSimd8Rt *rt, const TrjittSimd8Program *p, const uint64_t span[3]) {
    uint64_t total = S8_GUARD;
    for (int r = 0; r < 3; r++) {
        rt->span[r] = span[r];
        rt->aoff[r] = total;
        total += span[r] + S8_GUARD;
    }
    if (total > rt->arena_cap) {
        uint64_t cap = (total + (1ULL << 20) - 1) & ~((1ULL << 20) - 1);
        if (rt->arena) munmap(rt->arena, (size_t)(rt->arena_cap * 8));
        free(rt->meta);
        free(rt->listed);
        rt->n_touched = 0;
        rt->arena_cap = 0;
        rt->meta = NULL;
        rt->listed = NULL;
        rt->arena = (uint8_t *)mmap(NULL, (size_t)(cap * 8), PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (rt->arena == MAP_FAILED) { rt->arena = NULL; return 0; }
        rt->meta = (uint8_t *)calloc((size_t)(cap >> 6), 2);
        rt->listed = (uint8_t *)calloc((size_t)(cap >> 6), 1);
        if (!rt->meta || !rt->listed) return 0;
        rt->arena_cap = cap;
    }
    uint64_t nblk = (uint64_t)p->nb + 1;
    uint64_t words = (nblk + 63) / 64;
    if (nblk > rt->pend_cap) {
        free(rt->pend);
        free(rt->sum);
        rt->pend = (uint8_t *)calloc((size_t)(words * 64), 1);
        rt->sum = (uint8_t *)calloc((size_t)words, 8);
        rt->pend_cap = (rt->pend && rt->sum) ? words * 64 : 0;
        if (!rt->pend_cap) return 0;
    } else {
        memset(rt->sum, 0, (size_t)(((rt->pend_cap + 63) / 64) * 8));
    }
    rt->n_sum_words = words;
    uint32_t depth = p->max_call_depth ? p->max_call_depth : 1;
    if (depth > rt->frames_cap) {
        free(rt->frames);
        rt->frames = NULL;
        rt->frames_cap = 0;
        if (posix_memalign((void **)&rt->frames, 64, (size_t)S8_FRAME_BYTES * depth) != 0) return 0;
        rt->frames_cap = depth;
    }
    if (!rt->touched) {
        rt->touched = (uint32_t *)malloc(sizeof(uint32_t) * 1024);
        if (!rt->touched) return 0;
        rt->touched_cap = 1024;
    }
    rt->prog = p;
    rt->pool = p->pool;
    rt->blk_tab = p->blk_addr;
    rt->pc_uni = p->pc_uni;
    rt->max_depth = p->max_call_depth;
    rt->udepth = 0;
    return 1;
}

static inline uint64_t s8_round64(uint64_t x) { return (x + 63) & ~63ULL; }

static int64_t s8_exec_chunk(const TrjittSimd8Program *p, TrjittNativeCtx *const *lanes, unsigned n,
                             TrjittSimd8Stats *stats) {
    (void)pthread_once(&s8_key_once, s8_key_init);
    TrjittSimd8Rt *tls = (TrjittSimd8Rt *)pthread_getspecific(s8_key);
    if (!tls) {
        tls = s8_rt_new();
        if (!tls) return -10;
        (void)pthread_setspecific(s8_key, tls);
    }
    /* A host callback may start another batch on this thread; it gets its own state. */
    TrjittSimd8Rt *rt = tls->busy ? s8_rt_new() : tls;
    if (!rt) return -10;

    uint64_t span[3] = {0, 0, 0};
    for (unsigned i = 0; i < n; i++) {
        const TrjittNativeCtx *c = lanes[i];
        uint64_t st = p->memcfg.enable_stack_frame_gaps ? 2 * c->stack_len : c->stack_len;
        uint64_t in = c->input_ptr ? c->input_len : 0;
        if (c->ext_regions_count && c->ext_regions_ptr && (uintptr_t)c->ext_regions_ptr != UINTPTR_MAX) {
            for (uint64_t e = 0; e < c->ext_regions_count; e++) {
                const TrjittExtRegion *x = &c->ext_regions_ptr[e];
                if (x->vm_addr >= S8_INPUT_START && x->vm_addr + x->len - S8_INPUT_START > in) {
                    in = x->vm_addr + x->len - S8_INPUT_START;
                }
            }
        }
        if (st > span[0]) span[0] = st;
        if (c->heap_len > span[1]) span[1] = c->heap_len;
        if (in > span[2]) span[2] = in;
    }
    for (int r = 0; r < 3; r++) span[r] = span[r] > S8_MAX_SPAN ? 0 : s8_round64(span[r]);
    if (!s8_rt_prepare(rt, p, span)) {
        if (rt != tls) s8_rt_free(rt);
        return -10;
    }

    uint8_t *saved_ro_ptr[8];
    uint64_t saved_ro_len[8], saved_ro_va[8];
    uint8_t bound_ro[8];
    if (n < 8) memset(rt->reg, 0, sizeof(rt->reg));
    memset(&rt->stats, 0, sizeof(rt->stats));
    rt->n_dispatch = 0;
    rt->halted = 0;
    for (unsigned i = 0; i < 8; i++) {
        rt->ctx[i] = NULL;
        rt->host_cb[i] = NULL;
        rt->depth[i] = 0;
    }
    for (unsigned i = 0; i < n; i++) {
        TrjittNativeCtx *c = lanes[i];
        bound_ro[i] = 0;
        if (c->rodata_ptr == NULL && p->rodata != NULL) {
            saved_ro_ptr[i] = c->rodata_ptr; saved_ro_len[i] = c->rodata_len; saved_ro_va[i] = c->rodata_vaddr;
            c->rodata_ptr = p->rodata; c->rodata_len = p->rodata_len; c->rodata_vaddr = p->rodata_vaddr;
            bound_ro[i] = 1;
        }
        c->exit_code = 0;
        c->fault_vaddr = 0;
        c->fault_len = 0;
        c->fault_kind = TRJITT_FAULT_NONE;
        c->halt_pc = p->entry_pc;
        for (int r = 0; r < 11; r++) rt->reg[r][i] = c->regs[r];
        rt->reg[11][i] = (uint64_t)c->cu;
        rt->ctx[i] = c;
        rt->host_cb[i] = c->syscall_trampoline;
        if (c->syscall_trampoline) c->syscall_trampoline = s8_host_cb;
    }
    rt->live = (1ULL << n) - 1;
    rt->cur = 0;
    rt->busy = 1;
    rt->outer = s8_tls_rt;
    s8_tls_rt = rt;

    uint32_t min_blk = UINT32_MAX;
    s8_depth_split(rt);
    for (unsigned i = 0; i < n; i++) s8_route(rt, i, p->entry_pc, &min_blk);
    s8_depth_join(rt);
    s8_sync_halted(rt);
    if (rt->live) p->entry(rt, min_blk == UINT32_MAX ? 0 : min_blk);

    int64_t rc = 0;
    if (rt->live) {
        /* Emitted code returned with lanes still running: finish them from their pending
         * blocks with the scalar step, and report it. */
        rt->stats.stranded_lanes += (uint64_t)__builtin_popcountll(rt->live);
        s8_depth_split(rt);
        for (uint32_t b = 0; b <= p->nb && rt->live; b++) {
            uint64_t m = rt->pend[b] & rt->live;
            rt->pend[b] = 0;
            for (; m; m &= m - 1) {
                unsigned L = (unsigned)__builtin_ctzll(m);
                uint64_t pc = p->num_slots;
                for (uint32_t q = 0; q < p->num_slots; q++) if (p->pc_blk[q] == b) { pc = q; break; }
                uint64_t at = pc;
                while ((rt->live >> L) & 1) {
                    if (!s8_run_scalar(rt, L, at, &at)) break;
                }
            }
        }
        for (uint64_t m = rt->live; m; m &= m - 1) {
            unsigned L = (unsigned)__builtin_ctzll(m);
            s8_halt(rt, L, TRJITT_HOST_EXIT_INVALID_CALL, rt->ctx[L]->halt_pc, (int64_t)rt->reg[11][L],
                    TRJITT_FAULT_UNSUPPORTED_INSN, 0, 0);
            rc = -12;
        }
        s8_sync_halted(rt);
        memset(rt->pend, 0, (size_t)p->nb + 1);
    }

    s8_tls_rt = rt->outer;
    rt->busy = 0;
    s8_reset_tiles(rt);
    for (unsigned i = 0; i < n; i++) {
        TrjittNativeCtx *c = lanes[i];
        c->syscall_trampoline = rt->host_cb[i];
        if (bound_ro[i]) {
            c->rodata_ptr = saved_ro_ptr[i]; c->rodata_len = saved_ro_len[i]; c->rodata_vaddr = saved_ro_va[i];
        }
    }
    if (stats) {
        stats->runtime_steps += rt->stats.runtime_steps;
        stats->runtime_terms += rt->stats.runtime_terms;
        stats->scalar_insns += rt->stats.scalar_insns;
        stats->tile_fills += rt->stats.tile_fills;
        stats->host_callbacks += rt->stats.host_callbacks;
        stats->syscalls += rt->stats.syscalls;
        stats->stranded_lanes += rt->stats.stranded_lanes;
        stats->dispatches += rt->n_dispatch;
    }
    if (rt != tls) s8_rt_free(rt);
    return rc;
}

S8_API int64_t trjitt_host_exec_simd8(const TrjittSimd8Program *prog, TrjittNativeCtx *const *lanes,
                                      size_t lane_count, TrjittSimd8Stats *out_stats) {
    if (out_stats) memset(out_stats, 0, sizeof(*out_stats));
    if (!prog || !prog->entry) return -1;
    if (lane_count == 0) return 0;
    if (!lanes) return -1;
    for (size_t i = 0; i < lane_count; i++) {
        if (!lanes[i]) return -1;
        for (size_t j = 0; j < i; j++) if (lanes[j] == lanes[i]) return -1;
    }
    if (!trjitt_host_simd8_available()) return -1;
    int64_t rc = 0;
    for (size_t base = 0; base < lane_count; base += 8) {
        unsigned n = lane_count - base >= 8 ? 8U : (unsigned)(lane_count - base);
        int64_t r = s8_exec_chunk(prog, lanes + base, n, out_stats);
        if (r != 0) rc = r;
    }
    return rc;
}

#else /* !S8_NATIVE */

S8_API int trjitt_host_simd8_available(void) { return 0; }

int64_t trjitti_simd8_load_image(const uint8_t *image, size_t image_len, const uint8_t *rodata,
                                 uint64_t rodata_len, uint64_t rodata_vaddr, TrjittSimd8Program **out) {
    (void)image; (void)image_len; (void)rodata; (void)rodata_len; (void)rodata_vaddr;
    if (out) *out = NULL;
    return -1;
}

S8_API void trjitt_host_free_simd8(TrjittSimd8Program *p) { (void)p; }
S8_API uint64_t trjitt_host_simd8_code_len(const TrjittSimd8Program *p) { (void)p; return 0; }
S8_API uint32_t trjitt_host_simd8_version(const TrjittSimd8Program *p) { (void)p; return 0; }
S8_API uint64_t trjitt_host_simd8_entry_pc(const TrjittSimd8Program *p) { (void)p; return 0; }
S8_API const uint8_t *trjitt_host_simd8_rodata(const TrjittSimd8Program *p, uint64_t *len, uint64_t *vaddr) {
    (void)p;
    if (len) *len = 0;
    if (vaddr) *vaddr = 0;
    return NULL;
}
S8_API int64_t trjitt_host_exec_simd8(const TrjittSimd8Program *prog, TrjittNativeCtx *const *lanes,
                                      size_t lane_count, TrjittSimd8Stats *out_stats) {
    (void)prog; (void)lanes; (void)lane_count;
    if (out_stats) memset(out_stats, 0, sizeof(*out_stats));
    return -1;
}

#endif /* S8_NATIVE */
