/*
 * ffi/trjitt_simd_batch.c
 * Production 8-Lane AVX-512 (`__m512i` ZMM) + 4-Lane AVX2 (`__m256i` YMM) +
 * 4-Lane Portable Lockstep sBPF v0..v3 Vector Batch Executor.
 *
 * Implements the mechanized lane-projection semantics of `Trjitt/SimdBatch.lean`
 * and `Trjitt/SbpfSem.lean` across all sBPF v0..v3 opcodes, ELF64 relocations,
 * divergent control flow (`subgroupMin(pc)` reconvergence), internal call stacks,
 * 1-load-serves-N-lanes `.rodata`/pool broadcasts, `64 B` Sparse-CoW traps, and
 * per-lane host syscall / CPI callbacks.
 */
#include "trjitt_simd_batch.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#include <immintrin.h>
#endif

#if defined(_WIN32)
#define TRJITT_SIMD_API __declspec(dllexport)
#else
#define TRJITT_SIMD_API __attribute__((visibility("default")))
#endif

/* Canonical guest virtual region bases */
#define SIMD_MM_STACK_START  0x200000000ULL
#define SIMD_MM_HEAP_START   0x300000000ULL
#define SIMD_MM_INPUT_START  0x400000000ULL

/* ============================================================================
 * 1. Dependency-Free x86-64 CPUID + XGETBV Hardware Capability Detection
 * ============================================================================ */

#if defined(__x86_64__) || defined(_M_X64)
static inline uint64_t simd_xgetbv(uint32_t idx) {
    uint32_t eax = 0, edx = 0;
    __asm__ volatile(".byte 0x0f, 0x01, 0xd0" : "=a"(eax), "=d"(edx) : "c"(idx));
    return ((uint64_t)edx << 32) | eax;
}

static uint32_t simd_detect_x86_caps(void) {
    static uint32_t cached = 0;
    uint32_t c = __atomic_load_n(&cached, __ATOMIC_ACQUIRE);
    if (c != 0U) return c;

    uint32_t caps = 1U; /* bit 0 = initialized */
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
        /* OSXSAVE (bit 27) + AVX (bit 28) */
        if ((ecx & (1U << 27)) && (ecx & (1U << 28))) {
            uint64_t xcr0 = simd_xgetbv(0);
            if ((xcr0 & 0x6ULL) == 0x6ULL) {
                unsigned int eax7 = 0, ebx7 = 0, ecx7 = 0, edx7 = 0;
                if (__get_cpuid_count(7, 0, &eax7, &ebx7, &ecx7, &edx7)) {
                    /* AVX2 = EBX bit 5 */
                    if (ebx7 & (1U << 5)) {
                        caps |= (1U << 1);
                    }
                    /* AVX-512 OS state: XMM+YMM+opmask+ZMM_Hi256+Hi16_ZMM = 0xE6 */
                    const uint32_t avx512_mask =
                        (1U << 16) | /* AVX512F  */
                        (1U << 17) | /* AVX512DQ */
                        (1U << 30) | /* AVX512BW */
                        (1U << 31);  /* AVX512VL */
                    if ((xcr0 & 0xE6ULL) == 0xE6ULL &&
                        (ebx7 & avx512_mask) == avx512_mask) {
                        caps |= (1U << 2);
                    }
                }
            }
        }
    }
    __atomic_store_n(&cached, caps, __ATOMIC_RELEASE);
    return caps;
}
#endif

TRJITT_SIMD_API int trjitt_simd_has_avx512(void) {
#if defined(__x86_64__) || defined(_M_X64)
    return (simd_detect_x86_caps() & (1U << 2)) != 0U;
#else
    return 0;
#endif
}

TRJITT_SIMD_API int trjitt_simd_has_avx2(void) {
#if defined(__x86_64__) || defined(_M_X64)
    return (simd_detect_x86_caps() & (1U << 1)) != 0U;
#else
    return 0;
#endif
}

TRJITT_SIMD_API uint32_t trjitt_simd_best_backend(void) {
    if (trjitt_simd_has_avx512()) return TRJITT_SIMD_BACKEND_AVX512;
    if (trjitt_simd_has_avx2())   return TRJITT_SIMD_BACKEND_AVX2;
    return TRJITT_SIMD_BACKEND_PORTABLE;
}

TRJITT_SIMD_API uint32_t trjitt_simd_best_width(void) {
    return trjitt_simd_has_avx512() ? TRJITT_SIMD_AVX512_LANES : TRJITT_SIMD_PORTABLE_LANES;
}

/* ============================================================================
 * 2. Little-Endian Readers, Murmur3-32, and Solana ELF64 v0..v3 Relocator
 * ============================================================================ */

static inline uint16_t simd_rd16(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint32_t simd_rd32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint64_t simd_rd64(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline void simd_wr16(uint8_t *p, uint16_t v) { memcpy(p, &v, sizeof(v)); }
static inline void simd_wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, sizeof(v)); }
static inline void simd_wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, sizeof(v)); }

/* Solana Murmur3-32 (seed = 0) matching `Trjitt.ElfReloc.murmur3_32`. */
static uint32_t simd_murmur3_32(const uint8_t *data, size_t len) {
    uint32_t h = 0U;
    size_t nblocks = len / 4U;
    for (size_t i = 0; i < nblocks; i++) {
        uint32_t k = simd_rd32(data + i * 4U);
        k *= 0xcc9e2d51U;
        k = (k << 15) | (k >> 17);
        k *= 0x1b873593U;
        h ^= k;
        h = (h << 13) | (h >> 19);
        h = h * 5U + 0xe6546b64U;
    }
    const uint8_t *tail = data + nblocks * 4U;
    uint32_t k1 = 0U;
    switch (len & 3U) {
        case 3: k1 ^= (uint32_t)tail[2] << 16; /* fallthrough */
        case 2: k1 ^= (uint32_t)tail[1] << 8;  /* fallthrough */
        case 1:
            k1 ^= (uint32_t)tail[0];
            k1 *= 0xcc9e2d51U;
            k1 = (k1 << 15) | (k1 >> 17);
            k1 *= 0x1b873593U;
            h ^= k1;
            break;
        default:
            break;
    }
    h ^= (uint32_t)len;
    h ^= h >> 16;
    h *= 0x85ebca6bU;
    h ^= h >> 13;
    h *= 0xc2b2ae35U;
    h ^= h >> 16;
    return h;
}

typedef struct SimdElfShdr {
    uint32_t sh_name;
    uint32_t sh_type;
    uint64_t sh_flags;
    uint64_t sh_addr;
    uint64_t sh_offset;
    uint64_t sh_size;
    uint32_t sh_link;
} SimdElfShdr;

static inline uint64_t simd_sh_rel_base(const SimdElfShdr *s) {
    return (s->sh_addr != 0ULL) ? s->sh_addr : s->sh_offset;
}

static int simd_cstr_eq(const uint8_t *elf, size_t str_base, size_t str_end,
                        uint32_t name_off, const char *lit) {
    size_t start = str_base + (size_t)name_off;
    if (start < str_base || start >= str_end) return 0;
    size_t lit_len = strlen(lit);
    if (start + lit_len >= str_end) return 0;
    return memcmp(elf + start, lit, lit_len) == 0 && elf[start + lit_len] == 0;
}

static int simd_mapped_range(const SimdElfShdr *ro_secs, size_t n_ro,
                             uint64_t text_base, uint64_t text_end,
                             uint64_t addr, uint64_t len) {
    if (addr + len < addr) return 0;
    if (addr >= text_base && addr + len <= text_end) return 1;
    for (size_t i = 0; i < n_ro; i++) {
        uint64_t b = simd_sh_rel_base(&ro_secs[i]);
        if (addr >= b && addr + len <= b + ro_secs[i].sh_size) return 1;
    }
    return 0;
}

/* ============================================================================
 * 3. sBPF v0..v3 Instruction Decoder & Basic-Block Super-Step Analyzer
 * ============================================================================ */

static inline int simd_ver_move_mem(uint32_t v)      { return v == 2U; }
static inline int simd_ver_enable_pqr(uint32_t v)    { return v == 2U; }
static inline int simd_ver_disable_neg(uint32_t v)   { return v == 2U; }
static inline int simd_ver_disable_lddw(uint32_t v)  { return v == 2U; }
static inline int simd_ver_disable_le(uint32_t v)    { return v == 2U; }
static inline int simd_ver_swap_sub_imm(uint32_t v)  { return v == 2U; }
static inline int simd_ver_explicit_sext(uint32_t v) { return v == 2U; }
static inline int simd_ver_static_sys(uint32_t v)    { return v == 3U; }
static inline int simd_ver_enable_jmp32(uint32_t v)  { return v == 3U; }

static inline int simd_is_terminator(uint8_t kind) {
    return kind == SIMD_OP_JA        ||
           kind == SIMD_OP_JCC64_IMM ||
           kind == SIMD_OP_JCC64_REG ||
           kind == SIMD_OP_JCC32_IMM ||
           kind == SIMD_OP_JCC32_REG ||
           kind == SIMD_OP_CALL_IMM  ||
           kind == SIMD_OP_CALL_SYS  ||
           kind == SIMD_OP_CALL_REG  ||
           kind == SIMD_OP_EXIT      ||
           kind == SIMD_OP_INVALID   ||
           kind == SIMD_OP_LDDW_HI;
}

static int simd_decode_program_slots(const uint8_t *code,
                                     uint64_t code_len,
                                     uint32_t ver,
                                     TrjittSimdInsn *out_insns) {
    uint64_t num_slots = code_len / 8ULL;
    memset(out_insns, 0, (size_t)num_slots * sizeof(TrjittSimdInsn));
    uint8_t *is_leader = (uint8_t *)calloc((size_t)num_slots + 1U, 1U);
    if (!is_leader) return -10;
    is_leader[0] = 1U;

    uint64_t pc = 0ULL;
    while (pc < num_slots) {
        const uint8_t *p = code + pc * 8ULL;
        uint8_t  opc  = p[0];
        uint8_t  regs = p[1];
        uint8_t  dst  = regs & 0x0FU;
        uint8_t  src  = (regs >> 4) & 0x0FU;
        int16_t  off  = (int16_t)simd_rd16(p + 2);
        uint32_t imm  = simd_rd32(p + 4);
        int32_t  imms = (int32_t)imm;

        TrjittSimdInsn *ins = &out_insns[pc];
        ins->dst   = dst;
        ins->src   = src;
        ins->off   = off;
        ins->imm32 = imms;
        ins->imm64 = (uint64_t)(int64_t)imms;

        if (dst > 10U || (src > 10U && opc != 0x85U)) {
            free(is_leader);
            return -3;
        }

        if (opc == 0x18U) {
            if (simd_ver_disable_lddw(ver) || pc + 1ULL >= num_slots) {
                free(is_leader);
                return -2;
            }
            const uint8_t *p2 = code + (pc + 1ULL) * 8ULL;
            if (p2[0] != 0x00U || dst == 10U) {
                free(is_leader);
                return -2;
            }
            uint32_t imm2 = simd_rd32(p2 + 4);
            ins->kind  = SIMD_OP_LDDW;
            ins->imm64 = (uint64_t)imm | ((uint64_t)imm2 << 32);
            out_insns[pc + 1ULL].kind = SIMD_OP_LDDW_HI;
            pc += 2ULL;
            continue;
        }

        switch (opc) {
            /* Classic LDX (v0, v1, v3) */
            case 0x71: if (simd_ver_move_mem(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_LDX; ins->subop = 1; break;
            case 0x69: if (simd_ver_move_mem(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_LDX; ins->subop = 2; break;
            case 0x61: if (simd_ver_move_mem(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_LDX; ins->subop = 4; break;
            case 0x79: if (simd_ver_move_mem(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_LDX; ins->subop = 8; break;
            /* Classic STX (v0, v1, v3) */
            case 0x73: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_STX; ins->subop = 1; break;
            case 0x6b: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_STX; ins->subop = 2; break;
            case 0x63: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_STX; ins->subop = 4; break;
            case 0x7b: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_STX; ins->subop = 8; break;
            /* Classic ST_IMM (v0, v1, v3) */
            case 0x72: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_ST_IMM; ins->subop = 1; break;
            case 0x6a: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_ST_IMM; ins->subop = 2; break;
            case 0x62: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_ST_IMM; ins->subop = 4; break;
            case 0x7a: if (simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_ST_IMM; ins->subop = 8; break;

            /* ALU32 IMM */
            case 0x04: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_ADD; break;
            case 0x14: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_SUB; break;
            case 0x24: if (simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_MUL; break;
            case 0x34: if (simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_DIV; break;
            case 0x44: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_OR;  break;
            case 0x54: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_AND; break;
            case 0x64: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_LSH; break;
            case 0x74: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_RSH; break;
            case 0x84: if (simd_ver_disable_neg(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_NEG; break;
            case 0x94: if (simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_MOD; break;
            case 0xa4: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_XOR; break;
            case 0xb4: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_MOV; break;
            case 0xc4: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_ARSH; break;

            /* ALU32 REG / V2 LDX */
            case 0x0c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_ADD; break;
            case 0x1c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_SUB; break;
            case 0x2c: if (dst == 10) goto bad; if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_LDX; ins->subop = 1; } else { ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_MUL; } break;
            case 0x3c: if (dst == 10) goto bad; if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_LDX; ins->subop = 2; } else { ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_DIV; } break;
            case 0x4c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_OR;  break;
            case 0x5c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_AND; break;
            case 0x6c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_LSH; break;
            case 0x7c: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_RSH; break;
            case 0x8c: if (!simd_ver_move_mem(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_LDX; ins->subop = 4; break;
            case 0x9c: if (dst == 10) goto bad; if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_LDX; ins->subop = 8; } else { ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_MOD; } break;
            case 0xac: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_XOR; break;
            case 0xbc: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_MOV; break;
            case 0xcc: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_ARSH; break;

            /* ALU64 IMM / V2 ST_IMM (note: `add64 r10, imm` is valid in v1/v2 dynamic stack frames!) */
            case 0x07: if (dst == 10 && !(ver == 1U || ver == 2U)) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_ADD; break;
            case 0x17: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_SUB; break;
            case 0x27: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_ST_IMM; ins->subop = 1; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_MUL; } break;
            case 0x37: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_ST_IMM; ins->subop = 2; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_DIV; } break;
            case 0x47: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_OR;  break;
            case 0x57: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_AND; break;
            case 0x67: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_LSH; break;
            case 0x77: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_RSH; break;
            case 0x87: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_ST_IMM; ins->subop = 4; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_NEG; } break;
            case 0x97: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_ST_IMM; ins->subop = 8; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_MOD; } break;
            case 0xa7: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_XOR; break;
            case 0xb7: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_MOV; break;
            case 0xc7: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_ARSH; break;
            case 0xf7: if (!simd_ver_disable_lddw(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_HOR64; ins->imm64 = ((uint64_t)imm) << 32; break;

            /* ALU64 REG / V2 STX */
            case 0x0f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_ADD; break;
            case 0x1f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_SUB; break;
            case 0x2f: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_STX; ins->subop = 1; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_MUL; } break;
            case 0x3f: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_STX; ins->subop = 2; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_DIV; } break;
            case 0x4f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_OR;  break;
            case 0x5f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_AND; break;
            case 0x6f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_LSH; break;
            case 0x7f: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_RSH; break;
            case 0x8f: if (!simd_ver_move_mem(ver)) goto bad; ins->kind = SIMD_OP_STX; ins->subop = 4; break;
            case 0x9f: if (simd_ver_move_mem(ver)) { ins->kind = SIMD_OP_STX; ins->subop = 8; } else { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_MOD; } break;
            case 0xaf: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_XOR; break;
            case 0xbf: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_MOV; break;
            case 0xcf: if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_ARSH; break;

            /* Class 0x06: V2 PQR vs V3 JMP32 */
            case 0x16: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_EQ; break;
            case 0x1e: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_EQ; break;
            case 0x26: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_GT; break;
            case 0x2e: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_GT; break;
            case 0x36:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_UHMUL; ins->imm64 = (uint64_t)imm; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_GE; }
                else goto bad;
                break;
            case 0x3e:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_UHMUL; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_GE; }
                else goto bad;
                break;
            case 0x46:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_DIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_SET; }
                else goto bad;
                break;
            case 0x4e:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_DIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_SET; }
                else goto bad;
                break;
            case 0x56:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_DIV; ins->imm64 = (uint64_t)imm; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_NE; }
                else goto bad;
                break;
            case 0x5e:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_DIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_NE; }
                else goto bad;
                break;
            case 0x66:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_MOD; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_SGT; }
                else goto bad;
                break;
            case 0x6e:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_MOD; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_SGT; }
                else goto bad;
                break;
            case 0x76:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_MOD; ins->imm64 = (uint64_t)imm; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_SGE; }
                else goto bad;
                break;
            case 0x7e:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_MOD; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_SGE; }
                else goto bad;
                break;
            case 0x86: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_MUL; break;
            case 0x8e: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_MUL; break;
            case 0x96: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_MUL; break;
            case 0x9e: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_MUL; break;
            case 0xa6: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_LT; break;
            case 0xae: if (!simd_ver_enable_jmp32(ver)) goto bad; ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_LT; break;
            case 0xb6:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_SHMUL; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_LE; }
                else goto bad;
                break;
            case 0xbe:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_SHMUL; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_LE; }
                else goto bad;
                break;
            case 0xc6:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_SDIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_SLT; }
                else goto bad;
                break;
            case 0xce:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_SDIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_SLT; }
                else goto bad;
                break;
            case 0xd6:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_SDIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_IMM; ins->subop = SIMD_COND_SLE; }
                else goto bad;
                break;
            case 0xde:
                if (simd_ver_enable_pqr(ver)) { if (dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_SDIV; }
                else if (simd_ver_enable_jmp32(ver)) { ins->kind = SIMD_OP_JCC32_REG; ins->subop = SIMD_COND_SLE; }
                else goto bad;
                break;
            case 0xe6: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_IMM; ins->subop = SIMD_ALU_SMOD; break;
            case 0xee: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU32_REG; ins->subop = SIMD_ALU_SMOD; break;
            case 0xf6: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_IMM; ins->subop = SIMD_ALU_SMOD; break;
            case 0xfe: if (!simd_ver_enable_pqr(ver) || dst == 10) goto bad; ins->kind = SIMD_OP_ALU64_REG; ins->subop = SIMD_ALU_SMOD; break;

            /* Endian */
            case 0xd4:
                if (simd_ver_disable_le(ver) || dst == 10) goto bad;
                ins->kind = SIMD_OP_ENDIAN;
                if (imm == 16U)      ins->subop = SIMD_END_LE16;
                else if (imm == 32U) ins->subop = SIMD_END_LE32;
                else if (imm == 64U) ins->subop = SIMD_END_LE64;
                else goto bad;
                break;
            case 0xdc:
                if (dst == 10) goto bad;
                ins->kind = SIMD_OP_ENDIAN;
                if (imm == 16U)      ins->subop = SIMD_END_BE16;
                else if (imm == 32U) ins->subop = SIMD_END_BE32;
                else if (imm == 64U) ins->subop = SIMD_END_BE64;
                else goto bad;
                break;

            /* JMP64 */
            case 0x05: ins->kind = SIMD_OP_JA; break;
            case 0x15: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_EQ;  break;
            case 0x25: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_GT;  break;
            case 0x35: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_GE;  break;
            case 0x45: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_SET; break;
            case 0x55: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_NE;  break;
            case 0x65: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_SGT; break;
            case 0x75: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_SGE; break;
            case 0xa5: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_LT;  break;
            case 0xb5: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_LE;  break;
            case 0xc5: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_SLT; break;
            case 0xd5: ins->kind = SIMD_OP_JCC64_IMM; ins->subop = SIMD_COND_SLE; break;

            case 0x1d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_EQ;  break;
            case 0x2d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_GT;  break;
            case 0x3d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_GE;  break;
            case 0x4d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_SET; break;
            case 0x5d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_NE;  break;
            case 0x6d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_SGT; break;
            case 0x7d: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_SGE; break;
            case 0xad: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_LT;  break;
            case 0xbd: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_LE;  break;
            case 0xcd: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_SLT; break;
            case 0xdd: ins->kind = SIMD_OP_JCC64_REG; ins->subop = SIMD_COND_SLE; break;

            /* Calls & Exit */
            case 0x85:
                if (src == 1U) {
                    int64_t tgt = (int64_t)pc + 1LL + (int64_t)imms;
                    ins->kind = SIMD_OP_CALL_IMM;
                    ins->hash = (tgt >= 0 && (uint64_t)tgt < num_slots)
                                    ? (uint32_t)tgt : (uint32_t)num_slots;
                    if (ins->hash < num_slots) is_leader[ins->hash] = 1U;
                } else if (src == 0U) {
                    ins->kind = SIMD_OP_CALL_SYS;
                    ins->hash = imm;
                } else if (simd_ver_static_sys(ver) && src <= 10U) {
                    ins->kind = SIMD_OP_CALL_IMM;
                    ins->hash = (uint32_t)num_slots; /* runtime UnsupportedInstruction */
                } else {
                    goto bad;
                }
                break;

            case 0x8d: {
                uint8_t r = (ver == 3U) ? dst : ((ver == 2U) ? src : ((imm < 10U) ? (uint8_t)imm : 0xFFU));
                if (r > 9U) goto bad;
                ins->kind = SIMD_OP_CALL_REG;
                ins->src  = r;
                break;
            }

            case 0x95:
                ins->kind = SIMD_OP_EXIT;
                break;

            default:
                goto bad;
        }

        if (ins->kind == SIMD_OP_ALU64_IMM) {
            if (dst == 10U) {
                if ((imms % 64) != 0) { free(is_leader); return -4; }
            }
            if ((ins->subop == SIMD_ALU_DIV || ins->subop == SIMD_ALU_MOD ||
                 ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD) && imms == 0) {
                goto bad;
            }
            if ((ins->subop == SIMD_ALU_LSH || ins->subop == SIMD_ALU_RSH ||
                 ins->subop == SIMD_ALU_ARSH) && (imms < 0 || imms >= 64)) {
                goto bad;
            }
        } else if (ins->kind == SIMD_OP_ALU32_IMM) {
            if ((ins->subop == SIMD_ALU_DIV || ins->subop == SIMD_ALU_MOD ||
                 ins->subop == SIMD_ALU_SDIV || ins->subop == SIMD_ALU_SMOD) && imms == 0) {
                goto bad;
            }
            if ((ins->subop == SIMD_ALU_LSH || ins->subop == SIMD_ALU_RSH ||
                 ins->subop == SIMD_ALU_ARSH) && (imms < 0 || imms >= 32)) {
                goto bad;
            }
        }

        if (ins->kind == SIMD_OP_JA ||
            ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG ||
            ins->kind == SIMD_OP_JCC32_IMM || ins->kind == SIMD_OP_JCC32_REG) {
            int64_t tgt = (int64_t)pc + 1LL + (int64_t)off;
            if (tgt < 0 || (uint64_t)tgt >= num_slots) { free(is_leader); return -6; }
            is_leader[tgt] = 1U;
            if (pc + 1ULL <= num_slots) is_leader[pc + 1ULL] = 1U;
        } else if (ins->kind == SIMD_OP_CALL_IMM && !simd_ver_static_sys(ver)) {
            if (ins->hash >= num_slots) { free(is_leader); return -6; }
            if (pc + 1ULL <= num_slots) is_leader[pc + 1ULL] = 1U;
        } else if (simd_is_terminator(ins->kind)) {
            if (pc + 1ULL <= num_slots) is_leader[pc + 1ULL] = 1U;
        }
        pc += 1ULL;
    }

    /* Second pass: reject jumps and internal calls targeting LDDW slot 2 */
    for (uint64_t idx = 0ULL; idx < num_slots; idx++) {
        const TrjittSimdInsn *ins = &out_insns[idx];
        if (ins->kind == SIMD_OP_JA ||
            ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG ||
            ins->kind == SIMD_OP_JCC32_IMM || ins->kind == SIMD_OP_JCC32_REG) {
            uint64_t tgt = (uint64_t)((int64_t)idx + 1LL + (int64_t)ins->off);
            if (tgt >= num_slots || out_insns[tgt].kind == SIMD_OP_LDDW_HI) {
                free(is_leader);
                return -6;
            }
        } else if (ins->kind == SIMD_OP_CALL_IMM) {
            /* a v3 call out of the text is accepted and ends at the call */
            if (ins->hash >= num_slots ? !simd_ver_static_sys(ver) : out_insns[ins->hash].kind == SIMD_OP_LDDW_HI) {
                free(is_leader);
                return -6;
            }
        }
    }

    /* Compute `bb_rem` backward so uniform basic-block streaming knows how many
     * consecutive non-branching instructions remain before a branch/leader! */
    uint16_t run = 0U;
    for (uint64_t k = num_slots; k > 0ULL; k--) {
        uint64_t idx = k - 1ULL;
        TrjittSimdInsn *ins = &out_insns[idx];
        if (ins->kind == SIMD_OP_LDDW_HI) {
            ins->bb_rem = 0U;
            if (is_leader[idx]) run = 0U;
            continue;
        }
        if (simd_is_terminator(ins->kind)) {
            run = 0U;
            ins->bb_rem = 0U;
        } else {
            if (run < 255U) run++;
            ins->bb_rem = run;
        }
        if (is_leader[idx]) {
            /* Do not carry `run` backward across a jump target leader */
            run = 0U;
        }
    }

    free(is_leader);
    return 0;

bad:
    free(is_leader);
    return -2;
}

/* ============================================================================
 * 4. Public Program Compilation & ELF64 Loading APIs
 * ============================================================================ */

TRJITT_SIMD_API int64_t trjitt_simd_compile_code(const uint8_t *code,
                                                 uint64_t code_len,
                                                 uint64_t entry_pc,
                                                 uint32_t sbpf_ver,
                                                 const TrjittHostConfig *cfg,
                                                 const uint8_t *rodata,
                                                 uint64_t rodata_len,
                                                 TrjittSimdProgram **out) {
    if (out) *out = NULL;
    if (!code || !out || code_len == 0ULL || (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint64_t num_slots = code_len / 8ULL;
    if (entry_pc >= num_slots) return -1;

    TrjittSimdInsn *insns = (TrjittSimdInsn *)calloc((size_t)num_slots, sizeof(TrjittSimdInsn));
    if (!insns) return -10;
    int rc = simd_decode_program_slots(code, code_len, sbpf_ver, insns);
    if (rc != 0) {
        free(insns);
        return rc;
    }
    if (insns[entry_pc].kind == SIMD_OP_LDDW_HI) {
        free(insns);
        return -2;
    }

    TrjittSimdProgram *prog = (TrjittSimdProgram *)calloc(1, sizeof(TrjittSimdProgram));
    if (!prog) {
        free(insns);
        return -10;
    }
    prog->insns     = insns;
    prog->num_slots = num_slots;
    prog->entry_pc  = entry_pc;
    prog->sbpf_ver  = sbpf_ver;

    prog->text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                     : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    prog->rodata_vaddr = (sbpf_ver == 3U) ? 0ULL : 0x100000000ULL;
    prog->max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    prog->stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                 ? cfg->stack_frame_size : 4096U;
    prog->enable_stack_frame_gaps =
        (cfg != NULL) ? (cfg->enable_stack_frame_gaps != 0U ? 1U : 0U) : 0U;

    if (sbpf_ver == 1U || sbpf_ver == 2U) {
        prog->frame_bump = 0ULL;
    } else if (prog->enable_stack_frame_gaps) {
        prog->frame_bump = 2ULL * (uint64_t)prog->stack_frame_size;
    } else {
        prog->frame_bump = (uint64_t)prog->stack_frame_size;
    }

    if (rodata != NULL && rodata_len > 0ULL) {
        prog->rodata_owned = (uint8_t *)malloc((size_t)rodata_len);
        if (!prog->rodata_owned) {
            free(insns);
            free(prog);
            return -10;
        }
        memcpy(prog->rodata_owned, rodata, (size_t)rodata_len);
        prog->rodata_len = rodata_len;
    }

    *out = prog;
    return 0;
}

TRJITT_SIMD_API int64_t trjitt_simd_compile_elf(const uint8_t *elf,
                                                uint64_t elf_len,
                                                const TrjittHostConfig *cfg,
                                                TrjittSimdProgram **out) {
    if (out) *out = NULL;
    if (!elf || !out || elf_len < 64ULL) return -1;
    if (elf[0] != 0x7fU || elf[1] != 'E' || elf[2] != 'L' || elf[3] != 'F') return -2;
    if (elf[4] != 2U || elf[5] != 1U) return -2; /* ELF64 little-endian */

    uint16_t e_machine   = simd_rd16(elf + 18);
    if (e_machine != 247U && e_machine != 263U) return -2;
    uint64_t e_entry     = simd_rd64(elf + 24);
    uint64_t e_phoff     = simd_rd64(elf + 32);
    uint64_t e_shoff     = simd_rd64(elf + 40);
    uint32_t e_flags     = simd_rd32(elf + 48);
    uint16_t e_phentsize = simd_rd16(elf + 54);
    uint16_t e_phnum     = simd_rd16(elf + 56);
    uint16_t e_shentsize = simd_rd16(elf + 58);
    uint16_t e_shnum     = simd_rd16(elf + 60);
    uint16_t e_shstrndx  = simd_rd16(elf + 62);
    if (e_flags > 3U) return -2;

    /* Path 1: Section-based v0..v2 Solana ELF64 loader with dynamic relocations */
    if (e_flags != 3U && e_shnum > 0U && e_shoff > 0ULL) {
        if (e_shentsize < 64U || e_shoff + (uint64_t)e_shnum * e_shentsize > elf_len ||
            e_shstrndx >= e_shnum) {
            return -2;
        }
        uint64_t shstr_hdr = e_shoff + (uint64_t)e_shstrndx * e_shentsize;
        uint32_t shstr_type = simd_rd32(elf + shstr_hdr + 4);
        uint64_t shstr_off  = simd_rd64(elf + shstr_hdr + 24);
        uint64_t shstr_sz   = simd_rd64(elf + shstr_hdr + 32);
        if (shstr_type != 8U && shstr_off + shstr_sz > elf_len) return -2;
        size_t str_base = (size_t)shstr_off;
        size_t str_end  = (shstr_type != 8U) ? (size_t)(shstr_off + shstr_sz) : str_base;

        SimdElfShdr *all_sh = (SimdElfShdr *)calloc(e_shnum, sizeof(SimdElfShdr));
        SimdElfShdr *ro_sh  = (SimdElfShdr *)calloc(e_shnum, sizeof(SimdElfShdr));
        if (!all_sh || !ro_sh) {
            free(all_sh);
            free(ro_sh);
            return -10;
        }
        size_t n_ro = 0;
        int has_text = 0, has_dynsym = 0, has_dynstr = 0, has_strtab = 0, has_reldyn = 0;
        SimdElfShdr text_sh = {0}, dynsym_sh = {0}, dynstr_sh = {0}, strtab_sh = {0}, reldyn_sh = {0};

        for (uint16_t i = 0; i < e_shnum; i++) {
            const uint8_t *sh_p = elf + e_shoff + (uint64_t)i * e_shentsize;
            SimdElfShdr s;
            s.sh_name   = simd_rd32(sh_p + 0);
            s.sh_type   = simd_rd32(sh_p + 4);
            s.sh_flags  = simd_rd64(sh_p + 8);
            s.sh_addr   = simd_rd64(sh_p + 16);
            s.sh_offset = simd_rd64(sh_p + 24);
            s.sh_size   = simd_rd64(sh_p + 32);
            s.sh_link   = simd_rd32(sh_p + 40);
            if (s.sh_type != 8U && (s.sh_offset > elf_len || s.sh_size > elf_len - s.sh_offset)) {
                free(all_sh);
                free(ro_sh);
                return -2;
            }
            all_sh[i] = s;
            if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".text")) {
                text_sh = s;
                has_text = 1;
                ro_sh[n_ro++] = s;
            } else if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".rodata") ||
                       simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".data.rel.ro") ||
                       simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".eh_frame")) {
                ro_sh[n_ro++] = s;
            } else if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".dynsym")) {
                dynsym_sh = s;
                has_dynsym = 1;
            } else if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".dynstr")) {
                dynstr_sh = s;
                has_dynstr = 1;
            } else if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".strtab")) {
                strtab_sh = s;
                has_strtab = 1;
            } else if (simd_cstr_eq(elf, str_base, str_end, s.sh_name, ".rel.dyn")) {
                reldyn_sh = s;
                has_reldyn = 1;
            } else if (s.sh_type == 11U && !has_dynsym) {
                dynsym_sh = s;
                has_dynsym = 1;
            } else if (s.sh_type == 9U && !has_reldyn) {
                reldyn_sh = s;
                has_reldyn = 1;
            }
        }

        if (!has_dynstr && has_dynsym && dynsym_sh.sh_link < e_shnum) {
            dynstr_sh = all_sh[dynsym_sh.sh_link];
            has_dynstr = 1;
        }
        if (!has_dynstr && has_strtab) {
            dynstr_sh = strtab_sh;
            has_dynstr = 1;
        }
        if (!has_text || text_sh.sh_size == 0ULL || (text_sh.sh_size & 7ULL) != 0ULL) {
            free(all_sh);
            free(ro_sh);
            return -2;
        }

        /* Sort `ro_sh` by `simd_sh_rel_base` */
        for (size_t i = 1; i < n_ro; i++) {
            SimdElfShdr key = ro_sh[i];
            uint64_t kb = simd_sh_rel_base(&key);
            size_t j = i;
            while (j > 0 && simd_sh_rel_base(&ro_sh[j - 1]) > kb) {
                ro_sh[j] = ro_sh[j - 1];
                j--;
            }
            ro_sh[j] = key;
        }

        uint64_t lowest_addr  = (n_ro > 0) ? simd_sh_rel_base(&ro_sh[0]) : simd_sh_rel_base(&text_sh);
        uint64_t highest_addr = simd_sh_rel_base(&text_sh) + text_sh.sh_size;
        for (size_t i = 0; i < n_ro; i++) {
            uint64_t end = simd_sh_rel_base(&ro_sh[i]) + ro_sh[i].sh_size;
            if (end > highest_addr) highest_addr = end;
        }
        if (highest_addr < lowest_addr || (highest_addr - lowest_addr) > (64ULL << 20)) {
            free(all_sh);
            free(ro_sh);
            return -2;
        }
        uint64_t ro_len       = highest_addr - lowest_addr;
        uint64_t text_rel_base = simd_sh_rel_base(&text_sh);
        uint64_t text_rel_end  = text_rel_base + text_sh.sh_size;
        uint64_t text_ro_off   = text_rel_base - lowest_addr;

        uint8_t *rodata = (uint8_t *)calloc(1, (size_t)ro_len);
        uint8_t *is_rel32 = (uint8_t *)calloc((size_t)(text_sh.sh_size / 8ULL), 1U);
        if (!rodata || !is_rel32) {
            free(rodata);
            free(is_rel32);
            free(all_sh);
            free(ro_sh);
            return -10;
        }

        for (size_t i = 0; i < n_ro; i++) {
            if (ro_sh[i].sh_size > 0ULL && ro_sh[i].sh_type != 8U) {
                uint64_t dst_off = simd_sh_rel_base(&ro_sh[i]) - lowest_addr;
                memcpy(rodata + dst_off, elf + ro_sh[i].sh_offset, (size_t)ro_sh[i].sh_size);
            }
        }

        if (has_reldyn) {
            uint64_t n_rel = reldyn_sh.sh_size / 16ULL;
            for (uint64_t i = 0; i < n_rel; i++) {
                const uint8_t *rp = elf + reldyn_sh.sh_offset + i * 16ULL;
                uint64_t r_off  = simd_rd64(rp);
                uint32_t r_type = (uint32_t)simd_rd64(rp + 8);
                if (r_type == 10U && r_off >= text_rel_base && r_off < text_rel_end &&
                    ((r_off - text_rel_base) & 7ULL) == 0ULL) {
                    is_rel32[(r_off - text_rel_base) / 8ULL] = 1U;
                }
            }
        }

        /* Save pre-relocation `.text` register bytes so `.rodata` can restore
         * Agave/Firedancer runtime call encoding (`pcHash`) after decoding `.text`,
         * matching `Trjitt.ElfReloc.runtimeCallEncoding` byte-for-byte. */
        uint64_t num_slots = text_sh.sh_size / 8ULL;
        uint8_t *orig_regs = (uint8_t *)malloc((size_t)num_slots);
        if (!orig_regs) {
            free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
            return -10;
        }
        for (uint64_t s = 0; s < num_slots; s++) {
            orig_regs[s] = rodata[text_ro_off + s * 8ULL + 1ULL];
        }

        /* Tag legacy non-relocated PC-relative internal calls (`0x85, src=0, imm!=-1`),
         * carefully skipping 16-byte `LDDW` (`0x18`) second slots (`pc += 2`)! */
        for (uint64_t pc = 0; pc < num_slots; ) {
            uint8_t *pos = rodata + text_ro_off + pc * 8ULL;
            if (pos[0] == 0x18U) {
                pc += 2ULL;
                continue;
            }
            uint8_t regs = pos[1];
            if (pos[0] == 0x85U && ((regs >> 4) & 0x0FU) == 0U) {
                uint32_t imm = simd_rd32(pos + 4);
                if (imm != 0xFFFFFFFFU && !is_rel32[pc]) {
                    int64_t tgt = (int64_t)pc + 1LL + (int64_t)(int32_t)imm;
                    if (tgt >= 0 && (uint64_t)tgt < num_slots) {
                        pos[1] = (uint8_t)(regs | 0x10U);
                    }
                }
            }
            pc += 1ULL;
        }

        /* Apply `.rel.dyn` dynamic relocations (`R_BPF_64_64`, `R_BPF_64_RELATIVE`, `R_BPF_64_32`) */
        if (has_reldyn) {
            uint64_t n_rel = reldyn_sh.sh_size / 16ULL;
            for (uint64_t i = 0; i < n_rel; i++) {
                const uint8_t *rp = elf + reldyn_sh.sh_offset + i * 16ULL;
                uint64_t r_off  = simd_rd64(rp);
                uint64_t r_info = simd_rd64(rp + 8);
                uint32_t r_type = (uint32_t)(r_info & 0xFFFFFFFFULL);
                uint64_t r_sym  = r_info >> 32;
                if (r_type == 0U) continue;
                uint64_t ro_off = r_off - lowest_addr;

                if (r_type == 1U) { /* R_BPF_64_64 */
                    if (!has_dynsym || r_sym * 24ULL + 24ULL > dynsym_sh.sh_size ||
                        r_off < lowest_addr ||
                        !simd_mapped_range(ro_sh, n_ro, text_rel_base, text_rel_end, r_off, 16ULL)) {
                        free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
                        return -2;
                    }
                    uint64_t st_val = simd_rd64(elf + dynsym_sh.sh_offset + r_sym * 24ULL + 8ULL);
                    uint32_t add_lo = simd_rd32(rodata + ro_off + 4ULL);
                    uint64_t addr   = st_val + (uint64_t)add_lo;
                    if (addr < 0x100000000ULL) addr += 0x100000000ULL;
                    simd_wr32(rodata + ro_off + 4ULL,  (uint32_t)addr);
                    simd_wr32(rodata + ro_off + 12ULL, (uint32_t)(addr >> 32));
                } else if (r_type == 8U) { /* R_BPF_64_RELATIVE */
                    if (r_off >= text_rel_base && r_off < text_rel_end) {
                        if (r_off < lowest_addr || ro_off + 16ULL > ro_len) {
                            free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
                            return -2;
                        }
                        uint32_t lo = simd_rd32(rodata + ro_off + 4ULL);
                        uint32_t hi = simd_rd32(rodata + ro_off + 12ULL);
                        uint64_t addr = (uint64_t)lo | ((uint64_t)hi << 32);
                        if (addr < 0x100000000ULL) addr += 0x100000000ULL;
                        simd_wr32(rodata + ro_off + 4ULL,  (uint32_t)addr);
                        simd_wr32(rodata + ro_off + 12ULL, (uint32_t)(addr >> 32));
                    } else if (r_off >= lowest_addr &&
                               simd_mapped_range(ro_sh, n_ro, text_rel_base, text_rel_end, r_off, 8ULL)) {
                        uint64_t raw = simd_rd64(rodata + ro_off);
                        if ((uint32_t)raw == 0U && (uint32_t)(raw >> 32) > 1U) {
                            raw = (uint64_t)(uint32_t)(raw >> 32);
                        }
                        if (raw < 0x100000000ULL) raw += 0x100000000ULL;
                        simd_wr64(rodata + ro_off, raw);
                    }
                } else if (r_type == 10U) { /* R_BPF_64_32 */
                    if (!has_dynsym || !has_dynstr || r_sym * 24ULL + 24ULL > dynsym_sh.sh_size ||
                        r_off < lowest_addr ||
                        !simd_mapped_range(ro_sh, n_ro, text_rel_base, text_rel_end, r_off, 8ULL)) {
                        free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
                        return -2;
                    }
                    const uint8_t *sp = elf + dynsym_sh.sh_offset + r_sym * 24ULL;
                    uint32_t st_name  = simd_rd32(sp + 0);
                    uint16_t st_shndx = simd_rd16(sp + 6);
                    uint64_t st_val   = simd_rd64(sp + 8);
                    if (st_shndx != 0U && st_val >= text_rel_base && st_val < text_rel_end) {
                        int64_t call_pc = (int64_t)((r_off - text_rel_base) / 8ULL);
                        int64_t tgt_pc  = (int64_t)((st_val - text_rel_base) / 8ULL);
                        int32_t rel_imm = (int32_t)(tgt_pc - (call_pc + 1LL));
                        rodata[ro_off + 1ULL] = (uint8_t)((rodata[ro_off + 1ULL] & 0x0FU) | 0x10U);
                        simd_wr32(rodata + ro_off + 4ULL, (uint32_t)rel_imm);
                    } else {
                        size_t s0 = (size_t)dynstr_sh.sh_offset + (size_t)st_name;
                        size_t s_lim = (size_t)(dynstr_sh.sh_offset + dynstr_sh.sh_size);
                        if (s0 >= s_lim) {
                            free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
                            return -2;
                        }
                        size_t slen = 0;
                        while (s0 + slen < s_lim && elf[s0 + slen] != 0U) slen++;
                        uint32_t h = simd_murmur3_32(elf + s0, slen);
                        rodata[ro_off + 1ULL] = (uint8_t)(rodata[ro_off + 1ULL] & 0x0FU);
                        simd_wr32(rodata + ro_off + 4ULL, h);
                    }
                } else {
                    free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
                    return -2;
                }
            }
        }

        uint64_t rodata_vaddr = (lowest_addr >= 0x100000000ULL) ? lowest_addr : (0x100000000ULL + lowest_addr);
        uint64_t text_vaddr   = (text_rel_base >= 0x100000000ULL) ? text_rel_base : (0x100000000ULL + text_rel_base);
        uint64_t entry_off    = UINT64_MAX;
        if (e_entry >= text_vaddr) {
            entry_off = e_entry - text_vaddr;
        } else if (e_entry + 0x100000000ULL >= text_vaddr) {
            entry_off = (e_entry + 0x100000000ULL) - text_vaddr;
        }
        if ((entry_off & 7ULL) != 0ULL || entry_off >= text_sh.sh_size) {
            free(orig_regs); free(rodata); free(is_rel32); free(all_sh); free(ro_sh);
            return -2;
        }

        /* Match `Trjitt/CAbiExports.lean` (`compileElfUsing`) & mainnet `vasAdjust = true`:
         * contiguous 4096-byte stack frames (`enable_stack_frame_gaps = 0`) unless caller
         * explicitly requests legacy v0 frame gaps via `cfg->enable_stack_frame_gaps != 0`. */
        TrjittHostConfig local_cfg;
        if (cfg != NULL) {
            local_cfg = *cfg;
        } else {
            memset(&local_cfg, 0, sizeof(local_cfg));
            local_cfg.text_vaddr = text_vaddr;
            local_cfg.max_call_depth = 64U;
            local_cfg.stack_frame_size = 4096U;
            local_cfg.enable_stack_frame_gaps = 0U;
        }
        if (cfg == NULL) local_cfg.text_vaddr = text_vaddr;

        TrjittSimdProgram *prog = NULL;
        int64_t rc = trjitt_simd_compile_code(
            rodata + text_ro_off, text_sh.sh_size, entry_off / 8ULL, e_flags,
            &local_cfg, NULL, 0ULL, &prog);
        free(is_rel32);
        free(all_sh);
        free(ro_sh);
        if (rc != 0) {
            free(orig_regs);
            free(rodata);
            return rc;
        }
        /* Restore runtime call encoding (`pcHash`) inside mapped `.rodata` text slice
         * matching `Trjitt.ElfReloc.runtimeCallEncoding`. */
        for (uint64_t pc = 0; pc < num_slots; ) {
            uint8_t *pos = rodata + text_ro_off + pc * 8ULL;
            if (pos[0] == 0x18U) {
                pc += 2ULL;
                continue;
            }
            if (pos[0] == 0x85U) {
                uint8_t relocated_regs = pos[1];
                pos[1] = orig_regs[pc];
                if ((relocated_regs >> 4) == 1U) {
                    int64_t tgt = (int64_t)pc + 1LL + (int64_t)(int32_t)simd_rd32(pos + 4ULL);
                    if (tgt >= 0) {
                        uint64_t tgt_u64 = (uint64_t)tgt;
                        uint8_t le_pc[8];
                        simd_wr64(le_pc, tgt_u64);
                        simd_wr32(pos + 4ULL, simd_murmur3_32(le_pc, 8U));
                    }
                }
            }
            pc += 1ULL;
        }
        free(orig_regs);
        prog->rodata_owned = rodata;
        prog->rodata_len   = ro_len;
        prog->rodata_vaddr = rodata_vaddr;
        prog->text_vaddr   = text_vaddr;
        *out = prog;
        return 0;
    }

    /* Path 2: Strict SIMD-0189 sBPF v3 (or section-less) PT_LOAD ELF64 loader */
    if (e_phentsize < 56U || e_phoff + (uint64_t)e_phnum * e_phentsize > elf_len) {
        return -2;
    }
    const uint8_t *text_ptr = NULL, *ro_ptr = NULL;
    uint64_t text_len = 0ULL, text_vaddr = 0x100000000ULL;
    uint64_t ro_len = 0ULL, ro_vaddr = 0ULL;
    int found_text = 0;

    for (uint16_t i = 0; i < e_phnum; i++) {
        const uint8_t *ph = elf + e_phoff + (uint64_t)i * e_phentsize;
        uint32_t p_type  = simd_rd32(ph + 0);
        uint32_t p_flags = simd_rd32(ph + 4);
        uint64_t p_off   = simd_rd64(ph + 8);
        uint64_t p_vaddr = simd_rd64(ph + 16);
        uint64_t p_filesz = simd_rd64(ph + 32);
        if (p_type != 1U) continue; /* PT_LOAD */
        if (p_off > elf_len || p_filesz > elf_len - p_off) return -2;
        if (p_flags & 1U) { /* PF_X */
            if (found_text) return -2;
            found_text = 1;
            text_ptr   = elf + p_off;
            text_len   = p_filesz;
            text_vaddr = p_vaddr;
        } else {
            ro_ptr   = elf + p_off;
            ro_len   = p_filesz;
            ro_vaddr = p_vaddr;
        }
    }
    if (!found_text || text_len == 0ULL || (text_len & 7ULL) != 0ULL) return -2;
    if (e_entry < text_vaddr || (e_entry - text_vaddr) >= text_len ||
        ((e_entry - text_vaddr) & 7ULL) != 0ULL) {
        return -2;
    }

    TrjittHostConfig local_cfg;
    if (cfg != NULL) {
        local_cfg = *cfg;
    } else {
        memset(&local_cfg, 0, sizeof(local_cfg));
        local_cfg.text_vaddr = text_vaddr;
        local_cfg.max_call_depth = 64U;
        local_cfg.stack_frame_size = 4096U;
        local_cfg.enable_stack_frame_gaps = 0U;
    }

    TrjittSimdProgram *prog = NULL;
    int64_t rc = trjitt_simd_compile_code(
        text_ptr, text_len, (e_entry - text_vaddr) / 8ULL, e_flags,
        &local_cfg, ro_ptr, ro_len, &prog);
    if (rc != 0) return rc;
    prog->rodata_vaddr = ro_vaddr;
    prog->text_vaddr   = text_vaddr;
    *out = prog;
    return 0;
}

TRJITT_SIMD_API uint32_t trjitt_simd_program_version(const TrjittSimdProgram *prog) {
    return prog ? prog->sbpf_ver : 0U;
}
TRJITT_SIMD_API uint64_t trjitt_simd_program_entry_pc(const TrjittSimdProgram *prog) {
    return prog ? prog->entry_pc : 0ULL;
}
TRJITT_SIMD_API uint64_t trjitt_simd_program_num_slots(const TrjittSimdProgram *prog) {
    return prog ? prog->num_slots : 0ULL;
}
TRJITT_SIMD_API const uint8_t *trjitt_simd_program_rodata(const TrjittSimdProgram *prog, uint64_t *out_len) {
    if (out_len) *out_len = prog ? prog->rodata_len : 0ULL;
    return prog ? prog->rodata_owned : NULL;
}
TRJITT_SIMD_API uint64_t trjitt_simd_program_rodata_vaddr(const TrjittSimdProgram *prog) {
    return prog ? prog->rodata_vaddr : 0ULL;
}
TRJITT_SIMD_API uint64_t trjitt_simd_program_text_vaddr(const TrjittSimdProgram *prog) {
    return prog ? prog->text_vaddr : 0ULL;
}
TRJITT_SIMD_API void trjitt_simd_free(TrjittSimdProgram *prog) {
    if (!prog) return;
    free(prog->insns);
    free(prog->rodata_owned);
    free(prog);
}

/* ============================================================================
 * 5. Exact Per-Lane Guest Memory Translation + `64 B` Sparse-CoW Trap Helper
 * ============================================================================ */

static inline int simd_has_ext_regions(const TrjittNativeCtx *ctx) {
    return ctx->ext_regions_count > 0ULL &&
           ctx->ext_regions_ptr != NULL &&
           (uintptr_t)ctx->ext_regions_ptr != UINTPTR_MAX;
}

/* Locate `[vaddr, vaddr + width)` inside `ctx->ext_regions_ptr` (binary search when sorted). */
static const TrjittExtRegion *simd_find_ext_region(const TrjittNativeCtx *ctx,
                                                   uint64_t vaddr,
                                                   uint32_t width,
                                                   int *out_grow_or_cow) {
    *out_grow_or_cow = 0;
    if (!simd_has_ext_regions(ctx)) return NULL;
    const TrjittExtRegion *tbl = ctx->ext_regions_ptr;
    uint64_t n = ctx->ext_regions_count;

    /* Fast binary search on sorted `vm_addr` table */
    uint64_t lo = 0ULL, hi = n;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        if (tbl[mid].vm_addr <= vaddr) lo = mid + 1ULL;
        else hi = mid;
    }
    if (lo > 0ULL) {
        const TrjittExtRegion *r = &tbl[lo - 1ULL];
        uint64_t off = vaddr - r->vm_addr;
        if (off <= r->len && (uint64_t)width <= r->len - off) {
            return r;
        }
        if ((r->flags & (TRJITT_EXT_REGION_COW | TRJITT_EXT_REGION_GROWABLE |
                         TRJITT_EXT_REGION_LAZY_READ)) != 0U &&
            off < r->len + 10240ULL) {
            *out_grow_or_cow = 1;
        }
    }
    /* Conservative linear scan fallback if caller supplied unsorted test descriptors */
    for (uint64_t i = 0; i < n; i++) {
        const TrjittExtRegion *r = &tbl[i];
        if (vaddr >= r->vm_addr) {
            uint64_t off = vaddr - r->vm_addr;
            if (off <= r->len && (uint64_t)width <= r->len - off) return r;
        }
    }
    return NULL;
}

static inline uint64_t simd_read_host_le(const uint8_t *p, uint8_t width) {
    switch (width) {
        case 1: return (uint64_t)p[0];
        case 2: return (uint64_t)simd_rd16(p);
        case 4: return (uint64_t)simd_rd32(p);
        case 8: return simd_rd64(p);
        default: return 0ULL;
    }
}

static inline void simd_write_host_le(uint8_t *p, uint8_t width, uint64_t val) {
    switch (width) {
        case 1: p[0] = (uint8_t)val; break;
        case 2: simd_wr16(p, (uint16_t)val); break;
        case 4: simd_wr32(p, (uint32_t)val); break;
        case 8: simd_wr64(p, val); break;
        default: break;
    }
}

/* Translate guest load `[vaddr, vaddr + width)` matching `Trjitt.Sbpf.GuestMem.loadWithCfg`. */
static int simd_guest_load(const TrjittSimdProgram *prog,
                           const TrjittNativeCtx *ctx,
                           uint64_t vaddr,
                           uint8_t width,
                           uint64_t *out_val,
                           uint8_t *out_fault_kind) {
    /* 1. Stack (`0x200000000`) */
    if (vaddr >= SIMD_MM_STACK_START) {
        uint64_t off = vaddr - SIMD_MM_STACK_START;
        if (!prog->enable_stack_frame_gaps || prog->stack_frame_size == 0U) {
            if (ctx->stack_ptr && off <= ctx->stack_len && (uint64_t)width <= ctx->stack_len - off) {
                *out_val = simd_read_host_le(ctx->stack_ptr + off, width);
                return 1;
            }
        } else {
            uint64_t fsz = (uint64_t)prog->stack_frame_size;
            if (off < 2ULL * ctx->stack_len) {
                uint64_t fidx = off / fsz;
                uint64_t in_f = off % fsz;
                if ((fidx & 1ULL) != 0ULL || in_f + (uint64_t)width > fsz) {
                    *out_fault_kind = (uint8_t)TRJITT_FAULT_STACK_GAP_AV;
                    return 0;
                }
                uint64_t phys = (fidx >> 1) * fsz + in_f;
                if (ctx->stack_ptr && phys + (uint64_t)width <= ctx->stack_len) {
                    *out_val = simd_read_host_le(ctx->stack_ptr + phys, width);
                    return 1;
                }
            }
        }
    }
    /* 2. Input (`0x400000000`) */
    if (vaddr >= SIMD_MM_INPUT_START && ctx->input_ptr != NULL) {
        uint64_t off = vaddr - SIMD_MM_INPUT_START;
        if (off <= ctx->input_len && (uint64_t)width <= ctx->input_len - off) {
            *out_val = simd_read_host_le(ctx->input_ptr + off, width);
            return 1;
        }
    }
    /* 3. Heap (`0x300000000`) */
    if (vaddr >= SIMD_MM_HEAP_START && ctx->heap_ptr != NULL) {
        uint64_t off = vaddr - SIMD_MM_HEAP_START;
        if (off <= ctx->heap_len && (uint64_t)width <= ctx->heap_len - off) {
            *out_val = simd_read_host_le(ctx->heap_ptr + off, width);
            return 1;
        }
    }
    /* 4. Rodata (`0` in v3, `ctx->rodata_vaddr` in v0..v2) */
    uint64_t ro_base = (prog->sbpf_ver == 3U) ? 0ULL : ctx->rodata_vaddr;
    if (ctx->rodata_ptr != NULL && vaddr >= ro_base) {
        uint64_t off = vaddr - ro_base;
        if (off <= ctx->rodata_len && (uint64_t)width <= ctx->rodata_len - off) {
            *out_val = simd_read_host_le(ctx->rodata_ptr + off, width);
            return 1;
        }
    }
    /* 5. External direct-mapped / CoW / lazy-read subregions */
    for (int att = 0; att < 2; att++) {
        int grow_or_cow = 0;
        const TrjittExtRegion *er = simd_find_ext_region(ctx, vaddr, width, &grow_or_cow);
        if (er != NULL && er->host_ptr != NULL) {
            *out_val = simd_read_host_le(er->host_ptr + (vaddr - er->vm_addr), width);
            return 1;
        }
        /* Stitch unaligned multi-byte loads that straddle adjacent `64 B` Sparse-CoW subregions */
        if (width > 1U && simd_has_ext_regions(ctx)) {
            const TrjittExtRegion *er0 = simd_find_ext_region(ctx, vaddr, 1U, &grow_or_cow);
            if (er0 != NULL && er0->host_ptr != NULL) {
                uint64_t acc = 0ULL;
                int all_ok = 1;
                for (uint8_t b = 0U; b < width; b++) {
                    int gc_b = 0;
                    const TrjittExtRegion *erb = simd_find_ext_region(ctx, vaddr + (uint64_t)b, 1U, &gc_b);
                    if (erb == NULL || erb->host_ptr == NULL) {
                        all_ok = 0;
                        break;
                    }
                    acc |= (uint64_t)erb->host_ptr[(vaddr + (uint64_t)b) - erb->vm_addr] << (8U * b);
                }
                if (all_ok) {
                    *out_val = acc;
                    return 1;
                }
            }
        }
        if (att == 0 && simd_has_ext_regions(ctx) && ctx->syscall_trampoline != NULL) {
            const TrjittExtRegion *tbl = ctx->ext_regions_ptr;
            uint64_t n = ctx->ext_regions_count, lo = 0ULL, hi = n;
            while (lo < hi) {
                uint64_t mid = lo + ((hi - lo) >> 1);
                if (tbl[mid].vm_addr <= vaddr) lo = mid + 1ULL;
                else hi = mid;
            }
            if (lo > 0ULL && (tbl[lo - 1ULL].flags & TRJITT_EXT_REGION_LAZY_READ) != 0U) {
                TrjittNativeCtx *mctx = (TrjittNativeCtx *)(uintptr_t)ctx;
                mctx->fault_vaddr = vaddr;
                mctx->fault_len   = width;
                mctx->fault_kind  = TRJITT_FAULT_LOAD_AV;
                mctx->exit_code   = 0U;
                (void)mctx->syscall_trampoline(mctx);
                if (mctx->exit_code == 0U) continue;
            }
        }
        break;
    }
    *out_fault_kind = (uint8_t)TRJITT_FAULT_LOAD_AV;
    return 0;
}

/* Check whether all active lanes in `step_mask` resolve guest `vaddr` (`width` bytes)
 * to the exact same immutable/untouched host pointer inside `ext_regions_ptr`, enabling
 * 1 L1D load + vector broadcast (`_mm512_set1_epi64` / `_mm256_set1_epi64x`) across all lanes! */
static inline int simd_try_shared_ext_broadcast(TrjittNativeCtx * const *lanes,
                                                uint32_t step_mask,
                                                uint64_t vaddr,
                                                uint8_t width,
                                                uint64_t *out_val) {
    uint32_t first = (uint32_t)__builtin_ctz(step_mask);
    int gc = 0;
    const TrjittExtRegion *er0 = simd_find_ext_region(lanes[first], vaddr, width, &gc);
    if (er0 == NULL || er0->host_ptr == NULL) return 0;
    const uint8_t *hp0 = er0->host_ptr + (vaddr - er0->vm_addr);
    uint32_t rem = step_mask & (step_mask - 1U);
    while (rem) {
        uint32_t i = (uint32_t)__builtin_ctz(rem);
        rem &= rem - 1U;
        const TrjittExtRegion *eri = simd_find_ext_region(lanes[i], vaddr, width, &gc);
        if (eri == NULL || eri->host_ptr == NULL) return 0;
        if (eri->host_ptr + (vaddr - eri->vm_addr) != hp0) return 0;
    }
    *out_val = simd_read_host_le(hp0, width);
    return 1;
}

/* Translate & execute guest store `[vaddr, vaddr + width)` with `TRJITT_EXT_REGION_COW`
 * and `TRJITT_EXT_REGION_GROWABLE` host trap-and-retry matching `X64EmitOps.lean`. */
static int simd_guest_store(const TrjittSimdProgram *prog,
                            TrjittNativeCtx *ctx,
                            const uint64_t lane_regs[11],
                            int64_t *inout_cu,
                            uint64_t vaddr,
                            uint8_t width,
                            uint64_t val,
                            uint8_t *out_fault_kind) {
    /* 1. Stack (`0x200000000`) */
    if (vaddr >= SIMD_MM_STACK_START) {
        uint64_t off = vaddr - SIMD_MM_STACK_START;
        if (!prog->enable_stack_frame_gaps || prog->stack_frame_size == 0U) {
            if (ctx->stack_wptr && off <= ctx->stack_wlen && (uint64_t)width <= ctx->stack_wlen - off) {
                simd_write_host_le(ctx->stack_wptr + off, width, val);
                return 1;
            }
            if (ctx->stack_ptr && off <= ctx->stack_len && (uint64_t)width <= ctx->stack_len - off) {
                *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0; /* RO stack */
            }
        } else {
            uint64_t fsz = (uint64_t)prog->stack_frame_size;
            if (off < 2ULL * ctx->stack_len) {
                uint64_t fidx = off / fsz;
                uint64_t in_f = off % fsz;
                if ((fidx & 1ULL) != 0ULL || in_f + (uint64_t)width > fsz) {
                    *out_fault_kind = (uint8_t)TRJITT_FAULT_STACK_GAP_AV;
                    return 0;
                }
                uint64_t phys = (fidx >> 1) * fsz + in_f;
                if (ctx->stack_wptr && phys + (uint64_t)width <= ctx->stack_wlen) {
                    simd_write_host_le(ctx->stack_wptr + phys, width, val);
                    return 1;
                }
                *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0;
            }
        }
    }
    /* 2. Input (`0x400000000`) */
    if (vaddr >= SIMD_MM_INPUT_START && ctx->input_ptr != NULL) {
        uint64_t off = vaddr - SIMD_MM_INPUT_START;
        if (off <= ctx->input_len && (uint64_t)width <= ctx->input_len - off) {
            if (ctx->input_wptr != NULL && off <= ctx->input_wlen && (uint64_t)width <= ctx->input_wlen - off) {
                simd_write_host_le(ctx->input_wptr + off, width, val);
                return 1;
            }
            /* Past the store window the region table decides, as in native code. */
            if (!simd_has_ext_regions(ctx)) {
                *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0;
            }
        }
    }
    /* 3. Heap (`0x300000000`) */
    if (vaddr >= SIMD_MM_HEAP_START && ctx->heap_ptr != NULL) {
        uint64_t off = vaddr - SIMD_MM_HEAP_START;
        if (off <= ctx->heap_len && (uint64_t)width <= ctx->heap_len - off) {
            if (ctx->heap_wptr != NULL && off <= ctx->heap_wlen && (uint64_t)width <= ctx->heap_wlen - off) {
                simd_write_host_le(ctx->heap_wptr + off, width, val);
                return 1;
            }
            *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
            return 0;
        }
    }
    /* 4. Rodata writes always fault */
    uint64_t ro_base = (prog->sbpf_ver == 3U) ? 0ULL : ctx->rodata_vaddr;
    if (ctx->rodata_ptr != NULL && vaddr >= ro_base) {
        uint64_t off = vaddr - ro_base;
        if (off <= ctx->rodata_len && (uint64_t)width <= ctx->rodata_len - off) {
            *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
            return 0;
        }
    }
    /* 5. External direct-mapped / `64 B` Sparse-CoW subregions (with 1 COW trap + retry) */
    for (int attempt = 0; attempt < 2; attempt++) {
        int grow_or_cow = 0;
        const TrjittExtRegion *er = simd_find_ext_region(ctx, vaddr, width, &grow_or_cow);
        if (er != NULL) {
            if ((er->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) ==
                    TRJITT_EXT_REGION_WRITABLE &&
                er->host_ptr != NULL) {
                simd_write_host_le(er->host_ptr + (vaddr - er->vm_addr), width, val);
                return 1;
            }
            if (attempt == 0 && (er->flags & TRJITT_EXT_REGION_COW) != 0U &&
                ctx->syscall_trampoline != NULL) {
                grow_or_cow = 1;
            } else {
                break;
            }
        }
        if (attempt == 0 && grow_or_cow && ctx->syscall_trampoline != NULL) {
            memcpy(ctx->regs, lane_regs, 11U * sizeof(uint64_t));
            ctx->cu          = *inout_cu;
            ctx->fault_vaddr = vaddr;
            ctx->fault_len   = width;
            ctx->fault_kind  = TRJITT_FAULT_STORE_AV;
            ctx->exit_code   = 0U;
            (void)ctx->syscall_trampoline(ctx);
            *inout_cu = ctx->cu;
            if (ctx->exit_code != 0U) {
                *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                return 0;
            }
            /* Retry against upgraded `ext_regions_ptr` / `input_wptr` */
            if (vaddr >= SIMD_MM_INPUT_START && ctx->input_wptr != NULL) {
                uint64_t off = vaddr - SIMD_MM_INPUT_START;
                if (off <= ctx->input_wlen && (uint64_t)width <= ctx->input_wlen - off) {
                    simd_write_host_le(ctx->input_wptr + off, width, val);
                    return 1;
                }
            }
            continue;
        }
        break;
    }
    /* Stitch unaligned multi-byte stores straddling adjacent `64 B` Sparse-CoW subregions */
    if (width > 1U && simd_has_ext_regions(ctx)) {
        int gc0 = 0;
        const TrjittExtRegion *er0 = simd_find_ext_region(ctx, vaddr, 1U, &gc0);
        if (er0 != NULL || gc0) {
            /* Pre-verify / pre-upgrade both end bytes so partial stores never occur on AV */
            uint8_t *ptrs[8];
            for (uint8_t b = 0U; b < width; b++) {
                uint64_t bva = vaddr + (uint64_t)b;
                int ok_b = 0;
                for (int att = 0; att < 2; att++) {
                    int gcb = 0;
                    const TrjittExtRegion *erb = simd_find_ext_region(ctx, bva, 1U, &gcb);
                    if (erb != NULL &&
                        (erb->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) ==
                            TRJITT_EXT_REGION_WRITABLE &&
                        erb->host_ptr != NULL) {
                        ptrs[b] = erb->host_ptr + (bva - erb->vm_addr);
                        ok_b = 1;
                        break;
                    }
                    if (att == 0 &&
                        ((erb != NULL && (erb->flags & TRJITT_EXT_REGION_COW) != 0U) || gcb) &&
                        ctx->syscall_trampoline != NULL) {
                        memcpy(ctx->regs, lane_regs, 11U * sizeof(uint64_t));
                        ctx->cu          = *inout_cu;
                        ctx->fault_vaddr = bva;
                        ctx->fault_len   = 1U;
                        ctx->fault_kind  = TRJITT_FAULT_STORE_AV;
                        ctx->exit_code   = 0U;
                        (void)ctx->syscall_trampoline(ctx);
                        *inout_cu = ctx->cu;
                        if (ctx->exit_code != 0U) {
                            *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                            return 0;
                        }
                        continue;
                    }
                    break;
                }
                if (!ok_b) {
                    *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                    return 0;
                }
            }
            /* Re-fetch pointers after any CoW table rebuild and commit all `width` bytes */
            for (uint8_t b = 0U; b < width; b++) {
                int gcb = 0;
                uint64_t bva = vaddr + (uint64_t)b;
                const TrjittExtRegion *erb = simd_find_ext_region(ctx, bva, 1U, &gcb);
                if (erb == NULL || erb->host_ptr == NULL ||
                    (erb->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) !=
                        TRJITT_EXT_REGION_WRITABLE) {
                    *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
                    return 0;
                }
                ptrs[b] = erb->host_ptr + (bva - erb->vm_addr);
            }
            for (uint8_t b = 0U; b < width; b++) {
                *ptrs[b] = (uint8_t)((val >> (8U * b)) & 0xFFULL);
            }
            return 1;
        }
    }
    *out_fault_kind = (uint8_t)TRJITT_FAULT_STORE_AV;
    return 0;
}

/* ============================================================================
 * 6. Exact Scalar-Helper Arithmetic for Rare Ops (DIV/MOD/SDIV/UHMUL/ENDIAN)
 * ============================================================================ */

static inline uint64_t simd_eval_endian(uint8_t kind, uint64_t x) {
    switch (kind) {
        case SIMD_END_LE16: return x & 0xFFFFULL;
        case SIMD_END_LE32: return x & 0xFFFFFFFFULL;
        case SIMD_END_LE64: return x;
        case SIMD_END_BE16: return (uint64_t)__builtin_bswap16((uint16_t)x);
        case SIMD_END_BE32: return (uint64_t)__builtin_bswap32((uint32_t)x);
        case SIMD_END_BE64: return __builtin_bswap64(x);
        default: return x;
    }
}

static inline int simd_eval_div64(uint8_t subop, uint64_t a, uint64_t b,
                                  uint64_t *out_res, uint8_t *out_fk) {
    switch (subop) {
        case SIMD_ALU_DIV:
            if (b == 0ULL) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            *out_res = a / b;
            return 1;
        case SIMD_ALU_MOD:
            if (b == 0ULL) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            *out_res = a % b;
            return 1;
        case SIMD_ALU_SDIV:
            if (b == 0ULL) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            if (a == 0x8000000000000000ULL && b == 0xFFFFFFFFFFFFFFFFULL) {
                *out_fk = TRJITT_FAULT_DIV_OVERFLOW;
                return 0;
            }
            *out_res = (uint64_t)((int64_t)a / (int64_t)b);
            return 1;
        case SIMD_ALU_SMOD:
            if (b == 0ULL) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            if (a == 0x8000000000000000ULL && b == 0xFFFFFFFFFFFFFFFFULL) {
                *out_fk = TRJITT_FAULT_DIV_OVERFLOW;
                return 0;
            }
            *out_res = (uint64_t)((int64_t)a % (int64_t)b);
            return 1;
        case SIMD_ALU_UHMUL:
            *out_res = (uint64_t)(((__uint128_t)a * (__uint128_t)b) >> 64);
            return 1;
        case SIMD_ALU_SHMUL:
            *out_res = (uint64_t)(((__int128)(int64_t)a * (__int128)(int64_t)b) >> 64);
            return 1;
        default:
            return 0;
    }
}

static inline int simd_eval_div32(uint8_t subop, uint64_t a, uint64_t b,
                                  uint64_t *out_res, uint8_t *out_fk) {
    uint32_t a32 = (uint32_t)a;
    uint32_t b32 = (uint32_t)b;
    switch (subop) {
        case SIMD_ALU_DIV:
            if (b32 == 0U) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            *out_res = (uint64_t)(a32 / b32);
            return 1;
        case SIMD_ALU_MOD:
            if (b32 == 0U) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            *out_res = (uint64_t)(a32 % b32);
            return 1;
        case SIMD_ALU_SDIV:
            if (b32 == 0U) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            if (a32 == 0x80000000U && b32 == 0xFFFFFFFFU) {
                *out_fk = TRJITT_FAULT_DIV_OVERFLOW;
                return 0;
            }
            *out_res = (uint64_t)(uint32_t)((int32_t)a32 / (int32_t)b32);
            return 1;
        case SIMD_ALU_SMOD:
            if (b32 == 0U) { *out_fk = TRJITT_FAULT_DIV_BY_ZERO; return 0; }
            if (a32 == 0x80000000U && b32 == 0xFFFFFFFFU) {
                *out_fk = TRJITT_FAULT_DIV_OVERFLOW;
                return 0;
            }
            *out_res = (uint64_t)(uint32_t)((int32_t)a32 % (int32_t)b32);
            return 1;
        default:
            return 0;
    }
}

static inline int simd_eval_cond64(uint8_t cond, uint64_t a, uint64_t b) {
    switch (cond) {
        case SIMD_COND_EQ:  return a == b;
        case SIMD_COND_GT:  return a > b;
        case SIMD_COND_GE:  return a >= b;
        case SIMD_COND_SET: return (a & b) != 0ULL;
        case SIMD_COND_NE:  return a != b;
        case SIMD_COND_SGT: return (int64_t)a > (int64_t)b;
        case SIMD_COND_SGE: return (int64_t)a >= (int64_t)b;
        case SIMD_COND_LT:  return a < b;
        case SIMD_COND_LE:  return a <= b;
        case SIMD_COND_SLT: return (int64_t)a < (int64_t)b;
        case SIMD_COND_SLE: return (int64_t)a <= (int64_t)b;
        default: return 0;
    }
}

static inline int simd_eval_cond32(uint8_t cond, uint64_t a, uint64_t b) {
    uint32_t a32 = (uint32_t)a;
    uint32_t b32 = (uint32_t)b;
    switch (cond) {
        case SIMD_COND_EQ:  return a32 == b32;
        case SIMD_COND_GT:  return a32 > b32;
        case SIMD_COND_GE:  return a32 >= b32;
        case SIMD_COND_SET: return (a32 & b32) != 0U;
        case SIMD_COND_NE:  return a32 != b32;
        case SIMD_COND_SGT: return (int32_t)a32 > (int32_t)b32;
        case SIMD_COND_SGE: return (int32_t)a32 >= (int32_t)b32;
        case SIMD_COND_LT:  return a32 < b32;
        case SIMD_COND_LE:  return a32 <= b32;
        case SIMD_COND_SLT: return (int32_t)a32 < (int32_t)b32;
        case SIMD_COND_SLE: return (int32_t)a32 <= (int32_t)b32;
        default: return 0;
    }
}

/* ============================================================================
 * 7. Zen 5 8-Lane `AVX-512` (`__m512i` ZMM, `__mmask8`) Lockstep Kernel
 * ============================================================================ */

#if defined(__x86_64__) || defined(_M_X64)

__attribute__((target("avx512f,avx512dq,avx512bw,avx512vl")))
static void simd_run_chunk_avx512(const TrjittSimdProgram *prog,
                                  TrjittNativeCtx * const *lanes,
                                  uint32_t n_lanes,
                                  TrjittSimdStats *st) {
    const TrjittSimdInsn * const insns = prog->insns;
    const uint64_t num_slots = prog->num_slots;
    const uint32_t ver = prog->sbpf_ver;
    const int swap_sub = simd_ver_swap_sub_imm(ver);
    const int explicit_sext = simd_ver_explicit_sext(ver);

    /* SoA register file: r[0..10] held in 512-bit ZMM vectors (`8 x uint64_t`) */
    __m512i r[11];
    uint64_t r_stage[11][8] __attribute__((aligned(64)));
    int64_t  cu_stage[8]    __attribute__((aligned(64)));
    uint64_t pc[8]          __attribute__((aligned(64)));
    uint32_t depth[8];
    TrjittSimdFrame frames[8][TRJITT_SIMD_MAX_CALL_DEPTH];

    memset(r_stage, 0, sizeof(r_stage));
    memset(cu_stage, 0, sizeof(cu_stage));
    memset(pc, 0, sizeof(pc));
    memset(depth, 0, sizeof(depth));

    __mmask8 active = (__mmask8)((1U << n_lanes) - 1U);
    for (uint32_t i = 0; i < n_lanes; i++) {
        TrjittNativeCtx *c = lanes[i];
        c->exit_code   = 0U;
        c->fault_vaddr = 0ULL;
        c->fault_len   = 0U;
        c->fault_kind  = TRJITT_FAULT_NONE;
        c->halt_pc     = prog->entry_pc;
        for (uint32_t reg = 0; reg < 11U; reg++) {
            r_stage[reg][i] = c->regs[reg];
        }
        cu_stage[i] = c->cu;
        pc[i]       = prog->entry_pc;
    }
    for (uint32_t reg = 0; reg < 11U; reg++) {
        r[reg] = _mm512_load_si512((const __m512i *)r_stage[reg]);
    }
    __m512i cu = _mm512_load_si512((const __m512i *)cu_stage);
    const __m512i v_zero  = _mm512_setzero_si512();
    const __m512i v_one   = _mm512_set1_epi64(1LL);
    const __m512i v_sh63  = _mm512_set1_epi64(63LL);
    const __m512i v_sh31  = _mm512_set1_epi64(31LL);
    const __m512i v_u32m  = _mm512_set1_epi64(0xFFFFFFFFLL);

    /* Shared rodata check for 1-load-serves-8-lanes L1D broadcasts */
    const uint8_t *shared_ro_ptr = lanes[0]->rodata_ptr;
    const uint64_t shared_ro_len = lanes[0]->rodata_len;
    const uint64_t shared_ro_va  = (ver == 3U) ? 0ULL : lanes[0]->rodata_vaddr;
    int all_share_ro = (shared_ro_ptr != NULL);
    for (uint32_t i = 1; i < n_lanes && all_share_ro; i++) {
        if (lanes[i]->rodata_ptr != shared_ro_ptr ||
            lanes[i]->rodata_len != shared_ro_len ||
            (ver != 3U && lanes[i]->rodata_vaddr != shared_ro_va)) {
            all_share_ro = 0;
        }
    }

    uint64_t vec_ticks = 0, uni_ticks = 0, div_ticks = 0, retired = 0, bcasts = 0, syscalls = 0;

    while (active != 0U) {
        /* 1. Check OOC (`cu <= 0`) across all active lanes in 1 AVX-512 compare */
        __mmask8 ooc_mask = _mm512_mask_cmple_epi64_mask(active, cu, v_zero);
        if (__builtin_expect(ooc_mask != 0U, 0)) {
            _mm512_store_si512((__m512i *)cu_stage, cu);
            uint32_t m = (uint32_t)ooc_mask;
            while (m) {
                uint32_t i = (uint32_t)__builtin_ctz(m);
                m &= m - 1U;
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OOC;
                lanes[i]->halt_pc   = pc[i];
                lanes[i]->cu        = cu_stage[i];
            }
            active = (__mmask8)(active & ~ooc_mask);
            if (active == 0U) break;
        }

        /* 2. Leader selection: deepest active call frame, then `subgroupMin(pc)`
         *    so helper calls & forward branches reconverge into 8-wide lockstep! */
        uint32_t max_d = 0U;
        uint64_t exec_pc = UINT64_MAX;
        uint32_t am = (uint32_t)active;
        while (am) {
            uint32_t i = (uint32_t)__builtin_ctz(am);
            am &= am - 1U;
            if (depth[i] > max_d) {
                max_d   = depth[i];
                exec_pc = pc[i];
            } else if (depth[i] == max_d && pc[i] < exec_pc) {
                exec_pc = pc[i];
            }
        }

        __mmask8 step_mask = 0U;
        am = (uint32_t)active;
        while (am) {
            uint32_t i = (uint32_t)__builtin_ctz(am);
            am &= am - 1U;
            if (depth[i] == max_d && pc[i] == exec_pc) {
                step_mask = (__mmask8)(step_mask | (1U << i));
            }
        }

        if (__builtin_expect(exec_pc >= num_slots, 0)) {
            cu = _mm512_mask_sub_epi64(cu, step_mask, cu, v_one);
            _mm512_store_si512((__m512i *)cu_stage, cu);
            uint32_t m = (uint32_t)step_mask;
            while (m) {
                uint32_t i = (uint32_t)__builtin_ctz(m);
                m &= m - 1U;
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OVERRUN;
                lanes[i]->halt_pc   = exec_pc;
                lanes[i]->cu        = cu_stage[i];
            }
            vec_ticks++;
            retired += (uint64_t)__builtin_popcount((uint32_t)step_mask);
            active = (__mmask8)(active & ~step_mask);
            continue;
        }

        /* Execute 1 or more straight-line instructions when `step_mask == active`! */
        const int is_uniform = (step_mask == active);
        uint32_t burst_left = 1U;
        if (is_uniform) {
            uint16_t rem = insns[exec_pc].bb_rem;
            if (rem > 1U) {
                /* Fast vector reduction for `min_cu` across active lanes */
                int64_t min_cu;
                if (active == 0xFFU) {
                    min_cu = _mm512_reduce_min_epi64(cu);
                } else {
                    __m512i padded = _mm512_mask_mov_epi64(_mm512_set1_epi64(INT64_MAX), active, cu);
                    min_cu = _mm512_reduce_min_epi64(padded);
                }
                if (min_cu > 1) {
                    burst_left = ((int64_t)rem < min_cu) ? (uint32_t)rem : (uint32_t)min_cu;
                }
            }
        }

        do {
            const TrjittSimdInsn *ins = &insns[exec_pc];
            vec_ticks++;
            if (step_mask == active) uni_ticks++; else div_ticks++;
            retired += (uint64_t)__builtin_popcount((uint32_t)step_mask);

            /* Deduct 1 CU across active `step_mask` lanes */
            cu = _mm512_mask_sub_epi64(cu, step_mask, cu, v_one);
            const uint8_t dst = ins->dst;
            const uint8_t src = ins->src;

            switch ((TrjittSimdKind)ins->kind) {
                case SIMD_OP_ALU64_IMM:
                case SIMD_OP_ALU64_REG: {
                    const int is_imm = (ins->kind == SIMD_OP_ALU64_IMM);
                    __m512i a = r[dst];
                    __m512i b = is_imm ? _mm512_set1_epi64((int64_t)ins->imm64) : r[src];
                    switch ((TrjittSimdAluOp)ins->subop) {
                        case SIMD_ALU_ADD:
                            r[dst] = _mm512_mask_add_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_SUB:
                            r[dst] = (is_imm && swap_sub)
                                         ? _mm512_mask_sub_epi64(a, step_mask, b, a)
                                         : _mm512_mask_sub_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_MUL:
                            r[dst] = _mm512_mask_mullo_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_OR:
                        case SIMD_ALU_HOR64:
                            r[dst] = _mm512_mask_or_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_AND:
                            r[dst] = _mm512_mask_and_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_XOR:
                            r[dst] = _mm512_mask_xor_epi64(a, step_mask, a, b);
                            break;
                        case SIMD_ALU_MOV:
                            r[dst] = _mm512_mask_mov_epi64(a, step_mask, b);
                            break;
                        case SIMD_ALU_NEG:
                            r[dst] = _mm512_mask_sub_epi64(a, step_mask, v_zero, a);
                            break;
                        case SIMD_ALU_LSH:
                            r[dst] = _mm512_mask_sllv_epi64(a, step_mask, a, _mm512_and_epi64(b, v_sh63));
                            break;
                        case SIMD_ALU_RSH:
                            r[dst] = _mm512_mask_srlv_epi64(a, step_mask, a, _mm512_and_epi64(b, v_sh63));
                            break;
                        case SIMD_ALU_ARSH:
                            r[dst] = _mm512_mask_srav_epi64(a, step_mask, a, _mm512_and_epi64(b, v_sh63));
                            break;
                        default: {
                            uint64_t av[8] __attribute__((aligned(64)));
                            uint64_t bv[8] __attribute__((aligned(64)));
                            _mm512_store_si512((__m512i *)av, a);
                            _mm512_store_si512((__m512i *)bv, b);
                            _mm512_store_si512((__m512i *)cu_stage, cu);
                            __mmask8 trap = 0U;
                            uint32_t m = (uint32_t)step_mask;
                            while (m) {
                                uint32_t i = (uint32_t)__builtin_ctz(m);
                                m &= m - 1U;
                                uint64_t res = 0ULL;
                                uint8_t fk = 0U;
                                if (simd_eval_div64(ins->subop, av[i], bv[i], &res, &fk)) {
                                    av[i] = res;
                                } else {
                                    trap = (__mmask8)(trap | (1U << i));
                                    lanes[i]->exit_code  = TRJITT_HOST_EXIT_DIV_ZERO;
                                    lanes[i]->fault_kind = fk;
                                    lanes[i]->halt_pc    = exec_pc;
                                    lanes[i]->cu         = cu_stage[i];
                                }
                            }
                            r[dst] = _mm512_load_si512((const __m512i *)av);
                            if (trap != 0U) {
                                step_mask = (__mmask8)(step_mask & ~trap);
                                active    = (__mmask8)(active & ~trap);
                                burst_left = 1U;
                            }
                            break;
                        }
                    }
                    uint32_t m = (uint32_t)step_mask;
                    while (m) { uint32_t i = (uint32_t)__builtin_ctz(m); m &= m - 1U; pc[i] = exec_pc + 1ULL; }
                    exec_pc += 1ULL;
                    break;
                }

                case SIMD_OP_ALU32_IMM:
                case SIMD_OP_ALU32_REG: {
                    const int is_imm = (ins->kind == SIMD_OP_ALU32_IMM);
                    __m512i a = _mm512_and_epi64(r[dst], v_u32m);
                    __m512i b = _mm512_and_epi64(
                        is_imm ? _mm512_set1_epi64((int64_t)(uint32_t)ins->imm32) : r[src],
                        v_u32m);
                    __m512i res = r[dst];
                    int handled_vec = 1;
                    int sext_res = 0;

                    switch ((TrjittSimdAluOp)ins->subop) {
                        case SIMD_ALU_ADD:
                            res = _mm512_and_epi64(_mm512_add_epi32(a, b), v_u32m);
                            sext_res = !explicit_sext;
                            break;
                        case SIMD_ALU_SUB:
                            res = _mm512_and_epi64(
                                (is_imm && swap_sub) ? _mm512_sub_epi32(b, a) : _mm512_sub_epi32(a, b),
                                v_u32m);
                            sext_res = !explicit_sext;
                            break;
                        case SIMD_ALU_MUL:
                            res = _mm512_and_epi64(_mm512_mullo_epi32(a, b), v_u32m);
                            sext_res = !simd_ver_enable_pqr(ver);
                            break;
                        case SIMD_ALU_OR:  res = _mm512_or_epi64(a, b); break;
                        case SIMD_ALU_AND: res = _mm512_and_epi64(a, b); break;
                        case SIMD_ALU_XOR: res = _mm512_xor_epi64(a, b); break;
                        case SIMD_ALU_MOV:
                            res = b;
                            sext_res = (!is_imm && explicit_sext);
                            break;
                        case SIMD_ALU_NEG:
                            res = _mm512_and_epi64(_mm512_sub_epi32(v_zero, a), v_u32m);
                            break;
                        case SIMD_ALU_LSH:
                            res = _mm512_and_epi64(_mm512_sllv_epi32(a, _mm512_and_epi64(b, v_sh31)), v_u32m);
                            break;
                        case SIMD_ALU_RSH:
                            res = _mm512_and_epi64(_mm512_srlv_epi32(a, _mm512_and_epi64(b, v_sh31)), v_u32m);
                            break;
                        case SIMD_ALU_ARSH:
                            res = _mm512_and_epi64(_mm512_srav_epi32(a, _mm512_and_epi64(b, v_sh31)), v_u32m);
                            break;
                        default:
                            handled_vec = 0;
                            break;
                    }
                    if (handled_vec) {
                        if (sext_res) {
                            /* Sign-extend low 32 bits in each 64-bit lane: `(res << 32) >>a 32` */
                            res = _mm512_srai_epi64(_mm512_slli_epi64(res, 32), 32);
                        }
                        r[dst] = _mm512_mask_mov_epi64(r[dst], step_mask, res);
                    } else {
                        uint64_t av[8] __attribute__((aligned(64)));
                        uint64_t bv[8] __attribute__((aligned(64)));
                        _mm512_store_si512((__m512i *)av, r[dst]);
                        _mm512_store_si512((__m512i *)bv, b);
                        _mm512_store_si512((__m512i *)cu_stage, cu);
                        __mmask8 trap = 0U;
                        uint32_t m = (uint32_t)step_mask;
                        while (m) {
                            uint32_t i = (uint32_t)__builtin_ctz(m);
                            m &= m - 1U;
                            uint64_t q = 0ULL;
                            uint8_t fk = 0U;
                            if (simd_eval_div32(ins->subop, av[i], bv[i], &q, &fk)) {
                                av[i] = q;
                            } else {
                                trap = (__mmask8)(trap | (1U << i));
                                lanes[i]->exit_code  = TRJITT_HOST_EXIT_DIV_ZERO;
                                lanes[i]->fault_kind = fk;
                                lanes[i]->halt_pc    = exec_pc;
                                lanes[i]->cu         = cu_stage[i];
                            }
                        }
                        r[dst] = _mm512_load_si512((const __m512i *)av);
                        if (trap != 0U) {
                            step_mask = (__mmask8)(step_mask & ~trap);
                            active    = (__mmask8)(active & ~trap);
                            burst_left = 1U;
                        }
                    }
                    uint32_t m = (uint32_t)step_mask;
                    while (m) { uint32_t i = (uint32_t)__builtin_ctz(m); m &= m - 1U; pc[i] = exec_pc + 1ULL; }
                    exec_pc += 1ULL;
                    break;
                }

                case SIMD_OP_LDDW: {
                    r[dst] = _mm512_mask_mov_epi64(r[dst], step_mask, _mm512_set1_epi64((int64_t)ins->imm64));
                    uint32_t m = (uint32_t)step_mask;
                    while (m) { uint32_t i = (uint32_t)__builtin_ctz(m); m &= m - 1U; pc[i] = exec_pc + 2ULL; }
                    exec_pc += 2ULL;
                    break;
                }

                case SIMD_OP_ENDIAN: {
                    uint64_t dv[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)dv, r[dst]);
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        dv[i] = simd_eval_endian(ins->subop, dv[i]);
                        pc[i] = exec_pc + 1ULL;
                    }
                    r[dst] = _mm512_load_si512((const __m512i *)dv);
                    exec_pc += 1ULL;
                    break;
                }

                case SIMD_OP_LDX: {
                    const uint8_t width = ins->subop;
                    __m512i vaddr_vec = _mm512_add_epi64(r[src], _mm512_set1_epi64((int64_t)ins->off));
                    uint64_t va[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)va, vaddr_vec);

                    /* Fast 1-L1D-load-serves-8-lanes broadcast when all active lanes read same `.rodata`
                     * or shared `SimBankSnapshot` pool/mint/sysvar `TrjittExtRegion` address! */
                    uint32_t first_lane = (uint32_t)__builtin_ctz((uint32_t)step_mask);
                    uint64_t v0 = va[first_lane];
                    if (__builtin_popcount((uint32_t)step_mask) > 1 &&
                        _mm512_mask_cmpeq_epi64_mask(step_mask, vaddr_vec, _mm512_set1_epi64((int64_t)v0)) == step_mask) {
                        uint64_t bval = 0ULL;
                        int did_bcast = 0;
                        if (all_share_ro &&
                            v0 >= shared_ro_va && (v0 - shared_ro_va) <= shared_ro_len &&
                            (uint64_t)width <= shared_ro_len - (v0 - shared_ro_va)) {
                            bval = simd_read_host_le(shared_ro_ptr + (v0 - shared_ro_va), width);
                            did_bcast = 1;
                        } else if (v0 >= SIMD_MM_INPUT_START &&
                                   simd_try_shared_ext_broadcast(lanes, (uint32_t)step_mask, v0, width, &bval)) {
                            did_bcast = 1;
                        }
                        if (did_bcast) {
                            r[dst] = _mm512_mask_mov_epi64(r[dst], step_mask, _mm512_set1_epi64((int64_t)bval));
                            bcasts++;
                            uint32_t m = (uint32_t)step_mask;
                            while (m) { uint32_t i = (uint32_t)__builtin_ctz(m); m &= m - 1U; pc[i] = exec_pc + 1ULL; }
                            exec_pc += 1ULL;
                            break;
                        }
                    }

                    uint64_t dv[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)dv, r[dst]);
                    __mmask8 trap = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        if (!prog->enable_stack_frame_gaps && va[i] >= SIMD_MM_STACK_START) {
                            uint64_t off = va[i] - SIMD_MM_STACK_START;
                            const TrjittNativeCtx *c = lanes[i];
                            if (c->stack_ptr && off <= c->stack_len && (uint64_t)width <= c->stack_len - off) {
                                dv[i] = simd_read_host_le(c->stack_ptr + off, width);
                                pc[i] = exec_pc + 1ULL;
                                continue;
                            }
                        }
                        uint64_t val = 0ULL;
                        uint8_t fk = 0U;
                        if (simd_guest_load(prog, lanes[i], va[i], width, &val, &fk)) {
                            dv[i] = val;
                            pc[i] = exec_pc + 1ULL;
                        } else {
                            trap = (__mmask8)(trap | (1U << i));
                            _mm512_store_si512((__m512i *)cu_stage, cu);
                            lanes[i]->exit_code   = TRJITT_HOST_EXIT_ACCESS_VIOL;
                            lanes[i]->fault_vaddr = va[i];
                            lanes[i]->fault_len   = width;
                            lanes[i]->fault_kind  = fk;
                            lanes[i]->halt_pc     = exec_pc;
                            lanes[i]->cu          = cu_stage[i];
                        }
                    }
                    r[dst] = _mm512_load_si512((const __m512i *)dv);
                    if (trap != 0U) {
                        step_mask = (__mmask8)(step_mask & ~trap);
                        active    = (__mmask8)(active & ~trap);
                        burst_left = 1U;
                    }
                    exec_pc += 1ULL;
                    break;
                }

                case SIMD_OP_STX:
                case SIMD_OP_ST_IMM: {
                    const uint8_t width = ins->subop;
                    const int is_imm = (ins->kind == SIMD_OP_ST_IMM);
                    __m512i vaddr_vec = _mm512_add_epi64(r[dst], _mm512_set1_epi64((int64_t)ins->off));
                    __m512i val_vec   = is_imm ? _mm512_set1_epi64((int64_t)ins->imm64) : r[src];
                    uint64_t va[8] __attribute__((aligned(64)));
                    uint64_t vv[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)va, vaddr_vec);
                    _mm512_store_si512((__m512i *)vv, val_vec);

                    int stages_synced = 0;
                    __mmask8 trap = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        /* Fast stack-store path (no COW callback or `cu_stage` spill needed!) */
                        if (!prog->enable_stack_frame_gaps && va[i] >= SIMD_MM_STACK_START) {
                            uint64_t off = va[i] - SIMD_MM_STACK_START;
                            TrjittNativeCtx *c = lanes[i];
                            if (c->stack_wptr && off <= c->stack_wlen && (uint64_t)width <= c->stack_wlen - off) {
                                simd_write_host_le(c->stack_wptr + off, width, vv[i]);
                                pc[i] = exec_pc + 1ULL;
                                continue;
                            }
                        }
                        if (!stages_synced) {
                            _mm512_store_si512((__m512i *)cu_stage, cu);
                            for (uint32_t reg = 0; reg < 11U; reg++) {
                                _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
                            }
                            stages_synced = 1;
                        }
                        uint64_t lregs[11];
                        for (uint32_t reg = 0; reg < 11U; reg++) lregs[reg] = r_stage[reg][i];
                        uint8_t fk = 0U;
                        if (simd_guest_store(prog, lanes[i], lregs, &cu_stage[i], va[i], width, vv[i], &fk)) {
                            pc[i] = exec_pc + 1ULL;
                        } else {
                            trap = (__mmask8)(trap | (1U << i));
                            if (lanes[i]->exit_code == 0U) {
                                lanes[i]->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                            }
                            lanes[i]->fault_vaddr = va[i];
                            lanes[i]->fault_len   = width;
                            lanes[i]->fault_kind  = fk;
                            lanes[i]->halt_pc     = exec_pc;
                            lanes[i]->cu          = cu_stage[i];
                        }
                    }
                    if (stages_synced) {
                        cu = _mm512_load_si512((const __m512i *)cu_stage);
                        burst_left = 1U;
                    }
                    if (trap != 0U) {
                        step_mask = (__mmask8)(step_mask & ~trap);
                        active    = (__mmask8)(active & ~trap);
                        burst_left = 1U;
                    }
                    exec_pc += 1ULL;
                    break;
                }

                case SIMD_OP_JA: {
                    uint64_t tgt = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                    uint32_t m = (uint32_t)step_mask;
                    while (m) { uint32_t i = (uint32_t)__builtin_ctz(m); m &= m - 1U; pc[i] = tgt; }
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_JCC64_IMM:
                case SIMD_OP_JCC64_REG: {
                    __m512i a = r[dst];
                    __m512i b = (ins->kind == SIMD_OP_JCC64_IMM)
                                    ? _mm512_set1_epi64((int64_t)ins->imm64) : r[src];
                    __mmask8 taken = 0U;
                    switch ((TrjittSimdCond)ins->subop) {
                        case SIMD_COND_EQ:  taken = _mm512_mask_cmp_epu64_mask(step_mask, a, b, _MM_CMPINT_EQ); break;
                        case SIMD_COND_NE:  taken = _mm512_mask_cmp_epu64_mask(step_mask, a, b, _MM_CMPINT_NE); break;
                        case SIMD_COND_GT:  taken = _mm512_mask_cmp_epu64_mask(step_mask, b, a, _MM_CMPINT_LT); break;
                        case SIMD_COND_GE:  taken = _mm512_mask_cmp_epu64_mask(step_mask, b, a, _MM_CMPINT_LE); break;
                        case SIMD_COND_LT:  taken = _mm512_mask_cmp_epu64_mask(step_mask, a, b, _MM_CMPINT_LT); break;
                        case SIMD_COND_LE:  taken = _mm512_mask_cmp_epu64_mask(step_mask, a, b, _MM_CMPINT_LE); break;
                        case SIMD_COND_SGT: taken = _mm512_mask_cmp_epi64_mask(step_mask, b, a, _MM_CMPINT_LT); break;
                        case SIMD_COND_SGE: taken = _mm512_mask_cmp_epi64_mask(step_mask, b, a, _MM_CMPINT_LE); break;
                        case SIMD_COND_SLT: taken = _mm512_mask_cmp_epi64_mask(step_mask, a, b, _MM_CMPINT_LT); break;
                        case SIMD_COND_SLE: taken = _mm512_mask_cmp_epi64_mask(step_mask, a, b, _MM_CMPINT_LE); break;
                        case SIMD_COND_SET: taken = _mm512_mask_test_epi64_mask(step_mask, a, b); break;
                    }
                    uint64_t t_pc = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                    uint64_t f_pc = exec_pc + 1ULL;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        pc[i] = ((taken >> i) & 1U) ? t_pc : f_pc;
                    }
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_JCC32_IMM:
                case SIMD_OP_JCC32_REG: {
                    uint64_t av[8] __attribute__((aligned(64)));
                    uint64_t bv[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)av, r[dst]);
                    if (ins->kind == SIMD_OP_JCC32_REG) {
                        _mm512_store_si512((__m512i *)bv, r[src]);
                    }
                    uint64_t t_pc = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                    uint64_t f_pc = exec_pc + 1ULL;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        uint64_t rhs = (ins->kind == SIMD_OP_JCC32_IMM) ? ins->imm64 : bv[i];
                        pc[i] = simd_eval_cond32(ins->subop, av[i], rhs) ? t_pc : f_pc;
                    }
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_CALL_IMM: {
                    uint64_t tgt = (uint64_t)ins->hash;
                    if (tgt >= num_slots || insns[tgt].kind == SIMD_OP_LDDW_HI) {
                        _mm512_store_si512((__m512i *)cu_stage, cu);
                        uint32_t m = (uint32_t)step_mask;
                        while (m) {
                            uint32_t i = (uint32_t)__builtin_ctz(m);
                            m &= m - 1U;
                            lanes[i]->exit_code  = TRJITT_HOST_EXIT_INVALID_CALL;
                            lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                            lanes[i]->halt_pc    = exec_pc;
                            lanes[i]->cu         = cu_stage[i];
                        }
                        active = (__mmask8)(active & ~step_mask);
                        burst_left = 1U;
                        break;
                    }
                    for (uint32_t reg = 6U; reg <= 10U; reg++) {
                        _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
                    }
                    _mm512_store_si512((__m512i *)cu_stage, cu);
                    __mmask8 trap = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        if (depth[i] + 1U >= prog->max_call_depth ||
                            depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                            trap = (__mmask8)(trap | (1U << i));
                            lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                            lanes[i]->halt_pc   = exec_pc;
                            lanes[i]->cu        = cu_stage[i];
                        } else {
                            TrjittSimdFrame *f = &frames[i][depth[i]++];
                            f->saved_r6  = r_stage[6][i];
                            f->saved_r7  = r_stage[7][i];
                            f->saved_r8  = r_stage[8][i];
                            f->saved_r9  = r_stage[9][i];
                            f->saved_r10 = r_stage[10][i];
                            f->return_pc = (uint32_t)(exec_pc + 1ULL);
                            r_stage[10][i] += prog->frame_bump;
                            pc[i] = tgt;
                        }
                    }
                    r[10] = _mm512_load_si512((const __m512i *)r_stage[10]);
                    active = (__mmask8)(active & ~trap);
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_CALL_REG: {
                    uint64_t tv[8] __attribute__((aligned(64)));
                    _mm512_store_si512((__m512i *)tv, r[src]);
                    for (uint32_t reg = 6U; reg <= 10U; reg++) {
                        _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
                    }
                    _mm512_store_si512((__m512i *)cu_stage, cu);
                    __mmask8 trap = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        if (depth[i] + 1U >= prog->max_call_depth ||
                            depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                            trap = (__mmask8)(trap | (1U << i));
                            lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                            lanes[i]->halt_pc   = exec_pc;
                            lanes[i]->cu        = cu_stage[i];
                            continue;
                        }
                        uint64_t vaddr = tv[i];
                        if (vaddr < prog->text_vaddr) {
                            trap = (__mmask8)(trap | (1U << i));
                            lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                            lanes[i]->halt_pc   = exec_pc;
                            lanes[i]->cu        = cu_stage[i];
                            continue;
                        }
                        uint64_t tgt = (vaddr - prog->text_vaddr) / 8ULL;
                        if (tgt >= num_slots) {
                            trap = (__mmask8)(trap | (1U << i));
                            lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                            lanes[i]->halt_pc   = exec_pc;
                            lanes[i]->cu        = cu_stage[i];
                            continue;
                        }
                        TrjittSimdFrame *f = &frames[i][depth[i]++];
                        f->saved_r6  = r_stage[6][i];
                        f->saved_r7  = r_stage[7][i];
                        f->saved_r8  = r_stage[8][i];
                        f->saved_r9  = r_stage[9][i];
                        f->saved_r10 = r_stage[10][i];
                        f->return_pc = (uint32_t)(exec_pc + 1ULL);
                        r_stage[10][i] += prog->frame_bump;
                        pc[i] = tgt;
                    }
                    r[10] = _mm512_load_si512((const __m512i *)r_stage[10]);
                    active = (__mmask8)(active & ~trap);
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_CALL_SYS: {
                    for (uint32_t reg = 0U; reg < 11U; reg++) {
                        _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
                    }
                    _mm512_store_si512((__m512i *)cu_stage, cu);
                    __mmask8 trap = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        TrjittNativeCtx *c = lanes[i];
                        syscalls++;
                        if (c->syscall_trampoline == NULL) {
                            trap = (__mmask8)(trap | (1U << i));
                            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                            c->halt_pc   = exec_pc;
                            c->cu        = cu_stage[i];
                            continue;
                        }
                        for (uint32_t reg = 0U; reg < 11U; reg++) c->regs[reg] = r_stage[reg][i];
                        c->cu          = cu_stage[i];
                        c->syscall_id  = ins->hash;
                        c->exit_code   = 0U;
                        c->fault_vaddr = 0ULL;
                        c->fault_len   = 0U;
                        c->fault_kind  = 0U;
                        (void)c->syscall_trampoline(c);
                        if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) {
                            c->fault_kind = 0U;
                        }
                        for (uint32_t reg = 0U; reg < 11U; reg++) r_stage[reg][i] = c->regs[reg];
                        cu_stage[i] = c->cu;
                        if (c->exit_code != 0U) {
                            trap = (__mmask8)(trap | (1U << i));
                            c->halt_pc = exec_pc;
                        } else {
                            pc[i] = exec_pc + 1ULL;
                        }
                    }
                    for (uint32_t reg = 0U; reg < 11U; reg++) {
                        r[reg] = _mm512_load_si512((const __m512i *)r_stage[reg]);
                    }
                    cu = _mm512_load_si512((const __m512i *)cu_stage);
                    active = (__mmask8)(active & ~trap);
                    burst_left = 1U;
                    break;
                }

                case SIMD_OP_EXIT: {
                    for (uint32_t reg = 6U; reg <= 10U; reg++) {
                        _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
                    }
                    _mm512_store_si512((__m512i *)cu_stage, cu);
                    __mmask8 exited = 0U;
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        if (depth[i] > 0U) {
                            TrjittSimdFrame *f = &frames[i][--depth[i]];
                            r_stage[6][i]  = f->saved_r6;
                            r_stage[7][i]  = f->saved_r7;
                            r_stage[8][i]  = f->saved_r8;
                            r_stage[9][i]  = f->saved_r9;
                            r_stage[10][i] = f->saved_r10;
                            pc[i]          = f->return_pc;
                        } else {
                            exited = (__mmask8)(exited | (1U << i));
                            lanes[i]->exit_code = TRJITT_HOST_EXIT_OK;
                            lanes[i]->halt_pc   = exec_pc;
                            lanes[i]->cu        = cu_stage[i];
                        }
                    }
                    for (uint32_t reg = 6U; reg <= 10U; reg++) {
                        r[reg] = _mm512_load_si512((const __m512i *)r_stage[reg]);
                    }
                    active = (__mmask8)(active & ~exited);
                    burst_left = 1U;
                    break;
                }

                default: {
                    _mm512_store_si512((__m512i *)cu_stage, cu);
                    uint32_t m = (uint32_t)step_mask;
                    while (m) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        m &= m - 1U;
                        lanes[i]->exit_code  = TRJITT_HOST_EXIT_INVALID_CALL;
                        lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                        lanes[i]->halt_pc    = exec_pc;
                        lanes[i]->cu         = cu_stage[i];
                    }
                    active = (__mmask8)(active & ~step_mask);
                    burst_left = 1U;
                    break;
                }
            }
            burst_left--;
        } while (burst_left > 0U && active != 0U && step_mask == active);
    }

    /* Commit final SoA registers & CU back to all `n_lanes` caller contexts */
    for (uint32_t reg = 0U; reg < 11U; reg++) {
        _mm512_store_si512((__m512i *)r_stage[reg], r[reg]);
    }
    _mm512_store_si512((__m512i *)cu_stage, cu);
    for (uint32_t i = 0; i < n_lanes; i++) {
        for (uint32_t reg = 0U; reg < 11U; reg++) {
            lanes[i]->regs[reg] = r_stage[reg][i];
        }
        lanes[i]->cu = cu_stage[i];
    }

    if (st) {
        st->vector_ticks        += vec_ticks;
        st->uniform_block_ticks += uni_ticks;
        st->divergent_ticks     += div_ticks;
        st->lane_insns_retired  += retired;
        st->broadcast_loads     += bcasts;
        st->syscall_dispatches  += syscalls;
    }
}

/* ============================================================================
 * 8. 4-Lane `AVX2` (`__m256i` YMM) Lockstep Kernel
 * ============================================================================ */

__attribute__((target("avx2")))
static inline __m256i simd_avx2_mullo_epi64(__m256i a, __m256i b) {
    /* 64x64->64 low product in AVX2:
     * lo(a)*lo(b) + ((lo(a)*hi(b) + hi(a)*lo(b)) << 32) */
    __m256i b_swap = _mm256_shuffle_epi32(b, 0xB1);
    __m256i cross  = _mm256_mullo_epi32(a, b_swap);
    __m256i cross_sum = _mm256_slli_epi64(
        _mm256_add_epi32(cross, _mm256_shuffle_epi32(cross, 0xB1)), 32);
    __m256i lo = _mm256_mul_epu32(a, b);
    return _mm256_add_epi64(lo, cross_sum);
}

__attribute__((target("avx2")))
static inline __m256i simd_avx2_mask_blend(__m256i old_v, uint32_t mask4, __m256i new_v) {
    static const int64_t lut[16][4] __attribute__((aligned(32))) = {
        { 0,  0,  0,  0}, {-1,  0,  0,  0}, { 0, -1,  0,  0}, {-1, -1,  0,  0},
        { 0,  0, -1,  0}, {-1,  0, -1,  0}, { 0, -1, -1,  0}, {-1, -1, -1,  0},
        { 0,  0,  0, -1}, {-1,  0,  0, -1}, { 0, -1,  0, -1}, {-1, -1,  0, -1},
        { 0,  0, -1, -1}, {-1,  0, -1, -1}, { 0, -1, -1, -1}, {-1, -1, -1, -1}
    };
    __m256i vm = _mm256_load_si256((const __m256i *)lut[mask4 & 0xFU]);
    return _mm256_blendv_epi8(old_v, new_v, vm);
}

__attribute__((target("avx2")))
static void simd_run_chunk_avx2(const TrjittSimdProgram *prog,
                                TrjittNativeCtx * const *lanes,
                                uint32_t n_lanes,
                                TrjittSimdStats *st) {
    const TrjittSimdInsn * const insns = prog->insns;
    const uint64_t num_slots = prog->num_slots;
    const uint32_t ver = prog->sbpf_ver;
    const int swap_sub = simd_ver_swap_sub_imm(ver);
    const int explicit_sext = simd_ver_explicit_sext(ver);

    __m256i r[11];
    uint64_t r_stage[11][4] __attribute__((aligned(32)));
    int64_t  cu_stage[4]    __attribute__((aligned(32)));
    uint64_t pc[4];
    uint32_t depth[4];
    TrjittSimdFrame frames[4][TRJITT_SIMD_MAX_CALL_DEPTH];

    memset(r_stage, 0, sizeof(r_stage));
    memset(cu_stage, 0, sizeof(cu_stage));
    memset(pc, 0, sizeof(pc));
    memset(depth, 0, sizeof(depth));

    uint32_t active = (1U << n_lanes) - 1U;
    for (uint32_t i = 0; i < n_lanes; i++) {
        TrjittNativeCtx *c = lanes[i];
        c->exit_code   = 0U;
        c->fault_vaddr = 0ULL;
        c->fault_len   = 0U;
        c->fault_kind  = TRJITT_FAULT_NONE;
        c->halt_pc     = prog->entry_pc;
        for (uint32_t reg = 0; reg < 11U; reg++) r_stage[reg][i] = c->regs[reg];
        cu_stage[i] = c->cu;
        pc[i]       = prog->entry_pc;
    }
    for (uint32_t reg = 0; reg < 11U; reg++) {
        r[reg] = _mm256_load_si256((const __m256i *)r_stage[reg]);
    }
    __m256i cu = _mm256_load_si256((const __m256i *)cu_stage);
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_one  = _mm256_set1_epi64x(1LL);
    const __m256i v_sh63 = _mm256_set1_epi64x(63LL);
    const __m256i v_sh31 = _mm256_set1_epi64x(31LL);
    const __m256i v_u32m = _mm256_set1_epi64x(0xFFFFFFFFLL);

    const uint8_t *shared_ro_ptr = lanes[0]->rodata_ptr;
    const uint64_t shared_ro_len = lanes[0]->rodata_len;
    const uint64_t shared_ro_va  = (ver == 3U) ? 0ULL : lanes[0]->rodata_vaddr;
    int all_share_ro = (shared_ro_ptr != NULL);
    for (uint32_t i = 1; i < n_lanes && all_share_ro; i++) {
        if (lanes[i]->rodata_ptr != shared_ro_ptr ||
            lanes[i]->rodata_len != shared_ro_len ||
            (ver != 3U && lanes[i]->rodata_vaddr != shared_ro_va)) {
            all_share_ro = 0;
        }
    }

    uint64_t vec_ticks = 0, uni_ticks = 0, div_ticks = 0, retired = 0, bcasts = 0, syscalls = 0;

    while (active != 0U) {
        /* Check `cu <= 0`: `!(cu > 0)` via `_mm256_cmpgt_epi64(cu, 0)` */
        __m256i gt0 = _mm256_cmpgt_epi64(cu, v_zero);
        uint32_t live_cu = (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(gt0));
        uint32_t ooc_mask = active & ~live_cu;
        if (__builtin_expect(ooc_mask != 0U, 0)) {
            _mm256_store_si256((__m256i *)cu_stage, cu);
            uint32_t m = ooc_mask;
            while (m) {
                uint32_t i = (uint32_t)__builtin_ctz(m);
                m &= m - 1U;
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OOC;
                lanes[i]->halt_pc   = pc[i];
                lanes[i]->cu        = cu_stage[i];
            }
            active &= ~ooc_mask;
            if (active == 0U) break;
        }

        uint32_t max_d = 0U;
        uint64_t exec_pc = UINT64_MAX;
        for (uint32_t m = active; m; m &= m - 1U) {
            uint32_t i = (uint32_t)__builtin_ctz(m);
            if (depth[i] > max_d) { max_d = depth[i]; exec_pc = pc[i]; }
            else if (depth[i] == max_d && pc[i] < exec_pc) { exec_pc = pc[i]; }
        }
        uint32_t step_mask = 0U;
        for (uint32_t m = active; m; m &= m - 1U) {
            uint32_t i = (uint32_t)__builtin_ctz(m);
            if (depth[i] == max_d && pc[i] == exec_pc) step_mask |= (1U << i);
        }

        if (__builtin_expect(exec_pc >= num_slots, 0)) {
            cu = simd_avx2_mask_blend(cu, step_mask, _mm256_sub_epi64(cu, v_one));
            _mm256_store_si256((__m256i *)cu_stage, cu);
            for (uint32_t m = step_mask; m; m &= m - 1U) {
                uint32_t i = (uint32_t)__builtin_ctz(m);
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OVERRUN;
                lanes[i]->halt_pc   = exec_pc;
                lanes[i]->cu        = cu_stage[i];
            }
            vec_ticks++;
            retired += (uint64_t)__builtin_popcount(step_mask);
            active &= ~step_mask;
            continue;
        }

        const TrjittSimdInsn *ins = &insns[exec_pc];
        vec_ticks++;
        if (step_mask == active) uni_ticks++; else div_ticks++;
        retired += (uint64_t)__builtin_popcount(step_mask);
        cu = simd_avx2_mask_blend(cu, step_mask, _mm256_sub_epi64(cu, v_one));
        const uint8_t dst = ins->dst;
        const uint8_t src = ins->src;

        switch ((TrjittSimdKind)ins->kind) {
            case SIMD_OP_ALU64_IMM:
            case SIMD_OP_ALU64_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU64_IMM);
                __m256i a = r[dst];
                __m256i b = is_imm ? _mm256_set1_epi64x((int64_t)ins->imm64) : r[src];
                __m256i res = a;
                int vec_ok = 1;
                switch ((TrjittSimdAluOp)ins->subop) {
                    case SIMD_ALU_ADD: res = _mm256_add_epi64(a, b); break;
                    case SIMD_ALU_SUB: res = (is_imm && swap_sub) ? _mm256_sub_epi64(b, a) : _mm256_sub_epi64(a, b); break;
                    case SIMD_ALU_MUL: res = simd_avx2_mullo_epi64(a, b); break;
                    case SIMD_ALU_OR:
                    case SIMD_ALU_HOR64: res = _mm256_or_si256(a, b); break;
                    case SIMD_ALU_AND: res = _mm256_and_si256(a, b); break;
                    case SIMD_ALU_XOR: res = _mm256_xor_si256(a, b); break;
                    case SIMD_ALU_MOV: res = b; break;
                    case SIMD_ALU_NEG: res = _mm256_sub_epi64(v_zero, a); break;
                    case SIMD_ALU_LSH: res = _mm256_sllv_epi64(a, _mm256_and_si256(b, v_sh63)); break;
                    case SIMD_ALU_RSH: res = _mm256_srlv_epi64(a, _mm256_and_si256(b, v_sh63)); break;
                    default: vec_ok = 0; break;
                }
                if (vec_ok) {
                    r[dst] = simd_avx2_mask_blend(a, step_mask, res);
                } else {
                    uint64_t av[4] __attribute__((aligned(32)));
                    uint64_t bv[4] __attribute__((aligned(32)));
                    _mm256_store_si256((__m256i *)av, a);
                    _mm256_store_si256((__m256i *)bv, b);
                    _mm256_store_si256((__m256i *)cu_stage, cu);
                    uint32_t trap = 0U;
                    for (uint32_t m = step_mask; m; m &= m - 1U) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        if (ins->subop == SIMD_ALU_ARSH) {
                            av[i] = (uint64_t)((int64_t)av[i] >> (bv[i] & 63ULL));
                        } else {
                            uint64_t q = 0ULL;
                            uint8_t fk = 0U;
                            if (simd_eval_div64(ins->subop, av[i], bv[i], &q, &fk)) {
                                av[i] = q;
                            } else {
                                trap |= (1U << i);
                                lanes[i]->exit_code  = TRJITT_HOST_EXIT_DIV_ZERO;
                                lanes[i]->fault_kind = fk;
                                lanes[i]->halt_pc    = exec_pc;
                                lanes[i]->cu         = cu_stage[i];
                            }
                        }
                    }
                    r[dst] = _mm256_load_si256((const __m256i *)av);
                    step_mask &= ~trap;
                    active    &= ~trap;
                }
                for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = exec_pc + 1ULL;
                break;
            }

            case SIMD_OP_ALU32_IMM:
            case SIMD_OP_ALU32_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU32_IMM);
                __m256i a = _mm256_and_si256(r[dst], v_u32m);
                __m256i b = _mm256_and_si256(
                    is_imm ? _mm256_set1_epi64x((int64_t)(uint32_t)ins->imm32) : r[src], v_u32m);
                __m256i res = a;
                int vec_ok = 1, sext_res = 0;
                switch ((TrjittSimdAluOp)ins->subop) {
                    case SIMD_ALU_ADD: res = _mm256_and_si256(_mm256_add_epi32(a, b), v_u32m); sext_res = !explicit_sext; break;
                    case SIMD_ALU_SUB: res = _mm256_and_si256((is_imm && swap_sub) ? _mm256_sub_epi32(b, a) : _mm256_sub_epi32(a, b), v_u32m); sext_res = !explicit_sext; break;
                    case SIMD_ALU_MUL: res = _mm256_and_si256(_mm256_mullo_epi32(a, b), v_u32m); sext_res = !simd_ver_enable_pqr(ver); break;
                    case SIMD_ALU_OR:  res = _mm256_or_si256(a, b); break;
                    case SIMD_ALU_AND: res = _mm256_and_si256(a, b); break;
                    case SIMD_ALU_XOR: res = _mm256_xor_si256(a, b); break;
                    case SIMD_ALU_MOV: res = b; sext_res = (!is_imm && explicit_sext); break;
                    case SIMD_ALU_NEG: res = _mm256_and_si256(_mm256_sub_epi32(v_zero, a), v_u32m); break;
                    case SIMD_ALU_LSH: res = _mm256_and_si256(_mm256_sllv_epi32(a, _mm256_and_si256(b, v_sh31)), v_u32m); break;
                    case SIMD_ALU_RSH: res = _mm256_and_si256(_mm256_srlv_epi32(a, _mm256_and_si256(b, v_sh31)), v_u32m); break;
                    case SIMD_ALU_ARSH: res = _mm256_and_si256(_mm256_srav_epi32(a, _mm256_and_si256(b, v_sh31)), v_u32m); break;
                    default: vec_ok = 0; break;
                }
                if (vec_ok) {
                    if (sext_res) {
                        uint64_t tmp[4] __attribute__((aligned(32)));
                        _mm256_store_si256((__m256i *)tmp, res);
                        for (int k = 0; k < 4; k++) tmp[k] = (uint64_t)(int64_t)(int32_t)(uint32_t)tmp[k];
                        res = _mm256_load_si256((const __m256i *)tmp);
                    }
                    r[dst] = simd_avx2_mask_blend(r[dst], step_mask, res);
                } else {
                    uint64_t av[4] __attribute__((aligned(32)));
                    uint64_t bv[4] __attribute__((aligned(32)));
                    _mm256_store_si256((__m256i *)av, r[dst]);
                    _mm256_store_si256((__m256i *)bv, b);
                    _mm256_store_si256((__m256i *)cu_stage, cu);
                    uint32_t trap = 0U;
                    for (uint32_t m = step_mask; m; m &= m - 1U) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        uint64_t q = 0ULL;
                        uint8_t fk = 0U;
                        if (simd_eval_div32(ins->subop, av[i], bv[i], &q, &fk)) {
                            av[i] = q;
                        } else {
                            trap |= (1U << i);
                            lanes[i]->exit_code  = TRJITT_HOST_EXIT_DIV_ZERO;
                            lanes[i]->fault_kind = fk;
                            lanes[i]->halt_pc    = exec_pc;
                            lanes[i]->cu         = cu_stage[i];
                        }
                    }
                    r[dst] = _mm256_load_si256((const __m256i *)av);
                    step_mask &= ~trap;
                    active    &= ~trap;
                }
                for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = exec_pc + 1ULL;
                break;
            }

            case SIMD_OP_LDDW: {
                r[dst] = simd_avx2_mask_blend(r[dst], step_mask, _mm256_set1_epi64x((int64_t)ins->imm64));
                for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = exec_pc + 2ULL;
                break;
            }

            case SIMD_OP_ENDIAN: {
                uint64_t dv[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)dv, r[dst]);
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    dv[i] = simd_eval_endian(ins->subop, dv[i]);
                    pc[i] = exec_pc + 1ULL;
                }
                r[dst] = _mm256_load_si256((const __m256i *)dv);
                break;
            }

            case SIMD_OP_LDX: {
                const uint8_t width = ins->subop;
                __m256i vaddr_vec = _mm256_add_epi64(r[src], _mm256_set1_epi64x((int64_t)ins->off));
                uint64_t va[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)va, vaddr_vec);

                uint32_t first = (uint32_t)__builtin_ctz(step_mask);
                uint64_t v0 = va[first];
                __m256i eq = _mm256_cmpeq_epi64(vaddr_vec, _mm256_set1_epi64x((int64_t)v0));
                uint32_t eqm = (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(eq));
                if (__builtin_popcount(step_mask) > 1 && (eqm & step_mask) == step_mask) {
                    uint64_t bval = 0ULL;
                    int did_bcast = 0;
                    if (all_share_ro &&
                        v0 >= shared_ro_va && (v0 - shared_ro_va) <= shared_ro_len &&
                        (uint64_t)width <= shared_ro_len - (v0 - shared_ro_va)) {
                        bval = simd_read_host_le(shared_ro_ptr + (v0 - shared_ro_va), width);
                        did_bcast = 1;
                    } else if (v0 >= SIMD_MM_INPUT_START &&
                               simd_try_shared_ext_broadcast(lanes, step_mask, v0, width, &bval)) {
                        did_bcast = 1;
                    }
                    if (did_bcast) {
                        r[dst] = simd_avx2_mask_blend(r[dst], step_mask, _mm256_set1_epi64x((int64_t)bval));
                        bcasts++;
                        for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = exec_pc + 1ULL;
                        break;
                    }
                }

                uint64_t dv[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)dv, r[dst]);
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (!prog->enable_stack_frame_gaps && va[i] >= SIMD_MM_STACK_START) {
                        uint64_t off = va[i] - SIMD_MM_STACK_START;
                        const TrjittNativeCtx *c = lanes[i];
                        if (c->stack_ptr && off <= c->stack_len && (uint64_t)width <= c->stack_len - off) {
                            dv[i] = simd_read_host_le(c->stack_ptr + off, width);
                            pc[i] = exec_pc + 1ULL;
                            continue;
                        }
                    }
                    uint64_t val = 0ULL;
                    uint8_t fk = 0U;
                    if (simd_guest_load(prog, lanes[i], va[i], width, &val, &fk)) {
                        dv[i] = val;
                        pc[i] = exec_pc + 1ULL;
                    } else {
                        trap |= (1U << i);
                        _mm256_store_si256((__m256i *)cu_stage, cu);
                        lanes[i]->exit_code   = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        lanes[i]->fault_vaddr = va[i];
                        lanes[i]->fault_len   = width;
                        lanes[i]->fault_kind  = fk;
                        lanes[i]->halt_pc     = exec_pc;
                        lanes[i]->cu          = cu_stage[i];
                    }
                }
                r[dst] = _mm256_load_si256((const __m256i *)dv);
                active &= ~trap;
                break;
            }

            case SIMD_OP_STX:
            case SIMD_OP_ST_IMM: {
                const uint8_t width = ins->subop;
                const int is_imm = (ins->kind == SIMD_OP_ST_IMM);
                __m256i vaddr_vec = _mm256_add_epi64(r[dst], _mm256_set1_epi64x((int64_t)ins->off));
                __m256i val_vec   = is_imm ? _mm256_set1_epi64x((int64_t)ins->imm64) : r[src];
                uint64_t va[4] __attribute__((aligned(32)));
                uint64_t vv[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)va, vaddr_vec);
                _mm256_store_si256((__m256i *)vv, val_vec);
                _mm256_store_si256((__m256i *)cu_stage, cu);
                int synced = 0;
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (!prog->enable_stack_frame_gaps && va[i] >= SIMD_MM_STACK_START) {
                        uint64_t off = va[i] - SIMD_MM_STACK_START;
                        TrjittNativeCtx *c = lanes[i];
                        if (c->stack_wptr && off <= c->stack_wlen && (uint64_t)width <= c->stack_wlen - off) {
                            simd_write_host_le(c->stack_wptr + off, width, vv[i]);
                            pc[i] = exec_pc + 1ULL;
                            continue;
                        }
                    }
                    if (!synced) {
                        for (uint32_t reg = 0; reg < 11U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
                        synced = 1;
                    }
                    uint64_t lregs[11];
                    for (uint32_t reg = 0; reg < 11U; reg++) lregs[reg] = r_stage[reg][i];
                    uint8_t fk = 0U;
                    if (simd_guest_store(prog, lanes[i], lregs, &cu_stage[i], va[i], width, vv[i], &fk)) {
                        pc[i] = exec_pc + 1ULL;
                    } else {
                        trap |= (1U << i);
                        if (lanes[i]->exit_code == 0U) lanes[i]->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        lanes[i]->fault_vaddr = va[i];
                        lanes[i]->fault_len   = width;
                        lanes[i]->fault_kind  = fk;
                        lanes[i]->halt_pc     = exec_pc;
                        lanes[i]->cu          = cu_stage[i];
                    }
                }
                if (synced) cu = _mm256_load_si256((const __m256i *)cu_stage);
                active &= ~trap;
                break;
            }

            case SIMD_OP_JA: {
                uint64_t tgt = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = tgt;
                break;
            }

            case SIMD_OP_JCC64_IMM:
            case SIMD_OP_JCC64_REG:
            case SIMD_OP_JCC32_IMM:
            case SIMD_OP_JCC32_REG: {
                const int is_64  = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG);
                const int is_imm = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC32_IMM);
                uint64_t av[4] __attribute__((aligned(32)));
                uint64_t bv[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)av, r[dst]);
                if (!is_imm) _mm256_store_si256((__m256i *)bv, r[src]);
                uint64_t t_pc = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                uint64_t f_pc = exec_pc + 1ULL;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    uint64_t rhs = is_imm ? ins->imm64 : bv[i];
                    int tk = is_64 ? simd_eval_cond64(ins->subop, av[i], rhs)
                                   : simd_eval_cond32(ins->subop, av[i], rhs);
                    pc[i] = tk ? t_pc : f_pc;
                }
                break;
            }

            case SIMD_OP_CALL_IMM: {
                uint64_t tgt = (uint64_t)ins->hash;
                _mm256_store_si256((__m256i *)cu_stage, cu);
                if (tgt >= num_slots || insns[tgt].kind == SIMD_OP_LDDW_HI) {
                    for (uint32_t m = step_mask; m; m &= m - 1U) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        lanes[i]->exit_code  = TRJITT_HOST_EXIT_INVALID_CALL;
                        lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                        lanes[i]->halt_pc    = exec_pc;
                        lanes[i]->cu         = cu_stage[i];
                    }
                    active &= ~step_mask;
                    break;
                }
                for (uint32_t reg = 6U; reg <= 10U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] + 1U >= prog->max_call_depth || depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                        lanes[i]->halt_pc   = exec_pc;
                        lanes[i]->cu        = cu_stage[i];
                    } else {
                        TrjittSimdFrame *f = &frames[i][depth[i]++];
                        f->saved_r6 = r_stage[6][i]; f->saved_r7 = r_stage[7][i];
                        f->saved_r8 = r_stage[8][i]; f->saved_r9 = r_stage[9][i];
                        f->saved_r10 = r_stage[10][i];
                        f->return_pc = (uint32_t)(exec_pc + 1ULL);
                        r_stage[10][i] += prog->frame_bump;
                        pc[i] = tgt;
                    }
                }
                r[10] = _mm256_load_si256((const __m256i *)r_stage[10]);
                active &= ~trap;
                break;
            }

            case SIMD_OP_CALL_REG: {
                uint64_t tv[4] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)tv, r[src]);
                for (uint32_t reg = 6U; reg <= 10U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
                _mm256_store_si256((__m256i *)cu_stage, cu);
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] + 1U >= prog->max_call_depth || depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu_stage[i];
                        continue;
                    }
                    if (tv[i] < prog->text_vaddr || ((tv[i] - prog->text_vaddr) / 8ULL) >= num_slots) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu_stage[i];
                        continue;
                    }
                    TrjittSimdFrame *f = &frames[i][depth[i]++];
                    f->saved_r6 = r_stage[6][i]; f->saved_r7 = r_stage[7][i];
                    f->saved_r8 = r_stage[8][i]; f->saved_r9 = r_stage[9][i];
                    f->saved_r10 = r_stage[10][i];
                    f->return_pc = (uint32_t)(exec_pc + 1ULL);
                    r_stage[10][i] += prog->frame_bump;
                    pc[i] = (tv[i] - prog->text_vaddr) / 8ULL;
                }
                r[10] = _mm256_load_si256((const __m256i *)r_stage[10]);
                active &= ~trap;
                break;
            }

            case SIMD_OP_CALL_SYS: {
                for (uint32_t reg = 0U; reg < 11U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
                _mm256_store_si256((__m256i *)cu_stage, cu);
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    TrjittNativeCtx *c = lanes[i];
                    syscalls++;
                    if (!c->syscall_trampoline) {
                        trap |= (1U << i);
                        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                        c->halt_pc = exec_pc; c->cu = cu_stage[i];
                        continue;
                    }
                    for (uint32_t reg = 0U; reg < 11U; reg++) c->regs[reg] = r_stage[reg][i];
                    c->cu = cu_stage[i]; c->syscall_id = ins->hash;
                    c->exit_code = 0U; c->fault_vaddr = 0ULL; c->fault_len = 0U; c->fault_kind = 0U;
                    (void)c->syscall_trampoline(c);
                    if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) c->fault_kind = 0U;
                    for (uint32_t reg = 0U; reg < 11U; reg++) r_stage[reg][i] = c->regs[reg];
                    cu_stage[i] = c->cu;
                    if (c->exit_code != 0U) { trap |= (1U << i); c->halt_pc = exec_pc; }
                    else pc[i] = exec_pc + 1ULL;
                }
                for (uint32_t reg = 0U; reg < 11U; reg++) r[reg] = _mm256_load_si256((const __m256i *)r_stage[reg]);
                cu = _mm256_load_si256((const __m256i *)cu_stage);
                active &= ~trap;
                break;
            }

            case SIMD_OP_EXIT: {
                for (uint32_t reg = 6U; reg <= 10U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
                _mm256_store_si256((__m256i *)cu_stage, cu);
                uint32_t exited = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] > 0U) {
                        TrjittSimdFrame *f = &frames[i][--depth[i]];
                        r_stage[6][i] = f->saved_r6; r_stage[7][i] = f->saved_r7;
                        r_stage[8][i] = f->saved_r8; r_stage[9][i] = f->saved_r9;
                        r_stage[10][i] = f->saved_r10;
                        pc[i] = f->return_pc;
                    } else {
                        exited |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_OK;
                        lanes[i]->halt_pc = exec_pc;
                        lanes[i]->cu = cu_stage[i];
                    }
                }
                for (uint32_t reg = 6U; reg <= 10U; reg++) r[reg] = _mm256_load_si256((const __m256i *)r_stage[reg]);
                active &= ~exited;
                break;
            }

            default: {
                _mm256_store_si256((__m256i *)cu_stage, cu);
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                    lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                    lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu_stage[i];
                }
                active &= ~step_mask;
                break;
            }
        }
    }

    for (uint32_t reg = 0U; reg < 11U; reg++) _mm256_store_si256((__m256i *)r_stage[reg], r[reg]);
    _mm256_store_si256((__m256i *)cu_stage, cu);
    for (uint32_t i = 0; i < n_lanes; i++) {
        for (uint32_t reg = 0U; reg < 11U; reg++) lanes[i]->regs[reg] = r_stage[reg][i];
        lanes[i]->cu = cu_stage[i];
    }

    if (st) {
        st->vector_ticks        += vec_ticks;
        st->uniform_block_ticks += uni_ticks;
        st->divergent_ticks     += div_ticks;
        st->lane_insns_retired  += retired;
        st->broadcast_loads     += bcasts;
        st->syscall_dispatches  += syscalls;
    }
}
#endif /* __x86_64__ */

/* ============================================================================
 * 9. Portable 4-Lane SoA Vector Kernel (ARM64 NEON / Generic C17)
 * ============================================================================ */

static void simd_run_chunk_portable(const TrjittSimdProgram *prog,
                                    TrjittNativeCtx * const *lanes,
                                    uint32_t n_lanes,
                                    TrjittSimdStats *st) {
    const TrjittSimdInsn * const insns = prog->insns;
    const uint64_t num_slots = prog->num_slots;
    const uint32_t ver = prog->sbpf_ver;
    const int swap_sub = simd_ver_swap_sub_imm(ver);
    const int explicit_sext = simd_ver_explicit_sext(ver);

    uint64_t r[11][4] __attribute__((aligned(32)));
    int64_t  cu[4]    __attribute__((aligned(32)));
    uint64_t pc[4];
    uint32_t depth[4];
    TrjittSimdFrame frames[4][TRJITT_SIMD_MAX_CALL_DEPTH];

    memset(r, 0, sizeof(r));
    memset(cu, 0, sizeof(cu));
    memset(pc, 0, sizeof(pc));
    memset(depth, 0, sizeof(depth));

    uint32_t active = (1U << n_lanes) - 1U;
    for (uint32_t i = 0; i < n_lanes; i++) {
        TrjittNativeCtx *c = lanes[i];
        c->exit_code   = 0U;
        c->fault_vaddr = 0ULL;
        c->fault_len   = 0U;
        c->fault_kind  = TRJITT_FAULT_NONE;
        c->halt_pc     = prog->entry_pc;
        for (uint32_t reg = 0; reg < 11U; reg++) r[reg][i] = c->regs[reg];
        cu[i] = c->cu;
        pc[i] = prog->entry_pc;
    }

    const uint8_t *shared_ro_ptr = lanes[0]->rodata_ptr;
    const uint64_t shared_ro_len = lanes[0]->rodata_len;
    const uint64_t shared_ro_va  = (ver == 3U) ? 0ULL : lanes[0]->rodata_vaddr;
    int all_share_ro = (shared_ro_ptr != NULL);
    for (uint32_t i = 1; i < n_lanes && all_share_ro; i++) {
        if (lanes[i]->rodata_ptr != shared_ro_ptr ||
            lanes[i]->rodata_len != shared_ro_len ||
            (ver != 3U && lanes[i]->rodata_vaddr != shared_ro_va)) {
            all_share_ro = 0;
        }
    }

    uint64_t vec_ticks = 0, uni_ticks = 0, div_ticks = 0, retired = 0, bcasts = 0, syscalls = 0;

    while (active != 0U) {
        uint32_t ooc = 0U;
        for (uint32_t i = 0; i < n_lanes; i++) {
            if (((active >> i) & 1U) && cu[i] <= 0) {
                ooc |= (1U << i);
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OOC;
                lanes[i]->halt_pc   = pc[i];
                lanes[i]->cu        = cu[i];
            }
        }
        active &= ~ooc;
        if (active == 0U) break;

        uint32_t max_d = 0U;
        uint64_t exec_pc = UINT64_MAX;
        for (uint32_t m = active; m; m &= m - 1U) {
            uint32_t i = (uint32_t)__builtin_ctz(m);
            if (depth[i] > max_d) { max_d = depth[i]; exec_pc = pc[i]; }
            else if (depth[i] == max_d && pc[i] < exec_pc) { exec_pc = pc[i]; }
        }
        uint32_t step_mask = 0U;
        for (uint32_t m = active; m; m &= m - 1U) {
            uint32_t i = (uint32_t)__builtin_ctz(m);
            if (depth[i] == max_d && pc[i] == exec_pc) step_mask |= (1U << i);
        }

        if (exec_pc >= num_slots) {
            for (uint32_t m = step_mask; m; m &= m - 1U) {
                uint32_t i = (uint32_t)__builtin_ctz(m);
                cu[i] -= 1;
                lanes[i]->exit_code = TRJITT_HOST_EXIT_OVERRUN;
                lanes[i]->halt_pc   = exec_pc;
                lanes[i]->cu        = cu[i];
            }
            vec_ticks++;
            retired += (uint64_t)__builtin_popcount(step_mask);
            active &= ~step_mask;
            continue;
        }

        const TrjittSimdInsn *ins = &insns[exec_pc];
        vec_ticks++;
        if (step_mask == active) uni_ticks++; else div_ticks++;
        retired += (uint64_t)__builtin_popcount(step_mask);
        for (uint32_t i = 0; i < 4U; i++) {
            if ((step_mask >> i) & 1U) cu[i] -= 1;
        }

        const uint8_t dst = ins->dst;
        const uint8_t src = ins->src;

        switch ((TrjittSimdKind)ins->kind) {
            case SIMD_OP_ALU64_IMM:
            case SIMD_OP_ALU64_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU64_IMM);
                uint32_t trap = 0U;
                for (uint32_t i = 0; i < 4U; i++) {
                    if (!((step_mask >> i) & 1U)) continue;
                    uint64_t a = r[dst][i];
                    uint64_t b = is_imm ? ins->imm64 : r[src][i];
                    switch ((TrjittSimdAluOp)ins->subop) {
                        case SIMD_ALU_ADD:   r[dst][i] = a + b; break;
                        case SIMD_ALU_SUB:   r[dst][i] = (is_imm && swap_sub) ? (b - a) : (a - b); break;
                        case SIMD_ALU_MUL:   r[dst][i] = a * b; break;
                        case SIMD_ALU_OR:
                        case SIMD_ALU_HOR64: r[dst][i] = a | b; break;
                        case SIMD_ALU_AND:   r[dst][i] = a & b; break;
                        case SIMD_ALU_XOR:   r[dst][i] = a ^ b; break;
                        case SIMD_ALU_MOV:   r[dst][i] = b; break;
                        case SIMD_ALU_NEG:   r[dst][i] = 0ULL - a; break;
                        case SIMD_ALU_LSH:   r[dst][i] = a << (b & 63ULL); break;
                        case SIMD_ALU_RSH:   r[dst][i] = a >> (b & 63ULL); break;
                        case SIMD_ALU_ARSH:  r[dst][i] = (uint64_t)((int64_t)a >> (b & 63ULL)); break;
                        default: {
                            uint64_t q = 0ULL; uint8_t fk = 0U;
                            if (simd_eval_div64(ins->subop, a, b, &q, &fk)) r[dst][i] = q;
                            else {
                                trap |= (1U << i);
                                lanes[i]->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                                lanes[i]->fault_kind = fk;
                                lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                            }
                            break;
                        }
                    }
                    if (!((trap >> i) & 1U)) pc[i] = exec_pc + 1ULL;
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_ALU32_IMM:
            case SIMD_OP_ALU32_REG: {
                const int is_imm = (ins->kind == SIMD_OP_ALU32_IMM);
                uint32_t trap = 0U;
                for (uint32_t i = 0; i < 4U; i++) {
                    if (!((step_mask >> i) & 1U)) continue;
                    uint32_t a32 = (uint32_t)r[dst][i];
                    uint32_t b32 = is_imm ? (uint32_t)ins->imm32 : (uint32_t)r[src][i];
                    switch ((TrjittSimdAluOp)ins->subop) {
                        case SIMD_ALU_ADD: {
                            uint32_t v = a32 + b32;
                            r[dst][i] = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
                            break;
                        }
                        case SIMD_ALU_SUB: {
                            uint32_t v = (is_imm && swap_sub) ? (b32 - a32) : (a32 - b32);
                            r[dst][i] = explicit_sext ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
                            break;
                        }
                        case SIMD_ALU_MUL: {
                            uint32_t v = a32 * b32;
                            r[dst][i] = simd_ver_enable_pqr(ver) ? (uint64_t)v : (uint64_t)(int64_t)(int32_t)v;
                            break;
                        }
                        case SIMD_ALU_OR:   r[dst][i] = (uint64_t)(a32 | b32); break;
                        case SIMD_ALU_AND:  r[dst][i] = (uint64_t)(a32 & b32); break;
                        case SIMD_ALU_XOR:  r[dst][i] = (uint64_t)(a32 ^ b32); break;
                        case SIMD_ALU_MOV:  r[dst][i] = (!is_imm && explicit_sext) ? (uint64_t)(int64_t)(int32_t)b32 : (uint64_t)b32; break;
                        case SIMD_ALU_NEG:  r[dst][i] = (uint64_t)(uint32_t)(0U - a32); break;
                        case SIMD_ALU_LSH:  r[dst][i] = (uint64_t)(a32 << (b32 & 31U)); break;
                        case SIMD_ALU_RSH:  r[dst][i] = (uint64_t)(a32 >> (b32 & 31U)); break;
                        case SIMD_ALU_ARSH: r[dst][i] = (uint64_t)(uint32_t)((int32_t)a32 >> (b32 & 31U)); break;
                        default: {
                            uint64_t q = 0ULL; uint8_t fk = 0U;
                            if (simd_eval_div32(ins->subop, a32, b32, &q, &fk)) r[dst][i] = q;
                            else {
                                trap |= (1U << i);
                                lanes[i]->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                                lanes[i]->fault_kind = fk;
                                lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                            }
                            break;
                        }
                    }
                    if (!((trap >> i) & 1U)) pc[i] = exec_pc + 1ULL;
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_LDDW:
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    r[dst][i] = ins->imm64;
                    pc[i] = exec_pc + 2ULL;
                }
                break;

            case SIMD_OP_ENDIAN:
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    r[dst][i] = simd_eval_endian(ins->subop, r[dst][i]);
                    pc[i] = exec_pc + 1ULL;
                }
                break;

            case SIMD_OP_LDX: {
                const uint8_t width = ins->subop;
                uint64_t va[4];
                uint32_t first = (uint32_t)__builtin_ctz(step_mask);
                int all_eq = 1;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    va[i] = r[src][i] + (uint64_t)(int64_t)ins->off;
                    if (va[i] != va[first]) all_eq = 0;
                }
                uint64_t v0 = va[first];
                if (__builtin_popcount(step_mask) > 1 && all_eq) {
                    uint64_t bval = 0ULL;
                    int did_bcast = 0;
                    if (all_share_ro &&
                        v0 >= shared_ro_va && (v0 - shared_ro_va) <= shared_ro_len &&
                        (uint64_t)width <= shared_ro_len - (v0 - shared_ro_va)) {
                        bval = simd_read_host_le(shared_ro_ptr + (v0 - shared_ro_va), width);
                        did_bcast = 1;
                    } else if (v0 >= SIMD_MM_INPUT_START &&
                               simd_try_shared_ext_broadcast(lanes, step_mask, v0, width, &bval)) {
                        did_bcast = 1;
                    }
                    if (did_bcast) {
                        bcasts++;
                        for (uint32_t m = step_mask; m; m &= m - 1U) {
                            uint32_t i = (uint32_t)__builtin_ctz(m);
                            r[dst][i] = bval;
                            pc[i] = exec_pc + 1ULL;
                        }
                        break;
                    }
                }
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    uint64_t val = 0ULL; uint8_t fk = 0U;
                    if (simd_guest_load(prog, lanes[i], va[i], width, &val, &fk)) {
                        r[dst][i] = val;
                        pc[i] = exec_pc + 1ULL;
                    } else {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        lanes[i]->fault_vaddr = va[i];
                        lanes[i]->fault_len = width;
                        lanes[i]->fault_kind = fk;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                    }
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_STX:
            case SIMD_OP_ST_IMM: {
                const uint8_t width = ins->subop;
                const int is_imm = (ins->kind == SIMD_OP_ST_IMM);
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    uint64_t va = r[dst][i] + (uint64_t)(int64_t)ins->off;
                    uint64_t vv = is_imm ? ins->imm64 : r[src][i];
                    uint64_t lregs[11];
                    for (uint32_t reg = 0; reg < 11U; reg++) lregs[reg] = r[reg][i];
                    uint8_t fk = 0U;
                    if (simd_guest_store(prog, lanes[i], lregs, &cu[i], va, width, vv, &fk)) {
                        pc[i] = exec_pc + 1ULL;
                    } else {
                        trap |= (1U << i);
                        if (lanes[i]->exit_code == 0U) lanes[i]->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                        lanes[i]->fault_vaddr = va;
                        lanes[i]->fault_len = width;
                        lanes[i]->fault_kind = fk;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                    }
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_JA: {
                uint64_t tgt = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                for (uint32_t m = step_mask; m; m &= m - 1U) pc[__builtin_ctz(m)] = tgt;
                break;
            }

            case SIMD_OP_JCC64_IMM:
            case SIMD_OP_JCC64_REG:
            case SIMD_OP_JCC32_IMM:
            case SIMD_OP_JCC32_REG: {
                const int is_64  = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC64_REG);
                const int is_imm = (ins->kind == SIMD_OP_JCC64_IMM || ins->kind == SIMD_OP_JCC32_IMM);
                uint64_t t_pc = (uint64_t)((int64_t)exec_pc + 1LL + (int64_t)ins->off);
                uint64_t f_pc = exec_pc + 1ULL;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    uint64_t rhs = is_imm ? ins->imm64 : r[src][i];
                    int tk = is_64 ? simd_eval_cond64(ins->subop, r[dst][i], rhs)
                                   : simd_eval_cond32(ins->subop, r[dst][i], rhs);
                    pc[i] = tk ? t_pc : f_pc;
                }
                break;
            }

            case SIMD_OP_CALL_IMM: {
                uint64_t tgt = (uint64_t)ins->hash;
                if (tgt >= num_slots || insns[tgt].kind == SIMD_OP_LDDW_HI) {
                    for (uint32_t m = step_mask; m; m &= m - 1U) {
                        uint32_t i = (uint32_t)__builtin_ctz(m);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                        lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                    }
                    active &= ~step_mask;
                    break;
                }
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] + 1U >= prog->max_call_depth || depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                    } else {
                        TrjittSimdFrame *f = &frames[i][depth[i]++];
                        f->saved_r6 = r[6][i]; f->saved_r7 = r[7][i];
                        f->saved_r8 = r[8][i]; f->saved_r9 = r[9][i];
                        f->saved_r10 = r[10][i];
                        f->return_pc = (uint32_t)(exec_pc + 1ULL);
                        r[10][i] += prog->frame_bump;
                        pc[i] = tgt;
                    }
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_CALL_REG: {
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] + 1U >= prog->max_call_depth || depth[i] >= TRJITT_SIMD_MAX_CALL_DEPTH) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                        continue;
                    }
                    uint64_t vaddr = r[src][i];
                    if (vaddr < prog->text_vaddr || ((vaddr - prog->text_vaddr) / 8ULL) >= num_slots) {
                        trap |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                        continue;
                    }
                    TrjittSimdFrame *f = &frames[i][depth[i]++];
                    f->saved_r6 = r[6][i]; f->saved_r7 = r[7][i];
                    f->saved_r8 = r[8][i]; f->saved_r9 = r[9][i];
                    f->saved_r10 = r[10][i];
                    f->return_pc = (uint32_t)(exec_pc + 1ULL);
                    r[10][i] += prog->frame_bump;
                    pc[i] = (vaddr - prog->text_vaddr) / 8ULL;
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_CALL_SYS: {
                uint32_t trap = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    TrjittNativeCtx *c = lanes[i];
                    syscalls++;
                    if (!c->syscall_trampoline) {
                        trap |= (1U << i);
                        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                        c->halt_pc = exec_pc; c->cu = cu[i];
                        continue;
                    }
                    for (uint32_t reg = 0U; reg < 11U; reg++) c->regs[reg] = r[reg][i];
                    c->cu = cu[i]; c->syscall_id = ins->hash;
                    c->exit_code = 0U; c->fault_vaddr = 0ULL; c->fault_len = 0U; c->fault_kind = 0U;
                    (void)c->syscall_trampoline(c);
                    if (c->fault_kind == TRJITT_HOST_REGIONS_UNCHANGED) c->fault_kind = 0U;
                    for (uint32_t reg = 0U; reg < 11U; reg++) r[reg][i] = c->regs[reg];
                    cu[i] = c->cu;
                    if (c->exit_code != 0U) { trap |= (1U << i); c->halt_pc = exec_pc; }
                    else pc[i] = exec_pc + 1ULL;
                }
                active &= ~trap;
                break;
            }

            case SIMD_OP_EXIT: {
                uint32_t exited = 0U;
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    if (depth[i] > 0U) {
                        TrjittSimdFrame *f = &frames[i][--depth[i]];
                        r[6][i] = f->saved_r6; r[7][i] = f->saved_r7;
                        r[8][i] = f->saved_r8; r[9][i] = f->saved_r9;
                        r[10][i] = f->saved_r10;
                        pc[i] = f->return_pc;
                    } else {
                        exited |= (1U << i);
                        lanes[i]->exit_code = TRJITT_HOST_EXIT_OK;
                        lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                    }
                }
                active &= ~exited;
                break;
            }

            default:
                for (uint32_t m = step_mask; m; m &= m - 1U) {
                    uint32_t i = (uint32_t)__builtin_ctz(m);
                    lanes[i]->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                    lanes[i]->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                    lanes[i]->halt_pc = exec_pc; lanes[i]->cu = cu[i];
                }
                active &= ~step_mask;
                break;
        }
    }

    for (uint32_t i = 0; i < n_lanes; i++) {
        for (uint32_t reg = 0U; reg < 11U; reg++) lanes[i]->regs[reg] = r[reg][i];
        lanes[i]->cu = cu[i];
    }

    if (st) {
        st->vector_ticks        += vec_ticks;
        st->uniform_block_ticks += uni_ticks;
        st->divergent_ticks     += div_ticks;
        st->lane_insns_retired  += retired;
        st->broadcast_loads     += bcasts;
        st->syscall_dispatches  += syscalls;
    }
}

/* ============================================================================
 * 10. Top-Level Batch Dispatch Entry (`1 .. N` Lanes -> 8-Wide / 4-Wide Chunks)
 * ============================================================================ */

TRJITT_SIMD_API int64_t trjitt_simd_exec_batch(const TrjittSimdProgram *prog,
                                               TrjittNativeCtx * const *lanes,
                                               size_t lane_count,
                                               uint32_t backend,
                                               TrjittSimdStats *out_stats) {
    if (out_stats) memset(out_stats, 0, sizeof(*out_stats));
    if (!prog || !prog->insns) return -1;
    if (lane_count == 0U) return 0;
    if (!lanes) return -1;
    for (size_t i = 0; i < lane_count; i++) {
        if (!lanes[i]) return -1;
    }

    uint32_t eff = backend;
    if (eff == TRJITT_SIMD_BACKEND_AUTO) {
        eff = trjitt_simd_best_backend();
    } else if (eff == TRJITT_SIMD_BACKEND_AVX512) {
        if (!trjitt_simd_has_avx512()) return -1;
    } else if (eff == TRJITT_SIMD_BACKEND_AVX2) {
        if (!trjitt_simd_has_avx2()) return -1;
    } else if (eff != TRJITT_SIMD_BACKEND_PORTABLE) {
        return -1;
    }

    uint32_t chunk_w = (eff == TRJITT_SIMD_BACKEND_AVX512) ? 8U : 4U;
    if (out_stats) {
        out_stats->effective_backend = eff;
        out_stats->vector_width      = chunk_w;
    }

    for (size_t base = 0; base < lane_count; base += chunk_w) {
        uint32_t n = (lane_count - base >= chunk_w) ? chunk_w : (uint32_t)(lane_count - base);
        TrjittNativeCtx *sub[8];
        uint8_t *saved_ro_ptr[8];
        uint64_t saved_ro_len[8];
        uint64_t saved_ro_va[8];
        uint8_t  bound_ro[8];

        for (uint32_t i = 0; i < n; i++) {
            sub[i] = lanes[base + i];
            if (sub[i]->rodata_ptr == NULL && prog->rodata_owned != NULL) {
                saved_ro_ptr[i] = sub[i]->rodata_ptr;
                saved_ro_len[i] = sub[i]->rodata_len;
                saved_ro_va[i]  = sub[i]->rodata_vaddr;
                sub[i]->rodata_ptr   = prog->rodata_owned;
                sub[i]->rodata_len   = prog->rodata_len;
                sub[i]->rodata_vaddr = prog->rodata_vaddr;
                bound_ro[i] = 1U;
            } else {
                bound_ro[i] = 0U;
            }
        }

#if defined(__x86_64__) || defined(_M_X64)
        if (eff == TRJITT_SIMD_BACKEND_AVX512) {
            simd_run_chunk_avx512(prog, sub, n, out_stats);
        } else if (eff == TRJITT_SIMD_BACKEND_AVX2) {
            simd_run_chunk_avx2(prog, sub, n, out_stats);
        } else
#endif
        {
            simd_run_chunk_portable(prog, sub, n, out_stats);
        }

        for (uint32_t i = 0; i < n; i++) {
            if (bound_ro[i]) {
                sub[i]->rodata_ptr   = saved_ro_ptr[i];
                sub[i]->rodata_len   = saved_ro_len[i];
                sub[i]->rodata_vaddr = saved_ro_va[i];
            }
        }
    }
    return 0;
}

/* ============================================================================
 * 11. Scalar guest access shared with the native 8-lane backend (`ffi/trjitt_simd8.c`)
 * ============================================================================ */

#include "trjitt_simd8.h"

int trjitti_guest_load(const TrjittSimdProgram *prog, const TrjittNativeCtx *ctx,
                       uint64_t vaddr, uint8_t width, uint64_t *out_val,
                       uint8_t *out_fault_kind) {
    return simd_guest_load(prog, ctx, vaddr, width, out_val, out_fault_kind);
}

int trjitti_guest_store(const TrjittSimdProgram *prog, TrjittNativeCtx *ctx,
                        const uint64_t lane_regs[11], int64_t *inout_cu,
                        uint64_t vaddr, uint8_t width, uint64_t val,
                        uint8_t *out_fault_kind) {
    return simd_guest_store(prog, ctx, lane_regs, inout_cu, vaddr, width, val, out_fault_kind);
}
