/*
 * tests/slot_spec_conformance.c
 * Conformance and timing test for per-slot partial evaluation through the host C ABI
 * (`trjitt_host_specialize_for_slot` and `trjitt_host_specialize_resume`, include/trjitt_host.h),
 * on the unmodified mainnet images
 *
 *   corpus/mainnet/spl_token.so       TransferChecked
 *   corpus/mainnet/spl_token_2022.so  TransferChecked, mint carrying a TransferFeeConfig extension
 *   corpus/mainnet/spl_token_2022.so  TransferChecked, plain mint and token accounts (no extensions)
 *
 * An envelope is N calls with the same accounts and instruction shape and different amounts and
 * balances. For each envelope:
 *
 *   1. the image is loaded and relocated here, cross-checked against `lean_svm_jit_parse_elf`,
 *      compiled with `trjitt_host_compile_with_config` and run on every call; each run must match
 *      the ELF-path handle (`lean_svm_jit_compile_program_with_mode` + `trjitt_host_exec_program`)
 *      and the expected token accounting;
 *   2. the unknown-input mask is derived from observations only: a byte is unknown iff it differs
 *      between two calls' initial inputs or a call changes it; everything else is frozen;
 *   3. `trjitt_host_specialize_for_slot` is called with call 0 as the template; the result must
 *      be certified for spl_token.so (Token-2022 may return the unspecialized program);
 *   4. the specialized program must reproduce exit code, compute units, r0, halt pc, input, stack
 *      and heap of the generic program on every call, and exit code, compute units, halt pc and
 *      input at the compute budgets of call 0 from 0 to used + 1 (all of them when the call uses
 *      at most 8192 units);
 *   5. a control flips one frozen instruction-data byte and reports whether the two programs
 *      then agree (informational: such a context is outside the environment);
 *   6. `trjitt_host_specialize_resume` is called with the same template and mask, once with
 *      flags 0 and once with `TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS` (the syscall callback below
 *      gives the memory and logging syscalls their standard effect on registers and memory).
 *      A call is run as a host runs it: registers, stack and heap from the snapshot and the
 *      budget less `skipped_steps`, or the generic program when the budget is smaller than
 *      that. Every call and every swept budget of call 0 must reproduce the generic outcome;
 *   7. the programs are timed on call 0, best of 5 interleaved rounds; before each execution
 *      memcpy restores every byte a run changes (checked against the full buffers each round),
 *      from the snapshot for a resume program.
 *
 * Build and run from the repository root:
 *   cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/slot_spec_conformance.c -L.lake/build/lib \
 *      -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o slot_spec_conformance && ./slot_spec_conformance
 *
 * `-DSLOT_SPEC_TIMING_ITERS=<n>` changes the executions per timing round (default 20000) and
 * `-DSLOT_SPEC_MAX_PREFIX_STEPS=<n>` the ahead-of-time evaluation bound (default 16384).
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef SLOT_SPEC_TIMING_ITERS
#define SLOT_SPEC_TIMING_ITERS 20000U
#endif
#ifndef SLOT_SPEC_MAX_PREFIX_STEPS
#define SLOT_SPEC_MAX_PREFIX_STEPS 16384U
#endif

#define N_CALLS       8
#define TIMING_ROUNDS 5
#define CU_LIMIT      200000
#define INPUT_CAP     65536U
#define STACK_CAP     262144U
#define HEAP_CAP      65536U

#define MM_STACK 0x200000000ULL
#define MM_HEAP  0x300000000ULL
#define MM_INPUT 0x400000000ULL

static int g_failures;

__attribute__((format(printf, 1, 2)))
static void fail(const char *fmt, ...) {
    va_list ap;
    printf("  [FAIL] ");
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    printf("\n");
    g_failures++;
}

static void *xmalloc(size_t n) {
    void *p = malloc(n > 0 ? n : 1);
    if (!p) { fprintf(stderr, "out of memory (%zu bytes)\n", n); exit(2); }
    return p;
}

static void *xcalloc(size_t n) {
    void *p = calloc(1, n > 0 ? n : 1);
    if (!p) { fprintf(stderr, "out of memory (%zu bytes)\n", n); exit(2); }
    return p;
}

static inline void wr_u16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static inline void wr_u32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void wr_u64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static inline uint16_t rd_u16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static inline uint32_t rd_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t rd_u64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint8_t *read_entire_file(const char *path, uint64_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    uint8_t *buf = (uint8_t *)xmalloc((size_t)sz);
    size_t rd = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    if (rd != (size_t)sz) { free(buf); return NULL; }
    *out_len = (uint64_t)sz;
    return buf;
}

/* ============================================================================
 * Section-based sBPF v0..v2 ELF loader.
 *
 * `trjitt_host_compile_with_config` and `trjitt_host_specialize_for_slot` take relocated `.text`
 * and the host supplies the mapped read-only image; the C ABI has no accessor for either, so
 * this follows `Trjitt.ElfReloc.loadRelocatedElf` (section path): internal calls in the text are
 * `src = 1` with a pc-relative immediate, syscalls are `src = 0` with the Murmur3-32 name hash,
 * and the text embedded in the read-only image keeps the runtime's call encoding.
 * ============================================================================ */

static uint32_t rotl32(uint32_t x, unsigned r) { return (x << r) | (x >> (32U - r)); }

static uint32_t murmur3_32(const uint8_t *key, size_t len) {
    const uint32_t c1 = 0xcc9e2d51U, c2 = 0x1b873593U;
    uint32_t h = 0;
    size_t blocks = len / 4U;
    for (size_t i = 0; i < blocks; i++) {
        uint32_t k = rd_u32(key + 4U * i);
        k *= c1; k = rotl32(k, 15); k *= c2;
        h ^= k; h = rotl32(h, 13); h = h * 5U + 0xe6546b64U;
    }
    const uint8_t *tail = key + 4U * blocks;
    size_t rem = len & 3U;
    uint32_t k = 0;
    if (rem >= 3U) k ^= (uint32_t)tail[2] << 16;
    if (rem >= 2U) k ^= (uint32_t)tail[1] << 8;
    if (rem >= 1U) {
        k ^= tail[0];
        k *= c1; k = rotl32(k, 15); k *= c2;
        h ^= k;
    }
    h ^= (uint32_t)len;
    h ^= h >> 16; h *= 0x85ebca6bU; h ^= h >> 13; h *= 0xc2b2ae35U; h ^= h >> 16;
    return h;
}

typedef struct ElfSection {
    uint32_t type;
    uint32_t link;
    uint64_t addr;
    uint64_t offset;
    uint64_t size;
} ElfSection;

typedef struct LoadedProgram {
    uint8_t *text;            /* relocated `.text` */
    uint64_t text_len;
    uint8_t *rodata;          /* mapped read-only image */
    uint64_t rodata_len;
    uint64_t rodata_vaddr;
    uint64_t text_vaddr;
    uint64_t entry_pc;
    uint64_t text_file_off;
    uint64_t rodata_file_off;
    uint32_t sbpf_ver;
    uint64_t relocs_applied;
} LoadedProgram;

static uint64_t sec_base(const ElfSection *s) { return s->addr != 0 ? s->addr : s->offset; }

static uint64_t sat_add(uint64_t a, uint64_t b) { return a <= UINT64_MAX - b ? a + b : UINT64_MAX; }

static uint64_t rebase(uint64_t addr) { return addr < 0x100000000ULL ? sat_add(addr, 0x100000000ULL) : addr; }

static void wr_lddw(uint8_t *insn, uint64_t imm) {
    wr_u32(insn + 4, (uint32_t)imm);
    wr_u32(insn + 12, (uint32_t)(imm >> 32));
}

static ElfSection read_section(const uint8_t *hdr) {
    ElfSection s;
    s.type   = rd_u32(hdr + 4);
    s.addr   = rd_u64(hdr + 16);
    s.offset = rd_u64(hdr + 24);
    s.size   = rd_u64(hdr + 32);
    s.link   = rd_u32(hdr + 40);
    return s;
}

static int name_is(const uint8_t *elf, uint64_t str_base, uint64_t str_end, uint32_t name,
                   const char *want) {
    uint64_t start = str_base + name;
    size_t want_len = strlen(want);
    uint64_t len = 0;
    while (start + len < str_end && elf[start + len] != 0) len++;
    return len == want_len && memcmp(elf + start, want, want_len) == 0;
}

static int mapped_range(const ElfSection *ro, size_t n_ro, uint64_t text_base, uint64_t text_end,
                        uint64_t addr, uint64_t len) {
    if (text_base <= addr && addr + len <= text_end) return 1;
    for (size_t i = 0; i < n_ro; i++) {
        uint64_t base = sec_base(&ro[i]);
        if (base <= addr && addr + len <= base + ro[i].size) return 1;
    }
    return 0;
}

static int touches_mapped(const ElfSection *ro, size_t n_ro, uint64_t addr, uint64_t len) {
    for (size_t i = 0; i < n_ro; i++) {
        uint64_t base = sec_base(&ro[i]);
        if (addr < base + ro[i].size && base < addr + len) return 1;
    }
    return 0;
}

#define MAX_RO_SECTIONS 16

/* Returns NULL on success, otherwise the reason the image was refused. */
static const char *load_program(const uint8_t *elf, uint64_t n, LoadedProgram *out) {
    memset(out, 0, sizeof(*out));
    if (n < 64U || elf[0] != 0x7fU || elf[1] != 'E' || elf[2] != 'L' || elf[3] != 'F' ||
        elf[4] != 2U || elf[5] != 1U) {
        return "not an ELF64 little-endian image";
    }
    uint16_t e_machine = rd_u16(elf + 18);
    if (e_machine != 247U && e_machine != 263U) return "unsupported e_machine";
    uint64_t e_entry   = rd_u64(elf + 24);
    uint64_t e_shoff   = rd_u64(elf + 40);
    uint32_t e_flags   = rd_u32(elf + 48);
    uint16_t shentsize = rd_u16(elf + 58);
    uint16_t shnum     = rd_u16(elf + 60);
    uint16_t shstrndx  = rd_u16(elf + 62);
    if (e_flags > 2U || shnum == 0U || e_shoff == 0U) {
        return "this loader handles section-based sBPF v0..v2 images only";
    }
    if (shentsize < 64U || e_shoff > n || (uint64_t)shnum * shentsize > n - e_shoff ||
        shstrndx >= shnum) {
        return "invalid section header table";
    }
    const uint8_t *sh_table = elf + e_shoff;
    ElfSection shstr = read_section(sh_table + (size_t)shstrndx * shentsize);
    if (shstr.type == 8U || shstr.offset > n || shstr.size > n - shstr.offset) {
        return "invalid section name table";
    }
    uint64_t str_base = shstr.offset, str_end = shstr.offset + shstr.size;

    ElfSection ro[MAX_RO_SECTIONS];
    size_t n_ro = 0;
    ElfSection text = {0}, dynsym = {0}, dynstr = {0}, strtab = {0}, reldyn = {0};
    int has_text = 0, has_dynsym = 0, has_dynstr = 0, has_strtab = 0, has_reldyn = 0;
    for (uint16_t i = 0; i < shnum; i++) {
        const uint8_t *hdr = sh_table + (size_t)i * shentsize;
        ElfSection s = read_section(hdr);
        uint32_t name = rd_u32(hdr);
        if (s.type != 8U && (s.offset > n || s.size > n - s.offset)) return "section out of file bounds";
        int is_text = name_is(elf, str_base, str_end, name, ".text");
        if (is_text || name_is(elf, str_base, str_end, name, ".rodata") ||
            name_is(elf, str_base, str_end, name, ".data.rel.ro") ||
            name_is(elf, str_base, str_end, name, ".eh_frame")) {
            if (n_ro == MAX_RO_SECTIONS) return "too many read-only sections";
            ro[n_ro++] = s;
            if (is_text) { text = s; has_text = 1; }
        } else if (name_is(elf, str_base, str_end, name, ".dynsym")) {
            dynsym = s; has_dynsym = 1;
        } else if (name_is(elf, str_base, str_end, name, ".dynstr")) {
            dynstr = s; has_dynstr = 1;
        } else if (name_is(elf, str_base, str_end, name, ".strtab")) {
            strtab = s; has_strtab = 1;
        } else if (name_is(elf, str_base, str_end, name, ".rel.dyn")) {
            reldyn = s; has_reldyn = 1;
        } else if (s.type == 11U && !has_dynsym) {
            dynsym = s; has_dynsym = 1;
        } else if (s.type == 9U && !has_reldyn) {
            reldyn = s; has_reldyn = 1;
        }
    }
    if (!has_dynstr && has_dynsym && dynsym.link < shnum) {
        dynstr = read_section(sh_table + (size_t)dynsym.link * shentsize);
        if (dynstr.offset > n || dynstr.size > n - dynstr.offset) return "invalid .dynstr";
        has_dynstr = 1;
    }
    if (!has_dynstr && has_strtab) { dynstr = strtab; has_dynstr = 1; }
    if (!has_text || text.size == 0U || (text.size & 7U) != 0U || text.type == 8U) {
        return "missing or invalid .text section";
    }
    if (!has_reldyn || reldyn.type == 8U) return "no .rel.dyn section (PT_DYNAMIC fallback not implemented here)";

    for (size_t i = 1; i < n_ro; i++) {
        ElfSection key = ro[i];
        size_t j = i;
        while (j > 0 && sec_base(&ro[j - 1]) > sec_base(&key)) { ro[j] = ro[j - 1]; j--; }
        ro[j] = key;
    }
    uint64_t text_base = sec_base(&text), text_end = text_base + text.size;
    uint64_t lowest = sec_base(&ro[0]), highest = text_end;
    for (size_t i = 0; i < n_ro; i++) {
        uint64_t end = sec_base(&ro[i]) + ro[i].size;
        if (end > highest) highest = end;
    }
    if (highest - lowest > (256ULL << 20)) return "read-only image too large";
    uint64_t ro_len = highest - lowest, text_off = text_base - lowest, num_slots = text.size / 8U;

    uint8_t *img = (uint8_t *)xcalloc((size_t)ro_len);
    uint8_t *is_rel32 = (uint8_t *)xcalloc((size_t)num_slots);
    uint8_t *orig_regs = (uint8_t *)xmalloc((size_t)num_slots);
    const char *err = NULL;

    for (size_t i = 0; i < n_ro; i++) {
        if (ro[i].size > 0U && ro[i].type != 8U) {
            memcpy(img + (sec_base(&ro[i]) - lowest), elf + ro[i].offset, (size_t)ro[i].size);
        }
    }
    for (uint64_t pc = 0; pc < num_slots; pc++) orig_regs[pc] = img[text_off + pc * 8U + 1U];

    uint64_t n_rel = reldyn.size / 16U;
    const uint8_t *rel = elf + reldyn.offset;
    for (uint64_t i = 0; i < n_rel; i++) {
        uint64_t r_off = rd_u64(rel + i * 16U);
        uint32_t r_type = (uint32_t)rd_u64(rel + i * 16U + 8U);
        if (r_type == 10U && r_off >= text_base && r_off < text_end && ((r_off - text_base) & 7U) == 0U) {
            is_rel32[(r_off - text_base) / 8U] = 1U;
        }
    }

    /* Legacy pc-relative internal calls that no relocation covers: tag `src = 1`. */
    for (uint64_t pc = 0; pc < num_slots; ) {
        uint8_t *insn = img + text_off + pc * 8U;
        if (insn[0] == 0x18U) { pc += 2U; continue; }
        if (insn[0] == 0x85U && (insn[1] >> 4) == 0U) {
            uint32_t imm = rd_u32(insn + 4);
            if (imm != 0xFFFFFFFFU && !is_rel32[pc]) {
                int64_t tgt = (int64_t)pc + 1 + (int64_t)(int32_t)imm;
                if (tgt < 0 || (uint64_t)tgt >= num_slots) { err = "internal call out of bounds"; goto done; }
                insn[1] = (uint8_t)(insn[1] | 0x10U);
            }
        }
        pc += 1U;
    }

    for (uint64_t i = 0; i < n_rel; i++) {
        uint64_t r_off  = rd_u64(rel + i * 16U);
        uint64_t r_info = rd_u64(rel + i * 16U + 8U);
        uint32_t r_type = (uint32_t)(r_info & 0xFFFFFFFFULL);
        uint64_t r_sym  = r_info >> 32;
        const uint8_t *sym = NULL;
        if (r_type == 1U || r_type == 10U) {
            if (!has_dynsym || dynsym.type == 8U) { err = "symbol relocation without .dynsym"; goto done; }
            if (r_sym > (n - dynsym.offset) / 24U || dynsym.offset + r_sym * 24U + 24U > n) {
                err = "relocation symbol out of bounds"; goto done;
            }
            sym = elf + dynsym.offset + r_sym * 24U;
        }
        if (r_type == 0U) {
            continue;
        } else if (r_type == 1U) {                      /* R_BPF_64_64 */
            if (!mapped_range(ro, n_ro, text_base, text_end, r_off, 16U)) {
                err = "R_BPF_64_64 target outside mapped sections"; goto done;
            }
            uint8_t *insn = img + (r_off - lowest);
            wr_lddw(insn, rebase(sat_add(rd_u64(sym + 8), (uint64_t)rd_u32(insn + 4))));
        } else if (r_type == 8U) {                      /* R_BPF_64_RELATIVE */
            if (r_off >= text_base && r_off < text_end) {
                if (!mapped_range(ro, n_ro, text_base, text_end, r_off, 16U)) {
                    err = "R_BPF_64_RELATIVE .text target out of bounds"; goto done;
                }
                uint8_t *insn = img + (r_off - lowest);
                wr_lddw(insn, rebase((uint64_t)rd_u32(insn + 4) | ((uint64_t)rd_u32(insn + 12) << 32)));
            } else if (mapped_range(ro, n_ro, text_base, text_end, r_off, 8U)) {
                uint8_t *slot = img + (r_off - lowest);
                uint64_t raw = rd_u64(slot);
                if ((uint32_t)raw == 0U && (uint32_t)(raw >> 32) > 1U) raw = raw >> 32;
                wr_u64(slot, rebase(raw));
            } else {
                /* A target the runtime never maps changes nothing the program sees. */
                if (r_off > n || 8U > n - r_off || touches_mapped(ro, n_ro, r_off, 8U)) {
                    err = "R_BPF_64_RELATIVE data target outside mapped sections"; goto done;
                }
                continue;
            }
        } else if (r_type == 10U) {                     /* R_BPF_64_32 */
            if (!has_dynstr || dynstr.type == 8U) { err = "R_BPF_64_32 without .dynstr"; goto done; }
            if (!mapped_range(ro, n_ro, text_base, text_end, r_off, 8U)) {
                err = "R_BPF_64_32 target outside mapped sections"; goto done;
            }
            uint8_t *insn = img + (r_off - lowest);
            uint32_t st_name  = rd_u32(sym);
            uint16_t st_shndx = rd_u16(sym + 6);
            uint64_t st_value = rd_u64(sym + 8);
            if (st_shndx != 0U && st_value >= text_base && st_value < sat_add(text_base, text.size)) {
                if (r_off < text_base || r_off >= text_end) { err = "internal call relocation outside .text"; goto done; }
                int64_t call_pc = (int64_t)((r_off - text_base) / 8U);
                int64_t tgt_pc  = (int64_t)((st_value - text_base) / 8U);
                insn[1] = (uint8_t)((insn[1] & 0x0FU) | 0x10U);
                wr_u32(insn + 4, (uint32_t)(int32_t)(tgt_pc - (call_pc + 1)));
            } else {
                uint64_t start = dynstr.offset + st_name, lim = dynstr.offset + dynstr.size, len = 0;
                while (start + len < lim && elf[start + len] != 0) len++;
                insn[1] = (uint8_t)(insn[1] & 0x0FU);
                wr_u32(insn + 4, start < lim ? murmur3_32(elf + start, (size_t)len) : murmur3_32(elf, 0));
            }
        } else {
            err = "unsupported relocation type"; goto done;
        }
        out->relocs_applied++;
    }

    uint64_t text_vaddr = rebase(text_base);
    uint64_t entry_off = UINT64_MAX;
    if (e_entry >= text_vaddr) entry_off = e_entry - text_vaddr;
    else if (sat_add(e_entry, 0x100000000ULL) >= text_vaddr) entry_off = sat_add(e_entry, 0x100000000ULL) - text_vaddr;
    if ((entry_off & 7U) != 0U || entry_off >= text.size) { err = "entry point out of .text bounds"; goto done; }

    out->text = (uint8_t *)xmalloc((size_t)text.size);
    memcpy(out->text, img + text_off, (size_t)text.size);
    out->text_len = text.size;

    /* The mapped image shows the runtime's call encoding: the ELF's register byte on every
     * call and the Murmur3-32 of the 64-bit target pc on internal ones. */
    for (uint64_t pc = 0; pc < num_slots; ) {
        const uint8_t *t = out->text + pc * 8U;
        if (t[0] == 0x18U) { pc += 2U; continue; }
        if (t[0] == 0x85U) {
            uint8_t *m = img + text_off + pc * 8U;
            m[1] = orig_regs[pc];
            if ((t[1] >> 4) == 1U) {
                int64_t tgt = (int64_t)pc + 1 + (int64_t)(int32_t)rd_u32(t + 4);
                if (tgt >= 0) {
                    uint8_t le_pc[8];
                    wr_u64(le_pc, (uint64_t)tgt);
                    wr_u32(m + 4, murmur3_32(le_pc, 8));
                }
            }
        }
        pc += 1U;
    }

    out->rodata          = img;
    out->rodata_len      = ro_len;
    out->rodata_vaddr    = rebase(lowest);
    out->text_vaddr      = text_vaddr;
    out->entry_pc        = entry_off / 8U;
    out->text_file_off   = text.offset;
    out->rodata_file_off = ro[0].offset;
    out->sbpf_ver        = e_flags;
    img = NULL;

done:
    free(img);
    free(is_rel32);
    free(orig_regs);
    return err;
}

static void free_program(LoadedProgram *p) {
    free(p->text);
    free(p->rodata);
    memset(p, 0, sizeof(*p));
}

/* ============================================================================
 * Host syscalls (flat regions), as in tests/simd_batch_conformance.c.
 * ============================================================================ */

#define HASH_SOL_MEMCPY     0x717cc4a3U
#define HASH_SOL_MEMMOVE    0x434371f8U
#define HASH_SOL_MEMSET     0x3770fb22U
#define HASH_SOL_MEMCMP     0x5fdcde31U
#define HASH_SOL_LOG        0x207559bdU
#define HASH_SOL_LOG_64     0x5c2a3178U
#define HASH_SOL_LOG_PUBKEY 0x7ef088caU
#define HASH_SOL_LOG_CU     0x52ba5096U
#define HASH_SOL_GET_CLOCK  0xd56b5fe9U
#define HASH_SOL_ALLOC_FREE 0x83f00e8fU

typedef struct HostEnv {
    uint64_t heap_bump;
    uint64_t log_calls;
} HostEnv;

static uint8_t *translate(TrjittNativeCtx *c, uint64_t va, uint64_t len, int wr) {
    if (va >= MM_INPUT && c->input_ptr) {
        uint64_t off = va - MM_INPUT, lim = wr ? c->input_wlen : c->input_len;
        if (off <= lim && len <= lim - off) return (wr ? c->input_wptr : c->input_ptr) + off;
        return NULL;
    }
    if (va >= MM_HEAP && c->heap_ptr) {
        uint64_t off = va - MM_HEAP, lim = wr ? c->heap_wlen : c->heap_len;
        if (off <= lim && len <= lim - off) return (wr ? c->heap_wptr : c->heap_ptr) + off;
        return NULL;
    }
    if (va >= MM_STACK && c->stack_ptr) {
        uint64_t off = va - MM_STACK, lim = wr ? c->stack_wlen : c->stack_len;
        if (off <= lim && len <= lim - off) return (wr ? c->stack_wptr : c->stack_ptr) + off;
        return NULL;
    }
    if (!wr && c->rodata_ptr && va >= c->rodata_vaddr) {
        uint64_t off = va - c->rodata_vaddr;
        if (off <= c->rodata_len && len <= c->rodata_len - off) return c->rodata_ptr + off;
    }
    return NULL;
}

static int charge(TrjittNativeCtx *c, uint64_t cost) {
    if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 0; }
    c->cu -= (int64_t)cost;
    return 1;
}

static int64_t host_syscall_cb(TrjittNativeCtx *c) {
    HostEnv *env = (HostEnv *)c->user_data;
    switch (c->syscall_id) {
        case HASH_SOL_MEMCPY:
        case HASH_SOL_MEMMOVE: {
            uint64_t dst = c->regs[1], src = c->regs[2], n = c->regs[3];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            if (n > 0U) {
                uint8_t *dp = translate(c, dst, n, 1);
                const uint8_t *sp = translate(c, src, n, 0);
                if (!dp || !sp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memmove(dp, sp, (size_t)n);
            }
            break;
        }
        case HASH_SOL_MEMSET: {
            uint64_t dst = c->regs[1], val = c->regs[2], n = c->regs[3];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            if (n > 0U) {
                uint8_t *dp = translate(c, dst, n, 1);
                if (!dp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memset(dp, (int)(val & 0xFFU), (size_t)n);
            }
            break;
        }
        case HASH_SOL_MEMCMP: {
            uint64_t s1 = c->regs[1], s2 = c->regs[2], n = c->regs[3], res_va = c->regs[4];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            uint8_t *rp = translate(c, res_va, 4U, 1);
            if (!rp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            int32_t diff = 0;
            if (n > 0U) {
                const uint8_t *p1 = translate(c, s1, n, 0);
                const uint8_t *p2 = translate(c, s2, n, 0);
                if (!p1 || !p2) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                for (uint64_t k = 0; k < n; k++) {
                    if (p1[k] != p2[k]) { diff = (int32_t)p1[k] - (int32_t)p2[k]; break; }
                }
            }
            memcpy(rp, &diff, 4);
            break;
        }
        case HASH_SOL_GET_CLOCK: {
            if (!charge(c, 140U)) return 1;
            uint8_t *dst = translate(c, c->regs[1], 40U, 1);
            if (!dst) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            memset(dst, 0, 40U);
            wr_u64(dst + 0, 482653434ULL);   /* slot */
            wr_u64(dst + 16, 695ULL);        /* epoch */
            wr_u64(dst + 32, 1766000000ULL); /* unix_timestamp */
            break;
        }
        case HASH_SOL_ALLOC_FREE: {
            uint64_t sz = c->regs[1], free_va = c->regs[2];
            if (free_va != 0U) { c->regs[0] = 0U; return 0; }
            uint64_t aligned = (env->heap_bump + 7U) & ~7ULL;
            if (aligned > c->heap_wlen || sz > c->heap_wlen - aligned) {
                c->regs[0] = 0U;
            } else {
                c->regs[0] = MM_HEAP + aligned;
                env->heap_bump = aligned + sz;
            }
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_LOG: {
            uint64_t len = c->regs[2];
            if (!charge(c, len > 100U ? len : 100U)) return 1;
            env->log_calls++;
            break;
        }
        case HASH_SOL_LOG_64:
        case HASH_SOL_LOG_PUBKEY:
        case HASH_SOL_LOG_CU: {
            if (!charge(c, 100U)) return 1;
            env->log_calls++;
            break;
        }
        default:
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            return 1;
    }
    c->regs[0] = 0U;
    trjitt_host_regions_unchanged(c);
    return 0;
}

/* ============================================================================
 * Solana ABIv1 serialized input for SPL Token / Token-2022 `TransferChecked`
 * (layout of tests/simd_batch_conformance.c, with per-call balances).
 * ============================================================================ */

typedef struct InputLayout {
    size_t len;
    size_t src_data_off;
    size_t dst_data_off;
    size_t ix_data_off;
} InputLayout;

static InputLayout build_transfer_checked_input(uint8_t *buf, int token_2022, int fee_ext, uint64_t amount,
                                                uint64_t src_balance, uint64_t dst_balance,
                                                uint8_t decimals) {
    /* Accounts: [0] source token account, [1] mint, [2] destination token account,
     * [3] authority (signer); then instruction data (tag 12, u64 amount, u8 decimals) and the
     * program id. */
    static const uint8_t SPL_TOKEN_ID[32] = {
        6,  221, 246, 225, 215, 101, 161, 147, 217, 203, 225,
        70, 206, 235, 121, 172, 28,  180, 133, 237, 95,  91,
        55, 145, 58,  140, 245, 133, 126, 255, 0,   169
    };
    static const uint8_t SPL_TOKEN_2022_ID[32] = {
        6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
        188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
        13,  39,  254, 189, 249, 40,  216, 161, 139, 252
    };
    uint8_t prog_id[32], mint_pk[32], src_pk[32], dst_pk[32], auth_pk[32], sys_pk[32];
    memcpy(prog_id, token_2022 ? SPL_TOKEN_2022_ID : SPL_TOKEN_ID, 32);
    memset(mint_pk, 0x33, 32);
    memset(src_pk,  0x44, 32);
    memset(dst_pk,  0x55, 32);
    memset(auth_pk, 0x66, 32);
    memset(sys_pk,  0x00, 32);

    /* Mint: 82 B, or 278 B with a TransferFeeConfig extension (1.00%, capped at 5000). */
    uint8_t mint_data[512];
    memset(mint_data, 0, sizeof(mint_data));
    size_t mint_len = 82U;
    wr_u32(mint_data + 0, 1U);                 /* COption::Some mint_authority */
    memcpy(mint_data + 4, auth_pk, 32);
    wr_u64(mint_data + 36, 1000000000000ULL);  /* supply */
    mint_data[44] = decimals;
    mint_data[45] = 1U;                        /* is_initialized */
    if (fee_ext) {
        mint_data[165] = 1U;                   /* AccountType::Mint */
        wr_u16(mint_data + 166, 1U);           /* ExtensionType::TransferFeeConfig */
        wr_u16(mint_data + 168, 108U);
        memcpy(mint_data + 170, auth_pk, 32);  /* transfer_fee_config_authority */
        memcpy(mint_data + 202, auth_pk, 32);  /* withdraw_withheld_authority */
        wr_u64(mint_data + 234, 0ULL);         /* withheld_amount */
        wr_u64(mint_data + 242, 0ULL);         /* older_transfer_fee { epoch, max_fee, bps } */
        wr_u64(mint_data + 250, 5000ULL);
        wr_u16(mint_data + 258, 100U);
        wr_u64(mint_data + 260, 0ULL);         /* newer_transfer_fee { epoch, max_fee, bps } */
        wr_u64(mint_data + 268, 5000ULL);
        wr_u16(mint_data + 276, 100U);
        mint_len = 278U;
    }

    /* Token accounts: 165 B, or 182 B with ImmutableOwner and TransferFeeAmount. */
    uint8_t src_data[256], dst_data[256];
    memset(src_data, 0, sizeof(src_data));
    memset(dst_data, 0, sizeof(dst_data));
    size_t tok_len = 165U;
    memcpy(src_data + 0,  mint_pk, 32);
    memcpy(src_data + 32, auth_pk, 32);
    wr_u64(src_data + 64, src_balance);
    src_data[108] = 1U;                        /* AccountState::Initialized */
    memcpy(dst_data + 0,  mint_pk, 32);
    memcpy(dst_data + 32, auth_pk, 32);
    wr_u64(dst_data + 64, dst_balance);
    dst_data[108] = 1U;
    if (fee_ext) {
        src_data[165] = 2U;                    /* AccountType::Account */
        wr_u16(src_data + 166, 7U);            /* ImmutableOwner */
        wr_u16(src_data + 168, 0U);
        wr_u16(src_data + 170, 2U);            /* TransferFeeAmount */
        wr_u16(src_data + 172, 8U);
        wr_u64(src_data + 174, 0ULL);
        dst_data[165] = 2U;
        wr_u16(dst_data + 166, 7U);
        wr_u16(dst_data + 168, 0U);
        wr_u16(dst_data + 170, 2U);
        wr_u16(dst_data + 172, 8U);
        wr_u64(dst_data + 174, 0ULL);
        tok_len = 182U;
    }

    InputLayout lay = {0};
    size_t pos = 0;
    wr_u64(buf + pos, 4ULL); pos += 8;

    const uint8_t *pks[4]     = { src_pk,  mint_pk, dst_pk,  auth_pk };
    const uint8_t *owners[4]  = { prog_id, prog_id, prog_id, sys_pk  };
    const uint8_t *datas[4]   = { src_data, mint_data, dst_data, NULL };
    const size_t   dlens[4]   = { tok_len,  mint_len,  tok_len,  0U   };
    const uint8_t  signers[4] = { 0, 0, 0, 1 };
    const uint8_t  writs[4]   = { 1, 0, 1, 0 };

    for (int a = 0; a < 4; a++) {
        buf[pos + 0] = 0xFFU;                  /* NON_DUP_MARKER */
        buf[pos + 1] = signers[a];
        buf[pos + 2] = writs[a];
        buf[pos + 3] = 0U;                     /* executable */
        wr_u32(buf + pos + 4, 0U);
        pos += 8;
        memcpy(buf + pos, pks[a], 32);    pos += 32;
        memcpy(buf + pos, owners[a], 32); pos += 32;
        wr_u64(buf + pos, 10000000ULL);   pos += 8;   /* lamports */
        wr_u64(buf + pos, dlens[a]);      pos += 8;   /* data_len */
        if (a == 0) lay.src_data_off = pos;
        if (a == 2) lay.dst_data_off = pos;
        if (dlens[a] > 0) memcpy(buf + pos, datas[a], dlens[a]);
        size_t aligned = (dlens[a] + 7U) & ~(size_t)7U;
        if (aligned > dlens[a]) memset(buf + pos + dlens[a], 0, aligned - dlens[a]);
        pos += aligned;
        memset(buf + pos, 0, 10240U); pos += 10240U;  /* MAX_PERMITTED_DATA_INCREASE */
        wr_u64(buf + pos, UINT64_MAX); pos += 8;      /* rent_epoch */
    }

    wr_u64(buf + pos, 10ULL); pos += 8;
    lay.ix_data_off = pos;
    buf[pos + 0] = 12U;                        /* TransferChecked */
    wr_u64(buf + pos + 1, amount);
    buf[pos + 9] = decimals;
    pos += 10;
    memcpy(buf + pos, prog_id, 32); pos += 32;
    lay.len = pos;
    return lay;
}

/* Offset of the instruction data, found by walking the serialized accounts. */
static size_t ix_data_offset(const uint8_t *in, size_t len) {
    if (len < 8U) return SIZE_MAX;
    uint64_t n_accounts = rd_u64(in);
    size_t off = 8;
    for (uint64_t a = 0; a < n_accounts; a++) {
        if (off >= len) return SIZE_MAX;
        if (in[off] == 0xFFU) {
            if (len - off < 88U) return SIZE_MAX;
            uint64_t data_len = rd_u64(in + off + 80);
            if (data_len > len) return SIZE_MAX;
            off += 88U + (size_t)data_len + 10240U;
            off = (off + 7U) & ~(size_t)7U;
            off += 8U;                         /* rent_epoch */
        } else {
            off += 8U;                         /* duplicate marker */
        }
    }
    return (off <= len && len - off >= 8U) ? off + 8U : SIZE_MAX;
}

/* ============================================================================
 * Execution fixture and outcomes
 * ============================================================================ */

typedef struct Fixture {
    LoadedProgram prog;
    size_t   input_len;
    uint8_t *zero_stack;    /* pristine images */
    uint8_t *zero_heap;
    uint8_t *input;         /* working buffers every run executes on */
    uint8_t *stack;
    uint8_t *heap;
    HostEnv  env;
} Fixture;

/* Reset the working buffers to a call's initial state and fill its context. */
static void prepare(Fixture *fx, const uint8_t *initial_input, int64_t cu, TrjittNativeCtx *ctx) {
    memcpy(fx->input, initial_input, fx->input_len);
    memcpy(fx->stack, fx->zero_stack, STACK_CAP);
    memcpy(fx->heap, fx->zero_heap, HEAP_CAP);
    memset(&fx->env, 0, sizeof(fx->env));
    memset(ctx, 0, sizeof(*ctx));
    ctx->regs[1]  = MM_INPUT;
    ctx->regs[10] = MM_STACK + ((fx->prog.sbpf_ver == 1U || fx->prog.sbpf_ver == 2U) ? STACK_CAP : 4096U);
    ctx->cu = cu;
    ctx->rodata_ptr   = fx->prog.rodata;
    ctx->rodata_len   = fx->prog.rodata_len;
    ctx->rodata_vaddr = fx->prog.rodata_vaddr;
    ctx->stack_ptr = fx->stack; ctx->stack_len = STACK_CAP;
    ctx->stack_wptr = fx->stack; ctx->stack_wlen = STACK_CAP;
    ctx->heap_ptr = fx->heap; ctx->heap_len = HEAP_CAP;
    ctx->heap_wptr = fx->heap; ctx->heap_wlen = HEAP_CAP;
    ctx->input_ptr = fx->input; ctx->input_len = fx->input_len;
    ctx->input_wptr = fx->input; ctx->input_wlen = fx->input_len;
    ctx->syscall_trampoline = host_syscall_cb;
    ctx->user_data = &fx->env;
}

typedef struct Outcome {
    int64_t  rc;
    uint32_t exit_code;
    int64_t  cu;
    uint64_t r0;
    uint64_t halt_pc;
    uint8_t *input;
    uint8_t *stack;
    uint8_t *heap;
} Outcome;

static void outcome_alloc(Outcome *o, size_t input_len) {
    memset(o, 0, sizeof(*o));
    o->input = (uint8_t *)xmalloc(input_len);
    o->stack = (uint8_t *)xmalloc(STACK_CAP);
    o->heap  = (uint8_t *)xmalloc(HEAP_CAP);
}

static void outcome_free(Outcome *o) {
    free(o->input);
    free(o->stack);
    free(o->heap);
    memset(o, 0, sizeof(*o));
}

static void capture(Outcome *o, int64_t rc, const TrjittNativeCtx *c, const Fixture *fx) {
    o->rc        = rc;
    o->exit_code = c->exit_code;
    o->cu        = c->cu;
    o->r0        = c->regs[0];
    o->halt_pc   = c->halt_pc;
    memcpy(o->input, fx->input, fx->input_len);
    memcpy(o->stack, fx->stack, STACK_CAP);
    memcpy(o->heap, fx->heap, HEAP_CAP);
}

static void run_host(Fixture *fx, const TrjittHostProgram *prog, const uint8_t *initial_input,
                     int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    int64_t rc = trjitt_host_exec(prog, &ctx);
    capture(o, rc, &ctx, fx);
}

static void run_elf_handle(Fixture *fx, const LeanSvmCompiledProgram *prog,
                           const uint8_t *initial_input, int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    int64_t rc = trjitt_host_exec_program(prog, &ctx);
    capture(o, rc, &ctx, fx);
}

/* ============================================================================
 * Snapshot resume (`trjitt_host_specialize_resume`)
 * ============================================================================ */

#define N_RESUME 2

typedef struct ResumeVariant {
    const char *name;
    uint32_t flags;
    TrjittSlotResumeInfo info;
    TrjittHostProgram *prog;
    uint64_t code_len;
    uint8_t *stack_snap;        /* as returned: `stack_len` and `heap_len` bytes */
    uint8_t *heap_snap;
    /* How a matching call enters `prog`: from the snapshot when `info.ok`, otherwise as the
     * unspecialized program is entered. */
    uint64_t regs[11];
    const uint8_t *stack_src;
    const uint8_t *heap_src;
    int64_t skipped;
    Outcome call0;              /* call 0 at the full budget */
    double best_ns;
} ResumeVariant;

/* Run a call the way a host does: a budget below `skipped` runs the generic program; any other
 * enters the resume program with the snapshot registers, stack and heap and the budget less
 * `skipped`. Returns 1 when the generic program ran. */
static int run_resume(Fixture *fx, const TrjittHostProgram *generic, const ResumeVariant *v,
                      const uint8_t *initial_input, int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    if (cu < v->skipped) {
        int64_t rc = trjitt_host_exec(generic, &ctx);
        capture(o, rc, &ctx, fx);
        return 1;
    }
    memcpy(ctx.regs, v->regs, sizeof(ctx.regs));
    memcpy(fx->stack, v->stack_src, STACK_CAP);
    memcpy(fx->heap, v->heap_src, HEAP_CAP);
    ctx.cu = cu - v->skipped;
    int64_t rc = trjitt_host_exec(v->prog, &ctx);
    capture(o, rc, &ctx, fx);
    return 0;
}

static size_t count_diff(const uint8_t *a, const uint8_t *b, size_t len) {
    size_t n = 0;
    for (size_t i = 0; i < len; i++) n += a[i] != b[i];
    return n;
}

enum {
    D_RC = 1, D_EXIT = 2, D_CU = 4, D_R0 = 8, D_HALT = 16, D_INPUT = 32, D_STACK = 64, D_HEAP = 128,
    D_ALL = 255
};

static unsigned diff_outcomes(const Outcome *a, const Outcome *b, size_t input_len) {
    unsigned d = 0;
    if (a->rc != b->rc) d |= D_RC;
    if (a->exit_code != b->exit_code) d |= D_EXIT;
    if (a->cu != b->cu) d |= D_CU;
    if (a->r0 != b->r0) d |= D_R0;
    if (a->halt_pc != b->halt_pc) d |= D_HALT;
    if (memcmp(a->input, b->input, input_len) != 0) d |= D_INPUT;
    if (memcmp(a->stack, b->stack, STACK_CAP) != 0) d |= D_STACK;
    if (memcmp(a->heap, b->heap, HEAP_CAP) != 0) d |= D_HEAP;
    return d;
}

/* `r0` is part of the outcome only when the reference run exits successfully. */
static unsigned required_bits(const Outcome *ref, unsigned bits) {
    return ref->exit_code == TRJITT_HOST_EXIT_OK ? bits : (bits & ~(unsigned)D_R0);
}

static void describe_buffer_diff(const char *name, const uint8_t *a, const uint8_t *b, size_t len) {
    size_t first = len, count = 0;
    for (size_t i = 0; i < len; i++) {
        if (a[i] != b[i]) { if (first == len) first = i; count++; }
    }
    if (count > 0) {
        printf("           %s: %zu byte(s) differ, first at offset %zu (0x%02x vs 0x%02x)\n",
               name, count, first, a[first], b[first]);
    }
}

static void describe_diff(const char *a_name, const Outcome *a, const char *b_name, const Outcome *b,
                          size_t input_len) {
    printf("           %-13s rc=%" PRId64 " exit=%u cu=%" PRId64 " r0=0x%" PRIx64 " halt_pc=%" PRIu64 "\n",
           a_name, a->rc, a->exit_code, a->cu, a->r0, a->halt_pc);
    printf("           %-13s rc=%" PRId64 " exit=%u cu=%" PRId64 " r0=0x%" PRIx64 " halt_pc=%" PRIu64 "\n",
           b_name, b->rc, b->exit_code, b->cu, b->r0, b->halt_pc);
    describe_buffer_diff("input", a->input, b->input, input_len);
    describe_buffer_diff("stack", a->stack, b->stack, STACK_CAP);
    describe_buffer_diff("heap", a->heap, b->heap, HEAP_CAP);
}

/* ============================================================================
 * Timing: restore exactly the bytes a run of call 0 changes, then execute.
 * ============================================================================ */

#define MAX_SPANS 64
#define SPAN_GAP  256U

typedef struct Spans {
    size_t n;
    size_t off[MAX_SPANS];
    size_t len[MAX_SPANS];
} Spans;

/* Cover every byte where one of `others` differs from `pristine`. */
static void spans_build(Spans *sp, const uint8_t *pristine, const uint8_t *const *others,
                        size_t n_others, size_t len) {
    sp->n = 0;
    for (size_t i = 0; i < len; i++) {
        int differs = 0;
        for (size_t k = 0; k < n_others; k++) differs |= others[k][i] != pristine[i];
        if (!differs) continue;
        if (sp->n > 0 && i - (sp->off[sp->n - 1] + sp->len[sp->n - 1]) < SPAN_GAP) {
            sp->len[sp->n - 1] = i + 1U - sp->off[sp->n - 1];
        } else if (sp->n == MAX_SPANS) {
            sp->len[0] = i + 1U - sp->off[0];
            sp->n = 1;
        } else {
            sp->off[sp->n] = i;
            sp->len[sp->n] = 1;
            sp->n++;
        }
    }
}

static size_t spans_bytes(const Spans *sp) {
    size_t total = 0;
    for (size_t i = 0; i < sp->n; i++) total += sp->len[i];
    return total;
}

static inline void spans_restore(const Spans *sp, uint8_t *dst, const uint8_t *src) {
    for (size_t i = 0; i < sp->n; i++) memcpy(dst + sp->off[i], src + sp->off[i], sp->len[i]);
}

typedef struct RestorePlan {
    Spans input;
    Spans stack;
    Spans heap;
} RestorePlan;

static void sort_u64(uint64_t *v, size_t n) {
    for (size_t i = 1; i < n; i++) {
        uint64_t key = v[i];
        size_t j = i;
        while (j > 0 && v[j - 1] > key) { v[j] = v[j - 1]; j--; }
        v[j] = key;
    }
}

/* One timed program: the initial stack and heap its calls start from (the pristine images, or
 * the snapshot for a resume program), its entry context, and the outcome every call must have.
 * Every program restores the same spans, so the restore cost is the same for all of them. */
typedef struct TimedCase {
    const char *name;
    const TrjittHostProgram *prog;      /* NULL: restore and context setup alone */
    const uint8_t *stack_src;
    const uint8_t *heap_src;
    TrjittNativeCtx ctx;
    const Outcome *expect;
    uint64_t t[TIMING_ROUNDS];
    double best_ns;
    double med_ns;
} TimedCase;

static uint64_t timed_round(const TimedCase *c, Fixture *fx, const RestorePlan *plan,
                            const uint8_t *initial_input, uint32_t iters, uint64_t *unexpected) {
    volatile int64_t sink = 0;
    uint64_t t0 = now_ns();
    for (uint32_t i = 0; i < iters; i++) {
        spans_restore(&plan->input, fx->input, initial_input);
        spans_restore(&plan->stack, fx->stack, c->stack_src);
        spans_restore(&plan->heap, fx->heap, c->heap_src);
        fx->env.heap_bump = 0;
        fx->env.log_calls = 0;
        TrjittNativeCtx ctx = c->ctx;
        if (c->prog != NULL) {
            int64_t rc = trjitt_host_exec(c->prog, &ctx);
            if (rc != c->expect->rc || ctx.cu != c->expect->cu) (*unexpected)++;
        }
        sink += ctx.cu;
    }
    uint64_t dt = now_ns() - t0;
    (void)sink;
    return dt;
}

/* After a round: the working buffers hold the expected final state, and the restore plan
 * brings them back to the program's initial state exactly. */
static int round_state_ok(const TimedCase *c, Fixture *fx, const RestorePlan *plan,
                          const uint8_t *initial_input) {
    int ok = memcmp(fx->input, c->expect->input, fx->input_len) == 0 &&
             memcmp(fx->stack, c->expect->stack, STACK_CAP) == 0 &&
             memcmp(fx->heap, c->expect->heap, HEAP_CAP) == 0;
    spans_restore(&plan->input, fx->input, initial_input);
    spans_restore(&plan->stack, fx->stack, c->stack_src);
    spans_restore(&plan->heap, fx->heap, c->heap_src);
    return ok && memcmp(fx->input, initial_input, fx->input_len) == 0 &&
           memcmp(fx->stack, c->stack_src, STACK_CAP) == 0 &&
           memcmp(fx->heap, c->heap_src, HEAP_CAP) == 0;
}

/* ============================================================================
 * One envelope
 * ============================================================================ */

static const uint64_t AMOUNTS[N_CALLS] = {
    100ULL, 12345ULL, 50000ULL, 199999ULL, 250000ULL, 500000ULL, 777777ULL, 2500000ULL
};
static const uint64_t SRC_BALANCES[N_CALLS] = {
    1000000000ULL, 31337000ULL, 2500000000000ULL, 199999ULL,
    1000000ULL, 500001ULL, 987654321ULL, 2500000ULL
};
static const uint64_t DST_BALANCES[N_CALLS] = {
    500000ULL, 0ULL, 7ULL, 4242ULL, 18000000000000000ULL, 1ULL, 500000ULL, 123456789ULL
};

/* Every budget of a short run; for a long one the ends, the end of the prefix and every 7th. */
static int budget_selected(int64_t budget, int64_t used, int64_t prefix_steps) {
    return used <= 8192 || budget <= 64 || budget % 7 == 0 || budget + 3 >= used ||
           llabs(budget - prefix_steps) <= 2;
}

/* `token_2022` selects the program id the accounts are owned by; `fee_ext` gives the mint a
 * TransferFeeConfig extension and the token accounts their TransferFeeAmount records. Without
 * it the mint is the 82-byte base mint and the token accounts are the 165-byte base accounts
 * for either program. */
static void run_envelope(const char *label, const char *elf_path, int token_2022, int fee_ext) {
    int failures_before = g_failures;
    printf("== %s ==\n", label);

    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(elf_path, &elf_len);
    if (!elf) {
        fail("cannot read %s (run from the repository root)", elf_path);
        printf("%s: FAIL\n\n", label);
        return;
    }

    Fixture fx;
    memset(&fx, 0, sizeof(fx));
    const char *load_err = load_program(elf, elf_len, &fx.prog);
    if (load_err != NULL) {
        fail("loading %s: %s", elf_path, load_err);
        free(elf);
        printf("%s: FAIL\n\n", label);
        return;
    }
    const LoadedProgram *lp = &fx.prog;

    LeanSvmElfInfo info_elf;
    memset(&info_elf, 0, sizeof(info_elf));
    int64_t parse_rc = lean_svm_jit_parse_elf(elf, elf_len, &info_elf);
    if (parse_rc != 0) {
        fail("lean_svm_jit_parse_elf rc=%" PRId64, parse_rc);
    } else if (info_elf.sbpf_version != lp->sbpf_ver || info_elf.text_off != lp->text_file_off ||
               info_elf.text_len != lp->text_len || info_elf.rodata_off != lp->rodata_file_off ||
               info_elf.rodata_len != lp->rodata_len || info_elf.entry_pc != lp->entry_pc ||
               info_elf.text_vaddr != lp->text_vaddr || info_elf.rodata_vaddr != lp->rodata_vaddr) {
        fail("loader metadata disagrees with lean_svm_jit_parse_elf: version %u/%" PRIu64
             " text_off %" PRIu64 "/%" PRIu64 " text_len %" PRIu64 "/%" PRIu64
             " rodata_off %" PRIu64 "/%" PRIu64 " rodata_len %" PRIu64 "/%" PRIu64
             " entry_pc %" PRIu64 "/%" PRIu64 " text_vaddr 0x%" PRIx64 "/0x%" PRIx64
             " rodata_vaddr 0x%" PRIx64 "/0x%" PRIx64,
             lp->sbpf_ver, info_elf.sbpf_version, lp->text_file_off, info_elf.text_off,
             lp->text_len, info_elf.text_len, lp->rodata_file_off, info_elf.rodata_off,
             lp->rodata_len, info_elf.rodata_len, lp->entry_pc, info_elf.entry_pc,
             lp->text_vaddr, info_elf.text_vaddr, lp->rodata_vaddr, info_elf.rodata_vaddr);
    }
    printf("  image: sBPF v%u, %" PRIu64 " slots, entry pc %" PRIu64 ", text vaddr 0x%" PRIx64
           ", read-only image %" PRIu64 " B at 0x%" PRIx64 ", %" PRIu64 " relocations\n",
           lp->sbpf_ver, lp->text_len / 8U, lp->entry_pc, lp->text_vaddr, lp->rodata_len,
           lp->rodata_vaddr, lp->relocs_applied);

    /* 1. N calls of one envelope. */
    uint8_t *inputs[N_CALLS];
    InputLayout lay = {0};
    int shape_ok = 1;
    for (int i = 0; i < N_CALLS; i++) {
        inputs[i] = (uint8_t *)xcalloc(INPUT_CAP);
        InputLayout li = build_transfer_checked_input(inputs[i], token_2022, fee_ext, AMOUNTS[i],
                                                      SRC_BALANCES[i], DST_BALANCES[i], 6U);
        if (i == 0) lay = li;
        else if (li.len != lay.len || li.ix_data_off != lay.ix_data_off) shape_ok = 0;
    }
    if (!shape_ok) fail("calls of one envelope differ in shape");
    fx.input_len  = lay.len;
    fx.zero_stack = (uint8_t *)xcalloc(STACK_CAP);
    fx.zero_heap  = (uint8_t *)xcalloc(HEAP_CAP);
    fx.input      = (uint8_t *)xmalloc(INPUT_CAP);
    fx.stack      = (uint8_t *)xmalloc(STACK_CAP);
    fx.heap       = (uint8_t *)xmalloc(HEAP_CAP);

    Outcome gen[N_CALLS], spec[N_CALLS], tmp_a, tmp_b;
    for (int i = 0; i < N_CALLS; i++) {
        outcome_alloc(&gen[i], lay.len);
        outcome_alloc(&spec[i], lay.len);
    }
    outcome_alloc(&tmp_a, lay.len);
    outcome_alloc(&tmp_b, lay.len);

    TrjittHostProgram *generic = NULL, *specialized = NULL;
    LeanSvmCompiledProgram *elf_handle = NULL;
    uint8_t *mask = (uint8_t *)xcalloc(lay.len);
    TrjittSlotSpecInfo info;
    memset(&info, 0, sizeof(info));
    uint64_t generic_code_len = 0, specialized_code_len = 0;
    size_t frozen = 0;
    double best_gen_ns = 0.0, best_spec_ns = 0.0;

    /* The callback above gives `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`,
     * `sol_log_`, `sol_log_64_` and `sol_log_compute_units_` their standard effect on registers
     * and memory whenever it continues (snapshot copy, low-byte fill, first-difference `i32`
     * through `r4`, `r0 = 0`, no other register touched), so the flag is truthful for this host
     * and both settings are exercised. */
    ResumeVariant rv[N_RESUME];
    memset(rv, 0, sizeof(rv));
    rv[0].name = "resume";
    rv[0].flags = 0U;
    rv[1].name = "resume+stdmem";
    rv[1].flags = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS;
    for (int v = 0; v < N_RESUME; v++) {
        rv[v].stack_snap = (uint8_t *)xcalloc(STACK_CAP);
        rv[v].heap_snap  = (uint8_t *)xcalloc(HEAP_CAP);
        outcome_alloc(&rv[v].call0, lay.len);
    }

    /* 2. Generic program on every call. */
    const TrjittHostConfig cfg = {
        .text_vaddr = lp->text_vaddr,
        .max_call_depth = 64U,
        .stack_frame_size = 4096U,
        .enable_stack_frame_gaps = 0U,
        .flags = 0U,
    };
    int64_t rc = trjitt_host_compile_with_config(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                                 &cfg, &generic);
    if (rc != 0 || generic == NULL) {
        fail("trjitt_host_compile_with_config rc=%" PRId64, rc);
        goto cleanup;
    }
    generic_code_len = trjitt_host_code_len(generic);

    rc = lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &elf_handle);
    if (rc != 0 || elf_handle == NULL) {
        fail("lean_svm_jit_compile_program_with_mode rc=%" PRId64, rc);
        elf_handle = NULL;
    }

    for (int i = 0; i < N_CALLS; i++) {
        run_host(&fx, generic, inputs[i], CU_LIMIT, &gen[i]);
        const Outcome *g = &gen[i];
        if (g->rc != 0 || g->exit_code != TRJITT_HOST_EXIT_OK || g->r0 != 0U) {
            fail("generic call %d did not succeed: rc=%" PRId64 " exit=%u r0=0x%" PRIx64
                 " halt_pc=%" PRIu64 " cu=%" PRId64,
                 i, g->rc, g->exit_code, g->r0, g->halt_pc, g->cu);
        } else {
            uint64_t fee = 0;
            if (fee_ext) {
                fee = (AMOUNTS[i] * 100ULL + 9999ULL) / 10000ULL;
                if (fee > 5000ULL) fee = 5000ULL;
            }
            uint64_t new_src = rd_u64(g->input + lay.src_data_off + 64);
            uint64_t new_dst = rd_u64(g->input + lay.dst_data_off + 64);
            uint64_t withheld = fee_ext ? rd_u64(g->input + lay.dst_data_off + 174) : 0;
            if (new_src != SRC_BALANCES[i] - AMOUNTS[i] ||
                new_dst != DST_BALANCES[i] + AMOUNTS[i] - fee || withheld != fee) {
                fail("generic call %d token accounting: source %" PRIu64 " (want %" PRIu64
                     "), destination %" PRIu64 " (want %" PRIu64 "), withheld %" PRIu64
                     " (want %" PRIu64 ")",
                     i, new_src, SRC_BALANCES[i] - AMOUNTS[i], new_dst,
                     DST_BALANCES[i] + AMOUNTS[i] - fee, withheld, fee);
            }
        }
        if (elf_handle != NULL) {
            run_elf_handle(&fx, elf_handle, inputs[i], CU_LIMIT, &tmp_a);
            unsigned d = diff_outcomes(g, &tmp_a, lay.len) & required_bits(g, D_ALL);
            if (d != 0) {
                fail("generic call %d differs from the ELF-path handle (mask 0x%02x)", i, d);
                describe_diff("raw text", g, "ELF handle", &tmp_a, lay.len);
            }
        }
    }
    int64_t used = CU_LIMIT - gen[0].cu;
    printf("  generic: %d calls, call 0 uses %" PRId64 " CU, native code %" PRIu64 " B\n",
           N_CALLS, used, generic_code_len);

    /* 3. Unknown bytes: differ between calls, or changed by a call. */
    size_t varies = 0, written_only = 0;
    for (size_t b = 0; b < lay.len; b++) {
        int differs = 0, written = 0;
        for (int i = 0; i < N_CALLS; i++) {
            if (inputs[i][b] != inputs[0][b]) differs = 1;
            if (inputs[i][b] != gen[i].input[b]) written = 1;
        }
        mask[b] = (uint8_t)(differs || written);
        if (differs) varies++;
        else if (written) written_only++;
    }
    frozen = lay.len - varies - written_only;
    printf("  mask: %zu of %zu input bytes frozen; %zu unknown (%zu vary between calls, %zu more are written)\n",
           frozen, lay.len, varies + written_only, varies, written_only);
    printf("  unknown runs:");
    {
        int shown = 0;
        for (size_t b = 0; b < lay.len; ) {
            if (!mask[b]) { b++; continue; }
            size_t e = b;
            while (e < lay.len && mask[e]) e++;
            if (shown < 12) printf(" [%zu,%zu)", b, e);
            else if (shown == 12) printf(" ...");
            shown++;
            b = e;
        }
        printf("\n");
    }

    /* 4. Specialize with call 0 as the template. */
    {
        TrjittNativeCtx tmpl;
        TrjittHostProgram *refused = NULL;
        TrjittSlotSpecInfo refused_info;

        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        TrjittHostConfig bad_cfg = cfg;
        bad_cfg.flags = TRJITT_HOST_FLAG_QUICK;
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &bad_cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("cfg with flags != 0 must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
            refused = NULL;
        }
        TrjittNativeCtx ext_tmpl = tmpl;
        TrjittExtRegion region = { .vm_addr = MM_INPUT, .len = lay.len, .host_ptr = fx.input,
                                   .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 0 };
        ext_tmpl.ext_regions_ptr = &region;
        ext_tmpl.ext_regions_count = 1;
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &ext_tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("template with external regions must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
            refused = NULL;
        }
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &tmpl, NULL, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("NULL mask with a non-empty input must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
        }

        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        uint64_t t0 = now_ns();
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &info, &specialized);
        double spec_ms = (double)(now_ns() - t0) / 1e6;
        if (rc != 0 || specialized == NULL) {
            fail("trjitt_host_specialize_for_slot rc=%" PRId64, rc);
            goto cleanup;
        }
        specialized_code_len = trjitt_host_code_len(specialized);
        printf("  specialize: rc=0 certified=%u prefix_steps=%u kept_slots=%u path_slots=%u total_slots=%u"
               " (max_prefix_steps=%u, %.1f ms)\n",
               info.certified, info.prefix_steps, info.kept_slots, info.path_slots, info.total_slots,
               (unsigned)SLOT_SPEC_MAX_PREFIX_STEPS, spec_ms);
        printf("  native code: generic %" PRIu64 " B, specialized %" PRIu64 " B\n",
               generic_code_len, specialized_code_len);
        if (info.certified == 0U) {
            /* The native path uses a residual only when it keeps no indirect call. SPL Token
             * must specialize; Token-2022 keeps one today and returns the unspecialized
             * program, on which every parity check below still has to hold. */
            if (!token_2022) {
                fail("NOT CERTIFIED: the returned program is the unspecialized one");
            } else {
                printf("  note: not specialized (residual keeps an indirect call); "
                       "the returned program is the unspecialized one\n");
            }
        }
        if (info.total_slots != lp->text_len / 8U || info.kept_slots > info.total_slots ||
            info.path_slots > info.total_slots) {
            fail("implausible TrjittSlotSpecInfo (program has %" PRIu64 " slots)", lp->text_len / 8U);
        }
    }

    /* 4b. Snapshot resume with the same template and mask, under both flag settings. */
    for (int v = 0; v < N_RESUME; v++) {
        ResumeVariant *r = &rv[v];
        const TrjittSlotResumeInfo *ri = &r->info;
        TrjittNativeCtx tmpl;
        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        uint64_t t0 = now_ns();
        rc = trjitt_host_specialize_resume(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                           &cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS, r->flags,
                                           &r->info, r->stack_snap, r->heap_snap, &r->prog);
        double resume_ms = (double)(now_ns() - t0) / 1e6;
        if (rc != 0 || r->prog == NULL) {
            fail("trjitt_host_specialize_resume (%s, flags=0x%x) rc=%" PRId64, r->name, r->flags, rc);
            if (r->prog != NULL) trjitt_host_free(r->prog);
            r->prog = NULL;
            continue;
        }
        r->code_len = trjitt_host_code_len(r->prog);
        printf("  %s: rc=0 ok=%u skipped_steps=%u resume_pc=%u residual_prefix_steps=%u kept_slots=%u"
               " total_slots=%u cpi_free=%u syscall_free=%u (flags=0x%x, %.1f ms)\n",
               r->name, ri->ok, ri->skipped_steps, ri->resume_pc, ri->residual_prefix_steps,
               ri->kept_slots, ri->total_slots, ri->cpi_free, ri->syscall_free, r->flags, resume_ms);
        printf("  %s: regs", r->name);
        for (int k = 0; k < 11; k++) printf(" r%d=0x%" PRIx64, k, ri->regs[k]);
        printf("\n");
        printf("  %s: native code %" PRIu64 " B (generic %" PRIu64 " B); snapshot differs from the template in"
               " %zu stack and %zu heap byte(s)\n",
               r->name, r->code_len, generic_code_len,
               count_diff(r->stack_snap, fx.zero_stack, STACK_CAP),
               count_diff(r->heap_snap, fx.zero_heap, HEAP_CAP));
        if (ri->ok != 0U) {
            memcpy(r->regs, ri->regs, sizeof(r->regs));
            r->stack_src = r->stack_snap;
            r->heap_src  = r->heap_snap;
            r->skipped   = (int64_t)ri->skipped_steps;
        } else {
            memcpy(r->regs, tmpl.regs, sizeof(r->regs));
            r->stack_src = fx.zero_stack;
            r->heap_src  = fx.zero_heap;
            r->skipped   = 0;
            printf("  %s: note: ok=0, the returned program is the unspecialized one; "
                   "the checks below enter it as such\n", r->name);
        }
        if (ri->total_slots != lp->text_len / 8U || ri->kept_slots > ri->total_slots ||
            (ri->ok != 0U && (ri->resume_pc >= ri->total_slots || (int64_t)ri->skipped_steps > used))) {
            fail("implausible TrjittSlotResumeInfo (%s; program has %" PRIu64 " slots, call 0 uses %" PRId64 " CU)",
                 r->name, lp->text_len / 8U, used);
        }
    }
    printf("  leaf facts (informational):");
    for (int v = 0; v < N_RESUME; v++) {
        if (rv[v].prog == NULL) continue;
        printf(" %s cpi_free=%u syscall_free=%u;", rv[v].name, rv[v].info.cpi_free, rv[v].info.syscall_free);
    }
    printf("\n");
    if (token_2022 && !fee_ext && rv[0].prog != NULL && rv[1].prog != NULL) {
        /* With no extension every path of the template prefix reaches the program's exit once
         * the memory syscalls are stepped through; without the flag the prefix stops at the
         * first syscall. Reported, not required. */
        int as_expected = rv[0].info.ok == 0U && rv[1].info.ok == 1U && rv[1].info.cpi_free == 1U;
        printf("  expectation (informational): %s ok=%u (expected 0); %s ok=%u cpi_free=%u (expected 1, 1): %s\n",
               rv[0].name, rv[0].info.ok, rv[1].name, rv[1].info.ok, rv[1].info.cpi_free,
               as_expected ? "as expected" : "NOT as expected");
    }

    /* 5. Specialized program on every call. */
    {
        int same = 0;
        for (int i = 0; i < N_CALLS; i++) {
            run_host(&fx, specialized, inputs[i], CU_LIMIT, &spec[i]);
            unsigned d = diff_outcomes(&gen[i], &spec[i], lay.len) & required_bits(&gen[i], D_ALL);
            if (d != 0) {
                fail("specialized call %d differs from generic (mask 0x%02x)", i, d);
                describe_diff("generic", &gen[i], "specialized", &spec[i], lay.len);
            } else {
                same++;
            }
        }
        printf("  parity: specialized: %d of %d calls identical (exit code, CU, r0, halt pc, input, stack, heap)\n",
               same, N_CALLS);
    }
    for (int v = 0; v < N_RESUME; v++) {
        ResumeVariant *r = &rv[v];
        if (r->prog == NULL) continue;
        int same = 0;
        for (int i = 0; i < N_CALLS; i++) {
            Outcome *o = (i == 0) ? &r->call0 : &tmp_b;
            (void)run_resume(&fx, generic, r, inputs[i], CU_LIMIT, o);
            unsigned d = diff_outcomes(&gen[i], o, lay.len) & required_bits(&gen[i], D_ALL);
            if (d != 0) {
                fail("%s call %d differs from generic (mask 0x%02x)", r->name, i, d);
                describe_diff("generic", &gen[i], r->name, o, lay.len);
            } else {
                same++;
            }
        }
        printf("  parity: %s: %d of %d calls identical, %s\n", r->name, same, N_CALLS,
               r->info.ok != 0U ? "entered from the snapshot" : "entered as the unspecialized program");
    }

    /* 6. Compute-unit boundaries on call 0. */
    {
        int64_t tested = 0, mismatched = 0, stack_heap_only = 0;
        int64_t r_resumed[N_RESUME] = {0}, r_fallback[N_RESUME] = {0}, r_mismatched[N_RESUME] = {0};
        int64_t r_stack_heap_only[N_RESUME] = {0};
        for (int64_t budget = 0; budget <= used + 1; budget++) {
            int selected = budget_selected(budget, used, (int64_t)info.prefix_steps);
            for (int v = 0; v < N_RESUME; v++) {
                int64_t residual_end = rv[v].skipped + (int64_t)rv[v].info.residual_prefix_steps;
                if (llabs(budget - rv[v].skipped) <= 2 || llabs(budget - residual_end) <= 2) selected = 1;
            }
            if (!selected) continue;
            run_host(&fx, generic, inputs[0], budget, &tmp_a);
            run_host(&fx, specialized, inputs[0], budget, &tmp_b);
            unsigned d = diff_outcomes(&tmp_a, &tmp_b, lay.len);
            unsigned req = d & required_bits(&tmp_a, D_RC | D_EXIT | D_CU | D_R0 | D_HALT | D_INPUT);
            tested++;
            if (req != 0) {
                if (mismatched < 5) {
                    fail("budget %" PRId64 " differs (mask 0x%02x)", budget, req);
                    describe_diff("generic", &tmp_a, "specialized", &tmp_b, lay.len);
                } else {
                    g_failures++;
                }
                mismatched++;
            } else if ((d & (D_STACK | D_HEAP)) != 0) {
                stack_heap_only++;
            }
            for (int v = 0; v < N_RESUME; v++) {
                const ResumeVariant *r = &rv[v];
                if (r->prog == NULL) continue;
                if (run_resume(&fx, generic, r, inputs[0], budget, &tmp_b)) r_fallback[v]++;
                else r_resumed[v]++;
                d = diff_outcomes(&tmp_a, &tmp_b, lay.len);
                req = d & required_bits(&tmp_a, D_RC | D_EXIT | D_CU | D_R0 | D_HALT | D_INPUT);
                if (req != 0) {
                    if (r_mismatched[v] < 5) {
                        fail("%s: budget %" PRId64 " differs (mask 0x%02x)", r->name, budget, req);
                        describe_diff("generic", &tmp_a, r->name, &tmp_b, lay.len);
                    } else {
                        g_failures++;
                    }
                    r_mismatched[v]++;
                } else if ((d & (D_STACK | D_HEAP)) != 0) {
                    r_stack_heap_only[v]++;
                }
            }
        }
        printf("  budgets: specialized: %" PRId64 " budgets in [0, %" PRId64 "], %" PRId64
               " mismatched (exit code, CU, halt pc, input; r0 on success)\n",
               tested, used + 1, mismatched);
        if (stack_heap_only > 0) {
            printf("  budgets: note: %" PRId64 " budget(s) agree on the above but leave different stack or heap bytes\n",
                   stack_heap_only);
        }
        for (int v = 0; v < N_RESUME; v++) {
            if (rv[v].prog == NULL) continue;
            printf("  budgets: %s: %" PRId64 " budgets in [0, %" PRId64 "]: %" PRId64
                   " fallback (budget < skipped_steps = %" PRId64 ", generic program), %" PRId64
                   " resumed, %" PRId64 " mismatched\n",
                   rv[v].name, r_fallback[v] + r_resumed[v], used + 1, r_fallback[v], rv[v].skipped,
                   r_resumed[v], r_mismatched[v]);
            if (r_stack_heap_only[v] > 0) {
                printf("  budgets: note: %s: %" PRId64 " budget(s) agree on the above but leave different"
                       " stack or heap bytes\n", rv[v].name, r_stack_heap_only[v]);
            }
        }
    }

    /* 7. Control: a context outside the environment (informational). */
    {
        size_t probe = ix_data_offset(inputs[0], lay.len);
        if (probe != lay.ix_data_off) {
            fail("instruction data found at offset %zu by walking the accounts, built at %zu",
                 probe, lay.ix_data_off);
        } else if (mask[probe] != 0U) {
            printf("  control: instruction-data byte %zu is not frozen; skipped\n", probe);
        } else {
            uint8_t *bad = (uint8_t *)xmalloc(lay.len);
            memcpy(bad, inputs[0], lay.len);
            bad[probe] ^= 0x40U;
            run_host(&fx, generic, bad, CU_LIMIT, &tmp_a);
            run_host(&fx, specialized, bad, CU_LIMIT, &tmp_b);
            unsigned d = diff_outcomes(&tmp_a, &tmp_b, lay.len) & required_bits(&tmp_a, D_ALL);
            printf("  control: frozen byte %zu (discriminator) flipped 0x%02x -> 0x%02x: programs %s"
                   " (generic exit=%u r0=0x%" PRIx64 " cu=%" PRId64 "; specialized exit=%u r0=0x%" PRIx64
                   " cu=%" PRId64 ")\n",
                   probe, inputs[0][probe], bad[probe],
                   d != 0 ? "DIFFER (the byte was specialized on)" : "AGREE (the byte was not specialized on)",
                   tmp_a.exit_code, tmp_a.r0, tmp_a.cu, tmp_b.exit_code, tmp_b.r0, tmp_b.cu);
            free(bad);
        }
    }

    /* 8. Timing on call 0: generic, specialized and each resume program, interleaved. */
    {
        TimedCase cases[2 + N_RESUME], base;
        const ResumeVariant *case_rv[2 + N_RESUME] = {0};
        size_t n_cases = 0;
        TrjittNativeCtx pristine_ctx;
        prepare(&fx, inputs[0], CU_LIMIT, &pristine_ctx);

        memset(cases, 0, sizeof(cases));
        cases[n_cases++] = (TimedCase){ .name = "generic", .prog = generic, .stack_src = fx.zero_stack,
                                        .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &gen[0] };
        cases[n_cases++] = (TimedCase){ .name = "specialized", .prog = specialized, .stack_src = fx.zero_stack,
                                        .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &spec[0] };
        for (int v = 0; v < N_RESUME; v++) {
            const ResumeVariant *r = &rv[v];
            if (r->prog == NULL || r->skipped > CU_LIMIT) continue;
            TimedCase *c = &cases[n_cases];
            *c = (TimedCase){ .name = r->name, .prog = r->prog, .stack_src = r->stack_src,
                              .heap_src = r->heap_src, .ctx = pristine_ctx, .expect = &r->call0 };
            memcpy(c->ctx.regs, r->regs, sizeof(c->ctx.regs));
            c->ctx.cu = CU_LIMIT - r->skipped;
            case_rv[n_cases++] = r;
        }
        base = (TimedCase){ .name = "restore", .prog = NULL, .stack_src = fx.zero_stack,
                            .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &gen[0] };

        /* One restore plan for every program: each byte any of them finds or leaves different
         * from the pristine images, so a resume program's snapshot bytes are restored too. */
        RestorePlan plan;
        const uint8_t *in_bufs[2 + N_RESUME], *st_bufs[2 * (2 + N_RESUME)], *hp_bufs[2 * (2 + N_RESUME)];
        size_t n_in = 0, n_st = 0, n_hp = 0;
        for (size_t k = 0; k < n_cases; k++) {
            in_bufs[n_in++] = cases[k].expect->input;
            st_bufs[n_st++] = cases[k].expect->stack;
            st_bufs[n_st++] = cases[k].stack_src;
            hp_bufs[n_hp++] = cases[k].expect->heap;
            hp_bufs[n_hp++] = cases[k].heap_src;
        }
        spans_build(&plan.input, inputs[0], in_bufs, n_in, lay.len);
        spans_build(&plan.stack, fx.zero_stack, st_bufs, n_st, STACK_CAP);
        spans_build(&plan.heap, fx.zero_heap, hp_bufs, n_hp, HEAP_CAP);
        size_t restore_bytes = spans_bytes(&plan.input) + spans_bytes(&plan.stack) + spans_bytes(&plan.heap);

        const uint32_t iters = SLOT_SPEC_TIMING_ITERS;
        uint64_t unexpected = 0, best_base = UINT64_MAX;
        int state_ok = 1;

        for (size_t k = 0; k < n_cases; k++) {
            (void)timed_round(&cases[k], &fx, &plan, inputs[0], 256U, &unexpected);
            state_ok &= round_state_ok(&cases[k], &fx, &plan, inputs[0]);
        }
        for (int round = 0; round < TIMING_ROUNDS; round++) {
            for (size_t j = 0; j < n_cases; j++) {
                TimedCase *c = &cases[((size_t)round + j) % n_cases];
                c->t[round] = timed_round(c, &fx, &plan, inputs[0], iters, &unexpected);
                state_ok &= round_state_ok(c, &fx, &plan, inputs[0]);
            }
            uint64_t dt = timed_round(&base, &fx, &plan, inputs[0], iters, &unexpected);
            if (dt < best_base) best_base = dt;
        }
        if (unexpected != 0) fail("%" PRIu64 " timed execution(s) returned an unexpected rc or CU", unexpected);
        if (!state_ok) fail("timed executions did not start from, or end in, the reference state");

        /* Rounds of one program that disagree mean the machine was busy, and then the best of
         * each program is not a comparison of the programs. */
        int noisy = 0;
        for (size_t k = 0; k < n_cases; k++) {
            sort_u64(cases[k].t, TIMING_ROUNDS);
            cases[k].best_ns = (double)cases[k].t[0] / (double)iters;
            cases[k].med_ns  = (double)cases[k].t[TIMING_ROUNDS / 2] / (double)iters;
            if (cases[k].med_ns > 1.2 * cases[k].best_ns) noisy = 1;
            if (case_rv[k] != NULL) rv[case_rv[k] - rv].best_ns = cases[k].best_ns;
        }
        best_gen_ns  = cases[0].best_ns;
        best_spec_ns = cases[1].best_ns;
        double base_ns = (double)best_base / (double)iters;
        printf("  timing: best of %d x %u, %zu programs interleaved; %zu B restored per call,"
               " restore alone %.1f ns/call\n",
               TIMING_ROUNDS, (unsigned)iters, n_cases, restore_bytes, base_ns);
        for (size_t k = 0; k < n_cases; k++) {
            const TimedCase *c = &cases[k];
            printf("  timing: %-13s %8.1f ns/call, %.3f of generic (%.3fx)", c->name, c->best_ns,
                   c->best_ns / best_gen_ns, best_gen_ns / c->best_ns);
            if (best_gen_ns > base_ns && c->best_ns > base_ns) {
                printf("; net of restore %8.1f, %.3f of generic (%.3fx)", c->best_ns - base_ns,
                       (c->best_ns - base_ns) / (best_gen_ns - base_ns),
                       (best_gen_ns - base_ns) / (c->best_ns - base_ns));
            }
            printf("; median round %8.1f\n", c->med_ns);
        }
        if (noisy) {
            printf("  timing: ** NOISY: a program's rounds differ by more than 20%%, rerun on a quiet machine **\n");
        }
    }

cleanup:
    /* 9. Summary. */
    if (g_failures == failures_before) {
        printf("%s: PASS (certified=%u, prefix %u steps, %zu/%zu input bytes frozen, native %" PRIu64
               " -> %" PRIu64 " B, %.1f -> %.1f ns/call",
               label, info.certified, info.prefix_steps, frozen, lay.len, generic_code_len,
               specialized_code_len, best_gen_ns, best_spec_ns);
        for (int v = 0; v < N_RESUME; v++) {
            printf("; %s ok=%u skips %u CU, %" PRIu64 " B, %.1f ns/call", rv[v].name, rv[v].info.ok,
                   rv[v].info.skipped_steps, rv[v].code_len, rv[v].best_ns);
        }
        printf(")\n\n");
    } else {
        printf("%s: FAIL (%d failed check(s))\n\n", label, g_failures - failures_before);
    }

    for (int v = 0; v < N_RESUME; v++) {
        if (rv[v].prog != NULL) trjitt_host_free(rv[v].prog);
        free(rv[v].stack_snap);
        free(rv[v].heap_snap);
        outcome_free(&rv[v].call0);
    }
    if (specialized != NULL) trjitt_host_free(specialized);
    if (generic != NULL) trjitt_host_free(generic);
    if (elf_handle != NULL) lean_svm_jit_free_program(elf_handle);
    free(mask);
    outcome_free(&tmp_a);
    outcome_free(&tmp_b);
    for (int i = 0; i < N_CALLS; i++) {
        outcome_free(&gen[i]);
        outcome_free(&spec[i]);
        free(inputs[i]);
    }
    free(fx.zero_stack);
    free(fx.zero_heap);
    free(fx.input);
    free(fx.stack);
    free(fx.heap);
    free_program(&fx.prog);
    free(elf);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);

    if (trjitt_host_ctx_size() != sizeof(TrjittNativeCtx)) {
        fail("trjitt_host_ctx_size() = %" PRIu64 ", header says %zu",
             trjitt_host_ctx_size(), sizeof(TrjittNativeCtx));
    }
    if (murmur3_32((const uint8_t *)"sol_memcpy_", 11) != HASH_SOL_MEMCPY ||
        murmur3_32((const uint8_t *)"sol_log_", 8) != HASH_SOL_LOG) {
        fail("Murmur3-32 self-check");
    }

    run_envelope("spl_token.so/TransferChecked", "corpus/mainnet/spl_token.so", 0, 0);
    run_envelope("spl_token_2022.so/TransferChecked+TransferFeeConfig",
                 "corpus/mainnet/spl_token_2022.so", 1, 1);
    run_envelope("spl_token_2022.so/TransferChecked (plain mint)",
                 "corpus/mainnet/spl_token_2022.so", 1, 0);

    printf("slot_spec_conformance: %s\n", g_failures == 0 ? "PASS" : "FAIL");
    return g_failures == 0 ? 0 : 1;
}
