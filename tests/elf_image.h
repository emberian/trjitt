// SPDX-License-Identifier: Apache-2.0
/* The image of a program for `trjitt_host_compile_with_config`: a loader for tests, in one header. */
#ifndef TRJITT_TESTS_ELF_IMAGE_H
#define TRJITT_TESTS_ELF_IMAGE_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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
/* Version 3 has no relocations: one segment is the text, one the read-only data, and both are mapped as they are in the file. */
static const char *load_v3(const uint8_t *elf, uint64_t n, uint64_t entry, LoadedProgram *out) {
    const uint64_t at = rd_u64(elf + 32), count = rd_u16(elf + 56);
    memset(out, 0, sizeof(*out));
    if (at > n || count * 56U > n - at) return "program headers out of bounds";
    for (uint64_t i = 0; i < count; i++) {
        const uint8_t *h = elf + at + 56U * i;
        const uint64_t off = rd_u64(h + 8), vaddr = rd_u64(h + 16), len = rd_u64(h + 32);
        const uint32_t flags = rd_u32(h + 4);
        if (rd_u32(h) != 1U || (flags != 1U && flags != 4U)) continue;
        if (off > n || len > n - off) return "segment out of bounds";
        uint8_t *p = (uint8_t *)xmalloc((size_t)len);
        memcpy(p, elf + off, (size_t)len);
        if (flags == 1U) { free(out->text); out->text = p; out->text_len = len; out->text_vaddr = vaddr; out->text_file_off = off; }
        else { free(out->rodata); out->rodata = p; out->rodata_len = len; out->rodata_vaddr = vaddr; out->rodata_file_off = off; }
    }
    if (!out->text || entry < out->text_vaddr || entry - out->text_vaddr >= out->text_len) return "no entry in the text";
    out->entry_pc = (entry - out->text_vaddr) / 8U;
    out->sbpf_ver = 3U;
    return NULL;
}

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
    if (e_flags == 3U) return load_v3(elf, n, e_entry, out);
    if (e_flags > 3U || shnum == 0U || e_shoff == 0U) {
        return "this loader handles sBPF v3 and section-based v0..v2 images only";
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
    const int no_dynamic = !has_reldyn && rd_u16(elf + 56) == 0U;   /* without program headers there is nothing to relocate */
    if (!no_dynamic && (!has_reldyn || reldyn.type == 8U)) return "no .rel.dyn section (PT_DYNAMIC fallback not implemented here)";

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

#endif /* TRJITT_TESTS_ELF_IMAGE_H */
