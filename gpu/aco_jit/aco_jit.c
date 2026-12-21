#define _POSIX_C_SOURCE 200809L
#include "aco_jit.h"

#include <elf.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static double aco_now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return 1000.0 * (double)ts.tv_sec + 1e-6 * (double)ts.tv_nsec;
}

/* Growable string buffer for fast in-memory GLSL emission */
typedef struct {
  char  *buf;
  size_t len;
  size_t cap;
  int    oom;
} aco_strbuf_t;

static void sb_init(aco_strbuf_t *s, size_t initial_cap) {
  s->cap = initial_cap ? initial_cap : 65536;
  s->buf = (char *)malloc(s->cap);
  s->len = 0;
  s->oom = (s->buf == NULL);
  if (s->buf) s->buf[0] = '\0';
}

static void sb_printf(aco_strbuf_t *s, const char *fmt, ...)
    __attribute__((format(printf, 2, 3)));

static void sb_printf(aco_strbuf_t *s, const char *fmt, ...) {
  if (s->oom) return;
  va_list ap, ap2;
  va_start(ap, fmt);
  va_copy(ap2, ap);
  int need = vsnprintf(s->buf + s->len, s->cap - s->len, fmt, ap);
  va_end(ap);
  if (need < 0) {
    va_end(ap2);
    s->oom = 1;
    return;
  }
  if ((size_t)need >= s->cap - s->len) {
    size_t new_cap = s->cap * 2;
    while (new_cap <= s->len + (size_t)need + 1) new_cap *= 2;
    char *nb = (char *)realloc(s->buf, new_cap);
    if (!nb) {
      va_end(ap2);
      s->oom = 1;
      return;
    }
    s->buf = nb;
    s->cap = new_cap;
    vsnprintf(s->buf + s->len, s->cap - s->len, fmt, ap2);
  }
  va_end(ap2);
  s->len += (size_t)need;
}

uint32_t aco_jit_murmur3_32(const void *data, size_t len) {
  const uint8_t *p = (const uint8_t *)data;
  uint32_t h = 0;
  for (size_t i = 0; i < len; i += 4) {
    uint32_t k = 0;
    size_t n = (len - i < 4) ? (len - i) : 4;
    memcpy(&k, p + i, n);
    k *= 0xcc9e2d51u;
    k = ((k << 15) | (k >> 17)) * 0x1b873593u;
    h ^= k;
    if (n == 4) h = ((h << 13) | (h >> 19)) * 5u + 0xe6546b64u;
  }
  h ^= (uint32_t)len;
  h = (h ^ (h >> 16)) * 0x85ebca6bu;
  h = (h ^ (h >> 13)) * 0xc2b2ae35u;
  return h ^ (h >> 16);
}

static const struct {
  const char *name;
  uint32_t    id;
} k_syscall_table[] = {
    {"sol_invoke_signed_c",          ACO_SYS_INVOKE_SIGNED_C},
    {"sol_memcpy_",                  ACO_SYS_MEMCPY},
    {"sol_memmove_",                 ACO_SYS_MEMMOVE},
    {"sol_memset_",                  ACO_SYS_MEMSET},
    {"sol_memcmp_",                  ACO_SYS_MEMCMP},
    {"sol_log_",                     ACO_SYS_LOG},
    {"sol_log_64_",                  ACO_SYS_LOG_64},
    {"sol_log_pubkey",               ACO_SYS_LOG_PUBKEY},
    {"sol_log_compute_units_",       ACO_SYS_LOG_COMPUTE_UNITS},
    {"sol_sha256",                   ACO_SYS_SHA256},
    {"sol_try_find_program_address", ACO_SYS_TRY_FIND_PROGRAM_ADDRESS},
    {"sol_get_clock_sysvar",         ACO_SYS_GET_CLOCK_SYSVAR},
    {"sol_get_rent_sysvar",          ACO_SYS_GET_RENT_SYSVAR},
    {"abort",                        ACO_SYS_ABORT},
    {"sol_panic_",                   ACO_SYS_PANIC},
    {"sol_get_stack_height",         ACO_SYS_GET_STACK_HEIGHT},
    {"sol_alloc_free_",              ACO_SYS_ALLOC_FREE},
    {"sol_create_program_address",   ACO_SYS_CREATE_PROGRAM_ADDRESS},
    {"sol_log_data",                 ACO_SYS_LOG_DATA},
    {"sol_set_return_data",          ACO_SYS_SET_RETURN_DATA},
    {"sol_invoke_signed_rust",       ACO_SYS_INVOKE_SIGNED_RUST},
    {"sol_get_sysvar",               ACO_SYS_GET_SYSVAR},
    {"sol_get_return_data",          ACO_SYS_GET_RETURN_DATA},
};

uint32_t aco_jit_syscall_id(uint32_t murmur_hash) {
  enum { N = sizeof(k_syscall_table) / sizeof(k_syscall_table[0]) };
  static uint32_t hashes[N];
  static atomic_int initialized = 0;
  if (atomic_load_explicit(&initialized, memory_order_acquire) == 0) {
    for (size_t i = 0; i < N; i++) {
      hashes[i] = aco_jit_murmur3_32(k_syscall_table[i].name,
                                     strlen(k_syscall_table[i].name));
    }
    atomic_store_explicit(&initialized, 1, memory_order_release);
  }
  for (size_t i = 0; i < N; i++) {
    if (hashes[i] == murmur_hash) return k_syscall_table[i].id;
  }
  return ACO_SYS_UNKNOWN;
}

static int span_ok(size_t off, size_t len, size_t limit) {
  return off <= limit && len <= limit - off;
}

static uint64_t guest_ptr(uint64_t x) {
  return x < (1ull << 32) ? x + (1ull << 32) : x;
}

int aco_jit_predecode_slots(const aco_sbpf_slot_t *text,
                            uint32_t               slot_count,
                            uint32_t               entry_pc,
                            uint32_t               sbpf_version,
                            aco_gpu_insn_t        *out_decoded) {
  if (!text || !out_decoded || slot_count == 0 || entry_pc >= slot_count) {
    return ACO_JIT_ERR_ARGS;
  }
  uint8_t *leader = (uint8_t *)calloc(slot_count + 1, 1);
  if (!leader) return ACO_JIT_ERR_NOMEM;
  leader[0] = 1;
  leader[entry_pc] = 1;

  for (uint32_t i = 0; i < slot_count; i++) {
    aco_sbpf_slot_t s = text[i];
    uint32_t op = s.op, cls = op & 7u;
    aco_gpu_insn_t x = {op | ((uint32_t)s.regs << 8), (uint16_t)s.off, (uint32_t)s.imm, 0};
    if (op == 0x18u) {
      if (i + 1 >= slot_count) { free(leader); return ACO_JIT_ERR_ELF; }
      x.target = (uint32_t)text[i + 1].imm;
      out_decoded[i] = x;
      out_decoded[i + 1] = (aco_gpu_insn_t){0, 0, 0, 0};
      i++;
      continue;
    }
    if (cls == 5u || (cls == 6u && sbpf_version != 2u)) {
      if (i + 1 <= slot_count) leader[i + 1] = 1;
      int is_sys = (op == 0x85u) && (sbpf_version == 3u ? s.regs < 16 : s.regs == 0xf0);
      if (is_sys) {
        x.tag = 0x185u; /* bit 8 marks external syscall unambiguously */
        x.target = aco_jit_syscall_id((uint32_t)s.imm);
      } else if (op != 0x95u && op != 0x8du) {
        int64_t tgt = (int64_t)i + 1 + (op == 0x85u ? (int64_t)s.imm : (int64_t)s.off);
        if (tgt < 0 || tgt >= (int64_t)slot_count) { free(leader); return ACO_JIT_ERR_ELF; }
        x.target = (uint32_t)tgt;
        leader[tgt] = 1;
        if (op == 0x85u) x.tag = 0x085u;
      }
    }
    out_decoded[i] = x;
  }

  uint32_t cost = 0;
  for (uint32_t i = slot_count; i-- > 0;) {
    aco_gpu_insn_t *x = &out_decoded[i];
    if ((x->tag & 255u) == 0u) continue;
    x->displacement |= (cost << 16);
    if (++cost == 65535u || leader[i]) {
      x->tag |= (cost << 16);
      cost = 0;
    }
  }
  free(leader);
  return ACO_JIT_SUCCESS;
}

int aco_jit_load_elf(const uint8_t       *elf,
                     size_t               size,
                     const uint8_t        program_id[32],
                     aco_program_image_t *out) {
  if (!elf || !out || !span_ok(0, sizeof(Elf64_Ehdr), size)) return ACO_JIT_ERR_ARGS;
  memset(out, 0, sizeof(*out));
  if (program_id) memcpy(out->program_id, program_id, 32);

  Elf64_Ehdr h;
  memcpy(&h, elf, sizeof(h));
  if (memcmp(h.e_ident, ELFMAG, 4) != 0 || h.e_ident[EI_CLASS] != ELFCLASS64 ||
      h.e_ident[EI_DATA] != ELFDATA2LSB || h.e_flags > 3) {
    return ACO_JIT_ERR_ELF;
  }
  out->sbpf_version = h.e_flags;
  Elf64_Shdr text_sh;
  memset(&text_sh, 0, sizeof(text_sh));

  if (out->sbpf_version == 3) {
    if (h.e_phentsize != sizeof(Elf64_Phdr) ||
        !span_ok(h.e_phoff, (size_t)h.e_phnum * sizeof(Elf64_Phdr), size)) {
      return ACO_JIT_ERR_ELF;
    }
    for (unsigned i = 0; i < h.e_phnum; i++) {
      Elf64_Phdr ph;
      memcpy(&ph, elf + h.e_phoff + i * sizeof(ph), sizeof(ph));
      if (ph.p_type != PT_LOAD) continue;
      if (!span_ok(ph.p_offset, ph.p_filesz, size)) return ACO_JIT_ERR_ELF;
      if (ph.p_flags & PF_X) {
        text_sh.sh_size = ph.p_filesz;
        text_sh.sh_addr = ph.p_vaddr;
        text_sh.sh_offset = ph.p_offset;
      } else if (ph.p_vaddr == 0 && out->ro_len == 0) {
        out->ro_len = (uint32_t)ph.p_filesz;
        out->ro_data = (uint8_t *)calloc(1, out->ro_len ? ((out->ro_len + 15u) & ~15u) : 16u);
        if (!out->ro_data) return ACO_JIT_ERR_NOMEM;
        memcpy(out->ro_data, elf + ph.p_offset, out->ro_len);
      }
    }
    if (!out->ro_data) {
      out->ro_data = (uint8_t *)calloc(1, 16u);
      if (!out->ro_data) return ACO_JIT_ERR_NOMEM;
    }
    if (text_sh.sh_size == 0 || (text_sh.sh_size % 8) != 0) {
      aco_jit_free_image(out);
      return ACO_JIT_ERR_ELF;
    }
    out->text = (aco_sbpf_slot_t *)malloc(text_sh.sh_size);
    if (!out->text) { aco_jit_free_image(out); return ACO_JIT_ERR_NOMEM; }
    out->owns_text = 1;
    memcpy(out->text, elf + text_sh.sh_offset, text_sh.sh_size);
    out->text_vaddr = 0;
  } else {
    if (h.e_shentsize != sizeof(Elf64_Shdr) || h.e_shstrndx >= h.e_shnum ||
        !span_ok(h.e_shoff, (size_t)h.e_shnum * sizeof(Elf64_Shdr), size)) {
      return ACO_JIT_ERR_ELF;
    }
    const uint8_t *sh_base = elf + h.e_shoff;
    Elf64_Shdr names_sh, rel_sh;
    memset(&rel_sh, 0, sizeof(rel_sh));
    memcpy(&names_sh, sh_base + (size_t)h.e_shstrndx * sizeof(Elf64_Shdr), sizeof(names_sh));
    if (!span_ok(names_sh.sh_offset, names_sh.sh_size, size)) return ACO_JIT_ERR_ELF;

    for (unsigned i = 1; i < h.e_shnum; i++) {
      Elf64_Shdr s;
      memcpy(&s, sh_base + i * sizeof(s), sizeof(s));
      if (s.sh_type == SHT_NOBITS) continue;
      if (!span_ok(s.sh_offset, s.sh_size, size) || s.sh_name >= names_sh.sh_size) {
        return ACO_JIT_ERR_ELF;
      }
      const char *nm = (const char *)elf + names_sh.sh_offset + s.sh_name;
      if (!memchr(nm, 0, names_sh.sh_size - s.sh_name)) return ACO_JIT_ERR_ELF;
      if (strcmp(nm, ".rel.dyn") == 0) rel_sh = s;
      if (strcmp(nm, ".text") == 0) text_sh = s;
      if (s.sh_flags & SHF_ALLOC) {
        if (s.sh_addr + s.sh_size > (32ull << 20)) return ACO_JIT_ERR_ELF;
        if (s.sh_addr + s.sh_size > out->ro_len) out->ro_len = (uint32_t)(s.sh_addr + s.sh_size);
      }
    }
    if (text_sh.sh_size == 0 || (text_sh.sh_size % 8) != 0 ||
        !span_ok(text_sh.sh_addr, text_sh.sh_size, out->ro_len)) {
      return ACO_JIT_ERR_ELF;
    }
    out->ro_data = (uint8_t *)calloc(1, ((out->ro_len + 15u) & ~15u) + 16u);
    if (!out->ro_data) return ACO_JIT_ERR_NOMEM;
    for (unsigned i = 1; i < h.e_shnum; i++) {
      Elf64_Shdr s;
      memcpy(&s, sh_base + i * sizeof(s), sizeof(s));
      if (s.sh_type != SHT_NOBITS && (s.sh_flags & SHF_ALLOC) && s.sh_addr < out->ro_len) {
        memcpy(out->ro_data + s.sh_addr, elf + s.sh_offset, s.sh_size);
      }
    }
    out->text_vaddr = (uint32_t)text_sh.sh_addr;
    out->slot_count = (uint32_t)(text_sh.sh_size / 8);

    if (rel_sh.sh_size > 0) {
      if (rel_sh.sh_link >= h.e_shnum || (rel_sh.sh_size % 16) != 0) {
        aco_jit_free_image(out);
        return ACO_JIT_ERR_ELF;
      }
      Elf64_Shdr sym_sh, str_sh;
      memcpy(&sym_sh, sh_base + (size_t)rel_sh.sh_link * sizeof(sym_sh), sizeof(sym_sh));
      if (sym_sh.sh_link >= h.e_shnum || !span_ok(sym_sh.sh_offset, sym_sh.sh_size, size)) {
        aco_jit_free_image(out);
        return ACO_JIT_ERR_ELF;
      }
      memcpy(&str_sh, sh_base + (size_t)sym_sh.sh_link * sizeof(str_sh), sizeof(str_sh));
      if (!span_ok(str_sh.sh_offset, str_sh.sh_size, size)) {
        aco_jit_free_image(out);
        return ACO_JIT_ERR_ELF;
      }
      for (size_t j = 0; j < rel_sh.sh_size; j += 16) {
        Elf64_Rel r;
        memcpy(&r, elf + rel_sh.sh_offset + j, 16);
        unsigned type = ELF64_R_TYPE(r.r_info);
        if (!type) continue;
        if (!span_ok(r.r_offset, 8, out->ro_len)) {
          aco_jit_free_image(out);
          return ACO_JIT_ERR_ELF;
        }
        uint32_t off = (uint32_t)r.r_offset;
        uint8_t *at = out->ro_data + off;
        Elf64_Sym sym;
        memset(&sym, 0, sizeof(sym));
        if (type == 1 || type == 10) {
          size_t spos = (size_t)ELF64_R_SYM(r.r_info) * sizeof(sym);
          if (!span_ok(spos, sizeof(sym), sym_sh.sh_size)) {
            aco_jit_free_image(out);
            return ACO_JIT_ERR_ELF;
          }
          memcpy(&sym, elf + sym_sh.sh_offset + spos, sizeof(sym));
        }
        int in_text = (off >= out->text_vaddr && off < out->text_vaddr + out->slot_count * 8u);
        if (type == 10) {
          if (!in_text || *at != 0x85u) {
            aco_jit_free_image(out);
            return ACO_JIT_ERR_ELF;
          }
          aco_sbpf_slot_t call;
          memcpy(&call, at, sizeof(call));
          if (sym.st_shndx != SHN_UNDEF) {
            call.imm = (int32_t)(((int64_t)sym.st_value - (int64_t)off) / 8 - 1);
            call.regs = 16;
          } else {
            if (sym.st_name >= str_sh.sh_size) {
              aco_jit_free_image(out);
              return ACO_JIT_ERR_ELF;
            }
            const char *snm = (const char *)elf + str_sh.sh_offset + sym.st_name;
            if (!memchr(snm, 0, str_sh.sh_size - sym.st_name)) {
              aco_jit_free_image(out);
              return ACO_JIT_ERR_ELF;
            }
            call.imm = (int32_t)aco_jit_murmur3_32(snm, strlen(snm));
            call.regs = 0xf0;
          }
          memcpy(at, &call, sizeof(call));
        } else if (type == 1 || (type == 8 && in_text)) {
          if (!span_ok(off, 16, out->ro_len)) {
            aco_jit_free_image(out);
            return ACO_JIT_ERR_ELF;
          }
          aco_sbpf_slot_t q[2];
          memcpy(q, at, 16);
          uint64_t x = (uint32_t)q[0].imm;
          x = guest_ptr(type == 1 ? (x + sym.st_value)
                                  : (x | ((uint64_t)(uint32_t)q[1].imm << 32)));
          q[0].imm = (int32_t)(uint32_t)x;
          q[1].imm = (int32_t)(uint32_t)(x >> 32);
          memcpy(at, q, 16);
        } else if (type == 8) {
          uint64_t x;
          memcpy(&x, at, 8);
          if ((uint32_t)x == 0 && (x >> 32) > 1) x >>= 32;
          x = guest_ptr(x);
          memcpy(at, &x, 8);
        } else {
          aco_jit_free_image(out);
          return ACO_JIT_ERR_ELF;
        }
      }
    }
    out->text = (aco_sbpf_slot_t *)(out->ro_data + out->text_vaddr);
    out->owns_text = 0;
  }

  if (h.e_entry < text_sh.sh_addr || h.e_entry - text_sh.sh_addr >= text_sh.sh_size ||
      ((h.e_entry - text_sh.sh_addr) % 8) != 0) {
    aco_jit_free_image(out);
    return ACO_JIT_ERR_ELF;
  }
  out->slot_count = (uint32_t)(text_sh.sh_size / 8);
  out->entry_pc = (uint32_t)((h.e_entry - text_sh.sh_addr) / 8);
  out->decoded = (aco_gpu_insn_t *)calloc(out->slot_count, sizeof(aco_gpu_insn_t));
  if (!out->decoded) { aco_jit_free_image(out); return ACO_JIT_ERR_NOMEM; }

  int rc = aco_jit_predecode_slots(out->text, out->slot_count, out->entry_pc,
                                   out->sbpf_version, out->decoded);
  if (rc != ACO_JIT_SUCCESS) {
    aco_jit_free_image(out);
    return rc;
  }

  out->r10_mutated = (out->sbpf_version == 1 || out->sbpf_version == 2) ? 1 : 0;
  for (uint32_t i = 0; i < out->slot_count; i++) {
    aco_sbpf_slot_t s = out->text[i];
    if (s.op == 0x18u) {
      if ((s.regs & 15) == 10) out->r10_mutated = 1;
      i++;
      continue;
    }
    if (s.op == 0x85u && (out->sbpf_version == 3u ? s.regs < 16 : s.regs == 0xf0)) {
      uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
      if (sid == ACO_SYS_SHA256 || sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS ||
          sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) {
        out->has_pda_imports = 1;
      }
      if (sid == ACO_SYS_INVOKE_SIGNED_C || sid == ACO_SYS_INVOKE_SIGNED_RUST) {
        out->has_cpi_imports = 1;
      }
    } else {
      uint8_t cls = s.op & 7u;
      if ((cls == 1u || cls == 4u || cls == 7u) && (s.regs & 15) == 10) {
        out->r10_mutated = 1;
      }
    }
  }
  return ACO_JIT_SUCCESS;
}

void aco_jit_free_image(aco_program_image_t *img) {
  if (!img) return;
  if (img->owns_text) free(img->text);
  free(img->decoded);
  free(img->ro_data);
  memset(img, 0, sizeof(*img));
}

void aco_program_view_from_image(const aco_program_image_t *img,
                                 const aco_profile_t       *prof,
                                 aco_program_view_t        *out) {
  memset(out, 0, sizeof(*out));
  out->text         = img->text;
  out->slot_count   = img->slot_count;
  out->entry_pc     = img->entry_pc;
  out->sbpf_version = img->sbpf_version;
  out->text_vaddr   = img->text_vaddr;
  out->ro_data      = img->ro_data;
  out->ro_len       = img->ro_len;
  memcpy(out->program_id, img->program_id, 32);
  if (prof) {
    out->hot_pc_bitmap    = prof->hot_pc_bitmap;
    out->pc_hit_counts    = prof->pc_hit_counts;
    out->callx_pairs      = prof->callx_pairs;
    out->callx_pair_count = prof->callx_pair_count;
  }
}

int aco_jit_profile_init(aco_profile_t *prof, uint32_t slot_count) {
  if (!prof || slot_count == 0) return ACO_JIT_ERR_ARGS;
  memset(prof, 0, sizeof(*prof));
  prof->slot_count = slot_count;
  prof->hot_pc_bitmap = (uint8_t *)calloc(slot_count, 1);
  prof->pc_hit_counts = (uint32_t *)calloc(slot_count, sizeof(uint32_t));
  if (!prof->hot_pc_bitmap || !prof->pc_hit_counts) {
    free(prof->hot_pc_bitmap);
    free(prof->pc_hit_counts);
    return ACO_JIT_ERR_NOMEM;
  }
  return ACO_JIT_SUCCESS;
}

void aco_jit_profile_record_callx(aco_profile_t *prof,
                                  uint32_t       site_pc,
                                  uint32_t       target_pc) {
  if (!prof) return;
  for (uint32_t i = 0; i < prof->callx_pair_count; i++) {
    if (prof->callx_pairs[2 * i] == site_pc && prof->callx_pairs[2 * i + 1] == target_pc) {
      return;
    }
  }
  if (prof->callx_pair_count == prof->callx_pair_cap) {
    uint32_t ncap = prof->callx_pair_cap ? prof->callx_pair_cap * 2 : 16;
    uint32_t *np = (uint32_t *)realloc(prof->callx_pairs, (size_t)ncap * 2 * sizeof(uint32_t));
    if (!np) return;
    prof->callx_pairs = np;
    prof->callx_pair_cap = ncap;
  }
  prof->callx_pairs[2 * prof->callx_pair_count]     = site_pc;
  prof->callx_pairs[2 * prof->callx_pair_count + 1] = target_pc;
  prof->callx_pair_count++;
}

void aco_jit_profile_free(aco_profile_t *prof) {
  if (!prof) return;
  free(prof->hot_pc_bitmap);
  free(prof->pc_hit_counts);
  free(prof->callx_pairs);
  memset(prof, 0, sizeof(*prof));
}

/* =========================================================================
   Tier-1 Hot-CFG Superblock + Tarjan-SCC Topological GLSL 460 Transpiler
   ========================================================================= */

typedef struct {
  uint32_t start_pc;
  uint32_t insn_first; /* index into flat insn_pcs[] */
  uint32_t insn_count; /* == coalesced CU cost of this superblock */
  int32_t  succ[2];    /* hot intraprocedural jump/fallthrough successor sb_ids */
  uint32_t n_succ;
  int32_t  call_cont_sb; /* same-function post-CALL/post-YIELD continuation sb_id (-1 if none) */
  int32_t  owner_fn;
  uint32_t local_lb;
} aco_sb_t;

typedef struct {
  uint32_t lb_lo;
  uint32_t lb_hi;
  int      is_loop;
} aco_scc_span_t;

typedef struct {
  int32_t         entry_sb;
  int32_t        *sbs;      /* ordered by Tarjan topological SCC + RPO */
  uint32_t        n_sbs;
  aco_scc_span_t *sccs;
  uint32_t        n_sccs;
} aco_fn_t;

static int is_ext_syscall(aco_sbpf_slot_t s, uint32_t ver) {
  return s.op == 0x85u && (ver == 3u ? s.regs < 16 : s.regs == 0xf0);
}

/* Tarjan SCC state over a single function's superblocks [0 .. m-1] */
typedef struct {
  const aco_sb_t *all_sbs;
  const int32_t  *fn_sbs;
  uint32_t        m;
  int32_t         fn_id;
  int32_t        *dfn;
  int32_t        *low;
  uint8_t        *on_stk;
  int32_t        *stk;
  uint32_t        stk_top;
  int32_t         timer;
  /* Raw SCCs collected in reverse topological order: */
  int32_t        *scc_members;
  uint32_t        members_len;
  uint32_t       *scc_offs;
  uint32_t       *scc_lens;
  uint32_t        n_sccs;
} tarjan_ctx_t;

static int find_local_idx(const int32_t *fn_sbs, uint32_t m, int32_t sb_id) {
  for (uint32_t i = 0; i < m; i++) {
    if (fn_sbs[i] == sb_id) return (int)i;
  }
  return -1;
}

static void tarjan_dfs(tarjan_ctx_t *t, uint32_t u) {
  t->dfn[u] = t->low[u] = ++t->timer;
  t->stk[t->stk_top++] = (int32_t)u;
  t->on_stk[u] = 1;

  const aco_sb_t *sb = &t->all_sbs[t->fn_sbs[u]];
  for (uint32_t k = 0; k < sb->n_succ; k++) {
    int32_t vsb = sb->succ[k];
    if (vsb < 0 || t->all_sbs[vsb].owner_fn != t->fn_id) continue;
    int vi = find_local_idx(t->fn_sbs, t->m, vsb);
    if (vi < 0) continue;
    uint32_t v = (uint32_t)vi;
    if (t->dfn[v] == 0) {
      tarjan_dfs(t, v);
      if (t->low[v] < t->low[u]) t->low[u] = t->low[v];
    } else if (t->on_stk[v]) {
      if (t->dfn[v] < t->low[u]) t->low[u] = t->dfn[v];
    }
  }

  if (t->low[u] == t->dfn[u]) {
    uint32_t start = t->members_len;
    for (;;) {
      uint32_t w = (uint32_t)t->stk[--t->stk_top];
      t->on_stk[w] = 0;
      t->scc_members[t->members_len++] = (int32_t)w;
      if (w == u) break;
    }
    t->scc_offs[t->n_sccs] = start;
    t->scc_lens[t->n_sccs] = t->members_len - start;
    t->n_sccs++;
  }
}

/* RPO ordering helper inside a multi-block SCC */
static void scc_rpo_dfs(const aco_sb_t *all_sbs,
                        const int32_t  *fn_sbs,
                        uint32_t        m,
                        int32_t         fn_id,
                        const uint8_t  *in_scc,
                        uint8_t        *vis,
                        int32_t        *post,
                        uint32_t       *post_len,
                        uint32_t        u) {
  vis[u] = 1;
  const aco_sb_t *sb = &all_sbs[fn_sbs[u]];
  for (uint32_t k = 0; k < sb->n_succ; k++) {
    int32_t vsb = sb->succ[k];
    if (vsb < 0 || all_sbs[vsb].owner_fn != fn_id) continue;
    int vi = find_local_idx(fn_sbs, m, vsb);
    if (vi >= 0 && in_scc[vi] && !vis[vi]) {
      scc_rpo_dfs(all_sbs, fn_sbs, m, fn_id, in_scc, vis, post, post_len, (uint32_t)vi);
    }
  }
  post[(*post_len)++] = (int32_t)u;
}

static void emit_exit_fn_stmt(aco_strbuf_t *out, const char *ind, int in_loop) {
  (void)in_loop;
  sb_printf(out, "%slb = EXIT_FN; break;\n", ind);
}

static void emit_edge_transition(aco_strbuf_t   *out,
                                 const char     *ind,
                                 const aco_sb_t *sbs,
                                 const int32_t  *sb_of_pc,
                                 uint32_t        slot_count,
                                 int32_t         curr_fn,
                                 uint32_t        curr_lb,
                                 uint32_t        scc_lo,
                                 uint32_t        scc_hi,
                                 int             in_loop,
                                 int64_t         tgt_pc) {
  (void)curr_lb; (void)scc_lo; (void)scc_hi; (void)in_loop;
  if (tgt_pc < 0 || tgt_pc >= (int64_t)slot_count || sb_of_pc[tgt_pc] < 0) {
    sb_printf(out, "%spc = %uu; mode = MODE_COLD; lb = EXIT_FN;\n",
              ind, (uint32_t)(tgt_pc < 0 ? slot_count : tgt_pc));
    return;
  }
  int32_t tsb = sb_of_pc[tgt_pc];
  if (sbs[tsb].owner_fn != curr_fn) {
    sb_printf(out, "%sfn_id = %uu; next_lb = %uu; lb = EXIT_FN;\n",
              ind, (uint32_t)sbs[tsb].owner_fn, sbs[tsb].local_lb);
    return;
  }
  sb_printf(out, "%slb = %uu;\n", ind, sbs[tsb].local_lb);
}

static void format_jump_cond(char           *buf,
                             size_t          cap,
                             aco_sbpf_slot_t s,
                             uint32_t        ver) {
  uint32_t op = s.op, cls = op & 7u, k = op >> 4;
  uint32_t d = s.regs & 15u, sr = (s.regs >> 4) & 15u;
  int rr = (op & 8u) != 0;
  int narrow = (cls == 6u && ver != 2u);
  int is_signed = (k == 6u || k == 7u || k == 12u || k == 13u);
  const char *cmp = "==";
  switch (k) {
    case 1u:  cmp = "=="; break;
    case 2u:
    case 6u:  cmp = ">";  break;
    case 3u:
    case 7u:  cmp = ">="; break;
    case 5u:  cmp = "!="; break;
    case 10u:
    case 12u: cmp = "<";  break;
    case 11u:
    case 13u: cmp = "<="; break;
    default:  cmp = "=="; break;
  }
  if (narrow) {
    char lhs[32], rhs[48];
    if (is_signed) {
      snprintf(lhs, sizeof(lhs), "int(uint(r%u))", d);
      if (rr) snprintf(rhs, sizeof(rhs), "int(uint(r%u))", sr);
      else    snprintf(rhs, sizeof(rhs), "int(0x%08xu)", (uint32_t)s.imm);
    } else {
      snprintf(lhs, sizeof(lhs), "uint(r%u)", d);
      if (rr) snprintf(rhs, sizeof(rhs), "uint(r%u)", sr);
      else    snprintf(rhs, sizeof(rhs), "0x%08xu", (uint32_t)s.imm);
    }
    if (k == 4u) snprintf(buf, cap, "((%s & %s) != 0u)", lhs, rhs);
    else         snprintf(buf, cap, "(%s %s %s)", lhs, cmp, rhs);
  } else {
    uint64_t imm64 = (uint64_t)(int64_t)s.imm;
    char lhs[32], rhs[48];
    if (is_signed) {
      snprintf(lhs, sizeof(lhs), "int64_t(r%u)", d);
      if (rr) snprintf(rhs, sizeof(rhs), "int64_t(r%u)", sr);
      else    snprintf(rhs, sizeof(rhs), "int64_t(0x%016" PRIx64 "ul)", imm64);
    } else {
      snprintf(lhs, sizeof(lhs), "r%u", d);
      if (rr) snprintf(rhs, sizeof(rhs), "r%u", sr);
      else    snprintf(rhs, sizeof(rhs), "0x%016" PRIx64 "ul", imm64);
    }
    if (k == 4u) snprintf(buf, cap, "((%s & %s) != 0ul)", lhs, rhs);
    else         snprintf(buf, cap, "(%s %s %s)", lhs, cmp, rhs);
  }
}

int aco_jit_emit_glsl(const aco_program_view_t *prog,
                      const aco_emit_opts_t    *opts,
                      char                    **out_glsl,
                      size_t                   *out_glsl_len,
                      aco_emit_stats_t         *out_stats) {
  if (!prog || !prog->text || prog->slot_count == 0 ||
      prog->entry_pc >= prog->slot_count || !out_glsl || !out_glsl_len) {
    return ACO_JIT_ERR_ARGS;
  }
  double t0 = aco_now_ms();
  aco_emit_opts_t default_opts = {
      .mode               = ACO_EMIT_TIER1_ACO_HOT,
      .max_static_insns   = 16384,
      .max_sb_insns       = 64,
      .inline_cold_interp = 1,
      .force_pda_support  = 0,
      .enable_cow_slabs   = 0,
      .prog_table_index   = 0,
  };
  if (!opts) opts = &default_opts;
  uint32_t max_static = opts->max_static_insns ? opts->max_static_insns : 16384u;
  uint32_t max_sb     = opts->max_sb_insns ? opts->max_sb_insns : 64u;

  aco_emit_stats_t st;
  memset(&st, 0, sizeof(st));
  st.total_slots = prog->slot_count;

  const aco_sbpf_slot_t *text = prog->text;
  uint32_t N = prog->slot_count, ver = prog->sbpf_version;

  /* Scan imports & r10 immutability across ELF */
  int r10_mut = (ver == 1u || ver == 2u) ? 1 : 0;
  int has_pda = opts->force_pda_support ? 1 : 0;
  int has_cpi = 0;
  for (uint32_t i = 0; i < N; i++) {
    aco_sbpf_slot_t s = text[i];
    if (s.op == 0x18u) {
      if ((s.regs & 15u) == 10u) r10_mut = 1;
      i++;
      continue;
    }
    if (is_ext_syscall(s, ver)) {
      uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
      if (sid == ACO_SYS_SHA256 || sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS ||
          sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) {
        has_pda = 1;
      }
      if (sid == ACO_SYS_INVOKE_SIGNED_C || sid == ACO_SYS_INVOKE_SIGNED_RUST) {
        has_cpi = 1;
      }
    } else {
      uint8_t cls = s.op & 7u;
      if ((cls == 1u || cls == 4u || cls == 7u) && (s.regs & 15u) == 10u) r10_mut = 1;
    }
  }
  st.has_pda = has_pda;
  st.has_cpi = has_cpi;

  /* Pure Tier-0 Pre-Decoded Interpreter Shader */
  if (opts->mode == ACO_EMIT_TIER0_INTERP) {
    aco_strbuf_t sb;
    sb_init(&sb, 4096);
    sb_printf(&sb, "#version 460\n");
    sb_printf(&sb, "#extension GL_GOOGLE_include_directive : require\n");
    sb_printf(&sb, "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n");
    sb_printf(&sb, "#extension GL_EXT_control_flow_attributes : require\n");
    if (opts->force_pda_support) sb_printf(&sb, "#define ACO_HAS_PDA 1\n");
    if (opts->enable_cow_slabs) sb_printf(&sb, "#define ACO_HAS_COW 1\n");
    st.has_pda = opts->force_pda_support ? 1 : 0;
    sb_printf(&sb, "#include \"aco_runtime.glsl\"\n\n");
    sb_printf(&sb, "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n");
    sb_printf(&sb, "    outFn = 0u; outLb = 0u; return false;\n}\n\n");
    sb_printf(&sb, "void main() {\n");
    sb_printf(&sb, "    if (gl_GlobalInvocationID.x >= cfg.laneCount) return;\n");
    sb_printf(&sb, "    initLaneState();\n");
    sb_printf(&sb, "    mode = MODE_COLD;\n");
    sb_printf(&sb, "    [[dont_unroll]] while (mode != MODE_DONE && code == ACO_STATUS_OK) {\n");
    sb_printf(&sb, "        if (mode == MODE_COLD) runColdLoop(false, false);\n");
    sb_printf(&sb, "        else if (mode == MODE_SYSCALL) {\n");
    sb_printf(&sb, "            int sr = execSyscall(pendingSysId, pendingSysHash, pc);\n");
    sb_printf(&sb, "            mode = (sr == 0) ? pendingNextMode : MODE_DONE;\n");
    sb_printf(&sb, "        }\n");
    sb_printf(&sb, "    }\n");
    sb_printf(&sb, "    saveContinuation();\n");
    sb_printf(&sb, "}\n");
    if (sb.oom) { free(sb.buf); return ACO_JIT_ERR_NOMEM; }
    st.transpile_ms = aco_now_ms() - t0;
    if (out_stats) *out_stats = st;
    *out_glsl = sb.buf;
    *out_glsl_len = sb.len;
    return ACO_JIT_SUCCESS;
  }

  /* Step 1: Build hot_pc mask (from profile bitmap or static BFS from entry_pc) */
  uint8_t *hot_pc      = (uint8_t *)calloc(N, 1);
  uint8_t *is_fn_entry = (uint8_t *)calloc(N, 1);
  uint8_t *is_sb_start = (uint8_t *)calloc(N, 1);
  uint8_t *is_resume   = (uint8_t *)calloc(N, 1);
  int32_t *sb_of_pc    = (int32_t *)malloc((size_t)N * sizeof(int32_t));
  if (!hot_pc || !is_fn_entry || !is_sb_start || !is_resume || !sb_of_pc) {
    free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
    return ACO_JIT_ERR_NOMEM;
  }
  for (uint32_t i = 0; i < N; i++) sb_of_pc[i] = -1;

  if (prog->hot_pc_bitmap) {
    uint32_t raw_cnt = 0, max_hits = 0;
    for (uint32_t i = 0; i < N; i++) {
      if (prog->hot_pc_bitmap[i]) {
        hot_pc[i] = 1;
        raw_cnt++;
        if (prog->pc_hit_counts && prog->pc_hit_counts[i] > max_hits) {
          max_hits = prog->pc_hit_counts[i];
        }
      }
      if (text[i].op == 0x18u) i++;
    }
    if (prog->pc_hit_counts && raw_cnt > max_static && max_hits > 1u) {
      /* Binary search minimum execution-frequency threshold so <= max_static hot loop/fn insns remain */
      uint32_t lo = 1u, hi = max_hits + 1u;
      while (hi - lo > 1u) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        uint32_t c = 0;
        for (uint32_t i = 0; i < N; i++) {
          if (hot_pc[i] && prog->pc_hit_counts[i] >= mid) c++;
        }
        if (c > max_static) lo = mid;
        else                hi = mid;
      }
      uint32_t thresh = hi;
      uint32_t kept = 0;
      for (uint32_t i = 0; i < N; i++) {
        if (hot_pc[i]) {
          if (prog->pc_hit_counts[i] >= thresh) kept++;
          else hot_pc[i] = 0;
        }
      }
      /* Fill any remaining budget below max_static with PCs at (thresh - 1) in program order */
      if (thresh > 1u && kept < max_static) {
        for (uint32_t i = 0; i < N && kept < max_static; i++) {
          if (!hot_pc[i] && prog->hot_pc_bitmap[i] && prog->pc_hit_counts[i] == thresh - 1u) {
            hot_pc[i] = 1;
            kept++;
          }
          if (text[i].op == 0x18u) i++;
        }
      }
    } else if (raw_cnt > max_static) {
      uint32_t kept = 0;
      for (uint32_t i = 0; i < N; i++) {
        if (hot_pc[i]) {
          if (kept < max_static) kept++;
          else hot_pc[i] = 0;
        }
      }
    }
    if (!hot_pc[prog->entry_pc] && raw_cnt <= max_static) hot_pc[prog->entry_pc] = 1;
  } else {
    uint32_t *q    = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
    uint8_t  *in_q = (uint8_t *)calloc(N, 1);
    if (!q || !in_q) {
      free(q); free(in_q);
      free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
      return ACO_JIT_ERR_NOMEM;
    }
    uint32_t qh = 0, qt = 0, count = 0;
    #define ENQ_PC(p) do { uint32_t _p = (uint32_t)(p); if (_p < N && !in_q[_p]) { in_q[_p] = 1; q[qt++] = _p; } } while (0)
    ENQ_PC(prog->entry_pc);
    for (uint32_t k = 0; k < prog->callx_pair_count; k++) {
      ENQ_PC(prog->callx_pairs[2 * k + 1]);
    }
    while (qh < qt && count < max_static) {
      uint32_t pc = q[qh++];
      if (pc >= N || hot_pc[pc]) continue;
      aco_sbpf_slot_t s = text[pc];
      if (s.op == 0u) continue;
      hot_pc[pc] = 1;
      count++;
      uint32_t step = (s.op == 0x18u) ? 2u : 1u;
      uint32_t next_pc = pc + step;
      uint8_t cls = s.op & 7u;
      if (s.op == 0x95u) {
        continue;
      } else if (s.op == 0x05u) {
        int64_t tgt = (int64_t)pc + 1 + s.off;
        if (tgt >= 0 && tgt < (int64_t)N) ENQ_PC(tgt);
      } else if (s.op == 0x85u) {
        if (!is_ext_syscall(s, ver)) {
          int64_t tgt = (int64_t)pc + 1 + s.imm;
          if (tgt >= 0 && tgt < (int64_t)N) ENQ_PC(tgt);
        } else {
          uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
          if (sid == ACO_SYS_ABORT || sid == ACO_SYS_PANIC) continue;
        }
        ENQ_PC(next_pc);
      } else if (cls == 5u || (cls == 6u && ver != 2u)) {
        if (s.op != 0x8du) {
          int64_t tgt = (int64_t)pc + 1 + s.off;
          if (tgt >= 0 && tgt < (int64_t)N) ENQ_PC(tgt);
        }
        ENQ_PC(next_pc);
      } else {
        ENQ_PC(next_pc);
      }
    }
    #undef ENQ_PC
    free(in_q);
    free(q);
  }

  /* Step 2: Identify function entries, superblock leaders, and post-call/yield resume PCs */
  is_fn_entry[prog->entry_pc] = 1;
  is_sb_start[prog->entry_pc] = 1;
  is_resume[prog->entry_pc]   = 1;

  for (uint32_t k = 0; k < prog->callx_pair_count; k++) {
    uint32_t tp = prog->callx_pairs[2 * k + 1];
    if (tp < N && hot_pc[tp]) {
      is_fn_entry[tp] = 1;
      is_sb_start[tp] = 1;
      is_resume[tp]   = 1;
    }
  }

  for (uint32_t pc = 0; pc < N; pc++) {
    if (!hot_pc[pc]) continue;
    aco_sbpf_slot_t s = text[pc];
    uint32_t step = (s.op == 0x18u) ? 2u : 1u;
    uint32_t next_pc = pc + step;
    uint8_t cls = s.op & 7u;

    if (s.op == 0x85u) {
      if (is_ext_syscall(s, ver)) {
        if (next_pc < N && hot_pc[next_pc]) {
          is_sb_start[next_pc] = 1;
          is_resume[next_pc]   = 1;
        }
      } else {
        int64_t tgt = (int64_t)pc + 1 + s.imm;
        if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) {
          is_fn_entry[tgt] = 1;
          is_sb_start[tgt] = 1;
          is_resume[tgt]   = 1;
        }
        if (next_pc < N && hot_pc[next_pc]) {
          is_sb_start[next_pc] = 1;
          is_resume[next_pc]   = 1;
        }
      }
    } else if (s.op == 0x8du) {
      if (next_pc < N && hot_pc[next_pc]) {
        is_sb_start[next_pc] = 1;
        is_resume[next_pc]   = 1;
      }
    } else if (s.op == 0x05u) {
      int64_t tgt = (int64_t)pc + 1 + s.off;
      if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) is_sb_start[tgt] = 1;
      if (next_pc < N && hot_pc[next_pc]) is_sb_start[next_pc] = 1;
    } else if (cls == 5u || (cls == 6u && ver != 2u)) {
      int64_t tgt = (int64_t)pc + 1 + s.off;
      if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) {
        is_sb_start[tgt] = 1;
        if (next_pc < N && hot_pc[next_pc]) is_sb_start[next_pc] = 1;
      }
    } else if (s.op == 0x95u) {
      if (next_pc < N && hot_pc[next_pc]) is_sb_start[next_pc] = 1;
    }
  }

  /* Also ensure any hot run whose predecessor was cold starts a superblock */
  int prev_falls_through = 0;
  for (uint32_t pc = 0; pc < N; ) {
    aco_sbpf_slot_t s = text[pc];
    uint32_t step = (s.op == 0x18u && pc + 1 < N) ? 2u : 1u;
    if (!hot_pc[pc]) {
      prev_falls_through = 0;
      pc += step;
      continue;
    }
    if (!prev_falls_through) {
      is_sb_start[pc] = 1;
    }
    uint8_t cls = s.op & 7u;
    int term = (s.op == 0x95u || s.op == 0x05u || s.op == 0x8du || s.op == 0x85u);
    if ((cls == 5u || (cls == 6u && ver != 2u)) && s.op != 0x05u && s.op != 0x85u && s.op != 0x8du && s.op != 0x95u) {
      int64_t tgt = (int64_t)pc + 1 + s.off;
      if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) term = 1;
    }
    prev_falls_through = !term;
    pc += step;
  }

  /* Enforce max_sb_insns superblock length cap */
  for (uint32_t pc = 0; pc < N; ) {
    if (!hot_pc[pc] || !is_sb_start[pc]) {
      pc += (text[pc].op == 0x18u && pc + 1 < N) ? 2u : 1u;
      continue;
    }
    uint32_t cur = pc, len = 0;
    while (cur < N && hot_pc[cur]) {
      if (cur != pc && is_sb_start[cur]) break;
      if (len == max_sb) {
        is_sb_start[cur] = 1;
        break;
      }
      aco_sbpf_slot_t s = text[cur];
      uint32_t step = (s.op == 0x18u && cur + 1 < N) ? 2u : 1u;
      len++;
      uint8_t cls = s.op & 7u;
      int term = (s.op == 0x95u || s.op == 0x05u || s.op == 0x8du || s.op == 0x85u);
      if ((cls == 5u || (cls == 6u && ver != 2u)) && s.op != 0x05u && s.op != 0x85u && s.op != 0x8du && s.op != 0x95u) {
        int64_t tgt = (int64_t)cur + 1 + s.off;
        if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) term = 1;
      }
      cur += step;
      if (term) break;
    }
    pc = cur;
  }

  /* Step 3: Materialize superblocks & flat instruction PC array */
  uint32_t sb_cap = 0;
  for (uint32_t i = 0; i < N; i++) if (hot_pc[i] && is_sb_start[i]) sb_cap++;
  aco_sb_t *sbs = (aco_sb_t *)calloc(sb_cap ? sb_cap : 1, sizeof(aco_sb_t));
  uint32_t *insn_pcs = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
  if (!sbs || !insn_pcs) {
    free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
    free(sbs); free(insn_pcs);
    return ACO_JIT_ERR_NOMEM;
  }

  uint32_t n_sb = 0, n_hot_insns = 0;
  for (uint32_t pc = 0; pc < N; ) {
    if (!hot_pc[pc] || !is_sb_start[pc]) {
      pc += (text[pc].op == 0x18u && pc + 1 < N) ? 2u : 1u;
      continue;
    }
    uint32_t id = n_sb++;
    sb_of_pc[pc] = (int32_t)id;
    sbs[id].start_pc     = pc;
    sbs[id].insn_first   = n_hot_insns;
    sbs[id].succ[0]      = -1;
    sbs[id].succ[1]      = -1;
    sbs[id].n_succ       = 0;
    sbs[id].call_cont_sb = -1;
    sbs[id].owner_fn     = -1;

    uint32_t cur = pc;
    while (cur < N && hot_pc[cur]) {
      if (cur != pc && is_sb_start[cur]) break;
      insn_pcs[n_hot_insns++] = cur;
      aco_sbpf_slot_t s = text[cur];
      uint32_t step = (s.op == 0x18u && cur + 1 < N) ? 2u : 1u;
      uint8_t cls = s.op & 7u;
      int term = (s.op == 0x95u || s.op == 0x05u || s.op == 0x8du || s.op == 0x85u);
      if ((cls == 5u || (cls == 6u && ver != 2u)) && s.op != 0x05u && s.op != 0x85u && s.op != 0x8du && s.op != 0x95u) {
        int64_t tgt = (int64_t)cur + 1 + s.off;
        if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) term = 1;
      }
      cur += step;
      if (term) break;
    }
    sbs[id].insn_count = n_hot_insns - sbs[id].insn_first;
    pc = cur;
  }

  /* Populate intraprocedural successors & post-call continuation edges */
  for (uint32_t i = 0; i < n_sb; i++) {
    uint32_t last_pc = insn_pcs[sbs[i].insn_first + sbs[i].insn_count - 1];
    aco_sbpf_slot_t s = text[last_pc];
    uint32_t step = (s.op == 0x18u) ? 2u : 1u;
    uint32_t next_pc = last_pc + step;
    uint8_t cls = s.op & 7u;

    if (s.op == 0x95u) {
      /* EXIT: no intraprocedural successors */
    } else if (s.op == 0x85u) {
      int is_ext = is_ext_syscall(s, ver);
      int yields = 1;
      if (is_ext) {
        uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
        if (sid == ACO_SYS_ABORT || sid == ACO_SYS_PANIC) yields = 0;
      }
      if (yields && next_pc < N && sb_of_pc[next_pc] >= 0) {
        sbs[i].call_cont_sb = sb_of_pc[next_pc];
      }
    } else if (s.op == 0x8du) {
      if (next_pc < N && sb_of_pc[next_pc] >= 0) {
        sbs[i].call_cont_sb = sb_of_pc[next_pc];
      }
    } else if (s.op == 0x05u) {
      int64_t tgt = (int64_t)last_pc + 1 + s.off;
      if (tgt >= 0 && tgt < (int64_t)N && sb_of_pc[tgt] >= 0) {
        sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[tgt];
      }
    } else if (cls == 5u || (cls == 6u && ver != 2u)) {
      int64_t tgt = (int64_t)last_pc + 1 + s.off;
      if (tgt >= 0 && tgt < (int64_t)N && sb_of_pc[tgt] >= 0) {
        sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[tgt];
      }
      if (next_pc < N && sb_of_pc[next_pc] >= 0 &&
          (sbs[i].n_succ == 0 || sbs[i].succ[0] != sb_of_pc[next_pc])) {
        sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[next_pc];
      }
    } else {
      if (next_pc < N && sb_of_pc[next_pc] >= 0) {
        sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[next_pc];
      }
    }
  }

  /* Step 4: Partition superblocks into disjoint function owners */
  aco_fn_t *fns = (aco_fn_t *)calloc(n_sb ? n_sb : 1, sizeof(aco_fn_t));
  int32_t  *bfs = (int32_t *)malloc((size_t)(n_sb ? n_sb : 1) * sizeof(int32_t));
  if (!fns || !bfs) {
    free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
    free(sbs); free(insn_pcs); free(fns); free(bfs);
    return ACO_JIT_ERR_NOMEM;
  }

  uint32_t n_fn = 0, qh = 0, qt = 0;
  /* Ensure entry_pc's superblock is Function 0 */
  if (sb_of_pc[prog->entry_pc] >= 0) {
    int32_t esb = sb_of_pc[prog->entry_pc];
    sbs[esb].owner_fn = (int32_t)n_fn;
    fns[n_fn].entry_sb = esb;
    n_fn++;
    bfs[qt++] = esb;
  }
  for (uint32_t i = 0; i < n_sb; i++) {
    if (sbs[i].owner_fn < 0 && is_fn_entry[sbs[i].start_pc]) {
      sbs[i].owner_fn = (int32_t)n_fn;
      fns[n_fn].entry_sb = (int32_t)i;
      n_fn++;
      bfs[qt++] = (int32_t)i;
    }
  }
  while (qh < qt) {
    int32_t u = bfs[qh++];
    int32_t f = sbs[u].owner_fn;
    for (uint32_t k = 0; k < sbs[u].n_succ; k++) {
      int32_t v = sbs[u].succ[k];
      if (v >= 0 && sbs[v].owner_fn < 0) {
        sbs[v].owner_fn = f;
        bfs[qt++] = v;
      }
    }
    int32_t c = sbs[u].call_cont_sb;
    if (c >= 0 && sbs[c].owner_fn < 0) {
      sbs[c].owner_fn = f;
      bfs[qt++] = c;
    }
  }
  /* Claim any disconnected trace superblocks */
  for (uint32_t i = 0; i < n_sb; i++) {
    if (sbs[i].owner_fn < 0) {
      sbs[i].owner_fn = (int32_t)n_fn;
      fns[n_fn].entry_sb = (int32_t)i;
      is_resume[sbs[i].start_pc] = 1;
      n_fn++;
      bfs[qt++] = (int32_t)i;
      while (qh < qt) {
        int32_t u = bfs[qh++];
        int32_t f = sbs[u].owner_fn;
        for (uint32_t k = 0; k < sbs[u].n_succ; k++) {
          int32_t v = sbs[u].succ[k];
          if (v >= 0 && sbs[v].owner_fn < 0) { sbs[v].owner_fn = f; bfs[qt++] = v; }
        }
        int32_t c = sbs[u].call_cont_sb;
        if (c >= 0 && sbs[c].owner_fn < 0) { sbs[c].owner_fn = f; bfs[qt++] = c; }
      }
    }
  }
  free(bfs);

  /* Also mark any superblock jumped to across functions as resumable */
  for (uint32_t i = 0; i < n_sb; i++) {
    for (uint32_t k = 0; k < sbs[i].n_succ; k++) {
      int32_t v = sbs[i].succ[k];
      if (v >= 0 && sbs[v].owner_fn != sbs[i].owner_fn) {
        is_resume[sbs[v].start_pc] = 1;
      }
    }
  }

  /* Step 5: Per-Function Tarjan SCC + RPO Topological Ordering */
  for (uint32_t f = 0; f < n_fn; f++) {
    uint32_t m = 0;
    for (uint32_t i = 0; i < n_sb; i++) if (sbs[i].owner_fn == (int32_t)f) m++;
    int32_t *raw_list = (int32_t *)malloc((size_t)m * sizeof(int32_t));
    uint32_t pos = 0;
    raw_list[pos++] = fns[f].entry_sb;
    for (uint32_t i = 0; i < n_sb; i++) {
      if (sbs[i].owner_fn == (int32_t)f && (int32_t)i != fns[f].entry_sb) {
        raw_list[pos++] = (int32_t)i;
      }
    }

    tarjan_ctx_t tj = {
        .all_sbs     = sbs,
        .fn_sbs      = raw_list,
        .m           = m,
        .fn_id       = (int32_t)f,
        .dfn         = (int32_t *)calloc(m, sizeof(int32_t)),
        .low         = (int32_t *)calloc(m, sizeof(int32_t)),
        .on_stk      = (uint8_t *)calloc(m, 1),
        .stk         = (int32_t *)malloc((size_t)m * sizeof(int32_t)),
        .stk_top     = 0,
        .timer       = 0,
        .scc_members = (int32_t *)malloc((size_t)m * sizeof(int32_t)),
        .members_len = 0,
        .scc_offs    = (uint32_t *)malloc((size_t)m * sizeof(uint32_t)),
        .scc_lens    = (uint32_t *)malloc((size_t)m * sizeof(uint32_t)),
        .n_sccs      = 0,
    };
    for (uint32_t u = 0; u < m; u++) {
      if (tj.dfn[u] == 0) tarjan_dfs(&tj, u);
    }

    fns[f].sbs    = (int32_t *)malloc((size_t)m * sizeof(int32_t));
    fns[f].n_sbs  = m;
    fns[f].sccs   = (aco_scc_span_t *)malloc((size_t)tj.n_sccs * sizeof(aco_scc_span_t));
    fns[f].n_sccs = tj.n_sccs;

    uint8_t *in_scc = (uint8_t *)calloc(m, 1);
    uint8_t *vis    = (uint8_t *)calloc(m, 1);
    int32_t *post   = (int32_t *)malloc((size_t)m * sizeof(int32_t));

    uint32_t cur_lb = 0;
    /* Reverse Tarjan output to obtain strict topological order of SCCs */
    for (uint32_t rev = 0; rev < tj.n_sccs; rev++) {
      uint32_t cidx = tj.n_sccs - 1 - rev;
      uint32_t off  = tj.scc_offs[cidx];
      uint32_t clen = tj.scc_lens[cidx];
      uint32_t lb_start = cur_lb;
      int is_loop = 0;

      if (clen == 1) {
        uint32_t u = (uint32_t)tj.scc_members[off];
        int32_t usb = raw_list[u];
        for (uint32_t k = 0; k < sbs[usb].n_succ; k++) {
          if (sbs[usb].succ[k] == usb) is_loop = 1;
        }
        fns[f].sbs[cur_lb] = usb;
        sbs[usb].local_lb = cur_lb;
        cur_lb++;
      } else {
        is_loop = 1;
        memset(in_scc, 0, m);
        memset(vis, 0, m);
        for (uint32_t j = 0; j < clen; j++) in_scc[tj.scc_members[off + j]] = 1;

        /* Pick header: prefer entry_sb (u == 0) or first member with an incoming edge from earlier SCC */
        int hdr = -1;
        if (in_scc[0]) hdr = 0;
        for (uint32_t prev_lb = 0; prev_lb < lb_start && hdr < 0; prev_lb++) {
          const aco_sb_t *psb = &sbs[fns[f].sbs[prev_lb]];
          for (uint32_t k = 0; k < psb->n_succ; k++) {
            int vi = find_local_idx(raw_list, m, psb->succ[k]);
            if (vi >= 0 && in_scc[vi]) { hdr = vi; break; }
          }
        }
        if (hdr < 0) hdr = tj.scc_members[off + clen - 1];

        uint32_t post_len = 0;
        scc_rpo_dfs(sbs, raw_list, m, (int32_t)f, in_scc, vis, post, &post_len, (uint32_t)hdr);
        for (uint32_t j = 0; j < clen; j++) {
          uint32_t u = (uint32_t)tj.scc_members[off + j];
          if (!vis[u]) scc_rpo_dfs(sbs, raw_list, m, (int32_t)f, in_scc, vis, post, &post_len, u);
        }
        /* Reverse postorder places loop header first and forward edges increasing */
        for (uint32_t j = 0; j < post_len; j++) {
          int32_t usb = raw_list[post[post_len - 1 - j]];
          fns[f].sbs[cur_lb] = usb;
          sbs[usb].local_lb = cur_lb;
          cur_lb++;
        }
      }
      fns[f].sccs[rev] = (aco_scc_span_t){
          .lb_lo   = lb_start,
          .lb_hi   = cur_lb - 1,
          .is_loop = is_loop,
      };
      st.hot_sccs++;
      if (is_loop) st.hot_loop_sccs++;
    }

    free(in_scc); free(vis); free(post);
    free(tj.dfn); free(tj.low); free(tj.on_stk); free(tj.stk);
    free(tj.scc_members); free(tj.scc_offs); free(tj.scc_lens);
    free(raw_list);
  }

  st.hot_functions   = n_fn;
  st.hot_superblocks = n_sb;
  st.hot_insns       = n_hot_insns;

  /* Step 6: Emit GLSL 460 Shader */
  aco_strbuf_t out;
  sb_init(&out, (size_t)n_hot_insns * 96u + 16384u);

  /* Check if PDA/SHA-256 syscalls are actually reached in hot_pc (avoids dead GF(2^255-19) codegen) */
  int hot_has_pda = opts->force_pda_support ? 1 : 0;
  for (uint32_t i = 0; i < N && !hot_has_pda; i++) {
    if (!hot_pc[i]) continue;
    aco_sbpf_slot_t s = text[i];
    if (is_ext_syscall(s, ver)) {
      uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
      if (sid == ACO_SYS_SHA256 || sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS ||
          sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) {
        hot_has_pda = 1;
      }
    }
  }
  st.has_pda = hot_has_pda;

  sb_printf(&out, "#version 460\n");
  sb_printf(&out, "#extension GL_GOOGLE_include_directive : require\n");
  sb_printf(&out, "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n");
  sb_printf(&out, "#extension GL_EXT_control_flow_attributes : require\n");
  if (hot_has_pda) sb_printf(&out, "#define ACO_HAS_PDA 1\n");
  if (opts->enable_cow_slabs) sb_printf(&out, "#define ACO_HAS_COW 1\n");
  sb_printf(&out, "#include \"aco_runtime.glsl\"\n\n");

  /* Emit 16-bucketed tryLookupHotPc so every SPIR-V OpSelectionMerge has bounded fan-in! */
  sb_printf(&out, "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n");
  sb_printf(&out, "    switch (targetPc & 15u) {\n");
  for (uint32_t b = 0; b < 16u; b++) {
    int any_b = 0;
    for (uint32_t i = 0; i < n_sb; i++) if ((sbs[i].start_pc & 15u) == b) { any_b = 1; break; }
    if (!any_b) continue;
    sb_printf(&out, "    case %uu:\n        switch (targetPc) {\n", b);
    for (uint32_t i = 0; i < n_sb; i++) {
      uint32_t spc = sbs[i].start_pc;
      if ((spc & 15u) != b) continue;
      sb_printf(&out, "            case %uu: if (availCu >= %u) { outFn = %uu; outLb = %uu; return true; } break;\n",
                spc, sbs[i].insn_count, (uint32_t)sbs[i].owner_fn, sbs[i].local_lb);
    }
    sb_printf(&out, "            default: break;\n        }\n        break;\n");
  }
  sb_printf(&out, "    default: break;\n    }\n");
  sb_printf(&out, "    outFn = 0u; outLb = 0u;\n");
  sb_printf(&out, "    return false;\n");
  sb_printf(&out, "}\n\n");

  /* Emit Tier-1 Mesa-ACO Hot Function & Superblock Executor with Bounded-Fanin (<=16) Hierarchical Merges */
  sb_printf(&out, "void runHot() {\n");
  sb_printf(&out, "    [[dont_unroll]] for (;;) {\n");
  sb_printf(&out, "        if (mode != MODE_HOT || code != ACO_STATUS_OK) return;\n");
  sb_printf(&out, "        uint lb = next_lb;\n");
  uint32_t n_fgroups = (n_fn + 15u) >> 4;
  sb_printf(&out, "        switch (fn_id >> 4) {\n");

  for (uint32_t fg = 0; fg < n_fgroups; fg++) {
    sb_printf(&out, "        case %uu: {\n", fg);
    sb_printf(&out, "            switch (fn_id & 15u) {\n");
    uint32_t f_end = (fg * 16u + 16u < n_fn) ? (fg * 16u + 16u) : n_fn;
    for (uint32_t f = fg * 16u; f < f_end; f++) {
      sb_printf(&out, "            case %uu: {\n", f & 15u);
      sb_printf(&out, "                do {\n");
      for (uint32_t sc = 0; sc < fns[f].n_sccs; sc++) {
        aco_scc_span_t span = fns[f].sccs[sc];
        int in_loop = span.is_loop;
        int single_loop = (in_loop && span.lb_lo == span.lb_hi);

        if (single_loop) {
          sb_printf(&out, "            if (lb == %uu) {\n", span.lb_lo);
          sb_printf(&out, "                [[dont_unroll]] for (;;) {\n");
        } else if (in_loop) {
          sb_printf(&out, "            if (lb >= %uu && lb <= %uu) {\n", span.lb_lo, span.lb_hi);
          sb_printf(&out, "                [[dont_unroll]] for (;;) {\n");
        }

        for (uint32_t l = span.lb_lo; l <= span.lb_hi; l++) {
          int32_t sb_id = fns[f].sbs[l];
          const aco_sb_t *sb = &sbs[sb_id];
          const char *bi = in_loop ? (single_loop ? "                        " : "                            ")
                                   : "                    ";
          if (!single_loop) {
            if (in_loop) sb_printf(&out, "                    if (lb == %uu) {\n", l);
            else         sb_printf(&out, "            if (lb == %uu) {\n", l);
          }
          sb_printf(&out, "%sdo {\n", bi);

        /* Coalesced Superblock CU Debit (hands off to exact single-step MODE_COLD if cu < SB_COST) */
        sb_printf(&out, "%sif (cu < %u) { pc = %uu; mode = MODE_COLD; ",
                  bi, sb->insn_count, sb->start_pc);
        emit_exit_fn_stmt(&out, "", in_loop);
        sb_printf(&out, "%s}\n", bi);
        sb_printf(&out, "%scu -= %u;\n", bi, sb->insn_count);

        int terminated_explicitly = 0;

        for (uint32_t idx = 0; idx < sb->insn_count; idx++) {
          uint32_t ipc = insn_pcs[sb->insn_first + idx];
          uint32_t suff_rem = sb->insn_count - (idx + 1u);
          aco_sbpf_slot_t s = text[ipc];
          uint32_t op = s.op, cls = op & 7u, k = op >> 4;
          uint32_t d = s.regs & 15u, sr = (s.regs >> 4) & 15u;
          int rr = (op & 8u) != 0;
          int v2 = (ver == 2u);
          uint32_t step = (op == 0x18u) ? 2u : 1u;
          uint32_t next_pc = ipc + step;
          int is_last = (idx + 1u == sb->insn_count);

          if (op == 0x18u) {
            uint64_t lit = (uint64_t)(uint32_t)s.imm |
                           ((uint64_t)(uint32_t)text[ipc + 1u].imm << 32);
            sb_printf(&out, "%sr%u = 0x%016" PRIx64 "ul;\n", bi, d, lit);
            continue;
          }

          if (op == 0x95u) {
            terminated_explicitly = 1;
            sb_printf(&out, "%sif (depth == 0u) { mode = MODE_DONE; ", bi);
            emit_exit_fn_stmt(&out, "", in_loop);
            sb_printf(&out, "%s}\n", bi);
            sb_printf(&out, "%s{ uint hint = popCallFrame(); if (hint != 0xffffffffu) { fn_id = hint >> 16; next_lb = hint & 65535u; } else { mode = MODE_COLD; } }\n", bi);
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x85u && is_ext_syscall(s, ver)) {
            terminated_explicitly = 1;
            uint32_t raw_hash = (uint32_t)s.imm;
            uint32_t sid = aco_jit_syscall_id(raw_hash);
            st.inline_syscalls++;
            if (sid == ACO_SYS_ABORT || sid == ACO_SYS_PANIC) {
              sb_printf(&out, "%scu += %u; code = ACO_STATUS_ABORT; mode = MODE_DONE;\n", bi, suff_rem);
            } else {
              sb_printf(&out, "%scu += %u; pendingSysId = %uu; pendingSysHash = 0x%08xu; pc = %uu;\n",
                        bi, suff_rem, sid, raw_hash, next_pc);
              if (next_pc < N && sb_of_pc[next_pc] >= 0) {
                int32_t csb = sb_of_pc[next_pc];
                sb_printf(&out, "%sfn_id = %uu; next_lb = %uu; pendingNextMode = MODE_HOT; mode = MODE_SYSCALL;\n",
                          bi, (uint32_t)sbs[csb].owner_fn, sbs[csb].local_lb);
              } else {
                sb_printf(&out, "%spendingNextMode = MODE_COLD; mode = MODE_SYSCALL;\n", bi);
              }
            }
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x85u) {
            /* Internal direct CALL */
            terminated_explicitly = 1;
            int64_t tgt = (int64_t)ipc + 1 + s.imm;
            uint32_t ret_hint = 0xffffffffu;
            if (next_pc < N && sb_of_pc[next_pc] >= 0) {
              int32_t csb = sb_of_pc[next_pc];
              ret_hint = ((uint32_t)sbs[csb].owner_fn << 16) | (sbs[csb].local_lb & 65535u);
            }
            sb_printf(&out, "%sif (!pushCallFrame(%uu, 0x%08xu)) { cu += %u; mode = MODE_DONE; ",
                      bi, next_pc, ret_hint, suff_rem);
            emit_exit_fn_stmt(&out, "", in_loop);
            sb_printf(&out, "%s}\n", bi);
            if (tgt >= 0 && tgt < (int64_t)N && sb_of_pc[tgt] >= 0) {
              int32_t tsb = sb_of_pc[tgt];
              sb_printf(&out, "%sfn_id = %uu; next_lb = %uu;\n",
                        bi, (uint32_t)sbs[tsb].owner_fn, sbs[tsb].local_lb);
            } else {
              sb_printf(&out, "%spc = %uu; mode = MODE_COLD;\n",
                        bi, (uint32_t)(tgt < 0 ? N : tgt));
            }
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x8du) {
            /* Indirect CALLX (lowered via if/else ladder so break/continue stay lexically bound!) */
            terminated_explicitly = 1;
            uint32_t reg_idx = v2 ? sr : (ver == 3u ? d : ((uint32_t)s.imm & 15u));
            uint64_t base_va = (ver == 3u ? (uint64_t)0 : (uint64_t)0x100000000u) + (uint64_t)prog->text_vaddr;
            uint32_t ret_hint = 0xffffffffu;
            if (next_pc < N && sb_of_pc[next_pc] >= 0) {
              int32_t csb = sb_of_pc[next_pc];
              ret_hint = ((uint32_t)sbs[csb].owner_fn << 16) | (sbs[csb].local_lb & 65535u);
            }
            sb_printf(&out, "%s{\n", bi);
            sb_printf(&out, "%s    uint64_t rel = r%u - 0x%016" PRIx64 "ul;\n", bi, reg_idx, base_va);
            sb_printf(&out, "%s    uint iVec = prog_arena[4u + 4u * progIdx].x;\n", bi);
            sb_printf(&out, "%s    if ((rel & 7ul) != 0ul || (rel >> 3) >= %uul || (prog_arena[iVec + uint(rel >> 3)].x & 255u) == 0u) {\n",
                      bi, N);
            sb_printf(&out, "%s        code = ACO_STATUS_INVALID_INSN; cu += %u; mode = MODE_DONE;\n", bi, suff_rem);
            sb_printf(&out, "%s    } else if (!pushCallFrame(%uu, 0x%08xu)) {\n", bi, next_pc, ret_hint);
            sb_printf(&out, "%s        cu += %u; mode = MODE_DONE;\n", bi, suff_rem);
            sb_printf(&out, "%s    } else {\n", bi);
            sb_printf(&out, "%s        uint ctgt = uint(rel >> 3);\n", bi);
            int emitted_any = 0;
            for (uint32_t cp = 0; cp < prog->callx_pair_count; cp++) {
              if (prog->callx_pairs[2 * cp] != ipc) continue;
              uint32_t tp = prog->callx_pairs[2 * cp + 1];
              if (tp < N && sb_of_pc[tp] >= 0) {
                int32_t tsb = sb_of_pc[tp];
                sb_printf(&out, "%s        %sif (ctgt == %uu) { fn_id = %uu; next_lb = %uu; }\n",
                          bi, emitted_any ? "else " : "", tp,
                          (uint32_t)sbs[tsb].owner_fn, sbs[tsb].local_lb);
                emitted_any = 1;
              }
            }
            if (emitted_any) {
              sb_printf(&out, "%s        else { pc = ctgt; mode = MODE_COLD; }\n", bi);
            } else {
              sb_printf(&out, "%s        pc = ctgt; mode = MODE_COLD;\n", bi);
            }
            sb_printf(&out, "%s    }\n", bi);
            sb_printf(&out, "%s}\n", bi);
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x05u) {
            terminated_explicitly = 1;
            int64_t tgt = (int64_t)ipc + 1 + s.off;
            emit_edge_transition(&out, bi, sbs, sb_of_pc, N, (int32_t)f, l,
                                 span.lb_lo, span.lb_hi, in_loop, tgt);
            continue;
          }

          if (cls == 5u || (cls == 6u && !v2)) {
            int64_t tgt = (int64_t)ipc + 1 + s.off;
            char cond[128];
            format_jump_cond(cond, sizeof(cond), s, ver);
            if (!is_last) {
              /* Fused cold-exit guard inside a superblock! */
              sb_printf(&out, "%sif %s { cu += %u; pc = %uu; mode = MODE_COLD; ",
                        bi, cond, suff_rem, (uint32_t)(tgt < 0 ? N : tgt));
              emit_exit_fn_stmt(&out, "", in_loop);
              sb_printf(&out, "%s}\n", bi);
            } else {
              terminated_explicitly = 1;
              sb_printf(&out, "%sif %s {\n", bi, cond);
              char inner_ind[40];
              snprintf(inner_ind, sizeof(inner_ind), "%s    ", bi);
              emit_edge_transition(&out, inner_ind, sbs, sb_of_pc, N, (int32_t)f, l,
                                   span.lb_lo, span.lb_hi, in_loop, tgt);
              sb_printf(&out, "%s} else {\n", bi);
              emit_edge_transition(&out, inner_ind, sbs, sb_of_pc, N, (int32_t)f, l,
                                   span.lb_lo, span.lb_hi, in_loop, (int64_t)next_pc);
              sb_printf(&out, "%s}\n", bi);
            }
            continue;
          }

          /* Memory Loads & Stores */
          int moved = v2 && (cls == 7u || (cls == 4u && rr)) &&
                      (k == 2u || k == 3u || k == 8u || k == 9u);
          if (moved || (cls >= 1u && cls <= 3u)) {
            int is_load  = moved ? (cls == 4u) : (cls == 1u);
            int from_reg = moved ? rr : (cls == 3u);
            uint32_t log_sz = moved ? ((k & 1u) + ((k & 8u) >> 2))
                                    : ((0xc6u >> ((op >> 2) & 6u)) & 3u);
            uint32_t sz = 1u << log_sz;
            uint32_t base_reg = is_load ? sr : d;
            int disp = (int)s.off;

            /* Fast Zero-Branch / Single-Branch Macro Lowering (0 OpFunctionCalls in SPIR-V!) */
            uint32_t align_mask = (sz >= 4u) ? 3u : (sz == 2u ? 1u : 0u);
            char val_expr[48];
            if (!is_load) {
              if (from_reg) snprintf(val_expr, sizeof(val_expr), "r%u", sr);
              else          snprintf(val_expr, sizeof(val_expr), "0x%016" PRIx64 "ul", (uint64_t)(int64_t)s.imm);
            }

            if (!r10_mut && base_reg == 10u && disp >= -4096 && disp <= -(int)sz &&
                (((uint32_t)(-disp)) & align_mask) == 0u) {
              st.fast_stack_ops++;
              uint32_t udisp = (uint32_t)(-disp);
              uint32_t woff  = udisp >> 2;
              if (sz == 8u) {
                if (is_load) sb_printf(&out, "%sr%u = L_LD64(ZONE_STACK + (uint(r10) >> 2) - %uu);\n", bi, d, woff);
                else         sb_printf(&out, "%sL_ST64(ZONE_STACK + (uint(r10) >> 2) - %uu, %s);\n", bi, woff, val_expr);
              } else if (sz == 4u) {
                if (is_load) sb_printf(&out, "%sr%u = uint64_t(L_LD32(ZONE_STACK + (uint(r10) >> 2) - %uu));\n", bi, d, woff);
                else         sb_printf(&out, "%sL_ST32(ZONE_STACK + (uint(r10) >> 2) - %uu, uint(%s));\n", bi, woff, val_expr);
              } else if (sz == 2u) {
                uint32_t sh = ((4096u - udisp) & 2u) * 8u;
                uint32_t wd = (4096u - udisp) >> 2;
                if (is_load) {
                  sb_printf(&out, "%sr%u = uint64_t((L_LD32(ZONE_STACK + (uint(r10) >> 2) - 1024u + %uu) >> %uu) & 0xffffu);\n",
                            bi, d, wd, sh);
                } else {
                  sb_printf(&out, "%s{ uint _w = ZONE_STACK + (uint(r10) >> 2) - 1024u + %uu; L_ST32(_w, (L_LD32(_w) & 0x%08xu) | ((uint(%s) & 0xffffu) << %uu)); }\n",
                            bi, wd, ~(0xffffu << sh), val_expr, sh);
                }
              } else {
                uint32_t sh = ((4096u - udisp) & 3u) * 8u;
                uint32_t wd = (4096u - udisp) >> 2;
                if (is_load) {
                  sb_printf(&out, "%sr%u = uint64_t((L_LD32(ZONE_STACK + (uint(r10) >> 2) - 1024u + %uu) >> %uu) & 0xffu);\n",
                            bi, d, wd, sh);
                } else {
                  sb_printf(&out, "%s{ uint _w = ZONE_STACK + (uint(r10) >> 2) - 1024u + %uu; L_ST32(_w, (L_LD32(_w) & 0x%08xu) | ((uint(%s) & 0xffu) << %uu)); }\n",
                            bi, wd, ~(0xffu << sh), val_expr, sh);
                }
              }
            } else {
              /* Direct 2 KiB-page Scalar LUT (0x400000000, 512 pages = 1 MiB) + Stack + Heap Fast Path:
                 Single-buffer LaneArena lowering avoids multi-descriptor NIR branch expansion! */
              uint64_t off64 = (uint64_t)(int64_t)disp;
              sb_printf(&out, "%s{ uint64_t _a = r%u + 0x%016" PRIx64 "ul; uint _hi = uint(_a >> 32), _lo = uint(_a);\n",
                        bi, base_reg, off64);
              sb_printf(&out, "%s  uvec4 _s = (_hi == 2u) ? uvec4(0u, cfg.stackWords * 4u, 0u, 1u)\n", bi);
              sb_printf(&out, "%s           : (_hi == 3u) ? uvec4(0u, cfg.heapWords * 4u, 0u, 1u)\n", bi);
              sb_printf(&out, "%s           : ((_hi == 4u && (_lo >> 11) < 512u) ? shared_arena[lutVecOff + (_lo >> 11)] : uvec4(0u));\n", bi);
              sb_printf(&out, "%s  uint _rel = _lo - _s.x;\n", bi);
              if (is_load) {
                if (align_mask != 0u) {
                  sb_printf(&out, "%s  if (_s.z >= 0x80000000u || _rel + %uu > _s.y || (_rel & %uu) != 0u) { cu += %u; pc = %uu; mode = MODE_WIN_MISS; lb = EXIT_FN; break; }\n",
                            bi, sz, align_mask, suff_rem + 1u, ipc);
                } else {
                  sb_printf(&out, "%s  if (_s.z >= 0x80000000u || _rel >= _s.y) { cu += %u; pc = %uu; mode = MODE_WIN_MISS; lb = EXIT_FN; break; }\n",
                            bi, suff_rem + 1u, ipc);
                }
                sb_printf(&out, "%s  uint _w = ((_hi == 2u) ? ZONE_STACK : (_hi == 3u ? ZONE_HEAP : (ZONE_PRIV + _s.z))) + (_rel >> 2);\n", bi);
                if (sz == 8u)      sb_printf(&out, "%s  r%u = L_LD64(_w); }\n", bi, d);
                else if (sz == 4u) sb_printf(&out, "%s  r%u = uint64_t(L_LD32(_w)); }\n", bi, d);
                else if (sz == 2u) sb_printf(&out, "%s  r%u = uint64_t((L_LD32(_w) >> ((_rel & 2u) * 8u)) & 0xffffu); }\n", bi, d);
                else               sb_printf(&out, "%s  r%u = uint64_t((L_LD32(_w) >> ((_rel & 3u) * 8u)) & 0xffu); }\n", bi, d);
              } else {
                if (align_mask != 0u) {
                  sb_printf(&out, "%s  if ((_s.w & 1u) == 0u || _rel + %uu > _s.y || (_rel & %uu) != 0u) { cu += %u; pc = %uu; mode = MODE_WIN_MISS; lb = EXIT_FN; break; }\n",
                            bi, sz, align_mask, suff_rem + 1u, ipc);
                } else {
                  sb_printf(&out, "%s  if ((_s.w & 1u) == 0u || _rel >= _s.y) { cu += %u; pc = %uu; mode = MODE_WIN_MISS; lb = EXIT_FN; break; }\n",
                            bi, suff_rem + 1u, ipc);
                }
                sb_printf(&out, "%s  uint _w = ((_hi == 2u) ? ZONE_STACK : (_hi == 3u ? ZONE_HEAP : (ZONE_PRIV + _s.z))) + (_rel >> 2);\n", bi);
                if (sz == 8u)      sb_printf(&out, "%s  L_ST64(_w, %s); }\n", bi, val_expr);
                else if (sz == 4u) sb_printf(&out, "%s  L_ST32(_w, uint(%s)); }\n", bi, val_expr);
                else if (sz == 2u) sb_printf(&out, "%s  uint _sh = (_rel & 2u) * 8u; L_ST32(_w, (L_LD32(_w) & ~(0xffffu << _sh)) | ((uint(%s) & 0xffffu) << _sh)); }\n", bi, val_expr);
                else               sb_printf(&out, "%s  uint _sh = (_rel & 3u) * 8u; L_ST32(_w, (L_LD32(_w) & ~(0xffu << _sh)) | ((uint(%s) & 0xffu) << _sh)); }\n", bi, val_expr);
              }
            }
            continue;
          }

          /* ALU32 (cls == 4), ALU64 (cls == 7), and SBFv2 PQR (cls == 6 && v2) */
          if (cls == 4u && k == 13u) {
            if (rr) {
              if (s.imm == 16)      sb_printf(&out, "%sr%u = bswap16(r%u);\n", bi, d, d);
              else if (s.imm == 32) sb_printf(&out, "%sr%u = bswap32(r%u);\n", bi, d, d);
              else                  sb_printf(&out, "%sr%u = bswap64(r%u);\n", bi, d, d);
            } else {
              if (s.imm == 16)      sb_printf(&out, "%sr%u &= 0xfffful;\n", bi, d);
              else if (s.imm == 32) sb_printf(&out, "%sr%u = uint64_t(uint(r%u));\n", bi, d, d);
            }
            continue;
          }

          if (cls == 4u && !v2) {
            /* Fast 32-bit RDNA 2 native VALU lowering for sBPF v0/v1/v3 ALU32 */
            char rhs32[40];
            if (rr) snprintf(rhs32, sizeof(rhs32), "uint(r%u)", sr);
            else    snprintf(rhs32, sizeof(rhs32), "0x%08xu", (uint32_t)s.imm);

            switch (k) {
              case 0u: sb_printf(&out, "%sr%u = uint64_t(int64_t(int(uint(r%u) + %s)));\n", bi, d, d, rhs32); break;
              case 1u: sb_printf(&out, "%sr%u = uint64_t(int64_t(int(uint(r%u) - %s)));\n", bi, d, d, rhs32); break;
              case 2u: sb_printf(&out, "%sr%u = uint64_t(int64_t(int(uint(r%u) * %s)));\n", bi, d, d, rhs32); break;
              case 3u:
                if (!rr && (uint32_t)s.imm != 0u) {
                  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) / 0x%08xu);\n", bi, d, d, (uint32_t)s.imm);
                } else {
                  sb_printf(&out, "%sif (%s == 0u) { code = ACO_STATUS_DIV_ZERO; cu += %u; mode = MODE_DONE; ",
                            bi, rhs32, suff_rem);
                  emit_exit_fn_stmt(&out, "", in_loop);
                  sb_printf(&out, "%s}\n%sr%u = uint64_t(uint(r%u) / %s);\n", bi, bi, d, d, rhs32);
                }
                break;
              case 4u:  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) | %s);\n", bi, d, d, rhs32); break;
              case 5u:  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) & %s);\n", bi, d, d, rhs32); break;
              case 6u:  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) << (%s & 31u));\n", bi, d, d, rhs32); break;
              case 7u:  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) >> (%s & 31u));\n", bi, d, d, rhs32); break;
              case 8u:  sb_printf(&out, "%sr%u = uint64_t(0u - uint(r%u));\n", bi, d, d); break;
              case 9u:
                if (!rr && (uint32_t)s.imm != 0u) {
                  sb_printf(&out, "%sr%u = uint64_t(uint(r%u) %% 0x%08xu);\n", bi, d, d, (uint32_t)s.imm);
                } else {
                  sb_printf(&out, "%sif (%s == 0u) { code = ACO_STATUS_DIV_ZERO; cu += %u; mode = MODE_DONE; ",
                            bi, rhs32, suff_rem);
                  emit_exit_fn_stmt(&out, "", in_loop);
                  sb_printf(&out, "%s}\n%sr%u = uint64_t(uint(r%u) %% %s);\n", bi, bi, d, d, rhs32);
                }
                break;
              case 10u: sb_printf(&out, "%sr%u = uint64_t(uint(r%u) ^ %s);\n", bi, d, d, rhs32); break;
              case 11u: sb_printf(&out, "%sr%u = uint64_t(%s);\n", bi, d, rhs32); break;
              case 12u: sb_printf(&out, "%sr%u = uint64_t(uint(int(uint(r%u)) >> (%s & 31u)));\n", bi, d, d, rhs32); break;
              default:
                sb_printf(&out, "%s{ code = ACO_STATUS_INVALID_INSN; cu += %u; mode = MODE_DONE; ", bi, suff_rem);
                emit_exit_fn_stmt(&out, "", in_loop);
                sb_printf(&out, "%s}\n", bi);
                break;
            }
            continue;
          }

          if (cls == 7u && !v2) {
            /* Direct 64-bit SSA VGPR operations for ALU64 */
            uint64_t imm64 = (uint64_t)(int64_t)s.imm;
            char rhs64[48];
            if (rr) snprintf(rhs64, sizeof(rhs64), "r%u", sr);
            else    snprintf(rhs64, sizeof(rhs64), "0x%016" PRIx64 "ul", imm64);

            switch (k) {
              case 0u: sb_printf(&out, "%sr%u += %s;\n", bi, d, rhs64); break;
              case 1u: sb_printf(&out, "%sr%u -= %s;\n", bi, d, rhs64); break;
              case 2u: sb_printf(&out, "%sr%u *= %s;\n", bi, d, rhs64); break;
              case 3u:
                if (!rr && imm64 != 0ull) {
                  if ((imm64 & (imm64 - 1ull)) == 0ull) {
                    unsigned sh = 0;
                    while ((1ull << sh) != imm64) sh++;
                    sb_printf(&out, "%sr%u >>= %uu;\n", bi, d, sh);
                  } else {
                    sb_printf(&out, "%sr%u = udiv64(r%u, %s);\n", bi, d, d, rhs64);
                  }
                } else {
                  sb_printf(&out, "%sif (%s == 0ul) { code = ACO_STATUS_DIV_ZERO; cu += %u; mode = MODE_DONE; ",
                            bi, rhs64, suff_rem);
                  emit_exit_fn_stmt(&out, "", in_loop);
                  sb_printf(&out, "%s}\n%sr%u = udiv64(r%u, %s);\n", bi, bi, d, d, rhs64);
                }
                break;
              case 4u:  sb_printf(&out, "%sr%u |= %s;\n", bi, d, rhs64); break;
              case 5u:  sb_printf(&out, "%sr%u &= %s;\n", bi, d, rhs64); break;
              case 6u:
                if (rr) sb_printf(&out, "%sr%u <<= (uint(r%u) & 63u);\n", bi, d, sr);
                else    sb_printf(&out, "%sr%u <<= %uu;\n", bi, d, (uint32_t)s.imm & 63u);
                break;
              case 7u:
                if (rr) sb_printf(&out, "%sr%u >>= (uint(r%u) & 63u);\n", bi, d, sr);
                else    sb_printf(&out, "%sr%u >>= %uu;\n", bi, d, (uint32_t)s.imm & 63u);
                break;
              case 8u:  sb_printf(&out, "%sr%u = 0ul - r%u;\n", bi, d, d); break;
              case 9u:
                if (!rr && imm64 != 0ull) {
                  if ((imm64 & (imm64 - 1ull)) == 0ull) {
                    sb_printf(&out, "%sr%u &= 0x%016" PRIx64 "ul;\n", bi, d, (uint64_t)(imm64 - 1u));
                  } else {
                    sb_printf(&out, "%sr%u = umod64(r%u, %s);\n", bi, d, d, rhs64);
                  }
                } else {
                  sb_printf(&out, "%sif (%s == 0ul) { code = ACO_STATUS_DIV_ZERO; cu += %u; mode = MODE_DONE; ",
                            bi, rhs64, suff_rem);
                  emit_exit_fn_stmt(&out, "", in_loop);
                  sb_printf(&out, "%s}\n%sr%u = umod64(r%u, %s);\n", bi, bi, d, d, rhs64);
                }
                break;
              case 10u: sb_printf(&out, "%sr%u ^= %s;\n", bi, d, rhs64); break;
              case 11u: sb_printf(&out, "%sr%u = %s;\n", bi, d, rhs64); break;
              case 12u:
                if (rr) sb_printf(&out, "%sr%u = uint64_t(int64_t(r%u) >> (uint(r%u) & 63u));\n", bi, d, d, sr);
                else    sb_printf(&out, "%sr%u = uint64_t(int64_t(r%u) >> %uu);\n", bi, d, d, (uint32_t)s.imm & 63u);
                break;
              default:
                sb_printf(&out, "%s{ code = ACO_STATUS_INVALID_INSN; cu += %u; mode = MODE_DONE; ", bi, suff_rem);
                emit_exit_fn_stmt(&out, "", in_loop);
                sb_printf(&out, "%s}\n", bi);
                break;
            }
            continue;
          }

          /* SBFv2 ALU & PQR fallback through evalAlu */
          if (cls == 4u || cls == 7u || (cls == 6u && v2)) {
            char b_expr[48];
            if (rr) snprintf(b_expr, sizeof(b_expr), "r%u", sr);
            else    snprintf(b_expr, sizeof(b_expr), "0x%016" PRIx64 "ul", (uint64_t)(int64_t)s.imm);
            sb_printf(&out, "%s{ uint64_t v = evalAlu(%uu, %uu, %s, r%u, %s);\n",
                      bi, cls, k, rr ? "true" : "false", d, b_expr);
            sb_printf(&out, "%s  if (code != ACO_STATUS_OK) { cu += %u; mode = MODE_DONE; ",
                      bi, suff_rem);
            emit_exit_fn_stmt(&out, "", in_loop);
            sb_printf(&out, "%s} r%u = v; }\n", bi, d);
            continue;
          }

          sb_printf(&out, "%s{ code = ACO_STATUS_INVALID_INSN; cu += %u; mode = MODE_DONE; ", bi, suff_rem);
          emit_exit_fn_stmt(&out, "", in_loop);
          sb_printf(&out, "%s}\n", bi);
        }

        /* Implicit fallthrough at end of superblock */
        if (!terminated_explicitly) {
          uint32_t last_pc = insn_pcs[sb->insn_first + sb->insn_count - 1];
          uint32_t step = (text[last_pc].op == 0x18u) ? 2u : 1u;
          emit_edge_transition(&out, bi, sbs, sb_of_pc, N, (int32_t)f, l,
                               span.lb_lo, span.lb_hi, in_loop, (int64_t)(last_pc + step));
        }

        sb_printf(&out, "%s} while (false);\n", bi);
        if (single_loop) {
          sb_printf(&out, "%sif (lb != %uu) break;\n", bi, span.lb_lo);
        } else if (in_loop) {
          sb_printf(&out, "%sif (lb > %uu) break;\n", bi, span.lb_hi);
          sb_printf(&out, "%sif (lb <= %uu) continue;\n", bi, l);
          sb_printf(&out, "                    }\n");
        } else {
          sb_printf(&out, "%sif (lb == EXIT_FN) break;\n", bi);
          sb_printf(&out, "            }\n");
        }
      }

      if (single_loop) {
        sb_printf(&out, "                }\n");
        sb_printf(&out, "                if (lb == EXIT_FN) break;\n");
        sb_printf(&out, "            }\n");
      } else if (in_loop) {
        sb_printf(&out, "                    break;\n");
        sb_printf(&out, "                }\n");
        sb_printf(&out, "                if (lb == EXIT_FN) break;\n");
        sb_printf(&out, "            }\n");
      }
    }
      sb_printf(&out, "                } while (false);\n");
      sb_printf(&out, "                break;\n");
      sb_printf(&out, "            }\n");
    }
    sb_printf(&out, "            default: mode = MODE_COLD; return;\n");
    sb_printf(&out, "            }\n");
    sb_printf(&out, "            break;\n");
    sb_printf(&out, "        }\n");
  }

  sb_printf(&out, "        default: mode = MODE_COLD; return;\n");
  sb_printf(&out, "        }\n");
  sb_printf(&out, "    }\n");
  sb_printf(&out, "}\n\n");

  /* Top-level main(): alternates between Tier-1 Mesa-ACO runHot() and Tier-0 runColdLoop() */
  sb_printf(&out, "void main() {\n");
  sb_printf(&out, "    if (gl_GlobalInvocationID.x >= cfg.laneCount) return;\n");
  sb_printf(&out, "    initLaneState();\n");
  sb_printf(&out, "    uint hFn, hLb;\n");
  sb_printf(&out, "    if (tryLookupHotPc(pc, cu, hFn, hLb)) {\n");
  sb_printf(&out, "        fn_id = hFn; next_lb = hLb; mode = MODE_HOT;\n");
  sb_printf(&out, "    } else {\n");
  sb_printf(&out, "        mode = MODE_COLD;\n");
  sb_printf(&out, "    }\n");
  sb_printf(&out, "    [[dont_unroll]] while (mode != MODE_DONE && code == ACO_STATUS_OK) {\n");
  sb_printf(&out, "        if (mode == MODE_HOT) runHot();\n");
  sb_printf(&out, "        else if (mode == MODE_SYSCALL) {\n");
  sb_printf(&out, "            int sr = execSyscall(pendingSysId, pendingSysHash, pc);\n");
  sb_printf(&out, "            mode = (sr == 0) ? pendingNextMode : MODE_DONE;\n");
  sb_printf(&out, "        }\n");
  if (opts->inline_cold_interp) {
    sb_printf(&out, "        else if (mode == MODE_COLD || mode == MODE_WIN_MISS) runColdLoop(true, mode == MODE_WIN_MISS);\n");
  } else {
    sb_printf(&out, "        else if (mode == MODE_WIN_MISS) runColdLoop(true, true);\n");
    sb_printf(&out, "        else if (mode == MODE_COLD) { yieldInfo = pc; code = ACO_STATUS_YIELD_COLD; mode = MODE_DONE; }\n");
  }
  sb_printf(&out, "    }\n");
  sb_printf(&out, "    saveContinuation();\n");
  sb_printf(&out, "}\n");

  for (uint32_t f = 0; f < n_fn; f++) {
    free(fns[f].sbs);
    free(fns[f].sccs);
  }
  free(fns);
  free(sbs);
  free(insn_pcs);
  free(hot_pc);
  free(is_fn_entry);
  free(is_sb_start);
  free(is_resume);
  free(sb_of_pc);

  if (out.oom) {
    free(out.buf);
    return ACO_JIT_ERR_NOMEM;
  }
  st.transpile_ms = aco_now_ms() - t0;
  if (out_stats) *out_stats = st;
  *out_glsl = out.buf;
  *out_glsl_len = out.len;
  return ACO_JIT_SUCCESS;
}

int aco_jit_compile_spirv(const char  *glsl_source,
                          size_t       glsl_len,
                          const char  *include_dir,
                          const char  *compiler_bin,
                          uint32_t   **out_spv_words,
                          size_t      *out_spv_bytes,
                          double      *out_compile_ms) {
  if (!glsl_source || glsl_len == 0 || !out_spv_words || !out_spv_bytes) {
    return ACO_JIT_ERR_ARGS;
  }
  static atomic_uint seq = 0;
  unsigned id = atomic_fetch_add_explicit(&seq, 1u, memory_order_relaxed);
  const char *tmp_dir = (access("/dev/shm", W_OK) == 0) ? "/dev/shm" : "/tmp";
  char src_path[256], spv_path[256], cmd[1024];
  snprintf(src_path, sizeof(src_path), "%s/aco_jit_%d_%u.comp", tmp_dir, (int)getpid(), id);
  snprintf(spv_path, sizeof(spv_path), "%s/aco_jit_%d_%u.spv",  tmp_dir, (int)getpid(), id);

  FILE *f = fopen(src_path, "wb");
  if (!f) return ACO_JIT_ERR_COMPILER;
  if (fwrite(glsl_source, 1, glsl_len, f) != glsl_len) {
    fclose(f);
    unlink(src_path);
    return ACO_JIT_ERR_COMPILER;
  }
  fclose(f);

  const char *bin = (compiler_bin && *compiler_bin) ? compiler_bin : "glslangValidator";
  const char *inc = (include_dir && *include_dir) ? include_dir : ".";
  int is_glslc = (strstr(bin, "glslc") != NULL);

  double t0 = aco_now_ms();
  if (is_glslc) {
    snprintf(cmd, sizeof(cmd),
             "\"%s\" --target-env=vulkan1.2 -O -I\"%s\" \"%s\" -o \"%s\"",
             bin, inc, src_path, spv_path);
  } else {
    snprintf(cmd, sizeof(cmd),
             "\"%s\" -V --target-env vulkan1.2 -I\"%s\" \"%s\" -o \"%s\" >/dev/null",
             bin, inc, src_path, spv_path);
  }
  int rc = system(cmd);
  double elapsed = aco_now_ms() - t0;
  unlink(src_path);

  if (rc != 0) {
    unlink(spv_path);
    return ACO_JIT_ERR_COMPILER;
  }

  FILE *sf = fopen(spv_path, "rb");
  if (!sf) {
    unlink(spv_path);
    return ACO_JIT_ERR_COMPILER;
  }
  fseek(sf, 0, SEEK_END);
  long sz = ftell(sf);
  rewind(sf);
  if (sz <= 0 || (sz % 4) != 0) {
    fclose(sf);
    unlink(spv_path);
    return ACO_JIT_ERR_COMPILER;
  }
  uint32_t *words = (uint32_t *)malloc((size_t)sz);
  if (!words || fread(words, 1, (size_t)sz, sf) != (size_t)sz) {
    free(words);
    fclose(sf);
    unlink(spv_path);
    return ACO_JIT_ERR_NOMEM;
  }
  fclose(sf);
  unlink(spv_path);

  *out_spv_words = words;
  *out_spv_bytes = (size_t)sz;
  if (out_compile_ms) *out_compile_ms = elapsed;
  return ACO_JIT_SUCCESS;
}
