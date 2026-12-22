#define _POSIX_C_SOURCE 200809L
#include "aco_jit.h"

#include <inttypes.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "platform.h"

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
  for (uint32_t i = 0; i < slot_count; i++) {
    aco_sbpf_slot_t s = text[i];
    uint32_t op = s.op, cls = op & 7u;
    aco_gpu_insn_t x = {op | ((uint32_t)s.regs << 8), (uint16_t)s.off, (uint32_t)s.imm, 0};
    if (op == 0x18u) {
      if (i + 1 >= slot_count) return ACO_JIT_ERR_ELF;
      x.target = (uint32_t)text[i + 1].imm;
      out_decoded[i] = x;
      out_decoded[i + 1] = (aco_gpu_insn_t){0, 0, 0, 0};
      i++;
      continue;
    }
    if (cls == 5u || (cls == 6u && sbpf_version != 2u)) {
      int is_sys = (op == 0x85u) && (sbpf_version == 3u ? s.regs < 16 : s.regs == 0xf0);
      if (is_sys) {
        x.tag = 0x185u; /* bit 8 marks external syscall unambiguously */
        x.target = aco_jit_syscall_id((uint32_t)s.imm);
      } else if (op != 0x95u && op != 0x8du) {
        int64_t tgt = (int64_t)i + 1 + (op == 0x85u ? (int64_t)s.imm : (int64_t)s.off);
        if (tgt < 0 || tgt >= (int64_t)slot_count) return ACO_JIT_ERR_ELF;
        x.target = (uint32_t)tgt;
        if (op == 0x85u) x.tag = 0x085u;
      }
    }
    out_decoded[i] = x;
  }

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
    out->addr_phase_mask  = prof->addr_phase_mask;
    out->exact_mem        = prof->exact_mem;
    out->regions          = prof->regions;
    out->callx_pairs      = prof->callx_pairs;
    out->callx_pair_count = prof->callx_pair_count;
  }
}

int aco_jit_profile_init(aco_profile_t *prof, uint32_t slot_count) {
  if (!prof || slot_count == 0) return ACO_JIT_ERR_ARGS;
  memset(prof, 0, sizeof(*prof));
  prof->slot_count = slot_count;
  prof->hot_pc_bitmap   = (uint8_t *)calloc(slot_count, 1);
  prof->pc_hit_counts   = (uint32_t *)calloc(slot_count, sizeof(uint32_t));
  prof->addr_phase_mask = (uint8_t *)calloc(slot_count, 1);
  prof->exact_mem       = (uint8_t *)calloc(slot_count, 1);
  prof->regions         = (uint8_t *)calloc(slot_count, 1);
  if (!prof->hot_pc_bitmap || !prof->pc_hit_counts || !prof->addr_phase_mask || !prof->exact_mem || !prof->regions) {
    free(prof->exact_mem);
    free(prof->regions);
    free(prof->hot_pc_bitmap);
    free(prof->pc_hit_counts);
    free(prof->addr_phase_mask);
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
  free(prof->exact_mem);
  free(prof->regions);
  free(prof->hot_pc_bitmap);
  free(prof->pc_hit_counts);
  free(prof->addr_phase_mask);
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
  int32_t  succ[64];   /* hot intraprocedural successor sb_ids: side exits, then where its end leads, likeliest last */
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

/* What a call record says about its return point: stage << 24 | function << 13 | block. Only the
   shader that pushed the record can use the last two, so a return checks the stage first. */
static uint32_t return_hint(uint32_t stage, uint32_t fn, uint32_t lb) {
  if (fn >= 2048u || lb >= 8192u) return 0xffffffffu;
  return (stage << 24) | (fn << 13) | lb;
}

/* Where a window's loads come from */
enum { FROM_LANE, FROM_ANY, FROM_SHARED, FROM_PROGRAM };
static const char *const k_load32[] = {"L_LD32(_wb%u + %s)", "fastRoLoad32(_wb%u, %s)", "sharedLoad32(_wb%u + %s)", "progWordLoad32(_wb%u + %s)"};

static int is_ext_syscall(aco_sbpf_slot_t s, uint32_t ver) {
  return s.op == 0x85u && (ver == 3u ? s.regs < 16 : s.regs == 0xf0);
}

/* compiler-builtins' __multi3 as four mainnet programs of the captured slot have it, both Pump
   programs and Whirlpool among them. See wideMultiply() in aco_runtime.glsl. */
static const aco_sbpf_slot_t k_multi3[44] = {
    {0x7b,0x3a,-16,0}, {0x7b,0x1a,-8,0}, {0xbf,0x21,0,0}, {0x67,0x01,0,32}, {0x77,0x01,0,32}, {0xbf,0x47,0,0},
    {0x67,0x07,0,32}, {0x77,0x07,0,32}, {0xbf,0x26,0,0}, {0x77,0x06,0,32}, {0xbf,0x73,0,0}, {0x2f,0x13,0,0},
    {0x2f,0x67,0,0}, {0xbf,0x40,0,0}, {0x77,0x00,0,32}, {0xbf,0x09,0,0}, {0x2f,0x19,0,0}, {0xbf,0x91,0,0},
    {0x0f,0x71,0,0}, {0xb7,0x08,0,1}, {0xad,0x91,1,0}, {0xb7,0x08,0,0}, {0xbf,0x19,0,0}, {0x67,0x09,0,32},
    {0xbf,0x37,0,0}, {0x0f,0x97,0,0}, {0xb7,0x09,0,1}, {0xad,0x37,1,0}, {0xb7,0x09,0,0}, {0x79,0xa3,-8,0},
    {0x7b,0x73,0,0}, {0x77,0x01,0,32}, {0x67,0x08,0,32}, {0x4f,0x18,0,0}, {0x79,0xa1,-16,0}, {0x2f,0x14,0,0},
    {0x2f,0x25,0,0}, {0x2f,0x60,0,0}, {0x0f,0x80,0,0}, {0x0f,0x45,0,0}, {0x0f,0x90,0,0}, {0x0f,0x05,0,0},
    {0x7b,0x53,8,0}, {0x95,0x00,0,0}};
/* Whether the call at slot `pc` goes to it */
static int calls_multi3(const aco_program_view_t *p, uint32_t pc) {
  aco_sbpf_slot_t s = p->text[pc];
  int64_t to = (int64_t)pc + 1 + s.imm;
  return p->sbpf_version == 0u && s.op == 0x85u && s.regs != 0xf0 && to >= 0 && to + 44 <= (int64_t)p->slot_count &&
         memcmp(p->text + to, k_multi3, sizeof(k_multi3)) == 0;
}

/* The syscall id when the call at slot `pc` goes to Rust's memcmp, memcpy or memset function, else 0.
   See leafEnter() in aco_runtime.glsl. */
static uint32_t leaf_mem(const aco_program_view_t *p, uint32_t pc) {
  static const aco_sbpf_slot_t cmp[8] = {{0x62,0x0a,-4,0},{0xbf,0xa4,0,0},{0x07,0x04,0,-4},{0x85,0xf0,0,0},{0x61,0xa0,-4,0},{0x67,0x00,0,32},{0xc7,0x00,0,32},{0x95,0,0,0}};
  static const aco_sbpf_slot_t cpy[4] = {{0xbf,0x16,0,0},{0x85,0xf0,0,0},{0xbf,0x60,0,0},{0x95,0,0,0}};
  aco_sbpf_slot_t s = p->text[pc];
  int64_t to = (int64_t)pc + 1 + s.imm;
  if (p->sbpf_version != 0u || s.op != 0x85u || s.regs == 0xf0 || to < 0) return 0;
  for (int k = 0; k < 2; k++) {
    const aco_sbpf_slot_t *want = k ? cpy : cmp;
    uint32_t n = k ? 4u : 8u, at = k ? 1u : 3u, i = 0;
    if (to + n > (int64_t)p->slot_count) continue;
    for (; i < n; i++) if (memcmp(&p->text[to + i], &want[i], i == at ? 4u : 8u)) break; /* the syscall's hash is looked at below */
    if (i < n) continue;
    uint32_t id = aco_jit_syscall_id((uint32_t)p->text[to + at].imm);
    if (k ? id == ACO_SYS_MEMCPY || id == ACO_SYS_MEMSET : id == ACO_SYS_MEMCMP) return id;
  }
  return 0;
}

/* A load or store the profile says windows cannot serve */
static int is_exact_mem(const aco_program_view_t *p, aco_sbpf_slot_t s, uint32_t pc) {
  uint32_t cls = s.op & 7u;
  return p->exact_mem && p->exact_mem[pc] && cls >= 1u && cls <= 3u && p->sbpf_version != 2u;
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

/* Blocks of a function, or of a loop in it, stand in an order every edge follows forward, each under
   `if (lb == its number)`. Tested one after the other, going from one block to a far one costs a
   compare and a branch per block between them, which was most of the time of a real program. So the
   sequence is halved again and again: `if (lb < middle) { first half } if (lb <= last) { second }`.
   pre[i] and post[i] are the braces around item i; lo[] and hi[] its block numbers. */
typedef struct { char *pre; uint8_t post; } nest_t;
static int nest_items(nest_t *n, const uint32_t *lo, const uint32_t *hi, uint32_t a, uint32_t b) {
  if (b - a <= 2u) return 1;
  uint32_t m = (a + b) / 2u;
  for (int k = 0; k < 2; k++) {
    nest_t *at = &n[k ? m : a];
    size_t len = at->pre ? strlen(at->pre) : 0u;
    char *s = (char *)realloc(at->pre, len + 40u);
    if (!s) return 0;
    at->pre = s;
    if (k) snprintf(s + len, 40u, "if (lb <= %uu) {\n", hi[b - 1u]);
    else   snprintf(s + len, 40u, "if (lb < %uu) {\n", lo[m]);
  }
  n[m - 1u].post++;
  n[b - 1u].post++;
  return nest_items(n, lo, hi, a, m) && nest_items(n, lo, hi, m, b);
}
static nest_t *nest_make(aco_strbuf_t *out, const uint32_t *lo, const uint32_t *hi, uint32_t n) {
  nest_t *t = (nest_t *)calloc(n ? n : 1u, sizeof(*t));
  if (!t || !nest_items(t, lo, hi, 0, n)) out->oom = 1;
  return t;
}
static void nest_open(aco_strbuf_t *out, const nest_t *t, uint32_t i) {
  if (t && t[i].pre) sb_printf(out, "%s", t[i].pre);
}
static void nest_close(aco_strbuf_t *out, const nest_t *t, uint32_t i) {
  for (uint32_t k = 0; t && k < t[i].post; k++) sb_printf(out, "}\n");
}
static void nest_free(nest_t *t, uint32_t n) {
  for (uint32_t i = 0; t && i < n; i++) free(t[i].pre);
  free(t);
}

/* Functions [a, b) under a tree of `if (fn_id < middle) ... else ...`: what precedes function f */
static void fn_tree_open(aco_strbuf_t *out, uint32_t a, uint32_t b, uint32_t f) {
  while (b - a > 1u) {
    uint32_t m = (a + b) / 2u;
    if (f == a) sb_printf(out, "        if (fn_id < %uu) {\n", m);
    if (f == m) sb_printf(out, "        } else {\n");
    if (f < m) b = m; else a = m;
  }
}
static void fn_tree_close(aco_strbuf_t *out, uint32_t a, uint32_t b, uint32_t f) {
  while (b - a > 1u) {
    uint32_t m = (a + b) / 2u;
    if (f == b - 1u) sb_printf(out, "        }\n");
    if (f < m) b = m; else a = m;
  }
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

/* One load or store of `sz` bytes at byte `rel` of window `_wb<gid>`. The window base is
   word-aligned relative to its segment, so the access has a fixed position inside its words:
   word-aligned ones are direct loads/stores, the rest shift and merge the two or three words they
   touch (packed instruction data and unpadded account fields are read this way). `ro` windows
   may be backed by program rodata or the shared arena and go through fastRoLoad32/64. */
static void emit_window_access(aco_strbuf_t *out,
                               const char   *bi,
                               unsigned      gid,
                               int           ro,
                               int           is_load,
                               uint32_t      sz,
                               uint32_t      rel,
                               uint32_t      d,
                               const char   *val_expr) {
  uint32_t wd = rel >> 2, k = rel & 3u, sh = k * 8u, rs = 32u - sh;
  char w0[64], w1[64], w2[64];
  char at[3][16];
  for (uint32_t i = 0; i < 3u; i++) snprintf(at[i], sizeof(at[i]), "%uu", wd + i);
  snprintf(w0, sizeof(w0), k_load32[ro], gid, at[0]);
  snprintf(w1, sizeof(w1), k_load32[ro], gid, at[1]);
  snprintf(w2, sizeof(w2), k_load32[ro], gid, at[2]);
  if (is_load) {
    if (sz == 1u) {
      sb_printf(out, "%sr%u = uint64_t((%s >> %uu) & 0xffu);\n", bi, d, w0, sh);
    } else if (sz == 2u) {
      if (k <= 2u) sb_printf(out, "%sr%u = uint64_t((%s >> %uu) & 0xffffu);\n", bi, d, w0, sh);
      else         sb_printf(out, "%sr%u = uint64_t(((%s >> 24u) | (%s << 8u)) & 0xffffu);\n", bi, d, w0, w1);
    } else if (sz == 4u) {
      if (k == 0u) sb_printf(out, "%sr%u = uint64_t(%s);\n", bi, d, w0);
      else         sb_printf(out, "%sr%u = uint64_t((%s >> %uu) | (%s << %uu));\n", bi, d, w0, sh, w1, rs);
    } else {
      if (k == 0u) {
        if (ro == FROM_ANY) sb_printf(out, "%sr%u = fastRoLoad64(_wb%u, %uu);\n", bi, d, gid, wd);
        else                sb_printf(out, "%sr%u = pair64(%s, %s);\n", bi, d, w0, w1);
      } else {
        sb_printf(out, "%s{ uint _m = %s; r%u = pair64((%s >> %uu) | (_m << %uu), (_m >> %uu) | (%s << %uu)); }\n",
                  bi, w1, d, w0, sh, rs, sh, w2, rs);
      }
    }
    return;
  }
  /* Stores: windows with a store are lane-backed */
  uint32_t lowmask = (k == 0u) ? 0u : ((1u << sh) - 1u);
  if (sz == 1u) {
    sb_printf(out, "%s{ uint _w = _wb%u + %uu; L_ST32(_w, (L_LD32(_w) & 0x%08xu) | ((uint(%s) & 0xffu) << %uu)); }\n",
              bi, gid, wd, ~(0xffu << sh), val_expr, sh);
  } else if (sz == 2u) {
    if (k <= 2u) {
      sb_printf(out, "%s{ uint _w = _wb%u + %uu; L_ST32(_w, (L_LD32(_w) & 0x%08xu) | ((uint(%s) & 0xffffu) << %uu)); }\n",
                bi, gid, wd, ~(0xffffu << sh), val_expr, sh);
    } else {
      sb_printf(out, "%s{ uint _w = _wb%u + %uu, _v = uint(%s) & 0xffffu; "
                     "L_ST32(_w, (L_LD32(_w) & 0x00ffffffu) | (_v << 24u)); "
                     "L_ST32(_w + 1u, (L_LD32(_w + 1u) & 0xffffff00u) | (_v >> 8u)); }\n",
                bi, gid, wd, val_expr);
    }
  } else if (sz == 4u) {
    if (k == 0u) {
      sb_printf(out, "%sL_ST32(_wb%u + %uu, uint(%s));\n", bi, gid, wd, val_expr);
    } else {
      sb_printf(out, "%s{ uint _w = _wb%u + %uu, _v = uint(%s); "
                     "L_ST32(_w, (L_LD32(_w) & 0x%08xu) | (_v << %uu)); "
                     "L_ST32(_w + 1u, (L_LD32(_w + 1u) & 0x%08xu) | (_v >> %uu)); }\n",
                bi, gid, wd, val_expr, lowmask, sh, ~lowmask, rs);
    }
  } else {
    if (k == 0u) {
      sb_printf(out, "%sL_ST64(_wb%u + %uu, %s);\n", bi, gid, wd, val_expr);
    } else {
      sb_printf(out, "%s{ uint _w = _wb%u + %uu; uint64_t _v = %s; uint _l = uint(_v), _h = uint(_v >> 32); "
                     "L_ST32(_w, (L_LD32(_w) & 0x%08xu) | (_l << %uu)); "
                     "L_ST32(_w + 1u, (_l >> %uu) | (_h << %uu)); "
                     "L_ST32(_w + 2u, (L_LD32(_w + 2u) & 0x%08xu) | (_h >> %uu)); }\n",
                bi, gid, wd, val_expr, lowmask, sh, rs, sh, ~lowmask, rs);
    }
  }
}

/* One access through a window whose start may sit anywhere inside a word (`_ph<gid>` = start
   address & 3, known only at run time). The access begins `_s` bits into word `_p >> 2` and
   continues into the next one or two words when `_s` is not 0; those words are read (or written)
   only in that case, so the access never leaves the resolved span. `_n` is 1 when it continues,
   `_c` the complementary shift. */
static void emit_window_access_dyn(aco_strbuf_t *out,
                                   const char   *bi,
                                   unsigned      gid,
                                   int           ro,
                                   int           is_load,
                                   uint32_t      sz,
                                   uint32_t      rel,
                                   uint32_t      d,
                                   const char   *val_expr) {
  char w0[64], w1n[64], w1[64], w2n[64];
  snprintf(w0,  sizeof(w0),  k_load32[ro], gid, "_i");
  snprintf(w1n, sizeof(w1n), k_load32[ro], gid, "_i + _n");
  snprintf(w1,  sizeof(w1),  k_load32[ro], gid, "_i + 1u");
  snprintf(w2n, sizeof(w2n), k_load32[ro], gid, "_i + 1u + _n");

  sb_printf(out, "%s{ uint _p = _ph%u + %uu, _i = _p >> 2, _s = (_p & 3u) * 8u; ", bi, gid, rel);
  if (is_load) {
    if (sz == 1u) {
      sb_printf(out, "r%u = uint64_t((%s >> _s) & 0xffu); }\n", d, w0);
    } else if (sz == 2u) {
      sb_printf(out, "uint _n = uint(_s == 24u); r%u = uint64_t(((%s >> _s) | ((%s << 8u) * _n)) & 0xffffu); }\n",
                d, w0, w1n);
    } else if (sz == 4u) {
      sb_printf(out, "uint _n = uint(_s != 0u), _c = (32u - _s) & 31u; "
                     "r%u = uint64_t((%s >> _s) | ((%s << _c) * _n)); }\n", d, w0, w1n);
    } else {
      sb_printf(out, "uint _n = uint(_s != 0u), _c = (32u - _s) & 31u, _m = %s; "
                     "r%u = pair64((%s >> _s) | ((_m << _c) * _n), (_m >> _s) | ((%s << _c) * _n)); }\n",
                w1, d, w0, w2n);
    }
    return;
  }
  /* Stores: windows with a store are lane-backed */
  sb_printf(out, "uint _w = _wb%u + _i; ", gid);
  if (sz == 1u) {
    sb_printf(out, "L_ST32(_w, (L_LD32(_w) & ~(0xffu << _s)) | ((uint(%s) & 0xffu) << _s)); }\n", val_expr);
  } else if (sz == 2u) {
    sb_printf(out, "uint _v = uint(%s) & 0xffffu; "
                   "L_ST32(_w, (L_LD32(_w) & ~(0xffffu << _s)) | (_v << _s)); "
                   "if (_s == 24u) L_ST32(_w + 1u, (L_LD32(_w + 1u) & 0xffffff00u) | (_v >> 8u)); }\n",
              val_expr);
  } else if (sz == 4u) {
    sb_printf(out, "uint _v = uint(%s), _c = (32u - _s) & 31u; "
                   "L_ST32(_w, (L_LD32(_w) & ~(0xffffffffu << _s)) | (_v << _s)); "
                   "if (_s != 0u) L_ST32(_w + 1u, (L_LD32(_w + 1u) & (0xffffffffu << _s)) | (_v >> _c)); }\n",
              val_expr);
  } else {
    sb_printf(out, "uint64_t _v = %s; uint _l = uint(_v), _h = uint(_v >> 32), _c = (32u - _s) & 31u, _n = uint(_s != 0u); "
                   "L_ST32(_w, (L_LD32(_w) & ~(0xffffffffu << _s)) | (_l << _s)); "
                   "L_ST32(_w + 1u, ((_l >> _c) * _n) | (_h << _s)); "
                   "if (_s != 0u) L_ST32(_w + 2u, (L_LD32(_w + 2u) & (0xffffffffu << _s)) | (_h >> _c)); }\n",
              val_expr);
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
  int slim_hot = !opts->inline_cold_interp;
  if (max_sb > 64u) max_sb = 64u;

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

  /* Tier-0: the pre-decoded interpreter alone */
  if (opts->mode == ACO_EMIT_TIER0_INTERP) {
    aco_strbuf_t sb;
    sb_init(&sb, 4096);
    sb_printf(&sb, "#version 460\n");
    sb_printf(&sb, "#extension GL_GOOGLE_include_directive : require\n");
    sb_printf(&sb, "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n");
    sb_printf(&sb, "#extension GL_EXT_control_flow_attributes : require\n");
    sb_printf(&sb, "#define ACO_TIER0_ONLY 1\n");
    if (opts->force_pda_support) sb_printf(&sb, "#define ACO_HAS_PDA 1\n");
    if (opts->enable_cow_slabs) sb_printf(&sb, "#define ACO_HAS_COW 1\n");
    if (opts->trace_pcs) sb_printf(&sb, "#define ACO_PROFILE 1\n");
    if (opts->enable_pda_memo && !opts->force_pda_support) sb_printf(&sb, "#define ACO_PDA_MEMO 1\n#define ACO_SIGNER_MEMO 1\n");
    st.has_pda = has_pda;
    sb_printf(&sb, "#include \"aco_runtime.glsl\"\n\n");
    sb_printf(&sb, "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n");
    sb_printf(&sb, "    outFn = 0u; outLb = 0u; return false;\n}\n\n");
    sb_printf(&sb, "void main() {\n");
    sb_printf(&sb, "    if (laneId() >= cfg.laneCount) return;\n");
    sb_printf(&sb, "    if (!initLaneState((cfg.flagsAndProg & ACO_FLAG_RESUME) != 0u, ACO_STATUS_YIELD_COLD)) return;\n");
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
    if (opts->stage != 0u) {
      /* One of several shaders: the caller already chose the set */
    } else if (!opts->inline_cold_interp && raw_cnt > max_static) {
      /* Slim Tier-1 (`ACO_SLIM_HOT`, no in-shader cold bridge): select up to max_static
         profile-hot PCs via Best-First Connected Expansion from entry_pc (+ callx targets)
         so 100% of selected superblocks are reachable from entry_pc without a cold bridge! */
      memset(hot_pc, 0, N);
      uint32_t *fq   = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
      uint8_t  *in_f = (uint8_t *)calloc(N, 1);
      if (!fq || !in_f) {
        free(fq); free(in_f);
        free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
        return ACO_JIT_ERR_NOMEM;
      }
      uint32_t fn_len = 0, kept = 0;
      #define PUSH_HOT_FRONT(p) do { \
        uint32_t _p = (uint32_t)(p); \
        if (_p < N && !in_f[_p] && prog->hot_pc_bitmap[_p]) { in_f[_p] = 1; fq[fn_len++] = _p; } \
      } while (0)
      PUSH_HOT_FRONT(prog->entry_pc);
      if (fn_len == 0) { in_f[prog->entry_pc] = 1; fq[fn_len++] = prog->entry_pc; }
      while (fn_len > 0 && kept < max_static) {
        /* Pick highest-frequency frontier PC (tie-break: earliest enqueued) */
        uint32_t best_idx = 0, best_h = prog->pc_hit_counts ? prog->pc_hit_counts[fq[0]] : 1u;
        if (prog->pc_hit_counts) {
          uint32_t scan_lim = fn_len < 256u ? fn_len : 256u;
          for (uint32_t j = 1; j < scan_lim; j++) {
            uint32_t hj = prog->pc_hit_counts[fq[j]];
            if (hj > best_h) { best_h = hj; best_idx = j; }
          }
        }
        uint32_t pc = fq[best_idx];
        fq[best_idx] = fq[--fn_len];
        if (pc >= N || hot_pc[pc]) continue;
        aco_sbpf_slot_t s = text[pc];
        if (s.op == 0u) continue;
        hot_pc[pc] = 1;
        kept++;
        uint32_t step = (s.op == 0x18u) ? 2u : 1u;
        uint32_t next_pc = pc + step;
        uint8_t cls = s.op & 7u;
        if (s.op == 0x95u) {
          continue;
        } else if (s.op == 0x05u) {
          int64_t tgt = (int64_t)pc + 1 + s.off;
          if (tgt >= 0 && tgt < (int64_t)N) PUSH_HOT_FRONT(tgt);
        } else if (s.op == 0x85u) {
          if (!is_ext_syscall(s, ver)) {
            int64_t tgt = (int64_t)pc + 1 + s.imm;
            if (tgt >= 0 && tgt < (int64_t)N) PUSH_HOT_FRONT(tgt);
          } else {
            uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
            if (sid == ACO_SYS_ABORT || sid == ACO_SYS_PANIC) continue;
          }
          PUSH_HOT_FRONT(next_pc);
        } else if (s.op == 0x8du) {
          for (uint32_t k = 0; k < prog->callx_pair_count; k++) {
            if (prog->callx_pairs[2 * k] == pc) PUSH_HOT_FRONT(prog->callx_pairs[2 * k + 1]);
          }
          PUSH_HOT_FRONT(next_pc);
        } else if (cls == 5u || (cls == 6u && ver != 2u)) {
          int64_t tgt = (int64_t)pc + 1 + s.off;
          if (tgt >= 0 && tgt < (int64_t)N) PUSH_HOT_FRONT(tgt);
          PUSH_HOT_FRONT(next_pc);
        } else {
          PUSH_HOT_FRONT(next_pc);
        }
      }
      #undef PUSH_HOT_FRONT
      free(in_f);
      free(fq);
    } else if (prog->pc_hit_counts && raw_cnt > max_static && max_hits > 1u) {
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
    if (opts->stage == 0u && !hot_pc[prog->entry_pc] && raw_cnt <= max_static) hot_pc[prog->entry_pc] = 1;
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
    if (prog->leaders && prog->leaders[pc]) is_sb_start[pc] = 1;
    if (is_exact_mem(prog, s, pc) && next_pc < N && hot_pc[next_pc]) is_sb_start[next_pc] = 1;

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
  for (uint32_t i = 0; i < N; i++) if (hot_pc[i]) sb_cap++;
  aco_sb_t *sbs = (aco_sb_t *)calloc(sb_cap ? sb_cap : 1, sizeof(aco_sb_t));
  uint32_t *insn_pcs = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
  if (!sbs || !insn_pcs) {
    free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc);
    free(sbs); free(insn_pcs);
    return ACO_JIT_ERR_NOMEM;
  }

  /* A superblock of a stage runs on through a jump: a branch continues into the successor taken more
     often and leaves for the other by a side exit. That needs a successor nothing else leads to, so
     that it is in one superblock only and no longer a place to enter. Every change of block costs a
     search for the next one and, since blocks are far apart, instruction fetches; and accesses share
     address windows only within a superblock. */
  uint8_t *joins = (uint8_t *)calloc(N, 1); /* 1 reached by one jump only, 2 already in a superblock */
  uint32_t n_sb = 0, n_hot_insns = 0;
  if (joins && opts->stage != 0u) {
    uint8_t *preds = (uint8_t *)calloc(N, 1);
#define PRED(p) do { int64_t _p = (p); if (preds && _p >= 0 && _p < (int64_t)N && preds[_p] < 2u) preds[_p]++; } while (0)
    for (uint32_t pc = 0; pc < N; pc++) {
      aco_sbpf_slot_t s = text[pc];
      uint32_t step = s.op == 0x18u ? 2u : 1u, cls = s.op & 7u;
      if (hot_pc[pc]) {
        int branch = (cls == 5u || (cls == 6u && ver != 2u)) && s.op != 0x85u && s.op != 0x8du && s.op != 0x95u;
        if (branch) PRED((int64_t)pc + 1 + s.off);
        if (s.op != 0x05u && s.op != 0x95u) PRED((int64_t)pc + step);
      }
      if (s.op == 0x18u) pc++;
    }
#undef PRED
    for (uint32_t pc = 0; preds && pc < N; pc++) {
      joins[pc] = hot_pc[pc] && is_sb_start[pc] && preds[pc] == 1u && !is_resume[pc] && !is_fn_entry[pc] && !(prog->leaders && prog->leaders[pc]);
    }
    free(preds);
  }
  /* First what other code enters, then what no superblock ran on into; cutting one at max_sb can
     leave a start behind the scan, so until there is none */
  uint32_t pass = 0, before = 0;
  if (joins) do {
  before = n_sb;
  for (uint32_t pc = 0; pc < N; ) {
    if (!hot_pc[pc] || !is_sb_start[pc] || joins[pc] != (pass ? 1u : 0u)) {
      pc += (text[pc].op == 0x18u && pc + 1 < N) ? 2u : 1u;
      continue;
    }
    if (pass) joins[pc] = 2u;
    uint32_t id = n_sb++;
    sb_of_pc[pc] = (int32_t)id;
    sbs[id].start_pc     = pc;
    sbs[id].insn_first   = n_hot_insns;
    sbs[id].n_succ       = 0;
    sbs[id].call_cont_sb = -1;
    sbs[id].owner_fn     = -1;

    uint32_t cur = pc, joined = 1u;
    while (cur < N && hot_pc[cur]) {
      if (!joined && is_sb_start[cur]) break;
      if (n_hot_insns - sbs[id].insn_first == max_sb) { is_sb_start[cur] = 1; joins[cur] = joins[cur] == 2u ? 2u : 1u; break; }
      joined = 0;
      insn_pcs[n_hot_insns++] = cur;
      aco_sbpf_slot_t s = text[cur];
      uint32_t step = (s.op == 0x18u && cur + 1 < N) ? 2u : 1u;
      uint8_t cls = s.op & 7u;
      int term = (s.op == 0x95u || s.op == 0x05u || s.op == 0x8du || s.op == 0x85u);
      if ((cls == 5u || (cls == 6u && ver != 2u)) && s.op != 0x05u && s.op != 0x85u && s.op != 0x8du && s.op != 0x95u) {
        int64_t tgt = (int64_t)cur + 1 + s.off;
        if (tgt >= 0 && tgt < (int64_t)N && hot_pc[tgt]) term = 1;
      }
      uint32_t at = cur;
      cur += step;
      if (!term) continue;
      if (s.op == 0x95u || s.op == 0x85u || s.op == 0x8du || n_hot_insns - sbs[id].insn_first == max_sb) break;
      int64_t tgt = (int64_t)at + 1 + s.off;
      const uint32_t *hits = prog->pc_hit_counts;
      int64_t next = cur < N && s.op != 0x05u ? (int64_t)cur : -1, go = -1;
      if (tgt < 0 || tgt >= (int64_t)N) tgt = -1;
      if (next >= 0 && joins[next] == 1u) go = next;
      if (tgt >= 0 && tgt != next && joins[tgt] == 1u && (go < 0 || (hits && hits[tgt] > hits[next]))) go = tgt;
      int64_t other = go == tgt ? next : tgt;
      if (go < 0 || (other >= 0 && hot_pc[other] && hits && hits[other] > hits[go])) break;
      joins[go] = 2u;
      cur = (uint32_t)go;
      joined = 1u;
    }
    sbs[id].insn_count = n_hot_insns - sbs[id].insn_first;
    pc += (text[pc].op == 0x18u && pc + 1 < N) ? 2u : 1u;
  }
  } while (pass++ == 0u || n_sb != before);
  if (!joins) {
    free(hot_pc); free(is_fn_entry); free(is_sb_start); free(is_resume); free(sb_of_pc); free(sbs); free(insn_pcs);
    return ACO_JIT_ERR_NOMEM;
  }
  free(joins);

  int wide_multiply = 0;
  for (uint32_t i = 0; i < n_hot_insns && opts->stage != 0u && !r10_mut; i++) wide_multiply |= calls_multi3(prog, insn_pcs[i]);

  /* Populate intraprocedural successors & post-call continuation edges */
  for (uint32_t i = 0; i < n_sb; i++) {
    for (uint32_t k = 0; k + 1u < sbs[i].insn_count; k++) { /* side exits */
      uint32_t at = insn_pcs[sbs[i].insn_first + k], then = insn_pcs[sbs[i].insn_first + k + 1u];
      aco_sbpf_slot_t s = text[at];
      uint32_t cls = s.op & 7u;
      if (!(cls == 5u || (cls == 6u && ver != 2u)) || s.op == 0x05u) continue;
      int64_t out_pc = then == at + 1u ? (int64_t)at + 1 + s.off : (int64_t)at + 1;
      if (out_pc >= 0 && out_pc < (int64_t)N && sb_of_pc[out_pc] >= 0 && sbs[i].n_succ < 62u) sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[out_pc];
    }
    uint32_t last_pc = insn_pcs[sbs[i].insn_first + sbs[i].insn_count - 1];
    aco_sbpf_slot_t s = text[last_pc];
    uint32_t step = (s.op == 0x18u) ? 2u : 1u;
    uint32_t next_pc = last_pc + step;
    uint8_t cls = s.op & 7u;

    if (is_exact_mem(prog, s, last_pc)) {
      if (next_pc < N && sb_of_pc[next_pc] >= 0) sbs[i].call_cont_sb = sb_of_pc[next_pc];
    } else if (s.op == 0x95u) {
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
        if (wide_multiply && calls_multi3(prog, last_pc)) sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[next_pc]; /* goes on without the call */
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
      int taken = tgt >= 0 && tgt < (int64_t)N && sb_of_pc[tgt] >= 0;
      if (next_pc < N && sb_of_pc[next_pc] >= 0 &&
          (!taken || sb_of_pc[tgt] != sb_of_pc[next_pc])) {
        sbs[i].succ[sbs[i].n_succ++] = sb_of_pc[next_pc];
        /* Both orders below put what is visited last right behind this block */
        if (taken && opts->stage != 0u && prog->pc_hit_counts && prog->pc_hit_counts[tgt] > prog->pc_hit_counts[next_pc]) {
          sbs[i].succ[sbs[i].n_succ - 1u] = sb_of_pc[tgt];
          sbs[i].succ[sbs[i].n_succ - 2u] = sb_of_pc[next_pc];
        }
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

  if (opts->stage != 0u) {
    for (uint32_t i = 0; i < n_sb; i++) is_resume[sbs[i].start_pc] = 1;
  }
  if (opts->out_entries) {
    for (uint32_t i = 0; i < n_sb; i++) {
      if (!slim_hot || is_resume[sbs[i].start_pc]) opts->out_entries[sbs[i].start_pc] = 1;
    }
  }

  st.hot_functions   = n_fn;
  st.hot_superblocks = n_sb;
  st.hot_insns       = n_hot_insns;

  /* Step 6: Emit GLSL 460 Shader */
  aco_strbuf_t out;
  sb_init(&out, (size_t)n_hot_insns * 64u + 12288u);

  int hot_has_pda   = opts->force_pda_support ? 1 : 0;
  int hot_derives   = 0;
  int hot_fast_mem  = 0; /* a stage's memory syscalls first try fastMem() at the one site in runHot */
  int need_div64    = 0;
  int need_eval_alu = (ver == 2u) ? 1 : 0;
  for (uint32_t i = 0; i < N; i++) {
    if (!hot_pc[i]) {
      if (text[i].op == 0x18u) i++;
      continue;
    }
    aco_sbpf_slot_t s = text[i];
    if (s.op == 0x18u) { i++; continue; }
    if (is_ext_syscall(s, ver)) {
      uint32_t sid = aco_jit_syscall_id((uint32_t)s.imm);
      if (sid == ACO_SYS_SHA256 || sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS ||
          sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) {
        hot_has_pda = 1;
      }
      if (sid == ACO_SYS_TRY_FIND_PROGRAM_ADDRESS || sid == ACO_SYS_CREATE_PROGRAM_ADDRESS) hot_derives = 1;
      if (sid == ACO_SYS_MEMCPY || sid == ACO_SYS_MEMSET || sid == ACO_SYS_MEMCMP) hot_fast_mem = 1;
      continue;
    }
    if (!r10_mut && opts->stage != 0u && leaf_mem(prog, i)) hot_fast_mem = 1;
    uint32_t cls = s.op & 7u, k = s.op >> 4;
    int rr = (s.op & 8u) != 0;
    if (cls == 7u && ver != 2u && (k == 3u || k == 9u)) {
      uint64_t imm64 = (uint64_t)(int64_t)s.imm;
      if (rr || (imm64 != 0ull && (imm64 & (imm64 - 1ull)) != 0ull)) need_div64 = 1;
    }
  }
  st.has_pda = hot_has_pda;

  uint32_t ro_hi = (ver == 3u) ? 0u : 1u;

  int entry_has_pred = 0;
  for (uint32_t i = 0; i < n_sb && !entry_has_pred; i++) {
    for (uint32_t k = 0; k < sbs[i].n_succ; k++) {
      if (sbs[i].succ[k] >= 0 && sbs[sbs[i].succ[k]].start_pc == prog->entry_pc) {
        entry_has_pred = 1;
        break;
      }
    }
  }

  sb_printf(&out, "#version 460\n");
  sb_printf(&out, "#extension GL_GOOGLE_include_directive : require\n");
  sb_printf(&out, "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n");
  sb_printf(&out, "#extension GL_EXT_control_flow_attributes : require\n");
  if (slim_hot) sb_printf(&out, "#define ACO_SLIM_HOT 1\n");
  if (opts->stage) sb_printf(&out, "#define ACO_COMPILED_STAGE 1\n#define ACO_STAGE %uu\n#define ACO_PROG_IDX %uu\n#define ACO_SBPF_VER %uu\n"
                                        "#define ACO_RO_WORD %uu\n#define ACO_RO_LEN %uu\n",
                              opts->stage, opts->prog_table_index, ver, opts->ro_word, prog->ro_len);
  if (opts->stage && opts->zones[0]) {
    sb_printf(&out, "#define ACO_ZONES uvec4(%uu, %uu, %uu, %uu)\n", opts->zones[0], opts->zones[1], opts->zones[2], opts->zones[3]);
  }
  /* v0 and v3 programs that never write r10: frame pointers are 4 KiB apart */
  if (opts->stage && !r10_mut) sb_printf(&out, "#define ACO_R10_BY_DEPTH 1\n");
  if (wide_multiply) sb_printf(&out, "#define ACO_WIDE_MULTIPLY 1\n");
  if (need_div64) sb_printf(&out, "#define ACO_NEED_DIV64 1\n");
  if (need_eval_alu) sb_printf(&out, "#define ACO_NEED_EVAL_ALU 1\n");
  int any_exact = 0;
  for (uint32_t pc = 0; pc < N && !any_exact; pc++) any_exact = hot_pc[pc] && is_exact_mem(prog, text[pc], pc);
  if (any_exact) sb_printf(&out, "#define ACO_NEED_MEMOP 1\n");
  if (opts->force_pda_support) sb_printf(&out, "#define ACO_HAS_PDA 1\n");
  if (opts->enable_cow_slabs) sb_printf(&out, "#define ACO_HAS_COW 1\n");
  if (opts->enable_pda_memo) sb_printf(&out, "#define ACO_SIGNER_MEMO 1\n");
  if (opts->enable_pda_memo && hot_derives && !opts->force_pda_support) sb_printf(&out, "#define ACO_PDA_MEMO 1\n");
  hot_fast_mem = hot_fast_mem && opts->stage != 0u;
  if (hot_fast_mem) sb_printf(&out, "#define ACO_FAST_MEM 1\n");
  sb_printf(&out, "#include \"aco_runtime.glsl\"\n\n");

  /* Emit 16-bucketed tryLookupHotPc (in ACO_SLIM_HOT, only entry & post-yield resume PCs are needed!) */
  sb_printf(&out, "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n");
  sb_printf(&out, "    switch (targetPc & 15u) {\n");
  for (uint32_t b = 0; b < 16u; b++) {
    int any_b = 0;
    for (uint32_t i = 0; i < n_sb; i++) {
      uint32_t spc = sbs[i].start_pc;
      if ((spc & 15u) == b && (!slim_hot || is_resume[spc])) { any_b = 1; break; }
    }
    if (!any_b) continue;
    sb_printf(&out, "    case %uu:\n        switch (targetPc) {\n", b);
    for (uint32_t i = 0; i < n_sb; i++) {
      uint32_t spc = sbs[i].start_pc;
      if ((spc & 15u) != b || (slim_hot && !is_resume[spc])) continue;
      sb_printf(&out, "            case %uu: if (availCu >= %u) { outFn = %uu; outLb = %uu; return true; } break;\n",
                spc, sbs[i].insn_count, (uint32_t)sbs[i].owner_fn, sbs[i].local_lb);
    }
    sb_printf(&out, "            default: break;\n        }\n        break;\n");
  }
  sb_printf(&out, "    default: break;\n    }\n");
  sb_printf(&out, "    outFn = 0u; outLb = 0u;\n");
  sb_printf(&out, "    return false;\n");
  sb_printf(&out, "}\n\n");

  /* Emit Tier-1 Mesa-ACO Hot Function & Superblock Executor with Single-Site Call/Return Frames */
  sb_printf(&out, "void runHot() {\n");
  sb_printf(&out, "    uint callAct = 0u, callElse = 0u, callRetPc = 0u, callRetHint = 0u, callColdPc = 0u, callSuffRem = 0u;\n");
  sb_printf(&out, "    [[dont_unroll]] for (;;) {\n");
  sb_printf(&out, "        if (mode != MODE_HOT || code != ACO_STATUS_OK) return;\n");
  sb_printf(&out, "        uint lb = next_lb;\n");
  {
    for (uint32_t f = 0; f < n_fn; f++) {
      fn_tree_open(&out, 0, n_fn, f);
      sb_printf(&out, "                do {\n");
      uint32_t n_scc = fns[f].n_sccs, *scc_lo = (uint32_t *)malloc(2u * (fns[f].n_sbs + 1u) * sizeof(uint32_t));
      if (!scc_lo) { out.oom = 1; break; }
      uint32_t *scc_hi = scc_lo + fns[f].n_sbs + 1u;
      for (uint32_t i = 0; i < n_scc; i++) { scc_lo[i] = fns[f].sccs[i].lb_lo; scc_hi[i] = fns[f].sccs[i].lb_hi; }
      nest_t *outer = nest_make(&out, scc_lo, scc_hi, n_scc);
      for (uint32_t sc = 0; sc < n_scc; sc++) {
        aco_scc_span_t span = fns[f].sccs[sc];
        uint32_t n_in = span.lb_hi - span.lb_lo + 1u;
        for (uint32_t i = 0; i < n_in; i++) scc_lo[i] = scc_hi[i] = span.lb_lo + i;
        nest_t *inner = n_in > 1u ? nest_make(&out, scc_lo, scc_hi, n_in) : NULL;
        nest_open(&out, outer, sc);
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
          nest_open(&out, inner, l - span.lb_lo);
          if (!single_loop) {
            if (in_loop) sb_printf(&out, "                    if (lb == %uu) {\n", l);
            else         sb_printf(&out, "            if (lb == %uu) {\n", l);
          }
          sb_printf(&out, "%sdo {\n", bi);

        /* Coalesced Superblock CU Debit (hands off to exact single-step MODE_COLD if cu < SB_COST) */
        sb_printf(&out, "%sif (cu < %u) { pc = %uu; mode = MODE_WIN_MISS; ",
                  bi, sb->insn_count, sb->start_pc);
        emit_exit_fn_stmt(&out, "", in_loop);
        sb_printf(&out, "%s}\n", bi);
        sb_printf(&out, "%scu -= %u;\n", bi, sb->insn_count);

        /* Pre-scan superblock for r10-frame aliases, immutable .rodata constant folding,
           known 0x400000000 input pointers, and same-base <= 1,024 B window coalescing! */
        enum {
          MPLAN_NONE         = 0,
          MPLAN_FAST_STACK   = 1,
          MPLAN_CONST_RODATA = 2,
          MPLAN_GROUP_HEAD   = 3, /* first access of a window: resolves it */
          MPLAN_GROUP_MEM    = 4, /* later access through an already resolved window */
          MPLAN_WINDOWED     = 5  /* pre-scan result: needs a window, not yet assigned to one */
        };
        enum { WIN_CAP_BYTES = 96, VID_CONST = 0xffff };
        struct {
          uint8_t  kind;       /* 0=base_vid, 1=r10_stack, 2=const64 */
          uint8_t  known_hi;   /* 0=any, 4=0x400000000 */
          uint16_t vid;
          int64_t  off;
          uint64_t cval;
        } rval[11];
        struct {
          uint8_t  mode;
          uint8_t  known_hi;
          uint8_t  grp_id;
          uint8_t  sz;
          uint8_t  is_load;
          uint8_t  phases;     /* profile: bit (address & 3) per address this access used */
          uint8_t  regions;    /* profile: bit per region they were in */
          uint16_t vid;
          uint32_t udisp;      /* for MPLAN_FAST_STACK or group relative byte delta */
          int64_t  tot_off;
          int64_t  bv_off;
          uint64_t ro_lit;
        } mp[64];
        struct {
          uint8_t  active;
          uint8_t  head_idx;
          uint8_t  has_store;
          uint8_t  known_hi;
          uint8_t  use_ro_helper;
          uint8_t  dyn_phase;  /* base's position inside a word is taken at run time */
          uint8_t  region;     /* the one region the profile saw, or 0 */
          uint32_t span_bytes;
          int64_t  anchor_off;
        } grps[64];
        memset(mp, 0, sizeof(mp));
        memset(grps, 0, sizeof(grps));

        int is_clean_entry = (sb->start_pc == prog->entry_pc && prog->entry_pc == 0u && !entry_has_pred);
        /* vid names an SSA value a register holds (plus rval.off); 1..11 are r0..r10 at superblock
           entry, VID_CONST is a compile-time address. */
        for (uint32_t r = 0; r < 10u; r++) {
          rval[r].kind     = 0;
          rval[r].known_hi = (is_clean_entry && r == 1u) ? 4u : 0u;
          rval[r].vid      = (uint16_t)(r + 1u);
          rval[r].off      = 0;
          rval[r].cval     = 0;
        }
        if (!r10_mut) {
          rval[10].kind = 1; rval[10].known_hi = 2; rval[10].vid = 11; rval[10].off = 0; rval[10].cval = 0;
        } else {
          rval[10].kind = 0; rval[10].known_hi = 0; rval[10].vid = 11; rval[10].off = 0; rval[10].cval = 0;
        }
        uint16_t next_vid = 12u;

        for (uint32_t idx = 0; idx < sb->insn_count; idx++) {
          uint32_t ipc = insn_pcs[sb->insn_first + idx];
          aco_sbpf_slot_t s = text[ipc];
          uint32_t op = s.op, cls = op & 7u, k = op >> 4;
          uint32_t d = s.regs & 15u, sr = (s.regs >> 4) & 15u;
          int rr = (op & 8u) != 0, v2 = (ver == 2u);

          if (op == 0x18u) {
            uint64_t lit = (uint64_t)(uint32_t)s.imm | ((uint64_t)(uint32_t)text[ipc + 1u].imm << 32);
            rval[d].kind = 2;
            rval[d].known_hi = ((lit >> 32) == 4ull) ? 4u : 0u;
            rval[d].cval = lit;
            rval[d].off = 0;
            continue;
          }
          int moved = v2 && (cls == 7u || (cls == 4u && rr)) && (k == 2u || k == 3u || k == 8u || k == 9u);
          if (moved || (cls >= 1u && cls <= 3u)) {
            int is_load = moved ? (cls == 4u) : (cls == 1u);
            uint32_t log_sz = moved ? ((k & 1u) + ((k & 8u) >> 2)) : ((0xc6u >> ((op >> 2) & 6u)) & 3u);
            uint32_t sz = 1u << log_sz;
            uint32_t base_reg = is_load ? sr : d;
            int disp = (int)s.off;
            uint32_t align_mask = (sz >= 4u) ? 3u : (sz == 2u ? 1u : 0u);
            if (is_exact_mem(prog, s, ipc)) continue; /* needs no window, and ends the superblock */

            mp[idx].sz         = (uint8_t)sz;
            mp[idx].is_load    = (uint8_t)is_load;
            mp[idx].phases     = prog->addr_phase_mask ? prog->addr_phase_mask[ipc] : 0u;
            mp[idx].regions    = prog->regions && opts->stage != 0u ? prog->regions[ipc] : 0u;

            if (!r10_mut && rval[base_reg].kind == 1) {
              int64_t tdisp = rval[base_reg].off + (int64_t)disp;
              if (tdisp >= -4096 && tdisp <= -(int64_t)sz && (((uint32_t)(-tdisp)) & align_mask) == 0u) {
                mp[idx].mode  = MPLAN_FAST_STACK;
                mp[idx].udisp = (uint32_t)(-tdisp);
                if (base_reg == 10u) st.fast_stack_ops++;
                else                 st.alias_stack_ops++;
              } else {
                mp[idx].mode    = MPLAN_WINDOWED;
                mp[idx].vid     = rval[base_reg].vid;
                mp[idx].bv_off  = rval[base_reg].off;
                mp[idx].tot_off = tdisp;
              }
            } else if (rval[base_reg].kind == 2) {
              uint64_t addr = rval[base_reg].cval + (uint64_t)(int64_t)disp;
              uint32_t hi = (uint32_t)(addr >> 32), lo = (uint32_t)addr;
              if (is_load && prog->ro_data && hi == ro_hi && sz <= prog->ro_len && lo <= prog->ro_len - sz) {
                uint64_t lit = 0;
                for (uint32_t b = 0; b < sz; b++) lit |= (uint64_t)prog->ro_data[lo + b] << (b * 8u);
                mp[idx].mode   = MPLAN_CONST_RODATA;
                mp[idx].ro_lit = lit;
                st.folded_rodata_loads++;
                rval[d].kind = 2; rval[d].known_hi = ((lit >> 32) == 4ull) ? 4u : 0u;
                rval[d].cval = lit; rval[d].off = 0;
                continue;
              }
              mp[idx].mode     = MPLAN_WINDOWED;
              mp[idx].vid      = VID_CONST;
              mp[idx].tot_off  = (int64_t)addr;
              mp[idx].known_hi = (hi == 4u) ? 4u : 0u;
            } else {
              mp[idx].mode     = MPLAN_WINDOWED;
              mp[idx].vid      = rval[base_reg].vid;
              mp[idx].bv_off   = rval[base_reg].off;
              mp[idx].tot_off  = rval[base_reg].off + (int64_t)disp;
              mp[idx].known_hi = (rval[base_reg].known_hi == 4u && mp[idx].tot_off >= 0 &&
                                  mp[idx].tot_off <= 0x3fffffffll) ? 4u : 0u;
            }
            if (is_load) {
              rval[d].kind = 0; rval[d].known_hi = 0; rval[d].vid = next_vid++; rval[d].off = 0;
            }
            continue;
          }
          if (!v2 && op == 0xb7u) {
            uint64_t lit = (uint64_t)(int64_t)s.imm;
            rval[d].kind = 2; rval[d].known_hi = 0; rval[d].cval = lit; rval[d].off = 0;
          } else if (!v2 && op == 0xbfu) {
            rval[d] = rval[sr];
          } else if (!v2 && (op == 0x07u || op == 0x17u)) {
            int64_t delta = (op == 0x07u) ? (int64_t)s.imm : -(int64_t)s.imm;
            if (rval[d].kind == 1 && rval[d].off + delta >= -65536 && rval[d].off + delta <= 65536) {
              rval[d].off += delta;
            } else if (rval[d].kind == 2) {
              rval[d].cval += (uint64_t)delta;
              rval[d].known_hi = ((rval[d].cval >> 32) == 4ull) ? 4u : 0u;
            } else if (rval[d].kind == 0 && rval[d].off + delta >= -1048576 && rval[d].off + delta <= 1048576) {
              rval[d].off += delta;
              if (rval[d].off < 0) rval[d].known_hi = 0;
            } else {
              rval[d].kind = 0; rval[d].known_hi = 0; rval[d].vid = next_vid++; rval[d].off = 0;
            }
          } else if ((cls == 4u || cls == 7u || (cls == 6u && v2)) && d <= 10u) {
            rval[d].kind = 0; rval[d].known_hi = 0; rval[d].vid = next_vid++; rval[d].off = 0;
          }
        }

        /* Assign every remaining access to a window. A window is the byte span, at most
           WIN_CAP_BYTES wide and starting word-aligned, that one base value's accesses cover in
           this superblock; its first access in program order resolves it and the rest reuse the
           result. The cap keeps a window inside one mapped segment in practice (an account header
           is 96 bytes): a window that does not fit one segment misses as a whole. */
        uint8_t n_grps = 0;
        for (uint32_t h = 0; h < sb->insn_count; h++) {
          if (mp[h].mode != MPLAN_WINDOWED) continue;
          uint8_t gid = n_grps++;
          uint8_t member[64];
          memset(member, 0, sizeof(member));
          member[h] = 1;
          int64_t lo = mp[h].tot_off & ~(int64_t)3, hi = mp[h].tot_off + (int64_t)mp[h].sz;
          for (int grew = 1; grew; ) {
            grew = 0;
            for (uint32_t j = h + 1u; j < sb->insn_count; j++) {
              if (member[j] || mp[j].mode != MPLAN_WINDOWED || mp[j].vid != mp[h].vid) continue;
              int64_t jl = mp[j].tot_off & ~(int64_t)3, je = mp[j].tot_off + (int64_t)mp[j].sz;
              int64_t nlo = jl < lo ? jl : lo, nhi = je > hi ? je : hi;
              if (nhi - nlo > WIN_CAP_BYTES) continue;
              member[j] = 1; lo = nlo; hi = nhi; grew = 1;
            }
          }
          /* A window normally starts on a word and requires its base value to be word-aligned,
             which gives every member a compile-time position inside its words. It instead starts
             at its lowest byte and takes the base's position at run time when that assumption
             cannot hold or buys nothing: every access is 1 or 2 bytes wide (byte scans index by a
             computed offset), or the profile saw a member at an address the assumption excludes
             (keys and integers inside packed account data). */
          uint32_t seen = 0;
          int has_st = 0, all_hi4 = 1, narrow = 1, off_phase = 0;
          int64_t min_off = mp[h].tot_off;
          for (uint32_t j = h; j < sb->insn_count; j++) {
            if (!member[j]) continue;
            if (mp[j].sz > 2u) narrow = 0;
            if (mp[j].phases & ~(1u << ((uint64_t)mp[j].tot_off & 3u))) off_phase = 1;
            if (mp[j].tot_off < min_off) min_off = mp[j].tot_off;
          }
          int dyn = narrow || off_phase;
          if (dyn) lo = min_off;
          for (uint32_t j = h; j < sb->insn_count; j++) {
            if (!member[j]) continue;
            if (!mp[j].is_load) has_st = 1;
            if (mp[j].known_hi != 4u) all_hi4 = 0;
            seen |= mp[j].regions;
            mp[j].grp_id = gid;
            mp[j].udisp  = (uint32_t)(mp[j].tot_off - lo);
            mp[j].mode   = (j == h) ? MPLAN_GROUP_HEAD : MPLAN_GROUP_MEM;
            if (j != h) st.coalesced_mem_ops++;
          }
          grps[gid].dyn_phase     = (uint8_t)dyn;
          grps[gid].active        = 1;
          for (uint32_t r = ACO_REGION_RODATA; r <= ACO_REGION_INPUT_SHARED; r++) if (seen == 1u << r) grps[gid].region = (uint8_t)r;
          if (has_st && (grps[gid].region == ACO_REGION_RODATA || grps[gid].region == ACO_REGION_INPUT_SHARED)) grps[gid].region = 0;
          if (grps[gid].region == ACO_REGION_INPUT_SHARED && !opts->enable_cow_slabs) grps[gid].region = 0;
          grps[gid].head_idx      = (uint8_t)h;
          grps[gid].has_store     = (uint8_t)has_st;
          grps[gid].known_hi      = all_hi4 ? 4u : 0u;
          grps[gid].use_ro_helper = (!has_st && !(all_hi4 && !opts->enable_cow_slabs)) ? 1u : 0u;
          grps[gid].span_bytes    = (uint32_t)(hi - lo);
          grps[gid].anchor_off    = lo;
        }

        for (uint8_t g = 0; g < n_grps; g++) {
          sb_printf(&out, "%suint _wb%u = 0u;\n", bi, (unsigned)g);
          if (grps[g].dyn_phase) sb_printf(&out, "%suint _ph%u = 0u;\n", bi, (unsigned)g);
        }

        /* Mark the stack chunks this superblock's r10-relative stores write */
        uint32_t st_far = 0, st_near = 4096, st_chunks = 0; /* bit c: a store hits [r10 - 4096 + 128 c, + 128) */
        for (uint32_t idx = 0; idx < sb->insn_count; idx++) {
          if (mp[idx].mode != MPLAN_FAST_STACK || mp[idx].is_load) continue;
          if (mp[idx].udisp > st_far) st_far = mp[idx].udisp;
          if (mp[idx].udisp - mp[idx].sz < st_near) st_near = mp[idx].udisp - mp[idx].sz;
          uint32_t at = 4096u - mp[idx].udisp;
          st_chunks |= (1u << (at >> 7)) | (1u << ((at + mp[idx].sz - 1u) >> 7));
        }
        if (st_far) {
          sb_printf(&out, "%smarkFrame(0x%xu, %uu, %uu);\n", bi, st_chunks, st_far, st_near + 1u);
        }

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
            sb_printf(&out, "%scallAct = 3u; ", bi);
            emit_exit_fn_stmt(&out, "", in_loop);
            continue;
          }

          if (is_exact_mem(prog, s, ipc)) {
            /* The next slot begins a superblock: leave this one to do the access at the one exact
               site after the function switch, and go on there */
            terminated_explicitly = 1;
            int load = cls == 1u;
            sb_printf(&out, "%scu += %u; memAddr = r%u + 0x%016" PRIx64 "ul; memSize = %uu; memReg = %uu; ", bi, suff_rem,
                      load ? sr : d, (uint64_t)(int64_t)s.off, 1u << ((0xc6u >> ((op >> 2) & 6u)) & 3u), load ? d : 16u);
            if (cls == 3u)      sb_printf(&out, "memVal = r%u; ", sr);
            else if (cls == 2u) sb_printf(&out, "memVal = 0x%016" PRIx64 "ul; ", (uint64_t)(int64_t)s.imm);
            sb_printf(&out, "pc = %uu;\n", next_pc);
            if (next_pc < N && sb_of_pc[next_pc] >= 0) {
              int32_t csb = sb_of_pc[next_pc];
              sb_printf(&out, "%sfn_id = %uu; next_lb = %uu; pendingNextMode = MODE_HOT; mode = MODE_MEM;\n",
                        bi, (uint32_t)sbs[csb].owner_fn, sbs[csb].local_lb);
            } else {
              sb_printf(&out, "%spendingNextMode = MODE_COLD; mode = MODE_MEM;\n", bi);
            }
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
                int fast = hot_fast_mem && (sid == ACO_SYS_MEMCPY || sid == ACO_SYS_MEMSET || sid == ACO_SYS_MEMCMP);
                /* callAct 4: the one fastMem() site after the function switch runs it and goes on at
                   the continuation; when it declines, the syscall engine takes over as before */
                sb_printf(&out, "%sfn_id = %uu; next_lb = %uu; pendingNextMode = MODE_HOT; %s\n",
                          bi, (uint32_t)sbs[csb].owner_fn, sbs[csb].local_lb, fast ? "callAct = 4u;" : "mode = MODE_SYSCALL;");
              } else {
                sb_printf(&out, "%spendingNextMode = MODE_COLD; mode = MODE_SYSCALL;\n", bi);
              }
            }
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x85u) {
            /* CALL: hand the frame push to the one site after the function switch (pushCallFrame inlined per call site is twelve lane stores each) */
            terminated_explicitly = 1;
            int64_t tgt = (int64_t)ipc + 1 + s.imm;
            if (wide_multiply && calls_multi3(prog, ipc)) {
              int stack = prog->regions && prog->regions[tgt + 30] == 1u << ACO_REGION_STACK; /* where the product was seen to go */
              sb_printf(&out, "%sif (wideMultiply(%s(r1, 16u, 3u, true))) { ", bi, stack ? "stackWindow" : "fastResolveRwWord");
              emit_edge_transition(&out, "", sbs, sb_of_pc, N, (int32_t)f, l, span.lb_lo, span.lb_hi, in_loop, (int64_t)next_pc);
              sb_printf(&out, "%sbreak; }\n", bi);
            }
            uint32_t ret_hint = 0xffffffffu;
            if (next_pc < N && sb_of_pc[next_pc] >= 0) {
              int32_t csb = sb_of_pc[next_pc];
              ret_hint = return_hint(opts->stage, (uint32_t)sbs[csb].owner_fn, sbs[csb].local_lb);
            }
            sb_printf(&out, "%scallRetPc = %uu; callRetHint = 0x%08xu; callSuffRem = %uu;\n",
                      bi, next_pc, ret_hint, suff_rem);
            /* callAct 5: a memory function, done at the fastMem() site; when that declines, callElse is the call */
            uint32_t leaf = hot_fast_mem && !r10_mut && ret_hint != 0xffffffffu ? leaf_mem(prog, ipc) : 0u;
            const char *act = leaf ? "callElse" : "callAct";
            if (leaf) sb_printf(&out, "%spendingSysId = %uu; callAct = 5u;\n", bi, leaf);
            if (tgt >= 0 && tgt < (int64_t)N && sb_of_pc[tgt] >= 0) {
              int32_t tsb = sb_of_pc[tgt];
              sb_printf(&out, "%sfn_id = %uu; next_lb = %uu; %s = 1u; ",
                        bi, (uint32_t)sbs[tsb].owner_fn, sbs[tsb].local_lb, act);
            } else {
              sb_printf(&out, "%scallColdPc = %uu; %s = 2u; ",
                        bi, (uint32_t)(tgt < 0 ? N : tgt), act);
            }
            emit_exit_fn_stmt(&out, "", in_loop);
            continue;
          }

          if (op == 0x8du) {
            /* Single-site CALLX dispatch */
            terminated_explicitly = 1;
            uint32_t reg_idx = v2 ? sr : (ver == 3u ? d : ((uint32_t)s.imm & 15u));
            uint64_t base_va = (ver == 3u ? (uint64_t)0 : (uint64_t)0x100000000u) + (uint64_t)prog->text_vaddr;
            uint32_t ret_hint = 0xffffffffu;
            if (next_pc < N && sb_of_pc[next_pc] >= 0) {
              int32_t csb = sb_of_pc[next_pc];
              ret_hint = return_hint(opts->stage, (uint32_t)sbs[csb].owner_fn, sbs[csb].local_lb);
            }
            sb_printf(&out, "%s{\n", bi);
            sb_printf(&out, "%s    uint64_t rel = r%u - 0x%016" PRIx64 "ul;\n", bi, reg_idx, base_va);
            /* Depth is checked before the target; the slot index truncates */
            sb_printf(&out, "%s    if (depth >= 63u) {\n", bi);
            sb_printf(&out, "%s        code = ACO_STATUS_CALL_DEPTH; cu += %u; mode = MODE_DONE;\n", bi, suff_rem);
            sb_printf(&out, "%s    } else if ((rel >> 3) >= %uul) {\n", bi, N);
            sb_printf(&out, "%s        code = ACO_STATUS_INVALID_INSN; cu += %u; mode = MODE_DONE;\n", bi, suff_rem);
            sb_printf(&out, "%s    } else {\n", bi);
            sb_printf(&out, "%s        uint ctgt = uint(rel >> 3);\n", bi);
            sb_printf(&out, "%s        callRetPc = %uu; callRetHint = 0x%08xu; callSuffRem = %uu;\n",
                      bi, next_pc, ret_hint, suff_rem);
            int emitted_any = 0;
            for (uint32_t cp = 0; cp < prog->callx_pair_count; cp++) {
              if (prog->callx_pairs[2 * cp] != ipc) continue;
              uint32_t tp = prog->callx_pairs[2 * cp + 1];
              if (tp < N && sb_of_pc[tp] >= 0) {
                int32_t tsb = sb_of_pc[tp];
                sb_printf(&out, "%s        %sif (ctgt == %uu) { fn_id = %uu; next_lb = %uu; callAct = 1u; }\n",
                          bi, emitted_any ? "else " : "", tp,
                          (uint32_t)sbs[tsb].owner_fn, sbs[tsb].local_lb);
                emitted_any = 1;
              }
            }
            if (emitted_any) {
              sb_printf(&out, "%s        else { callColdPc = ctgt; callAct = 2u; }\n", bi);
            } else {
              sb_printf(&out, "%s        callColdPc = ctgt; callAct = 2u;\n", bi);
            }
            sb_printf(&out, "%s    }\n", bi);
            sb_printf(&out, "%s}\n", bi);
            emit_exit_fn_stmt(&out, bi, in_loop);
            continue;
          }

          if (op == 0x05u && !is_last) continue; /* the superblock goes on at the target */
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
              /* A side exit, to wherever the superblock does not go on */
              int falls = insn_pcs[sb->insn_first + idx + 1u] == next_pc;
              sb_printf(&out, "%sif (%s%s) { cu += %u; ", bi, falls ? "" : "!", cond, suff_rem);
              emit_edge_transition(&out, "", sbs, sb_of_pc, N, (int32_t)f, l,
                                   span.lb_lo, span.lb_hi, in_loop, falls ? tgt : (int64_t)next_pc);
              sb_printf(&out, "%sbreak; }\n", bi);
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

            char val_expr[48];
            if (!is_load) {
              if (from_reg) snprintf(val_expr, sizeof(val_expr), "r%u", sr);
              else          snprintf(val_expr, sizeof(val_expr), "0x%016" PRIx64 "ul", (uint64_t)(int64_t)s.imm);
            }

            if (mp[idx].mode == MPLAN_CONST_RODATA) {
              sb_printf(&out, "%sr%u = 0x%016" PRIx64 "ul;\n", bi, d, mp[idx].ro_lit);
            } else if (mp[idx].mode == MPLAN_FAST_STACK) {
              uint32_t udisp = mp[idx].udisp;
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
              uint8_t gid = mp[idx].grp_id;
              const int region = grps[gid].region;
              int use_ro = region == 0 ? (grps[gid].use_ro_helper ? FROM_ANY : FROM_LANE)
                         : region == ACO_REGION_RODATA ? FROM_PROGRAM : region == ACO_REGION_INPUT_SHARED ? FROM_SHARED : FROM_LANE;
              if (mp[idx].mode == MPLAN_GROUP_HEAD) {
                static const char *const k_known[] = {NULL, "rodataWindow", "stackWindow", "heapWindow", "fastResolveInputWord", "sharedWindow"};
                const char *fn = region ? k_known[region] : use_ro ? "fastResolveRoWord"
                                        : ((grps[gid].known_hi == 4u && !opts->enable_cow_slabs)
                                               ? "fastResolveInputWord" : "fastResolveRwWord");
                char base_expr[64];
                if (mp[idx].vid == VID_CONST) {
                  snprintf(base_expr, sizeof(base_expr), "0x%016" PRIx64 "ul", (uint64_t)grps[gid].anchor_off);
                } else {
                  snprintf(base_expr, sizeof(base_expr), "r%u + 0x%016" PRIx64 "ul", base_reg,
                           (uint64_t)(grps[gid].anchor_off - mp[idx].bv_off));
                }
                unsigned amask = grps[gid].dyn_phase ? 0u : 3u;
                if (use_ro != FROM_LANE) {
                  sb_printf(&out, "%s_wb%u = %s(%s, %uu, %uu);\n",
                            bi, (unsigned)gid, fn, base_expr, grps[gid].span_bytes, amask);
                } else {
                  sb_printf(&out, "%s_wb%u = %s(%s, %uu, %uu, %s);\n",
                            bi, (unsigned)gid, fn, base_expr, grps[gid].span_bytes, amask,
                            grps[gid].has_store ? "true" : "false");
                }
                if (grps[gid].dyn_phase) {
                  sb_printf(&out, "%s_ph%u = uint(%s) & 3u;\n", bi, (unsigned)gid, base_expr);
                }
                sb_printf(&out, "%sif (_wb%u == 0xffffffffu) { cu += %u; pc = %uu; mode = MODE_WIN_MISS; lb = EXIT_FN; break; }\n",
                          bi, (unsigned)gid, suff_rem + 1u, ipc);
              }
              if (grps[gid].dyn_phase) {
                emit_window_access_dyn(&out, bi, (unsigned)gid, use_ro, is_load, sz, mp[idx].udisp, d,
                                       is_load ? "" : val_expr);
              } else {
                emit_window_access(&out, bi, (unsigned)gid, use_ro, is_load, sz, mp[idx].udisp, d,
                                   is_load ? "" : val_expr);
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
        nest_close(&out, inner, l - span.lb_lo);
      }
      nest_free(inner, n_in);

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
      nest_close(&out, outer, sc);
    }
      nest_free(outer, n_scc);
      free(scc_lo);
      sb_printf(&out, "                } while (false);\n");
      fn_tree_close(&out, 0, n_fn, f);
    }
  }
  sb_printf(&out, "        if (callAct != 0u) {\n");
  sb_printf(&out, "            uint act = callAct; callAct = 0u;\n");
  if (hot_fast_mem) {
    sb_printf(&out, "            if (act >= 4u) {\n");
    sb_printf(&out, "                uint64_t was4 = r4; int64_t had = cu;\n");
    sb_printf(&out, "                bool ok = (act == 4u || leafEnter(pendingSysId)) && fastMem(pendingSysId);\n");
    sb_printf(&out, "                if (act == 4u) { if (!ok) { mode = MODE_SYSCALL; return; } continue; }\n");
    sb_printf(&out, "                if (ok) { leafLeave(pendingSysId); fn_id = (callRetHint >> 13) & 2047u; next_lb = callRetHint & 8191u; continue; }\n");
    sb_printf(&out, "                r4 = was4; cu = had; act = callElse;\n");
    sb_printf(&out, "            }\n");
  }
  sb_printf(&out, "            if (act == 3u) {\n");
  sb_printf(&out, "                if (depth == 0u) { mode = MODE_DONE; return; }\n");
  sb_printf(&out, "                uint hint = popCallFrame();\n");
  sb_printf(&out, "                if ((hint >> 24) == %uu) { fn_id = (hint >> 13) & 2047u; next_lb = hint & 8191u; }\n", opts->stage);
  sb_printf(&out, "                else { mode = MODE_COLD; return; }\n");
  sb_printf(&out, "            } else {\n");
  sb_printf(&out, "                if (!pushCallFrame(callRetPc, callRetHint)) { cu += int64_t(callSuffRem); mode = MODE_DONE; return; }\n");
  sb_printf(&out, "                if (act == 2u) { pc = callColdPc; mode = MODE_COLD; return; }\n");
  sb_printf(&out, "            }\n");
  sb_printf(&out, "        }\n");
  sb_printf(&out, "    }\n");
  sb_printf(&out, "}\n\n");

  /* main(): a slim Tier-1 parks cold edges for the chained Tier-0 dispatch; a hybrid one runs them in place */
  sb_printf(&out, "void main() {\n");
  sb_printf(&out, "    if (laneId() >= cfg.laneCount) return;\n");
  sb_printf(&out, "    if (!initLaneState((cfg.flagsAndProg & ACO_FLAG_RESUME) != 0u, ACO_STATUS_YIELD_COLD)) return;\n");
  sb_printf(&out, "    uint hFn, hLb;\n");
  sb_printf(&out, "    if (tryLookupHotPc(pc, cu, hFn, hLb)) {\n");
  sb_printf(&out, "        fn_id = hFn; next_lb = hLb; mode = MODE_HOT;\n");
  sb_printf(&out, "    } else {\n");
  /* A stage is only ever handed lanes parked at one of its entries, so a failed lookup means too
     little budget for the superblock: Tier-0's to finish */
  sb_printf(&out, "        mode = %s;\n", opts->stage ? "MODE_WIN_MISS" : "MODE_COLD");
  sb_printf(&out, "    }\n");
  sb_printf(&out, "    [[dont_unroll]] while (mode != MODE_DONE && code == ACO_STATUS_OK) {\n");
  sb_printf(&out, "        if (mode == MODE_HOT) runHot();\n");
  sb_printf(&out, "        else if (mode == MODE_SYSCALL) {\n");
  sb_printf(&out, "            int sr = execSyscall(pendingSysId, pendingSysHash, pc);\n");
  sb_printf(&out, "            mode = (sr == 0) ? pendingNextMode : MODE_DONE;\n");
  sb_printf(&out, "        }\n");
  if (any_exact) {
    sb_printf(&out, "        else if (mode == MODE_MEM) {\n");
    sb_printf(&out, "            uint64_t v = memoryOpCold(memAddr, memSize, memReg == 16u, memVal);\n");
    sb_printf(&out, "            if (code == ACO_STATUS_OK) switch (memReg) {\n");
    for (uint32_t r = 0; r < 10u; r++) sb_printf(&out, "            case %uu: r%u = v; break;\n", r, r);
    sb_printf(&out, "            default: break;\n            }\n");
    sb_printf(&out, "            mode = (code == ACO_STATUS_OK) ? pendingNextMode : MODE_DONE;\n");
    sb_printf(&out, "        }\n");
  }
  if (opts->stage != 0u) {
    /* A return to a frame another stage pushed can still land in this one */
    sb_printf(&out, "        else if (mode == MODE_COLD && tryLookupHotPc(pc, cu, hFn, hLb)) { fn_id = hFn; next_lb = hLb; mode = MODE_HOT; }\n");
  }
  if (opts->inline_cold_interp) {
    sb_printf(&out, "        else if (mode == MODE_COLD || mode == MODE_WIN_MISS) runColdLoop(true, mode == MODE_WIN_MISS);\n");
  } else {
    sb_printf(&out, "        else if (mode == MODE_COLD || mode == MODE_WIN_MISS) { coldOnly = (mode == MODE_WIN_MISS); yieldInfo = pc; code = ACO_STATUS_YIELD_COLD; mode = MODE_DONE; }\n");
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
  const char *tmp_dir = plat_temp_dir();
  char spv_path[512], cmd[3072];
  snprintf(spv_path, sizeof(spv_path), "%s/aco_jit_%d_%u.spv",  tmp_dir, (int)getpid(), id);

  const char *bin = (compiler_bin && *compiler_bin) ? compiler_bin : "glslangValidator";
  const char *inc = (include_dir && *include_dir) ? include_dir : ".";
  int is_glslc = (strstr(bin, "glslc") != NULL);

  /* The source goes in through a pipe: on Windows a file just written can still be held by a scanner */
  double t0 = aco_now_ms();
  if (is_glslc) {
    snprintf(cmd, sizeof(cmd),
             PLAT_SHELL_OPEN "\"%s\" --target-env=vulkan1.2 -O -fshader-stage=compute -I\"%s\" - -o \"%s\"" PLAT_SHELL_CLOSE,
             bin, inc, spv_path);
  } else {
    snprintf(cmd, sizeof(cmd),
             PLAT_SHELL_OPEN "\"%s\" --stdin -S comp -V --target-env vulkan1.2 -I\"%s\" -o \"%s\" >" PLAT_NULL_DEVICE PLAT_SHELL_CLOSE,
             bin, inc, spv_path);
  }
  FILE *f = plat_popen_write(cmd);
  if (!f) return ACO_JIT_ERR_COMPILER;
  int wrote = fwrite(glsl_source, 1, glsl_len, f) == glsl_len;
  int rc = plat_pclose(f);
  double elapsed = aco_now_ms() - t0;

  if (rc != 0 || !wrote) {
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

int aco_jit_emit_crypto_service_glsl(int flags, char **out_glsl, size_t *out_glsl_len) {
  if (!out_glsl || !out_glsl_len) return ACO_JIT_ERR_ARGS;
  aco_strbuf_t sb;
  sb_init(&sb, 2048);
  sb_printf(&sb, "#version 460\n");
  sb_printf(&sb, "#extension GL_GOOGLE_include_directive : require\n");
  sb_printf(&sb, "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n");
  sb_printf(&sb, "#extension GL_EXT_control_flow_attributes : require\n");
  sb_printf(&sb, "#define ACO_SLIM_HOT 1\n");
  sb_printf(&sb, "#define ACO_TIER0_ONLY 1\n");
  sb_printf(&sb, "#define ACO_HAS_PDA 1\n");
  if (flags & ACO_SERVICE_COW) sb_printf(&sb, "#define ACO_HAS_COW 1\n");
  if (flags & ACO_SERVICE_PDA_MEMO) sb_printf(&sb, "#define ACO_PDA_MEMO 1\n");
  sb_printf(&sb, "#include \"aco_runtime.glsl\"\n\n");
  sb_printf(&sb, "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n");
  sb_printf(&sb, "    outFn = 0u; outLb = 0u; return false;\n}\n\n");
  sb_printf(&sb, "void main() {\n");
  sb_printf(&sb, "    if (laneId() >= cfg.laneCount) return;\n");
  sb_printf(&sb, "    if (!initLaneState(true, ACO_STATUS_YIELD_CRYPTO)) return;\n");
  sb_printf(&sb, "    int sr = execSyscall(L_LD32(28u) & 255u, 0u, pc);\n");
  sb_printf(&sb, "    if (sr == 0 && code == ACO_STATUS_OK) code = ACO_STATUS_YIELD_COLD;\n");
  sb_printf(&sb, "    saveContinuation();\n");
  sb_printf(&sb, "}\n");
  if (sb.oom) { free(sb.buf); return ACO_JIT_ERR_NOMEM; }
  *out_glsl = sb.buf;
  *out_glsl_len = sb.len;
  return ACO_JIT_SUCCESS;
}

/* Emit `text` behind the shared preamble and `defines` */
static int emit_fixed_shader(const char *defines, const char *text, char **out_glsl, size_t *out_glsl_len) {
  if (!out_glsl || !out_glsl_len) return ACO_JIT_ERR_ARGS;
  aco_strbuf_t sb;
  sb_init(&sb, 4096);
  sb_printf(&sb, "#version 460\n"
                 "#extension GL_GOOGLE_include_directive : require\n"
                 "#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n"
                 "#extension GL_EXT_control_flow_attributes : require\n"
                 "%s#include \"aco_runtime.glsl\"\n\n%s", defines, text);
  if (sb.oom) { free(sb.buf); return ACO_JIT_ERR_NOMEM; }
  *out_glsl = sb.buf;
  *out_glsl_len = sb.len;
  return ACO_JIT_SUCCESS;
}

int aco_jit_emit_quote_io_glsl(char **out_glsl, size_t *out_glsl_len) {
  return emit_fixed_shader("#define ACO_QUOTE_IO 1\n",
    "void setLane(uint lid) {\n"
    "    laneBaseIdx = (lid & ~31u) * (ZONE_COW + cfg.cowLines * 17u) + (lid & 31u);\n"
    "}\n"
    "void main() {\n"
    "    uint lid = gl_GlobalInvocationID.x, per = (cfg.flagsAndProg >> 16) * 32u;\n"
    "    bool init = (cfg.flagsAndProg & ACO_FLAG_QUOTE_INIT) != 0u;\n"
    "    if (lid >= cfg.laneCount) {\n"
    "        // Idle: a callee lane, or padding of the last group. Its touch masks stay.\n"
    "        setLane(lid);\n"
    "        if (init) { L_ST32(1u, ACO_STATUS_RUNNING); L_ST32(HDR_PARENT, 0u); L_ST32(HDR_TRACE, 0u); }\n"
    "        return;\n"
    "    }\n"
    "    setLane(lid);\n"
    "    if (init) {\n"
    "        uint q = cfg.laneBase + lid * 8u;\n"
    "        uint tmpl = lane_w[q + 4u], pinfo = lane_w[q + 5u];\n"
    "        uvec4 ph0 = shared_arena[tmpl], ph1 = shared_arena[tmpl + 1u], ph2 = shared_arena[tmpl + 2u];\n"
    "        clearTouched();\n"
    "        copyFromShared(ZONE_PRIV, ph2.x, ph2.y);\n"
    "        uint off = pinfo & 0x00ffffffu, n = min((pinfo >> 24) & 127u, 16u);\n"
    "        [[dont_unroll]] for (uint b = 0u; b < n; b++) {\n"
    "            uint p = off + b, w = ZONE_PRIV + (p >> 2), sh = (p & 3u) * 8u;\n"
    "            uint v = (lane_w[q + (b >> 2)] >> ((b & 3u) * 8u)) & 255u;\n"
    "            L_ST32(w, (L_LD32(w) & ~(255u << sh)) | (v << sh));\n"
    "        }\n"
    "        uint prog = ph0.x & 65535u, c0 = lane_w[q + 6u], c1 = lane_w[q + 7u];\n"
    "        bool own = (c0 & c1) == 0xffffffffu;\n"
    "        uvec4 p0 = prog_arena[4u + 4u * prog];\n"
    "        L_ST32(0u, tmpl);\n"
    "        L_ST32(2u, own ? ph1.z : c0);\n"
    "        L_ST32(3u, own ? ph1.w : c1);\n"
    "        [[dont_unroll]] for (uint w = 4u; w < HDR; w++) L_ST32(w, 0u);\n"
    "        // a patch outside the instruction data may have changed an account's header\n"
    "        uint seen = (n != 0u && (pinfo >> 31) == 0u) ? 0xffffffffu : 0u;\n"
    "        L_ST32(HDR_ACCT_TOUCH, seen); L_ST32(HDR_ACCT_TOUCH_HI, seen);\n"
    "        L_ST32(HDR_NEXT, ph2.z);\n"
    "        L_ST32(7u, 4u);\n"
    "        L_ST32(8u, ph0.z); L_ST32(9u, 4u + ph0.w);\n"
    "        L_ST32(24u, (p0.w == 1u || p0.w == 2u) ? cfg.stackWords * 4u : 4096u); L_ST32(25u, 2u);\n"
    "        L_ST32(26u, p0.z);\n"
    "        L_ST32(27u, prog << 16);\n"
    "        L_ST32(31u, 1u);\n"
    "        L_ST32(1u, laneWord(ACO_STATUS_YIELD_COLD, prog_arena[p0.x + p0.z].x >> 16));\n"
    "    } else {\n"
    "        uint q = cfg.laneBase + cfg.laneCount * 8u + lid * 16u;\n"
    "        patVecOff = L_LD32(0u);\n"
    "        uint st = L_LD32(1u) & 255u, rl = L_LD32(29u) >> 16;\n"
    "        if (st == ACO_STATUS_OK && !verifyAccounts()) st = ACO_STATUS_NEEDS_CPU;\n"
    "        if (st == ACO_STATUS_OK && L_LD32(HDR_NEXT) != 0u && (L_LD32(4u) | L_LD32(5u)) == 0u) st = ACO_STATUS_WAIT_CHILD;\n"
    "        lane_w[q] = st; lane_w[q + 1u] = rl;\n"
    "        [[unroll]] for (uint k = 0u; k < 4u; k++) lane_w[q + 2u + k] = L_LD32(2u + k);\n"
    "        uvec4 probes = shared_arena[patVecOff + 4u];\n"
    "        [[unroll]] for (uint k = 0u; k < 4u; k++) {\n"
    "            uint p = probes[k], lo = 0u, hi = 0u;\n"
    "            if (p != 0xffffffffu) {\n"
    "                uint w = ZONE_PRIV + (p >> 2), sh = (p & 3u) * 8u;\n"
    "                uint a = L_LD32(w), b = L_LD32(w + 1u);\n"
    "                lo = a; hi = b;\n"
    "                if (sh != 0u) { lo = (a >> sh) | (b << (32u - sh)); hi = (b >> sh) | (L_LD32(w + 2u) << (32u - sh)); }\n"
    "            }\n"
    "            lane_w[q + 6u + 2u * k] = lo; lane_w[q + 7u + 2u * k] = hi;\n"
    "        }\n"
    "        uint ret = ZONE_FRAMES + cfg.frameWords - 256u;\n"
    "        bool has = rl != 0u && cfg.frameWords >= 264u;\n"
    "        uint r0w = has ? L_LD32(ret) : 0u, r1w = (has && rl > 4u) ? L_LD32(ret + 1u) : 0u;\n"
    "        if (rl < 4u) r0w &= (1u << (rl * 8u)) - 1u;\n"
    "        if (rl > 4u && rl < 8u) r1w &= (1u << ((rl - 4u) * 8u)) - 1u;\n"
    "        lane_w[q + 14u] = r0w; lane_w[q + 15u] = r1w;\n"
    "    }\n"
    "}\n", out_glsl, out_glsl_len);
}

int aco_jit_emit_scheduler_glsl(char **out_glsl, size_t *out_glsl_len) {
  return emit_fixed_shader("#define ACO_QUOTE_IO 1\n",
    "shared uint wanted[2];\n"
    "void main() {\n"
    "    uint li = gl_LocalInvocationID.x, lid = gl_GlobalInvocationID.x;\n"
    "    if (li < 2u) wanted[li] = 0u;\n"
    "    barrier();\n"
    "    uint stages = cfg.flagsAndProg >> 16, groups = (cfg.laneCount + 31u) >> 5, s = 0xffffffffu;\n"
    "    laneBaseIdx = (lid & ~31u) * (ZONE_COW + cfg.cowLines * 17u) + (lid & 31u);\n"
    "    uint st = L_LD32(1u) & 255u;\n"
    "    if (st == ACO_STATUS_YIELD_COLD) { s = (L_LD32(1u) >> 8) & 255u; }\n"
    "    else if (st == ACO_STATUS_YIELD_CRYPTO) s = stages - 2u;\n"
    "    else if (st == ACO_STATUS_YIELD_CPI) s = stages - 1u;\n"
    "    else if ((st <= ACO_STATUS_PROG_ERR || st == ACO_STATUS_NEEDS_CPU) && L_LD32(HDR_PARENT) != 0u) s = stages - 1u;\n"
    "    else if (st == ACO_STATUS_OK && L_LD32(HDR_NEXT) != 0u) s = stages - 1u;\n"
    "    if (lid < cfg.laneCount && s < 64u) atomicOr(wanted[s >> 5], 1u << (s & 31u));\n"
    "    barrier();\n"
    "    uint m = li < 2u ? wanted[li] : 0u;\n"
    "    [[dont_unroll]] while (m != 0u) {\n"
    "        uint t = li * 32u + uint(findLSB(m));\n"
    "        m &= m - 1u;\n"
    "        uint at = atomicAdd(lane_w[cfg.laneBase + 4u + 4u * t], 1u);\n"
    "        lane_w[lane_w[cfg.laneBase + 1u] + t * groups + at] = gl_WorkGroupID.x;\n"
    "        atomicAdd(lane_w[cfg.laneBase], 1u);\n"
    "    }\n"
    "    memoryBarrierBuffer();\n"
    "    barrier();\n"
    "    if (li != 0u || atomicAdd(lane_w[cfg.laneBase + 2u], 1u) != groups - 1u) return;\n"
    "    // The last group. A round lasts as long as its slowest stage, so a few groups that fell one stage\n"
    "    // behind all the others make every later round pay for two stages. When at least 15 of 16 groups\n"
    "    // wait for one stage and the rest for others, that one stage sits this round out, and usually they\n"
    "    // all meet there in the next. Once per split: word 7 says it was tried, until all are together.\n"
    "    memoryBarrierBuffer();\n"
    "    uint total = atomicAdd(lane_w[cfg.laneBase], 0u), most = 0u, at = 0u;\n"
    "    [[dont_unroll]] for (uint t = 0u; t < stages; t++) {\n"
    "        uint c = atomicAdd(lane_w[cfg.laneBase + 4u + 4u * t], 0u);\n"
    "        if (c > most) { most = c; at = t; }\n"
    "    }\n"
    "    if (most == total) return;\n"
    "    uint tried = lane_w[cfg.laneBase + 3u] != 0u ? lane_w[cfg.laneBase - (4u + 4u * stages) + 7u] : 0u;\n"
    "    if (tried == 0u && most * 16u >= total * 15u) lane_w[cfg.laneBase + 4u + 4u * at] = 0u;\n"
    "    lane_w[cfg.laneBase + 7u] = 1u;\n"
    "}\n", out_glsl, out_glsl_len);
}

int aco_jit_emit_cpi_service_glsl(int flags, char **out_glsl, size_t *out_glsl_len) {
  char defines[192];
  snprintf(defines, sizeof(defines), "#define ACO_SLIM_HOT 1\n#define ACO_TIER0_ONLY 1\n#define ACO_HAS_CPI 1\n%s%s",
           (flags & ACO_SERVICE_COW) ? "#define ACO_HAS_COW 1\n" : "", (flags & ACO_SERVICE_PDA_MEMO) ? "#define ACO_PDA_MEMO 1\n" : "");
  return emit_fixed_shader(defines,
    "bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb) {\n"
    "    outFn = 0u; outLb = 0u; return false;\n}\n"
    "#include \"aco_cpi.glsl\"\n", out_glsl, out_glsl_len);
}

/* =========================================================================
   Hot-set partitioning
   ========================================================================= */

int aco_jit_partition_spans(uint32_t                slot_count,
                            const aco_trace_span_t *spans,
                            uint32_t                n_spans,
                            uint32_t                max_insns,
                            uint32_t                max_parts,
                            uint8_t               **out_bitmaps,
                            uint8_t                *out_part,
                            uint64_t               *out_switches) {
  if (!slot_count || !spans || !max_insns || !max_parts || max_parts > 64u || !out_bitmaps || !out_part) {
    return ACO_JIT_ERR_ARGS;
  }
  uint64_t *in    = (uint64_t *)calloc(slot_count, sizeof(uint64_t)); /* bit p: slot is in set p */
  uint32_t *votes = (uint32_t *)calloc(slot_count, sizeof(uint32_t));
  if (!in || !votes) { free(in); free(votes); return ACO_JIT_ERR_NOMEM; }
  uint32_t size[64] = {0}, n = 0;
  uint64_t switches = 0;
  memset(out_part, 0, slot_count);

  /* Pass 0 grows the sets along the traces; pass 1 replays them to choose each slot's set and count
     how often a lane changes set. At a point no set holds, extend the last one used while it has
     room, then open a new one. A set that covers only a few steps from here does not count: joining
     it would cost a scheduler round for next to nothing. */
  enum { WORTH = 192 };
  for (int pass = 0; pass < 2; pass++) {
    for (uint32_t s = 0; s < n_spans; s++) {
      const uint32_t *w = spans[s].words;
      uint32_t t = 0, len = spans[s].len;
      while (t < len) {
        uint32_t pc = ACO_TRACE_PC(w[t]);
        if (pc >= slot_count) { free(in); free(votes); return ACO_JIT_ERR_ARGS; }
        /* the set in which execution runs furthest from here */
        uint64_t live = in[pc], last = 0;
        uint32_t e = t;
        while (e < len && ACO_TRACE_PC(w[e]) < slot_count && (live & in[ACO_TRACE_PC(w[e])])) {
          live &= in[ACO_TRACE_PC(w[e])];
          last = live;
          e++;
        }
        if (e == t) last = 0;
        if (pass == 0 && e < len && e - t < WORTH) {
          uint32_t p = 64;
          for (uint32_t q = 0; q < n; q++) {
            if (size[q] < max_insns && (p == 64u || ((last >> q) & 1u) || q + 1u == n)) p = q;
          }
          if (p == 64u && n < max_parts) { p = n++; size[p] = 0; }
          if (p != 64u) {
            while (t < len) {
              uint32_t q = ACO_TRACE_PC(w[t]);
              if (q >= slot_count) { free(in); free(votes); return ACO_JIT_ERR_ARGS; }
              if (!((in[q] >> p) & 1u)) {
                if (size[p] >= max_insns) break;
                in[q] |= 1ull << p;
                size[p]++;
              }
              t++;
            }
            continue;
          }
        }
        if (pass == 1) {
          switches++;
          if (last) {
            uint32_t p = 0;
            while (!((last >> p) & 1u)) p++;
            uint32_t gain = e - t;
            /* every slot of the run that has no better claim follows the run */
            for (uint32_t k = t; k < e; k++) {
              uint32_t q = ACO_TRACE_PC(w[k]);
              if (gain > votes[q]) { votes[q] = gain; out_part[q] = (uint8_t)(p + 1u); }
              gain--;
            }
          }
        }
        t = (e > t) ? e : t + 1u;
      }
    }
  }
  for (uint32_t p = 0; p < n; p++) {
    for (uint32_t i = 0; i < slot_count; i++) out_bitmaps[p][i] = (uint8_t)((in[i] >> p) & 1u);
  }
  if (out_switches) *out_switches = switches;
  free(in);
  free(votes);
  return (int)n;
}
