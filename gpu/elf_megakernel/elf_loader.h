// Linux little-endian, trusted verified Solana programs. A loader, not a
// verifier.
#include <elf.h>
#include <stdatomic.h>

typedef struct {
  uint32_t tag, displacement, imm, target;
} GpuInsn;
_Static_assert(sizeof(GpuInsn) == 16, "std430 uvec4");
typedef struct {
  uint32_t text, count, entry, version;
  uint32_t ro, bytes, text_addr, reserved;
  uint8_t key[32];
} Program;

static const char *const imports[] = {"",
                                      "sol_invoke_signed_c",
                                      "sol_memcpy_",
                                      "sol_memmove_",
                                      "sol_memset_",
                                      "sol_memcmp_",
                                      "sol_log_",
                                      "sol_log_64_",
                                      "sol_log_pubkey",
                                      "sol_log_compute_units_",
                                      "sol_sha256",
                                      "sol_try_find_program_address",
                                      "sol_get_clock_sysvar",
                                      "sol_get_rent_sysvar",
                                      "abort",
                                      "sol_panic_",
                                      "sol_get_stack_height",
                                      "sol_alloc_free_",
                                      "sol_create_program_address",
                                      "sol_log_data",
                                      "sol_set_return_data"};
static uint32_t hash_id(const void *ptr, size_t len) {
  const uint8_t *p = ptr;
  uint32_t h = 0;
  for (size_t i = 0; i < len; i += 4) {
    uint32_t k = 0;
    size_t n = len - i < 4 ? len - i : 4;
    memcpy(&k, p + i, n);
    k *= 0xcc9e2d51u;
    k = (k << 15 | k >> 17) * 0x1b873593u;
    h ^= k;
    if (n == 4)
      h = (h << 13 | h >> 19) * 5 + 0xe6546b64u;
  }
  h ^= len;
  h = (h ^ (h >> 16)) * 0x85ebca6bu;
  h = (h ^ (h >> 13)) * 0xc2b2ae35u;
  return h ^ (h >> 16);
}
static unsigned syscall_id(uint32_t h) {
  static uint32_t hashes[21];
  if (!hashes[1])
    for (int j = 1; j <= 20; j++)
      hashes[j] = hash_id(imports[j], strlen(imports[j]));
  for (int j = 1; j <= 20; j++)
    if (hashes[j] == h)
      return j;
  return 255; // trap only if reached
}

#define MAX_IMAGE (16u << 20)
typedef struct {
  uint8_t ro[MAX_IMAGE], leader[MAX_IMAGE / 8 + 1];
  GpuInsn ins[MAX_IMAGE / 8];
} Decode;
static void span(size_t offset, size_t len, size_t limit) {
  CHECK(offset <= limit && len <= limit - offset);
}
static const char *str_at(const uint8_t *elf, Elf64_Shdr s, size_t idx) {
  CHECK(idx < s.sh_size);
  const char *p = (const char *)elf + s.sh_offset + idx;
  CHECK(memchr(p, 0, s.sh_size - idx));
  return p;
}
static uint64_t guest_ptr(uint64_t x) {
  return x < 1ull << 32 ? x + (1ull << 32) : x;
}

// Legacy raw calls have relative immediates until Solana's PC-hash fixup.
// Resolve before hashing. Relocated references go straight through .dynsym.
static void relocate(const uint8_t *elf, Elf64_Shdr *sh, unsigned ns,
                     Elf64_Shdr rel, Program p, uint8_t *ro) {
  if (!rel.sh_size)
    return;
  CHECK(rel.sh_link < ns && rel.sh_size % 16 == 0);
  Elf64_Shdr sym = sh[rel.sh_link];
  CHECK(sym.sh_link < ns);
  for (unsigned j = 0; j < rel.sh_size; j += 16) {
    Elf64_Rel r;
    memcpy(&r, elf + rel.sh_offset + j, 16);
    unsigned type = ELF64_R_TYPE(r.r_info);
    if (!type)
      continue;
    span(r.r_offset, 8, p.bytes);
    unsigned off = r.r_offset;
    uint8_t *at = ro + off;
    Elf64_Sym s = {0};
    if (type == 1 || type == 10) {
      size_t pos = ELF64_R_SYM(r.r_info) * sizeof s;
      span(pos, sizeof s, sym.sh_size);
      memcpy(&s, elf + sym.sh_offset + pos, sizeof s);
    }
    int text = off >= p.text_addr && off < p.text_addr + p.count * 8;
    if (type == 10) {
      CHECK(text && *at == 0x85);
      Slot *call = (Slot *)at;
      if (s.st_shndx != SHN_UNDEF) {
        CHECK(s.st_value >= p.text_addr &&
              s.st_value < p.text_addr + p.count * 8);
        call->imm = (int64_t)(s.st_value - off) / 8 - 1;
        call->regs = 16;
      } else {
        const char *name = str_at(elf, sh[sym.sh_link], s.st_name);
        call->imm = hash_id(name, strlen(name));
        call->regs = 0xf0; // temporary external marker
      }
    } else if (type == 1 || (type == 8 && text)) {
      span(off, 16, p.bytes);
      Slot *q = (Slot *)at;
      uint64_t x = (uint32_t)q[0].imm;
      x = guest_ptr(type == 1 ? x + s.st_value
                              : x | ((uint64_t)(uint32_t)q[1].imm << 32));
      q[0].imm = x;
      q[1].imm = x >> 32;
    } else {
      CHECK(type == 8);
      uint64_t x = read_amount(at);
      if (!(uint32_t)x && (x >> 32) > 1)
        x >>= 32;
      write64(at, guest_ptr(x));
    }
  }
}

static Program decode(Decode *d, const uint8_t *elf, size_t size) {
  span(0, sizeof(Elf64_Ehdr), size);
  const Elf64_Ehdr *h = (const void *)elf;
  CHECK(!memcmp(h->e_ident, ELFMAG, 4) && h->e_ident[EI_CLASS] == ELFCLASS64 &&
        h->e_ident[EI_DATA] == ELFDATA2LSB && h->e_shentsize == 64 &&
        (h->e_flags == 3 || h->e_shstrndx < h->e_shnum) && h->e_flags <= 3);
  Program p = {.version = h->e_flags};
  Elf64_Shdr text = {0};
  if (p.version == 3) {
    // Static syscalls and a strict RO/text split. Section headers can
    // be stripped entirely. Only the executable segment is decoded.
    CHECK(h->e_phentsize == sizeof(Elf64_Phdr));
    span(h->e_phoff, h->e_phnum * sizeof(Elf64_Phdr), size);
    for (unsigned i = 0; i < h->e_phnum; i++) {
      Elf64_Phdr ph;
      memcpy(&ph, elf + h->e_phoff + i * sizeof ph, sizeof ph);
      if (ph.p_type != PT_LOAD)
        continue;
      span(ph.p_offset, ph.p_filesz, size);
      if (ph.p_flags & PF_X) {
        CHECK(ph.p_vaddr == (1ull << 32) && !text.sh_size);
        text.sh_size = ph.p_filesz;
        text.sh_addr = ph.p_vaddr;
        text.sh_offset = ph.p_offset;
      } else {
        CHECK(ph.p_vaddr == 0 && ph.p_filesz <= MAX_IMAGE && !p.bytes);
        p.bytes = ph.p_filesz;
        memcpy(d->ro, elf + ph.p_offset, p.bytes);
      }
    }
  } else {
    span(h->e_shoff, h->e_shnum * 64, size);
    Elf64_Shdr *sh = (void *)(elf + h->e_shoff), rel = {0},
               names = sh[h->e_shstrndx];
    span(names.sh_offset, names.sh_size, size);
    for (int i = 1; i < h->e_shnum; i++) {
      Elf64_Shdr s = sh[i];
      if (s.sh_type == SHT_NOBITS)
        continue;
      span(s.sh_offset, s.sh_size, size);
      const char *name = str_at(elf, names, s.sh_name);
      if (!strcmp(name, ".rel.dyn"))
        rel = s;
      if (!strcmp(name, ".text"))
        text = s;
      if (!(s.sh_flags & SHF_ALLOC))
        continue;
      span(s.sh_addr, s.sh_size, MAX_IMAGE);
      if (s.sh_addr + s.sh_size > p.bytes)
        p.bytes = s.sh_addr + s.sh_size;
    }
    span(text.sh_addr, text.sh_size, p.bytes);
    p.text_addr = text.sh_addr;
    p.count = text.sh_size / 8;
    memset(d->ro, 0, p.bytes);
    for (int i = 1; i < h->e_shnum; i++) {
      Elf64_Shdr s = sh[i];
      if (s.sh_type != SHT_NOBITS && (s.sh_flags & SHF_ALLOC) &&
          s.sh_addr < p.bytes)
        memcpy(d->ro + s.sh_addr, elf + s.sh_offset, s.sh_size);
    }
    relocate(elf, sh, h->e_shnum, rel, p, d->ro);
  }
  CHECK(text.sh_size && text.sh_size <= MAX_IMAGE && !(text.sh_size % 8) &&
        h->e_entry >= text.sh_addr &&
        h->e_entry - text.sh_addr < text.sh_size &&
        !((h->e_entry - text.sh_addr) % 8));
  p.text_addr = text.sh_addr;
  p.count = text.sh_size / 8;
  p.entry = (h->e_entry - text.sh_addr) / 8;
  const Slot *raw = (const void *)(p.version == 3 ? elf + text.sh_offset
                                                  : d->ro + p.text_addr);
  memset(d->leader, 0, p.count + 1);
  d->leader[0] = d->leader[p.entry] = 1;
  for (uint32_t i = 0; i < p.count; i++) {
    Slot s = raw[i];
    unsigned op = s.op, cls = op & 7;
    GpuInsn x = {op | (s.regs << 8), (uint16_t)s.off, s.imm, 0};
    if (op == 0x18) {
      CHECK(i + 1 < p.count && !raw[i + 1].op);
      x.target = raw[i + 1].imm;
    } else if (cls == 5 || (cls == 6 && p.version == 3)) {
      d->leader[i + 1] = 1;
      if (op == 0x85 && (p.version == 3 ? s.regs < 16 : s.regs == 0xf0)) {
        x.target = syscall_id(s.imm);
        x.tag = 0x185; // dst=1 denotes syscall
      } else if (op != 0x95 && op != 0x8d) {
        x.target = i + 1 + (op == 0x85 ? s.imm : s.off);
        CHECK(x.target < p.count && raw[x.target].op);
        d->leader[x.target] = 1;
        if (op == 0x85)
          x.tag = 0x85;
      }
    }
    d->ins[i] = x;
  }
  // High half of tag = cost on leader, high half of displacement =
  // unexecuted suffix for precise faults. CALLX may enter mid-block.
  unsigned cost = 0;
  for (unsigned i = p.count; i--;) {
    GpuInsn *x = d->ins + i;
    if (!(x->tag & 255))
      continue;
    x->displacement |= cost << 16;
    if (++cost == 65535 || d->leader[i]) {
      x->tag |= cost << 16;
      cost = 0;
    }
  }
  return p;
}

static unsigned upload_program(Buffer cache, unsigned id, unsigned offset,
                               Decode *tmp, const uint8_t *elf, size_t size,
                               const uint8_t *key) {
  Program p = decode(tmp, elf, size);
  p.text = offset / 16;
  p.ro = p.text + p.count;
  if (key)
    memcpy(p.key, key, 32);
  unsigned end = (p.ro * 16 + p.bytes + 15) & ~15u;
  CHECK(id < 16 && offset >= 16 * sizeof p && end <= cache.size);
  memcpy(cache.map + 4 * p.text, tmp->ins, 16 * p.count);
  memcpy(cache.map + 4 * p.ro, tmp->ro, p.bytes);
  memcpy(cache.map + id * 16, &p, sizeof p);
  atomic_thread_fence(memory_order_seq_cst);
  return end;
}
