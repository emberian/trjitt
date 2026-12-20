// Independent single-threaded v3 scalar reference for the benchmark opcodes.
// Trjitt.Sbpf.runFuel checks the fixtures separately (Oracle.lean).
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { ACCOUNT = 128, WORDS = 37, PATTERNS = 512 };
typedef struct {
  uint8_t account[ACCOUNT];
  int64_t cu;
  uint64_t r0;
  uint32_t code;
} Record;
typedef struct {
  uint8_t op, regs;
  int16_t off;
  int32_t imm;
} Slot;
typedef struct {
  uint32_t slots, entry, version, stackWords;
} Config;
_Static_assert(sizeof(Slot) == 8 && offsetof(Record, code) == 144,
               "record ABI");

static void write64(void *p, uint64_t x) { memcpy(p, &x, 8); }

static Record sample(const char *name, unsigned lane) {
  unsigned id = lane % PATTERNS, n = (id >> 3) % 14;
  Record x = {.cu = 1000, .code = 255};
  uint8_t *a = x.account;
  if (!strcmp(name, "market")) {
    write64(a, n);
    // Compact duplicate account records, an occasional long record
    // (beyond the slice), then the instruction length and tag.
    write64(a + 8 * n + 8, (id / 2) % 2);
    if (n && (id & 7) == 4)
      a[8] = 255;
  } else if (!strcmp(name, "helper")) {
    a[0] = (id % 4 == 2 ? 255 : 0);
    a[8] = (id % 4 == 1 ? 0 : 255);
    write64(a + 112, 0xd000000000ul + id);
  } else if (!strcmp(name, "fee")) {
    write64(a, 0x100000001ull * id + 1);
    write64(a + 8, (id >> 2) % 32);
  } else
    abort();
  if ((id & 7) == 0)
    x.cu = (id >> 3);
  if ((id & 7) == 3)
    x.cu = 0;
  if ((id & 7) == 5)
    x.cu = 0x200000001ll;
  if ((id & 7) == 7)
    x.cu = -1;
  return x;
}

static void scalar(const Slot *prog, Config cfg, Record *rec) {
  const uint64_t account = 4ull << 32, stackBase = 2ull << 32;
  uint64_t r[11] = {
      [1] = account, [2] = account + 112, [10] = stackBase + 4096};
  uint8_t stack[4096];
  struct {
    uint32_t pc;
    uint64_t saved[5];
  } frames[63];
  unsigned pc = cfg.entry, depth = 0, status = 0;
  int64_t cu = rec->cu;
  while (1) {
    if (cu <= 0) {
      status = 1;
      break;
    }
    --cu;
    if (pc >= cfg.slots) {
      status = 6;
      break;
    }
    Slot ins = prog[pc++];
    int d = ins.regs & 15, s = ins.regs >> 4;
    uint64_t imm = (int64_t)ins.imm;
    switch (ins.op) {
    case 0x95:
      if (!depth)
        goto done;
      pc = frames[--depth].pc;
      memcpy(r + 6, frames[depth].saved, 40);
      break;
    case 0x85:
      if (!s) {
        status = 7;
        goto done;
      }
      if (depth == 63) {
        status = 4;
        goto done;
      }
      frames[depth].pc = pc;
      memcpy(frames[depth++].saved, r + 6, 40);
      r[10] += 4096;
      pc += ins.imm;
      break;
    case 0x18:
      r[d] = (uint32_t)imm | ((uint64_t)(uint32_t)prog[pc++].imm << 32);
      break;
    case 0x05:
      pc += ins.off;
      break;
    case 0x15:
      if (r[d] == imm)
        pc += ins.off;
      break;
    case 0x16:
      if ((uint32_t)r[d] == (uint32_t)imm)
        pc += ins.off;
      break;
    case 0x35:
      if (r[d] >= imm)
        pc += ins.off;
      break;
    case 0x07:
      r[d] += imm;
      break;
    case 0x0f:
      r[d] += r[s];
      break;
    case 0x14:
      r[d] = (int32_t)(r[d] - imm);
      break;
    case 0x17:
      r[d] -= imm;
      break;
    case 0x57:
      r[d] &= imm;
      break;
    case 0xa7:
      r[d] ^= imm;
      break;
    case 0xb7:
      r[d] = imm;
      break;
    case 0xbf:
      r[d] = r[s];
      break;
    case 0x71:
    case 0x79:
    case 0x61:
    case 0x7b: {
      int store = ins.op == 0x7b;
      uint64_t addr = r[store ? d : s] + ins.off;
      unsigned bytes = ins.op == 0x71 ? 1 : (ins.op == 0x61 ? 4 : 8);
      uint8_t *p;
      if (addr - account <= ACCOUNT - bytes)
        p = rec->account + (addr - account);
      else if (addr - stackBase <= sizeof stack - bytes)
        p = stack + (addr - stackBase);
      else {
        status = 3;
        goto done;
      }
      // All reachable stack loads in the pinned programs follow a store.
      if (store)
        write64(p, r[s]);
      else {
        r[d] = 0;
        memcpy(r + d, p, bytes);
      }
      break;
    }
    default:
      fprintf(stderr, "missing reference at slot %u\n", pc - 1);
      abort();
    }
  }
done:
  rec->cu = cu;
  rec->r0 = r[0];
  rec->code = status;
}
