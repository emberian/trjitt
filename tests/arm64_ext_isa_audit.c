/* AArch64 Linux, little endian. Run with tests/arm64_ext_isa_audit.sh.
 * A signal frame installs all registers at once. Every landing address is a
 * BRK, so no scratch register, LR or stack slot is reserved by the probe.
 * A branch to zero is observed at the instruction fetch fault. The signal
 * handler resumes at an MRS probe to cross-check the saved NZCV before
 * restoring the C caller. No instruction semantics are calculated here.
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <signal.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

typedef uint64_t u64;
typedef uint32_t u32;
enum op { UDIV, SDIV, MSUB, UMULH, SMULH, CSINC, LDRH, STRH, LDUR, STUR,
          CMP, TBZ, TBNZ, BLR, BR, COUNT };
static const char *const names[] = {
    "UDIV","SDIV","MSUB","UMULH","SMULH","CSINC","LDRH","STRH","LDUR","STUR",
    "CMP","TBZ","TBNZ","BLR","BR"
};
enum { WINDOW = 64, CODE = 65536, MID = CODE / 8 };
#define NZCV UINT64_C(0xf0000000)

struct state { u64 x[32], pc, nzcv; unsigned char mem[WINDOW]; };
struct record { u64 op, word, base; struct state in, out; };
_Static_assert(sizeof(struct record) == 696, "Lean input format");
static struct record rec;
static struct state caller;
static unsigned char sigstack_mem[65536], data[32768] __attribute__((aligned(16)));
static unsigned char *const window = data + 16384;
static volatile sig_atomic_t phase;
static u32 *page;
static unsigned counts[COUNT], total;

extern void read_flags(void);
__asm__(".text\n.balign 4\nread_flags:\nmrs x0,nzcv\nbrk #2\n");

static void save(struct state *s, const mcontext_t *m) {
    for (int i = 0; i < 31; i++) s->x[i] = m->regs[i];
    s->x[31] = m->sp;
    s->pc = m->pc;
    s->nzcv = m->pstate & NZCV;
}

static void restore(mcontext_t *m, const struct state *s) {
    for (int i = 0; i < 31; i++) m->regs[i] = s->x[i];
    m->sp = s->x[31];
    m->pc = s->pc;
    m->pstate = (m->pstate & ~NZCV) | s->nzcv;
}

static void trap(int sig, siginfo_t *info, void *ctx) {
    mcontext_t *m = &((ucontext_t *)ctx)->uc_mcontext;
    if (phase == 1 && sig == SIGTRAP) {
        save(&caller, m);
        caller.pc += 4;
        restore(m, &rec.in);
        phase = 2;
    } else if (phase == 2) {
        /* The only expected illegal instructions are the noncanonical
           high multiplies. Record the actual fault, never skip the state. */
        if (sig == SIGILL && (rec.op == UMULH || rec.op == SMULH))
            rec.op |= 128;
        else if (sig != SIGTRAP &&
            !(sig == SIGSEGV && m->pc == 0 && info->si_addr == NULL &&
              (rec.op == BLR || rec.op == BR))) _exit(102);
        save(&rec.out, m);
        m->pc = (uintptr_t)read_flags;
        phase = 3;
    } else if (phase == 3 && sig == SIGTRAP && m->pc == (uintptr_t)read_flags + 4) {
        if ((m->regs[0] & NZCV) != rec.out.nzcv) _exit(103);
        restore(m, &caller);
        phase = 0;
    } else _exit(104);
}

static const u64 edge[] = {
    0, 1, UINT64_MAX, UINT64_C(1)<<63, INT64_MAX, UINT32_MAX, UINT64_C(1)<<31,
    INT32_MAX, UINT64_C(1)<<32, UINT64_C(0xffffffff80000000), 3, -7ULL
};
#define N (sizeof edge / sizeof *edge)
static void prepare(enum op op, u32 word) {
    rec.op = op;
    rec.word = word;
    rec.base = (uintptr_t)window;
    for (unsigned i = 0; i < 31; i++)
        rec.in.x[i] = UINT64_C(0xa357da8bd4612135) * (i + 1) + total;
    rec.in.x[31] = (uintptr_t)(window + 32);
    rec.in.pc = (uintptr_t)(page + MID);
    rec.in.nzcv = (u64)(total % 16) << 28;
    for (unsigned i = 0; i < WINDOW; i++)
        rec.in.mem[i] = window[i] = (unsigned char)(131 * i + total);
}

static void execute(void) {
    if (page[MID] != rec.word) {
        if (mprotect(page, CODE, PROT_READ | PROT_WRITE)) exit(10);
        page[MID] = (u32)rec.word;
        __builtin___clear_cache((char *)&page[MID], (char *)&page[MID+1]);
        if (mprotect(page, CODE, PROT_READ | PROT_EXEC)) exit(11);
    }
    phase = 1;
    __asm__ volatile("brk #1" ::: "memory", "cc");
    if (phase != 0) exit(12);
    for (unsigned i = 0; i < WINDOW; i++) rec.out.mem[i] = window[i];
    if (fwrite(&rec, sizeof rec, 1, stdout) != 1) exit(13);
    total++;
    counts[rec.op & 127]++;
}

static void arithmetic(void) {
    const u32 bits[] = { 0x1ac00800, 0x1ac00c00, 0x1b008000, 0x9bc00000,
                         0x9b400000, 0x1a800400, [CMP] = 0xeb20401f };
    const unsigned aliases[][4] = {
        {0,1,2,3}, {30,31,2,31}, {1,1,31,3}, {2,1,2,31}, {31,1,2,3},
        {3,31,31,3}, {30,30,30,30}, {0,30,31,31}
    };
    for (enum op op = UDIV; op <= CMP; op++) {
        if (op > CSINC && op != CMP) continue;
        for (unsigned sf = (bits[op] >> 31); sf < 2; sf++) {
            u32 code = bits[op] | (sf << 31);
            for (unsigned a = 0; a < sizeof aliases / sizeof *aliases + 32; a++) {
                unsigned sweep = a >= sizeof aliases / sizeof *aliases;
                unsigned r = a - sizeof aliases / sizeof *aliases;
                unsigned d = sweep ? r : aliases[a][0];
                unsigned n = sweep ? (r+1)%32 : aliases[a][1];
                unsigned m = sweep ? (r+2)%32 : aliases[a][2];
                unsigned b = sweep ? (r+3)%32 : aliases[a][3];
                u32 word = code | (m << 16) | (n << 5) | d;
                if (op == MSUB) word |= b << 10;
                if (op == SMULH || op == UMULH) {
                    if (sweep && b != 31) {
                        prepare(op, word | (b << 10));
                        execute();
                    }
                    word |= 31 << 10;
                }
                for (unsigned i = 0; i < (sweep ? 1 : N); i++)
                for (unsigned j = 0; j < (sweep ? 1 : N); j++)
                for (unsigned k = 0; k < (op == MSUB && !a ? N : 1); k++) {
                    prepare(op, word);
                    if (!sweep) {
                        if (n != 31 || op == CMP) rec.in.x[n] = edge[i];
                        if (m != 31) rec.in.x[m] = edge[j];
                        if (op == MSUB && b != 31) rec.in.x[b] = edge[a ? (i+j)%N : k];
                    }
                    execute();
                }
            }
            if (op == CSINC)
                for (unsigned c = 0; c < 16; c++)
                for (unsigned f = 0; f < 16; f++) {
                    prepare(op, code | (2 << 16) | (c << 12) | (1 << 5));
                    rec.in.nzcv = (u64)f << 28;
                    rec.in.x[2] = UINT64_MAX;
                    execute();
                }
        }
    }
}

static void memory(void) {
    for (enum op op = LDRH; op <= STUR; op++) {
        int scaled = op == LDRH || op == STRH;
        for (unsigned size = scaled ? 1 : 0; size < (scaled ? 2u : 4u); size++)
        for (int imm = scaled ? 0 : -256; imm <= (scaled ? 4095 : 255); imm++)
        for (unsigned variant = 0; variant < 4; variant++) {
            unsigned n = variant & 1 ? 31 : 30;
            unsigned t = variant & 2 ? 31 : 0;
            if (!variant && imm % 13 == 0) t = n;  /* base aliases data */
            u32 word = (size << 30) | ((op == LDRH || op == LDUR) << 22) | (n << 5) | t;
            word |= scaled ? 0x39000000 | (unsigned)imm << 10
                           : 0x38000000 | ((unsigned)imm & 511) << 12;
            prepare(op, word);
            int offset = scaled ? 2*imm : imm;
            if (t != 31) rec.in.x[t] = edge[(unsigned)(imm + 256) % N];
            /* The effective address stays inside the sampled window. Vary
               the residue for unaligned accesses while keeping SP aligned. */
            rec.in.x[n] = rec.base + 16 + ((unsigned)offset & 15) - offset;
            execute();
        }
    }
}

static void branches(void) {
    for (enum op op = TBZ; op <= TBNZ; op++)
    for (int imm = -8192; imm <= 8191; imm++) {
        unsigned t = (unsigned)imm % 31;
        prepare(op, 0x36000000 | ((op == TBNZ) << 24) | (((unsigned)imm & 16383) << 5) | t);
        /* A taken zero displacement would loop. Test zero untaken. */
        rec.in.x[t] = UINT64_C(0x8000000100000000) | ((op == TBNZ) ^ (imm == 0));
        execute();
    }
    const int deltas[] = {-8192, -2, -1, 1, 2, 8191};
    for (enum op op = TBZ; op <= TBNZ; op++)
    for (unsigned j = 0; j < sizeof deltas / sizeof *deltas; j++)
    for (unsigned t = 30; t < 32; t++)
    for (unsigned i = 0; i < N; i++) {
        prepare(op, 0x36000000 | ((op == TBNZ) << 24) | (((unsigned)deltas[j] & 16383) << 5) | t);
        if (t != 31) rec.in.x[t] = edge[i];
        execute();
    }
    for (enum op op = BLR; op <= BR; op++)
    for (unsigned n = 0; n < 32; n++)
    for (unsigned j = 0; j < sizeof deltas / sizeof *deltas; j++) {
        prepare(op, (op == BLR ? 0xd63f0000 : 0xd61f0000) | (n << 5));
        if (n != 31) rec.in.x[n] = rec.in.pc + 4*deltas[j];
        execute();
    }
}

int main(void) {
    stack_t alt = {.ss_sp = sigstack_mem, .ss_size = sizeof sigstack_mem};
    struct sigaction act = {.sa_sigaction = trap, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigemptyset(&act.sa_mask);
    if (sigaltstack(&alt, NULL) || sigaction(SIGTRAP, &act, NULL) ||
        sigaction(SIGSEGV, &act, NULL) || sigaction(SIGILL, &act, NULL)) return 1;
    page = mmap(NULL, CODE, PROT_READ | PROT_WRITE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (page == MAP_FAILED) return 2;
    for (unsigned i = 0; i < CODE / 4; i++) page[i] = 0xd4200000; /* BRK #0 */
    __builtin___clear_cache((char *)page, (char *)page + CODE);
    arithmetic();
    memory();
    branches();
    for (unsigned i = 0; i < COUNT; i++) fprintf(stderr, "%s %u\n", names[i], counts[i]);
    fprintf(stderr, "QEMU records %u\n", total);
    return fflush(stdout) != 0;
}
