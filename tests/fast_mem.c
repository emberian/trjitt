/* cc -O2 -Iinclude tests/fast_mem.c -L.lake/build/lib -lleansvm_jit \
 *    -Wl,-rpath,$PWD/.lake/build/lib -o fast_mem && ./fast_mem */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "trjitt_host.h"
#include <time.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint8_t op, regs; int16_t off; uint32_t imm; } Insn;
enum { COPY = 0x717cc4a3, FILL = 0x3770fb22, CMP = 0x5fdcde31 };
static const uint64_t base = UINT64_C(4) << 32;
static unsigned calls, tests;
static int64_t intercept(TrjittNativeCtx *c) {
    ++calls;
    assert(c->fault_kind == 0);
    c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return c->exit_code;
}

static TrjittHostProgram *compile(const Insn *insns, size_t n, unsigned version) {
    TrjittHostProgram *p = NULL;
    assert(!trjitt_host_compile((const uint8_t *)insns, n * sizeof(*insns), 0, version, &p));
    return p;
}

static void check(TrjittHostProgram *p, unsigned hash, unsigned n, int mismatch,
                  int depth, int miss, int cu) {
    static _Alignas(16) unsigned char buf[512], ref[512];
    for (int i = 0; i < 512; ++i) buf[i] = (unsigned char)(i * 31);
    if (hash == CMP) {
        memcpy(buf + 161, buf + 1, 128);
        if (mismatch >= 0) {
            buf[1 + mismatch] = (mismatch & 1) ? 253 : 1;
            buf[161 + mismatch] = (mismatch & 1) ? 3 : 255;
            /* Every later byte differs the other way: the answer is the first difference. */
            for (unsigned k = (unsigned)mismatch + 1; k < n; ++k) {
                buf[1 + k] = (mismatch & 1) ? 3 : 255;
                buf[161 + k] = (mismatch & 1) ? 253 : 1;
            }
        }
    }
    memcpy(ref, buf, sizeof(buf));
    TrjittNativeCtx c = {.cu = cu, .syscall_trampoline = intercept,
        .input_ptr = buf, .input_len = sizeof(buf),
        .input_wptr = buf, .input_wlen = sizeof(buf)};
    for (int i = 0; i < 10; ++i) c.regs[i] = 1234567 + i;
    c.regs[1] = base + 1;
    c.regs[2] = hash == FILL ? UINT64_C(0x1234abcdef) : base + 161;
    c.regs[3] = n;
    c.regs[4] = base + 300;
    c.regs[10] = (UINT64_C(2) << 32) + 4096;
    TrjittExtRegion region = {base + 512, 1, buf, 0, 0};
    switch (miss) {
    case 2: c.regs[1] = base + 481; break;
    case 3: c.regs[2] = base + 481; break;
    case 4: c.regs[4]++; break;
    case 5: c.regs[4] = base + 512; break;
    case 6: c.input_wlen = 0; break;
    case 7: c.regs[2] = base + 32; break;
    case 8: c.regs[1] = base + 192; break;
    case 9: c.regs[1] = UINT64_MAX - 3; break;
    case 10: c.regs[3] = UINT64_C(0x100000020); break;
    case 13: c.input_wlen = UINT64_C(0x100000001); break;
    case 14: c.input_len = UINT64_C(0x100000001); break;
    case 11:
        c.ext_regions_ptr = &region;
        c.ext_regions_count = 1;
        assert(!trjitt_host_enable_inline_mem(&c));
        break;
    }
    /* 1 is an event collector, even for standard hashes and valid mappings. */
    if (miss != 1 && miss != 11) assert(trjitt_host_enable_inline_mem(&c));
    uint64_t args[10];
    memcpy(args, c.regs, sizeof(args));
    calls = 0;
    int64_t rc = trjitt_host_exec(p, &c);
    assert(c.syscall_id == hash);
    assert(!memcmp(args + 1, c.regs + 1, sizeof(args) - 8));
    if (miss) {
        assert(calls == 1 && rc == TRJITT_HOST_EXIT_SYSCALL_ABORT);
        assert(c.cu == cu - 1 - depth && c.halt_pc == (depth ? 2 : 0));
    } else {
        assert(!calls && rc == 0 && !c.regs[0] && c.cu == cu - 12 - depth * 2);
        if (hash == COPY) memcpy(ref + 1, ref + 161, n);
        if (hash == FILL) memset(ref + 1, 0xef, n);
        if (hash == CMP) {
            int32_t diff = mismatch < 0 ? 0 : ref[1 + mismatch] - ref[161 + mismatch];
            memcpy(ref + 300, &diff, 4);
        }
    }
    assert(!memcmp(buf, ref, sizeof(buf)));
    ++tests;
}

/* Slices that touch the two ends of a mapping with nothing mapped beside it: an access outside
 * a slice ends the test with a signal. `low` puts the destination (the first operand) at the
 * start and the source at the end, or the other way round. A comparison is of equal slices, or
 * of slices that differ in byte `differ` alone. */
static void edge(TrjittHostProgram *p, unsigned hash, unsigned n, int low, int differ) {
    static unsigned char *page, *ref;
    static size_t size;
    if (!page) {
        size = (size_t)sysconf(_SC_PAGESIZE);
        unsigned char *m = mmap(NULL, 3 * size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        assert(m != MAP_FAILED && !mprotect(m + size, size, PROT_READ | PROT_WRITE));
        page = m + size;
        ref = malloc(size);
        assert(ref);
    }
    const size_t end = size - n, to = low ? 0 : end, from = low ? end : 0, out = size / 2;
    for (size_t i = 0; i < size; ++i) page[i] = (unsigned char)(i * 131 + n);
    if (hash == CMP) {
        memcpy(page + to, page + from, n);
        if (differ >= 0) page[to + differ] ^= 0x80;
    }
    memcpy(ref, page, size);
    TrjittNativeCtx c = {.cu = 12, .syscall_trampoline = intercept,
        .input_ptr = page, .input_len = size, .input_wptr = page, .input_wlen = size};
    c.regs[1] = base + to;
    c.regs[2] = hash == FILL ? 0x5a : base + from;
    c.regs[3] = n;
    c.regs[4] = base + out;
    c.regs[10] = (UINT64_C(2) << 32) + 4096;
    assert(trjitt_host_enable_inline_mem(&c));
    calls = 0;
    int64_t rc = trjitt_host_exec(p, &c);
    assert(!calls && rc == 0 && !c.regs[0] && !c.cu && c.syscall_id == hash);
    if (hash == COPY) memcpy(ref + to, ref + from, n);
    if (hash == FILL) memset(ref + to, 0x5a, n);
    if (hash == CMP) {
        int32_t diff = differ < 0 ? 0 : ref[to + differ] - ref[from + differ];
        memcpy(ref + out, &diff, 4);
    }
    assert(!memcmp(page, ref, size));
    ++tests;
}

static void memory(unsigned hash, unsigned version) {
    Insn code[] = {{0x85,0x10,0,1}, {0x95,0,0,0}, {0x85,0,0,hash}, {0x95,0,0,0}};
    TrjittHostProgram *p = compile(code + 2, 2, version);
    for (int n = 0; n <= 128; ++n) {
        check(p, hash, n, -1, 0, 0, 12);
        if (hash == CMP)
            for (int j = 0; j < n; ++j) check(p, hash, n, j, 0, 0, 79);
    }
    for (unsigned n = 1; n <= 128; ++n)
        for (int low = 0; low <= 1; ++low) {
            edge(p, hash, n, low, -1);
            if (hash == CMP) {
                edge(p, hash, n, low, 0);
                edge(p, hash, n, low, (int)n - 1);
                edge(p, hash, n, low, (int)n / 2);
            }
        }
    for (int m = 1; m <= 11; ++m) {
        if ((m == 4 || m == 5) && hash != CMP) continue;
        if ((m == 7 || m == 8) && hash != COPY) continue;
        if (m == 3 && hash == FILL) continue;
        check(p, hash, 32, -1, 0, m, 75);
    }
    /* Oversized slots are disabled before translation. The small offsets
     * would fit the backing even if the clamp were accidentally removed. */
    check(p, hash, 32, -1, 0, 13, 75);
    if (hash != FILL) check(p, hash, 32, -1, 0, 14, 75);
    check(p, hash, 129, -1, 0, 12, 75);
    check(p, hash, 32, -1, 0, 12, 10);
    trjitt_host_free(p);
    if (version == 3) {
        p = compile(code, 4, version);
        check(p, hash, 32, -1, 1, 0, 75);
        check(p, hash, 32, -1, 1, 2, 75);
        trjitt_host_free(p);
    }
}

static void pubkey(void) {
    /* Reverse three XORs and move the accumulator on each OR. */
    Insn code[] = {
        {0x79,0x13,0,0}, {0x79,0x24,0,0}, {0xaf,0x34,0,0},
        {0x79,0x15,8,0}, {0x79,0x23,8,0}, {0xaf,0x35,0,0}, {0x4f,0x45,0,0},
        {0x79,0x13,16,0}, {0x79,0x24,16,0}, {0xaf,0x34,0,0}, {0x4f,0x54,0,0},
        {0x79,0x15,24,0}, {0x79,0x23,24,0}, {0xaf,0x53,0,0}, {0x4f,0x43,0,0},
        {0x15,3,2,0}, {0xb7,0,0,11}, {0x95,0,0,0}, {0xb7,0,0,17}, {0x95,0,0,0}
    };
    for (unsigned ne = 0; ne <= 1; ++ne) {
        code[15].op = ne ? 0x55 : 0x15;
        TrjittHostProgram *p = compile(code, 20, 3);
#if defined(__x86_64__)
        const uint8_t pattern[] = {0x66,0x0f,0xd7,0xc0};
#else
        const uint8_t pattern[] = {0x00,0xa8,0x30,0x6e};
#endif
        const uint8_t *text = trjitt_host_code_ptr(p);
        size_t n = trjitt_host_code_len(p), k = 0;
        while (k + sizeof(pattern) <= n && memcmp(text+k,pattern,sizeof(pattern))) ++k;
        assert(k + sizeof(pattern) <= n);
        for (int j = -1; j < 32; ++j) {
            uint8_t buf[65] = {0};
            if (j >= 0) buf[33+j] = 1;
            TrjittNativeCtx c = {.cu=19, .input_ptr=buf, .input_len=sizeof(buf)};
            c.regs[1] = base+1;
            c.regs[2] = base+33;
            assert(!trjitt_host_exec(p,&c));
            assert(c.regs[0] == ((ne ^ (j < 0)) ? 17 : 11) && c.cu == 1);
            ++tests;
        }
        trjitt_host_free(p);
    }
}

static int64_t copy_short(TrjittNativeCtx *c) {
    assert(c->syscall_id == COPY && c->regs[3] <= 64 && c->cu >= 10);
    memcpy(c->input_wptr + 1, c->input_ptr + 161, c->regs[3]);
    c->cu -= 10;
    c->regs[0] = 0;
    trjitt_host_regions_unchanged(c);
    return 0;
}

/* Compare with a minimal callback for exactly these operands. Keep the
 * region tables warm on both paths and amortize entry over 64 calls. */
static void time_copy(unsigned len) {
    Insn code[65];
    for (unsigned i = 0; i < 64; ++i) code[i] = (Insn){0x85,0,0,COPY};
    code[64] = (Insn){0x95,0,0,0};
    TrjittHostProgram *p = compile(code,65,3);
    for (unsigned fast = 0; fast <= 1; ++fast) {
        unsigned char buf[256] = {0};
        TrjittNativeCtx c = {.syscall_trampoline = copy_short,
            .input_ptr = buf, .input_wptr = buf, .input_len = sizeof(buf), .input_wlen = sizeof(buf)};
        c.regs[1] = base+1;
        c.regs[2] = base+161;
        c.regs[3] = len;
        if (fast) assert(trjitt_host_enable_inline_mem(&c));
        struct timespec a, b;
        const unsigned rounds = 20000;
        clock_gettime(CLOCK_MONOTONIC,&a);
        for (unsigned i = 0; i < rounds; ++i) {
            buf[161] = (unsigned char)i;
            c.cu = 64 * 11 + 1;
            assert(!trjitt_host_exec(p,&c));
            assert(!c.cu && buf[1] == buf[161]);
        }
        clock_gettime(CLOCK_MONOTONIC,&b);
        double dt = (b.tv_sec - a.tv_sec)*1e9 + b.tv_nsec - a.tv_nsec;
        printf("%u-byte copy via %s, %.2f ns/call\n",len,fast ? "native leaf" : "callback",dt/(64*rounds));
    }
    trjitt_host_free(p);
}

int main(void) {
    for (unsigned v = 0; v <= 3; v += 3) {
        memory(COPY,v);
        memory(CMP,v);
        memory(FILL,v);
    }
    const Insn move[] = {{0x85,0,0,0x434371f8}, {0x95,0,0,0}};
    TrjittHostProgram *p = compile(move,2,3);
    check(p,move[0].imm,32,-1,0,12,75);
    trjitt_host_free(p);
    pubkey();
    for (unsigned len = 3; len <= 63; len = 2 * len + 1) time_copy(len);
    time_copy(32);
    printf("%u native memory and pubkey checks passed\n", tests);
}
