/* Replay-only AOT runtime for v0 and v3. Paths outside the collected
   profile fail closed. Never load untrusted native code or profiles. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef int64_t i64;
typedef uint32_t u32;
typedef int32_t i32;
typedef struct {
    u64 addr, len;
    uint8_t *data;
    u32 writable, index;
} Region;
typedef int (*Event)(void *, u32, u64 *, i64 *);
typedef struct {
    u64 r[6];
    i64 cu;
    void *state;
    Event event;
    Region *regions;
    u64 n, last;
    const uint8_t *ro;
    u64 start, len;
} Cpu;

static __attribute__((cold, noreturn)) void outside(const char *file, int line) {
    fprintf(stderr, "Outside LLVM profile at %s:%d\n", file, line);
    abort();
}
#define REQUIRE(x) do { if (__builtin_expect(!(x), 0)) outside(__FILE__,__LINE__); } while (0)
#define STOP(code) do { c->r[0] = r0; c->cu = cu; return code; } while (0)
#define CHARGE(n) do { if (__builtin_expect(cu < (n), 0)) { REQUIRE(cu == 0); STOP(1); } cu -= (n); } while (0)
#define SAVE() do { c->r[0]=r0; c->r[1]=r1; c->r[2]=r2; c->r[3]=r3; c->r[4]=r4; c->r[5]=r5; c->cu=cu; } while (0)
#define RESTORE() do { r0=c->r[0]; r1=c->r[1]; r2=c->r[2]; r3=c->r[3]; r4=c->r[4]; r5=c->r[5]; cu=c->cu; } while (0)
#define PARAMS Cpu *c, u64 r6, u64 r7, u64 r8, u64 r9, u64 r10
#define CALL(fn) do { REQUIRE(r10 < 0x200040000ULL); SAVE(); int e=fn(c,r6,r7,r8,r9,r10+4096); if(e) return e; RESTORE(); } while (0)
#define SYSCALL(k) do { SAVE(); if(c->event(c->state,k,c->r,&c->cu)&1) return 7; r0=c->r[0]; cu=c->cu; } while (0)
#define RETURN() do { SAVE(); return 0; } while (0)

static inline int contains(const Region *r, u64 addr, u64 size) {
    return r->len >= size && addr-r->addr <= r->len-size;
}

static __attribute__((noinline)) Region *lookup(Cpu *c, u64 addr) {
    u64 lo=0, hi=c->n;
    while (hi-lo > 1) {
        u64 mid=(hi+lo)/2;
        if (c->regions[mid].addr <= addr) lo=mid;
        else hi=mid;
    }
    c->last=lo;
    return &c->regions[lo];
}

/* The mask of observed address classes specializes the mapping checks.
   A class never overrides the actual VM permissions, base or bounds. */
static __attribute__((always_inline)) inline uint8_t *map(Cpu *c, u64 addr, unsigned size, int store, unsigned mask) {
    if (!store && (mask & 3) && ((mask & ~3U) == 0 || addr < (2ULL << 32))) {
        REQUIRE(c->len >= size && addr-c->start <= c->len-size);
        return (uint8_t *)c->ro + (addr-c->start);
    }
    Region *r;
    if (mask == 4 || mask == 8) {
        r = &c->regions[mask == 8];
    } else {
        r = &c->regions[c->last];
        if (!contains(r, addr, size)) r=lookup(c,addr);
    }
    REQUIRE(contains(r, addr, size) && (!store || r->writable));
    return r->data + (addr-r->addr);
}
#define LOAD(width, dst, p) do { uint##width##_t v; memcpy(&v,p,sizeof v); dst=v; } while (0)
#define STORE(width, src, p) do { uint##width##_t v=src; memcpy(p,&v,sizeof v); } while (0)

#define ENTRY(name, fn) \
i64 name(void *state, Region *regions, u64 n, u64 *regs, i64 *cu, Event event, const uint8_t *ro, u64 start, u64 len) { \
    REQUIRE(n >= 3 && regs[10] == 0x200001000ULL && regions[0].addr == (2ULL<<32) && \
            regions[0].len >= 64*4096 && regions[0].writable); \
    Cpu c = {.state=state, .regions=regions, .n=n, .last=2, .event=event, .cu=*cu, .ro=ro, .start=start, .len=len}; \
    memcpy(c.r,regs,sizeof c.r); \
    int e = fn(&c,regs[6],regs[7],regs[8],regs[9],regs[10]); \
    regs[0]=c.r[0]; *cu=c.cu; return e; \
}
#define REQUIRE_NONZERO(x) ((x) ? (void)0 : outside(__FILE__,__LINE__))
