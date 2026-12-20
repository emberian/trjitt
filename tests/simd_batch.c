/* cc -O3 -march=native tests/simd_batch.c -o simd_batch && ./simd_batch
 * Four-lane register-major sBPF ALU loop. The compiler splits the vector
 * into 128-bit halves on SSE2 and NEON targets. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

typedef uint64_t Vec4 __attribute__((vector_size(32)));
typedef struct { Vec4 r[11], cu; } State;

static uint64_t ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

/* ADD, XOR, JSET, conditional ADD, JA. Freeze exited lanes. CU values
 * in this microbenchmark permit every selected instruction to complete. */
__attribute__((noinline)) static void run(State *s, unsigned rounds) {
    Vec4 a = s->r[0], b = s->r[1], c = s->r[2], cu = s->cu;
    for (unsigned k = 0; k < rounds; ++k) {
        Vec4 active = (Vec4)(cu != 0);
        Vec4 x = (a + b) ^ c;
        Vec4 fall = (Vec4)((x & 1) == 0);
        x += b & fall;
        a ^= (a ^ x) & active;
        cu -= (4 + (fall & 1)) & active;
    }
    s->r[0] = a;
    s->cu = cu;
}

int main(void) {
    const unsigned n = 4000000;
    State s = {.r = {{3,4,UINT64_MAX,8}, {1,7,13,23}, {0x55,0x80,0x22,0x13}},
               .cu = {0,5*n,5*n,5*n}};
    State ref = s;
    uint64_t t = ns();
    run(&s,n);
    uint64_t dt = ns()-t;
    uint64_t retired = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t a = ref.r[0][i], cu = ref.cu[i];
        for (unsigned k = 0; k < n && cu; ++k) {
            a = (a + ref.r[1][i]) ^ ref.r[2][i];
            cu -= 4;
            if (!(a & 1)) { a += ref.r[1][i]; --cu; }
        }
        assert(a == s.r[0][i] && cu == s.cu[i]);
        retired += ref.cu[i] - cu;
    }
    printf("4 lanes (1 masked), %" PRIu64 " guest instructions, %.3f ns/tick, %.3f Ginsn/s\n",
           retired, (double)dt/n, (double)retired/dt);
}
