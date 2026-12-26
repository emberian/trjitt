/* SPDX-License-Identifier: Apache-2.0
 * tests/run_all.sh avx512_byte_parity   (Linux x86-64, no AVX-512 CPU needed)
 *
 * X64Simd8Emit.compile writes the code. The runtime only loads it. Include the real
 * loader to inspect its private mapping, and assemble independent reference sequences
 * into a data section. Never call entry or execute any of the vector instructions.
 */
#include <stdio.h>
#include "../ffi/trjitt_simd8.c"

#define SAMPLE(name, text) \
    extern const uint8_t name[], name##_end[]; \
    __asm__(".pushsection .rodata\n.intel_syntax noprefix\n" #name ":\n" \
            text "\n" #name "_end:\n.att_syntax prefix\n.popsection\n")

/* First block, with the scalar budget branch between check and debit. */
SAMPLE(check_u, "vpcmpq k2{k7}, zmm11, qword ptr [r15]{1to8}, 1");
SAMPLE(check_s, "vpcmpq k2{k1}, zmm11, qword ptr [r15]{1to8}, 1");
SAMPLE(body_u,
       "vpsubq zmm11, zmm11, qword ptr [r15]{1to8}\n"
       "vpaddq zmm0, zmm0, qword ptr [r15+8]{1to8}\n"
       "vpcmpuq k2{k7}, zmm0, qword ptr [r15+16]{1to8}, 6");
SAMPLE(body_s,
       "vpsubq zmm11{k1}, zmm11, qword ptr [r15]{1to8}\n"
       "vpaddq zmm0{k1}, zmm0, qword ptr [r15+8]{1to8}\n"
       "vpcmpuq k2{k1}, zmm0, qword ptr [r15+16]{1to8}, 6");

/* Second block. Include scratch registers above zmm15, both shift encodings,
 * immediate and dynamic counts, memory addressing, merge masks and ternary logic. */
SAMPLE(alu_s,
       "vpaddq zmm3{k1}, zmm3, zmm4\n"
       "vpsllq zmm3{k1}, zmm3, 5\n"
       "vpsubq zmm2{k1}, zmm2, zmm3\n"
       "vpmullq zmm8{k1}, zmm8, zmm9\n"
       "vpandq zmm1{k1}, zmm1, zmm2\n"
       "vporq zmm1{k1}, zmm1, zmm3\n"
       "vpxorq zmm1{k1}, zmm1, zmm4\n"
       "vpandq zmm16, zmm5, zmm28\n"
       "vpsllvq zmm1{k1}, zmm1, zmm16\n"
       "vpandq zmm16, zmm6, zmm28\n"
       "vpsrlvq zmm1{k1}, zmm1, zmm16\n"
       "vpandq zmm16, zmm7, zmm28\n"
       "vpsravq zmm1{k1}, zmm1, zmm16\n"
       "vpsrlq zmm2{k1}, zmm2, 63\n"
       "vpsraq zmm2{k1}, zmm2, 32\n"
       "vmovdqa64 zmm6{k1}, zmm7\n"
       "vpmuludq zmm17, zmm8, zmm9\n"
       "vpsllq zmm16, zmm17, 32\n"
       "vpsraq zmm8{k1}, zmm16, 32");
SAMPLE(uniform_s,
       "vpcompressq zmm16{k1}{z}, zmm1\n"
       "vpbroadcastq zmm17, xmm16\n"
       "vpcmpq k2{k1}, zmm1, zmm17, 4");
SAMPLE(base_s, "vmovq rax, xmm16");
SAMPLE(store_s,
       "vmovq xmm19, rdx\n"
       "vpsllq zmm20, zmm2, xmm19\n"
       "vpsllq zmm17, zmm31, xmm19\n"
       "vmovdqa64 zmm18, zmmword ptr [r12+8*rcx]\n"
       "vpternlogq zmm18{k1}, zmm20, zmm17, 0xd8\n"
       "vmovdqa64 zmmword ptr [r12+8*rcx], zmm18");
SAMPLE(load_s,
       "vmovq xmm19, rdx\n"
       "vmovdqa64 zmm18, zmmword ptr [r12+8*rcx]\n"
       "vpsrlq zmm18, zmm18, xmm19\n"
       "vpandq zmm5{k1}, zmm18, zmm31");
SAMPLE(frame_s,
       "vpsrlq zmm18, zmmword ptr [r12+8*rbp-64], 16\n"
       "vpandq zmm3{k1}, zmm18, zmm30");
SAMPLE(shuffle_s, "vpshufb zmm18, zmm3, zmmword ptr [rbx+0x480]\n"
                  "vmovdqa64 zmm3{k1}, zmm18");
SAMPLE(pool_s, "vpbroadcastq zmm6{k1}, qword ptr [r15+1016]\n"
               "vpbroadcastq zmm6{k1}, qword ptr [r15+1024]");
SAMPLE(test_s, "vptestmq k2{k1}, zmm5, zmm6");

static int contains(uintptr_t lo, uintptr_t hi, const uint8_t *begin, const uint8_t *end) {
    size_t n = (uintptr_t)end - (uintptr_t)begin;
    if (!n || hi < lo || n > hi - lo) return 0;
    for (uintptr_t p = lo; p <= hi - n; p++)
        if (memcmp((const void *)p, begin, n) == 0) return 1;
    return 0;
}

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "failed at line %d: %s\n", \
                                               __LINE__, #expr); return 1; } } while (0)
#define MATCH(lo, hi, name) CHECK(contains(lo, hi, name, name##_end))

int main(int argc, char **argv) {
    CHECK(argc == 2);
    FILE *f = fopen(argv[1], "rb");
    CHECK(f && fseek(f, 0, SEEK_END) == 0);
    long size = ftell(f);
    CHECK(size >= S8_HDR_LEN && fseek(f, 0, SEEK_SET) == 0);
    uint8_t *img = malloc((size_t)size);
    CHECK(img && fread(img, 1, (size_t)size, f) == (size_t)size);
    CHECK(fclose(f) == 0);

    TrjittSimd8Program *p = NULL;
    CHECK(trjitti_simd8_load_image(img, (size_t)size, NULL, 0, 0, &p) == 0);
    const uint32_t code = rd32(img + 8), len = rd32(img + 12);
    const uint32_t pool = rd32(img + 16), count = rd32(img + 20);
    const uint32_t split = rd32(img + 28), unified = rd32(img + 64);
    const uintptr_t base = (uintptr_t)p->map;
    CHECK(p->code_len == len && (uintptr_t)p->entry == base && p->nb == 4);
    CHECK(count > 128 && p->map_len >= split - code);
    CHECK(memcmp(p->map, img + code, split - code) == 0);  /* code, padding and pool */
    CHECK((uintptr_t)p->pool == base + (pool - code));
    CHECK(p->pool[0] == 2 && p->pool[1] == 1 && p->pool[2] == 4);
    CHECK(memcmp(p->pc_blk, img + rd32(img + 32), 4ULL * p->num_slots) == 0);
    CHECK(memcmp(p->desc, img + rd32(img + 36), 24ULL * p->num_slots) == 0);
    for (uint32_t b = 0; b <= p->nb; b++)
        CHECK(p->blk_addr[b] == base + rd32(img + split + 4ULL * b));
    for (uint32_t pc = 0; pc < p->num_slots; pc++) {
        uint32_t b = p->pc_blk[pc];
        CHECK(p->pc_uni[pc] == (b == S8_NO_BLOCK ? 0 : base + rd32(img + unified + 4ULL * b)));
    }
    MATCH(p->pc_uni[0], p->pc_uni[2], check_u);
    MATCH(p->pc_uni[0], p->pc_uni[2], body_u);
    MATCH(p->blk_addr[0], p->blk_addr[1], check_s);
    MATCH(p->blk_addr[0], p->blk_addr[1], body_s);
    uintptr_t lo = p->blk_addr[1], hi = p->blk_addr[2];
    MATCH(lo, hi, alu_s);
    MATCH(lo, hi, uniform_s);
    MATCH(lo, hi, base_s);
    MATCH(lo, hi, store_s);
    MATCH(lo, hi, load_s);
    MATCH(lo, hi, frame_s);
    MATCH(lo, hi, shuffle_s);
    MATCH(lo, hi, pool_s);
    MATCH(lo, hi, test_s);
    trjitt_host_free_simd8(p);
    free(img);
    printf("EVEX byte parity passed: %u code bytes, %u pool entries, 13 assembler sequences\n",
           len, count);
    return 0;
}
