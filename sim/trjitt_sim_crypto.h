/*
 * sim/trjitt_sim_crypto.h
 * Dependency-free C17 cryptographic and encoding primitives for `trjitt_sim_engine`:
 *   - Base58 & Base64 encoders (Solana RPC logs, pubkeys, returnData, account data)
 *   - SHA-256 & SHA-512 (RFC 6234)
 *   - Keccak-256 (Solana 0x01 domain)
 *   - BLAKE3 (binary Merkle tree up to 64 KiB)
 *   - GF(2^255 - 19) & Twisted Edwards Ed25519 point decompression (`sim_ed25519_is_off_curve`
 *     for `sol_create_program_address` / `sol_try_find_program_address`, and full RFC 8032
 *     `sim_ed25519_verify` for `sigVerify: true` RPC `simulateTransaction` requests).
 */
#ifndef TRJITT_SIM_CRYPTO_H
#define TRJITT_SIM_CRYPTO_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ============================================================================
 * 1. Base58 (32-byte Pubkey) & Base64 Encoders
 * ============================================================================ */

static void sim_base58_encode(const uint8_t *in, size_t in_len, char *out, size_t out_cap) {
    static const char ALPHA[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    if (out_cap == 0U) return;
    size_t zeros = 0U;
    while (zeros < in_len && in[zeros] == 0U) zeros++;

    uint8_t b58[128];
    size_t b58_cap = (in_len * 138U / 100U) + 2U;
    if (b58_cap > sizeof(b58)) b58_cap = sizeof(b58);
    memset(b58, 0, b58_cap);

    size_t length = 0U;
    for (size_t i = zeros; i < in_len; i++) {
        uint32_t carry = in[i];
        size_t j = 0U;
        for (size_t k = b58_cap; k > 0U && (carry != 0U || j < length); k--, j++) {
            carry += 256U * (uint32_t)b58[k - 1U];
            b58[k - 1U] = (uint8_t)(carry % 58U);
            carry /= 58U;
        }
        length = j;
    }

    size_t it = b58_cap - length;
    while (it < b58_cap && b58[it] == 0U) it++;

    size_t pos = 0U;
    for (size_t i = 0U; i < zeros && pos + 1U < out_cap; i++) out[pos++] = '1';
    while (it < b58_cap && pos + 1U < out_cap) out[pos++] = ALPHA[b58[it++]];
    out[pos] = '\0';
}

static size_t sim_base64_encode(const uint8_t *in, size_t in_len, char *out, size_t out_cap) {
    static const char B64[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    size_t need = ((in_len + 2U) / 3U) * 4U;
    if (!out || out_cap == 0U) return need;
    size_t pos = 0U;
    for (size_t i = 0U; i < in_len; i += 3U) {
        uint32_t v = ((uint32_t)in[i]) << 16;
        if (i + 1U < in_len) v |= ((uint32_t)in[i + 1U]) << 8;
        if (i + 2U < in_len) v |= (uint32_t)in[i + 2U];
        char c0 = B64[(v >> 18) & 63U];
        char c1 = B64[(v >> 12) & 63U];
        char c2 = (i + 1U < in_len) ? B64[(v >> 6) & 63U] : '=';
        char c3 = (i + 2U < in_len) ? B64[v & 63U] : '=';
        if (pos + 4U < out_cap) {
            out[pos++] = c0;
            out[pos++] = c1;
            out[pos++] = c2;
            out[pos++] = c3;
        } else {
            break;
        }
    }
    out[pos] = '\0';
    return need;
}

/* ============================================================================
 * 2. SHA-256 (Streaming)
 * ============================================================================ */

typedef struct SimSha256 {
    uint32_t state[8];
    uint64_t total_len;
    uint8_t  buf[64];
    size_t   buf_used;
} SimSha256;

static inline uint32_t sim_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static inline uint32_t sim_rd32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static inline uint32_t sim_rd32_le(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline uint64_t sim_rd64_le(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, 8);
    return v;
}

static const uint32_t SIM_K256[64] = {
        0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
        0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
        0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
        0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
        0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
        0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
        0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
        0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

#if defined(__x86_64__)
#include <immintrin.h>
/* `n` blocks with the SHA extensions */
__attribute__((target("sha,sse4.1,ssse3")))
static void sim_sha256_blocks_ni(uint32_t st[8], const uint8_t *p, size_t n) {
    const __m128i swap = _mm_set_epi64x(0x0c0d0e0f08090a0bLL, 0x0405060700010203LL);
    __m128i t  = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)(const void *)&st[0]), 0xB1);   /* CDAB */
    __m128i s1 = _mm_shuffle_epi32(_mm_loadu_si128((const __m128i *)(const void *)&st[4]), 0x1B);   /* EFGH */
    __m128i s0 = _mm_alignr_epi8(t, s1, 8);         /* ABEF */
    s1 = _mm_blend_epi16(s1, t, 0xF0);              /* CDGH */
    for (; n > 0U; n--, p += 64) {
        const __m128i a = s0, c = s1;
        __m128i w[4];
        for (int i = 0; i < 4; i++) w[i] = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(const void *)(p + 16 * i)), swap);
        for (int i = 0; i < 16; i++) {
            const __m128i k = _mm_add_epi32(w[i & 3], _mm_loadu_si128((const __m128i *)(const void *)&SIM_K256[4 * i]));
            s1 = _mm_sha256rnds2_epu32(s1, s0, k);
            s0 = _mm_sha256rnds2_epu32(s0, s1, _mm_shuffle_epi32(k, 0x0E));
            /* the four words of round group i + 4 take the place of those just used */
            const __m128i w1 = w[(i + 1) & 3], w2 = w[(i + 2) & 3], w3 = w[(i + 3) & 3];
            w[i & 3] = _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(w[i & 3], w1), _mm_alignr_epi8(w3, w2, 4)), w3);
        }
        s0 = _mm_add_epi32(s0, a);
        s1 = _mm_add_epi32(s1, c);
    }
    t  = _mm_shuffle_epi32(s0, 0x1B);               /* FEBA */
    s1 = _mm_shuffle_epi32(s1, 0xB1);               /* DCHG */
    _mm_storeu_si128((__m128i *)(void *)&st[0], _mm_blend_epi16(t, s1, 0xF0));
    _mm_storeu_si128((__m128i *)(void *)&st[4], _mm_alignr_epi8(s1, t, 8));
}
#endif

static void sim_sha256_block(uint32_t st[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = sim_rd32_be(blk + i * 4);
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = sim_rotr32(w[i - 15], 7) ^ sim_rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = sim_rotr32(w[i - 2], 17) ^ sim_rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint32_t e = st[4], f = st[5], g = st[6], h = st[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = sim_rotr32(e, 6) ^ sim_rotr32(e, 11) ^ sim_rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SIM_K256[i] + w[i];
        uint32_t S0 = sim_rotr32(a, 2) ^ sim_rotr32(a, 13) ^ sim_rotr32(a, 22);
        uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + mj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}

static void sim_sha256_blocks(uint32_t st[8], const uint8_t *p, size_t n) {
#if defined(__x86_64__)
    if (__builtin_cpu_supports("sha")) { sim_sha256_blocks_ni(st, p, n); return; }
#endif
    for (; n > 0U; n--, p += 64) sim_sha256_block(st, p);
}

static void sim_sha256_init(SimSha256 *ctx) {
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
    ctx->total_len = 0ULL;
    ctx->buf_used  = 0U;
}

static void sim_sha256_update(SimSha256 *ctx, const uint8_t *data, size_t len) {
    if (len == 0U) return;
    ctx->total_len += (uint64_t)len;
    size_t off = 0U;
    if (ctx->buf_used > 0U) {
        size_t take = 64U - ctx->buf_used;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_used, data, take);
        ctx->buf_used += take;
        off += take;
        if (ctx->buf_used == 64U) {
            sim_sha256_blocks(ctx->state, ctx->buf, 1U);
            ctx->buf_used = 0U;
        }
    }
    sim_sha256_blocks(ctx->state, data + off, (len - off) / 64U);
    off += (len - off) / 64U * 64U;
    if (off < len) {
        memcpy(ctx->buf, data + off, len - off);
        ctx->buf_used = len - off;
    }
}

static void sim_sha256_final(SimSha256 *ctx, uint8_t out[32]) {
    uint64_t bits = ctx->total_len * 8ULL;
    ctx->buf[ctx->buf_used++] = 0x80U;
    if (ctx->buf_used > 56U) {
        memset(ctx->buf + ctx->buf_used, 0, 64U - ctx->buf_used);
        sim_sha256_blocks(ctx->state, ctx->buf, 1U);
        ctx->buf_used = 0U;
    }
    memset(ctx->buf + ctx->buf_used, 0, 56U - ctx->buf_used);
    for (int i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)(bits >> (56 - 8 * i));
    }
    sim_sha256_blocks(ctx->state, ctx->buf, 1U);
    for (int i = 0; i < 8; i++) {
        out[i * 4 + 0] = (uint8_t)(ctx->state[i] >> 24);
        out[i * 4 + 1] = (uint8_t)(ctx->state[i] >> 16);
        out[i * 4 + 2] = (uint8_t)(ctx->state[i] >> 8);
        out[i * 4 + 3] = (uint8_t)(ctx->state[i]);
    }
}

/* ============================================================================
 * 3. Keccak-256 (Solana 0x01 Domain Separator)
 * ============================================================================ */

static void sim_keccak_f1600(uint64_t st[25]) {
    static const uint64_t RC[24] = {
        0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
        0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL
    };
    static const unsigned ROT[25] = {
        0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14
    };
    for (int rnd = 0; rnd < 24; rnd++) {
        uint64_t c[5], b[25];
        for (int i = 0; i < 5; i++) {
            c[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        }
        for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i / 5;
            uint64_t v = c[(x + 1) % 5];
            uint64_t w = st[i] ^ c[(x + 4) % 5] ^ ((v << 1) | (v >> 63));
            unsigned r = ROT[i];
            b[y + 5 * ((2 * x + 3 * y) % 5)] = (r == 0U) ? w : ((w << r) | (w >> (64U - r)));
        }
        for (int i = 0; i < 25; i++) {
            int base = (i / 5) * 5;
            st[i] = b[i] ^ ((~b[base + (i + 1) % 5]) & b[base + (i + 2) % 5]);
        }
        st[0] ^= RC[rnd];
    }
}

typedef struct SimKeccak256 {
    uint64_t st[25];
    uint8_t  buf[136];
    size_t   used;
} SimKeccak256;

static void sim_keccak256_init(SimKeccak256 *k) {
    memset(k, 0, sizeof(*k));
}

static void sim_keccak256_absorb_block(uint64_t st[25], const uint8_t blk[136]) {
    for (int i = 0; i < 17; i++) st[i] ^= sim_rd64_le(blk + i * 8);
    sim_keccak_f1600(st);
}

static void sim_keccak256_update(SimKeccak256 *k, const uint8_t *data, size_t len) {
    size_t off = 0U;
    if (k->used > 0U) {
        size_t take = 136U - k->used;
        if (take > len) take = len;
        memcpy(k->buf + k->used, data, take);
        k->used += take;
        off += take;
        if (k->used == 136U) {
            sim_keccak256_absorb_block(k->st, k->buf);
            k->used = 0U;
        }
    }
    while (off + 136U <= len) {
        sim_keccak256_absorb_block(k->st, data + off);
        off += 136U;
    }
    if (off < len) {
        memcpy(k->buf, data + off, len - off);
        k->used = len - off;
    }
}

static void sim_keccak256_final(SimKeccak256 *k, uint8_t out[32]) {
    memset(k->buf + k->used, 0, 136U - k->used);
    k->buf[k->used] ^= 0x01U;
    k->buf[135]     ^= 0x80U;
    sim_keccak256_absorb_block(k->st, k->buf);
    for (int i = 0; i < 4; i++) memcpy(out + i * 8, &k->st[i], 8);
}

/* ============================================================================
 * 4. BLAKE3 (Binary Merkle Tree Reduction)
 * ============================================================================ */

static void sim_blake3_compress(uint32_t cv[8], const uint32_t m_in[16],
                                uint64_t ctr, uint32_t block_len, uint32_t flags) {
    static const uint32_t IV[8] = {
        0x6a09e667U,0xbb67ae85U,0x3c6ef372U,0xa54ff53aU,
        0x510e527fU,0x9b05688cU,0x1f83d9abU,0x5be0cd19U
    };
    static const uint8_t PERM[16] = { 2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8 };
    uint32_t v[16], bw[16], tmp[16];
    memcpy(v, cv, 32U);
    memcpy(v + 8, IV, 16U);
    v[12] = (uint32_t)ctr;
    v[13] = (uint32_t)(ctr >> 32);
    v[14] = block_len;
    v[15] = flags;
    memcpy(bw, m_in, 64U);

    for (int r = 0; r < 7; r++) {
        for (int i = 0; i < 8; i++) {
            int a = i % 4, s = i / 4;
            int b = 4 + (a + s) % 4;
            int c = 8 + (a + 2 * s) % 4;
            int d = 12 + (a + 3 * s) % 4;
            v[a] += v[b] + bw[i * 2];     v[d] = sim_rotr32(v[d] ^ v[a], 16);
            v[c] += v[d];                 v[b] = sim_rotr32(v[b] ^ v[c], 12);
            v[a] += v[b] + bw[i * 2 + 1]; v[d] = sim_rotr32(v[d] ^ v[a], 8);
            v[c] += v[d];                 v[b] = sim_rotr32(v[b] ^ v[c], 7);
        }
        if (r < 6) {
            for (int i = 0; i < 16; i++) tmp[i] = bw[PERM[i]];
            memcpy(bw, tmp, 64U);
        }
    }
    for (int i = 0; i < 8; i++) cv[i] = v[i] ^ v[i + 8];
}

static void sim_blake3_hash(const uint8_t *msg, size_t total_len, uint8_t out[32]) {
    static const uint32_t IV[8] = {
        0x6a09e667U,0xbb67ae85U,0x3c6ef372U,0xa54ff53aU,
        0x510e527fU,0x9b05688cU,0x1f83d9abU,0x5be0cd19U
    };
    /* Streaming BLAKE3 Merkle stack (depth <= 54 handles arbitrary message sizes) */
    uint32_t stack[54][8];
    uint32_t stack_len = 0U;
    size_t total_chunks = (total_len == 0U) ? 1U : ((total_len + 1023U) / 1024U);

    for (size_t c = 0U; c < total_chunks; c++) {
        size_t c_start = c * 1024U;
        size_t c_len = (total_len > c_start)
                           ? ((total_len - c_start > 1024U) ? 1024U : (total_len - c_start))
                           : 0U;
        uint32_t cv[8];
        memcpy(cv, IV, 32U);
        size_t blocks = (c_len == 0U) ? 1U : ((c_len + 63U) / 64U);
        for (size_t b = 0U; b < blocks; b++) {
            size_t b_off = b * 64U;
            size_t b_len = (c_len > b_off)
                               ? ((c_len - b_off > 64U) ? 64U : (c_len - b_off))
                               : 0U;
            uint8_t blk[64];
            memset(blk, 0, 64U);
            if (b_len > 0U) memcpy(blk, msg + c_start + b_off, b_len);
            uint32_t m[16];
            for (int i = 0; i < 16; i++) m[i] = sim_rd32_le(blk + i * 4);
            uint32_t flags = 0U;
            if (b == 0U) flags |= 1U; /* CHUNK_START */
            if (b + 1U == blocks) {
                flags |= 2U; /* CHUNK_END */
                if (total_chunks == 1U) flags |= 8U; /* ROOT */
            }
            sim_blake3_compress(cv, m, (uint64_t)c, (uint32_t)b_len, flags);
        }
        if (total_chunks == 1U) {
            memcpy(out, cv, 32U);
            return;
        }
        uint64_t merge_cnt = (uint64_t)(c + 1U);
        while ((merge_cnt & 1ULL) == 0ULL && stack_len > 0U &&
               !(c + 1U == total_chunks && stack_len == 1U)) {
            uint32_t m[16];
            memcpy(m, stack[--stack_len], 32U);
            memcpy(m + 8, cv, 32U);
            memcpy(cv, IV, 32U);
            sim_blake3_compress(cv, m, 0ULL, 64U, 4U /* PARENT */);
            merge_cnt >>= 1;
        }
        memcpy(stack[stack_len++], cv, 32U);
    }

    while (stack_len > 1U) {
        uint32_t m[16], cv[8];
        memcpy(m + 8, stack[--stack_len], 32U);
        memcpy(m, stack[--stack_len], 32U);
        memcpy(cv, IV, 32U);
        uint32_t flags = 4U | ((stack_len == 0U) ? 8U : 0U);
        sim_blake3_compress(cv, m, 0ULL, 64U, flags);
        memcpy(stack[stack_len++], cv, 32U);
    }
    memcpy(out, stack[0], 32U);
}

/* ============================================================================
 * 5. SHA-512 + GF(2^255 - 19) + Ed25519 Off-Curve & RFC 8032 SigVerify
 * ============================================================================ */

static inline uint64_t sim_rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64U - n));
}

static inline uint64_t sim_rd64_be(const uint8_t *p) {
    return ((uint64_t)sim_rd32_be(p) << 32) | (uint64_t)sim_rd32_be(p + 4);
}

typedef struct SimSha512 {
    uint64_t st[8];
    uint64_t len_lo;
    uint8_t  buf[128];
    size_t   used;
} SimSha512;

static void sim_sha512_block(uint64_t st[8], const uint8_t blk[128]) {
    static const uint64_t K512[80] = {
        0x428a2f98d728ae22ULL,0x7137449123ef65cdULL,0xb5c0fbcfec4d3b2fULL,0xe9b5dba58189dbbcULL,
        0x3956c25bf348b538ULL,0x59f111f1b605d019ULL,0x923f82a4af194f9bULL,0xab1c5ed5da6d8118ULL,
        0xd807aa98a3030242ULL,0x12835b0145706fbeULL,0x243185be4ee4b28cULL,0x550c7dc3d5ffb4e2ULL,
        0x72be5d74f27b896fULL,0x80deb1fe3b1696b1ULL,0x9bdc06a725c71235ULL,0xc19bf174cf692694ULL,
        0xe49b69c19ef14ad2ULL,0xefbe4786384f25e3ULL,0x0fc19dc68b8cd5b5ULL,0x240ca1cc77ac9c65ULL,
        0x2de92c6f592b0275ULL,0x4a7484aa6ea6e483ULL,0x5cb0a9dcbd41fbd4ULL,0x76f988da831153b5ULL,
        0x983e5152ee66dfabULL,0xa831c66d2db43210ULL,0xb00327c898fb213fULL,0xbf597fc7beef0ee4ULL,
        0xc6e00bf33da88fc2ULL,0xd5a79147930aa725ULL,0x06ca6351e003826fULL,0x142929670a0e6e70ULL,
        0x27b70a8546d22ffcULL,0x2e1b21385c26c926ULL,0x4d2c6dfc5ac42aedULL,0x53380d139d95b3dfULL,
        0x650a73548baf63deULL,0x766a0abb3c77b2a8ULL,0x81c2c92e47edaee6ULL,0x92722c851482353bULL,
        0xa2bfe8a14cf10364ULL,0xa81a664bbc423001ULL,0xc24b8b70d0f89791ULL,0xc76c51a30654be30ULL,
        0xd192e819d6ef5218ULL,0xd69906245565a910ULL,0xf40e35855771202aULL,0x106aa07032bbd1b8ULL,
        0x19a4c116b8d2d0c8ULL,0x1e376c085141ab53ULL,0x2748774cdf8eeb99ULL,0x34b0bcb5e19b48a8ULL,
        0x391c0cb3c5c95a63ULL,0x4ed8aa4ae3418acbULL,0x5b9cca4f7763e373ULL,0x682e6ff3d6b2b8a3ULL,
        0x748f82ee5defb2fcULL,0x78a5636f43172f60ULL,0x84c87814a1f0ab72ULL,0x8cc702081a6439ecULL,
        0x90befffa23631e28ULL,0xa4506cebde82bde9ULL,0xbef9a3f7b2c67915ULL,0xc67178f2e372532bULL,
        0xca273eceea26619cULL,0xd186b8c721c0c207ULL,0xeada7dd6cde0eb1eULL,0xf57d4f7fee6ed178ULL,
        0x06f067aa72176fbaULL,0x0a637dc5a2c898a6ULL,0x113f9804bef90daeULL,0x1b710b35131c471bULL,
        0x28db77f523047d84ULL,0x32caab7b40c72493ULL,0x3c9ebe0a15c9bebcULL,0x431d67c49c100d4cULL,
        0x4cc5d4becb3e42b6ULL,0x597f299cfc657e2aULL,0x5fcb6fab3ad6faecULL,0x6c44198c4a475817ULL
    };
    uint64_t w[80];
    for (int i = 0; i < 16; i++) w[i] = sim_rd64_be(blk + i * 8);
    for (int i = 16; i < 80; i++) {
        uint64_t s0 = sim_rotr64(w[i - 15], 1) ^ sim_rotr64(w[i - 15], 8) ^ (w[i - 15] >> 7);
        uint64_t s1 = sim_rotr64(w[i - 2], 19) ^ sim_rotr64(w[i - 2], 61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint64_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint64_t e = st[4], f = st[5], g = st[6], h = st[7];
    for (int i = 0; i < 80; i++) {
        uint64_t S1 = sim_rotr64(e, 14) ^ sim_rotr64(e, 18) ^ sim_rotr64(e, 41);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = h + S1 + ch + K512[i] + w[i];
        uint64_t S0 = sim_rotr64(a, 28) ^ sim_rotr64(a, 34) ^ sim_rotr64(a, 39);
        uint64_t mj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2 = S0 + mj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}

static void sim_sha512_init(SimSha512 *ctx) {
    ctx->st[0] = 0x6a09e667f3bcc908ULL; ctx->st[1] = 0xbb67ae8584caa73bULL;
    ctx->st[2] = 0x3c6ef372fe94f82bULL; ctx->st[3] = 0xa54ff53a5f1d36f1ULL;
    ctx->st[4] = 0x510e527fade682d1ULL; ctx->st[5] = 0x9b05688c2b3e6c1fULL;
    ctx->st[6] = 0x1f83d9abfb41bd6bULL; ctx->st[7] = 0x5be0cd19137e2179ULL;
    ctx->len_lo = 0ULL;
    ctx->used   = 0U;
}

static void sim_sha512_update(SimSha512 *ctx, const uint8_t *data, size_t len) {
    if (len == 0U) return;
    ctx->len_lo += (uint64_t)len;
    size_t off = 0U;
    if (ctx->used > 0U) {
        size_t take = 128U - ctx->used;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->used, data, take);
        ctx->used += take;
        off += take;
        if (ctx->used == 128U) {
            sim_sha512_block(ctx->st, ctx->buf);
            ctx->used = 0U;
        }
    }
    while (off + 128U <= len) {
        sim_sha512_block(ctx->st, data + off);
        off += 128U;
    }
    if (off < len) {
        memcpy(ctx->buf, data + off, len - off);
        ctx->used = len - off;
    }
}

static void sim_sha512_final(SimSha512 *ctx, uint8_t out[64]) {
    uint64_t bits = ctx->len_lo * 8ULL;
    ctx->buf[ctx->used++] = 0x80U;
    if (ctx->used > 112U) {
        memset(ctx->buf + ctx->used, 0, 128U - ctx->used);
        sim_sha512_block(ctx->st, ctx->buf);
        ctx->used = 0U;
    }
    memset(ctx->buf + ctx->used, 0, 120U - ctx->used);
    for (int i = 0; i < 8; i++) {
        ctx->buf[120 + i] = (uint8_t)(bits >> (56 - 8 * i));
    }
    sim_sha512_block(ctx->st, ctx->buf);
    for (int i = 0; i < 8; i++) {
        for (int b = 0; b < 8; b++) {
            out[i * 8 + b] = (uint8_t)(ctx->st[i] >> (56 - 8 * b));
        }
    }
}

/* 5x51-bit limb arithmetic modulo p = 2^255 - 19 */
typedef struct SimFe25519 { uint64_t v[5]; } SimFe25519;
#define SIM_FE_MASK51 ((1ULL << 51) - 1ULL)

static inline SimFe25519 sim_fe_zero(void) { SimFe25519 r = {{0,0,0,0,0}}; return r; }
static inline SimFe25519 sim_fe_one(void)  { SimFe25519 r = {{1,0,0,0,0}}; return r; }

static inline SimFe25519 sim_fe_add(SimFe25519 a, SimFe25519 b) {
    SimFe25519 r;
    uint64_t c = 0ULL;
    for (int i = 0; i < 5; i++) {
        uint64_t s = a.v[i] + b.v[i] + c;
        r.v[i] = s & SIM_FE_MASK51;
        c = s >> 51;
    }
    r.v[0] += c * 19ULL;
    c = r.v[0] >> 51; r.v[0] &= SIM_FE_MASK51;
    r.v[1] += c;
    return r;
}

static inline SimFe25519 sim_fe_sub(SimFe25519 a, SimFe25519 b) {
    static const uint64_t TWO_P[5] = {
        0xFFFFFFFFFFFDAULL, 0xFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFEULL,
        0xFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFEULL
    };
    SimFe25519 r;
    uint64_t c = 0ULL;
    for (int i = 0; i < 5; i++) {
        uint64_t s = (a.v[i] + TWO_P[i]) - b.v[i] + c;
        r.v[i] = s & SIM_FE_MASK51;
        c = s >> 51;
    }
    r.v[0] += c * 19ULL;
    c = r.v[0] >> 51; r.v[0] &= SIM_FE_MASK51;
    r.v[1] += c;
    return r;
}

static inline SimFe25519 sim_fe_mul(SimFe25519 a, SimFe25519 b) {
    __extension__ typedef unsigned __int128 u128;
    u128 t0 = (u128)a.v[0]*b.v[0] + 19ULL*((u128)a.v[1]*b.v[4] + (u128)a.v[2]*b.v[3] + (u128)a.v[3]*b.v[2] + (u128)a.v[4]*b.v[1]);
    u128 t1 = (u128)a.v[0]*b.v[1] + (u128)a.v[1]*b.v[0] + 19ULL*((u128)a.v[2]*b.v[4] + (u128)a.v[3]*b.v[3] + (u128)a.v[4]*b.v[2]);
    u128 t2 = (u128)a.v[0]*b.v[2] + (u128)a.v[1]*b.v[1] + (u128)a.v[2]*b.v[0] + 19ULL*((u128)a.v[3]*b.v[4] + (u128)a.v[4]*b.v[3]);
    u128 t3 = (u128)a.v[0]*b.v[3] + (u128)a.v[1]*b.v[2] + (u128)a.v[2]*b.v[1] + (u128)a.v[3]*b.v[0] + 19ULL*((u128)a.v[4]*b.v[4]);
    u128 t4 = (u128)a.v[0]*b.v[4] + (u128)a.v[1]*b.v[3] + (u128)a.v[2]*b.v[2] + (u128)a.v[3]*b.v[1] + (u128)a.v[4]*b.v[0];

    SimFe25519 r;
    r.v[0] = (uint64_t)t0 & SIM_FE_MASK51; t1 += t0 >> 51;
    r.v[1] = (uint64_t)t1 & SIM_FE_MASK51; t2 += t1 >> 51;
    r.v[2] = (uint64_t)t2 & SIM_FE_MASK51; t3 += t2 >> 51;
    r.v[3] = (uint64_t)t3 & SIM_FE_MASK51; t4 += t3 >> 51;
    r.v[4] = (uint64_t)t4 & SIM_FE_MASK51;
    uint64_t c = (uint64_t)(t4 >> 51) * 19ULL;
    c += r.v[0]; r.v[0] = c & SIM_FE_MASK51; c >>= 51;
    c += r.v[1]; r.v[1] = c & SIM_FE_MASK51; c >>= 51;
    r.v[2] += c;
    return r;
}

static inline SimFe25519 sim_fe_sq(SimFe25519 a) {
    __extension__ typedef unsigned __int128 u128;
    const uint64_t a0 = a.v[0], a1 = a.v[1], a2 = a.v[2], a3 = a.v[3], a4 = a.v[4];
    const uint64_t a3_19 = 19ULL * a3, a4_19 = 19ULL * a4;
    u128 t0 = (u128)a0*a0 + 2U*((u128)a1*a4_19 + (u128)a2*a3_19);
    u128 t1 = 2U*((u128)a0*a1 + (u128)a2*a4_19) + (u128)a3*a3_19;
    u128 t2 = 2U*((u128)a0*a2 + (u128)a3*a4_19) + (u128)a1*a1;
    u128 t3 = 2U*((u128)a0*a3 + (u128)a1*a2) + (u128)a4*a4_19;
    u128 t4 = 2U*((u128)a0*a4 + (u128)a1*a3) + (u128)a2*a2;

    SimFe25519 r;
    r.v[0] = (uint64_t)t0 & SIM_FE_MASK51; t1 += t0 >> 51;
    r.v[1] = (uint64_t)t1 & SIM_FE_MASK51; t2 += t1 >> 51;
    r.v[2] = (uint64_t)t2 & SIM_FE_MASK51; t3 += t2 >> 51;
    r.v[3] = (uint64_t)t3 & SIM_FE_MASK51; t4 += t3 >> 51;
    r.v[4] = (uint64_t)t4 & SIM_FE_MASK51;
    uint64_t c = (uint64_t)(t4 >> 51) * 19ULL;
    c += r.v[0]; r.v[0] = c & SIM_FE_MASK51; c >>= 51;
    c += r.v[1]; r.v[1] = c & SIM_FE_MASK51; c >>= 51;
    r.v[2] += c;
    return r;
}

static inline SimFe25519 sim_fe_sq_n(SimFe25519 a, int n) {
    for (int i = 0; i < n; i++) a = sim_fe_sq(a);
    return a;
}

static void sim_fe_to_bytes(SimFe25519 a, uint8_t out[32]) {
    /* Canonicalize modulo p = 2^255 - 19 */
    uint64_t c = 0ULL;
    for (int k = 0; k < 2; k++) {
        for (int i = 0; i < 5; i++) {
            a.v[i] += c;
            c = a.v[i] >> 51;
            a.v[i] &= SIM_FE_MASK51;
        }
        c *= 19ULL;
    }
    a.v[0] += c;
    uint64_t q = (a.v[0] + 19ULL) >> 51;
    for (int i = 1; i < 5; i++) q = (a.v[i] + q) >> 51;
    a.v[0] += q * 19ULL;
    c = 0ULL;
    for (int i = 0; i < 5; i++) {
        a.v[i] += c;
        c = a.v[i] >> 51;
        a.v[i] &= SIM_FE_MASK51;
    }
    uint64_t w0 = a.v[0] | (a.v[1] << 51);
    uint64_t w1 = (a.v[1] >> 13) | (a.v[2] << 38);
    uint64_t w2 = (a.v[2] >> 26) | (a.v[3] << 25);
    uint64_t w3 = (a.v[3] >> 39) | (a.v[4] << 12);
    memcpy(out + 0,  &w0, 8);
    memcpy(out + 8,  &w1, 8);
    memcpy(out + 16, &w2, 8);
    memcpy(out + 24, &w3, 8);
}

static int sim_fe_from_bytes_canonical(const uint8_t s[32], SimFe25519 *out, uint8_t *out_sign) {
    uint64_t w0 = sim_rd64_le(s + 0);
    uint64_t w1 = sim_rd64_le(s + 8);
    uint64_t w2 = sim_rd64_le(s + 16);
    uint64_t w3 = sim_rd64_le(s + 24);
    *out_sign = (uint8_t)((w3 >> 63) & 1ULL);
    w3 &= 0x7FFFFFFFFFFFFFFFULL;
    /* Reject non-canonical y >= 2^255 - 19 */
    if (w3 == 0x7FFFFFFFFFFFFFFFULL && w2 == UINT64_MAX && w1 == UINT64_MAX &&
        w0 >= 0xFFFFFFFFFFFFFFEDULL) {
        return 0;
    }
    out->v[0] = w0 & SIM_FE_MASK51;
    out->v[1] = ((w0 >> 51) | (w1 << 13)) & SIM_FE_MASK51;
    out->v[2] = ((w1 >> 38) | (w2 << 26)) & SIM_FE_MASK51;
    out->v[3] = ((w2 >> 25) | (w3 << 39)) & SIM_FE_MASK51;
    out->v[4] = (w3 >> 12) & SIM_FE_MASK51;
    return 1;
}

static SimFe25519 sim_fe_pow_p58(SimFe25519 z) {
    /* z^((p - 5) / 8) = z^(2^252 - 3): 251 squarings and 11 multiplications. */
    SimFe25519 z2      = sim_fe_sq(z);                               /* z^2          */
    SimFe25519 z9      = sim_fe_mul(z, sim_fe_sq_n(z2, 2));          /* z^9          */
    SimFe25519 z11     = sim_fe_mul(z2, z9);                         /* z^11         */
    SimFe25519 z_5_0   = sim_fe_mul(z9, sim_fe_sq(z11));             /* z^(2^5 - 1)  */
    SimFe25519 z_10_0  = sim_fe_mul(sim_fe_sq_n(z_5_0, 5), z_5_0);   /* z^(2^10 - 1) */
    SimFe25519 z_20_0  = sim_fe_mul(sim_fe_sq_n(z_10_0, 10), z_10_0);
    SimFe25519 z_40_0  = sim_fe_mul(sim_fe_sq_n(z_20_0, 20), z_20_0);
    SimFe25519 z_50_0  = sim_fe_mul(sim_fe_sq_n(z_40_0, 10), z_10_0);
    SimFe25519 z_100_0 = sim_fe_mul(sim_fe_sq_n(z_50_0, 50), z_50_0);
    SimFe25519 z_200_0 = sim_fe_mul(sim_fe_sq_n(z_100_0, 100), z_100_0);
    SimFe25519 z_250_0 = sim_fe_mul(sim_fe_sq_n(z_200_0, 50), z_50_0);
    return sim_fe_mul(sim_fe_sq_n(z_250_0, 2), z);                   /* z^(2^252 - 3) */
}

static inline int sim_fe_is_zero(SimFe25519 a) {
    uint8_t b[32];
    sim_fe_to_bytes(a, b);
    uint8_t acc = 0U;
    for (int i = 0; i < 32; i++) acc |= b[i];
    return acc == 0U;
}

static inline int sim_fe_eq(SimFe25519 a, SimFe25519 b) {
    return sim_fe_is_zero(sim_fe_sub(a, b));
}

typedef struct SimGe25519 {
    SimFe25519 X, Y, Z, T;
} SimGe25519;

/* Ed25519 curve constant d = -121665/121666 mod p */
static inline SimFe25519 sim_fe_d(void) {
    static const uint8_t D_BYTES[32] = {
        0xa3,0x78,0x59,0x13,0xca,0x4d,0xeb,0x75,0xab,0xd8,0x41,0x41,0x4d,0x0a,0x70,0x00,
        0x98,0xe8,0x79,0x77,0x79,0x40,0xc7,0x8c,0x73,0xfe,0x6f,0x2b,0xee,0x6c,0x03,0x52
    };
    SimFe25519 d; uint8_t s = 0;
    (void)sim_fe_from_bytes_canonical(D_BYTES, &d, &s);
    return d;
}

static inline SimFe25519 sim_fe_sqrtm1(void) {
    static const uint8_t I_BYTES[32] = {
        0xb0,0xa0,0x0e,0x4a,0x27,0x1b,0xee,0xc4,0x78,0xe4,0x2f,0xad,0x06,0x18,0x43,0x2f,
        0xa7,0xd7,0xfb,0x3d,0x99,0x00,0x4d,0x2b,0x0b,0xdf,0xc1,0x4f,0x80,0x24,0x83,0x2b
    };
    SimFe25519 iv; uint8_t s = 0;
    (void)sim_fe_from_bytes_canonical(I_BYTES, &iv, &s);
    return iv;
}

/* Decompress 32-byte Ed25519 point: returns 1 if ON curve, 0 if OFF curve. */
static int sim_ed25519_decompress(const uint8_t bytes[32], SimGe25519 *out_pt) {
    SimFe25519 y;
    uint8_t x_sign = 0U;
    if (!sim_fe_from_bytes_canonical(bytes, &y, &x_sign)) return 0;

    SimFe25519 y2 = sim_fe_sq(y);
    SimFe25519 u  = sim_fe_sub(y2, sim_fe_one());                         /* y^2 - 1 */
    SimFe25519 v  = sim_fe_add(sim_fe_mul(sim_fe_d(), y2), sim_fe_one()); /* d*y^2 + 1 */

    /* Candidate root x = u * v^3 * (u * v^7)^((p - 5)/8) */
    SimFe25519 v2  = sim_fe_sq(v);
    SimFe25519 v3  = sim_fe_mul(v2, v);
    SimFe25519 v7  = sim_fe_mul(sim_fe_sq(v3), v);
    SimFe25519 uv7 = sim_fe_mul(u, v7);
    SimFe25519 x   = sim_fe_mul(sim_fe_mul(u, v3), sim_fe_pow_p58(uv7));

    SimFe25519 vx2 = sim_fe_mul(v, sim_fe_sq(x));
    if (!sim_fe_eq(vx2, u)) {
        if (sim_fe_eq(vx2, sim_fe_sub(sim_fe_zero(), u))) {
            x = sim_fe_mul(x, sim_fe_sqrtm1());
        } else {
            return 0; /* Off curve! */
        }
    }
    if (sim_fe_is_zero(x) && x_sign == 1U) {
        return 0; /* x == 0 with sign bit 1 is invalid encoding -> off curve */
    }
    uint8_t xb[32];
    sim_fe_to_bytes(x, xb);
    if ((xb[0] & 1U) != x_sign) {
        x = sim_fe_sub(sim_fe_zero(), x);
    }
    if (out_pt) {
        out_pt->X = x;
        out_pt->Y = y;
        out_pt->Z = sim_fe_one();
        out_pt->T = sim_fe_mul(x, y);
    }
    return 1;
}

static inline int sim_ed25519_is_off_curve(const uint8_t bytes[32]) {
    return !sim_ed25519_decompress(bytes, NULL);
}

static SimGe25519 sim_ge_add(SimGe25519 p, SimGe25519 q) {
    SimFe25519 two_d = sim_fe_add(sim_fe_d(), sim_fe_d());
    SimFe25519 A = sim_fe_mul(sim_fe_sub(p.Y, p.X), sim_fe_sub(q.Y, q.X));
    SimFe25519 B = sim_fe_mul(sim_fe_add(p.Y, p.X), sim_fe_add(q.Y, q.X));
    SimFe25519 C = sim_fe_mul(sim_fe_mul(p.T, two_d), q.T);
    SimFe25519 D = sim_fe_mul(sim_fe_add(p.Z, p.Z), q.Z);
    SimFe25519 E = sim_fe_sub(B, A);
    SimFe25519 F = sim_fe_sub(D, C);
    SimFe25519 G = sim_fe_add(D, C);
    SimFe25519 H = sim_fe_add(B, A);
    SimGe25519 r;
    r.X = sim_fe_mul(E, F);
    r.Y = sim_fe_mul(G, H);
    r.T = sim_fe_mul(E, H);
    r.Z = sim_fe_mul(F, G);
    return r;
}

static SimGe25519 sim_ge_scalarmult(SimGe25519 base, const uint8_t scalar_le[32], size_t nbytes) {
    SimGe25519 acc = { sim_fe_zero(), sim_fe_one(), sim_fe_one(), sim_fe_zero() };
    SimGe25519 cur = base;
    for (size_t i = 0; i < nbytes * 8U; i++) {
        if ((scalar_le[i >> 3] >> (i & 7U)) & 1U) {
            acc = sim_ge_add(acc, cur);
        }
        cur = sim_ge_add(cur, cur);
    }
    return acc;
}

/* s < 2^252 + 27742317777372353535851937790883648493 */
static int sim_sc_is_canonical(const uint8_t s[32]) {
    static const uint64_t L[4] = { 0x5812631a5cf5d3edULL, 0x14def9dea2f79cd6ULL, 0ULL, 0x1000000000000000ULL };
    for (int i = 3; i >= 0; i--) {
        const uint64_t w = sim_rd64_le(s + 8 * i);
        if (w != L[i]) return w < L[i];
    }
    return 0;
}

/* Decompression as curve25519-dalek does it for the curve syscalls: y is reduced modulo p, and the
 * sign bit of a point with x = 0 is ignored. */
static int sim_ed25519_decompress_any(const uint8_t bytes[32], SimGe25519 *out) {
    uint8_t b[32];
    memcpy(b, bytes, 32U);
    if (sim_ed25519_decompress(b, out)) return 1;
    int high = (b[31] & 0x7FU) == 0x7FU && b[0] >= 0xEDU;
    for (int i = 1; i < 31; i++) high = high && b[i] == 0xFFU;
    if (high) {                                     /* p <= y < 2^255: y - p is 0 .. 18 */
        const uint8_t low = (uint8_t)(b[0] - 0xEDU), sign = b[31] & 0x80U;
        memset(b, 0, 32U);
        b[0]  = low;
        b[31] = sign;
        if (sim_ed25519_decompress(b, out)) return 1;
    }
    if ((b[31] & 0x80U) == 0U) return 0;
    b[31] &= 0x7FU;
    return sim_ed25519_decompress(b, out) && sim_fe_is_zero(out->X);
}

static void sim_ge_compress(SimGe25519 p, uint8_t out[32]) {
    /* 1/Z = Z^(q - 2) = (Z^((q - 5)/8))^8 * Z^3 */
    SimFe25519 zi = sim_fe_mul(sim_fe_sq_n(sim_fe_pow_p58(p.Z), 3), sim_fe_mul(sim_fe_sq(p.Z), p.Z));
    uint8_t x[32];
    sim_fe_to_bytes(sim_fe_mul(p.X, zi), x);
    sim_fe_to_bytes(sim_fe_mul(p.Y, zi), out);
    out[31] |= (uint8_t)((x[0] & 1U) << 7);
}

/* Full RFC 8032 Ed25519 signature verification (`[S]B == R + [H(R || A || M)]A`). */
static int sim_ed25519_verify(const uint8_t sig[64],
                              const uint8_t pubkey[32],
                              const uint8_t *msg,
                              size_t msg_len) {
    /* Reject non-canonical S >= L = 2^252 + 27742317777372353535851937790883648493 */
    static const uint8_t L[32] = {
        0xed,0xd3,0xf5,0x5c,0x1a,0x63,0x12,0x58,0xd6,0x9c,0xf7,0xa2,0xde,0xf9,0xde,0x14,
        0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x10
    };
    int ge_l = 1;
    for (int i = 31; i >= 0; i--) {
        if (sig[32 + i] < L[i]) { ge_l = 0; break; }
        if (sig[32 + i] > L[i]) { ge_l = 1; break; }
    }
    if (ge_l) return 0;

    SimGe25519 A_pt, R_pt, B_pt;
    if (!sim_ed25519_decompress(pubkey, &A_pt)) return 0;
    if (!sim_ed25519_decompress(sig, &R_pt)) return 0;

    /* Basepoint B has y = 4/5 mod p (encoded little-endian: 0x58, 0x66 x 30, 0x66) */
    static const uint8_t B_BYTES[32] = {
        0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,
        0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66
    };
    if (!sim_ed25519_decompress(B_BYTES, &B_pt)) return 0;

    SimSha512 h;
    uint8_t k_wide[64];
    sim_sha512_init(&h);
    sim_sha512_update(&h, sig, 32U);
    sim_sha512_update(&h, pubkey, 32U);
    sim_sha512_update(&h, msg, msg_len);
    sim_sha512_final(&h, k_wide);

    /* Cofactor-multiplied check `[8*S]B == [8]R + [8*k]A` matches RFC 8032 strictly */
    SimGe25519 lhs = sim_ge_scalarmult(B_pt, sig + 32, 32U);
    SimGe25519 rhs = sim_ge_add(R_pt, sim_ge_scalarmult(A_pt, k_wide, 64U));
    for (int c = 0; c < 3; c++) {
        lhs = sim_ge_add(lhs, lhs);
        rhs = sim_ge_add(rhs, rhs);
    }
    return sim_fe_eq(sim_fe_mul(lhs.X, rhs.Z), sim_fe_mul(rhs.X, lhs.Z)) &&
           sim_fe_eq(sim_fe_mul(lhs.Y, rhs.Z), sim_fe_mul(rhs.Y, lhs.Z));
}

#endif /* TRJITT_SIM_CRYPTO_H */
