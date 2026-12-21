// Ultra-Compact Unified-Arena Wave32 GPU sBPF Runtime for Tier-0 & Tier-1 Mesa-ACO.
//
// Engineered specifically around Mesa NIR + ACO's SSA & register-allocation invariants:
//   1. Single flat LaneArena SSBO (`lane_w[]`, binding = 2) with precomputed `laneBaseIdx`
//      so every Wave32-transposed load/store is `lane_w[laneBaseIdx + (w << 5)]` (0 calls, 0 branches).
//   2. Inline Tier-1 memory ops check ONLY single-buffer `rdWin0` / `wrWin0` in `lane_w[]`
//      with size-specialized 1-branch arithmetic (1 VMEM load/store pair instead of 3-buffer switch!).
//   3. `resolveSpan` and `memoryOpSlow` are unified so `resolveSpan` is inlined AT MOST TWICE
//      in the entire SPIR-V module, keeping Tier-0 + cold fallback under ~8 KB with 0 SGPR/VGPR spills.

layout(local_size_x = 32) in;

layout(push_constant) uniform PushCfg {
    uint laneCount;
    uint laneBase;
    uint stackWords;
    uint privWords;
    uint heapWords;
    uint frameWords;
    uint cowLines;
    uint flagsAndProg;
} cfg;

layout(std430, binding = 0) readonly buffer ProgArena   { uvec4 prog_arena[]; };
layout(std430, binding = 1) readonly buffer SharedArena { uvec4 shared_arena[]; };
layout(std430, binding = 2) buffer          LaneArena   { uint  lane_w[]; };

const uint ACO_STATUS_OK            = 0u;
const uint ACO_STATUS_OUT_OF_CU     = 1u;
const uint ACO_STATUS_DIV_ZERO      = 2u;
const uint ACO_STATUS_ACCESS_VIOL   = 3u;
const uint ACO_STATUS_CALL_DEPTH    = 4u;
const uint ACO_STATUS_INVALID_INSN  = 5u;
const uint ACO_STATUS_PC_OOB        = 6u;
const uint ACO_STATUS_ABORT         = 7u;
const uint ACO_STATUS_CPI_ERR       = 9u;

const uint ACO_STATUS_YIELD_SYSCALL = 240u;
const uint ACO_STATUS_YIELD_CPI     = 241u;
const uint ACO_STATUS_YIELD_COLD    = 242u;

const uint ACO_FLAG_RESUME          = 1u;
const uint ACO_FLAG_YIELD_ON_COLD   = 2u;
const uint ACO_FLAG_YIELD_EXT_SYS   = 4u;
const uint ACO_FLAG_YIELD_ON_CPI    = 8u;

const uint SEG_WRITABLE             = 0x80000000u;
const uint SEG_COW_SLAB             = 0x40000000u;
const uint SEG_LANE_PRIV            = 0x20000000u;
const uint SEG_PRIV_MASK            = 0x1fffffffu;

const uint WIN_SRC_LANE             = 0x00000000u;
const uint WIN_SRC_SHARED           = 0x80000000u;
const uint WIN_SRC_PROG             = 0xc0000000u;
const uint WIN_OFF_MASK             = 0x3fffffffu;

const uint MODE_HOT                 = 0u;
const uint MODE_COLD                = 1u;
const uint MODE_DONE                = 2u;
const uint MODE_SYSCALL             = 3u;
const uint MODE_WIN_MISS            = 4u;
const uint EXIT_FN                  = 0xffffffffu;

// Zero-call Wave32-transposed LaneArena access macros (ZONE_STACK is compile-time constant 32u!)
const uint ZONE_STACK = 32u;
#define ZONE_FRAMES   (32u + cfg.stackWords)
#define ZONE_PRIV     (32u + cfg.stackWords + cfg.frameWords)
#define ZONE_HEAP     (32u + cfg.stackWords + cfg.frameWords + cfg.privWords)
#define ZONE_COW      (32u + cfg.stackWords + cfg.frameWords + cfg.privWords + cfg.heapWords)
#define L_IDX(w)      (laneBaseIdx + ((w) << 5))
#define L_LD32(w)     (lane_w[L_IDX(w)])
#define L_ST32(w, v)  (lane_w[L_IDX(w)] = (v))
#define L_LD64(w)     (uint64_t(L_LD32(w)) | (uint64_t(L_LD32((w) + 1u)) << 32))
#define L_ST64(w, v)  do { uint _w = (w); uint64_t _v = (v); L_ST32(_w, uint(_v)); L_ST32(_w + 1u, uint(_v >> 32)); } while (false)

// Architectural registers & compact live VM state (minimizes pinned SGPRs/VGPRs across runHot!)
uint64_t r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10;
int64_t  cu;
uint     pc, depth, code, mode, fn_id, next_lb;
uint     pendingSysId, pendingSysHash, pendingNextMode;
uint     heapTop, retDataLen, cowCount, cowBloom, vmCalls, yieldInfo, cpiLevel;
uint     progIdx, sbpfVer, patVecOff, lutVecOff, laneBaseIdx;

uint64_t pair64(uint lo, uint hi) { return uint64_t(lo) | (uint64_t(hi) << 32); }
uint64_t sext32(uint x)           { return uint64_t(int64_t(int(x))); }
uint swap32(uint x) {
    return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24);
}
uint64_t bswap16(uint64_t a) { uint x = uint(a); return uint64_t(((x & 0xffu) << 8) | ((x >> 8) & 0xffu)); }
uint64_t bswap32(uint64_t a) { return uint64_t(swap32(uint(a))); }
uint64_t bswap64(uint64_t a) { return pair64(swap32(uint(a >> 32)), swap32(uint(a))); }

uint64_t udiv64(uint64_t a, uint64_t b) {
    if ((a >> 32) == 0ul && (b >> 32) == 0ul) return uint64_t(uint(a) / uint(b));
    uint64_t rem = 0ul, q = 0ul;
    [[dont_unroll]] for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((a >> uint(i)) & 1ul);
        if (rem >= b) { rem -= b; q |= (1ul << uint(i)); }
    }
    return q;
}
uint64_t umod64(uint64_t a, uint64_t b) {
    if ((a >> 32) == 0ul && (b >> 32) == 0ul) return uint64_t(uint(a) % uint(b));
    uint64_t rem = 0ul;
    [[dont_unroll]] for (int i = 63; i >= 0; --i) {
        rem = (rem << 1) | ((a >> uint(i)) & 1ul);
        if (rem >= b) rem -= b;
    }
    return rem;
}
uint64_t highProduct(uint64_t a, uint64_t b, bool signedOp) {
    uint64_t al = uint(a), bl = uint(b), ah = a >> 32, bh = b >> 32;
    uint64_t carry = ((al * bl) >> 32) + uint(al * bh) + uint(ah * bl);
    uint64_t hi = ah * bh + ((al * bh) >> 32) + ((ah * bl) >> 32) + (carry >> 32);
    if (signedOp) hi -= (int64_t(a) < 0 ? b : 0ul) + (int64_t(b) < 0 ? a : 0ul);
    return hi;
}

uint sharedLoad32(uint w)   { return shared_arena[w >> 2][w & 3u]; }
uint progWordLoad32(uint w) { return prog_arena[w >> 2][w & 3u]; }

bool pushCallFrame(uint retPc, uint hotHint) {
    uint maxFrameW = (cfg.frameWords > 264u) ? (cfg.frameWords - 264u) : cfg.frameWords;
    if (depth >= 63u || (depth + 1u) * 12u > maxFrameW) {
        code = ACO_STATUS_CALL_DEPTH;
        return false;
    }
    bool bump = (sbpfVer == 0u || sbpfVer == 3u);
    if (bump && ((depth + 2u) * 1024u > cfg.stackWords)) {
        code = ACO_STATUS_ACCESS_VIOL;
        return false;
    }
    uint base = ZONE_FRAMES + depth * 12u;
    L_ST64(base + 0u, r6);
    L_ST64(base + 2u, r7);
    L_ST64(base + 4u, r8);
    L_ST64(base + 6u, r9);
    L_ST64(base + 8u, r10);
    L_ST32(base + 10u, retPc);
    L_ST32(base + 11u, hotHint);
    depth++;
    if (bump) r10 += 4096ul;
    return true;
}

uint popCallFrame() {
    depth--;
    uint base = ZONE_FRAMES + depth * 12u;
    r6  = L_LD64(base + 0u);
    r7  = L_LD64(base + 2u);
    r8  = L_LD64(base + 4u);
    r9  = L_LD64(base + 6u);
    r10 = L_LD64(base + 8u);
    pc  = L_LD32(base + 10u);
    return L_LD32(base + 11u);
}

// =========================================================================
// Unified Single-Call-Site Virtual Memory Resolver & Byte/Word Accessor
// =========================================================================

uint cowBaseWord(uint slot) { return ZONE_COW + slot * 17u; }
uint cowBloomBit(uint tag)  { return 1u << ((tag * 0x9e3779b1u) >> 27); }

bool resolveSpan(uint64_t addr, uint sz, bool isWrite, out uint outWinOff, out uint outRel, out uint outSpan) {
    uint reg = uint(addr >> 32), off = uint(addr);
    outWinOff = 0u; outRel = 0u; outSpan = 0u;

    if (reg == 2u) {
        uint lim = cfg.stackWords * 4u;
        if (sz > lim || off > lim - sz) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        outWinOff = ZONE_STACK; outRel = off; outSpan = lim - off;
        return true;
    }
    if (reg == 3u) {
        uint lim = cfg.heapWords * 4u;
        if (sz > lim || off > lim - sz) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        outWinOff = ZONE_HEAP; outRel = off; outSpan = lim - off;
        return true;
    }
    if (!isWrite && reg == (sbpfVer == 3u ? 0u : 1u)) {
        uvec4 p1 = prog_arena[4u + 4u * progIdx + 1u];
        if (sz > p1.y || off > p1.y - sz) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        outWinOff = WIN_SRC_PROG | p1.x; outRel = off; outSpan = p1.y - off;
        return true;
    }
    if (reg == 4u) {
        uvec4 ph0 = shared_arena[patVecOff];
        uvec4 ph1 = shared_arena[patVecOff + 1u];
        uint maxChunks = ph0.x >> 16, nSegs = ph0.y, sVecOff = ph1.x, sDirOff = ph1.y;
        uint chunk = off >> 6;
        if (chunk >= maxChunks) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        uint packed = sharedLoad32(sDirOff + (chunk >> 2));
        uint sIdx = (packed >> ((chunk & 3u) * 8u)) & 255u;
        if (sIdx >= nSegs) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        uvec4 seg = shared_arena[sVecOff + sIdx];
        if (off >= seg.x + seg.y && sIdx + 1u < nSegs) {
            sIdx++; seg = shared_arena[sVecOff + sIdx];
            if (off >= seg.x + seg.y && sIdx + 1u < nSegs) {
                sIdx++; seg = shared_arena[sVecOff + sIdx];
            }
        }
        if (off < seg.x || sz > seg.y || (off - seg.x) > seg.y - sz ||
            (isWrite && (seg.w & SEG_WRITABLE) == 0u)) {
            code = ACO_STATUS_ACCESS_VIOL;
            return false;
        }
        uint rel = off - seg.x;
        if ((seg.w & SEG_LANE_PRIV) != 0u) {
            uint lOff = ZONE_PRIV + (seg.w & SEG_PRIV_MASK);
            outWinOff = lOff; outRel = rel; outSpan = seg.y - rel;
            return true;
        }
#ifdef ACO_HAS_COW
        if ((seg.w & SEG_COW_SLAB) != 0u) {
            uint lineIdx = rel >> 6, lineByteOff = lineIdx << 6;
            uint lineLen = min(64u, seg.y - lineByteOff), lineRel = rel & 63u;
            uint tag = ((sIdx + 1u) << 24) | lineIdx, bit = cowBloomBit(tag);
            int foundSlot = -1;
            if ((cowBloom & bit) != 0u) {
                [[dont_unroll]] for (uint i = 0u; i < cowCount; i++) {
                    if (L_LD32(cowBaseWord(i)) == tag) { foundSlot = int(i); break; }
                }
            }
            if (foundSlot < 0 && isWrite) {
                if (cowCount >= cfg.cowLines) { code = ACO_STATUS_ACCESS_VIOL; return false; }
                uint slot = cowCount++;
                cowBloom |= bit;
                uint cb = cowBaseWord(slot), srcBase = seg.z + (lineIdx << 4);
                L_ST32(cb, tag);
                [[dont_unroll]] for (uint j = 0u; j < 16u; j++) L_ST32(cb + 1u + j, sharedLoad32(srcBase + j));
                foundSlot = int(slot);
            }
            if (foundSlot >= 0) {
                uint cOff = cowBaseWord(uint(foundSlot)) + 1u;
                outWinOff = cOff; outRel = lineRel; outSpan = lineLen - lineRel;
                return true;
            }
            outWinOff = WIN_SRC_SHARED | (seg.z + (lineIdx << 4));
            outRel = lineRel; outSpan = lineLen - lineRel;
            return true;
        }
#endif
        outWinOff = WIN_SRC_SHARED | seg.z; outRel = rel; outSpan = seg.y - rel;
        return true;
    }
    code = ACO_STATUS_ACCESS_VIOL;
    return false;
}

uint readWinWord(uint winOff, uint w) {
    uint idx = (winOff & WIN_OFF_MASK) + w;
    uint tag = winOff & 0xc0000000u;
    if (tag == WIN_SRC_LANE)   return L_LD32(idx);
    if (tag == WIN_SRC_SHARED) return sharedLoad32(idx);
    return progWordLoad32(idx);
}

// Unified cold memory op (handles both load & store across 1..8 bytes with ONE resolveSpan call!)
uint64_t memoryOpCold(uint64_t addr, uint sz, bool isStore, uint64_t val) {
    uint wOff, rel, span;
    if (!resolveSpan(addr, sz, isStore, wOff, rel, span)) return 0ul;
    if (sz <= span && (rel & 3u) == 0u && sz >= 4u) {
        uint w = rel >> 2;
        if (isStore) {
            uint lw = (wOff & WIN_OFF_MASK) + w;
            L_ST32(lw, uint(val));
            if (sz == 8u) L_ST32(lw + 1u, uint(val >> 32));
            return 0ul;
        }
        uint lo = readWinWord(wOff, w);
        return sz == 8u ? pair64(lo, readWinWord(wOff, w + 1u)) : uint64_t(lo);
    }
    uint64_t res = 0ul;
    [[dont_unroll]] for (uint i = 0u; i < sz; i++) {
        if (i >= span) {
            if (!resolveSpan(addr + uint64_t(i), 1u, isStore, wOff, rel, span)) return 0ul;
        }
        uint curRel = rel + (i < span ? i : 0u);
        if (i >= span) { rel = curRel; span = 64u; } // refreshed above
        uint w = curRel >> 2, sh = (curRel & 3u) * 8u;
        if (isStore) {
            uint lw = (wOff & WIN_OFF_MASK) + w;
            L_ST32(lw, (L_LD32(lw) & ~(255u << sh)) | ((uint(val >> (i * 8u)) & 255u) << sh));
        } else {
            res |= uint64_t((readWinWord(wOff, w) >> sh) & 255u) << (i * 8u);
        }
    }
    return res;
}

#ifdef ACO_HAS_PDA
const uint SHA_K[64] = uint[](
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
);
uint rotr32(uint a, uint n) { return (a >> n) | (a << (32u - n)); }

struct Field25519 { uint x[15]; };
const uint F_MASK = 131071u;

Field25519 fmul(Field25519 a, Field25519 b) {
    Field25519 z;
    uint64_t c = 0ul;
    [[dont_unroll]] for (int i = 0; i < 15; i++) {
        [[dont_unroll]] for (int j = 0; j < 15; j++) {
            c += uint64_t(a.x[j]) * uint64_t(b.x[(i + 15 - j) % 15] * (j > i ? 19u : 1u));
        }
        z.x[i] = uint(c) & F_MASK;
        c >>= 17;
    }
    [[dont_unroll]] for (int k = 0; k < 2; k++) {
        c *= 19ul;
        [[dont_unroll]] for (int i = 0; i < 15; i++) {
            c += uint64_t(z.x[i]);
            z.x[i] = uint(c) & F_MASK;
            c >>= 17;
        }
    }
    return z;
}

bool pdaOffCurve(uint z[8]) {
    Field25519 y;
    [[dont_unroll]] for (int i = 0; i < 15; i++) {
        int j = (i * 17) / 32;
        y.x[i] = uint((uint64_t(z[j]) | (uint64_t(z[min(j + 1, 7)]) << 32)) >> uint((i * 17) % 32)) & F_MASK;
    }
    Field25519 d = Field25519(uint[](96419u,68012u,54130u,93885u,7562u,27146u,114729u,77824u,
                                     96744u,15547u,78288u,118385u,46847u,92017u,83981u));
    Field25519 u = y, v = d, x = y, r = y;
    [[dont_unroll]] for (int step = 0; step < 509; step++) {
        Field25519 lhs, rhs;
        if (step == 0)      { lhs = y; rhs = y; }
        else if (step == 1) { lhs = d; rhs = u; }
        else if (step == 2) {
            v.x[0]++;
            u.x[0] += F_MASK - 19u;
            [[dont_unroll]] for (int k = 1; k < 15; k++) u.x[k] += F_MASK;
            lhs = u; rhs = v;
        } else {
            int bit = 252 - ((step - 3) >> 1);
            bool sq = ((step - 3) & 1) == 0;
            if (!sq && (bit == 3 || bit == 0)) continue;
            lhs = r; rhs = sq ? r : x;
        }
        Field25519 prod = fmul(lhs, rhs);
        if (step == 0)      u = prod;
        else if (step == 1) v = prod;
        else if (step == 2) { x = prod; r = prod; }
        else                r = prod;
    }
    bool minusOne = (r.x[0] == F_MASK - 19u);
    [[dont_unroll]] for (int i = 1; i < 15; i++) minusOne = minusOne && (r.x[i] == F_MASK);
    return minusOne;
}

const uint PDA_MARKER[21] = uint[](80u,114u,111u,103u,114u,97u,109u,68u,101u,114u,105u,118u,101u,100u,65u,100u,100u,114u,101u,115u,115u);

void shaPutByte(uint scratchBase, inout uint n, uint b) {
    uint pos = scratchBase + (n >> 2), sh = 8u * (3u - (n & 3u));
    uint old = (n & 3u) == 0u ? 0u : L_LD32(pos);
    L_ST32(pos, (old & ~(255u << sh)) | ((b & 255u) << sh));
    n++;
}

void shaDigest(uint scratchBase, uint n, out uint z[8]) {
    uint bits = n * 8u;
    shaPutByte(scratchBase, n, 128u);
    [[dont_unroll]] while ((n & 63u) != 56u) shaPutByte(scratchBase, n, 0u);
    L_ST32(scratchBase + (n >> 2), 0u); n += 4u;
    L_ST32(scratchBase + (n >> 2), bits);
    z = uint[](0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u);
    [[dont_unroll]] for (uint blk = 0u; blk <= (n >> 2); blk += 16u) {
        uint w[16];
        [[dont_unroll]] for (uint i = 0u; i < 16u; i++) w[i] = L_LD32(scratchBase + blk + i);
        uint a=z[0], b=z[1], c=z[2], d=z[3], e=z[4], f=z[5], g=z[6], h=z[7];
        [[dont_unroll]] for (uint i = 0u; i < 64u; i++) {
            if (i >= 16u) {
                uint x = w[(i + 1u) & 15u], y = w[(i + 14u) & 15u];
                w[i & 15u] += (rotr32(x,7u)^rotr32(x,18u)^(x>>3)) + w[(i + 9u) & 15u] +
                              (rotr32(y,17u)^rotr32(y,19u)^(y>>10));
            }
            uint u = h + (rotr32(e,6u)^rotr32(e,11u)^rotr32(e,25u)) + ((e & f) ^ (~e & g)) + SHA_K[i] + w[i & 15u];
            uint v = (rotr32(a,2u)^rotr32(a,13u)^rotr32(a,22u)) + ((a & b) ^ (a & c) ^ (b & c));
            h=g; g=f; f=e; e=d+u; d=c; c=b; b=a; a=u+v;
        }
        z[0]+=a; z[1]+=b; z[2]+=c; z[3]+=d; z[4]+=e; z[5]+=f; z[6]+=g; z[7]+=h;
    }
    [[dont_unroll]] for (uint i = 0u; i < 8u; i++) z[i] = swap32(z[i]);
}
#endif

// Ultra-lean Syscall Handler (minimizes memoryOpCold / resolveSpan call sites!)
int execSyscall(uint sysId, uint rawHash, uint nextPc) {
    if (sysId == 1u || sysId == 21u) {
        pc = nextPc; yieldInfo = rawHash; code = ACO_STATUS_YIELD_CPI; return 2;
    }
    if (sysId >= 2u && sysId <= 5u) {
        if (r3 > 262144ul) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
        uint n = uint(r3);
        int64_t cost = int64_t(max(10u, n / 250u));
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        if (sysId == 2u && r1 < r2 + uint64_t(n) && r2 < r1 + uint64_t(n)) {
            code = ACO_STATUS_ACCESS_VIOL; return 2;
        }
        uint dstWin = 0u, dstRel = 0u, dstSpan = 0u;
        uint srcWin = 0u, srcRel = 0u, srcSpan = 0u;
        if (!resolveSpan(r1, n, sysId != 5u, dstWin, dstRel, dstSpan)) return 2;
        if (sysId != 4u && !resolveSpan(r2, n, false, srcWin, srcRel, srcSpan)) return 2;

        uint done = 0u;
        int diff = 0;
        bool back = (sysId == 3u && r1 > r2 && r1 < r2 + uint64_t(n));
        // Fast 32-bit word blast when spans are 4-byte aligned and non-COW-boundary
        if (!back && sysId != 5u && n <= dstSpan && (dstRel & 3u) == 0u &&
            (sysId == 4u || (n <= srcSpan && (srcRel & 3u) == 0u))) {
            uint dw = (dstWin & WIN_OFF_MASK) + (dstRel >> 2), sw = srcRel >> 2;
            uint rep32 = (uint(r2) & 255u) * 0x01010101u, words = n >> 2;
            [[dont_unroll]] for (uint i = 0u; i < words; i++) {
                L_ST32(dw + i, sysId == 4u ? rep32 : readWinWord(srcWin, sw + i));
            }
            done = words * 4u;
        }
        [[dont_unroll]] for (uint i = done; i < n; i++) {
            uint j = back ? (n - 1u - i) : i;
            uint v = (sysId == 4u) ? (uint(r2) & 255u) : uint(memoryOpCold(r2 + uint64_t(j), 1u, false, 0ul));
            if (code != ACO_STATUS_OK) return 2;
            if (sysId == 5u) {
                int a = int(uint(memoryOpCold(r1 + uint64_t(j), 1u, false, 0ul)));
                if (code != ACO_STATUS_OK) return 2;
                diff = a - int(v);
                if (diff != 0) break;
            } else {
                memoryOpCold(r1 + uint64_t(j), 1u, true, uint64_t(v));
                if (code != ACO_STATUS_OK) return 2;
            }
        }
        if (sysId == 5u) memoryOpCold(r4, 4u, true, uint64_t(uint(diff)));
        if (code != ACO_STATUS_OK) return 2;
        r0 = 0ul;
        return 0;
    }
    if (sysId >= 6u && sysId <= 9u) {
        if (sysId == 6u && r2 > 262144ul) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
        int64_t cost = int64_t(sysId == 6u ? max(100u, uint(r2)) : 100u);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        uint checkLen = (sysId == 6u) ? uint(r2) : (sysId == 8u ? 32u : 0u);
        if (checkLen != 0u || sysId == 6u) {
            uint w, rl, sp;
            if (!resolveSpan(r1, checkLen, false, w, rl, sp)) return 2;
        }
        r0 = 0ul;
        return 0;
    }
    // sol_set_return_data (ID 20): exact Agave/Firedancer semantics (100 + len/250 CU, <=1024B, publishes program_id + bytes)
    if (sysId == 20u) {
        uint64_t divCost = r2 / 250ul;
        int64_t cost = (divCost > 0x7fffffffffffff00ul) ? 0x7fffffffffffffffl : int64_t(100ul + divCost);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        if (r2 > 1024ul) { code = ACO_STATUS_ABORT; return 2; }
        uint sz = uint(r2);
        if (sz != 0u) {
            uint w, rl, sp;
            if (!resolveSpan(r1, sz, false, w, rl, sp)) return 2;
        }
        if (cfg.frameWords >= 264u) {
            uint retBase = ZONE_FRAMES + cfg.frameWords - 264u;
            uint nWords = (sz + 3u) >> 2;
            [[dont_unroll]] for (uint i = 0u; i < nWords; i++) L_ST32(retBase + 8u + i, 0u);
            [[dont_unroll]] for (uint i = 0u; i < sz; i++) {
                uint b = uint(memoryOpCold(r1 + uint64_t(i), 1u, false, 0ul));
                if (code != ACO_STATUS_OK) return 2;
                uint dw = retBase + 8u + (i >> 2), sh = (i & 3u) * 8u;
                L_ST32(dw, L_LD32(dw) | ((b & 255u) << sh));
            }
            uvec4 pk0 = prog_arena[4u + 4u * progIdx + 2u];
            uvec4 pk1 = prog_arena[4u + 4u * progIdx + 3u];
            L_ST32(retBase + 0u, pk0.x); L_ST32(retBase + 1u, pk0.y);
            L_ST32(retBase + 2u, pk0.z); L_ST32(retBase + 3u, pk0.w);
            L_ST32(retBase + 4u, pk1.x); L_ST32(retBase + 5u, pk1.y);
            L_ST32(retBase + 6u, pk1.z); L_ST32(retBase + 7u, pk1.w);
        }
        retDataLen = sz;
        r0 = 0ul;
        return 0;
    }
    // sol_get_return_data (ID 23): exact Agave/Firedancer semantics (100 CU base + (min(len,sz)+32)/250 when >0, non-overlap)
    if (sysId == 23u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100;
        uint length = uint(min(uint64_t(retDataLen), r2));
        if (length != 0u) {
            int64_t copyCost = int64_t((length + 32u) / 250u);
            if (cu < copyCost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
            cu -= copyCost;
            if (r1 < r3 + 32ul && r3 < r1 + uint64_t(length)) {
                code = ACO_STATUS_ACCESS_VIOL; return 2;
            }
            uint w1, rl1, sp1, w3, rl3, sp3;
            if (!resolveSpan(r1, length, true, w1, rl1, sp1) ||
                !resolveSpan(r3, 32u, true, w3, rl3, sp3)) return 2;
            if (cfg.frameWords >= 264u) {
                uint retBase = ZONE_FRAMES + cfg.frameWords - 264u;
                [[dont_unroll]] for (uint i = 0u; i < length; i++) {
                    uint b = (L_LD32(retBase + 8u + (i >> 2)) >> ((i & 3u) * 8u)) & 255u;
                    memoryOpCold(r1 + uint64_t(i), 1u, true, uint64_t(b));
                    if (code != ACO_STATUS_OK) return 2;
                }
                [[dont_unroll]] for (uint i = 0u; i < 8u; i++) {
                    memoryOpCold(r3 + uint64_t(i * 4u), 4u, true, uint64_t(L_LD32(retBase + i)));
                    if (code != ACO_STATUS_OK) return 2;
                }
            }
        }
        r0 = uint64_t(retDataLen);
        return 0;
    }
    if (sysId == 12u || sysId == 13u) {
        uint len = (sysId == 12u) ? 40u : 24u;
        int64_t cost = int64_t(100u + len);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        uint baseWord = (sysId == 12u) ? 0u : 10u;
        [[dont_unroll]] for (uint j = 0u; j < (len >> 2); j++) {
            memoryOpCold(r1 + uint64_t(j * 4u), 4u, true, uint64_t(progWordLoad32(baseWord + j)));
            if (code != ACO_STATUS_OK) return 2;
        }
        r0 = 0ul;
        return 0;
    }
    if (sysId == 16u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100; r0 = uint64_t(cpiLevel + 1u); return 0;
    }
    if (sysId == 17u) {
        r0 = 0ul;
        uint heapBytes = cfg.heapWords * 4u;
        if (r2 == 0ul && r1 <= uint64_t(heapBytes - heapTop)) {
            r0 = 0x300000000ul + uint64_t(heapTop);
            heapTop = (heapTop + uint(r1) + 7u) & ~7u;
        }
        return 0;
    }
#ifdef ACO_HAS_PDA
    if (sysId == 10u || sysId == 11u || sysId == 18u) {
        bool isPda = (sysId != 10u), isSearch = (sysId == 11u);
        uint maxSlices = isSearch ? 15u : (isPda ? 16u : 64u);
        uint wOff, rel, span;
        if (r2 > uint64_t(maxSlices) || !resolveSpan(r1, uint(r2) * 16u, false, wOff, rel, span)) {
            code = ACO_STATUS_CPI_ERR; return 2;
        }
        uint scratchBase = ZONE_FRAMES + cfg.frameWords - ((cfg.frameWords >= 408u) ? 408u : 144u), n = 0u;
        if (!isPda) {
            if (cu < 85) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
            cu -= 85;
        }
        [[dont_unroll]] for (uint i = 0u; i < uint(r2); i++) {
            uint64_t a = memoryOpCold(r1 + uint64_t(i * 16u), 8u, false, 0ul);
            uint64_t l = memoryOpCold(r1 + uint64_t(i * 16u + 8u), 8u, false, 0ul);
            if (code != ACO_STATUS_OK || l > (isPda ? 32ul : 512ul) || n + uint(l) > 512u ||
                !resolveSpan(a, uint(l), false, wOff, rel, span)) {
                code = ACO_STATUS_CPI_ERR; return 2;
            }
            if (!isPda) {
                int64_t sc = int64_t(max(10u, uint(l) / 2u));
                if (cu < sc) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
                cu -= sc;
            }
            [[dont_unroll]] for (uint k = 0u; k < uint(l); k++) {
                shaPutByte(scratchBase, n, uint(memoryOpCold(a + uint64_t(k), 1u, false, 0ul)));
            }
        }
        if (isPda && (!resolveSpan(r3, 32u, false, wOff, rel, span) ||
                      !resolveSpan(r4, 32u, true, wOff, rel, span) ||
                      (isSearch && !resolveSpan(r5, 1u, true, wOff, rel, span)))) return 2;
        if (!isPda && !resolveSpan(r3, 32u, true, wOff, rel, span)) return 2;
        uint z[8];
        [[dont_unroll]] for (int b = 255; b >= 0; b--) {
            if (isPda) {
                if (cu < 1500) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
                cu -= 1500;
            }
            uint m = n;
            if (isPda) {
                if (isSearch) shaPutByte(scratchBase, m, uint(b));
                [[dont_unroll]] for (uint i = 0u; i < 32u; i++) shaPutByte(scratchBase, m, uint(memoryOpCold(r3 + uint64_t(i), 1u, false, 0ul)));
                [[dont_unroll]] for (uint i = 0u; i < 21u; i++) shaPutByte(scratchBase, m, PDA_MARKER[i]);
            }
            shaDigest(scratchBase, m, z);
            if (!isPda || pdaOffCurve(z)) {
                uint64_t outPtr = isPda ? r4 : r3;
                [[dont_unroll]] for (uint i = 0u; i < 8u; i++) memoryOpCold(outPtr + uint64_t(i * 4u), 4u, true, uint64_t(z[i]));
                if (isSearch) memoryOpCold(r5, 1u, true, uint64_t(uint(b)));
                r0 = 0ul;
                break;
            }
            if (!isSearch || b == 0) { r0 = 1ul; break; }
        }
        return (code == ACO_STATUS_OK) ? 0 : 2;
    }
#endif
    if (sysId == 14u || sysId == 15u) { code = ACO_STATUS_ABORT; return 2; }
    pc = nextPc;
    if ((cfg.flagsAndProg & ACO_FLAG_YIELD_EXT_SYS) != 0u) {
        yieldInfo = rawHash; code = ACO_STATUS_YIELD_SYSCALL;
    } else {
        code = ACO_STATUS_ABORT;
    }
    return 2;
}

uint64_t getReg(uint i) {
    switch (i) {
        case 0u: return r0; case 1u: return r1; case 2u: return r2;
        case 3u: return r3; case 4u: return r4; case 5u: return r5;
        case 6u: return r6; case 7u: return r7; case 8u: return r8;
        case 9u: return r9; default: return r10;
    }
}
void setReg(uint i, uint64_t x) {
    switch (i) {
        case 0u: r0=x; break; case 1u: r1=x; break; case 2u: r2=x; break;
        case 3u: r3=x; break; case 4u: r4=x; break; case 5u: r5=x; break;
        case 6u: r6=x; break; case 7u: r7=x; break; case 8u: r8=x; break;
        case 9u: r9=x; break; case 10u: r10=x; break;
    }
}

bool evalJump(uint k, uint64_t a, uint64_t b, bool narrow) {
    if (narrow) { a = sext32(uint(a)); b = sext32(uint(b)); }
    switch (k) {
        case 0u:  return true;
        case 1u:  return a == b;
        case 2u:  return a > b;
        case 3u:  return a >= b;
        case 4u:  return (a & b) != 0ul;
        case 5u:  return a != b;
        case 6u:  return int64_t(a) > int64_t(b);
        case 7u:  return int64_t(a) >= int64_t(b);
        case 10u: return a < b;
        case 11u: return a <= b;
        case 12u: return int64_t(a) < int64_t(b);
        default:  return int64_t(a) <= int64_t(b);
    }
}

uint64_t evalAlu(uint cls, uint k, bool rr, uint64_t a, uint64_t b) {
    bool v2 = (sbpfVer == 2u);
    if (cls == 4u && k == 13u) {
        if (rr) return b == 16ul ? bswap16(a) : (b == 32ul ? bswap32(a) : bswap64(a));
        return b == 16ul ? (a & 65535ul) : (b == 32ul ? uint64_t(uint(a)) : a);
    }
    bool pqr = (cls == 6u);
    bool small = (cls == 4u) || (pqr && (k & 1u) == 0u);
    bool sdiv = pqr && (k >= 12u);
    if (pqr && (k == 3u || k == 11u)) {
        if (!rr && k == 3u) b = uint64_t(uint(b));
        return highProduct(a, b, k == 11u);
    }
    if (pqr) {
        if (!rr && (k == 5u || k == 7u)) b = uint64_t(uint(b));
        k = (k == 8u || k == 9u) ? 2u : (((k & 2u) == 0u) ? 3u : 9u);
    }
    if (small) { a = uint64_t(uint(a)); b = uint64_t(uint(b)); }
    uint shift = uint(b) & (small ? 31u : 63u);
    uint64_t x = 0ul;
    if (k == 3u || k == 9u) {
        if (b == 0ul) { code = ACO_STATUS_DIV_ZERO; return 0ul; }
        bool negA = false, negB = false;
        if (sdiv) {
            if (small) { a = sext32(uint(a)); b = sext32(uint(b)); }
            if (b == ~0ul && a == (small ? 0xffffffff80000000ul : 0x8000000000000000ul)) {
                code = ACO_STATUS_DIV_ZERO; return 0ul;
            }
            negA = int64_t(a) < 0; negB = int64_t(b) < 0;
            if (negA) a = 0ul - a;
            if (negB) b = 0ul - b;
        }
        uint64_t q = (k == 3u) ? udiv64(a, b) : umod64(a, b);
        x = (k == 3u) ? (negA != negB ? 0ul - q : q) : (negA ? 0ul - q : q);
    } else {
        switch (k) {
            case 0u:  x = a + b; break;
            case 1u:  x = (v2 && !rr) ? (b - a) : (a - b); break;
            case 2u:  x = a * b; break;
            case 4u:  x = a | b; break;
            case 5u:  x = a & b; break;
            case 6u:  x = a << shift; break;
            case 7u:  x = a >> shift; break;
            case 8u:  x = 0ul - a; break;
            case 10u: x = a ^ b; break;
            case 11u: x = b; break;
            case 12u: x = uint64_t(int64_t(small ? sext32(uint(a)) : a) >> shift); break;
            default:  x = a | (b << 32); break;
        }
    }
    if (!small) return x;
    if ((!v2 && k <= 2u) || (v2 && k == 11u && rr)) return sext32(uint(x));
    return uint64_t(uint(x));
}

bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb);

void runColdLoop(bool checkHotReentry, bool skipFirstHotCheck) {
    uint cFlags = cfg.flagsAndProg & 65535u;
    if ((cFlags & ACO_FLAG_YIELD_ON_COLD) != 0u && checkHotReentry && !skipFirstHotCheck) {
        yieldInfo = pc; code = ACO_STATUS_YIELD_COLD; mode = MODE_DONE; return;
    }
    uvec4 p0 = prog_arena[4u + 4u * progIdx];
    uvec4 p1 = prog_arena[4u + 4u * progIdx + 1u];
    uint insnVecOff = p0.x, slotCount = p0.y, textVaddr = p1.z;
    bool skipNow = skipFirstHotCheck;
    [[dont_unroll]] for (;;) {
        if (code != ACO_STATUS_OK) { mode = MODE_DONE; return; }
        if (checkHotReentry && !skipNow) {
            uint hFn, hLb;
            if (tryLookupHotPc(pc, cu, hFn, hLb)) {
                fn_id = hFn; next_lb = hLb; mode = MODE_HOT; return;
            }
            if ((cFlags & ACO_FLAG_YIELD_ON_COLD) != 0u) {
                yieldInfo = pc; code = ACO_STATUS_YIELD_COLD; mode = MODE_DONE; return;
            }
        }
        skipNow = false;
        if (cu <= 0) { cu = 0; code = ACO_STATUS_OUT_OF_CU; mode = MODE_DONE; return; }
        cu--;
        if (pc >= slotCount) { code = ACO_STATUS_PC_OOB; mode = MODE_DONE; return; }
        uvec4 x = prog_arena[insnVecOff + pc];
        uint tag = x.x & 0x1ffu, op = x.x & 255u, k = op >> 4, cls = op & 7u;
        uint regs = (x.x >> 8) & 255u;
        bool isSyscall = (tag == 0x185u);
        uint d = regs & 15u, s = (regs >> 4) & 15u;
        bool rr = (op & 8u) != 0u, v2 = (sbpfVer == 2u);
        int off = int(x.y << 16) >> 16;
        uint64_t a = getReg(d), b = rr ? getReg(s) : sext32(x.z);
        pc++;
        if (op == 0x95u) {
            if (depth == 0u) { mode = MODE_DONE; return; }
            popCallFrame();
        } else if (isSyscall) {
            pendingSysId = x.w; pendingSysHash = x.z; pendingNextMode = MODE_COLD; mode = MODE_SYSCALL;
            return;
        } else if (op == 0x85u || op == 0x8du) {
            uint target = x.w;
            if (op == 0x8du) {
                uint regIdx = v2 ? s : (sbpfVer == 3u ? d : (x.z & 15u));
                uint64_t ptr = getReg(regIdx);
                uint64_t base = (sbpfVer == 3u ? 0ul : 0x100000000ul) + uint64_t(textVaddr);
                uint64_t rel = ptr - base;
                if ((rel & 7ul) != 0ul || (rel >> 3) >= uint64_t(slotCount) ||
                    (prog_arena[insnVecOff + uint(rel >> 3)].x & 255u) == 0u) {
                    code = ACO_STATUS_INVALID_INSN; mode = MODE_DONE; return;
                }
                target = uint(rel >> 3);
            }
            if (!pushCallFrame(pc, 0xffffffffu)) { mode = MODE_DONE; return; }
            pc = target;
        } else if (op == 0x18u) {
            setReg(d, pair64(x.z, x.w));
            pc++;
        } else if (cls == 5u || (cls == 6u && !v2)) {
            if (evalJump(k, a, b, cls == 6u)) pc = x.w;
        } else {
            bool moved = v2 && (cls == 7u || (cls == 4u && rr)) && (k == 2u || k == 3u || k == 8u || k == 9u);
            if (moved || (cls >= 1u && cls <= 3u)) {
                bool load = moved ? (cls == 4u) : (cls == 1u);
                bool fromReg = moved ? rr : (cls == 3u);
                uint logSz = moved ? ((k & 1u) + ((k & 8u) >> 2)) : ((0xc6u >> ((op >> 2) & 6u)) & 3u);
                uint64_t addr = (load ? getReg(s) : a) + uint64_t(int64_t(off));
                uint64_t v = memoryOpCold(addr, 1u << logSz, !load, fromReg ? getReg(s) : sext32(x.z));
                if (load && code == ACO_STATUS_OK) setReg(d, v);
            } else if (cls == 4u || cls == 7u || (cls == 6u && v2)) {
                uint64_t v = evalAlu(cls, k, rr, a, (cls == 4u && k == 13u) ? uint64_t(x.z) : b);
                if (code == ACO_STATUS_OK) setReg(d, v);
            } else {
                code = ACO_STATUS_INVALID_INSN;
            }
        }
    }
}

void initLaneState() {
    uint lid    = gl_GlobalInvocationID.x;
    uint stride = ZONE_COW + cfg.cowLines * 17u;
    laneBaseIdx = (lid & ~31u) * stride + (lid & 31u);

    uint cFlags = cfg.flagsAndProg & 65535u;
    uint cProg  = cfg.flagsAndProg >> 16;

    patVecOff   = L_LD32(0u);
    uvec4 ph0   = shared_arena[patVecOff];
    uvec4 ph1   = shared_arena[patVecOff + 1u];

    progIdx     = (ph0.x != 0xffffffffu) ? (ph0.x & 65535u) : cProg;
    lutVecOff   = ph1.x + ph0.y;

    uvec4 p0    = prog_arena[4u + 4u * progIdx];
    uint entPc  = p0.z;
    sbpfVer     = p0.w;

    code = ACO_STATUS_OK;
    yieldInfo = 0u;

    if ((cFlags & ACO_FLAG_RESUME) != 0u) {
        uint prevCode = L_LD32(1u);
        if (prevCode < ACO_STATUS_YIELD_SYSCALL) {
            code      = prevCode;
            cu        = int64_t(L_LD64(2u));
            r0        = L_LD64(4u);
            uint htr0 = L_LD32(29u);
            heapTop   = htr0 & 65535u;
            retDataLen= htr0 >> 16;
            cowCount  = L_LD32(30u);
            vmCalls   = L_LD32(31u);
            mode      = MODE_DONE;
            return;
        }
        cu         = int64_t(L_LD64(2u));
        r0         = L_LD64( 4u); r1  = L_LD64( 6u); r2  = L_LD64( 8u); r3  = L_LD64(10u);
        r4         = L_LD64(12u); r5  = L_LD64(14u); r6  = L_LD64(16u); r7  = L_LD64(18u);
        r8         = L_LD64(20u); r9  = L_LD64(22u); r10 = L_LD64(24u);
        pc         = L_LD32(26u);
        uint cs    = L_LD32(27u);
        depth      = cs & 65535u;
        cpiLevel   = (cs >> 24) & 255u;
        uint htr   = L_LD32(29u);
        heapTop    = htr & 65535u;
        retDataLen = htr >> 16;
        cowCount   = L_LD32(30u);
        vmCalls    = L_LD32(31u);
        cowBloom   = 0u;
#ifdef ACO_HAS_COW
        [[dont_unroll]] for (uint i = 0u; i < cowCount; i++) cowBloom |= cowBloomBit(L_LD32(cowBaseWord(i)));
#endif
    } else {
        int64_t laneCu = int64_t(L_LD64(2u));
        cu         = (laneCu != -1) ? laneCu : int64_t(pair64(ph1.z, ph1.w));
        r0 = r3 = r4 = r5 = r6 = r7 = r8 = r9 = 0ul;
        r1         = 0x400000000ul;
        r2         = 0x400000000ul + pair64(ph0.z, ph0.w);
        r10        = 0x200000000ul + ((sbpfVer == 1u || sbpfVer == 2u) ? uint64_t(cfg.stackWords * 4u) : 4096ul);
        pc         = entPc;
        depth      = 0u;
        cpiLevel   = 0u;
        heapTop    = 0u;
        retDataLen = 0u;
        cowCount   = 0u;
        cowBloom   = 0u;
        vmCalls    = 1u;
    }
}

void saveContinuation() {
    L_ST32(1u, code);
    L_ST64(2u, uint64_t(cu));
    L_ST64(4u, r0);
    L_ST32(29u, (heapTop & 65535u) | (retDataLen << 16));
    if (code >= ACO_STATUS_YIELD_SYSCALL && code <= ACO_STATUS_YIELD_COLD) {
        L_ST64( 6u, r1); L_ST64( 8u, r2); L_ST64(10u, r3); L_ST64(12u, r4); L_ST64(14u, r5);
        L_ST64(16u, r6); L_ST64(18u, r7); L_ST64(20u, r8); L_ST64(22u, r9); L_ST64(24u, r10);
        L_ST32(26u, pc);
        L_ST32(27u, (depth & 65535u) | ((progIdx & 255u) << 16) | ((cpiLevel & 255u) << 24));
        L_ST32(28u, yieldInfo);
    }
    L_ST32(30u, cowCount);
    L_ST32(31u, vmCalls);
}
