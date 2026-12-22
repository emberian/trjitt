// Unified-arena Wave32 sBPF runtime shared by every emitted shader (Tier-0, Tier-1, the crypto
// service, the quote I/O kernel). Mesa inlines every GLSL call, and the costliest instruction
// site in a shader sets its register demand and so how many waves a SIMD can hold, which shapes
// the code below:
//   - the exact address resolver `resolveSpan` has one call site in the syscall engine and one in
//     `memoryOpCold`; the hot tier uses the straight-line window resolvers instead;
//   - `ACO_SLIM_HOT` drops the interpreter (`runColdLoop`, `evalAlu`, `evalJump`) from a Tier-1
//     shader: lanes that need it park at ACO_STATUS_YIELD_COLD for a chained Tier-0 dispatch;
//   - SHA-256 and the Ed25519 on-curve test exist only under `ACO_HAS_PDA`, which only the crypto
//     service defines: other shaders park such syscalls at ACO_STATUS_YIELD_CRYPTO;
//   - call frames are pushed and popped at one site in the emitted `runHot()`.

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
const uint ACO_STATUS_YIELD_CRYPTO  = 243u;

const uint ACO_FLAG_RESUME          = 1u;
const uint ACO_FLAG_YIELD_ON_COLD   = 2u;
const uint ACO_FLAG_YIELD_EXT_SYS   = 4u;
const uint ACO_FLAG_YIELD_ON_CPI    = 8u;
const uint ACO_FLAG_QUOTE_INIT      = 16u;
const uint ACO_FLAG_QUOTE_RECEIPT   = 32u;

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

uint64_t r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10;
int64_t  cu;
uint     pc, depth, code, mode, fn_id, next_lb;
uint     pendingSysId, pendingSysHash, pendingNextMode;
uint     heapTop, retDataLen, cowCount, cowBloom, vmCalls, yieldInfo, cpiLevel;
uint     progIdx, sbpfVer, patVecOff, lutVecOff, laneBaseIdx, roWordOff, roLen;

uint64_t pair64(uint lo, uint hi) { return uint64_t(lo) | (uint64_t(hi) << 32); }
uint64_t sext32(uint x)           { return uint64_t(int64_t(int(x))); }
uint swap32(uint x) {
    return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24);
}
uint64_t bswap16(uint64_t a) { uint x = uint(a); return uint64_t(((x & 0xffu) << 8) | ((x >> 8) & 0xffu)); }
uint64_t bswap32(uint64_t a) { return uint64_t(swap32(uint(a))); }
uint64_t bswap64(uint64_t a) { return pair64(swap32(uint(a >> 32)), swap32(uint(a))); }

uint sharedLoad32(uint w)   { return shared_arena[w >> 2][w & 3u]; }
uint progWordLoad32(uint w) { return prog_arena[w >> 2][w & 3u]; }
uint cowBaseWord(uint slot) { return ZONE_COW + slot * 17u; }
uint cowBloomBit(uint tag)  { return 1u << ((tag * 0x9e3779b1u) >> 27); }

// The quote I/O kernel (ACO_QUOTE_IO) uses only the arena layout above; the VM follows.
#ifndef ACO_QUOTE_IO

#if !defined(ACO_SLIM_HOT) || defined(ACO_NEED_DIV64) || defined(ACO_NEED_EVAL_ALU)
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
#endif

#if !defined(ACO_SLIM_HOT) || defined(ACO_NEED_EVAL_ALU)
uint64_t highProduct(uint64_t a, uint64_t b, bool signedOp) {
    uint64_t al = uint(a), bl = uint(b), ah = a >> 32, bh = b >> 32;
    uint64_t carry = ((al * bl) >> 32) + uint(al * bh) + uint(ah * bl);
    uint64_t hi = ah * bh + ((al * bh) >> 32) + ((ah * bl) >> 32) + (carry >> 32);
    if (signedOp) hi -= (int64_t(a) < 0 ? b : 0ul) + (int64_t(b) < 0 ? a : 0ul);
    return hi;
}
#endif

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

#ifndef ACO_TIER0_ONLY
// Window resolvers for the hot tier. A superblock resolves each base pointer it uses once, for
// the byte span [a, a + spanBytes) all its accesses through that pointer cover, and then reads
// and writes words of the resulting window directly. Straight-line code: descriptor loads,
// range/alignment/permission tests folded into one mask, one select. A miss (0xffffffff) hands
// the access to the exact resolver in the cold tier.
//
// Segment backing is phase-aligned: word 0 of a segment's backing holds the absolute bytes
// [x & ~3, (x & ~3) + 4), so the low two bits of a guest address are its byte position inside a
// backing word whatever offset the segment starts at. Alignment tests are therefore on the
// address itself, which is what the program's own layout guarantees.
//
// The input region (ZONE 4) is described per 2 KiB page by two descriptors, because the loader
// lays an account's writable 96-byte header and its data side by side: [2*page] is the first
// segment that overlaps the page and [2*page + 1] the second (length 0 when there is none).
// x = segment start, y = byte length, z = ZONE_PRIV word offset (bit 31: backed by the shared
// arena at word z & 0x7fffffff instead), w = bit 0 writable, bit 31 COW slab with the segment
// tag in bits 24..30. The page index is clamped so both loads are unconditional.
uvec4 inputSeg(uint lo) {
    uint e = lutVecOff + 2u * min(lo >> 11, 511u);
    uvec4 a = shared_arena[e], b = shared_arena[e + 1u];
    return mix(a, b, bvec4(b.y != 0u && lo >= b.x));
}

// With alignMask 3 the window starts on a word, so every access through it has a compile-time
// byte position inside its words; with alignMask 0 the caller adds (address & 3) itself.
uint fastResolveInputWord(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint lo = uint(a);
    uvec4 s = inputSeg(lo);
    uint rel = lo - s.x;
    uint ok = uint((a >> 32) == 4ul) & uint((lo >> 11) < 512u) & uint(s.z < 0x80000000u) &
              uint(spanBytes <= s.y) & uint(rel <= s.y - spanBytes) & uint((lo & alignMask) == 0u) &
              (needWrite ? (s.w & 1u) : 1u);
    return (ok != 0u) ? (ZONE_PRIV + s.z + ((lo - (s.x & ~3u)) >> 2)) : 0xffffffffu;
}

uint fastResolveRwWord(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint hi = uint(a >> 32), lo = uint(a);
    uvec4 s = inputSeg(lo);
    bool inLut = (hi == 4u), isStk = (hi == 2u), isHp = (hi == 3u);
    uint segLo  = inLut ? s.x : 0u;
    uint segLen = inLut ? s.y : (isStk ? cfg.stackWords * 4u : (isHp ? cfg.heapWords * 4u : 0u));
    uint base   = inLut ? (ZONE_PRIV + s.z) : (isStk ? ZONE_STACK : ZONE_HEAP);
    uint rel = lo - segLo;
    uint ok = uint(spanBytes <= segLen) & uint(rel <= segLen - spanBytes) & uint((lo & alignMask) == 0u) &
              (inLut ? (uint((lo >> 11) < 512u) & uint(s.z < 0x80000000u) & (needWrite ? (s.w & 1u) : 1u)) : 1u);
    return (ok != 0u) ? (base + ((lo - (segLo & ~3u)) >> 2)) : 0xffffffffu;
}

// Read-only resolve: bits 30..31 of the result name the source (0 lane, 1 program rodata,
// 2 shared arena); the rest is the word index in that source.
uint fastResolveRoWord(uint64_t a, uint spanBytes, uint alignMask) {
    uint hi = uint(a >> 32), lo = uint(a);
    uvec4 s = inputSeg(lo);
    bool inLut = (hi == 4u), isStk = (hi == 2u), isHp = (hi == 3u);
    bool isRo  = (hi == ((sbpfVer == 3u) ? 0u : 1u));
    uint segLo  = inLut ? s.x : 0u;
    uint segLen = inLut ? s.y : (isRo ? roLen : (isStk ? cfg.stackWords * 4u : (isHp ? cfg.heapWords * 4u : 0u)));
    uint rel = lo - segLo, wd = (lo - (segLo & ~3u)) >> 2;
    uint ok = uint(spanBytes <= segLen) & uint(rel <= segLen - spanBytes) & uint((lo & alignMask) == 0u) &
              (inLut ? uint((lo >> 11) < 512u) : 1u);
    uint res = isRo ? (0x40000000u | (roWordOff + wd))
                    : ((inLut ? (ZONE_PRIV + s.z) : (isStk ? ZONE_STACK : ZONE_HEAP)) + wd);
    bool sharedBacked = inLut && (s.z >= 0x80000000u);
#ifdef ACO_HAS_COW
    // A shared-backed page reads the base image unless this lane may have overlaid the lines
    uint l0 = rel >> 6, l1 = (rel + spanBytes - 1u) >> 6;
    uint dirty = uint(s.w >= 0x80000000u) & uint(cowBloom != 0u) &
                 (uint(l0 != l1) | uint((cowBloom & cowBloomBit((s.w & 0x7f000000u) | l0)) != 0u));
    res = sharedBacked ? (0x80000000u | ((s.z & 0x7fffffffu) + wd)) : res;
    ok &= sharedBacked ? (1u - dirty) : 1u;
#else
    ok &= sharedBacked ? 0u : 1u;
#endif
    return (ok != 0u) ? res : 0xffffffffu;
}

uint fastRoLoad32(uint wb, uint dw) {
    uint idx = (wb & 0x3fffffffu) + dw, src = wb >> 30;
    if (src == 0u) return L_LD32(idx);
#ifdef ACO_HAS_COW
    if (src == 2u) return sharedLoad32(idx);
#endif
    return progWordLoad32(idx);
}
uint64_t fastRoLoad64(uint wb, uint dw) {
    uint idx = (wb & 0x3fffffffu) + dw, src = wb >> 30;
    if (src == 0u) return pair64(L_LD32(idx), L_LD32(idx + 1u));
#ifdef ACO_HAS_COW
    if (src == 2u) return pair64(sharedLoad32(idx), sharedLoad32(idx + 1u));
#endif
    return pair64(progWordLoad32(idx), progWordLoad32(idx + 1u));
}
#endif

// =========================================================================
// Single-Instance Virtual Memory Resolver
// =========================================================================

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
        if (sz > roLen || off > roLen - sz) { code = ACO_STATUS_ACCESS_VIOL; return false; }
        outWinOff = WIN_SRC_PROG | roWordOff; outRel = off; outSpan = roLen - off;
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
        // outRel is a byte offset into the segment's backing, which starts at the word that holds
        // absolute byte (seg.x & ~3): see the phase note above the window resolvers.
        uint rel = off - seg.x, ph = seg.x & 3u;
        if ((seg.w & SEG_LANE_PRIV) != 0u) {
            outWinOff = ZONE_PRIV + (seg.w & SEG_PRIV_MASK);
            outRel = rel + ph; outSpan = seg.y - rel;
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
                outWinOff = cowBaseWord(uint(foundSlot)) + 1u;
                outRel = lineRel; outSpan = lineLen - lineRel;
                return true;
            }
            outWinOff = WIN_SRC_SHARED | (seg.z + (lineIdx << 4));
            outRel = lineRel; outSpan = lineLen - lineRel;
            return true;
        }
#endif
        outWinOff = WIN_SRC_SHARED | seg.z; outRel = rel + ph; outSpan = seg.y - rel;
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

#if !defined(ACO_SLIM_HOT) || defined(ACO_HAS_PDA)
// Single-call-site cold memory op (contains EXACTLY ONE lexical resolveSpan call!)
uint64_t memoryOpCold(uint64_t addr, uint sz, bool isStore, uint64_t val) {
    uint64_t res = 0ul;
    uint done = 0u;
    [[dont_unroll]] for (;;) {
        uint rem = sz - done, wOff, rel, span;
        if (!resolveSpan(addr + uint64_t(done), rem, isStore, wOff, rel, span)) return 0ul;
        if (done == 0u && sz <= span && (rel & 3u) == 0u && sz >= 4u) {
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
        uint step = min(rem, max(span, 1u));
        [[dont_unroll]] for (uint k = 0u; k < step; k++) {
            uint curRel = rel + k, w = curRel >> 2, sh = (curRel & 3u) * 8u;
            if (isStore) {
                uint lw = (wOff & WIN_OFF_MASK) + w;
                L_ST32(lw, (L_LD32(lw) & ~(255u << sh)) | ((uint(val >> ((done + k) * 8u)) & 255u) << sh));
            } else {
                res |= uint64_t((readWinWord(wOff, w) >> sh) & 255u) << ((done + k) * 8u);
            }
        }
        done += step;
        if (done >= sz) break;
    }
    return res;
}
#endif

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
// GF(2^255 - 19) in fifteen 17-bit limbs. Limbs may be lazily un-normalised by up to one extra
// multiple of the limb mask on input (the 64-bit column sums below have the headroom).
struct Field25519 { uint x[15]; };
const uint F_MASK = 131071u;

// Column i of the product is sum_j a[j] * b[i - j], where a limb index that wraps past 14 picks up
// the factor 19 (2^255 = 19 mod p). The 225 partial products are written out: every operand is a
// fixed limb, so the multiply is straight-line 32x32->64 products and adds with nothing indexed
// at run time.
#define FM(j, k) umulExtended(a.x[j], b.x[k], _h, _l);  c += pair64(_l, _h);
#define FN(j, k) umulExtended(a.x[j], b19[k], _h, _l);  c += pair64(_l, _h);
#define FC(i)    z.x[i] = uint(c) & F_MASK; c >>= 17;
Field25519 fmul(Field25519 a, Field25519 b) {
    Field25519 z;
    uint b19[15];
    [[unroll]] for (int k = 0; k < 15; k++) b19[k] = b.x[k] * 19u;
    uint64_t c = 0ul;
    uint _h, _l;
    FM(0,0) FN(1,14) FN(2,13) FN(3,12) FN(4,11) FN(5,10) FN(6,9) FN(7,8) FN(8,7) FN(9,6) FN(10,5) FN(11,4) FN(12,3) FN(13,2) FN(14,1) FC(0)
    FM(0,1) FM(1,0) FN(2,14) FN(3,13) FN(4,12) FN(5,11) FN(6,10) FN(7,9) FN(8,8) FN(9,7) FN(10,6) FN(11,5) FN(12,4) FN(13,3) FN(14,2) FC(1)
    FM(0,2) FM(1,1) FM(2,0) FN(3,14) FN(4,13) FN(5,12) FN(6,11) FN(7,10) FN(8,9) FN(9,8) FN(10,7) FN(11,6) FN(12,5) FN(13,4) FN(14,3) FC(2)
    FM(0,3) FM(1,2) FM(2,1) FM(3,0) FN(4,14) FN(5,13) FN(6,12) FN(7,11) FN(8,10) FN(9,9) FN(10,8) FN(11,7) FN(12,6) FN(13,5) FN(14,4) FC(3)
    FM(0,4) FM(1,3) FM(2,2) FM(3,1) FM(4,0) FN(5,14) FN(6,13) FN(7,12) FN(8,11) FN(9,10) FN(10,9) FN(11,8) FN(12,7) FN(13,6) FN(14,5) FC(4)
    FM(0,5) FM(1,4) FM(2,3) FM(3,2) FM(4,1) FM(5,0) FN(6,14) FN(7,13) FN(8,12) FN(9,11) FN(10,10) FN(11,9) FN(12,8) FN(13,7) FN(14,6) FC(5)
    FM(0,6) FM(1,5) FM(2,4) FM(3,3) FM(4,2) FM(5,1) FM(6,0) FN(7,14) FN(8,13) FN(9,12) FN(10,11) FN(11,10) FN(12,9) FN(13,8) FN(14,7) FC(6)
    FM(0,7) FM(1,6) FM(2,5) FM(3,4) FM(4,3) FM(5,2) FM(6,1) FM(7,0) FN(8,14) FN(9,13) FN(10,12) FN(11,11) FN(12,10) FN(13,9) FN(14,8) FC(7)
    FM(0,8) FM(1,7) FM(2,6) FM(3,5) FM(4,4) FM(5,3) FM(6,2) FM(7,1) FM(8,0) FN(9,14) FN(10,13) FN(11,12) FN(12,11) FN(13,10) FN(14,9) FC(8)
    FM(0,9) FM(1,8) FM(2,7) FM(3,6) FM(4,5) FM(5,4) FM(6,3) FM(7,2) FM(8,1) FM(9,0) FN(10,14) FN(11,13) FN(12,12) FN(13,11) FN(14,10) FC(9)
    FM(0,10) FM(1,9) FM(2,8) FM(3,7) FM(4,6) FM(5,5) FM(6,4) FM(7,3) FM(8,2) FM(9,1) FM(10,0) FN(11,14) FN(12,13) FN(13,12) FN(14,11) FC(10)
    FM(0,11) FM(1,10) FM(2,9) FM(3,8) FM(4,7) FM(5,6) FM(6,5) FM(7,4) FM(8,3) FM(9,2) FM(10,1) FM(11,0) FN(12,14) FN(13,13) FN(14,12) FC(11)
    FM(0,12) FM(1,11) FM(2,10) FM(3,9) FM(4,8) FM(5,7) FM(6,6) FM(7,5) FM(8,4) FM(9,3) FM(10,2) FM(11,1) FM(12,0) FN(13,14) FN(14,13) FC(12)
    FM(0,13) FM(1,12) FM(2,11) FM(3,10) FM(4,9) FM(5,8) FM(6,7) FM(7,6) FM(8,5) FM(9,4) FM(10,3) FM(11,2) FM(12,1) FM(13,0) FN(14,14) FC(13)
    FM(0,14) FM(1,13) FM(2,12) FM(3,11) FM(4,10) FM(5,9) FM(6,8) FM(7,7) FM(8,6) FM(9,5) FM(10,4) FM(11,3) FM(12,2) FM(13,1) FM(14,0) FC(14)
    [[unroll]] for (int k = 0; k < 2; k++) {
        c *= 19ul;
        [[unroll]] for (int i = 0; i < 15; i++) {
            c += uint64_t(z.x[i]);
            z.x[i] = uint(c) & F_MASK;
            c >>= 17;
        }
    }
    return z;
}
#undef FM
#undef FN
#undef FC

// Whether the 255-bit value `zw` is NOT the y coordinate of an Ed25519 point, i.e. whether
// (y^2 - 1) / (d y^2 + 1) is a non-residue: the Legendre symbol of w = (y^2 - 1)(d y^2 + 1) is -1.
// w^((p-1)/2) = w^(2^254 - 10) is computed with the standard 2^252 - 3 addition chain followed by
// two squarings and a multiply by w^2: 269 field multiplies through the one fmul below.
// Each entry is dst | a << 2 | b << 4 | n << 6 over the registers T0..T3: T[dst] = T[a] * T[b],
// then T[dst] squared n - 1 more times. T3 starts as y and T2 as d; the first three entries
// build y^2, d y^2 and w (with the -1 / +1 applied before the third).
const uint PDA_CHAIN[28] = uint[](124u, 73u, 83u, 124u, 129u, 93u, 80u, 64u, 68u, 321u, 68u, 641u, 69u, 1302u,
                                  89u, 661u, 68u, 3201u, 69u, 6422u, 89u, 3221u, 68u, 128u, 112u, 128u, 125u, 80u);
bool pdaOffCurve(uint zw[8]) {
    Field25519 T0, T1, T2, T3;
    [[unroll]] for (int i = 0; i < 15; i++) {
        int j = (i * 17) / 32;
        T3.x[i] = uint((uint64_t(zw[j]) | (uint64_t(zw[min(j + 1, 7)]) << 32)) >> uint((i * 17) % 32)) & F_MASK;
        T0.x[i] = 0u; T1.x[i] = 0u;
    }
    T2 = Field25519(uint[](96419u,68012u,54130u,93885u,7562u,27146u,114729u,77824u,
                           96744u,15547u,78288u,118385u,46847u,92017u,83981u));
    uint e = 0u, rem = 0u, dst = 0u, ia = 0u, ib = 0u;
    [[dont_unroll]] for (;;) {
        if (rem == 0u) {
            if (e == 28u) break;
            if (e == 2u) {
                // T1 = d y^2 + 1;  T0 = y^2 - 1 (as y^2 + p - 1, limb-wise)
                T1.x[0]++;
                T0.x[0] += F_MASK - 19u;
                [[unroll]] for (int k = 1; k < 15; k++) T0.x[k] += F_MASK;
            }
            uint c = PDA_CHAIN[e];
            e++;
            dst = c & 3u; ia = (c >> 2) & 3u; ib = (c >> 4) & 3u; rem = c >> 6;
        } else {
            ia = dst; ib = dst;
        }
        Field25519 lhs, rhs;
        if (ia == 0u) lhs = T0; else if (ia == 1u) lhs = T1; else if (ia == 2u) lhs = T2; else lhs = T3;
        if (ib == 0u) rhs = T0; else if (ib == 1u) rhs = T1; else if (ib == 2u) rhs = T2; else rhs = T3;
        Field25519 prod = fmul(lhs, rhs);
        if (dst == 0u) T0 = prod; else if (dst == 1u) T1 = prod; else if (dst == 2u) T2 = prod; else T3 = prod;
        rem--;
    }
    bool minusOne = (T0.x[0] == F_MASK - 19u);
    [[unroll]] for (int i = 1; i < 15; i++) minusOne = minusOne && (T0.x[i] == F_MASK);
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

// =========================================================================
// Single-`resolveSpan` Unified Syscall Engine (1 Lexical `resolveSpan` Copy!)
// =========================================================================
int execSyscall(uint sysId, uint rawHash, uint nextPc) {
    if (sysId == 1u || sysId == 21u) {
        pc = nextPc; yieldInfo = rawHash; code = ACO_STATUS_YIELD_CPI; return 2;
    }
    if (sysId == 14u || sysId == 15u) { code = ACO_STATUS_ABORT; return 2; }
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
    if (sysId == 7u || sysId == 9u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100; r0 = 0ul; return 0;
    }
    if (sysId == 10u || sysId == 11u || sysId == 18u) {
#ifdef ACO_HAS_PDA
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
#else
        pc = nextPc; yieldInfo = sysId; code = ACO_STATUS_YIELD_CRYPTO; return 2;
#endif
    }

    // Memory-streaming syscalls: 2..5 (memcpy/memmove/memset/memcmp), 6/8 (log), 12/13 (sysvars),
    // 20/23 (return_data). Each is 1..3 streaming steps over guest spans. A step's parameters are
    // derived from (sysId, step, r1..r4, retDataLen) when the step starts rather than held in
    // registers across the loop: r1..r5 stay live through a syscall anyway, and descriptors for
    // three steps would otherwise set this engine up as the peak register demand of every shader
    // that includes it.
    uint nSteps = 1u;
    uint retBase = ZONE_FRAMES + cfg.frameWords - 264u;
    bool hasRetSlot = (cfg.frameWords >= 264u);

    if (sysId >= 2u && sysId <= 5u) {
        if (r3 > 262144ul) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
        uint n = uint(r3);
        int64_t cost = int64_t(max(10u, n / 250u));
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        if (sysId == 2u && r1 < r2 + uint64_t(n) && r2 < r1 + uint64_t(n)) {
            code = ACO_STATUS_ACCESS_VIOL; return 2;
        }
        if (sysId == 5u) nSteps = 2u;
    } else if (sysId == 6u || sysId == 8u) {
        if (sysId == 6u && r2 > 262144ul) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
        uint n = (sysId == 6u) ? uint(r2) : 32u;
        int64_t cost = int64_t(sysId == 6u ? max(100u, n) : 100u);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
    } else if (sysId == 12u || sysId == 13u) {
        int64_t cost = (sysId == 12u) ? 140 : 124;
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
    } else if (sysId == 20u) {
        uint64_t divCost = r2 / 250ul;
        int64_t cost = (divCost > 0x7fffffffffffff00ul) ? 0x7fffffffffffffffl : int64_t(100ul + divCost);
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        if (r2 > 1024ul) { code = ACO_STATUS_ABORT; return 2; }
        uint sz = uint(r2);
        if (hasRetSlot) {
            uint nWords = (sz + 3u) >> 2;
            [[dont_unroll]] for (uint i = 0u; i < nWords; i++) L_ST32(retBase + 8u + i, 0u);
            uvec4 pk0 = prog_arena[4u + 4u * progIdx + 2u];
            uvec4 pk1 = prog_arena[4u + 4u * progIdx + 3u];
            L_ST32(retBase + 0u, pk0.x); L_ST32(retBase + 1u, pk0.y);
            L_ST32(retBase + 2u, pk0.z); L_ST32(retBase + 3u, pk0.w);
            L_ST32(retBase + 4u, pk1.x); L_ST32(retBase + 5u, pk1.y);
            L_ST32(retBase + 6u, pk1.z); L_ST32(retBase + 7u, pk1.w);
        }
        if (sz == 0u) { retDataLen = 0u; r0 = 0ul; return 0; }
    } else if (sysId == 23u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100;
        uint length = uint(min(uint64_t(retDataLen), r2));
        if (length == 0u) { r0 = uint64_t(retDataLen); return 0; }
        int64_t copyCost = int64_t((length + 32u) / 250u);
        if (cu < copyCost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= copyCost;
        if (r1 < r3 + 32ul && r3 < r1 + uint64_t(length)) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
        nSteps = 3u;
    } else {
        pc = nextPc;
        if ((cfg.flagsAndProg & ACO_FLAG_YIELD_EXT_SYS) != 0u) {
            yieldInfo = rawHash; code = ACO_STATUS_YIELD_SYSCALL;
        } else {
            code = ACO_STATUS_ABORT;
        }
        return 2;
    }

    // Step ops: 0 validate the span, 1 copy va1 -> va0, 2 fill va0, 3 copy window aWin -> va0,
    // 4 copy va0 -> lane words at aWin, 5 compare va0 with va1, 6 store the compare result at va0.
    int cmpDiff = 0;
    [[dont_unroll]] for (uint stp = 0u; stp < nSteps; stp++) {
        uint stepOp = 0u, stepLen = 0u, aWin = 0u;
        uint64_t va0 = r1, va1 = r2;
        bool wr0 = true, hasVa1 = false, stepBack = false;
        uint fillRep32 = (uint(r2) & 255u) * 0x01010101u;
        if (sysId <= 5u) {
            if (stp == 0u) {
                stepLen  = uint(r3);
                stepOp   = (sysId == 4u) ? 2u : ((sysId == 5u) ? 5u : 1u);
                wr0      = (sysId != 5u);
                hasVa1   = (sysId != 4u);
                stepBack = (sysId == 3u && r1 > r2 && r1 < r2 + uint64_t(stepLen));
            } else {
                va0 = r4; stepLen = 4u; stepOp = 6u;
            }
        } else if (sysId == 6u || sysId == 8u) {
            stepLen = (sysId == 6u) ? uint(r2) : 32u;
            wr0 = false;
        } else if (sysId == 12u || sysId == 13u) {
            stepLen = (sysId == 12u) ? 40u : 24u;
            stepOp  = 3u;
            aWin    = WIN_SRC_PROG | ((sysId == 12u) ? 0u : 10u);
        } else if (sysId == 20u) {
            stepLen = uint(r2);
            stepOp  = hasRetSlot ? 4u : 0u;
            wr0     = false;
            aWin    = retBase + 8u;
        } else {
            // sol_get_return_data: validate the program-id slot, copy the data, copy the program id
            stepOp = (stp != 0u && hasRetSlot) ? 3u : 0u;
            if (stp == 1u) {
                stepLen = uint(min(uint64_t(retDataLen), r2));
                aWin    = WIN_SRC_LANE | (retBase + 8u);
            } else {
                va0 = r3; stepLen = 32u;
                aWin = WIN_SRC_LANE | retBase;
            }
        }

        uint pos = 0u, rem0 = 0u, rem1 = 0u, w0 = 0u, rel0 = 0u, w1 = 0u, rel1 = 0u;
        bool checked0 = false, checked1 = !hasVa1;
        [[dont_unroll]] for (;;) {
            bool needResolve = false, ask1 = false, qWr = false;
            uint64_t qVa = 0ul; uint qSz = 0u;
            if (!checked1)      { ask1 = true; qVa = va1; qSz = stepLen; qWr = false; needResolve = true; }
            else if (!checked0) { qVa = va0; qSz = stepLen; qWr = wr0;   needResolve = true; }
            else if (pos >= stepLen || stepOp == 0u) break;
            else if (rem0 == 0u) {
                uint idx0 = stepBack ? (stepLen - 1u - pos) : pos;
                qVa = va0 + uint64_t(idx0); qSz = stepBack ? 1u : (stepLen - pos); qWr = wr0; needResolve = true;
            } else if (hasVa1 && rem1 == 0u) {
                ask1 = true;
                uint idx1 = stepBack ? (stepLen - 1u - pos) : pos;
                qVa = va1 + uint64_t(idx1); qSz = stepBack ? 1u : (stepLen - pos); qWr = false; needResolve = true;
            }
            if (needResolve) {
                uint qw, qr, qs;
                if (!resolveSpan(qVa, qSz, qWr, qw, qr, qs)) return 2;
                if (ask1) {
                    checked1 = true;
                    if (!stepBack) { w1 = qw; rel1 = qr; rem1 = qs; }
                    else if (pos < stepLen && qSz == 1u) { w1 = qw; rel1 = qr; rem1 = 1u; }
                } else {
                    checked0 = true;
                    if (!stepBack) { w0 = qw; rel0 = qr; rem0 = qs; }
                    else if (pos < stepLen && qSz == 1u) { w0 = qw; rel0 = qr; rem0 = 1u; }
                }
                continue;
            }

            uint chunk = min(stepLen - pos, hasVa1 ? min(rem0, rem1) : rem0);
            uint done = 0u;
            if (!stepBack && stepOp != 5u && chunk >= 4u && (rel0 & 3u) == 0u &&
                (stepOp == 2u || stepOp == 6u ||
                 (stepOp == 1u && (rel1 & 3u) == 0u) ||
                 ((stepOp == 3u || stepOp == 4u) && (pos & 3u) == 0u))) {
                uint nw = chunk >> 2, dw0 = (w0 & WIN_OFF_MASK) + (rel0 >> 2);
                [[dont_unroll]] for (uint k = 0u; k < nw; k++) {
                    if (stepOp == 4u) {
                        L_ST32(aWin + (pos >> 2) + k, readWinWord(w0, (rel0 >> 2) + k));
                    } else {
                        uint v32 = (stepOp == 2u) ? fillRep32
                                 : ((stepOp == 6u) ? uint(cmpDiff)
                                 : ((stepOp == 3u) ? readWinWord(aWin, (pos >> 2) + k)
                                                   : readWinWord(w1, (rel1 >> 2) + k)));
                        L_ST32(dw0 + k, v32);
                    }
                }
                done = nw * 4u;
            }
            [[dont_unroll]] for (uint k = done; k < chunk; k++) {
                uint r0b = rel0 + k, p = pos + k;
                if (stepOp == 4u) {
                    uint b = (readWinWord(w0, r0b >> 2) >> ((r0b & 3u) * 8u)) & 255u;
                    uint rw = aWin + (p >> 2), rsh = (p & 3u) * 8u;
                    L_ST32(rw, (L_LD32(rw) & ~(255u << rsh)) | (b << rsh));
                } else if (stepOp == 5u) {
                    uint r1b = rel1 + k;
                    uint a = (readWinWord(w0, r0b >> 2) >> ((r0b & 3u) * 8u)) & 255u;
                    uint b = (readWinWord(w1, r1b >> 2) >> ((r1b & 3u) * 8u)) & 255u;
                    if (a != b) { cmpDiff = int(a) - int(b); pos = stepLen; chunk = 0u; break; }
                } else {
                    uint b = (stepOp == 2u) ? (fillRep32 & 255u)
                           : ((stepOp == 6u) ? ((uint(cmpDiff) >> ((p & 3u) * 8u)) & 255u)
                           : ((stepOp == 3u) ? ((readWinWord(aWin, p >> 2) >> ((p & 3u) * 8u)) & 255u)
                                             : ((readWinWord(w1, (rel1 + k) >> 2) >> (((rel1 + k) & 3u) * 8u)) & 255u)));
                    uint lw = (w0 & WIN_OFF_MASK) + (r0b >> 2), sh = (r0b & 3u) * 8u;
                    L_ST32(lw, (L_LD32(lw) & ~(255u << sh)) | (b << sh));
                }
            }
            if (pos >= stepLen) break;
            pos += chunk;
            rel0 += chunk; rem0 -= chunk;
            if (hasVa1) { rel1 += chunk; rem1 -= chunk; }
        }
    }
    if (sysId == 20u) retDataLen = uint(r2);
    r0 = (sysId == 23u) ? uint64_t(retDataLen) : 0ul;
    return 0;
}

#if !defined(ACO_SLIM_HOT) || defined(ACO_NEED_EVAL_ALU)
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
#endif

bool tryLookupHotPc(uint targetPc, int64_t availCu, out uint outFn, out uint outLb);

#ifndef ACO_SLIM_HOT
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
#endif

// `resume` loads a parked continuation instead of starting the lane at its entry point, and
// runs only lanes parked at exactly `resumeStatus`. Execution tiers resume
// ACO_STATUS_YIELD_COLD (runnable at `pc`); a service resumes the yield code it serves
// (the crypto service: ACO_STATUS_YIELD_CRYPTO) and parks the lane at YIELD_COLD once its
// effects are applied. Lanes waiting on another service stay untouched, so resume
// dispatches can be chained in one command buffer without ever skipping a syscall.
bool initLaneState(bool resume, uint resumeStatus) {
    uint lid    = gl_GlobalInvocationID.x;
    uint stride = ZONE_COW + cfg.cowLines * 17u;
    laneBaseIdx = (lid & ~31u) * stride + (lid & 31u);

    uint cProg  = cfg.flagsAndProg >> 16;

    if (resume && L_LD32(1u) != resumeStatus) return false;

    patVecOff   = L_LD32(0u);
    uvec4 ph0   = shared_arena[patVecOff];
    uvec4 ph1   = shared_arena[patVecOff + 1u];

    progIdx     = (ph0.x != 0xffffffffu) ? (ph0.x & 65535u) : cProg;
    lutVecOff   = ph1.x + ph0.y;

    uvec4 p0    = prog_arena[4u + 4u * progIdx];
    uvec4 p1    = prog_arena[4u + 4u * progIdx + 1u];
    uint entPc  = p0.z;
    sbpfVer     = p0.w;
    roWordOff   = p1.x;
    roLen       = p1.y;

    code = ACO_STATUS_OK;
    yieldInfo = 0u;

    if (resume) {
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
    return true;
}

void saveContinuation() {
    L_ST32(1u, code);
    L_ST64(2u, uint64_t(cu));
    L_ST64(4u, r0);
    L_ST32(29u, (heapTop & 65535u) | (retDataLen << 16));
    if (code >= ACO_STATUS_YIELD_SYSCALL && code <= ACO_STATUS_YIELD_CRYPTO) {
        L_ST64( 6u, r1); L_ST64( 8u, r2); L_ST64(10u, r3); L_ST64(12u, r4); L_ST64(14u, r5);
        L_ST64(16u, r6); L_ST64(18u, r7); L_ST64(20u, r8); L_ST64(22u, r9); L_ST64(24u, r10);
        L_ST32(26u, pc);
        L_ST32(27u, (depth & 65535u) | ((progIdx & 255u) << 16) | ((cpiLevel & 255u) << 24));
        L_ST32(28u, yieldInfo);
    }
    L_ST32(30u, cowCount);
    L_ST32(31u, vmCalls);
}
#endif // ACO_QUOTE_IO
