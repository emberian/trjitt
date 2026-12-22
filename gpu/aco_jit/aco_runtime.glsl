// Unified-arena Wave32 sBPF runtime shared by every emitted shader (Tier-0, Tier-1, the crypto
// service, the quote I/O kernel). Mesa inlines every GLSL call, and the costliest instruction
// site in a shader sets its register demand and so how many waves a SIMD can hold, which shapes
// the code below:
//   - the exact address resolver `resolveSpan` has one call site in the syscall engine and one in
//     `memoryOpCold`; the hot tier uses the straight-line window resolvers instead;
//   - `ACO_SLIM_HOT` drops the interpreter (`runColdLoop`, `evalAlu`, `evalJump`) from a Tier-1
//     shader: lanes that need it park at ACO_STATUS_YIELD_COLD for a chained Tier-0 dispatch;
//   - SHA-256, the Ed25519 on-curve test and the rare syscalls (sol_log_data, sol_get_sysvar) exist
//     only under `ACO_HAS_PDA`, which only the crypto service defines: other shaders park such
//     syscalls at ACO_STATUS_YIELD_CRYPTO;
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

// Fixed for the life of a context, so compiled stages have them as constants
#ifdef ACO_ZONES
const uvec4 k_zones = ACO_ZONES;
#define STACK_WORDS k_zones.x
#define HEAP_WORDS  k_zones.y
#define FRAME_WORDS k_zones.z
#define COW_LINES   k_zones.w
#else
#define STACK_WORDS cfg.stackWords
#define HEAP_WORDS  cfg.heapWords
#define FRAME_WORDS cfg.frameWords
#define COW_LINES   cfg.cowLines
#endif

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
const uint ACO_STATUS_PROG_ERR      = 10u;
const uint ACO_STATUS_RUNNING       = 255u;

const uint ACO_STATUS_YIELD_SYSCALL = 240u;
const uint ACO_STATUS_YIELD_CPI     = 241u;
const uint ACO_STATUS_YIELD_COLD    = 242u;
const uint ACO_STATUS_YIELD_CRYPTO  = 243u;
const uint ACO_STATUS_WAIT_CHILD    = 245u; // a CPI caller; its callee runs in the lane one level up
const uint ACO_STATUS_WAIT_LAYOUT   = 246u; // a CPI whose callee input layout the host has not built yet
// The device cannot run this call exactly (lane stack, frame, heap or overlay capacity, an account
// growing in place, a syscall no stage implements). Final for the device; it says nothing about
// what the guest would have done, so the caller reruns the call on a CPU engine.
const uint ACO_STATUS_NEEDS_CPU     = 244u;

const uint ACO_FLAG_RESUME          = 1u;
const uint ACO_FLAG_YIELD_ON_COLD   = 2u;
const uint ACO_FLAG_YIELD_EXT_SYS   = 4u;
const uint ACO_FLAG_YIELD_ON_CPI    = 8u;
const uint ACO_FLAG_QUOTE_INIT      = 16u;
const uint ACO_FLAG_QUOTE_RECEIPT   = 32u;
const uint ACO_FLAG_LISTED          = 64u;  // workgroup k runs lane group lane_w[cfg.laneBase + k]
const uint ACO_FLAG_REENTER         = 128u; // Tier-0 parks a lane that reaches a compiled hot entry

const uint SEG_WRITABLE             = 0x80000000u;
const uint SEG_COW_SLAB             = 0x40000000u;
const uint SEG_LANE_PRIV            = 0x20000000u;
const uint SEG_EXACT_ELSEWHERE      = 0x10000000u; // an access that leaves the segment upward may be legal: NEEDS_CPU
const uint SEG_PRIV_MASK            = 0x0fffffffu;

const uint WIN_SRC_LANE             = 0x00000000u;
const uint WIN_SRC_SHARED           = 0x80000000u;
const uint WIN_SRC_PROG             = 0xc0000000u;
const uint WIN_OFF_MASK             = 0x3fffffffu;

const uint MODE_HOT                 = 0u;
const uint MODE_COLD                = 1u;
const uint MODE_DONE                = 2u;
const uint MODE_SYSCALL             = 3u;
const uint MODE_WIN_MISS            = 4u;
const uint MODE_MEM                 = 5u;
const uint EXIT_FN                  = 0xffffffffu;

const uint HDR = 56u; // lane header words (aco_continuation_t)
const uint HDR_STK_TOUCH = 40u /* 16 words */, HDR_HEAP_TOUCH = 33u, HDR_TRACE = 35u,
           HDR_PARENT = 36u; // 1 + the lane waiting on this one (0: a root call)
const uint HDR_ACCT_TOUCH = 32u, HDR_ACCT_TOUCH_HI = 37u; // see markHeader
const uint HDR_NEXT = 38u, HDR_CHAIN = 39u; // the transaction's next top-level call; waiting for it
const uint GUEST_STACK_BYTES = 262144u;
const uint ZONE_STACK = HDR;
#ifndef ACO_STAGE
#define ACO_STAGE 0u // the scheduler stage this shader is; 0 is Tier-0
#endif
#define ZONE_FRAMES   (HDR + STACK_WORDS)
#define ZONE_PRIV     (HDR + STACK_WORDS + FRAME_WORDS)
#define ZONE_HEAP     (HDR + STACK_WORDS + FRAME_WORDS + cfg.privWords)
#define ZONE_COW      (HDR + STACK_WORDS + FRAME_WORDS + cfg.privWords + HEAP_WORDS)
#define L_IDX(w)      (laneBaseIdx + ((w) << 5))
#define L_LD32(w)     (lane_w[L_IDX(w)])
#define L_ST32(w, v)  (lane_w[L_IDX(w)] = (v))
#define L_LD64(w)     (uint64_t(L_LD32(w)) | (uint64_t(L_LD32((w) + 1u)) << 32))
#define L_ST64(w, v)  do { uint _w = (w); uint64_t _v = (v); L_ST32(_w, uint(_v)); L_ST32(_w + 1u, uint(_v >> 32)); } while (false)

// Header word 1: status | stage to run next << 8 | round << 16. The stages of a round run at once and
// their group lists overlap, so this one word decides who may take a lane, and a lane written in the
// current round is nobody's until the next: its other words may not be visible yet. Rounds are
// numbered 1..255 in turn; 0 is a dispatch outside a round.
#define ROUND ((cfg.flagsAndProg >> 8) & 255u)
uint laneWord(uint status, uint stage) { return status | (stage << 8) | (ROUND << 16); }
bool thisRound(uint word)              { return ROUND != 0u && ((word >> 16) & 255u) == ROUND; }

// Registers decide how many waves a SIMD can hold, and a batch slows down by half once its groups no
// longer all fit (16,384 lanes are 6.4 waves per SIMD on a Radeon RX 6750 XT). A compiled stage runs
// one program, so what depends on the program alone is a constant there, r10 follows from the call
// depth unless the program can change it, and what a stage never changes stays in the lane header.
uint64_t r0, r1, r2, r3, r4, r5, r6, r7, r8, r9;
#ifdef ACO_R10_BY_DEPTH
#define r10 (0x200000000ul + (uint64_t(depth + 1u) << 12))
#else
uint64_t r10;
#endif
int64_t  cu;
uint     pc, depth, code, mode, fn_id, next_lb;
uint     pendingSysId, pendingSysHash, pendingNextMode;
uint64_t memAddr, memVal;     // MODE_MEM: one load (into register memReg) or store (memReg == 16) of
uint     memSize, memReg;     // memSize bytes that the window resolvers cannot serve
uint     heapTop, retDataLen, cowCount, cowBloom, yieldInfo;
uint     patVecOff, lutVecOff, laneBaseIdx;
#ifdef ACO_COMPILED_STAGE
#define progIdx   ACO_PROG_IDX
#define sbpfVer   ACO_SBPF_VER
#define roWordOff ACO_RO_WORD
#define roLen     ACO_RO_LEN
#define cpiLevel  (L_LD32(27u) >> 24)
#else
uint     progIdx, sbpfVer, roWordOff, roLen, vmCalls, cpiLevel;
#endif
#ifndef ACO_COMPILED_STAGE
uint64_t stkTouch[8];         // chunks of the lane's stack written since they were last zero
#endif
uint     heapTouch;           // the same for the heap
#ifndef ACO_COMPILED_STAGE
uint64_t acctTouch;           // see markHeader
#endif
bool     coldOnly;            // this lane's next step belongs to Tier-0 even if `pc` is a hot entry

// The lane this invocation runs: its own index, or a member of a listed 32-lane group.
uint laneId() {
    if ((cfg.flagsAndProg & ACO_FLAG_LISTED) == 0u) return gl_GlobalInvocationID.x;
    return lane_w[cfg.laneBase + gl_WorkGroupID.x] * 32u + gl_LocalInvocationID.x;
}

// Touch masks: one bit per chunk of a zone, 512 bits for the stack and 32 for the heap, chunk = the
// smallest power of two >= 64 words that covers the zone in that many bits. Every store into the
// stack or heap marks its chunks, and a lane's next call clears exactly the marked ones.
uint touchShift(uint zoneWords, int logBits, int least) { return uint(max(least, findMSB(max(zoneWords, 2u) - 1u) + 1 - logBits)); }
#define STK_SHIFT  touchShift(STACK_WORDS, 9, 5)
#define HEAP_SHIFT touchShift(HEAP_WORDS, 5, 6)
uint touchRange(uint firstWord, uint lastWord, uint sh) {
    uint a = firstWord >> sh;
    return ((2u << ((lastWord >> sh) - a)) - 1u) << a;
}
//
// A compiled stage keeps no stack mask in registers. Eight of them, carried through every block and
// updated by a choice of word at every mark, cost more than the marks are worth: it ORs into the
// lane's header instead, which nothing waits for and only a later round reads.
#ifdef ACO_COMPILED_STAGE
void markWord(uint k, uint bits) { atomicOr(lane_w[L_IDX(HDR_STK_TOUCH + k)], bits); }
#endif
// Chunks a..b of the stack
void markChunks(uint a, uint b) {
#ifdef ACO_COMPILED_STAGE
    [[dont_unroll]] for (uint k = a >> 5; k <= (b >> 5); k++) {
        uint lo = max(a, 32u * k) & 31u, hi = min(b, 32u * k + 31u) & 31u;
        markWord(k, ((2u << (hi - lo)) - 1u) << lo);
    }
#else
    [[unroll]] for (uint k = 0u; k < 8u; k++) {
        uint lo = max(a, 64u * k), hi = min(b, 64u * k + 63u);
        if (lo <= hi) stkTouch[k] |= ((2ul << (hi - lo)) - 1ul) << (lo - 64u * k);
    }
#endif
}
void markStack(uint firstWord, uint lastWord) { markChunks(firstWord >> STK_SHIFT, lastWord >> STK_SHIFT); }
// Compiled code knows which 128-byte chunks of its frame a superblock's r10-relative stores hit: bit c
// of `chunks` is [r10 - 4096 + 128 c, + 128). Larger chunks take the range of words below r10 instead.
#ifdef ACO_COMPILED_STAGE
void markFrame(uint chunks, uint far, uint near) {
    if (STK_SHIFT != 5u) { markStack((uint(r10) - far) >> 2, (uint(r10) - near) >> 2); return; }
    uint f = (uint(r10) >> 12) - 1u;
    markWord(f, chunks);
}
// Chunks c0 and c1 >= c0, at most one apart, when `ok`
void markPair(uint c0, uint c1, bool ok) {
    if (!ok) return;
    markWord(c0 >> 5, (1u << (c0 & 31u)) | ((c1 >> 5) == (c0 >> 5) ? 1u << (c1 & 31u) : 0u));
    if ((c1 >> 5) != (c0 >> 5)) markWord(c1 >> 5, 1u << (c1 & 31u));
}
#else
void markFrame(uint chunks, uint far, uint near) { markStack((uint(r10) - far) >> 2, (uint(r10) - near) >> 2); }
#endif
void clearChunks(uint zone, uint zoneWords, uint mask, uint sh) {
    [[dont_unroll]] while (mask != 0u) {
        uint b = uint(findLSB(mask));
        mask &= mask - 1u;
        // zones and chunks are whole multiples of eight words
        uint end = min((b + 1u) << sh, zoneWords);
        [[dont_unroll]] for (uint w = b << sh; w < end; w += 8u) {
            [[unroll]] for (uint j = 0u; j < 8u; j++) L_ST32(zone + w + j, 0u);
        }
    }
}
// Zero what the lane's last call wrote, by the masks in its header
void clearTouched() {
    [[unroll]] for (uint k = 0u; k < 16u; k++) {
        uint m = L_LD32(HDR_STK_TOUCH + k), at = (32u * k) << STK_SHIFT;
        if (m != 0u) clearChunks(ZONE_STACK + at, STACK_WORDS - at, m, STK_SHIFT);
    }
    clearChunks(ZONE_HEAP, HEAP_WORDS, L_LD32(HDR_HEAP_TOUCH), HEAP_SHIFT);
}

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

// Lane words [dst, dst + n) <- SharedArena words [src, src + n), eight per turn with every load ahead
// of every store: a load from any buffer waits for the stores before it, so a word-by-word copy
// costs a memory round trip per word.
void copyFromShared(uint dst, uint src, uint n) {
    [[dont_unroll]] for (uint w = 0u; w < n; w += 8u) {
        uint v[8];
        [[unroll]] for (uint j = 0u; j < 8u; j++) v[j] = sharedLoad32(src + min(w + j, n - 1u));
        [[unroll]] for (uint j = 0u; j < 8u; j++) if (w + j < n) L_ST32(dst + w + j, v[j]);
    }
}

// Whether the current lane's program changed only what it may: every account's key, owner and length
// as serialized, lamports moved only between writable accounts, out of accounts it owns, and in
// balance. Account table entry a: (input offset, header word, bit 0 signer | 1 writable |
// 2 executable | 3 owned | 4 data in overlay lines | first index << 8, data length), (snapshot word, and the
// first three words of the key for the CPI service's search), header and snapshot words relative to ZONE_PRIV.
//
// Only accounts whose header a store may have reached since the last look (markHeader) can fail, or
// count towards the balance: the others hold what their snapshot says. An account that passed is
// taken off the mask unless its lamports moved. The lane is parked, so the mask is in its header.
bool verifyAccounts() {
    uvec4 ph3 = shared_arena[patVecOff + 3u];
    uint img = shared_arena[patVecOff + 2u].x;
    uint mask[2] = uint[](L_LD32(HDR_ACCT_TOUCH), L_LD32(HDR_ACCT_TOUCH_HI)), left[2] = uint[](0u, mask[1] & 0x80000000u);
    uint64_t net = 0ul;
    [[dont_unroll]] for (uint a = 0u; a < ph3.y; a++) {
        if (a < 63u) { // on to the next marked account; bit 63 stands for all from 63 on
            uint rest = mask[a >> 5] >> (a & 31u);
            if (rest == 0u) { a |= 31u; continue; }
            a += uint(findLSB(rest));
        }
        if (a >= ph3.y || (a >= 63u && (mask[1] >> 31) == 0u)) break;
        uvec4 e = shared_arena[(ph3.x >> 2) + 2u * a];
        if ((e.z >> 8) != a) continue;
        // unrolled: the 36 loads of an account are in flight together
        uint diff = 0u;
        [[unroll]] for (uint w = 2u; w < 22u; w++) {
            if (w != 18u && w != 19u) diff |= L_LD32(ZONE_PRIV + e.y + w) ^ sharedLoad32(img + e.y + w);
        }
        if (diff != 0u) return false;
        uint64_t was = L_LD64(ZONE_PRIV + shared_arena[(ph3.x >> 2) + 2u * a + 1u].x), now = L_LD64(ZONE_PRIV + e.y + 18u);
        if (was != now && ((e.z & 2u) == 0u || (now < was && (e.z & 8u) == 0u))) return false;
        if (was != now && a < 63u) left[a >> 5] |= 1u << (a & 31u);
        net += now - was;
    }
    if (net != 0ul) return false;
    L_ST32(HDR_ACCT_TOUCH, left[0]); L_ST32(HDR_ACCT_TOUCH_HI, left[1]);
    return true;
}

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

// The end of ZONE_FRAMES holds, from the top down: published return data (program id + 1,024
// bytes, 264 words), the hash message buffer (144 words) and the signers a CPI derived (32 words).
// Smaller zones leave the later parts out; call records stay below whatever is there.
#define FRAME_RESERVE (FRAME_WORDS >= 512u ? 440u : (FRAME_WORDS >= 264u ? 264u : 0u))
#define HASH_SCRATCH  (ZONE_FRAMES + FRAME_WORDS - ((FRAME_WORDS >= 408u) ? 408u : 144u))
#define SIGNER_BASE   (ZONE_FRAMES + FRAME_WORDS - 440u)

#ifdef ACO_COMPILED_STAGE
// The innermost call record of a compiled stage stays in registers until another call needs the
// place: most calls return before that and need no load. spillFrame() writes the registers where a
// record belongs, for the next call and before the lane leaves the shader.
uint64_t top6, top7, top8, top9;
uint     topHint;
bool     topHeld;
void spillFrame() {
    if (!topHeld) return;
    topHeld = false;
    uint base = ZONE_FRAMES + (depth - 1u) * 12u;
    L_ST64(base + 0u, top6);
    L_ST64(base + 2u, top7);
    L_ST64(base + 4u, top8);
    L_ST64(base + 6u, top9);
}
#endif

bool pushCallFrame(uint retPc, uint hotHint) {
    if (depth >= 63u) { code = ACO_STATUS_CALL_DEPTH; return false; }
    bool bump = (sbpfVer == 0u || sbpfVer == 3u);
    if ((depth + 1u) * 12u > FRAME_WORDS - FRAME_RESERVE ||
        (bump && (depth + 2u) * 1024u > STACK_WORDS)) {
        code = ACO_STATUS_NEEDS_CPU;
        return false;
    }
#ifdef ACO_COMPILED_STAGE
    spillFrame();
    top6 = r6; top7 = r7; top8 = r8; top9 = r9;
    topHint = hotHint;
    topHeld = true;
#else
    uint base = ZONE_FRAMES + depth * 12u;
    L_ST64(base + 0u, r6);
    L_ST64(base + 2u, r7);
    L_ST64(base + 4u, r8);
    L_ST64(base + 6u, r9);
#endif
    L_ST64(ZONE_FRAMES + depth * 12u + 8u, r10);
    L_ST32(ZONE_FRAMES + depth * 12u + 10u, retPc);
    L_ST32(ZONE_FRAMES + depth * 12u + 11u, hotHint);
    depth++;
#ifndef ACO_R10_BY_DEPTH
    if (bump) r10 += 4096ul;
#endif
    return true;
}

uint popCallFrame() {
    depth--;
#ifdef ACO_COMPILED_STAGE
    if (topHeld) {
        topHeld = false;
        r6 = top6; r7 = top7; r8 = top8; r9 = top9;
#ifndef ACO_R10_BY_DEPTH
        r10 = L_LD64(ZONE_FRAMES + depth * 12u + 8u);
#endif
        if ((topHint >> 24) != ACO_STAGE) pc = L_LD32(ZONE_FRAMES + depth * 12u + 10u); // else it goes on by the hint
        return topHint;
    }
#endif
    uint base = ZONE_FRAMES + depth * 12u;
    r6  = L_LD64(base + 0u);
    r7  = L_LD64(base + 2u);
    r8  = L_LD64(base + 4u);
    r9  = L_LD64(base + 6u);
#ifndef ACO_R10_BY_DEPTH
    r10 = L_LD64(base + 8u);
#endif
    pc  = L_LD32(base + 10u);
    return L_LD32(base + 11u);
}

// A store that starts `rel` bytes into an input segment. `info` of a lane-private segment: bits 8..15
// are 1 + the account whose header it holds (at most 63, which then means "63 or later"; 0: none),
// bits 16..29 the offset at which that header ends.
void markHeader(bool isInput, uint rel, uint info) {
    uint k = (info >> 8) & 255u;
    bool hit = isInput && k != 0u && rel < ((info >> 16) & 0x3fffu);
#ifdef ACO_COMPILED_STAGE
    if (hit) atomicOr(lane_w[L_IDX(k > 32u ? HDR_ACCT_TOUCH_HI : HDR_ACCT_TOUCH)], 1u << ((k - 1u) & 31u));
#else
    acctTouch |= hit ? (1ul << ((k - 1u) & 63u)) : 0ul;
#endif
}

#if !defined(ACO_TIER0_ONLY) || defined(ACO_PROFILE)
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
// arena at word z & 0x7fffffff instead), w = bit 0 writable, bits 8..29 see markHeader, bit 31 COW
// slab with the segment tag in bits 24..30. The page index is clamped so both loads are unconditional.
//
// Consecutive accesses mostly stay in one segment (an account's header, its data), so the last one
// found is kept: an address inside it needs no descriptor load, and one outside the input region
// (`isInput` false) none either. A load costs a memory round trip that everything after it waits for.
uvec4 segHit; // y == 0: none yet
uvec4 inputSeg(uint lo, bool isInput) {
    if (isInput && lo - segHit.x >= segHit.y) {
        uint e = lutVecOff + 2u * min(lo >> 11, 511u);
        uvec4 a = shared_arena[e], b = shared_arena[e + 1u];
        segHit = mix(a, b, bvec4(b.y != 0u && lo >= b.x));
    }
    return segHit;
}

// With alignMask 3 the window starts on a word, so every access through it has a compile-time
// byte position inside its words; with alignMask 0 the caller adds (address & 3) itself.
uint fastResolveInputWord(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint lo = uint(a);
    uvec4 s = inputSeg(lo, uint(a >> 32) == 4u);
    uint rel = lo - s.x;
    uint ok = uint((a >> 32) == 4ul) & uint((lo >> 11) < 512u) & uint(s.z < 0x80000000u) &
              uint(spanBytes <= s.y) & uint(rel <= s.y - spanBytes) & uint((lo & alignMask) == 0u) &
              (needWrite ? (s.w & 1u) : 1u);
    if (needWrite) markHeader(ok != 0u, rel, s.w);
    return (ok != 0u) ? (ZONE_PRIV + s.z + ((lo - (s.x & ~3u)) >> 2)) : 0xffffffffu;
}

uint fastResolveRwWord(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint hi = uint(a >> 32), lo = uint(a);
    uvec4 s = inputSeg(lo, hi == 4u);
    bool inLut = (hi == 4u), isStk = (hi == 2u), isHp = (hi == 3u);
    uint segLo  = inLut ? s.x : 0u;
    uint segLen = inLut ? s.y : (isStk ? STACK_WORDS * 4u : (isHp ? HEAP_WORDS * 4u : 0u));
    uint base   = inLut ? (ZONE_PRIV + s.z) : (isStk ? ZONE_STACK : ZONE_HEAP);
    uint rel = lo - segLo;
    uint ok = uint(spanBytes <= segLen) & uint(rel <= segLen - spanBytes) & uint((lo & alignMask) == 0u) &
              (inLut ? (uint((lo >> 11) < 512u) & uint(s.z < 0x80000000u) & (needWrite ? (s.w & 1u) : 1u)) : 1u);
    if (needWrite) {
        // A window is at most 96 bytes, so it marks one or two chunks
        uint ts = 2u + (isStk ? STK_SHIFT : HEAP_SHIFT), c0 = (lo >> ts) & 511u, c1 = ((lo + spanBytes - 1u) >> ts) & 511u;
        uint64_t b0 = 1ul << (c0 & 63u), b1 = 1ul << (c1 & 63u);
        bool st = isStk && ok != 0u;
#ifdef ACO_COMPILED_STAGE
        markPair(c0, c1, st);
#else
        [[unroll]] for (uint k = 0u; k < 8u; k++) {
            stkTouch[k] |= (st && (c0 >> 6) == k ? b0 : 0ul) | (st && (c1 >> 6) == k ? b1 : 0ul);
        }
#endif
        heapTouch |= (isHp  && ok != 0u) ? uint(b0 | b1) : 0u;
        markHeader(inLut && ok != 0u, rel, s.w);
    }
    return (ok != 0u) ? (base + ((lo - (segLo & ~3u)) >> 2)) : 0xffffffffu;
}

// Read-only resolve: bits 30..31 of the result name the source (0 lane, 1 program rodata,
// 2 shared arena); the rest is the word index in that source.
uint fastResolveRoWord(uint64_t a, uint spanBytes, uint alignMask) {
    uint hi = uint(a >> 32), lo = uint(a);
    uvec4 s = inputSeg(lo, hi == 4u);
    bool inLut = (hi == 4u), isStk = (hi == 2u), isHp = (hi == 3u);
    bool isRo  = (hi == ((sbpfVer == 3u) ? 0u : 1u));
    uint segLo  = inLut ? s.x : 0u;
    uint segLen = inLut ? s.y : (isRo ? roLen : (isStk ? STACK_WORDS * 4u : (isHp ? HEAP_WORDS * 4u : 0u)));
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

// Resolvers for an access whose region the profile knows: nearly every load or store of a program only
// ever sees one. A few instructions each instead of a choice between all regions, and what they
// return is a plain word index of the lane, the shared arena or the program arena. An address
// elsewhere is a miss like any other.
#ifdef ACO_COMPILED_STAGE
uint stackWindow(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint lo = uint(a);
    bool ok = uint(a >> 32) == 2u && lo <= STACK_WORDS * 4u - spanBytes && (lo & alignMask) == 0u;
    if (needWrite) markPair(lo >> (2u + STK_SHIFT), (lo + spanBytes - 1u) >> (2u + STK_SHIFT), ok);
    return ok ? ZONE_STACK + (lo >> 2) : 0xffffffffu;
}
uint heapWindow(uint64_t a, uint spanBytes, uint alignMask, bool needWrite) {
    uint lo = uint(a);
    bool ok = uint(a >> 32) == 3u && lo <= HEAP_WORDS * 4u - spanBytes && (lo & alignMask) == 0u;
    if (needWrite && ok) heapTouch |= (1u << (lo >> (2u + HEAP_SHIFT))) | (1u << ((lo + spanBytes - 1u) >> (2u + HEAP_SHIFT)));
    return ok ? ZONE_HEAP + (lo >> 2) : 0xffffffffu;
}
uint rodataWindow(uint64_t a, uint spanBytes, uint alignMask) {
    uint lo = uint(a);
    bool ok = uint(a >> 32) == (sbpfVer == 3u ? 0u : 1u) && spanBytes <= roLen && lo <= roLen - spanBytes && (lo & alignMask) == 0u;
    return ok ? roWordOff + (lo >> 2) : 0xffffffffu;
}
#ifdef ACO_HAS_COW
uint sharedWindow(uint64_t a, uint spanBytes, uint alignMask) {
    uint lo = uint(a);
    uvec4 s = inputSeg(lo, uint(a >> 32) == 4u);
    uint rel = lo - s.x, l0 = rel >> 6, l1 = (rel + spanBytes - 1u) >> 6;
    bool ok = uint(a >> 32) == 4u && (lo >> 11) < 512u && s.z >= 0x80000000u && spanBytes <= s.y && rel <= s.y - spanBytes && (lo & alignMask) == 0u;
    bool overlaid = s.w >= 0x80000000u && cowBloom != 0u && (l0 != l1 || (cowBloom & cowBloomBit((s.w & 0x7f000000u) | l0)) != 0u);
    return (ok && !overlaid) ? (s.z & 0x7fffffffu) + ((lo - (s.x & ~3u)) >> 2) : 0xffffffffu;
}
#endif
#endif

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
    if (sz == 0u) return true; // an empty slice may dangle

    if (reg == 2u) {
        uint lim = STACK_WORDS * 4u;
        if (sz > lim || off > lim - sz) {
            code = (sz <= GUEST_STACK_BYTES && off <= GUEST_STACK_BYTES - sz) ? ACO_STATUS_NEEDS_CPU : ACO_STATUS_ACCESS_VIOL;
            return false;
        }
        if (isWrite && sz != 0u) markStack(off >> 2, (off + sz - 1u) >> 2);
        outWinOff = ZONE_STACK; outRel = off; outSpan = lim - off;
        return true;
    }
    if (reg == 3u) {
        uint lim = HEAP_WORDS * 4u, guest = shared_arena[patVecOff + 2u].w;
        if (sz > lim || off > lim - sz) {
            code = (sz <= guest && off <= guest - sz) ? ACO_STATUS_NEEDS_CPU : ACO_STATUS_ACCESS_VIOL;
            return false;
        }
        if (isWrite && sz != 0u) heapTouch |= touchRange(off >> 2, (off + sz - 1u) >> 2, HEAP_SHIFT);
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
            // Past the end of a segment that may continue (account growth, or a header whose data is
            // mapped separately), or a store to account data the program does not own
            bool elsewhere = (seg.w & SEG_EXACT_ELSEWHERE) != 0u && off >= seg.x && off - seg.x <= seg.y + 10248u &&
                             ((off - seg.x) + sz > seg.y || isWrite);
            code = elsewhere ? ACO_STATUS_NEEDS_CPU : ACO_STATUS_ACCESS_VIOL;
            return false;
        }
        // outRel is a byte offset into the segment's backing, which starts at the word that holds
        // absolute byte (seg.x & ~3): see the phase note above the window resolvers.
        uint rel = off - seg.x, ph = seg.x & 3u;
        if ((seg.w & SEG_LANE_PRIV) != 0u) {
            if (isWrite) markHeader(true, rel, seg.z);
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
                if (cowCount >= COW_LINES) { code = ACO_STATUS_NEEDS_CPU; return false; }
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

#if !defined(ACO_SLIM_HOT) || defined(ACO_HAS_PDA) || defined(ACO_HAS_CPI) || defined(ACO_PDA_MEMO) || defined(ACO_NEED_MEMOP)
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

// The 32 bytes at byte `b` of a window as eight words, at any alignment. Word indices are held at
// `last`, the word of the last byte the caller resolved, so every load is inside that span. One
// branch on the window's source, then nine loads nothing separates.
void winWords8(uint winOff, uint b, uint last, out uint v[8]) {
    uint base = winOff & WIN_OFF_MASK, tag = winOff & 0xc0000000u, w = b >> 2, x[9];
    if (tag == WIN_SRC_LANE) {
        [[unroll]] for (uint j = 0u; j < 9u; j++) x[j] = L_LD32(base + min(w + j, last));
    } else if (tag == WIN_SRC_SHARED) {
        [[unroll]] for (uint j = 0u; j < 9u; j++) x[j] = sharedLoad32(base + min(w + j, last));
    } else {
        [[unroll]] for (uint j = 0u; j < 9u; j++) x[j] = progWordLoad32(base + min(w + j, last));
    }
    uint s = (b & 3u) * 8u, c = (32u - s) & 31u;
    [[unroll]] for (uint j = 0u; j < 8u; j++) v[j] = (s == 0u) ? x[j] : ((x[j] >> s) | (x[j + 1u] << c));
}

#ifdef ACO_PDA_MEMO
// Program-address memo. A derived address is a pure function of the deriving program's id and the
// seeds, so one that the crypto service has computed is kept by its exact key and later calls with
// the same key take the result without the hash and the curve test.
//
// Key, in the lane's hash scratch: a header word (kind | seeds << 8 | key words << 16; kind 1 =
// sol_try_find_program_address, 2 = sol_create_program_address and CPI signers), the seed lengths
// as 16 bytes, the program id, and the seeds, each padded to 8 bytes.
// Table: shared_arena[0] = (word offset of the slots, slot mask). A slot holds the word offset of an
// entry or 0; an entry is its hash, the key, the address (8 words) and the bump.
// The crypto service posts what it computes to a queue behind the callee layout requests: MEMO_Q
// claim words, then MEMO_Q records of MEMO_REC words (key, address, bump). The host adds them to the
// table between command buffers.
const uint MEMO_Q = 64u, MEMO_REC = 152u, MEMO_PROBES = 8u, MEMO_REQ_WORDS = 1u + 8u * 68u;

uint memoHash; // of the key pdaKey built
void memoMix(uint i, uint v) { v = (v + i * 0x9e3779b1u) * 0x85ebca6bu; memoHash += (v ^ (v >> 15)) * 0xc2b2ae35u; }

// Builds the key in the hash scratch and returns its length in words, or 0 when only the exact path
// can decide: the list, a seed or the program id is not readable as one span, or there are too many
// or too long seeds. A seed is read whole, and the hash is taken from registers on the way.
uint pdaKey(uint kind, uint64_t list, uint64_t count, uint64_t progPtr, bool ownProg) {
    if (count > ((kind == 1u) ? 15ul : 16ul)) return 0u;
    uint n = uint(count), kw = 13u, lWin = 0u, lRel = 0u, lens[4] = uint[](0u, 0u, 0u, 0u), v[8];
    memoHash = 0x811c9dc5u;
    if (ownProg) {
        uvec4 a = prog_arena[4u + 4u * progIdx + 2u], b = prog_arena[4u + 4u * progIdx + 3u];
        [[unroll]] for (uint j = 0u; j < 4u; j++) { v[j] = a[j]; v[j + 4u] = b[j]; }
        [[unroll]] for (uint j = 0u; j < 8u; j++) { L_ST32(HASH_SCRATCH + 5u + j, v[j]); memoMix(5u + j, v[j]); }
    }
    // Step 0 resolves the list, step k <= n reads seed k - 1, step n + 1 the program id
    [[dont_unroll]] for (uint k = 0u; k <= (ownProg ? n : n + 1u); k++) {
        uint64_t a = list;
        uint sz = n * 16u, w, rel, span;
        if (k > n) { a = progPtr; sz = 32u; }
        else if (k != 0u) {
            winWords8(lWin, lRel + 16u * (k - 1u), (lRel + 16u * n - 1u) >> 2, v);
            if ((v[3] | uint(v[2] > 32u)) != 0u) return 0u;
            a = pair64(v[0], v[1]); sz = v[2];
            lens[(k - 1u) >> 2] |= sz << (((k - 1u) & 3u) * 8u);
        }
        if (sz == 0u) continue;
        if (!resolveSpan(a, sz, false, w, rel, span) || span < sz) { code = ACO_STATUS_OK; return 0u; }
        if (k == 0u) { lWin = w; lRel = rel; continue; }
        winWords8(w, rel, (rel + sz - 1u) >> 2, v);
        uint at = (k > n) ? 5u : kw, nw = ((sz + 7u) >> 3) * 2u;
        [[unroll]] for (uint j = 0u; j < 8u; j++) {
            uint left = sz - min(sz, 4u * j), x = (left >= 4u) ? v[j] : (v[j] & ((1u << (8u * left)) - 1u));
            if (j < nw) { L_ST32(HASH_SCRATCH + at + j, x); memoMix(at + j, x); }
        }
        if (k <= n) kw += nw;
    }
    L_ST32(HASH_SCRATCH, kind | (n << 8) | (kw << 16)); memoMix(0u, kind | (n << 8) | (kw << 16));
    [[unroll]] for (uint j = 0u; j < 4u; j++) { L_ST32(HASH_SCRATCH + 1u + j, lens[j]); memoMix(1u + j, lens[j]); }
    return kw;
}

// The table entry whose key equals the one pdaKey just built, or 0. `h` is the key's hash.
uint pdaMemoFind(uint kw, out uint h) {
    h = memoHash | 1u;
    uvec4 hd = shared_arena[0];
    if (hd.x == 0u) return 0u;
    [[dont_unroll]] for (uint p = 0u; p < MEMO_PROBES; p++) {
        uint e = sharedLoad32(hd.x + ((h + p) & hd.y));
        if (e == 0u) return 0u;
        if (sharedLoad32(e) != h) continue;
        uint diff = 0u;
        [[dont_unroll]] for (uint k = 0u; k < kw && diff == 0u; k += 8u) {
            [[unroll]] for (uint j = 0u; j < 8u; j++) {
                uint c = min(k + j, kw - 1u);
                diff |= sharedLoad32(e + 1u + c) ^ L_LD32(HASH_SCRATCH + c);
            }
        }
        if (diff == 0u) return e;
    }
    return 0u;
}

#ifdef ACO_HAS_PDA
// Hand a derivation the crypto service has just completed to the host. `queue` is the first claim
// word. One lane per key writes the record; a full neighbourhood drops it, and a later batch posts
// it again.
void pdaMemoPost(uint queue, uint kind, uint64_t list, uint64_t count, uint64_t progPtr, bool ownProg, uint z[8], uint bump) {
    uint h, kw = pdaKey(kind, list, count, progPtr, ownProg);
    if (kw == 0u || pdaMemoFind(kw, h) != 0u) return;
    [[dont_unroll]] for (uint p = 0u; p < 4u; p++) {
        uint slot = (h + p) & (MEMO_Q - 1u);
        uint was = atomicCompSwap(lane_w[queue + slot], 0u, h);
        if (was == h) return;
        if (was != 0u) continue;
        uint rec = queue + MEMO_Q + slot * MEMO_REC;
        [[dont_unroll]] for (uint k = 0u; k < kw; k++) lane_w[rec + k] = L_LD32(HASH_SCRATCH + k);
        [[dont_unroll]] for (uint k = 0u; k < 8u; k++) lane_w[rec + kw + k] = z[k];
        lane_w[rec + kw + 8u] = bump;
        return;
    }
}
#endif
#endif

#ifdef ACO_HAS_PDA
// SysvarC1ock..., SysvarRent... as little-endian words
const uint SYSVAR_IDS[16] = uint[](
    0x17d5a706u,0xc974c718u,0x98635628u,0xb65e1d69u,0xa3b85e8bu,0x5c6d4b9bu,0x215b5573u,0u,
    0x17d5a706u,0x515c2c19u,0x4cc98c21u,0x7ff14a3du,0x08eeda58u,0x44fda19bu,0x8ad9dbe3u,0u);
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
#ifndef ACO_HAS_PDA
        // Signer addresses come from the memo in the CPI service, or from the crypto service, which
        // then passes the lane on as YIELD_CPI. Without a memo the crypto service is always first.
        pc = nextPc; yieldInfo = sysId;
#ifdef ACO_SIGNER_MEMO
        code = ACO_STATUS_YIELD_CPI;
#else
        code = (r5 != 0ul) ? ACO_STATUS_YIELD_CRYPTO : ACO_STATUS_YIELD_CPI;
#endif
        return 2;
#endif
    }
    if (sysId == 14u || sysId == 15u) { code = ACO_STATUS_ABORT; return 2; }
    if (sysId == 16u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100; r0 = uint64_t(cpiLevel + 1u); return 0;
    }
    if (sysId == 17u) {
        r0 = 0ul;
        uint heapBytes = shared_arena[patVecOff + 2u].w;
        if (r2 == 0ul && r1 <= uint64_t(heapBytes - heapTop)) {
            r0 = 0x300000000ul + uint64_t(heapTop);
            heapTop = (heapTop + uint(r1) + 7u) & ~7u;
            if (heapTop > 65535u) { code = ACO_STATUS_NEEDS_CPU; return 2; } // saved as 16 bits
        }
        return 0;
    }
    if (sysId == 7u || sysId == 9u) {
        if (cu < 100) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= 100; r0 = 0ul; return 0;
    }
#ifdef ACO_HAS_PDA
    if (sysId == 19u) {
        // sol_log_data: priced and checked, nothing is recorded
        uint wOff, rel, span;
        if (r2 > 64ul) { code = ACO_STATUS_NEEDS_CPU; return 2; }
        if (!resolveSpan(r1, uint(r2) * 16u, false, wOff, rel, span)) return 2;
        int64_t cost = int64_t(100u + 100u * uint(r2));
        [[dont_unroll]] for (uint i = 0u; i < uint(r2); i++) {
            uint64_t a = memoryOpCold(r1 + uint64_t(i * 16u), 8u, false, 0ul);
            uint64_t l = memoryOpCold(r1 + uint64_t(i * 16u + 8u), 8u, false, 0ul);
            if (l > 262144ul) { code = ACO_STATUS_ACCESS_VIOL; return 2; }
            if (!resolveSpan(a, uint(l), false, wOff, rel, span)) return 2;
            cost += int64_t(l);
        }
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost; r0 = 0ul;
        return 0;
    }
    if (sysId == 22u) {
        // sol_get_sysvar over the Clock and Rent accounts; the CPU has the others
        uint wOff, rel, span, clockDiff = 0u, rentDiff = 0u;
        if (r4 > 262144ul) { code = ACO_STATUS_NEEDS_CPU; return 2; }
        int64_t cost = int64_t(100u + max(uint(r4) / 250u, 10u));
        if (cu < cost) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
        cu -= cost;
        [[dont_unroll]] for (uint i = 0u; i < 8u; i++) {
            uint k = uint(memoryOpCold(r1 + uint64_t(4u * i), 4u, false, 0ul));
            clockDiff |= k ^ SYSVAR_IDS[i]; rentDiff |= k ^ SYSVAR_IDS[8u + i];
        }
        if (code != ACO_STATUS_OK) return 2;
        uint total = (clockDiff == 0u) ? 40u : 17u, base = (clockDiff == 0u) ? 0u : 10u, n = uint(r4);
        if ((clockDiff != 0u && rentDiff != 0u) || r3 > uint64_t(total) || n > total - uint(r3)) {
            code = ACO_STATUS_NEEDS_CPU; return 2;
        }
        if (!resolveSpan(r2, n, true, wOff, rel, span)) return 2;
        [[dont_unroll]] for (uint i = 0u; i < n; i++) {
            uint j = uint(r3) + i;
            memoryOpCold(r2 + uint64_t(i), 1u, true, uint64_t((progWordLoad32(base + (j >> 2)) >> ((j & 3u) * 8u)) & 255u));
        }
        r0 = 0ul;
        return (code == ACO_STATUS_OK) ? 0 : 2;
    }
    if (sysId == 10u || sysId == 11u || sysId == 18u || sysId == 1u || sysId == 21u) {
        // One hash loop serves sol_sha256, both PDA syscalls and the signer derivation of a CPI
        // (r5 seed lists at r4, checked against the calling program's own id).
        bool isSigner = (sysId == 1u || sysId == 21u), isPda = (sysId != 10u), isSearch = (sysId == 11u);
        uint maxSlices = isSearch ? 15u : (isPda ? 16u : 64u), jobs = isSigner ? uint(r5) : 1u;
        uint wOff, rel, span;
        // Four signers fit beside the call records; malformed signer seeds are the CPU's to judge
        if (isSigner && (r5 > 4ul || FRAME_WORDS < 512u ||
                         (r5 != 0ul && !resolveSpan(r4, uint(r5) * 16u, false, wOff, rel, span)))) {
            code = ACO_STATUS_NEEDS_CPU; return 2;
        }
        uint scratchBase = HASH_SCRATCH;
        [[dont_unroll]] for (uint job = 0u; job < jobs; job++) {
            uint64_t list = r1, count = r2;
            if (isSigner) {
                list  = memoryOpCold(r4 + uint64_t(job * 16u), 8u, false, 0ul);
                count = memoryOpCold(r4 + uint64_t(job * 16u + 8u), 8u, false, 0ul);
            }
            uint n = 0u;
            if (count > uint64_t(maxSlices) || !resolveSpan(list, uint(count) * 16u, false, wOff, rel, span)) {
                code = isSigner ? ACO_STATUS_NEEDS_CPU : ACO_STATUS_CPI_ERR; return 2;
            }
            if (!isPda) {
                if (cu < 85) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
                cu -= 85;
            }
            [[dont_unroll]] for (uint i = 0u; i < uint(count); i++) {
                uint64_t a = memoryOpCold(list + uint64_t(i * 16u), 8u, false, 0ul);
                uint64_t l = memoryOpCold(list + uint64_t(i * 16u + 8u), 8u, false, 0ul);
                if (code != ACO_STATUS_OK || l > (isPda ? 32ul : 512ul) || n + uint(l) > 512u ||
                    !resolveSpan(a, uint(l), false, wOff, rel, span)) {
                    code = (isSigner || (!isPda && l <= 262144ul)) ? ACO_STATUS_NEEDS_CPU : ACO_STATUS_CPI_ERR; return 2;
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
            if (isPda && !isSigner &&
                (!resolveSpan(r3, 32u, false, wOff, rel, span) || !resolveSpan(r4, 32u, true, wOff, rel, span) ||
                 (isSearch && !resolveSpan(r5, 1u, true, wOff, rel, span)))) return 2;
            if (!isPda && !resolveSpan(r3, 32u, true, wOff, rel, span)) return 2;
            uint z[8];
            [[dont_unroll]] for (int b = 255; b >= 0; b--) {
                if (isPda && !isSigner) {
                    if (cu < 1500) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return 2; }
                    cu -= 1500;
                }
                uint m = n;
                if (isPda) {
                    if (isSearch) shaPutByte(scratchBase, m, uint(b));
                    [[dont_unroll]] for (uint i = 0u; i < 32u; i++) {
                        uint v = isSigner ? (prog_arena[4u + 4u * progIdx + 2u + (i >> 4)][(i >> 2) & 3u] >> ((i & 3u) * 8u))
                                          : uint(memoryOpCold(r3 + uint64_t(i), 1u, false, 0ul));
                        shaPutByte(scratchBase, m, v);
                    }
                    [[dont_unroll]] for (uint i = 0u; i < 21u; i++) shaPutByte(scratchBase, m, PDA_MARKER[i]);
                }
                shaDigest(scratchBase, m, z);
                if (!isPda || pdaOffCurve(z)) {
                    uint64_t outPtr = isPda ? r4 : r3;
                    [[dont_unroll]] for (uint i = 0u; i < 8u; i++) {
                        if (isSigner) L_ST32(SIGNER_BASE + job * 8u + i, z[i]);
                        else memoryOpCold(outPtr + uint64_t(i * 4u), 4u, true, uint64_t(z[i]));
                    }
                    if (isSearch) memoryOpCold(r5, 1u, true, uint64_t(uint(b)));
                    if (!isSigner) r0 = 0ul;
#ifdef ACO_PDA_MEMO
                    if (code == ACO_STATUS_OK) {
                        pdaMemoPost(cfg.laneBase + 2u * ((cfg.laneCount + 31u) >> 5) + MEMO_REQ_WORDS,
                                    isSearch ? 1u : 2u, list, count, r3, isSigner, z, uint(b));
                    }
#endif
                    break;
                }
                if (isSigner) { code = ACO_STATUS_NEEDS_CPU; return 2; }
                if (!isSearch || b == 0) { r0 = 1ul; break; }
            }
        }
        if (code != ACO_STATUS_OK) return 2;
        if (isSigner) {
            pc = nextPc; yieldInfo = sysId; code = ACO_STATUS_YIELD_CPI;
#ifdef ACO_PDA_MEMO
            yieldInfo |= 256u; // tells the CPI service that the signer addresses are in place
#endif
            return 2;
        }
        return 0;
    }
#else
#ifdef ACO_PDA_MEMO
    if (sysId == 11u || sysId == 18u) {
        // A derivation the memo holds completes here, with every check and charge of the exact path
        // (the crypto service) made first and nothing written unless all of them pass. Whatever
        // does not pass is left for the exact path to judge.
        bool search = (sysId == 11u);
        uint h, kw = pdaKey(search ? 1u : 2u, r1, r2, r3, false);
        uint e = (kw != 0u) ? pdaMemoFind(kw, h) : 0u;
        if (e != 0u) {
            uint bump = sharedLoad32(e + 9u + kw);
            int64_t cost = search ? int64_t(1500u * (256u - bump)) : 1500l;
            uint wA = 0u, relA = 0u, spanA = 0u, wB = 0u, relB = 0u;
            bool ok = cu >= cost;
            [[dont_unroll]] for (uint o = 0u; ok && o < (search ? 2u : 1u); o++) {
                uint w, rel, span;
                ok = resolveSpan(o == 0u ? r4 : r5, o == 0u ? 32u : 1u, true, w, rel, span);
                if (o == 0u) { wA = w; relA = rel; spanA = span; } else { wB = w; relB = rel; }
            }
            code = ACO_STATUS_OK;
            if (ok && (relA & 3u) == 0u && spanA >= 32u) {
                cu -= cost;
                uint aw = (wA & WIN_OFF_MASK) + (relA >> 2);
                uint z[8];
                [[unroll]] for (uint k = 0u; k < 8u; k++) z[k] = sharedLoad32(e + 1u + kw + k);
                [[unroll]] for (uint k = 0u; k < 8u; k++) L_ST32(aw + k, z[k]);
                if (search) {
                    uint bw = (wB & WIN_OFF_MASK) + (relB >> 2), sh = (relB & 3u) * 8u;
                    L_ST32(bw, (L_LD32(bw) & ~(255u << sh)) | (bump << sh));
                }
                r0 = 0ul;
                return 0;
            }
        }
    }
#endif
    if (sysId == 10u || sysId == 11u || sysId == 18u || sysId == 19u || sysId == 22u) {
        pc = nextPc; yieldInfo = sysId; code = ACO_STATUS_YIELD_CRYPTO; return 2;
    }
#endif

    // Memory-streaming syscalls: 2..5 (memcpy/memmove/memset/memcmp), 6/8 (log), 12/13 (sysvars),
    // 20/23 (return_data). Each is 1..3 streaming steps over guest spans. A step's parameters are
    // derived from (sysId, step, r1..r4, retDataLen) when the step starts rather than held in
    // registers across the loop: r1..r5 stay live through a syscall anyway, and descriptors for
    // three steps would otherwise set this engine up as the peak register demand of every shader
    // that includes it.
    uint nSteps = 1u;
    uint retBase = ZONE_FRAMES + FRAME_WORDS - 264u;
    bool hasRetSlot = (FRAME_WORDS >= 264u);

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
            code = ACO_STATUS_NEEDS_CPU;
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
            // Whole words, eight per turn with every load ahead of every store: a memory operation
            // on the lane waits for the ones before it, so word by word (or byte by byte) a copy
            // costs a round trip per step. A source may sit at any byte; a destination has to start
            // on a word, which the byte loop below arranges by taking the bytes up to the next one
            // first. memcpy refuses overlapping ranges and a forward memmove has its destination
            // below its source, so no store of a turn reaches a word a later turn still has to read.
            bool wide = (stepOp == 1u || stepOp == 5u) && !stepBack;
            if (wide && stepOp == 1u && (rel0 & 3u) != 0u) chunk = min(chunk, 4u - (rel0 & 3u));
            if (!stepBack && chunk >= 4u && ((rel0 & 3u) == 0u || stepOp == 5u)) {
                uint nw = chunk >> 2, dw0 = (w0 & WIN_OFF_MASK) + (rel0 >> 2);
                if (stepOp == 2u || stepOp == 6u) {
                    uint v32 = (stepOp == 2u) ? fillRep32 : uint(cmpDiff);
                    [[dont_unroll]] for (uint k = 0u; k < nw; k++) L_ST32(dw0 + k, v32);
                    done = nw * 4u;
                } else if (wide) {
                    bool differ = false;
                    uint last0 = (rel0 + chunk - 1u) >> 2, last1 = (rel1 + chunk - 1u) >> 2;
                    [[dont_unroll]] for (uint k = 0u; k < nw && !differ; k += 8u) {
                        uint a[8], b[8];
                        winWords8(w1, rel1 + 4u * k, last1, b);
                        if (stepOp == 1u) {
                            [[unroll]] for (uint j = 0u; j < 8u; j++) if (k + j < nw) L_ST32(dw0 + k + j, b[j]);
                        } else {
                            winWords8(w0, rel0 + 4u * k, last0, a);
                            [[unroll]] for (uint j = 0u; j < 8u; j++) {
                                if (!differ && k + j < nw && a[j] != b[j]) {
                                    // the first differing byte is the lowest one of the word
                                    uint sh = uint(findLSB(a[j] ^ b[j])) & ~7u;
                                    cmpDiff = int((a[j] >> sh) & 255u) - int((b[j] >> sh) & 255u);
                                    differ = true;
                                }
                            }
                        }
                    }
                    if (differ) { pos = stepLen; chunk = 0u; } else done = nw * 4u;
                } else if ((stepOp == 3u || stepOp == 4u) && (pos & 3u) == 0u) {
                    [[dont_unroll]] for (uint k = 0u; k < nw; k++) {
                        if (stepOp == 4u) L_ST32(aWin + (pos >> 2) + k, readWinWord(w0, (rel0 >> 2) + k));
                        else              L_ST32(dw0 + k, readWinWord(aWin, (pos >> 2) + k));
                    }
                    done = nw * 4u;
                }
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

#ifdef ACO_FAST_MEM
// sol_memcpy_, sol_memset_ and sol_memcmp_ for compiled code, when every operand is one span the
// straight-line resolvers know and the destination (the result word of a compare) starts on a
// word. Same charges, checks, stores and result as execSyscall, in a fraction of its instructions.
// `false` leaves the lane untouched for execSyscall to decide: a fault, a budget that runs out,
// overlapping or long ranges, data in overlay lines.
const uint FAST_MEM_MAX = 4096u;

// Lane word of byte `a` when [a, a + n) is one writable lane-backed span (stack, heap, a
// lane-private input segment), marking the stack and heap chunks it covers; else 0xffffffff
uint spanForWrite(uint64_t a, uint n) {
    uint hi = uint(a >> 32), lo = uint(a);
    uvec4 s = inputSeg(lo, hi == 4u);
    bool inLut = (hi == 4u), isStk = (hi == 2u), isHp = (hi == 3u);
    uint segLo  = inLut ? s.x : 0u;
    uint segLen = inLut ? s.y : (isStk ? STACK_WORDS * 4u : (isHp ? HEAP_WORDS * 4u : 0u));
    uint rel = lo - segLo;
    bool ok = n <= segLen && rel <= segLen - n &&
              (!inLut || ((lo >> 11) < 512u && s.z < 0x80000000u && (s.w & 1u) != 0u));
    if (!ok) return 0xffffffffu;
    if (isStk) markStack(lo >> 2, (lo + n - 1u) >> 2);
    if (isHp)  heapTouch |= touchRange(lo >> 2, (lo + n - 1u) >> 2, HEAP_SHIFT);
    markHeader(inLut, rel, s.w);
    return (inLut ? (ZONE_PRIV + s.z) : (isStk ? ZONE_STACK : ZONE_HEAP)) + ((lo - (segLo & ~3u)) >> 2);
}

// A window (WIN_SRC_* | word of byte `a`) when [a, a + n) is one readable span; else 0xffffffff
uint spanForRead(uint64_t a, uint n) {
    uint wb = fastResolveRoWord(a, n, 0u);
    if (wb == 0xffffffffu) return wb;
    uint src = wb >> 30, idx = wb & 0x3fffffffu;
    return (src == 0u) ? idx : ((src == 1u) ? (WIN_SRC_PROG | idx) : (WIN_SRC_SHARED | idx));
}

int memDiff; // what a compare that fastMem() did stored

bool fastMem(uint sysId) {
    bool cmp = (sysId == 5u), cpy = (sysId == 2u);
    uint64_t dstAddr = cmp ? r4 : r1;
    if (r3 > uint64_t(FAST_MEM_MAX) || (uint(dstAddr) & 3u) != 0u) return false;
    uint n = uint(r3);
    int64_t cost = int64_t(max(10u, n / 250u));
    if (cu < cost || (cpy && r1 < r2 + uint64_t(n) && r2 < r1 + uint64_t(n))) return false;
    uint a = 0u, b = 0u, dst = 0u, outLen = cmp ? 4u : n;
    if (n != 0u && cmp)        { a = spanForRead(r1, n); if (a == 0xffffffffu) return false; }
    if (n != 0u && (cmp || cpy)) { b = spanForRead(r2, n); if (b == 0xffffffffu) return false; }
    if (outLen != 0u)          { dst = spanForWrite(dstAddr, outLen); if (dst == 0xffffffffu) return false; }
    // Nothing below can fail
    cu -= cost;
    r0 = 0ul;
    uint pa = uint(r1) & 3u, pb = uint(r2) & 3u, nw = n >> 2, tail = (1u << ((n & 3u) * 8u)) - 1u;
    if (cmp) {
        int diff = 0;
        bool differ = false;
        uint words = (n + 3u) >> 2;
        [[dont_unroll]] for (uint k = 0u; k < words && !differ; k += 8u) {
            uint x[8], y[8];
            winWords8(a, pa + 4u * k, (pa + n - 1u) >> 2, x);
            winWords8(b, pb + 4u * k, (pb + n - 1u) >> 2, y);
            [[unroll]] for (uint j = 0u; j < 8u; j++) {
                // the last word may be partial; the first differing byte is the lowest one
                uint d = (x[j] ^ y[j]) & ((k + j < nw) ? 0xffffffffu : tail);
                if (!differ && k + j < words && d != 0u) {
                    uint sh = uint(findLSB(d)) & ~7u;
                    diff = int((x[j] >> sh) & 255u) - int((y[j] >> sh) & 255u);
                    differ = true;
                }
            }
        }
        L_ST32(dst, uint(diff));
        memDiff = diff;
        return true;
    }
    uint fill = (uint(r2) & 255u) * 0x01010101u;
    [[dont_unroll]] for (uint k = 0u; k < nw; k += 8u) {
        uint v[8];
        if (cpy) winWords8(b, pb + 4u * k, (pb + n - 1u) >> 2, v);
        [[unroll]] for (uint j = 0u; j < 8u; j++) if (k + j < nw) L_ST32(dst + k + j, cpy ? v[j] : fill);
    }
    if ((n & 3u) != 0u) {
        uint v[8];
        if (cpy) winWords8(b, pb + 4u * nw, (pb + n - 1u) >> 2, v);
        L_ST32(dst + nw, (L_LD32(dst + nw) & ~tail) | ((cpy ? v[0] : fill) & tail));
    }
    return true;
}
#endif

#ifdef ACO_FAST_MEM
// Rust reaches these syscalls through small functions of its own, which the emitter recognizes by
// their instructions (leaf_mem in aco_jit.c): memcmp clears the word under its frame pointer, has
// the syscall store there and returns it; memcpy and memset return their first argument. A call to
// one is the syscall between leafEnter and leafLeave. leafEnter says no, with nothing changed, to
// what the function itself has to do: a budget or depth it may not survive, or a compare that would
// read the word it clears.
bool leafEnter(uint sysId) {
    int64_t own = (sysId == 5u) ? 8l : 4l;
    if (cu < own || depth >= 63u || (depth + 2u) * 1024u > STACK_WORDS || (depth + 1u) * 12u > FRAME_WORDS - FRAME_RESERVE) return false;
    if (sysId == 5u) {
        uint slot = uint(r10) + 4092u, n = uint(min(r3, 0xfffffffful));
        if ((uint(r1 >> 32) == 2u && uint(r1) < slot + 4u && uint64_t(uint(r1)) + uint64_t(n) > uint64_t(slot)) ||
            (uint(r2 >> 32) == 2u && uint(r2) < slot + 4u && uint64_t(uint(r2)) + uint64_t(n) > uint64_t(slot))) return false;
        r4 = r10 + 4092ul;
    }
    cu -= own;
    return true;
}
void leafLeave(uint sysId) { r0 = (sysId == 5u) ? sext32(uint(memDiff)) : r1; }
#endif

#ifdef ACO_WIDE_MULTIPLY
// The compiler's 128-bit multiplication, __multi3(out, a, b), which the emitter recognizes by its 44
// instructions: `w` is the lane word of the 16 bytes at r1, or a miss. Leaves every register, both
// stack slots of its frame, the result and the budget as the call and its return would; each carry
// lets it skip an instruction. False leaves the lane as it was, for the call itself: a budget or
// depth it may not survive, or a result that lies over the frame.
bool wideMultiply(uint w) {
    uint top = uint(r10) + 4096u, at = uint(r1);
    if (w == 0xffffffffu || cu < 44l || depth >= 63u || (depth + 2u) * 1024u > STACK_WORDS ||
        (depth + 1u) * 12u > FRAME_WORDS - FRAME_RESERVE || (uint(r1 >> 32) == 2u && at < top && at + 16u > top - 16u)) return false;
    uint a0 = uint(r2), a1 = uint(r2 >> 32), b0 = uint(r4), b1 = uint(r4 >> 32), h, l;
    umulExtended(a0, b0, h, l); uint64_t low = pair64(l, h);
    umulExtended(b0, a1, h, l); uint64_t x = pair64(l, h);
    umulExtended(b1, a0, h, l); uint64_t y = pair64(l, h), mid = y + x;
    umulExtended(b1, a1, h, l);
    uint c1 = uint(mid < y);
    uint64_t res = low + (mid << 32);
    uint c2 = uint(res < low);
    uint64_t high = pair64(l, h) + pair64(uint(mid >> 32), c1) + uint64_t(c2), out_ = r1;
    uint f = ZONE_STACK + (top >> 2) - 4u;
    markStack((top - 16u) >> 2, (top - 1u) >> 2);
    L_ST64(f, r3); L_ST64(f + 2u, r1);
    r0 = high;
    r4 = r4 * r3;
    r5 = r5 * r2 + r4 + high;
    r1 = r3;
    r3 = out_;
    L_ST64(w, res); L_ST64(w + 2u, r5);
    cu -= int64_t(44u - c1 - c2);
    return true;
}
#endif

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

const uint COLD_MIN_RUN = 1u;
uint coldRun = 0u;
#ifdef ACO_PROFILE
// Profiling Tier-0: one word per executed instruction, natural layout, TRACE_CAP words per lane
// after the last lane block. Bits 0..19 slot, 20..23 program,
// 24..27 bit (address & 3) for a load or store, 28 a load or store that no window can serve, 29..31
// where it went (ACO_TRACE_REGION in aco_jit.h).
const uint TRACE_CAP = 262144u;
uint traceN = 0u;
void tracePc(uint tag) {
    uint op = tag & 255u, cls = op & 7u, ph = 0u, ex = 0u, rg = 0u;
    if (cls >= 1u && cls <= 3u) {
        uint base = (tag >> (cls == 1u ? 12u : 8u)) & 15u;
        int off = int(prog_arena[prog_arena[4u + 4u * progIdx].x + pc].y << 16) >> 16;
        uint64_t a = getReg(base) + uint64_t(int64_t(off));
        uint sz = 1u << ((0xc6u >> ((op >> 2) & 6u)) & 3u);
        ph = 1u << (uint(a) & 3u);
        uint wb = cls == 1u ? fastResolveRoWord(a, sz, 0u) : fastResolveRwWord(a, sz, 0u, true), hi = uint(a >> 32);
        ex = uint(wb == 0xffffffffu);
        rg = ex != 0u ? 0u : (hi == 4u ? (cls == 1u && (wb >> 30) == 2u ? 5u : 4u) : (hi == 2u || hi == 3u ? hi : 1u));
    }
    uint base0 = cfg.laneCount * (ZONE_COW + COW_LINES * 17u) + laneId() * TRACE_CAP;
    if (traceN < TRACE_CAP) lane_w[base0 + traceN] = pc | (progIdx << 20) | (ph << 24) | (ex << 28) | (rg << 29);
    traceN++;
}
#endif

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
        if (pc >= slotCount) { cu--; code = ACO_STATUS_PC_OOB; mode = MODE_DONE; return; }
        uvec4 x = prog_arena[insnVecOff + pc];
        // A compiled hot entry (its stage number sits above the opcode) ends the excursion, once
        // it has run long enough to be worth the round trip and with budget left for a superblock
        if ((cFlags & ACO_FLAG_REENTER) != 0u && (x.x >> 16) != 0u && coldRun >= COLD_MIN_RUN && cu >= 128) {
            yieldInfo = pc; code = ACO_STATUS_YIELD_COLD; mode = MODE_DONE; return;
        }
        coldRun++;
        cu--;
#ifdef ACO_PROFILE
        tracePc(x.x);
#endif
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
                // Call depth is checked before the target, and the slot index truncates; a target
                // in the second half of an lddw faults when it is executed
                uint64_t rel = ptr - base;
                if (depth >= 63u) { code = ACO_STATUS_CALL_DEPTH; mode = MODE_DONE; return; }
                if ((rel >> 3) >= uint64_t(slotCount)) {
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
    uint lid    = laneId();
    uint stride = ZONE_COW + COW_LINES * 17u;
    laneBaseIdx = (lid & ~31u) * stride + (lid & 31u);

    uint cProg  = cfg.flagsAndProg >> 16;

    uint word = L_LD32(1u);
    if (resume && ((word & 255u) != resumeStatus || thisRound(word))) return false;
    // A listed group can hold lanes for several stages, all running at once: take only our own
    if (resumeStatus == ACO_STATUS_YIELD_COLD && (cfg.flagsAndProg & ACO_FLAG_LISTED) != 0u &&
        ((word >> 8) & 255u) != ACO_STAGE) return false;

    patVecOff   = L_LD32(0u);
    uvec4 ph0   = shared_arena[patVecOff];
    uvec4 ph1   = shared_arena[patVecOff + 1u];

#ifndef ACO_COMPILED_STAGE
    progIdx     = (ph0.x != 0xffffffffu) ? (ph0.x & 65535u) : cProg;
#endif
    lutVecOff   = ph1.x + ph0.y;

    uvec4 p0    = prog_arena[4u + 4u * progIdx];
    uvec4 p1    = prog_arena[4u + 4u * progIdx + 1u];
    uint entPc  = p0.z;
#ifndef ACO_COMPILED_STAGE
    sbpfVer     = p0.w;
    roWordOff   = p1.x;
    roLen       = p1.y;
#endif

    code = ACO_STATUS_OK;
    yieldInfo = 0u;
    coldOnly = false;
#if !defined(ACO_TIER0_ONLY) || defined(ACO_PROFILE)
    segHit = uvec4(0u);
#endif
#ifdef ACO_COMPILED_STAGE
    topHeld = false;
#endif

    if (resume) {
        cu         = int64_t(L_LD64(2u));
        r0         = L_LD64( 4u); r1  = L_LD64( 6u); r2  = L_LD64( 8u); r3  = L_LD64(10u);
        r4         = L_LD64(12u); r5  = L_LD64(14u); r6  = L_LD64(16u); r7  = L_LD64(18u);
        r8         = L_LD64(20u); r9  = L_LD64(22u);
#ifndef ACO_R10_BY_DEPTH
        r10        = L_LD64(24u);
#endif
        pc         = L_LD32(26u);
        uint cs    = L_LD32(27u);
        depth      = cs & 65535u;
#ifndef ACO_COMPILED_STAGE
        cpiLevel   = (cs >> 24) & 255u;
        vmCalls    = L_LD32(31u);
#endif
        uint htr   = L_LD32(29u);
        heapTop    = htr & 65535u;
        retDataLen = htr >> 16;
        cowCount   = L_LD32(30u);
#ifndef ACO_COMPILED_STAGE
        [[unroll]] for (uint k = 0u; k < 8u; k++) stkTouch[k] = L_LD64(HDR_STK_TOUCH + 2u * k);
        acctTouch  = pair64(L_LD32(HDR_ACCT_TOUCH), L_LD32(HDR_ACCT_TOUCH_HI));
#endif
        heapTouch  = L_LD32(HDR_HEAP_TOUCH);
#ifdef ACO_PROFILE
        traceN     = L_LD32(HDR_TRACE);
#endif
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
#ifndef ACO_R10_BY_DEPTH
        r10        = 0x200000000ul + ((sbpfVer == 1u || sbpfVer == 2u) ? uint64_t(STACK_WORDS * 4u) : 4096ul);
#endif
        pc         = entPc;
        depth      = 0u;
#ifndef ACO_COMPILED_STAGE
        cpiLevel   = 0u;
        vmCalls    = 1u;
#endif
        heapTop    = 0u;
        retDataLen = 0u;
        cowCount   = 0u;
        cowBloom   = 0u;
        heapTouch  = 0u;
#ifndef ACO_COMPILED_STAGE
        stkTouch   = uint64_t[8](0ul, 0ul, 0ul, 0ul, 0ul, 0ul, 0ul, 0ul);
        acctTouch  = 0ul;
#endif
    }
    return true;
}

void saveContinuation() {
    uint next = 0u;
#ifdef ACO_COMPILED_STAGE
    spillFrame();
#endif
    L_ST64(2u, uint64_t(cu));
    L_ST64(4u, r0);
    L_ST32(29u, (heapTop & 65535u) | (retDataLen << 16));
    if (code >= ACO_STATUS_YIELD_SYSCALL && code <= ACO_STATUS_YIELD_CRYPTO) {
        L_ST64( 6u, r1); L_ST64( 8u, r2); L_ST64(10u, r3); L_ST64(12u, r4); L_ST64(14u, r5);
        L_ST64(16u, r6); L_ST64(18u, r7); L_ST64(20u, r8); L_ST64(22u, r9); L_ST64(24u, r10);
        L_ST32(26u, pc);
        uint level = cpiLevel;
        L_ST32(27u, (depth & 65535u) | ((progIdx & 255u) << 16) | ((level & 255u) << 24));
        L_ST32(28u, yieldInfo);
    }
    L_ST32(30u, cowCount);
#ifndef ACO_COMPILED_STAGE
    L_ST32(31u, vmCalls);
#endif
    L_ST32(HDR_HEAP_TOUCH, heapTouch);
#ifndef ACO_COMPILED_STAGE
    [[unroll]] for (uint k = 0u; k < 8u; k++) L_ST64(HDR_STK_TOUCH + 2u * k, stkTouch[k]);
    L_ST32(HDR_ACCT_TOUCH, uint(acctTouch)); L_ST32(HDR_ACCT_TOUCH_HI, uint(acctTouch >> 32));
#endif
#ifdef ACO_PROFILE
    L_ST32(HDR_TRACE, traceN);
#endif
    if (code == ACO_STATUS_YIELD_COLD) {
        // Which stage runs the lane next: the pipeline compiled for this entry, or 0 for Tier-0
        uvec4 p0 = prog_arena[4u + 4u * progIdx];
        next = (coldOnly || pc >= p0.y) ? 0u : (prog_arena[p0.x + pc].x >> 16);
    }
    L_ST32(1u, laneWord(code, next));
}
#endif // ACO_QUOTE_IO
