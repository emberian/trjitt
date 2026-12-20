#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require
layout(local_size_x=128) in;
layout(push_constant) uniform Config {
    uint slots, entry, version, stackWords;
} cfg;
layout(std430, binding=0) readonly buffer Text { uint64_t text[]; };
layout(std430, binding=1) buffer Data { uint data[]; };
layout(std430, binding=2) buffer Frames { uint frames[]; };

const uint inputWords = 32;
const uint recordWords = inputWords + 5;
const uint running = 255;
const uint64_t inputBase = 0x400000000ul;
const uint64_t stackBase = 0x200000000ul;

// Each group of 32 consecutive invocations uses a transposed tile.
uint plane(uint stride, uint word) {
    uint id = gl_GlobalInvocationID.x;
    return (id & ~31u) * stride + word * 32 + (id & 31u);
}
uint indexOf(uint word) { return plane(recordWords, word); }
uint64_t pair64(uint lo, uint hi) { return uint64_t(lo) | (uint64_t(hi) << 32); }
uint64_t readPair(uint word) {
    return pair64(data[indexOf(word)], data[indexOf(word+1)]);
}
void finish(uint code, uint64_t r0, int64_t cu) {
    data[indexOf(inputWords)] = uint(cu);
    data[indexOf(inputWords+1)] = uint(uint64_t(cu) >> 32);
    data[indexOf(inputWords+2)] = uint(r0);
    data[indexOf(inputWords+3)] = uint(r0 >> 32);
    data[indexOf(inputWords+4)] = code;
}

// Stack tiles follow the records. Select addresses before issuing a
// load so disjoint EXEC masks never load competing values into one VGPR.
uint guestIndex(bool stk, uint word) {
    uint start = gl_NumWorkGroups.x * gl_WorkGroupSize.x * recordWords;
    return stk ? start + plane(cfg.stackWords,word) : indexOf(word);
}
uint readWord(bool stk, uint w) { return data[guestIndex(stk,w)]; }
void writeWord(bool stk, uint w, uint x) { data[guestIndex(stk,w)] = x; }

// Check the whole range before any write, including unaligned stores.
uint64_t memoryOp(uint64_t addr, uint size, bool store, uint64_t x, inout uint code) {
    bool stk = (addr >> 32) == 2ul;
    uint off = uint(addr);
    uint limit = (stk ? cfg.stackWords : inputWords) * 4;
    if ((!stk && (addr >> 32) != 4ul) || size > limit || off > limit-size) {
        code = 3;
        return 0ul;
    }
    uint w = off >> 2;
    if ((off & 3) == 0 && (!store || size >= 4)) {
        if (store) {
            writeWord(stk,w,uint(x));
            if (size == 8) writeWord(stk,w+1,uint(x >> 32));
            return 0ul;
        }
        uint lo = readWord(stk,w);
        if (size <= 4) return lo & (0xffffffffu >> (8*(4-size)));
        return pair64(lo,readWord(stk,w+1));
    }
    uint64_t value = 0ul;
    for (uint i = 0; i < size; i++) {
        uint word = (off+i) >> 2, shift = ((off+i) & 3) * 8;
        uint old = readWord(stk,word);
        if (store) {
            uint byteVal = uint(x >> (i*8)) & 255;
            writeWord(stk,word,(old & ~(255u << shift)) | (byteVal << shift));
        } else value |= uint64_t((old >> shift) & 255) << (i*8);
    }
    return value;
}
