#if MASKED
#extension GL_EXT_shader_subgroup_extended_types_int64 : require
#extension GL_KHR_shader_subgroup_basic : require
#extension GL_KHR_shader_subgroup_arithmetic : require
#extension GL_KHR_shader_subgroup_ballot : require
#endif
#extension GL_EXT_control_flow_attributes : require
#include "common.glsl"

shared uint64_t lds_text[4096];
uint64_t fetch(uint pc) {
    // Verified text is nonempty. Invalid PCs trap at dispatch. Clamp
    // speculative addresses so both arms can use the same destination.
    pc = min(pc, cfg.slots-1);
    if (cfg.slots <= 4096) return lds_text[pc];
    return text[pc];
}

uint64_t r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10;
uint64_t reg(uint i) {
    switch (i) {
        case 0: return r0; case 1: return r1; case 2: return r2;
        case 3: return r3; case 4: return r4; case 5: return r5;
        case 6: return r6; case 7: return r7; case 8: return r8;
        case 9: return r9; default: return r10;
    }
}
void put(uint i, uint64_t x) {
    switch (i) {
        case 0: r0=x; break; case 1: r1=x; break; case 2: r2=x; break;
        case 3: r3=x; break; case 4: r4=x; break; case 5: r5=x; break;
        case 6: r6=x; break; case 7: r7=x; break; case 8: r8=x; break;
        case 9: r9=x; break; case 10: r10=x; break;
    }
}

// Eleven dwords per frame (saved r6..r10 and return address).
void save(uint pos, uint64_t x) {
    frames[plane(693,pos)] = uint(x);
    frames[plane(693,pos+1)] = uint(x >> 32);
}
uint64_t restore(uint pos) {
    return pair64(frames[plane(693,pos)],frames[plane(693,pos+1)]);
}

uint64_t sext(uint x) { return uint64_t(int64_t(int(x))); }
uint swap32(uint x) {
    return (x<<24) | ((x&0xff00u)<<8) | ((x>>8)&0xff00u) | (x>>24);
}

uint64_t highProduct(uint64_t a, uint64_t b, bool signedOp) {
    uint64_t al=uint(a), bl=uint(b), ah=a>>32, bh=b>>32;
    uint64_t carry = (al*bl >> 32) + uint(al*bh) + uint(ah*bl);
    uint64_t hi = ah*bh + (al*bh >> 32) + (ah*bl >> 32) + (carry >> 32);
    if (signedOp) hi -= (int64_t(a)<0 ? b : 0ul) + (int64_t(b)<0 ? a : 0ul);
    return hi;
}

bool jump(uint k, uint64_t a, uint64_t b, bool narrow) {
    if (narrow) { a=sext(uint(a)); b=sext(uint(b)); }
    switch (k) {
        case 0: return true;
        case 1: return a==b;
        case 2: return a>b;
        case 3: return a>=b;
        case 4: return (a&b)!=0ul;
        case 5: return a!=b;
        case 6: return int64_t(a)>int64_t(b);
        case 7: return int64_t(a)>=int64_t(b);
        case 10: return a<b;
        case 11: return a<=b;
        case 12: return int64_t(a)<int64_t(b);
        default: return int64_t(a)<=int64_t(b);
    }
}

uint64_t alu(uint cls, uint k, bool rr, uint64_t a, uint64_t b, inout uint code) {
    bool v2 = cfg.version == 2;
    if (cls==4 && k==13) {
        uint64_t x = a;
        if (rr) x = pair64(swap32(uint(a>>32)),swap32(uint(a))) >> (64u-uint(b));
        return b==16ul ? x&65535ul : (b==32ul ? uint64_t(uint(x)) : x);
    }
    bool pqr = cls==6;
    bool small = cls==4 || (pqr && (k&1)==0);
    bool sdiv = pqr && k>=12;
    if (pqr && (k==3 || k==11)) {
        if (!rr && k==3) b=uint(b);
        return highProduct(a,b,k==11);
    }
    if (pqr) {
        if (!rr && (k==5 || k==7)) b=uint(b);
        k = (k==8 || k==9) ? 2 : ((k&2)==0 ? 3 : 9);
    }
    if (small) { a=uint(a); b=uint(b); }
    uint shift = uint(b) & (small ? 31u : 63u);
    uint64_t x;
    if (k==3 || k==9) {
        if (b==0ul) { code=2; return 0ul; }
        bool negA=false, negB=false;
        if (sdiv) {
            if (small) { a=sext(uint(a)); b=sext(uint(b)); }
            if (b==~0ul && a==(small ? 0xffffffff80000000ul : 0x8000000000000000ul)) {
                code=2;
                return 0ul;
            }
            negA=int64_t(a)<0;
            negB=int64_t(b)<0;
            if (negA) a=0ul-a;
            if (negB) b=0ul-b;
        }
        // A native 64-bit / expands into a large unrolled sequence on RADV.
        // At bit i, rem is the residue of the prefix above that bit.
        uint64_t rem=0ul, q=0ul;
        [[dont_unroll]] for (int i=small ? 31 : 63; i>=0; --i) {
            rem=(rem<<1) | ((a>>i)&1ul);
            if (rem>=b) { rem-=b; q|=1ul<<i; }
        }
        x=k==3 ? (negA!=negB ? 0ul-q : q) : (negA ? 0ul-rem : rem);
    } else {
        switch (k) {
            case 0: x=a+b; break;
            case 1: x=v2 && !rr ? b-a : a-b; break;
            case 2: x=a*b; break;
            case 4: x=a|b; break;
            case 5: x=a&b; break;
            case 6: x=a<<shift; break;
            case 7: x=a>>shift; break;
            case 8: x=0ul-a; break;
            case 10: x=a^b; break;
            case 11: x=b; break;
            case 12: x=uint64_t(int64_t(small ? sext(uint(a)) : a)>>shift); break;
            default: x=a|(b<<32); break;
        }
    }
    if (!small) return x;
    if ((!v2 && k<=2) || (v2 && k==11 && rr)) return sext(uint(x));
    return uint(x);
}

void main() {
    if (cfg.slots<=4096) {
        for (uint i=gl_LocalInvocationIndex; i<cfg.slots; i+=128) lds_text[i]=text[i];
        barrier();
    }
    uint pc=cfg.entry, code=running, depth=0;
    int64_t cu=int64_t(readPair(inputWords));
    r0=r3=r4=r5=r6=r7=r8=r9=0ul;
    r1=inputBase; r2=inputBase+112ul; r10=stackBase+4096ul;
    for (;;) {
#if MASKED
        uint selected=subgroupMin(code==running ? pc : 0xffffffffu);
        if (selected==0xffffffffu) break;
        // The first physical lane need not belong to the selected mask.
        uint64_t insn=subgroupBroadcastFirst(fetch(selected));
#else
        if (code!=running) break;
        uint selected=pc;
        uint64_t insn=fetch(pc);
#endif
        uint op=uint(insn)&255, k=op>>4, cls=op&7;
        uint d=(uint(insn)>>8)&15, s=(uint(insn)>>12)&15;
        int off=int(uint(insn))>>16;
        uint imm=uint(insn>>32);
        bool rr=(op&8)!=0, v2=cfg.version==2;
        bool moved=v2 && (cls==7 || (cls==4 && rr)) && (k==2 || k==3 || k==8 || k==9);
        if (code==running && pc==selected) {
            if (cu<=0) code=1;
            else {
                cu--;
                uint64_t a=reg(d), b=rr ? reg(s) : sext(imm);
                pc++;
                if (selected>=cfg.slots) code=6;
                else if (op==0x95) {
                    if (depth==0) code=0;
                    else {
                        uint pos=11*(--depth);
                        pc=frames[plane(693,pos+10)];
                        r6=restore(pos); r7=restore(pos+2); r8=restore(pos+4);
                        r9=restore(pos+6); r10=restore(pos+8);
                    }
                } else if (op==0x85 || op==0x8d) {
                    bool indirect=op==0x8d;
                    uint64_t base=cfg.version==3 ? 0ul : 0x100000000ul;
                    uint64_t ptr=reg(v2 ? s : (cfg.version==3 ? d : imm));
                    uint64_t target=indirect ? ((ptr-base)>>3) : uint64_t(pc+imm);
                    if (!indirect && s==0) code=7;
                    else if (!indirect && (s!=1 || target>=cfg.slots || (fetch(uint(target))&255ul)==0ul)) code=5;
                    else if (depth>=63) code=4;
                    else if (target>=cfg.slots) code=5;
                    else {
                        uint pos=11*depth++;
                        frames[plane(693,pos+10)]=pc;
                        save(pos,r6); save(pos+2,r7); save(pos+4,r8);
                        save(pos+6,r9); save(pos+8,r10);
                        if (cfg.version==0 || cfg.version==3) r10+=4096ul;
                        pc=uint(target);
                    }
                } else if (op==0x18) {
                    put(d,pair64(imm,uint(fetch(selected+1)>>32)));
                    pc++;
                } else if (cls==5 || (cls==6 && !v2)) {
                    if (jump(k,a,b,cls==6)) pc+=uint(off);
                } else if (moved || (cls>=1 && cls<=3)) {
                    bool load=moved ? cls==4 : cls==1;
                    bool fromReg=moved ? rr : cls==3;
                    // Classic width bits encode 4,2,1,8. V2 uses 1,2,4,8.
                    uint logSize=moved ? ((k&1)+((k&8)>>2)) : ((0xc6u >> ((op>>2)&6))&3);
                    uint size=1u<<logSize;
                    uint64_t addr=(load ? reg(s) : a)+uint64_t(int64_t(off));
                    uint64_t x=memoryOp(addr,size,!load,fromReg ? reg(s) : sext(imm),code);
                    if (load && code==running) put(d,x);
                } else if (cls==4 || cls==7 || (cls==6 && v2)) {
                    uint64_t x=alu(cls,k,rr,a,cls==4 && k==13 ? imm : b,code);
                    if (code==running) put(d,x);
                } else code=5;
            }
        }
    }
    finish(code,r0,cu);
}
