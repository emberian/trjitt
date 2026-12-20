#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require
#extension GL_EXT_control_flow_attributes : require
#extension GL_KHR_shader_subgroup_basic : require
#extension GL_KHR_shader_subgroup_arithmetic : require
#extension GL_KHR_shader_subgroup_ballot : require
#extension GL_KHR_shader_subgroup_shuffle : require
#extension GL_EXT_shader_subgroup_extended_types_int64 : require

layout(local_size_x=32) in;
layout(push_constant) uniform Config { uint n, first, count, phase; } cfg;
layout(std430,binding=0) readonly buffer Arena { uint64_t text[]; };
layout(std430,binding=1) coherent buffer Pool { uint mem[]; };
layout(std430,binding=2) coherent buffer Block { uint wire[]; };

#include "pda.glsl"
const uint ROUTER=0, TOKEN=1, DERIVE=2, SYSCALL_PDA_SHA256=3;
#if PERSISTENT
#define W(index) wire[cfg.first+(index)]
#define HISTORY cfg.count
#else
#define W(index) wire[index]
#define HISTORY 0u
#endif

const uint CALL=0x40000000u, NEW=0x80000000u, NONE=0xffffffffu;
const uint64_t INPUT=0x400000000ul;
uint lane() { return gl_SubgroupInvocationID; }
uint baseQ() { return 256*cfg.n; }
uint cell(uint p,uint i) {
    uint offset=p==ROUTER?0:(6+2*p)*cfg.n;
    uint capacity=(p==ROUTER?8:2)*cfg.n;
    return baseQ()+8+offset+(i+cfg.n)%capacity;
}
uint status(uint i) { return baseQ()+8+(14+HISTORY)*cfg.n+i; }
uint scratch(uint i) { return 128*(cfg.n+i); }
uint64_t get64(uint i) { return uint64_t(mem[i])|(uint64_t(mem[i+1])<<32); }
void put64(uint i,uint64_t v) { mem[i]=uint(v); mem[i+1]=uint(v>>32); }

// Tail reserves space. The slot's nonzero value publishes its payload.
// Allow up to four calls plus their returns in the router queue.
void push(uint p,uint id) {
#if PERSISTENT
    uint t=atomicAdd(mem[baseQ()+4+p],1);
    memoryBarrierBuffer();
    atomicExchange(mem[cell(p,t)],id+1);
#endif
}

#if PERSISTENT
uint steal(out uint prog) {
    // One CAS reserves a contiguous batch. No slot is reused this block.
    uint first=0, n=0;
    prog=NONE;
    if (lane()==0) {
        for (uint j=0;j<4;j++) {
            uint p=(gl_WorkGroupID.x+j)&3;
            uint h=atomicAdd(mem[baseQ()+p],0);
            uint t=atomicAdd(mem[baseQ()+4+p],0);
            if (t<=h) continue;
            uint k=min(t-h,p==SYSCALL_PDA_SHA256?1u:32u);
            if (atomicCompSwap(mem[baseQ()+p],h,h+k)==h) {
                first=h; n=k; prog=p; break;
            }
        }
    }
    prog=subgroupBroadcastFirst(prog);
    first=subgroupBroadcastFirst(first);
    n=subgroupBroadcastFirst(n);
    uint value=0;
    if (lane()<n) {
        do { value=atomicAdd(mem[cell(prog,first+lane())],0); } while (value==0);
        memoryBarrierBuffer();
    }
    return value-1;
}
#endif

#ifdef PROD
#include "prod.glsl"
#else
void complete(uint id,uint code) {
    uint w=16*id,s=scratch(id);
    if (code==0) {
        if (W(w)==DERIVE) {
            for (uint j=0;j<9;j++) mem[64*W(w+1)+42+j]=mem[s+8+j];
        } else {
            put64(64*W(w+1)+16,get64(s));
            put64(64*W(w+2)+16,get64(s+2));
        }
    }
    mem[status(id)]=code+1;
}
#endif

#if PERSISTENT
// Share long adjacency lists across the subgroup. A release must see
// all stores by the committing lane, even if another lane publishes it.
void releaseChildren(uint id,bool done) {
    uint mask=subgroupBallot(done && W(id*16+6)!=0).x;
    if (mask==0) return;
    memoryBarrierBuffer();
    subgroupBarrier();
    while (mask!=0) {
        uint w=16*subgroupShuffle(id,findLSB(mask));
        mask&=mask-1;
        uint begin=16*cfg.n+W(w+5);
#ifdef PROD
        begin+=cfg.n; // direction or high word of second amount
#endif
        for (uint e=lane();e<W(w+6);e+=32) {
            uint child=W(begin+e);
            if (atomicAdd(W(16*child+7),uint(-1))==1) {
                memoryBarrierBuffer();
                push(W(16*child),child|NEW);
            }
        }
    }
}
#endif

// Sparse serialization for the pinned 3-account Transfer paths. Source and
// destination have a common mint, fixed owner, no delegate and a signer.
uint64_t loadGuest(uint id,uint off,uint size,inout uint err) {
    uint s=scratch(id);
    if (size==1) {
        switch (off) {
          case 0: case 0x7a80: return 3ul;
          case 0x2910: case 0x5218: return 255ul;
          case 204: case 0x29d4: case 0x5219: return 1ul;
          case 168: case 205: return 0ul;
        }
    } else if (size==8) {
        switch (off) {
          case 88: case 0x2960: return 165ul;
          case 0x5268: return 0ul;
          case 0x7a78: return 9ul;
          case 0x7a81:
#ifdef PROD
            return get64(s+6);
#else
            return mem[s+6];
#endif
          case 160: return get64(s);
          case 0x29a8: return get64(s+2);
        }
#ifdef PROD
        if (off>=96 && off<160) return get64(64*src(16*id,s)+(off-96)/4);
        if (off>=0x2968 && off<0x2988) return get64(64*dst(16*id,s)+(off-0x2968)/4);
#else
        if (off>=96 && off<160) return get64(64*W(16*id+1)+(off-96)/4);
        if (off>=0x2968 && off<0x2988) return get64(64*W(16*id+2)+(off-0x2968)/4);
#endif
        if (off>=0x5220 && off<0x5240) {
#ifdef PROD
            return get64(64*W(16*id+1)+8+(off-0x5220)/4);
#else
            return 0x2222222222222222ul;
#endif
        }
    }
    err=3; return 0ul;
}

// Four continuation slots per transaction. This workload invokes from
// top-level code outside any internal sBPF subroutine.
void saveCaller(uint s,uint dep,uint p,uint pc,uint64_t r[11]) {
    uint f=s+24+24*dep;
    mem[f]=p; mem[f+1]=pc;
    for (uint j=0;j<11;j++) put64(f+2+2*j,r[j]);
    mem[s+4]=dep+1;
}
void interpret(uint p,uint item) {
    bool live=item!=NONE;
    uint id=live?item&~(NEW|CALL):0, s=scratch(id),w=16*id;
    uint pc=p==TOKEN?225:(p==ROUTER?13000:13016);
    uint dep=0,ret=0,err=0,next=NONE;
    uint64_t r[11];
    for (uint j=0;j<11;j++) r[j]=0ul;
    r[1]=INPUT; r[10]=0x200001000ul;
    if (live) {
        if ((item&NEW)!=0) {
            mem[s+4]=0;
#ifdef PROD
            mem[s+17]=0;
            if (p!=DERIVE) {
                uint amount=W(w+3);
                if (W(w+13)==SWAP) amount=swapQuote(s,w);
                startTransfer(s,w,amount);
                if (p==ROUTER) pc=uint(text[13025]);
            }
#else
            if (p==ROUTER) {
                put64(s,get64(64*W(w+1)+16));
                put64(s+2,get64(64*W(w+2)+16));
                mem[s+6]=W(w+3);
            }
#endif
        } else {
            dep=mem[s+4];
            if ((item&CALL)==0 && p!=TOKEN) {
                uint f=s+24+24*dep;
                pc=mem[f+1];
                for (uint j=0;j<11;j++) r[j]=get64(f+2+2*j);
                r[0]=mem[s+5];
            }
        }
    }
    bool running=live;
    for (uint fuel=0;fuel<512;fuel++) {
        uint selected=subgroupMin(running?pc:NONE);
        if (selected==NONE) break;
#ifdef PROD
        uint64_t ins=subgroupBroadcastFirst(text[selected]);
#else
        uint64_t ins=subgroupBroadcastFirst(text[min(selected,13024u)]);
#endif
        if (!running || selected!=pc) continue;
        uint op=uint(ins)&255,d=(uint(ins)>>8)&15,b=(uint(ins)>>12)&15;
        int off=int(uint(ins))>>16;
        uint imm=uint(ins>>32);
        uint64_t x=r[d],y=(op&8)!=0?r[b]:uint64_t(int64_t(int(imm)));
        pc++;
        switch (op) {
          case 0xb7: case 0xbf: r[d]=y; break;
          case 0x07: case 0x0f: r[d]=x+y; break;
          case 0x1f: r[d]=x-y; break;
          case 0x47: r[d]=x|y; break;
          case 0x57: r[d]=x&y; break;
          case 0x67: r[d]=x<<imm; break;
          case 0x77: r[d]=x>>imm; break;
          case 0xc7: r[d]=uint64_t(int64_t(x)>>imm); break;
          case 0x18: r[d]=uint64_t(imm)|(text[pc++]&0xffffffff00000000ul); break;
          case 0x05: pc+=uint(off); break;
          case 0x15: case 0x1d: if (x==y) pc+=uint(off); break;
          case 0x55: case 0x5d: if (x!=y) pc+=uint(off); break;
          case 0x25: if (x>y) pc+=uint(off); break;
          case 0x65: if (int64_t(x)>int64_t(y)) pc+=uint(off); break;
          case 0xd5: if (int64_t(x)<=int64_t(y)) pc+=uint(off); break;
          case 0xa5: case 0xad: if (x<y) pc+=uint(off); break;
          case 0x71: case 0x79:
            if (p==ROUTER && r[b]==INPUT && op==0x79) {
#ifdef PROD
                if (off==56) r[d]=W(w+13)==TWO?1:0;
                else if (off==64) r[d]=mem[s+6];
                else if (off==72) r[d]=W(w+13)==COLD?
                    text[uint(text[13026])+W(w+8)]:
                    (W(w+11)==NONE?1ul:get64(64*W(w+11)+16));
#else
                if (off==56) r[d]=dep==0?W(w+4):0;
                else if (off==64) r[d]=mem[s+6];
                else if (off==72) r[d]=dep==0?get64(64*W(w+11)+16):0ul;
#endif
                else err=3;
            } else if (r[b]==0x198f8ul) r[d]=text[12998];
            else if (r[b]==0x19c38ul) r[d]=text[12999];
            else if (r[b]>>32!=4ul) err=3;
            else r[d]=loadGuest(id,uint(r[b])+uint(off),op==0x71?1:8,err);
            break;
          case 0x7b:
            if (p==ROUTER && x==INPUT && off==41) mem[s+6]=uint(r[b]);
            else if (p!=TOKEN || x!=INPUT || (off!=160 && off!=0x29a8)) err=3;
            else put64(s+(off==160?0:2),r[b]);
            break;
          case 0x85:
            if (b==1 && imm!=NONE && ret==0) { ret=pc; pc+=imm; }
            else if (selected==7545-36 && imm==NONE) r[0]=0ul; // sol_log_
            // The trusted wire descriptor specializes the pointed-to
            // objects. Reject any departure from its fixed ABI.
            else if (dep<4 && r[1]==INPUT &&
                     ((p==ROUTER && imm==0xa22b9c85 && r[2]==INPUT+80ul &&
                       r[3]==3ul && r[4]==0ul && r[5]==0ul) ||
                      (p==DERIVE && imm==0x48504a38 && r[2]==1ul &&
                       r[3]==INPUT+24ul && r[4]==INPUT+56ul && r[5]==INPUT+88ul))) {
                saveCaller(s,dep,p,pc,r);
                if (p==DERIVE) next=SYSCALL_PDA_SHA256;
#ifdef PROD
                else {
                    if (W(w+13)==TWO && mem[s+17]==1) {
                        put64(s+18,get64(s));
                        put64(s+20,get64(s+2));
                        mem[s+17]=2;
                        startTransfer(s,w,W(w+4));
                        mem[s+7]=W(16*cfg.n+id);
                    } else if (W(w+13)==TWO) mem[s+17]=1;
                    next=TOKEN;
                }
#else
                else if (dep+1<W(w+12)) next=ROUTER|CALL;
                else next=TOKEN;
#endif
                running=false;
            } else err=4;
            break;
          case 0x95:
            if (ret!=0) { pc=ret; ret=0; }
            else {
                running=false;
                if (dep>0) {
                    mem[s+4]=--dep; mem[s+5]=uint(r[0]);
                    next=mem[s+24+24*dep];
                }
            }
            break;
          default: err=5;
        }
        if (err!=0) running=false;
    }
    if (live) {
        if (next!=NONE) push(next&~CALL,id|(next&CALL));
        else complete(id,running?6:(err!=0?err:uint(r[0])));
    }
#if PERSISTENT
    releaseChildren(id,live && next==NONE);
#endif
}

void executeBatch(uint p,uint item) {
#ifdef PROD
    interpret(p,item);
#else
    if (p==SYSCALL_PDA_SHA256) {
        uint id=subgroupBroadcastFirst(item),s=scratch(id),digest[8];
        uint bump=findAddress(W(16*id+8),digest);
        if (lane()==0) {
            for (uint i=0;i<8;i++) mem[s+8+i]=digest[i];
            mem[s+16]=bump;
            mem[s+5]=bump==0?1:0;
            mem[s+4]--;
            push(DERIVE,id);
        }
    } else interpret(p,item);
#endif
}

void main() {
#if PERSISTENT
#ifdef PROD
    // Every swap starts with the same independent syscall. Stripe these
    // jobs across all waves before allowing idle consumers to retire.
    if (cfg.phase==SWAP) {
        for(uint id=gl_WorkGroupID.x;id<cfg.n;id+=gl_NumWorkGroups.x) {
            uint digest[8],s=scratch(id);
            uint bump=findAddress(W(16*id+8),digest);
            if(lane()==0) {
                for(uint i=0;i<8;i++) mem[s+8+i]=digest[i];
                mem[s+16]=bump;
                memoryBarrierBuffer();
                if (atomicAdd(W(16*id+7),uint(-1))==1) push(ROUTER,id|NEW);
            }
        }
    } else
#endif
    for (uint i=gl_GlobalInvocationID.x;i<cfg.n;i+=gl_NumWorkGroups.x*32)
        if (W(16*i+9)==0) push(W(16*i),NEW|i);
    // Idle groups may retire. The last producer always rechecks the queues.
    for (;;) {
        uint p;
        uint item=steal(p);
        if (p==NONE) break;
        executeBatch(p,item);
    }
#else
    uint p=cfg.phase&3;
    uint i=p==SYSCALL_PDA_SHA256?gl_WorkGroupID.x:gl_GlobalInvocationID.x;
    uint item=NONE;
    if (i<cfg.count) item=W(16*(cfg.first+i)+10)|(cfg.phase&NEW);
    executeBatch(p,item);
#endif
}
