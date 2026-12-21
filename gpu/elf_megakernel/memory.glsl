// All frame offsets count transposed dwords. A lane owns one column.
// COMPACT changes resource limits only; an exhausted pool fails the tx.
#include "frame.h"
#ifdef COMPACT
const uint MAX_ACCTS=16, DIRTY=32, PRIVATE_PAGES=
#ifdef DIRECT
    72;
#else
    12;
#endif
#elif defined(QUOTING)
const uint MAX_ACCTS=64, DIRTY=512, PRIVATE_PAGES=32;
#else
const uint MAX_ACCTS=64, DIRTY=2048, PRIVATE_PAGES=128;
#endif
const uint META=0, CONT=32, TABLE=96, IX=TABLE+MAX_ACCTS*48,
    SIGNERS=IX+416, SAVE=SIGNERS+128, RET=SAVE+704,
    INDEX=RET+272, LINES=INDEX+DIRTY*2, MAP=LINES+DIRTY*18,
    INIT=MAP+256, PRIVATE=INIT+32*PRIVATE_PAGES, STRIDE=FRAME_WORDS(MAX_ACCTS,DIRTY,PRIVATE_PAGES);
const uint HEAP=65536;
const uint64_t BASE=0x400000000ul;
uint parent,frame,root,prog,pc,level,depth,limit,version,code,cu,calls,heapTop,ixOffset,heapSize;
uint reason,tx,visits;
uvec4 program,ro;
uint frameBase(uint id){return 32+(id&~31u)*STRIDE+(id&31);}
uint at(uint i){return frame+i*32;}
#define P(i) scratch[parent+32*(i)]
#define C(i) scratch[childFrame+32*(i)]
#define R(i) scratch[root+32*(i)]
#define PROGRAMS (cfg.options&255u)
#define HEIGHT ((cfg.options>>8)&255u)
#define TRACE ((cfg.options>>16)&32767u)
#define LEGACY ((cfg.options>>31)!=0)
#define S(i) scratch[at(i)]
const uint WR=1u<<24,SIG=2u<<24,ID=WR-1;
uint row(uint i){return TABLE+48*i;}
uint keyWord(uint p,uint j){return p==254?0:cache[4*p+2+(j>>2)][j&3];}
uint accounts(){return S(META);}
uint handle(uint i){return S(row(i));}
uint base(uint i){return S(row(i)+1);}
uint source(uint i){return META_WORDS*(handle(i)&ID);}
uint64_t pair64(uint l,uint h){return uint64_t(l)|(uint64_t(h)<<32);}

// Single transaction-wide write set. CPI shares the same lines. A failure
// aborts the entire transaction, so no undo pass or child page copy is needed.
uint cleanWord(uint start,uint w,uint len){
    if(4*w>=len)return 0;
    uint tail=len-4*w,v=bank[start+w];
    return tail>=4?v:v&((1u<<(tail*8))-1);
}
uint payloadMasked(uint a,uint w,bool wr,uint value,uint mask){
    uint first=w&~15u;
    uint bucket=((a*2654435761u)^(first*2246822519u>>4))&(2*DIRTY-1);
    uint line;
    for(;;){
        uint ref=R(INDEX+bucket);
        if(ref==0){
            uint len=bank[a+18],start=bank[a+20];
            if(!wr)return cleanWord(start,w,len);
            uint count=R(18);
            if(count>=DIRTY){code=12;return 0;}
            line=LINES+18*count;
            R(18)=count+1;R(INDEX+bucket)=count+1;
            R(line)=a;R(line+1)=first;
            for(uint i=0;i<16;i++)R(line+2+i)=cleanWord(start,first+i,len);
            break;
        }
        line=LINES+18*(ref-1);
        if(R(line)==a && R(line+1)==first)break;
        bucket=(bucket+1)&(2*DIRTY-1);
    }
    uint k=line+2+(w&15);
    if(wr)R(k)=(R(k)&~mask)|(value&mask);
    return R(k);
}
uint payload(uint a,uint w,bool wr,uint value){
    return payloadMasked(a,w,wr,value,~0u);
}
#include "port.glsl"
bool valid(uint64_t addr,uint n,bool writeAccess){
    uint r=uint(addr>>32),off=uint(addr);
    uint end=r==2?262144:r==3?heapSize:r==4?limit:
             (!writeAccess && r==(version==3?0:1))?ro.y:0;
    if(n==0)return true;
    if(n>end || off>end-n){code=3;return false;}
    return true;
}
uint getByte(uint64_t a){
    return (port(uint(a>>32),uint(a),0,0)>>((uint(a)&3)*8))&255;
}
void setByte(uint64_t a,uint b){
    uint shift=(uint(a)&3)*8;
    port(uint(a>>32),uint(a),255u<<shift,b<<shift);
}
// One translated word site per direction, including misaligned accesses.
// Never touch a fourth byte beyond the region's last partial word.
uint64_t readVM(uint64_t a,uint n){
    if(!valid(a,n,false))return 0ul;
    uint r=uint(a>>32),w=uint(a)>>2,s=(uint(a)&3)*8;
    uint64_t v=0ul;
    [[dont_unroll]] for(uint j=0;j<s+n*8;j+=32){
        uint x=port(r,(w++)*4,0,0);
        v|=j==0?uint64_t(x>>s):(uint64_t(x)<<(j-s));
    }
    return n==8?v:v&((1ul<<(n*8))-1ul);
}
uint64_t get(uint64_t a){return readVM(a,8);}
void writeVM(uint64_t a,uint n,uint64_t x){
    if(!valid(a,n,true))return;
    uint w=uint(a)>>2,s=(uint(a)&3)*8;
    [[dont_unroll]] while(n!=0){
        uint m=min(n,4-s/8),v=uint(x);
        uint mask=m==4?~0u:(1u<<(8*m))-1;
        port(uint(a>>32),(w++)*4,mask<<s,v<<s);
        n-=m;s=0;x>>=8*m;
    }
}
void charge(uint n){
    if(n>cu){code=1;cu=0;}else cu-=n;
}
void selectProgram(uint p){
    prog=p; program=cache[p*4]; ro=cache[p*4+1]; version=program.w;
}
void enter(uint p) {
    selectProgram(p);
    calls++; pc=program.z; depth=heapTop=0;
    r0=r3=r4=r5=r6=r7=r8=r9=0ul;
    r1=BASE; r2=BASE+ixOffset;
    r10=0x200000000ul+((version==1||version==2)?262144ul:4096ul);
}
void saveRegs(uint pos){
    for(uint j=0;j<5;j++){
        uint64_t v=reg(j+6);
        S(pos+2*j)=uint(v); S(pos+2*j+1)=uint(v>>32);
    }
    S(pos+10)=pc;
}
void loadRegs(uint pos){
    for(uint j=0;j<5;j++)put(j+6,pair64(S(pos+2*j),S(pos+2*j+1)));
    pc=S(pos+10);
}
