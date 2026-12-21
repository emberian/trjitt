// Each 32-lane tile stores one word per lane per row. A frame reserves
// 256 KiB stack, 32 KiB heap and 176 KiB input. Clear 128-byte lines on
// first write so the 10 KiB growth padding costs no traffic on W1.
const uint STRIDE=122880, PAGES=118784, META=118912, SAVE=121000;
const uint STACK=0, HEAP=65536, INPUT=73728;
const uint64_t BASE=0x400000000ul;
uint parent,frame,prog,pc,level,depth,limit,version,code,cu,calls,heapTop,ixOffset;
uvec4 program,ro;
// Frame handles are transposed base addresses. Reserve the first 32
// words for the dispatch-local allocation cursor. Reuse each lane's
// child chain across successive invocations at the same depth.
uint frameBase(uint id){return 32+(id&~31u)*STRIDE+(id&31);}
uint at(uint i) {return frame+i*32;}
#define P(i) scratch[parent+32*(i)]
#define C(i) scratch[childFrame+32*(i)]
#define PROGRAMS (cfg.options&255u)
#define HEIGHT ((cfg.options>>8)&255u)
#define TRACE ((cfg.options>>16)&32767u)
#define LEGACY ((cfg.options>>31)!=0)
#define S(i) scratch[at(i)]

uint64_t pair64(uint l,uint h){return uint64_t(l)|(uint64_t(h)<<32);}
uint word(uint w){
    uint mask=1u<<((w>>5)&31);
    return (S(PAGES+(w>>10))&mask)!=0?S(w):0;
}
void storeWord(uint w,uint x){
    uint mask=1u<<((w>>5)&31),idx=PAGES+(w>>10);
    if((S(idx)&mask)==0){
        S(idx)|=mask;
        [[dont_unroll]] for(uint j=0;j<32;j++)S((w&~31u)+j)=0;
    }
    S(w)=x;
}
uint load32(uint region,uint w){
    if(region<2)return cache[ro.x+(w>>2)][w&3];
    return word((region==2?STACK:region==3?HEAP:INPUT)+w);
}
uint regionBase(uint r){return r==2?STACK:r==3?HEAP:INPUT;}
bool valid(uint64_t addr,uint n,bool writeAccess){
    uint r=uint(addr>>32),off=uint(addr);
    uint end=r==2?262144:r==3?32768:r==4?limit:
             (!writeAccess && r==(version==3?0:1))?ro.y:0;
    if(n>end || off>end-n){code=3;return false;}
    return true;
}
uint getByte(uint64_t a){
    return (load32(uint(a>>32),uint(a)>>2)>>((uint(a)&3)*8))&255;
}
void setByte(uint64_t a,uint b){
    uint w=regionBase(uint(a>>32))+(uint(a)>>2),shift=(uint(a)&3)*8;
    storeWord(w,(word(w)&~(255u<<shift))|((b&255)<<shift));
}
uint64_t readVM(uint64_t a,uint n){
    if(!valid(a,n,false))return 0ul;
    uint r=uint(a>>32),w=uint(a)>>2,shift=(uint(a)&3)*8;
    uint64_t v=load32(r,w);
    if(shift+8*n>32)v|=uint64_t(load32(r,w+1))<<32;
    v>>=shift;
    if(n==8 && shift!=0)v|=uint64_t(load32(r,w+2))<<(64-shift);
    return n==8?v:v&((1ul<<(8*n))-1ul);
}
uint64_t get(uint64_t a){return readVM(a,8);}
void writeVM(uint64_t a,uint n,uint64_t x){
    if(!valid(a,n,true))return;
    if((uint(a)&3)==0 && n>=4){
        uint w=regionBase(uint(a>>32))+(uint(a)>>2);
        storeWord(w,uint(x));
        if(n==8)storeWord(w+1,uint(x>>32));
    }else for(uint i=0;i<n;i++)setByte(a+i,uint(x>>(8*i)));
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
