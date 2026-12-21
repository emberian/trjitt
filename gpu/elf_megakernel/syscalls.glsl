// SHA-256 compression and Edwards decompression come from the grid shader.
// Assemble variable-length slice lists here instead of a fixed preimage.
#include "field.glsl"
const uint MSG=SAVE+704;
void appendByte(inout uint n,uint b){
    uint pos=MSG+(n>>2);
    uint shift=8*(3-(n&3));
    S(pos)=((n&3)==0?0:S(pos)&~(255u<<shift))|((b&255)<<shift);
    n++;
}
void digest(uint n,out uint z[8]){
    uint bits=n*8;
    appendByte(n,128);
    while((n&63)!=56)appendByte(n,0);
    S(MSG+n/4)=0; n+=4;
    S(MSG+n/4)=bits;
    z=uint[](0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19);
    for(uint j=0;j<=n/4;j+=16){
        uint w[16];
        for(uint i=0;i<16;i++)w[i]=S(MSG+j+i);
#include "compress.glsl"
    }
    for(uint i=0;i<8;i++)z[i]=flip(z[i]);
}
const uint marker[21]=uint[](80,114,111,103,114,97,109,68,101,114,105,118,101,100,65,100,100,114,101,115,115);
void hashSlices(uint id){
    bool signer=id==1, search=id==11, pda=id!=10;
    if(signer && (r5>16ul || !valid(r4,16*uint(r5),false))){code=9;return;}
    for(uint j=0;j<(signer?uint(r5):1);j++){
        uint64_t ptr=signer?get(r4+16*j):r1, count=signer?get(r4+16*j+8):r2;
        if(count>(search?15ul:signer||pda?16ul:64ul) || !valid(ptr,16*uint(count),false)){
            code=9;return;
        }
        uint n=0;
        if(!pda)charge(85);
        for(uint i=0;i<uint(count);i++){
            uint64_t addr=get(ptr+i*16),size=get(ptr+i*16+8);
            if(size>(pda?32ul:4096ul) || n+uint(size)>4096 || !valid(addr,uint(size),false)){
                code=9;return;
            }
            if(!pda)charge(max(10u,uint(size)/2));
            for(uint k=0;k<uint(size);k++)appendByte(n,getByte(addr+k));
        }
        if(!signer && pda && !valid(r3,32,false))return;
        uint z[8];
        for(int b=255;b>0;b--){
            if(pda)charge(1500);
            if(code!=0)return;
            uint m=n;
            if(pda){
                if(search)appendByte(m,uint(b));
                for(uint i=0;i<32;i++)appendByte(m,signer?keyWord(prog,i/4)>>(8*(i&3)):getByte(r3+i));
                for(uint i=0;i<21;i++)appendByte(m,marker[i]);
            }
            digest(m,z);
            if(!pda || offCurve(z)){
                for(uint i=0;i<8;i++){
                    if(signer)S(SIGNERS+8*j+i)=z[i];
                    else writeVM((pda?r4:r3)+i*4,4,z[i]);
                }
                if(search)writeVM(r5,1,uint(b));
                r0=0ul;break;
            }
            if(!search || b==1){
                if(signer)code=9;
                r0=1ul;return;
            }
        }
    }
}
void syscall(uint id){
    if(id==1 || id==10 || id==11 || id==18){
        if(id==1)charge(LEGACY?1000:946);
        if(code==0 && (id!=1 || r5!=0ul))hashSlices(id);
        if(code==0 && id==1)invoke();
        return;
    }
    r0=0ul;
    if(id>=2 && id<=5){
        uint n=uint(r3);
        if(r3>262144ul){code=3;return;}
        charge(max(10u,n/250));
        if(code!=0 || !valid(r1,n,id!=5) || (id!=4 && !valid(r2,n,false)))return;
        if(id==2 && r1<r2+n && r2<r1+n){code=3;return;}
        int diff=0;
        for(uint i=0;i<n;i++){
            uint j=id==3 && r1>r2?n-1-i:i;
            uint v=id==4?uint(r2):getByte(r2+j);
            if(id==5){
                diff=int(getByte(r1+j))-int(v);
                if(diff!=0)break;
            }else setByte(r1+j,v);
        }
        if(id==5)writeVM(r4,4,uint(diff));
    }else if(id==12 || id==13){
        // Fixture clock at genesis, default rent, 2.0 exemption threshold.
        uint len=id==12?40:24;
        charge(100+len);
        for(uint j=0;j<len;j+=8)writeVM(r1+j,8,id==12?0ul:j==0?3480ul:j==8?0x4000000000000000ul:50ul);
    }else if(id==16){
        charge(100);r0=level+1;
    }else if(id==17){
        if(r2==0ul && r1<=32768-heapTop){
            r0=0x300000000ul+heapTop;
            heapTop=(heapTop+uint(r1)+7)&~7u;
        }
    }else if(id>=6 && id<=9){
        charge(id==6?max(100u,uint(r2)):100);
        if(id==6 && (r2>262144ul || !valid(r1,uint(r2),false)))code=3;
        if(id==8 && !valid(r1,32,false))code=3;
    }else if(id==19){
        if(r2>64ul || !valid(r1,uint(r2)*16,false)){code=3;return;}
        charge(100+100*uint(r2));
        for(uint i=0;i<uint(r2);i++){
            uint64_t addr=get(r1+i*16),n=get(r1+i*16+8);
            if(n>262144ul || !valid(addr,uint(n),false)){code=3;return;}
            charge(uint(n));
        }
    }else code=7; // abort, panic or unsupported import
}
