// SHA-256 compression and Edwards decompression come from the grid shader.
// Assemble variable-length slice lists here instead of a fixed preimage.
#include "field.glsl"
shared uint message[1040];
#include "hashes.glsl"
void appendByte(inout uint n,uint b){
    uint pos=n>>2;
    if(gl_SubgroupInvocationID!=0){n++;return;}
    uint shift=8*(3-(n&3));
    message[pos]=((n&3)==0?0:message[pos]&~(255u<<shift))|((b&255)<<shift);
    n++;
}
void digest(uint n,uint bumpPos,uint bump,out uint z[8]){
    uint bits=n*8;
    if(gl_SubgroupInvocationID==0){
    appendByte(n,128);
    while((n&63)!=56)appendByte(n,0);
    message[n/4]=0; n+=4;
    message[n/4]=bits;
    }
    subgroupMemoryBarrierShared();subgroupBarrier();
    n=((bits/8+72)&~63u)-4;
    z=uint[](0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19);
    for(uint j=0;j<=n/4;j+=16){
        uint w[16];
        for(uint i=0;i<16;i++)w[i]=message[j+i];
        if((bumpPos>>6)==j/16)w[(bumpPos>>2)&15]|=bump<<(8*(3-(bumpPos&3)));
#include "compress.glsl"
    }
    for(uint i=0;i<8;i++)z[i]=flip(z[i]);
}
const uint marker[21]=uint[](80,114,111,103,114,97,109,68,101,114,105,118,101,100,65,100,100,114,101,115,115);
void hashSlices(uint id){
    bool signer=id==1 || id==22, search=id==11, pda=signer || search || id==18;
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
        if(id==23 || id==24){
            if(gl_SubgroupInvocationID==0){
                uint z[8];
                if(id==23)keccak(n,z);else blake3(n,z);
                for(uint i=0;i<8;i++)writeVM(r3+4*i,4,z[i]);
                r0=0ul;
            }
            return;
        }
        uint bumpPos=search?n:~0u;
        if(pda){
            if(search)appendByte(n,0);
            for(uint i=0;i<32;i++)appendByte(n,signer?keyWord(prog,i/4)>>(8*(i&3)):getByte(r3+i));
            for(uint i=0;i<21;i++)appendByte(n,marker[i]);
        }
        uint lane=gl_SubgroupInvocationID;
        for(int b=255;b>0;b-=32){
            uint z[8],bump=uint(b)-lane;
            digest(n,bumpPos,bump,z);
            bool ok=!pda || (bump!=0 && offCurve(z));
            uvec4 hits=subgroupBallot(ok);
            uint first=any(notEqual(hits,uvec4(0)))?subgroupBallotFindLSB(hits):32;
            if(pda && !signer)charge(1500*(search?min(first+1,min(uint(b),32u)):1));
            if(code!=0)return;
            if(first<32){
                for(uint i=0;i<8;i++){
                    uint x=subgroupShuffle(z[i],first);
                    if(lane==0){
                        if(signer)S(SIGNERS+8*j+i)=x;
                        else writeVM((pda?r4:r3)+i*4,4,x);
                    }
                }
                if(search && lane==0)writeVM(r5,1,uint(b)-first);
                r0=0ul;break;
            }
            if(!search || b<=32){
                if(signer)code=9;
                r0=1ul;return;
            }
        }
    }
}
