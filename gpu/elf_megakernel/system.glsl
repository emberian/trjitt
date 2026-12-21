// Execute native System instructions against the same transactional headers
// as sBPF. No bank changes become visible until the root commits.
bool privileges(uint i,uint flags){return i<accounts() && (handle(i)&flags)==flags;}
uint64_t balanceOf(uint i){uint t=row(i);return pair64(S(t+34),S(t+35));}
void setBalance(uint i,uint64_t v){uint t=row(i);S(t+34)=uint(v);S(t+35)=uint(v>>32);}
void systemProgram(){
    charge(150);
    uint n=S(IX);
    if(code!=0 || n<4){code=9;return;}
    uint64_t data=BASE+ixOffset;
    uint op=S(IX+2);
    bool create=op==0 || op==3,seeded=op==3,allocate=op==8 || create,assign=op==1 || create;
    if(!assign && !allocate && op!=2){code=9;return;}
    uint i=create?1:0,t=row(i);
    uint skip=0;
    if(seeded){
        if(n<92 || !privileges(1,WR)){code=9;return;}
        uint64_t size=get(data+36);
        if(size>32ul || n<92+size){code=9;return;}
        skip=40+uint(size);
        uint baseIndex=accounts()>2?2:0;
        if(!privileges(baseIndex,SIG) || !sameKey(data+4,source(baseIndex))){code=9;return;}
        uint len=0;
        for(uint j=0;j<32;j++)appendByte(len,getByte(data+4+j));
        for(uint j=0;j<size;j++)appendByte(len,getByte(data+44+j));
        for(uint j=0;j<32;j++)appendByte(len,getByte(data+20+skip+j));
        uint z[8];digest(len,~0u,0,z);
        for(uint j=0;j<8;j++)if(bank[source(1)+j]!=z[j]){code=9;return;}
    }
    if((allocate || assign) && (!privileges(i,WR|(seeded?0:SIG)) || S(t+7)==0)){
        code=9;return;
    }
    if(create || op==2){
        if(n<12+skip || !privileges(0,WR|SIG) || !privileges(1,WR) ||
           S(row(0)+7)==0 || S(row(0)+36)!=0 || (create && balanceOf(1)!=0ul)){
            code=9;return;
        }
        uint64_t value=get(data+4+skip);
        if(balanceOf(0)<value || ~balanceOf(1)<value){code=9;return;}
        if(source(0)!=source(1)){
            setBalance(0,balanceOf(0)-value);setBalance(1,balanceOf(1)+value);
        }
    }
    if(allocate){
        if(n<(create?20:12)+skip || S(t+36)!=0){code=9;return;}
        uint64_t space=get(data+(create?12:4)+skip);
        if(space>10240ul || space>bank[source(i)+21]){code=9;return;}
        S(t+36)=uint(space);
        for(uint j=0;j<uint(space);j+=4)payload(source(i),j/4,true,0);
    }
    verifyChanges();
    if(code!=0)return;
    if(assign){
        uint start=(create?20:4)+skip;
        if(n<start+32){code=9;return;}
        for(uint j=0;j<8;j++)S(t+26+j)=S(t+40+j)=uint(readVM(data+start+4*j,4));
    }
    if(code!=0)return;
    commitChanges();
    if(level!=0)resumeCaller();
    else r0=0ul;
}
