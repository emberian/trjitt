// Account indices and privileges are held outside guest memory. A snapshot
// per unique account attributes deltas to the program that produced them,
// even if an intervening CPI legitimately changed a foreign account.
const uint TABLE=META+32, IX=META+1600, SIGNERS=IX+256;
const uint WR=1u<<24, SIG=2u<<24, ID=WR-1;
uint row(uint i){return TABLE+88*i;}
uint keyWord(uint p,uint j){return cache[4*p+2+(j>>2)][j&3];}
uint accounts(){return S(META);}
uint handle(uint i){return S(row(i));}
uint base(uint i){return S(row(i)+1);}
uint source(uint i){return 100*(handle(i)&ID);}
uint words(uint a){return (bank[a+18]+3)/4;}
bool owned(uint a){
    for(uint k=0;k<8;k++)if(bank[a+8+k]!=keyWord(prog,k))return false;
    return true;
}
bool sameKey(uint64_t addr,uint a){
    if(!valid(addr,32,false))return false;
    for(uint j=0;j<8;j++)
        if(uint(readVM(addr+j*4,4))!=bank[a+j])return false;
    return true;
}
void serialize(uint p,uint len){
    for(uint i=0;i<116;i++)S(PAGES+i)=0;
    uint n=accounts(),w=INPUT+2;
    storeWord(INPUT,n);
    for(uint i=0;i<n;i++){
        uint h=handle(i),a=source(i),t=row(i);
        uint j=0;
        while(j<i && source(j)!=a)j++;
        if(j<i){
            S(t+1)=base(j); S(t+3)=0;
            storeWord(w,j); w+=2; continue;
        }
        S(t+1)=w; S(t+3)=1;
        uint size=bank[a+18];
        storeWord(w,255|((h&SIG)!=0?256:0)|((h&WR)!=0?65536:0)|(bank[a+19]<<24));
        for(uint k=0;k<16;k++)storeWord(w+2+k,bank[a+k]);
        storeWord(w+20,size); storeWord(w+21,0);
        uint caller=S(t+2);
        for(uint k=0;k<2+words(a);k++){
            uint dst=w+(k<2?18:20)+k;
            uint v=level==0?bank[a+(k<2?16:18)+k]:P(caller+(dst-w));
            storeWord(dst,v); S(t+4+k)=v;
        }
        w+=22+2560+2*((size+7)/8);
        storeWord(w,~0u); storeWord(w+1,~0u); w+=2;
    }
    storeWord(w,len); w+=2;
    ixOffset=(w-INPUT)*4;
    for(uint k=0;k<(len+3)/4;k++)storeWord(w+k,S(IX+k));
    limit=ixOffset+len+32;
    for(uint k=0;k<32;k++)setByte(BASE+ixOffset+len+k,keyWord(p,k/4)>>(8*(k&3)));
    enter(p);
}

void verifyChanges(){
    uint64_t debit=0ul,credit=0ul;
    for(uint i=0;i<accounts();i++){
        uint t=row(i),a=source(i),w=base(i);
        if(S(t+3)==0)continue;
        bool writable=(handle(i)&WR)!=0 && bank[a+19]==0;
        bool mine=owned(a);
        for(uint k=0;k<16;k++)if(S(w+2+k)!=bank[a+k])code=8;
        if(S(w+20)!=bank[a+18] || S(w+21)!=0)code=8;
        uint64_t before=pair64(S(t+4),S(t+5)),after=pair64(S(w+18),S(w+19));
        if(before!=after && (!writable || (before>after && !mine)))code=8;
        if(before>after){
            if(~debit<before-after)code=8;
            debit+=before-after;
        }else{
            if(~credit<after-before)code=8;
            credit+=after-before;
        }
        if(!writable || !mine)for(uint k=0;k<words(a);k++)
            if(S(w+22+k)!=S(t+6+k))code=8;
    }
    if(debit!=credit)code=8;
}

void commitChanges(){
    for(uint i=0;i<accounts();i++){
        uint h=handle(i),w=base(i),a=source(i),t=row(i);
        if((h&WR)==0 || S(t+3)==0)continue;
        for(uint k=0;k<2+words(a);k++){
            uint off=(k<2?18:20)+k,v=S(w+off);
            if(level==0)bank[a+off-2]=v;
            else{
                P(S(t+2)+off)=v;
                P(S(t+86)+4+k)=v;
            }
        }
    }
}

// Resolve by key, then require canonical pointers into the caller's
// serialized view. Its lamports and data already contain caller stores.
uint lookupInfo(uint64_t key){
    for(uint i=0;i<accounts();i++)
        if(sameKey(key,source(i)))return i;
    code=9;return 0;
}
bool supplied(uint i){
    uint64_t addr=BASE+4*(base(i)-INPUT);
    for(uint j=0;j<uint(r3);j++){
        uint64_t q=r2+56*j;
        if(get(q)==addr+8ul && get(q+8ul)==addr+72ul &&
           get(q+16ul)==bank[source(i)+18] && get(q+24ul)==addr+88ul &&
           get(q+32ul)==addr+40ul)return true;
    }
    return false;
}
void invoke(){
    if(level+1>=HEIGHT || calls>=TRACE || r3>16ul || r5>16ul || !valid(r1,40,false) ||
       !valid(r2,56*uint(r3),false)){code=9;return;}
    verifyChanges();
    if(code!=0)return;
    uint64_t key=get(r1),list=get(r1+8ul),n=get(r1+16ul),data=get(r1+24ul),len=get(r1+32ul);
    if(n>16ul || len>1024ul || !valid(data,uint(len),false) ||
       !valid(list,16*uint(n),false)){code=9;return;}
    uint programIndex=lookupInfo(key);
    if(code!=0)return;
    uint programAccount=source(programIndex),p=0;
    for(;p<PROGRAMS;p++){
        uint j=0;
        while(j<8 && keyWord(p,j)==bank[programAccount+j])j++;
        if(j==8)break;
    }
    if(code!=0 || p==PROGRAMS || bank[programAccount+19]!=1){code=9;return;}
    if(!LEGACY)charge(uint(len)/250+uint(n)*34/250+uint(r3)*80/250);
    uint childFrame=S(META+17);
    if(childFrame==0){
        uint id=cfg.count+atomicAdd(scratch[0],1);
        if(id>=(scratch.length()-32)/STRIDE){code=12;return;}
        childFrame=frameBase(id);
        S(META+17)=childFrame;
        C(META+17)=0;
    }
    for(uint i=0;i<uint(n);i++){
        uint64_t m=list+16*i;
        uint k=lookupInfo(get(m));
        if(code!=0)return;
        uint h=handle(k),a=source(k);
        uint flags=uint(readVM(m+8ul,2));
        if((flags&~257u)!=0 || ((flags&1)!=0 && (h&WR)==0) || !supplied(k)){code=9;return;}
        if((flags&256)!=0 && (h&SIG)==0){
            bool ok=false;
            for(uint j=0;j<uint(r5);j++){
                uint l=0;
                while(l<8 && bank[a+l]==S(SIGNERS+8*j+l))l++;
                if(l==8)ok=true;
            }
            if(!ok){code=9;return;}
        }
        uint t=row(i);
        uint child=(h&ID)|((flags&1)!=0?WR:0)|((flags&256)!=0?SIG:0);
        for(uint j=0;j<i;j++)if((C(row(j))&ID)==(h&ID)){
            child|=C(row(j)); C(row(j))=child;
        }
        if(!LEGACY){
            uint j=0;
            while(j<i && (C(row(j))&ID)!=(h&ID))j++;
            if(j==i)charge(bank[a+18]/250);
        }
        C(t)=child; C(t+2)=base(k); C(t+86)=row(k);
    }
    if(code!=0)return;
    C(META)=uint(n);
    for(uint j=0;j<uint(len);j+=4){
        uint z=0;
        for(uint k=0;k<4 && j+k<uint(len);k++)z|=getByte(data+j+k)<<(k*8);
        C(IX+j/4)=z;
    }
    saveRegs(META+1);
    S(META+12)=prog; S(META+13)=depth; S(META+14)=limit; S(META+15)=heapTop;
    parent=frame; frame=childFrame; S(META+16)=parent; level++;
    serialize(p,uint(len));
}
void resumeCaller(){
    frame=parent; parent=S(META+16); level--;
    selectProgram(S(META+12)); depth=S(META+13); limit=S(META+14); heapTop=S(META+15);
    loadRegs(META+1);
    r0=0ul;
}
