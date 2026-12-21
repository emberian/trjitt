bool owned(uint t){
    for(uint k=0;k<8;k++)if(S(t+40+k)!=keyWord(prog,k))return false;
    return true;
}
bool sameKey(uint64_t addr,uint a){
    if(!valid(addr,32,false))return false;
    for(uint j=0;j<8;j++)if(uint(readVM(addr+j*4,4))!=bank[a+j])return false;
    return true;
}
void serialize(uint p,uint len){
    selectProgram(p);
    S(20)=0;
    for(uint i=0;i<64+(heapSize+4095)/4096;i++)S(MAP+i)=0;
    uint n=accounts(),w=2;
    S(24)=n;S(25)=0;
    for(uint i=0;i<n;i++){
        uint h=handle(i),a=source(i),t=row(i),u=t+16;
        uint j=0;
        while(j<i && source(j)!=a)j++;
        S(t+1)=w;
        if(j<i){
            S(t+3)=0;S(u)=j;S(u+1)=0;w+=2;continue;
        }
        S(t+3)=1;
        uint caller=S(t+2);
        uint size=level==0?bank[a+18]:P(caller+36);

        S(u)=255|((h&SIG)!=0?256:0)|((h&WR)!=0?65536:0)|(bank[a+19]<<24);
        S(u+1)=0;
        for(uint k=0;k<8;k++){
            S(u+2+k)=bank[a+k];
            S(u+10+k)=S(t+40+k)=level==0?bank[a+8+k]:P(caller+40+k);
        }
        S(t+7)=uint((h&WR)!=0 && bank[a+19]==0 && owned(t));
        for(uint k=0;k<2;k++)S(t+12+k)=S(t+4+k)=S(u+18+k)=level==0?bank[a+16+k]:P(caller+34+k);
        S(t+8)=S(u+20)=size;S(u+21)=0;
        S(t+6)=22+2560+2*((size+7)/8);
        S(t+38)=S(t+39)=~0u;
        w+=S(t+6)+2;
    }
    S(19)=w;S(IX)=len;S(IX+1)=0;
    ixOffset=(w+2)*4;
    limit=ixOffset+len+32;
    // Direct physical writes to the small trailer avoid translating our
    // own virtual addresses during setup.
    uint trailer=IX+2+len/4,shift=(len&3)*8;
    uint carry=shift==0?0:S(trailer)&((1u<<shift)-1);
    for(uint k=0;k<8;k++){
        uint v=keyWord(p,k);
        S(trailer+k)=carry|(v<<shift);
        carry=shift==0?0:v>>(32-shift);
    }
    S(trailer+8)=carry;S(trailer+9)=0;
#ifndef COMPACT
    // SIMD-0449 account pointers following the aligned instruction trailer.
    uint tail=(limit+7)&~7u;
    limit=tail+8*n;
    for(uint i=0;i<n;i++){
        uint u=row(i);
        uint j=S(u+3)!=0?i:S(u+16);
        uint dst=IX+2+(tail-ixOffset)/4+2*i;
        S(dst)=4*base(j);S(dst+1)=4;
    }
#endif
    enter(p);
}
void verifyChanges(){
    uint64_t debit=0ul,credit=0ul;
    uint growth=0;
    for(uint i=0;i<accounts();i++){
        uint t=row(i),a=source(i),w=t+16;
        if(S(t+3)==0)continue;
        bool writable=(handle(i)&WR)!=0 && bank[a+19]==0;
        bool mine=owned(t);
        bool reassigned=false;
        for(uint k=0;k<8;k++){
            if(S(w+2+k)!=bank[a+k])code=8;
            if(S(w+10+k)!=S(t+40+k))reassigned=true;
        }
        uint len=S(w+20);
        if(len>bank[a+18])growth+=len-bank[a+18];
        if(growth>10240 || S(w+21)!=0 || len>bank[a+21] || len>bank[a+18]+10240 ||
           len>S(t+8)+10240 || len>10485760 || (len!=S(t+8) && (!mine || !writable)))code=8;
        if(code!=0)return;
        if(reassigned){
            if(!mine || !writable){code=8;return;}
            for(uint k=0;k<len;k+=4){
                uint x=payload(a,k/4,false,0);
                if(len-k<4)x&=(1u<<((len-k)*8))-1;
                if(x!=0){code=8;return;}
            }
            for(uint k=0;k<8;k++)S(t+40+k)=S(w+10+k);
            S(t+7)=0;
        }
        uint64_t before=pair64(S(t+4),S(t+5)),after=pair64(S(w+18),S(w+19));
        if(before!=after && (!writable || (before>after && !mine)))code=8;
        if(before>after){
            if(~debit<before-after)code=8;
            debit+=before-after;
        }else{
            if(~credit<after-before)code=8;
            credit+=after-before;
        }
    }
    if(debit!=credit)code=8;
    if(level==0){
        uint previous=bank[tx+2]==~1u?bank[tx-TX_WORDS*cfg.count+70]:0;
        if(previous+growth>10240)code=8;
        bank[tx+70]=previous+growth;
    }
}
void commitChanges(){
    for(uint i=0;i<accounts();i++){
        uint t=row(i),a=source(i),u=t+16;
        if((handle(i)&WR)==0 || S(t+3)==0)continue;
        if(level==0){
            for(uint j=0;j<8;j++)bank[a+8+j]=S(t+40+j);
            bank[a+16]=S(u+18);bank[a+17]=S(u+19);
            bank[a+18]=S(u+20);
        }else{
            uint caller=S(t+2);
            // Use the immutable entry balance, not the validation snapshot.
            // A grandchild may already have moved the latter (wrapped SOL).
            uint64_t delta=pair64(S(u+18),S(u+19))-pair64(S(t+12),S(t+13));
            uint64_t snap=pair64(P(caller+4),P(caller+5))+delta;
            P(caller+4)=uint(snap);P(caller+5)=uint(snap>>32);
            P(caller+34)=S(u+18);P(caller+35)=S(u+19);
            for(uint j=0;j<8;j++)P(caller+26+j)=P(caller+40+j)=S(t+40+j);
            P(caller+7)=uint((P(caller)&WR)!=0 && bank[a+19]==0);
            for(uint j=0;j<8;j++)if(P(caller+40+j)!=keyWord(P(12),j))P(caller+7)=0;
            if(P(caller+36)!=S(u+20)){
                uint64_t ptr=pair64(S(t+10),S(t+11));
                uint child=frame;
                frame=parent;
                uint bound=limit;limit=S(14);
                writeVM(ptr,8,S(caller+36)=S(caller+8)=scratch[child+32*(u+20)]);
                limit=bound;frame=child;
            }
        }
    }
    if(level!=0)return;
    for(uint i=0;i<R(18);i++){
        uint l=LINES+18*i,a=R(l),w=R(l+1),len=bank[a+18];
        for(uint j=0;j<16 && 4*(w+j)<len;j++){
            uint z=R(l+2+j),left=len-4*(w+j);
            bank[bank[a+20]+w+j]=left>=4?z:z&((1u<<(8*left))-1);
        }
    }
}
void resumeCaller(){
    frame=parent;parent=S(16);level--;
    selectProgram(S(12));depth=S(13);limit=S(14);heapTop=S(15);ixOffset=S(21);
    loadRegs(1);r0=0ul;
}
