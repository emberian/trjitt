// C and Rust ABIs from fd_vm_cpi.h. Compare VM addresses before following
// Rust's Rc<RefCell<T>> through strong, weak, and borrow (three u64s).
uint lookupInfo(uint64_t key){
    for(uint i=0;i<accounts();i++)if(sameKey(key,source(i)))return i;
    code=9;return 0;
}
uint64_t supplied(uint i,bool rust){
    uint64_t addr=BASE+4*base(i);
    for(uint j=0;j<uint(r3);j++){
        uint64_t q=r2+(rust?48:56)*j;
        if(get(q)!=addr+8ul)continue;
        uint64_t lam=get(q+8),slice=get(q+16);
        if(rust){
            if(get(lam+24)==addr+72 && get(slice+24)==addr+88 &&
               get(q+24)==addr+40 && get(slice+32)==S(row(i)+36))return slice+32;
        }else if(lam==addr+72 && slice==S(row(i)+36) && get(q+24)==addr+88 &&
                 get(q+32)==addr+40)return q+16;
    }
    code=9;return 0ul;
}
void invoke(bool rust){
    if(level+1>=HEIGHT || calls>=TRACE || r3>MAX_ACCTS || r5>16ul ||
       !valid(r1,rust?80:40,false) || !valid(r2,(rust?48:56)*uint(r3),false)){code=9;return;}
    verifyChanges();
    if(code!=0)return;
    uint64_t key=rust?r1+48:get(r1),list=get(r1+(rust?0:8)),n=get(r1+16),
             data=get(r1+24),len=get(r1+(rust?40:32));
    if(n>MAX_ACCTS || len>1024ul || !valid(data,uint(len),false) ||
       !valid(list,(rust?34:16)*uint(n),false)){code=9;return;}
    uint programIndex=lookupInfo(key);
    if(code!=0)return;
    uint a0=source(programIndex),p=0;
    for(;p<PROGRAMS;p++){
        uint j=0;
        while(j<8 && keyWord(p,j)==bank[a0+j])j++;
        if(j==8)break;
    }
    if(bank[a0+19]!=1){code=9;return;}
    if(p==PROGRAMS){
        for(uint j=0;j<8;j++)if(bank[a0+j]!=0){yieldHost();return;}
        p=254;
    }
    if(!LEGACY)charge(uint(len)/250+uint(n)*34/250+uint(r3)*80/250);
    uint childFrame=S(17);
    if(childFrame==0){
        uint id=cfg.count+atomicAdd(scratch[0],1);
        if(id>=(scratch.length()-32)/STRIDE){code=12;return;}
        childFrame=frameBase(id);
        S(17)=childFrame;C(17)=0;
    }
    for(uint i=0;i<uint(n);i++){
        uint64_t m=list+(rust?34:16)*i;
        uint k=lookupInfo(rust?m:get(m));
        if(code!=0)return;
        uint h=handle(k),a=source(k);
        uint flags=uint(readVM(m+(rust?32:8),2));
        if(rust)flags=(flags>>8)|((flags&255)<<8);
        if((flags&~257u)!=0 || ((flags&1)!=0 && (h&WR)==0)){code=9;return;}
        uint64_t ref=supplied(k,rust);
        if(code!=0)return;
        if((flags&256)!=0 && (h&SIG)==0){
            bool ok=false;
            for(uint j=0;j<uint(r5);j++){
                uint l=0;
                while(l<8 && bank[a+l]==S(SIGNERS+8*j+l))l++;
                if(l==8)ok=true;
            }
            if(!ok){code=9;return;}
        }
        uint t=row(i),child=(h&ID)|((flags&1)!=0?WR:0)|((flags&256)!=0?SIG:0);
        bool unique=true;
        for(uint j=0;j<i;j++)if((C(row(j))&ID)==(h&ID)){
            child|=C(row(j));C(row(j))=child;unique=false;
        }
        if(unique && !LEGACY)charge(S(row(k)+36)/250);
        C(t)=child;C(t+2)=row(k);C(t+10)=uint(ref);C(t+11)=uint(ref>>32);
    }
    if(code!=0)return;
    C(META)=uint(n);
    for(uint j=0;j<uint(len);j+=4){
        uint z=0;
        for(uint k=0;k<4 && j+k<uint(len);k++)z|=getByte(data+j+k)<<(k*8);
        C(IX+2+j/4)=z;
    }
    saveRegs(1);
    S(12)=prog;S(13)=depth;S(14)=limit;S(15)=heapTop;S(21)=ixOffset;
    parent=frame;frame=childFrame;S(16)=parent;level++;R(RET)=0;
    serialize(p,uint(len));
}
