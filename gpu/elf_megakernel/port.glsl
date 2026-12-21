// One masked word port for both sBPF loads/stores and memory syscalls.
// One translation per guest word, even on subword stores.
uint port(uint region,uint offset,uint mask,uint value){
    uint w=offset/4;
    if(region<2)return cache[ro.x+w/4][w&3];
    if(region==4){
        uint k;
        if(w<2)k=24+w;
        else if(w>=S(19))k=IX+w-S(19);
        else{
            uint lo=0,hi=accounts();
            // Guess by ABI minimum unique-account stride. Large pools and
            // duplicate metas can invalidate either side of the guess.
            uint guess=min(w/2584,hi-1);
            if(base(guess)<=w){
                lo=guess;
                if(guess+1==hi || w<base(guess+1))hi=guess+1;
            }else hi=guess;
            while(lo+1<hi){
                uint mid=(lo+hi)/2;
                if(base(mid)<=w)lo=mid;else hi=mid;
            }
            uint t=row(lo),j=w-base(lo);
            if(j<22)k=t+16+j;
            else if(j>=S(t+6))k=t+38+j-S(t+6);
            else{
                uint a=source(lo);
                bool wr=mask!=0 && S(t+7)!=0;
                uint x=payloadMasked(a,j-22,wr,value,mask);
                if(!wr && ((x^value)&mask)!=0)code=8;
                return x;
            }
        }
        uint x=S(k);
        if(mask!=0)S(k)=(x&~mask)|(value&mask);
        return x;
    }
    // Narrow frontiers can afford direct private storage. Keep the
    // zero-fill bitmap separate so stack reads have no page-table chain.
#ifdef DIRECT
    if(region==3)w+=HEAP;
    uint tag=MAP+w/1024,bit=1u<<((w>>5)&31);
    if((S(tag)&bit)==0){
        if(mask==0)return 0;
        S(tag)|=bit;
        [[dont_unroll]] for(uint i=0;i<32;i++)S(PRIVATE+(w&~31u)+i)=0;
    }
    uint old=S(PRIVATE+w);
    if(mask!=0)S(PRIVATE+w)=(old&~mask)|(value&mask);
    return old;
#else
    if(region==3)w+=HEAP;
    uint idx=MAP+w/1024,m=S(idx),bit=1u<<((w/32)&31);
    if(m==0){
        if(mask==0)return 0;
        if(S(20)>=PRIVATE_PAGES){code=12;return 0;}
        m=++S(20);S(idx)=m;S(idx+128)=0;
    }
    uint b=PRIVATE+(m-1)*1024+(w&1023);
    uint tag=INIT+32*(m-1)+((w/32)&31);
    if((S(idx+128)&bit)==0){
        if(mask==0)return 0;
        S(idx+128)|=bit;
        S(tag)=0;
    }
    uint validBit=1u<<(w&31);
    uint v=(S(tag)&validBit)!=0?S(b):0;
    if(mask!=0){
        S(tag)|=validBit;
        S(b)=(v&~mask)|(value&mask);
    }
    return v;
#endif
}
