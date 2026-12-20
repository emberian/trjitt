// A private overlay survives the two independent CPI returns. The caller
// saves registers at s+24..47, the AMM pool lives at s+48..72.
const uint FEE=2, TWO=3, SWAP=4, COLD=5;
uint src(uint w,uint s) { return W(w+(mem[s+17]<2?1:14)); }
uint dst(uint w,uint s) { return W(w+(mem[s+17]<2?2:15)); }
void startTransfer(uint s,uint w,uint amount) {
    put64(s,get64(64*src(w,s)+16));
    put64(s+2,get64(64*dst(w,s)+16));
    mem[s+6]=amount;
    mem[s+7]=0;
}

// Truncate both operands by 16 bits, then correct from the signed
// residual. With reserves near 10^12 and dx <= 51000*10000 the quotient
// error is < 1 and the residual fits int64 even when the products wrap.
uint64_t price(uint64_t y,uint64_t dx,uint64_t den) {
    uint64_t q=((y>>16)*dx)/(den>>16);
    int64_t rem=int64_t(y*dx-q*den);
    return rem<0?q-1:(rem>=int64_t(den)?q+1:q);
}

uint swapQuote(uint s,uint w) {
    uint pool=64*W(w+10), outp=s+48;
    uint64_t rx=get64(pool),ry=get64(pool+2),fee=get64(pool+4);
    uint64_t x=rx,y=ry,amount=W(w+3),rolling=amount,quoted=0;
    uint64_t lo=get64(pool+8),hi=get64(pool+10);
    uint direction=W(16*cfg.n+w/16);
    for(uint r=0;r<W(w+12);r++) {
        uint64_t skew=((x^y^r)+mem[s+16])&31;
        uint64_t dx=rolling*(10000-fee-skew);
        uint64_t dy=price(y,dx,(x*10000+dx)|1);
        if ((r&1)==direction) {
            x+=(rolling>>2)+17;
            y-=min(dy>>2,y>>2);
        } else {
            y+=(rolling>>2)+19;
            x-=min(dy>>2,x>>2);
        }
        uint64_t spot=(y<<20)/((x>>12)|1)+dy;
        lo+=spot;
        if(lo<spot) hi++;
        quoted=(quoted+dy)^(spot&255);
        rolling=((rolling+dy)&32767)+1024;
    }
    uint settled=1000+uint(quoted%25000);
    put64(outp,direction!=0?rx+amount:rx-settled);
    put64(outp+2,direction!=0?ry-settled:ry+amount);
    put64(outp+4,fee);
    put64(outp+6,get64(pool+6)+amount);
    put64(outp+8,lo);
    put64(outp+10,hi);
    put64(outp+12,get64(pool+12)+1);
    put64(outp+14,settled);
    for(uint j=0;j<9;j++) mem[outp+16+j]=mem[s+8+j];
    return settled;
}

// TransferFeeAmount begins at byte 174, straddling three words.
void complete(uint id,uint code) {
    uint w=16*id,s=scratch(id),kind=W(w+13);
    uint a=64*src(w,s),b=64*dst(w,s);
    bool swapTx=kind==SWAP;
    uint d=status(cfg.n)+id*(swapTx?37:12);
    // Base fees survive instruction rollback.
    uint payer=64*(448+W(w+1)%128)+16;
    uint64_t lamports=get64(payer)-5000;
    put64(payer,lamports);
    put64(d+(swapTx?35:10),lamports);
    if(code==0) {
        uint64_t fee=0;
        if(kind==FEE || kind==TWO || swapTx) {
            fee=min(5000u,(mem[s+6]+99)/100);
            uint64_t withheld=(get64(b+43)>>16)|(uint64_t(mem[b+45]&65535)<<48);
            withheld+=fee;
            put64(b+43,(mem[b+43]&65535)|(withheld<<16));
            mem[b+45]=(mem[b+45]&0xffff0000u)|uint(withheld>>48);
            put64(d+8,withheld);
        }
        put64(a+16,get64(s));
        put64(b+16,get64(s+2)-fee);
        if(kind==TWO) {
            put64(64*W(w+1)+16,get64(s+18));
            put64(64*W(w+2)+16,get64(s+20));
            put64(d+4,get64(s+18));
            put64(d+6,get64(s+20));
        }
        put64(d,get64(s));
        put64(d+2,get64(s+2)-fee);
        if(swapTx) for(uint j=0;j<25;j++) {
            mem[64*W(w+10)+j]=mem[s+48+j];
            mem[d+10+j]=mem[s+48+j];
        }
    }
    mem[status(id)]=code+1;
}
