// IDs 0 and 1 are single sBPF loads and stores. IDs 2-5 walk
// two buffers, sharing the same translated port with ordinary VM accesses.
uint64_t accessMemory(uint id,uint64_t addr,uint n,uint64_t bits){
    bool copy=id>=2;
    bool back=false,aligned=false,src=false;
    uint64_t result=0ul;
    if(copy){
        r0=0ul;
        n=uint(r3);
        if(r3>262144ul){code=3;return 0ul;}
        charge(max(10u,n/250));
        if(code!=0 || !valid(r1,n,id!=5) || (id!=4 && !valid(r2,n,false)))return 0ul;
        if(id==2 && r1<r2+n && r2<r1+n){code=3;return 0ul;}
        if(id==5 && !valid(r4,4,true))return 0ul;
        back=id==3 && r1>r2;
        aligned=id==4 || ((uint(r1)^uint(r2))&3)==0;
        src=id!=4;
        bits=(uint(r2)&255)*0x01010101u;
    }else if(!valid(addr,n,id==1))return 0ul;
    uint i=0;
    for(;;){
        if(i==n){
            if(id!=5)break;
            addr=r4;bits=result;id=1;copy=false;i=0;n=4;
        }
        uint width,shift;bool writeAccess;
        if(copy){
            uint j=back?n-i:i;
            width=aligned && n-i>=4 && ((uint(r1)+j)&3)==0?4:1;
            if(back)j-=width;
            addr=(src?r2:r1)+j;
            writeAccess=!src && id!=5;
        }else{
            width=min(n-i,4-(uint(addr)&3));
            writeAccess=id==1;
        }
        shift=8*(uint(addr)&3);
        uint mask=width==4?~0u:(1u<<(width*8))-1;
        uint u=port(uint(addr>>32),uint(addr),writeAccess?mask<<shift:0,uint(bits)<<shift);
        if(code!=0)break;
        u=(u>>shift)&mask;
        if(copy){
            if(src){bits=u;src=false;continue;}
            if(id==5 && u!=uint(bits)){
                uint low=uint(findLSB(u^uint(bits)))&24;
                result=((u>>low)&255)-((uint(bits)>>low)&255);
                i=n;continue;
            }
            src=id!=4;
        }else{
            result|=uint64_t(u)<<(8*i);
            addr+=width;bits>>=8*width;
        }
        i+=width;
    }
    return result;
}
void syscall(uint id){
    r0=0ul;
    if(id==16){
        charge(100);r0=level+1;
    }else if(id==17){
        if(r2==0ul && r1<=heapSize-heapTop){
            r0=0x300000000ul+heapTop;
            heapTop=(heapTop+uint(r1)+7)&~7u;
        }
    }else if(id>=6 && id<=9){
        charge(id==6?max(100u,uint(r2)):100);
        if(id==6 && (r2>262144ul || !valid(r1,uint(r2),false)))code=3;
        if(id==8 && !valid(r1,32,false))code=3;
    }else if(id==12 || id==13 || (id>=19 && id<=21) || id==25 || id==26){
        reason=32+id;
    }else code=7;
}
