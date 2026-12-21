#include "sysvar.glsl"
void coldSyscall(uint id){
    r0=0ul;
    if(id==12 || id==13 || id==25 || id==26){
        getSysvar(id);
    }else if(id==20){
        if(r2>1024ul || !valid(r1,uint(r2),false)){code=3;return;}
        charge(100+uint(r2)/250);
        R(RET)=uint(r2);R(RET+1)=prog;
        for(uint j=0;j<uint(r2);j++)R(RET+2+j/4)=bitfieldInsert(R(RET+2+j/4),getByte(r1+j),int(j&3)*8,8);
    }else if(id==21){
        uint n=uint(min(r2,uint64_t(R(RET))));
        charge(100+(n+32)/250);r0=R(RET);
        if(n!=0 && valid(r1,n,true) && valid(r3,32,true)){
            for(uint j=0;j<n;j++)setByte(r1+j,R(RET+2+j/4)>>(8*(j&3)));
            for(uint j=0;j<8;j++)writeVM(r3+4*j,4,keyWord(R(RET+1),j));
        }
    }else if(id==19){
        if(r2>64ul || !valid(r1,uint(r2)*16,false)){code=3;return;}
        charge(100+100*uint(r2));
        for(uint i=0;i<uint(r2);i++){
            uint64_t addr=get(r1+i*16),n=get(r1+i*16+8);
            if(n>262144ul || !valid(addr,uint(n),false)){code=3;return;}
            charge(uint(n));
        }
    }
}
