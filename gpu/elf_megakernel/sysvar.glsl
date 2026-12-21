// Clock, rent and epoch schedule in the cache prefix at byte 16384.
// Dedicated helpers return padded Rust structs, generic get_sysvar slices
// the serialized sysvar account (no padding).
const uint ids[24]=uint[](
  0x17d5a706,0xc974c718,0x98635628,0xb65e1d69,0xa3b85e8b,0x5c6d4b9b,0x215b5573,0,
  0x17d5a706,0x515c2c19,0x4cc98c21,0x7ff14a3d,0x08eeda58,0x44fda19b,0x8ad9dbe3,0,
  0x17d5a706,0xee3fdc18,0x7fe4d302,0xb0f80001,0x2e94f754,0x3f1e5960,0xa8198750,5);
void getSysvar(uint id){
    uint k=id==12?0:id==13?1:2;
    bool slice=id==25;
    if(slice){
        if(r4>262144ul){code=3;return;}
        charge(100+max(uint(r4)/250,10u));
        for(k=0;k<3;k++){
            uint j=0;
            while(j<8 && readVM(r1+4*j,4)==ids[k*8+j])j++;
            if(j==8)break;
        }
        if(k==3){r0=2ul;return;}
    }
    uint len=k==1?17:k==2?33:40;
    uint n=k==1?24:40;
    if(slice){
        if(r3>len || r4>len-r3){r0=1ul;return;}
        n=uint(r4);
    }else charge(100+n);
    uint64_t dst=slice?r2:r1;
    if(!valid(dst,n,true))return;
    for(uint i=0;i<n;i++){
        uint j=slice?uint(r3)+i:i;
        bool pad=!slice && ((k==1 && j>=17) || (k==2 && j>=17 && j<24));
        if(!slice && k==2 && j>=24)j-=7;
        uint v=cache[1024+3*k+j/16][(j/4)&3];
        setByte(dst+i,pad?0:v>>(8*(j&3)));
    }
}
