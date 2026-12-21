// Keccak-256 (Solana uses domain 0x01, distinct from SHA3-256).
uint messageWord(uint j,uint n){return 4*j<n?flip(message[j]):0;}
void keccak(uint n,out uint z[8]){
    const uint rotation[25]=uint[](0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14);
    const uint64_t rc[24]=uint64_t[](
        1ul,0x8082ul,0x800000000000808aul,0x8000000080008000ul,
        0x808bul,0x80000001ul,0x8000000080008081ul,0x8000000000008009ul,
        0x8aul,0x88ul,0x80008009ul,0x8000000aul,0x8000808bul,
        0x800000000000008bul,0x8000000000008089ul,0x8000000000008003ul,
        0x8000000000008002ul,0x8000000000000080ul,0x800aul,0x800000008000000aul,
        0x8000000080008081ul,0x8000000000008080ul,0x80000001ul,0x8000000080008008ul);
    uint64_t a[25],b[25],c[5];
    for(uint i=0;i<25;i++)a[i]=0ul;
    for(uint start=0;start<=n;start+=136){
        for(uint i=0;i<17;i++){
            uint j=start/4+2*i;
            a[i]^=pair64(messageWord(j,n),messageWord(j+1,n));
        }
        if(n-start<136){
            a[(n-start)/8]^=1ul<<(8*(n&7));
            a[16]^=1ul<<63;
        }
        [[dont_unroll]] for(uint round=0;round<24;round++){
            for(uint i=0;i<5;i++)c[i]=a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20];
            for(uint i=0;i<25;i++){
                uint x=i%5,y=i/5,r=rotation[i];
                uint64_t v=c[(x+1)%5],w=a[i]^c[(x+4)%5]^((v<<1)|(v>>63));
                b[y+5*((2*x+3*y)%5)]=r==0?w:(w<<r)|(w>>(64-r));
            }
            for(uint i=0;i<25;i++)a[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);
            a[0]^=rc[round];
        }
    }
    for(uint i=0;i<8;i++)z[i]=uint(a[i/2]>>(32*(i&1)));
}
const uint IV[8]=uint[](0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19);
void blakeCompress(inout uint cv[8],in uint blockWords[16],uint ctr,uint len,uint flags){
    const uint perm[16]=uint[](2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8);
    uint v[16],m[16];
    for(uint i=0;i<8;i++)v[i]=cv[i];
    for(uint i=0;i<4;i++)v[8+i]=IV[i];
    v[12]=ctr;v[13]=0;v[14]=len;v[15]=flags;
    [[dont_unroll]] for(uint j=0;j<7;j++){
        for(uint i=0;i<8;i++){
            uint a=i%4,s=i/4,b=4+(a+s)%4,c=8+(a+2*s)%4,d=12+(a+3*s)%4;
            v[a]+=v[b]+blockWords[i*2];v[d]=rotr(v[d]^v[a],16);
            v[c]+=v[d];v[b]=rotr(v[b]^v[c],12);
            v[a]+=v[b]+blockWords[i*2+1];v[d]=rotr(v[d]^v[a],8);
            v[c]+=v[d];v[b]=rotr(v[b]^v[c],7);
        }
        for(uint i=0;i<16;i++)m[i]=blockWords[perm[i]];
        blockWords=m;
    }
    for(uint i=0;i<8;i++)cv[i]=v[i]^v[i+8];
}
// At most four 1024-byte chunks. Reduce neighboring chaining values first,
// carrying an unmatched right child to the next row.
void blake3(uint n,out uint z[8]){
    uint tree[32],m[16],chunks=max(1u,(n+1023)/1024);
    for(uint k=0;k<chunks;k++){
        uint len=min(n-1024*k,1024u);
        z=IV;
        for(uint j=0;j<max(len,1u);j+=64){
            uint width=min(len-j,64u);
            for(uint i=0;i<16;i++)m[i]=messageWord(256*k+j/4+i,n);
            uint flags=(j==0?1:0)|(j+width==len?(chunks==1?10:2):0);
            blakeCompress(z,m,k,width,flags);
        }
        for(uint i=0;i<8;i++)tree[k*8+i]=z[i];
    }
    while(chunks>1){
        for(uint k=0;k<chunks/2;k++){
            for(uint i=0;i<16;i++)m[i]=tree[16*k+i];
            z=IV;blakeCompress(z,m,0,64,chunks==2?12:4);
            for(uint i=0;i<8;i++)tree[8*k+i]=z[i];
        }
        if((chunks&1)!=0)for(uint i=0;i<8;i++)tree[8*(chunks/2)+i]=tree[8*(chunks-1)+i];
        chunks=(chunks+1)/2;
    }
}
