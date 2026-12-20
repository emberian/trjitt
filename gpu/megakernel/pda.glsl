// One fixed 4-byte seed, bump, 32-byte program ID, ProgramDerivedAddress.
// SHA words are big endian. Return the digest as little endian dwords.
const uint K[64] = uint[](
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2);
uint rotr(uint a,uint n) { return (a>>n)|(a<<(32-n)); }
uint flip(uint a) { return ((a&255)<<24)|((a&65280)<<8)|((a>>8)&65280)|(a>>24); }
void candidate(uint seed,uint bump,out uint z[8]) {
    z=uint[](0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19);
    uint w[16];
    for (uint part=0;part<2;part++) {
        for (uint j=0;j<16;j++) w[j]=0;
#ifdef PROD
        // Padded amm_vault || pool key || bump || program id || marker.
        // The bump is byte 41 in a 95-byte preimage.
        for(uint j=0;j<8;j++) {
            uint64_t pair=text[13027+16*seed+8*part+j];
            w[2*j]=flip(uint(pair));
            w[2*j+1]=flip(uint(pair>>32));
        }
        if(part==0) w[10]|=bump<<16;
#else
        if (part==0) {
            w[0]=flip(seed); w[1]=(bump<<24)|0x424242;
            for (uint j=2;j<9;j++) w[j]=0x42424242;
            w[9]=0x4250726f; w[10]=0x6772616d; w[11]=0x44657269;
            w[12]=0x76656441; w[13]=0x64647265; w[14]=0x73738000;
        } else w[15]=464;
#endif
        uint a=z[0],b=z[1],c=z[2],d=z[3],e=z[4],f=z[5],g=z[6],h=z[7];
        for (uint i=0;i<64;i++) {
            uint x=w[(i+1)&15],y=w[(i+14)&15];
            if (i>=16) w[i&15]+=(rotr(x,7)^rotr(x,18)^(x>>3))+w[(i+9)&15]+
                                  (rotr(y,17)^rotr(y,19)^(y>>10));
            uint u=h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i&15];
            uint v=(rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c));
            h=g; g=f; f=e; e=d+u; d=c; c=b; b=a; a=u+v;
        }
        z[0]+=a;z[1]+=b;z[2]+=c;z[3]+=d;z[4]+=e;z[5]+=f;z[6]+=g;z[7]+=h;
    }
    for (uint j=0;j<8;j++) z[j]=flip(z[j]);
}

// Field multiplication modulo 2^255 - 19, 15 limbs of 17 bits.
// Fold the high half during convolution. Two extra passes absorb carries.
struct Field { uint x[15]; };
const uint M=131071;
Field product(Field a,Field b) {
    Field z;
    uint64_t c=0;
    [[unroll]] for (int i=0;i<15;i++) {
        [[unroll]] for (int j=0;j<15;j++)
            c+=uint64_t(a.x[j])*uint64_t(b.x[(i+15-j)%15]*(j>i?19u:1u));
        z.x[i]=uint(c)&M; c>>=17;
    }
    [[unroll]] for (int k=0;k<2;k++) {
        c*=19;
        [[unroll]] for (int i=0;i<15;i++) {
            c+=z.x[i]; z.x[i]=uint(c)&M; c>>=17;
        }
    }
    return z;
}

// Edwards decompression succeeds iff (y²-1)/(d*y²+1) has a square
// root. Multiplying by the denominator squared preserves that test.
bool offCurve(uint z[8]) {
    Field y;
    [[unroll]] for (int i=0;i<15;i++) {
        int j=i*17/32;
        y.x[i]=uint((uint64_t(z[j])|(uint64_t(z[min(j+1,7)])<<32))>>(i*17%32))&M;
    }
    Field d=Field(uint[](96419,68012,54130,93885,7562,27146,114729,77824,
                         96744,15547,78288,118385,46847,92017,83981));
    Field u=product(y,y),v=product(d,u);
    v.x[0]++;
    // Add p-1 to u before normalization.
    u.x[0]+=M-19;
    [[unroll]] for (int i=1;i<15;i++) u.x[i]+=M;
    Field x=product(u,v),r=x;
    // Euler criterion, exponent 2^254-10 (bits 0 and 3 clear).
    [[dont_unroll]] for (int i=252;i>=0;i--) {
        r=product(r,r);
        if (i!=3 && i!=0) r=product(r,x);
    }
    bool minusOne=r.x[0]==M-19;
    [[unroll]] for (int i=1;i<15;i++) minusOne=minusOne && r.x[i]==M;
    return minusOne;
}

uint findAddress(uint seed, out uint digest[8]) {
    uint lane=gl_SubgroupInvocationID;
    for (int base=255;base>0;base-=32) {
        uint z[8],bump=uint(base)-lane;
        candidate(seed,bump,z);
        uvec4 mask=subgroupBallot(offCurve(z) && bump>0);
        // Reverse to make the largest bump the most significant bit.
        if (mask.x!=0) {
            uint best=31-subgroupBallotFindMSB(uvec4(bitfieldReverse(mask.x),0,0,0));
            for (int i=0;i<8;i++) digest[i]=subgroupShuffle(z[i],best);
            return uint(base)-best;
        }
    }
    return 0;
}
