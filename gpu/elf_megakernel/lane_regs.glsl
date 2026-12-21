// One column per lane. Dynamic register selection is a single indexed LDS
// operation instead of an eleven-way 64-bit mux live across every VM op.
shared uint64_t rf[11*32];
#define REG(j) rf[32*(j)+gl_LocalInvocationID.x]
#define r0 REG(0)
#define r1 REG(1)
#define r2 REG(2)
#define r3 REG(3)
#define r4 REG(4)
#define r5 REG(5)
#define r6 REG(6)
#define r7 REG(7)
#define r8 REG(8)
#define r9 REG(9)
#define r10 REG(10)
uint64_t reg(uint i){return REG(min(i,10u));}
void put(uint i,uint64_t value){if(i<=10)REG(i)=value;}
