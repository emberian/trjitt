// A host yield preserves the raw import hash at CONT+13 and the PC just
// past the call. A consumer must supply the result/edits and CU, then clear
// the reason before resuming. The parity harness rejects unresolved calls.
const uint YIELD_HOST=29;
void yieldHost(){
    reason=YIELD_HOST;
    R(CONT+1)=reason;
    bank[tx+4]=14;bank[tx+5]=(cfg.budget&0x1fffffffu)-cu;
    bank[tx+6]=R(CONT+13);bank[tx+7]=calls|(prog<<16);
}
// The root handle never changes. The current frame may point into a child
// chain. Publish it before the next shader dispatch, including on failure.
void suspendVM(){
#ifdef HOT
    R(CONT+1)=reason;R(CONT+3)=pc;R(CONT+5)=depth;
    R(CONT+7)=cu;R(CONT+9)=heapTop;R(CONT+12)=code;
#ifdef WATCH_PC
    R(CONT+11)=visits;
#endif
#else
    R(CONT)=frame;R(CONT+1)=reason;R(CONT+2)=prog;R(CONT+3)=pc;
    R(CONT+4)=level;R(CONT+5)=depth;R(CONT+6)=limit;
    R(CONT+7)=cu;R(CONT+8)=calls;R(CONT+9)=heapTop;
    R(CONT+10)=ixOffset;R(CONT+11)=visits;R(CONT+12)=code;
#endif
    for(uint i=0;i<11;i++){
        uint64_t x=reg(i);
        R(CONT+16+2*i)=uint(x);R(CONT+17+2*i)=uint(x>>32);
    }
}
void restoreVM(){
    frame=R(CONT);parent=S(16);reason=R(CONT+1);selectProgram(R(CONT+2));pc=R(CONT+3);
    level=R(CONT+4);depth=R(CONT+5);limit=R(CONT+6);
    cu=R(CONT+7);calls=R(CONT+8);heapTop=R(CONT+9);
    ixOffset=R(CONT+10);visits=R(CONT+11);code=R(CONT+12);
    for(uint i=0;i<11;i++)put(i,pair64(R(CONT+16+2*i),R(CONT+17+2*i)));
}
