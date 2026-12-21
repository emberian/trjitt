// Work is never waited on inside a workgroup. Retire dispatches release
// tickets; the next admission dispatch sees all enqueues via a Vulkan
// memory barrier, including those from other CUs.
const uint QUEUE=1u<<30, JOB=28;
uint queueBase(){return cfg.first&(QUEUE-1);}
uint packetAddress(uint id){
    return (cfg.first&QUEUE)!=0?R(JOB):queueBase()+TX_WORDS*id;
}
#ifdef ADMISSION
uint steal(){
    uint q=queueBase(),n=bank[q+1],group=gl_WorkGroupID.x%4,end=bank[q+6+group];
    // Reserve a contiguous span for this wave's free workers.
    uvec4 freeLanes=subgroupBallot(true);
    uint count=subgroupBallotBitCount(freeLanes);
    uint start=0;
    if(gl_SubgroupInvocationID==subgroupBallotFindLSB(freeLanes)){
        for(;;){
            start=atomicAdd(bank[q+2+group],0);
            if(start==end || atomicCompSwap(bank[q+2+group],start,min(start+count,end))==start)break;
        }
    }
    uint i=subgroupBroadcastFirst(start)+subgroupBallotExclusiveBitCount(freeLanes);
    return i<end?bank[q]+bank[q+10+group*n+i]*TX_WORDS:0;
}
void retire(){
    uint q=queueBase(),n=bank[q+1],i=(R(JOB)-bank[q])/TX_WORDS;
    uint degree=q+10+5*n,head=degree+n,edges=head+n;
    for(uint e=bank[head+i];e!=0;e=bank[edges+2*e-1]){
        uint next=bank[edges+2*e-2];
        if(atomicAdd(bank[degree+next],~0u)==1){
            uint group=bank[q+10+4*n+next];
            uint slot=atomicAdd(bank[q+6+group],1);
            bank[q+10+group*n+slot]=next;
        }
    }
    R(JOB)=0;
}
#endif
