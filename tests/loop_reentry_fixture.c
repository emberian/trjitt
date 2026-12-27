// SPDX-License-Identifier: Apache-2.0
// Replay Section C using the fixture assembler and evolving reference pools.
#define main original_main
#include "complected_defi_slot.c"
#undef main
int main(void) {
    DlmmHandoverProg p;
    build_dlmm_handover_prog(&p,600);
    FILE *f=fopen("router.bin","wb");
    assert(f && fwrite(p.a.insns,8,p.a.n,f)==p.a.n); fclose(f);
    uint8_t pool[N_DLMM_POOLS][DLMM_BYTES]={0};
    for (unsigned j=0;j<N_DLMM_POOLS;j++) {
        wr64(pool[j],2000000000ULL+j*130000000ULL); wr64(pool[j]+8,4500000000ULL+j*210000000ULL);
        wr64(pool[j]+24,20+(j&3)*5); wr64(pool[j]+32,12000000+j*500000);
        wr64(pool[j]+40,55000+j*100); wr64(pool[j]+48,77000+j*200);
    }
    unsigned count[4]={0},base[4]={0},full[4]={0};
    f=fopen("router.input","wb");
    for (unsigned i=0;i<192;i++) {
        unsigned b=i%20<7 ? i%3+1:0;
        uint8_t *a=pool[(i*3+(i>>3))&(N_DLMM_POOLS-1)];
        wr64(a+16,40000+i*331); wr64(a+56,b); assert(f && fwrite(a,1,DLMM_BYTES,f)==DLMM_BYTES);
        TrjittNativeCtx c={0}; c.regs[1]=0x400000000; c.regs[10]=0x200001000; c.cu=200000;
        c.input_ptr=c.input_wptr=a; c.input_len=c.input_wlen=DLMM_BYTES;
        TrjittNativeCtx h=c; uint8_t d[DLMM_BYTES]; memcpy(d,a,DLMM_BYTES);
        assert(eval_dlmm_trace_prefix(&p,&h,d)==(b?2:1));
        ref_sbpf_exec(p.a.insns,p.a.n,&c,NULL,NULL); assert(c.exit_code==TRJITT_HOST_EXIT_OK);
        count[b]++; base[b]+=200000-h.cu; full[b]+=200000-c.cu;
    }
    fclose(f);
    printf("complected_defi_slot DLMM pc_cut %u\n",p.pc_cut);
    for (int j=0;j<4;j++) printf("branch %d calls %u specialized %u total %u\n",j,count[j],base[j],full[j]);
    return 0;
}
