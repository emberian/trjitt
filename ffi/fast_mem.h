/*
 * Native leaves for the JIT register ABI, linked once per host. These are
 * not C functions. A miss returns carry clear without changing guest state,
 * memory, CU or the hash. A hit sets carry, charges 10 (max(10,n/250)),
 * returns guest r0=0 and publishes syscall_id. External mappings never
 * enter here. No speculative wide access past either end of a slice.
 *
 * What a 16-byte step leaves is done in one or two accesses, never a byte
 * at a time: a slice of 16 bytes or more ends with one more 16-byte access
 * over its last 16 bytes, a shorter one takes its first and its last 8, 4
 * or 2 bytes, which may overlap. Each of them lies inside the slice. Copy
 * and fill may write a byte twice, with the same value (the slices of a
 * copy are disjoint). A comparison meets its overlap only after the bytes
 * before it were equal, so the first difference it finds is the first.
 */
#if (defined(__x86_64__) || defined(__aarch64__)) && !defined(_WIN32)
#define TRJITT_MEM_LEAF 1
extern void trjitt_mem_leaf(void) __asm__("trjitt_mem_leaf");

#if defined(__x86_64__)
/* On entry rdx=ctx, eax=hash. [rsp+72] is the root frame pointer
 * (48 + two return addresses + saved call PC). Save two guest registers
 * before using rbx and r10. Table base rax, index rdx, end r10. */
#define X_MAP(reg, low, output, table, length) \
    "mov " reg ",%rdx\nshr $32,%rdx\ncmp $4,%edx\nja 8f\n" \
    "shl $4,%edx\nmov " low ",%r10d\nadd " length ",%r10\n" \
    "cmp " table "+8(%rax,%rdx),%r10\nja 8f\n" \
    "mov " reg "," output "\nadd " table "(%rax,%rdx)," output "\n"
#define X_DISJOINT(a, b) \
    "mov " a ",%rdx\nsub " b ",%rdx\ncmp %r8,%rdx\njb 8f\n" \
    "neg %rdx\ncmp %r8,%rdx\njb 8f\n"
#define X_COPY32 \
    "cmp $32,%rdx\njb 2f\n" \
    "1: vmovdqu (%rcx),%ymm0\nvmovdqu %ymm0,(%rbx)\n" \
    "add $32,%rcx\nadd $32,%rbx\nsub $32,%rdx\ncmp $32,%rdx\njae 1b\n" \
    "vzeroupper\n2:\n"
#define X_LEAF(name, copy32) \
    ".text\n.p2align 4\n" name ":\nendbr64\n" \
    "cmp $10,%r15\njl 9f\ncmp $128,%r8\nja 9f\n" \
    "push %rax\npush %rdx\npush %rbx\npush %r10\nmov %eax,%ecx\n" \
    "mov 104(%rsp),%rax\n" \
    "cmp $0x5fdcde31,%ecx\nje 4f\n" \
    "cmp $0x3770fb22,%ecx\nje 1f\ncmp $0x717cc4a3,%ecx\njne 8f\n" \
    "1: test %r8,%r8\njz 7f\n" \
    X_MAP("%rdi","%edi","%rbx","136","%r8") \
    "cmp $0x3770fb22,%ecx\nje 3f\n" \
    X_DISJOINT("%rdi","%rsi") \
    X_MAP("%rsi","%esi","%rcx","56","%r8") \
    X_DISJOINT("%rbx","%rcx") \
    "mov %r8,%rdx\n" copy32 \
    "cmp $16,%rdx\njb 2f\n" \
    "1: movdqu (%rcx),%xmm0\nmovdqu %xmm0,(%rbx)\n" \
    "add $16,%rcx\nadd $16,%rbx\nsub $16,%rdx\ncmp $16,%rdx\njae 1b\n" \
    "2: test %rdx,%rdx\njz 7f\ncmp $16,%r8\njb 1f\n" \
    "movdqu -16(%rcx,%rdx),%xmm0\nmovdqu %xmm0,-16(%rbx,%rdx)\njmp 7f\n" \
    "1: cmp $8,%edx\njb 1f\n" \
    "mov (%rcx),%rax\nmov -8(%rcx,%rdx),%r10\nmov %rax,(%rbx)\nmov %r10,-8(%rbx,%rdx)\njmp 7f\n" \
    "1: cmp $4,%edx\njb 1f\n" \
    "mov (%rcx),%eax\nmov -4(%rcx,%rdx),%r10d\nmov %eax,(%rbx)\nmov %r10d,-4(%rbx,%rdx)\njmp 7f\n" \
    "1: movzbl (%rcx),%eax\nmov %al,(%rbx)\ncmp $2,%edx\njb 7f\n" \
    "movzwl -2(%rcx,%rdx),%eax\nmov %ax,-2(%rbx,%rdx)\njmp 7f\n" \
    "3: movzbl %sil,%eax\nimul $0x01010101,%eax,%eax\n" \
    "movd %eax,%xmm0\npshufd $0,%xmm0,%xmm0\nmov %r8,%rdx\ncmp $16,%rdx\njb 2f\n" \
    "1: movdqu %xmm0,(%rbx)\nadd $16,%rbx\nsub $16,%rdx\ncmp $16,%rdx\njae 1b\n" \
    "2: test %rdx,%rdx\njz 7f\ncmp $16,%r8\njb 1f\n" \
    "movdqu %xmm0,-16(%rbx,%rdx)\njmp 7f\n" \
    "1: cmp $8,%edx\njb 1f\n" \
    "movq %xmm0,(%rbx)\nmovq %xmm0,-8(%rbx,%rdx)\njmp 7f\n" \
    "1: cmp $4,%edx\njb 1f\n" \
    "mov %eax,(%rbx)\nmov %eax,-4(%rbx,%rdx)\njmp 7f\n" \
    "1: mov %al,(%rbx)\ncmp $2,%edx\njb 7f\n" \
    "mov %ax,-2(%rbx,%rdx)\njmp 7f\n" \
    "4: test %r8,%r8\njz 1f\n" \
    X_MAP("%rdi","%edi","%rbx","56","%r8") \
    X_MAP("%rsi","%esi","%rcx","56","%r8") \
    "1:\n" \
    X_MAP("%r9","%r9d","%r10","136","$4") \
    "test $3,%r10b\njnz 8f\nmov %r8,%rdx\ncmp $16,%rdx\njb 5f\n" \
    "1: movdqu (%rbx),%xmm0\nmovdqu (%rcx),%xmm1\npcmpeqb %xmm1,%xmm0\n" \
    "pmovmskb %xmm0,%eax\nxor $65535,%eax\njnz 2f\n" \
    "add $16,%rbx\nadd $16,%rcx\nsub $16,%rdx\ncmp $16,%rdx\njae 1b\n" \
    "5: xor %eax,%eax\ntest %rdx,%rdx\njz 6f\ncmp $16,%r8\njb 1f\n" \
    "lea -16(%rbx,%rdx),%rbx\nlea -16(%rcx,%rdx),%rcx\n" \
    "movdqu (%rbx),%xmm0\nmovdqu (%rcx),%xmm1\npcmpeqb %xmm1,%xmm0\n" \
    "pmovmskb %xmm0,%eax\nxor $65535,%eax\njnz 2f\njmp 6f\n" \
    "1: cmp $8,%edx\njb 1f\n" \
    "mov (%rbx),%rax\nxor (%rcx),%rax\njnz 0f\n" \
    "lea -8(%rbx,%rdx),%rbx\nlea -8(%rcx,%rdx),%rcx\n" \
    "mov (%rbx),%rax\nxor (%rcx),%rax\njnz 0f\njmp 6f\n" \
    "1: cmp $4,%edx\njb 1f\n" \
    "mov (%rbx),%eax\nxor (%rcx),%eax\njnz 0f\n" \
    "lea -4(%rbx,%rdx),%rbx\nlea -4(%rcx,%rdx),%rcx\n" \
    "mov (%rbx),%eax\nxor (%rcx),%eax\njnz 0f\njmp 6f\n" \
    "1: movzbl (%rbx),%eax\ncmp (%rcx),%al\njne 3f\n" \
    "inc %rbx\ninc %rcx\ndec %rdx\njnz 1b\nxor %eax,%eax\njmp 6f\n" \
    "0: bsf %rax,%rax\nshr $3,%eax\nadd %rax,%rbx\nadd %rax,%rcx\nmovzbl (%rbx),%eax\njmp 3f\n" \
    "2: bsf %eax,%eax\nadd %rax,%rbx\nadd %rax,%rcx\nmovzbl (%rbx),%eax\n" \
    "3: movzbl (%rcx),%edx\nsub %edx,%eax\n" \
    "6: mov %eax,(%r10)\n" \
    "7: pop %r10\npop %rbx\npop %rdx\npop %rax\nmov %eax,100(%rdx)\n" \
    "xor %ebx,%ebx\nsub $10,%r15\nstc\nret\n" \
    "8: pop %r10\npop %rbx\npop %rdx\npop %rax\n" \
    "9: clc\nret\n"
__asm__(X_LEAF("trjitt_mem_leaf", ""));
extern void trjitt_mem_avx2(void) __asm__("trjitt_mem_avx2");
__asm__(X_LEAF("trjitt_mem_avx2", X_COPY32));
#undef X_LEAF
#undef X_COPY32
#undef X_DISJOINT
#undef X_MAP
#else
/* x0=ctx, x13=hash, x29=table, x14..17 scratch. A destination is
 * assigned only after all checks. For memcmp save x1 across the output
 * probe so its previous value also survives a miss. */
#define A_MAP(reg, output, table, length) \
    "lsr x16," reg ",#32\ncmp x16,#4\nb.hi 8f\n" \
    "add x16,x29,x16,lsl #4\nldr x17,[x16,#" table "+8]\n" \
    "subs x17,x17," length "\nb.lo 8f\nand x1," reg ",#0xffffffff\ncmp x17,x1\nb.lo 8f\n" \
    "ldr x16,[x16,#" table "]\nadd " output ",x16," reg "\n"
#define A_DISJOINT(a,b) \
    "sub x16," a "," b "\ncmp x16,x4\nb.lo 8f\n" \
    "neg x16,x16\ncmp x16,x4\nb.lo 8f\n"
__asm__(
    ".text\n.p2align 4\ntrjitt_mem_leaf:\n"
    "hint #34\n" /* BTI c */
    "cmp x12,#10\nb.lt 9f\ncmp x4,#128\nb.hi 9f\n"
    "str x1,[sp,#-16]!\n"
    "mov w14,#0xde31\nmovk w14,#0x5fdc,lsl #16\ncmp w13,w14\nb.eq 4f\n"
    "mov w15,#0xfb22\nmovk w15,#0x3770,lsl #16\ncmp w13,w15\nb.eq 1f\n"
    "mov w14,#0xc4a3\nmovk w14,#0x717c,lsl #16\ncmp w13,w14\nb.ne 8f\n"
    "1: cbz x4,7f\n"
    A_MAP("x2","x14","80","x4")
    "cmp w13,w15\nb.eq 3f\n"
    A_DISJOINT("x2","x3")
    A_MAP("x3","x15","0","x4")
    A_DISJOINT("x14","x15")
    "mov x16,x4\ncmp x16,#32\nb.lo 2f\n"
    "1: ldp q0,q1,[x15],#32\nstp q0,q1,[x14],#32\n"
    "sub x16,x16,#32\ncmp x16,#32\nb.hs 1b\n"
    "2: tbz x16,#4,2f\nldr q0,[x15],#16\nstr q0,[x14],#16\nsub x16,x16,#16\n"
    "2: cbz x16,7f\ncmp x4,#16\nb.lo 1f\n"
    "add x15,x15,x16\nadd x14,x14,x16\nldur q0,[x15,#-16]\nstur q0,[x14,#-16]\nb 7f\n"
    "1: tbz x16,#3,1f\n"
    "ldr x17,[x15]\nadd x15,x15,x16\nldur x1,[x15,#-8]\n"
    "str x17,[x14]\nadd x14,x14,x16\nstur x1,[x14,#-8]\nb 7f\n"
    "1: tbz x16,#2,1f\n"
    "ldr w17,[x15]\nadd x15,x15,x16\nldur w1,[x15,#-4]\n"
    "str w17,[x14]\nadd x14,x14,x16\nstur w1,[x14,#-4]\nb 7f\n"
    "1: ldrb w17,[x15]\nstrb w17,[x14]\ntbz x16,#1,7f\n"
    "add x15,x15,x16\nadd x14,x14,x16\nldurh w17,[x15,#-2]\nsturh w17,[x14,#-2]\nb 7f\n"
    "3: dup v0.16b,w3\nmov x16,x4\ncmp x16,#16\nb.lo 2f\n"
    "1: str q0,[x14],#16\nsub x16,x16,#16\ncmp x16,#16\nb.hs 1b\n"
    "2: cbz x16,7f\ncmp x4,#16\nb.lo 1f\n"
    "add x14,x14,x16\nstur q0,[x14,#-16]\nb 7f\n"
    "1: tbz x16,#3,1f\n"
    "str d0,[x14]\nadd x14,x14,x16\nstur d0,[x14,#-8]\nb 7f\n"
    "1: tbz x16,#2,1f\n"
    "str s0,[x14]\nadd x14,x14,x16\nstur s0,[x14,#-4]\nb 7f\n"
    "1: strb w3,[x14]\ntbz x16,#1,7f\n"
    "add x14,x14,x16\nstur h0,[x14,#-2]\nb 7f\n"
    "4: cbz x4,1f\n"
    A_MAP("x2","x14","0","x4")
    A_MAP("x3","x15","0","x4")
    "1:\n"
    A_MAP("x5","x1","80","#4")
    "tst x1,#3\nb.ne 8f\nmov x16,x4\ncmp x16,#16\nb.lo 5f\n"
    "1: ldr q0,[x14]\nldr q1,[x15]\neor v0.16b,v0.16b,v1.16b\n"
    "umaxv b0,v0.16b\numov w17,v0.b[0]\ncbnz w17,0f\n"
    "add x14,x14,#16\nadd x15,x15,#16\nsub x16,x16,#16\ncmp x16,#16\nb.hs 1b\n"
    "5: mov w17,wzr\ncbz x16,6f\ncmp x4,#16\nb.lo 1f\n"
    "add x14,x14,x16\nadd x15,x15,x16\nsub x14,x14,#16\nsub x15,x15,#16\n"
    /* 16 bytes at x14 and x15, as two words; 10 has the first word that differs */
    "0: ldr x17,[x14]\nldr x0,[x15]\neor x17,x17,x0\ncbnz x17,10f\n"
    "ldr x17,[x14,#8]!\nldr x0,[x15,#8]!\neor x17,x17,x0\ncbnz x17,10f\nb 2f\n"
    "1: tbz x16,#3,1f\n"
    "ldr x17,[x14]\nldr x0,[x15]\neor x17,x17,x0\ncbnz x17,10f\n"
    "add x14,x14,x16\nadd x15,x15,x16\n"
    "ldr x17,[x14,#-8]!\nldr x0,[x15,#-8]!\neor x17,x17,x0\ncbnz x17,10f\nb 2f\n"
    "1: tbz x16,#2,1f\n"
    "ldr w17,[x14]\nldr w0,[x15]\neor x17,x17,x0\ncbnz x17,10f\n"
    "add x14,x14,x16\nadd x15,x15,x16\n"
    "ldr w17,[x14,#-4]!\nldr w0,[x15,#-4]!\neor x17,x17,x0\ncbnz x17,10f\nb 2f\n"
    "1: ldrb w17,[x14],#1\nldrb w0,[x15],#1\nsubs w17,w17,w0\nb.ne 2f\n"
    "subs x16,x16,#1\nb.ne 1b\nb 2f\n"
    "10: rbit x17,x17\nclz x17,x17\nlsr x17,x17,#3\n"
    "ldrb w0,[x15,x17]\nldrb w17,[x14,x17]\nsub w17,w17,w0\n"
    "2: ldr x0,[sp,#16]\n"
    "6: str w17,[x1]\n"
    "7: add sp,sp,#16\nstr w13,[x0,#100]\nsub x12,x12,#10\n"
    "mov x1,xzr\nmov x13,xzr\ncmp xzr,xzr\nret\n"
    "8: ldr x1,[sp],#16\n"
    "9: cmn xzr,xzr\nret\n");
#undef A_DISJOINT
#undef A_MAP
#endif
#endif
