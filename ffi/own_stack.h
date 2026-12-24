/*
 * Run native code on a stack the library owns, and bound how far up the guest stack the run can
 * have written.
 *
 * v0 and v3 code stores to its own frames through r10 without a bounds check, so a host that wants
 * to clear only what a program used has to know how deep its calls went. Emitted code does not
 * count that, but every guest call leaves a return address on the native stack. The run gets a
 * stack whose top OWN_STACK_WINDOW bytes are zero; afterwards the lowest word that is not zero
 * tells how much of it was used. It is looked for from the top down, as far as the first
 * OWN_STACK_GAP bytes that are zero, so a run that made no calls costs a few loads.
 *
 * `trjitt_on_host_stack` stands in `syscall_trampoline` meanwhile and goes back to the caller's
 * stack for every callback, so that only emitted code and its stubs write the owned one.
 *
 * What the bound rests on (`Trjitt/Backend/X64Emit.lean`, `X64ColdStepper.lean`):
 *   - entry pushes six registers and reserves `entryFrameBytes`, under one return address: 272 bytes;
 *   - a call takes 112 bytes (`emitX64RsbCallSeq`) or 96 (`emitX64RsbCallPcTableSeq`), and the last
 *     word of either is a return address, which is not zero;
 *   - code that ran later at a smaller depth can have pushed registers that were zero over the
 *     return address of a deeper call, but then its own return address stands right above them.
 *     OWN_STACK_SAVES is more than any stub pushes under one;
 *   - so the zeros between two words that are not stay well below OWN_STACK_GAP. One zero word where
 *     a return address could be shows nothing: the call may have been made and written over.
 * `tests/own_stack.c` compares the bound with the depth that programs really reached.
 */
#if defined(__x86_64__) && defined(__linux__)
#include <sys/mman.h>

enum {
    OWN_STACK_SIZE   = 1 << 16, /* and its alignment: the callback finds the control words by it */
    OWN_STACK_WINDOW = 8192,
    OWN_STACK_ENTRY  = 272,
    OWN_STACK_CALL   = 96,
    OWN_STACK_CALL_MAX = 112,
    OWN_STACK_SAVES  = 192,
    OWN_STACK_CHUNK  = 256,
    OWN_STACK_GAP    = 2 * OWN_STACK_CHUNK,
    OWN_STACK_NEST   = 32, /* runs inside callbacks of runs, each on a stack of its own */
};

typedef struct {
    void *host_sp;
    trjitt_host_syscall_cb_t callback;
    TrjittNativeCtx *ctx;
    uint64_t pad[5];
} OwnStackControl; /* the last 64 bytes of an owned stack */
_Static_assert(sizeof(OwnStackControl) == 64, "own-stack control words");

typedef struct {
    uint32_t depth;
    uint8_t *stack[OWN_STACK_NEST];
} OwnStacks;

static __thread OwnStacks *g_own_stacks;
static pthread_key_t  g_own_stacks_key;
static pthread_once_t g_own_stacks_once = PTHREAD_ONCE_INIT;
static int            g_own_stacks_ok;

/* fn(ctx) with the stack pointer at `control`, which receives the caller's. */
extern void trjitt_call_on_stack(trjitt_fn_t fn, TrjittNativeCtx *ctx, OwnStackControl *control)
    __asm__("trjitt_call_on_stack");
extern int64_t trjitt_on_host_stack(TrjittNativeCtx *ctx) __asm__("trjitt_on_host_stack");
__asm__(
    ".text\n.p2align 4\n.type trjitt_call_on_stack,@function\ntrjitt_call_on_stack:\n"
    ".cfi_startproc\nendbr64\n"
    "push %rbp\n.cfi_adjust_cfa_offset 8\n.cfi_offset %rbp,-16\n"
    "mov %rsp,%rbp\n.cfi_def_cfa_register %rbp\n"
    "mov %rsp,(%rdx)\nmov %rdx,%rsp\nmov %rdi,%rax\nmov %rsi,%rdi\ncall *%rax\n"
    "mov %rbp,%rsp\npop %rbp\n.cfi_def_cfa %rsp,8\nret\n.cfi_endproc\n"
    ".size trjitt_call_on_stack,.-trjitt_call_on_stack\n"
    ".p2align 4\n.type trjitt_on_host_stack,@function\ntrjitt_on_host_stack:\n"
    ".cfi_startproc\nendbr64\n"
    "push %rbp\n.cfi_adjust_cfa_offset 8\n.cfi_offset %rbp,-16\n"
    "mov %rsp,%rbp\n.cfi_def_cfa_register %rbp\n"
    "mov %rsp,%rax\nor $0xffff,%rax\nmov -63(%rax),%rsp\ncall *-55(%rax)\n"
    "mov %rbp,%rsp\npop %rbp\n.cfi_def_cfa %rsp,8\nret\n.cfi_endproc\n"
    ".size trjitt_on_host_stack,.-trjitt_on_host_stack\n");

static void own_stacks_free(void *arg) {
    OwnStacks *t = arg;
    for (uint32_t i = 0; i < OWN_STACK_NEST; i++)
        if (t->stack[i]) (void)munmap(t->stack[i], OWN_STACK_SIZE);
    free(t);
    g_own_stacks = NULL;
}
static void own_stacks_key_init(void) {
    g_own_stacks_ok = pthread_key_create(&g_own_stacks_key, own_stacks_free) == 0;
}

/* An aligned stack below 2^47 whose lowest page faults, or NULL. */
static uint8_t *own_stack_map(void) {
    uint8_t *p = mmap(NULL, 2 * OWN_STACK_SIZE, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return NULL;
    uint8_t *s = (uint8_t *)(((uintptr_t)p + OWN_STACK_SIZE - 1) & ~(uintptr_t)(OWN_STACK_SIZE - 1));
    if (s != p) (void)munmap(p, (size_t)(s - p));
    (void)munmap(s + OWN_STACK_SIZE, (size_t)(p + OWN_STACK_SIZE - s));
    if (mprotect(s, 4096, PROT_NONE) != 0) {
        (void)munmap(s, OWN_STACK_SIZE);
        return NULL;
    }
    return s;
}

static __attribute__((noinline, cold)) uint8_t *own_stack_new(void) {
    if (!g_own_stacks) {
        (void)pthread_once(&g_own_stacks_once, own_stacks_key_init);
        if (!g_own_stacks_ok) return NULL;
        OwnStacks *t = calloc(1, sizeof *t);
        if (!t) return NULL;
        if (pthread_setspecific(g_own_stacks_key, t) != 0) { free(t); return NULL; }
        g_own_stacks = t;
    }
    return g_own_stacks->stack[g_own_stacks->depth] = own_stack_map();
}

static inline OwnStackControl *own_stack_control(uint8_t *stack) {
    return (OwnStackControl *)(void *)(stack + OWN_STACK_SIZE) - 1;
}

/* Where the callback of `ctx` is kept: behind the switch while this thread runs `ctx` tracked. */
static trjitt_host_syscall_cb_t *trjitt_callback_slot(TrjittNativeCtx *ctx) {
    if (ctx->syscall_trampoline == trjitt_on_host_stack && g_own_stacks) {
        for (uint32_t i = g_own_stacks->depth; i-- > 0;) {
            OwnStackControl *control = own_stack_control(g_own_stacks->stack[i]);
            if (control->ctx == ctx) return &control->callback;
        }
    }
    return &ctx->syscall_trampoline;
}

/* Bytes used below `top`, whose window becomes zero again. UINT64_MAX when they may reach past it. */
static inline uint64_t own_stack_used(uint8_t *top) {
    typedef uint64_t pair __attribute__((vector_size(16), may_alias));
    uint64_t used = 0;
    for (uint64_t at = OWN_STACK_CHUNK; at <= OWN_STACK_WINDOW && at - used <= OWN_STACK_GAP;
         at += OWN_STACK_CHUNK) {
        const pair *w = (const pair *)(const void *)(top - at);
        pair any = w[0];
        for (int i = 1; i < OWN_STACK_CHUNK / 16; i++) any |= w[i];
        if (any[0] | any[1]) used = at;
    }
    if (!used) return 0;
    const uint64_t *low = (const uint64_t *)(const void *)(top - used);
    while (!*low) low++;
    uint64_t line = (uint64_t)(top - (const uint8_t *)low + 63) & ~63ULL;
    memset(top - used, 0, used);
    return used == OWN_STACK_WINDOW ? UINT64_MAX : line;
}

static int own_stack_fits(const TrjittHostProgram *prog, const TrjittNativeCtx *ctx) {
    const CabiCodeObj *obj = prog->obj;
    return !prog->is_semantics && obj && trjitt_host_fn_ptr(prog) && ctx->syscall_trampoline && obj->max_calls &&
        obj->max_calls <= OWN_STACK_SIZE / 2 / OWN_STACK_CALL_MAX && cabi_stack_covers(obj, ctx);
}

/* Run the image. 0: nothing ran. */
static int cabi_exec_own_stack(const TrjittHostProgram *prog, TrjittNativeCtx *ctx, uint64_t *stack_end) {
    if (!own_stack_fits(prog, ctx)) return 0;
    const CabiCodeObj *obj = prog->obj;
    trjitt_fn_t fn = trjitt_host_fn_ptr(prog);
    OwnStacks *t = g_own_stacks;
    if (t && t->depth >= OWN_STACK_NEST) return 0;
    uint8_t *stack = t ? t->stack[t->depth] : NULL;
    if (__builtin_expect(!stack, 0)) {
        if (!(stack = own_stack_new())) return 0;
        t = g_own_stacks;
    }
    OwnStackControl *control = own_stack_control(stack);
    uint64_t top = ctx->regs[10] - LEAN_SVM_MM_STACK_START;
    control->callback = ctx->syscall_trampoline;
    control->ctx = ctx;
    ctx->syscall_trampoline = trjitt_on_host_stack;
    t->depth++;
    trjitt_call_on_stack(fn, ctx, control);
    t->depth--;
    ctx->syscall_trampoline = control->callback;

    uint64_t used = own_stack_used((uint8_t *)control);
    if (!obj->frame_size) {
        *stack_end = 0;
    } else {
        uint64_t span = obj->frame_span;
        if (used != UINT64_MAX) {
            uint64_t calls = (used + OWN_STACK_SAVES - OWN_STACK_ENTRY) / OWN_STACK_CALL;
            if (calls * obj->frame_step < span) span = calls * obj->frame_step;
        }
        *stack_end = top + span;
    }
    return 1;
}

TRJITT_CABI_API int trjitt_host_exec_tracked(const TrjittHostProgram *prog, TrjittNativeCtx *ctx,
                                             uint64_t *stack_end) {
    if (!prog || !ctx || !stack_end) return 0;
    if (__builtin_expect(prog->live != NULL, 0)) {
        if (!own_stack_fits(prog, ctx)) return 0;
        /* a failure leaves an exit code that no program has */
        if (live_exec(prog, prog->live, ctx, stack_end) < 0) ctx->exit_code = UINT32_MAX;
        return 1;
    }
    return cabi_exec_own_stack(prog, ctx, stack_end);
}
#else
static trjitt_host_syscall_cb_t *trjitt_callback_slot(TrjittNativeCtx *ctx) { return &ctx->syscall_trampoline; }
static int cabi_exec_own_stack(const TrjittHostProgram *prog, TrjittNativeCtx *ctx, uint64_t *stack_end) {
    (void)prog; (void)ctx; (void)stack_end;
    return 0;
}
TRJITT_CABI_API int trjitt_host_exec_tracked(const TrjittHostProgram *prog, TrjittNativeCtx *ctx,
                                             uint64_t *stack_end) {
    (void)prog; (void)ctx; (void)stack_end;
    return 0;
}
#endif
