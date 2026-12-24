# trjitt in an existing host: what it gains, which preset, how to put it in

`trjitt` replaces the compiler for on-chain programs inside a validator or simulator. Programs, consensus rules, account formats and the host's system calls stay as they are. It is one shared library with a C interface; the [adapters](../adapters/) fit it into Agave and Jito, and Firedancer needs a hook. The target machine needs no Lean.

What is proved about the code it generates, and what is only tested, is in the [README](../README.md#proofs-and-their-limits). In short: `quick` and `full` have theorems about whole programs on x86-64 and ARM64; `lazy`, `compact`, `tiered`, the C runtime and the adapters are tested.

## 1. What to expect

The gain depends on how much of the host's time is spent in programs. Look at what each clock includes. The rows are from 20 December 2026, the last one from 23 December (`d3955df`); the compiler has changed since:

| Host and work | Stock | With `trjitt` | Gain | Clock |
| :--- | ---: | ---: | ---: | :--- |
| Firedancer `c1c84d9`, slot `482,653,434`, warm, one core | `100.00 ms` | `38.36 ms` (`quick`) | `2.61×` | VM only |
| the same | `155.85 ms` | `93.79 ms` | `1.66×` | whole block |
| the same | `226.25 ms` | `164.34 ms` | `1.38×` | the `sol_compat` call around it, with restoring the bank |
| Agave `4.3.2` (LiteSVM `0.18.3`), the same slot, warm, one core | `124.66 ms` | `67.91 ms` (`full`), `69.50 ms` (`quick`), `82.09 ms` (`lazy`) | `1.84×`, `1.79×`, `1.52×` | executing the block |
| Firedancer, blocks of 48 M compute units without conflicts | `14,558` / `69,279` TPS | `48,950` / `177,493` TPS (`quick`) | `3.36×` / `2.56×` | 1 / 8 workers |
| Agave, the same blocks | `15,872` / `79,148` TPS | `32,675` / `153,937` TPS (`full`) | `2.06×` / `1.94×` | 1 / 8 workers |
| Agave `4.5.1`, 128 blocks of the [block race](running-block-race.md) | `7,456 ms` | `4,751 ms` (`quick`), `4,547 ms` with the [host patch](#a-agave-and-jito) | `1.57×`, `1.65×` | transactions, one core |
| Upgrade of `jupiter_v6.so` and its first transaction, LiteSVM | `9.99 ms` | `6.50 ms` (`lazy`) | `1.54×` | deploy, verify, compile, run |

Sources: [whole blocks](mainnet-full-validator-bench.md), [block production, 27 slots and deployment](validator-prod-bench.md), [VM only](mainnet-block-bench.md).

Where it does not help, or loses:

- **Cold catch-up.** Over 16 slots with an empty cache the stock engines were faster than every preset, because compiling costs more than it saves. Compile ahead, or use `lazy` or `tiered`.
- **Light transactions.** On a stream of token payments the best gain with eight workers was 6% in Agave and 4% in Firedancer, and some presets lost.
- **Conflicts.** Slot `482,653,434` did not get faster with eight workers instead of one, with any compiler, because its transactions wait for each other. [Split execution and dynamic trace synthesis](symbolic-pool-fission.md) and [emberdancer](https://github.com/emberian/emberdancer) are about that.
- **Small GPU batches.** Below about 2,000 variations of a call eight CPU threads are faster than the GPU. At 16,384 Whirlpool swaps the GPU was `1.89×` as fast ([report](rdna2-elf-megakernel.md)); the newer [quote library](gpu-quote-library.md) is faster than that runner.

## 2. Which preset

| You run | Use | Why |
| :--- | :--- | :--- |
| Simulation or quotes for a known set of programs | `quick`, compiled ahead | Fast code, quicker to compile than `full`, no background work to disturb latency |
| Live replay, where programs arrive during a slot | `tiered` or `lazy` | Nothing waits for a whole program. With `lazy` no slot of 27 took 400 ms on one core (first slot, 105 new programs: `348.7 ms`) |
| Replay of recorded blocks, measured warm | `quick` or `full` | About level on mixed mainnet blocks |
| Little memory | `lazy`, then `compact` | `8.30–9.36 MB` and `92.99 MB` for 106 programs, where Agave's compiler makes `235.81 MB` |
| Tests of a program or a host against the specification | `SBPF_JIT_BACKEND=trjitt-sem` | Runs the Lean interpreter behind your host |

On ARM64 there are `full` and `quick`; `lazy` and `compact` compile with `full`, `tiered` starts with `quick`. `trjitt_host_active_preset` says what a program really got. For comparisons at equal CPU, set `TRJITT_THREADS` and `TRJITT_BG_THREADS`, and count the time of the background threads.

## 3. Why the code is faster

Agave's compiler translates one instruction at a time and checks address and budget at each. `trjitt` retires `3.16×` fewer instructions on the calls of slot `482,653,434` (`282.8 M` against `894.3 M`):

1. **Compute units once per block.** If the block may not be affordable, or something in it fails, it is replayed one instruction at a time, so the remaining units are exact.
2. **Address checks once per group of accesses.** The range is checked at the start, and the translated pointer is kept, in registers and on x86-64 in vector registers. Accesses to the current stack frame need no check.
3. **Native calls and returns**, which the processor predicts, and fused idioms: comparison of public keys, division by constants, 128-bit arithmetic.
4. **System calls for memory without the host**, if you allow it.

[docs/compiler-performance.md](compiler-performance.md) has the details.

## 4. Putting it in

### A. Agave and Jito

Cargo ignores a patch whose version does not match, so take the adapter for your release:

| Release | Its `solana-sbpf` | Adapter |
| :--- | :--- | :--- |
| Agave `v4.3.2` / Jito-Solana `v4.3.2-jito` / `LiteSVM 0.18.3` | `solana-sbpf = 0.23.0` | [`adapters/agave-4.3-sbpf-0.23/`](../adapters/agave-4.3-sbpf-0.23/) |
| Agave `v4.5.0`–`v4.5.1` / Jito-Solana `v4.5.0-jito`–`v4.5.1-jito` | `solana-sbpf = 0.27.0` | [`adapters/agave-4.5-sbpf-0.27/`](../adapters/agave-4.5-sbpf-0.27/) |
| Post-`0.28.0` standalone `solana-sbpf` development | `solana-sbpf = 0.28.0` | `emberian/sbpf` (`trjitt-backend` branch, 13-field upstream `Config` parity) |
| Others (`4.4.1` has `0.24.0`, `4.0.0` has `0.14.4`, `3.1.9` has `0.13.1`, `2.1.21` has `solana_rbpf 0.8.5`) | | Make one with [`adapters/stage_adapters.py`](../adapters/stage_adapters.py) |

1. Package the library on a build host and copy `trjitt-runtime/` to the target:
   ```bash
   ./scripts/package_runtime.sh ./trjitt-runtime
   ```
2. Patch your workspace:
   ```toml
   [patch.crates-io]
   solana-sbpf = { path = "/path/to/trjitt/adapters/agave-4.3-sbpf-0.23" } # or agave-4.5-sbpf-0.27
   ```
3. Run:
   ```bash
   export TRJITT_RUNTIME_DIR=/opt/trjitt-runtime
   export SBPF_JIT_BACKEND=trjitt      # agave (default), trjitt, trjitt-sem, interpreter
   export TRJITT_OPT_PRESET=quick
   export TRJITT_THREADS=4
   ```
4. Patch the host, too. After every VM run, inner calls included, Agave clears the whole stack (256 KiB in `4.5.x`, 512 KiB in `4.3.2`) and the whole heap, although most programs write a few KiB. The adapter knows how far a program got, and with this patch Agave asks:
   ```bash
   # in an Agave checkout: v4.5.x, or agave-4.3-program-runtime.patch for v4.3.x
   git apply --directory=program-runtime /path/to/trjitt/adapters/agave-4.5-program-runtime.patch
   ```
   It was worth 5% of transaction time in the [block race](running-block-race.md#the-host-patch), and took a stream of 4,096 router swaps from 551 to 365 ms ([table](algebraic-fast-lane.md#benchmark)).
5. Let it learn which blocks run. This is off unless you name a directory:
   ```bash
   export TRJITT_PROFILE_DIR=/var/lib/trjitt/profiles   # writable by the host only
   export TRJITT_PROFILE_RUNS=128                       # once: the first 128 runs of each program are interpreted and recorded
   ```
   Start again without `TRJITT_PROFILE_RUNS`, and programs are compiled with the blocks that ran next to each other. In Agave, with an order taken from another engine's profile, this and the change to calls that came with it took 245 ms off some 2,500 ms inside programs; with an order the adapter learned itself it has not been timed. [What a profile can and cannot do](block-order.md).

If the library is missing or does not fit, the adapter logs it once, and programs run on Agave's own compiler. So check that it is in use: `solana_sbpf::trjitt_jit::trjitt_runtime_status()` names the library that was loaded, and `runtime_stats()` counts runs and fallbacks. `./adapters/verify_adapters.sh` tests both adapters.

### B. Firedancer

For replaying blocks through `sol_compat`, hooking `fd_vm_exec_notrace` is enough ([`scripts/solcap-block-bench/fd_vm_trjitt_hook.c`](../scripts/solcap-block-bench/fd_vm_trjitt_hook.c)). A validator is more work: its tiles run in a sandbox that forbids opening files, starting threads and making memory executable, so the library has to be loaded before, and compiled in a tile of its own. [emberdancer](https://github.com/emberian/emberdancer) does that.

```c
#include "trjitt_host.h"
#include <string.h>

/* 0. Once, after loading the library: is this header the library's? The ABI version does not tell. */
if (trjitt_host_ctx_size() != sizeof(TrjittNativeCtx)) return -1;

/* 1. Once per program: */
TrjittHostConfig cfg = {
    .text_vaddr       = FD_VM_MEM_MAP_PROGRAM_REGION_START + vm->text_off,
    .max_call_depth   = 64,
    .stack_frame_size = 4096,
    .flags            = TRJITT_HOST_FLAG_QUICK,
};
TrjittHostProgram *prog = NULL;
int64_t rc = trjitt_host_compile_with_registries(
    (const uint8_t *)vm->text, vm->text_sz, vm->entry_pc, (uint32_t)vm->sbpf_version,
    &cfg, syscall_keys, n_syscalls, calldest_pairs, n_calldests, &prog);
if (rc != 0 || prog == NULL) return fd_vm_interp_exec(vm);

/* 2. Per run: registers, units, views of stack, heap and read-only data, the sorted table of
 *    accounts as TrjittExtRegion[], and the callback for system calls and store faults. */
TrjittNativeCtx ctx;                      /* 2,328 bytes */
memset(&ctx, 0, sizeof ctx);
/* ... */
trjitt_host_guess_regions(&ctx);          /* optional, after the table is set: faster lookups */
rc = trjitt_host_exec(prog, &ctx);
if (rc < 0) return fd_vm_interp_exec(vm); /* did not run: -11 not compiled yet, -10 a host address too high */

/* 3. When the program leaves the cache: */
trjitt_host_free(prog);
```

The contract of the context and of account regions is in [EXTERNAL_COLLABORATORS.md](../EXTERNAL_COLLABORATORS.md#the-context-and-its-size).

### C. C, Rust or Python, whole ELF files

```c
#include "lean_svm_jit.h"
#include <string.h>

if (lean_svm_jit_abi_version() != 0x000100000000000FULL) {
    return -1;
}
LeanSvmCompiledProgram *prog = NULL;
int64_t rc = lean_svm_jit_compile_program_with_mode(
    elf_bytes, elf_len, LEAN_SVM_MODE_QUICK, &prog);
if (rc != 0 || prog == NULL) {
    return rc;
}

LeanSvmJitContext jit_ctx;
memset(&jit_ctx, 0, sizeof(jit_ctx));
/* ... populate stack/heap/input pointers, regs[1], regs[10], and cu_remaining ... */
int64_t exit_status = lean_svm_jit_exec_program(prog, &jit_ctx);

/* Always release the compiled handle on retirement: */
lean_svm_jit_free_program(prog);
```

## 5. Trying it beside a live service

For a provider that answers `simulateTransaction`, run it in the shadow first:

1. Take the adapter for your exact release, `TRJITT_OPT_PRESET=quick`, `TRJITT_REGION_MEM=0` (so that your own handlers for memory calls stay in use) and a fixed `TRJITT_THREADS`. Stock Agave keeps answering.
2. Send a sample of real requests to both, on the same frozen state, and compare the whole answers: `err`, `logs`, `returnData`, `innerInstructions`, `unitsConsumed`, `fee`, `loadedAccountsDataSize`, the accounts after the run, `replacementBlockhash`. There should be no difference at all. Include accounts that grow from zero bytes, shrink and grow again.
3. With `TRJITT_STATS=1`, watch `runtime_stats()`: nearly all runs should be native, and code size and memory should level off. Compare latencies at equal total CPU, compiler threads included.
4. If you stream committed blocks, replay some into a consumer that delivers nothing, and compare order, status and account writes.

## 6. What is slow after that

With programs `2.6×` faster, the rest of the validator is most of the time. In the Firedancer block above, some 55 ms remain outside the VM: setting up accounts, translating them for inner calls, checks after each instruction, and commit. After that come waiting for locked accounts, hashing of changed accounts, and signatures. [emberdancer's README](https://github.com/emberian/emberdancer) takes these one by one.
