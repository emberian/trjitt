# Release-Pinned `solana-sbpf` `[patch.crates-io]` Adapters for Agave & Jito

Cargo's `[patch.crates-io]` resolution requires an override crate's `[package] version` and public Rust API surface (`Config`, `Executable`, `JitProgram`, `BuiltinProgram`, `MemoryMapping`) to match the exact `solana-sbpf` version pinned by the host workspace's `Cargo.lock`.

This directory contains maintained, turnkey `[patch.crates-io]` drop-in crates generated deterministically by [`stage_adapters.py`](stage_adapters.py):

| Adapter Directory | Package & Version | Upstream Host Releases | Verification Harness |
| :--- | :--- | :--- | :--- |
| [`agave-4.3-sbpf-0.23/`](agave-4.3-sbpf-0.23/) | `solana-sbpf = "0.23.0"` | Agave `v4.3.2`, Jito-Solana `v4.3.2-jito`, `litesvm = "0.18.3"` | [`verify-agave-4.3/`](verify-agave-4.3/) |
| [`agave-4.5-sbpf-0.27/`](agave-4.5-sbpf-0.27/) | `solana-sbpf = "0.27.0"` | Agave `v4.5.0`, `v4.5.1`, Jito-Solana `v4.5.0-jito`, `v4.5.1-jito` | [`verify-agave-4.5/`](verify-agave-4.5/) |

> **Other Upstream Releases:** Agave/Jito `v4.4.1` pins `solana-sbpf = 0.24.0`; `v4.0.0` pins `0.14.4`; `v3.1.9` pins `0.13.1`; `v2.1.21` pins `solana_rbpf = 0.8.5`. Do not patch a `0.28.0` crate into those workspaces (Cargo will silently ignore a mismatched major/minor patch version).

---

## 1. Two-Line Workspace Integration (Zero Call-Site or Feature Edits)

1. Unpack (or build via `scripts/package_runtime.sh`) the self-contained `trjitt-runtime/` bundle on the target Linux x86-64 host — **no Lean, `elan`, or `lake` installation is required on the validator or RPC node**.
2. Add the matching `[patch.crates-io]` entry to the root `Cargo.toml` of your Agave or Jito-Solana workspace:

```toml
# For Agave v4.3.2 / Jito-Solana v4.3.2-jito:
[patch.crates-io]
solana-sbpf = { path = "/path/to/trjitt/adapters/agave-4.3-sbpf-0.23" }

# For Agave v4.5.0–v4.5.1 / Jito-Solana v4.5.0-jito–v4.5.1-jito:
[patch.crates-io]
solana-sbpf = { path = "/path/to/trjitt/adapters/agave-4.5-sbpf-0.27" }
```

Because `trjitt` hooks directly into the standard `jit` feature that `solana-program-runtime` already enables, **`cargo build --release --locked` works with zero changes to `program-runtime/Cargo.toml` or `Cargo.lock`**.

---

## 2. Runtime Controls & Safe Rollout Defaults

When `SBPF_JIT_BACKEND` is unset (or set to `agave`), the patched crate executes 100% stock `solana-sbpf` JIT. Enable `trjitt` explicitly via environment variables:

```bash
export TRJITT_RUNTIME_DIR="/opt/trjitt-runtime"   # or set TRJITT_LIB="/opt/trjitt-runtime/lib/libleansvm_jit.so"
export SBPF_JIT_BACKEND=trjitt                    # `agave` (default) | `trjitt` | `trjitt-sem` | `interpreter`
export TRJITT_OPT_PRESET=quick                    # `quick` | `full` | `lazy` | `compact` | `tiered`
# Optional: bound compiler / background promotion threads on shared RPC hosts:
export TRJITT_THREADS=4
export TRJITT_BG_THREADS=1
# Optional: `TRJITT_REGION_MEM=0` sends every memory syscall to the host, `TRJITT_TRACK_MEMORY=0`
# reports all of stack and heap as written (both default 1, see below);
# `TRJITT_STATS=1` counts invocations in `runtime_stats()` (default 0).
# Optional: `TRJITT_PROFILE_DIR=DIR` lays programs out by the block profiles in DIR, and
# `TRJITT_PROFILE_RUNS=n` makes them from the first n runs of each program, interpreted (see docs/block-order.md).
```

### Memory syscalls on direct-mapped accounts

`sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` are answered inside `libleansvm_jit` (`trjitt_host_enable_region_mem`) when each slice lies in one region the program may use and the budget covers the charge. Everything else reaches the host's own builtin with the context untouched: overlapping `sol_memcpy_`, slices that cross regions, faults, pending copy-on-write, a misaligned `sol_memcmp_` result, exhausted compute. So errors, logs and the remaining units of a failed call are always Agave's own.

On x86-64 the compiled program answers most of these calls itself, without leaving its own code: those at the base charge (up to 2,749 bytes) whose slices each lie in one region. It does so only when the host allows it for that run (`TRJITT_HOST_ANSWER_MEM` in `include/trjitt_host.h`), and this crate allows it on the evidence described next. That the answer is the built-in handler's is proved (`X64OpSimCall.front_run`); that Agave's builtins behave as that handler does is assumed, as for every syscall.

The library is only put in front after the host has shown its price. This crate sees builtins as names and function pointers, and a host may price them as it likes (LiteSVM's `ComputeBudget` can), so a program's first memory call goes to the host. If it charged `max(10, len / 250)`, short calls are answered by the library from then on, and long ones once a call of 2,760 bytes or more has confirmed the price by length. Any other charge keeps that program on the host's builtins. Compiled programs remember this, so a host that changes its prices while keeping compiled programs must set `TRJITT_REGION_MEM=0`, and so must one that counts, traces or replaces these four builtins without changing their price. Register tracing and `trjitt-sem` turn it off by themselves. While a program has no account regions, short calls are answered without leaving native code, on the same evidence.

### Clearing only what a program wrote

Agave lends every VM run a zeroed stack and heap and clears them again: 256 KiB of stack and the whole heap in `4.5.x`, 512 KiB in `4.3.2`. Most programs write a few kilobytes. A host that calls `EbpfVm::track_touched_memory()` before a run can ask `EbpfVm::touched_memory()` afterwards and clear only the leading bytes it names. [`agave-4.5-program-runtime.patch`](agave-4.5-program-runtime.patch) and [`agave-4.3-program-runtime.patch`](agave-4.3-program-runtime.patch) do that in `solana-program-runtime`. They are optional, and the adapters work without them:

```bash
git apply --directory=program-runtime /path/to/trjitt/adapters/agave-4.5-program-runtime.patch   # in an Agave v4.5.1 checkout
```

Three bounds together cover every write. Checked native stores stay below a limit that only the host raises, builtins get their addresses from `MemoryMapping::map`, which keeps the highest one, and `trjitt_host_exec_tracked` reports how deep the calls went for the stores to a program's own frames, which are not checked. When one of them is missing, all of the buffer is reported: on the interpreter, on Agave's JIT, with `lazy`, `compact` or `tiered`, and off Linux x86-64. A debug build of the patched crate asserts that the rest is zero. `TRJITT_TRACK_MEMORY=0` turns it off.

### Production Hardening Guarantees
- **Zero Panics on Missing or Incompatible Library:** If `libleansvm_jit` is missing, unreadable, or fails `lean_svm_jit_abi_version()` / `TrjittNativeCtx` (`0x918` B) negotiation, the error is logged once and recorded in `solana_sbpf::trjitt_jit::trjitt_runtime_status()`, and `Executable::jit_compile()` falls back cleanly to stock Agave JIT without terminating any RPC or replay thread. With `SBPF_JIT_BACKEND=trjitt` it is also printed to standard error, because not every host has a logger.
- **Out of Memory in the Middle of a Run:** `lazy`, `compact` and `tiered` make code while a program runs. When there is no memory for it, the process ends with a message. The program has stored to accounts and called builtins by then, so running it again in another engine would give a wrong result. `quick` and `full` have all their code before the first run.
- **Direct-Mapping Empty-Account (`0`-Byte) `realloc` & CoW Support:** Initially `0`-byte writable and shared pending-CoW accounts register `TRJITT_EXT_REGION_GROWABLE` / `TRJITT_EXT_REGION_COW` descriptors, invoke the host `AccessViolationHandler` on `AccountInfo::realloc` growth up to `MAX_PERMITTED_DATA_INCREASE` (`10 KiB`), and fault cleanly with `AccessViolation` past reservation bounds.
- **Honest Host Admission Gates:** Legacy `SBPFv0` configurations with `enable_stack_frame_gaps = true` (`!direct_mapping`), non-4-GiB `aligned_region_size`, and debugger / register-tracing VMs cleanly route to stock JIT or the traced interpreter.
- **Dynamic Memory & Observability Telemetry:** `Executable::mem_size()` reports page-rounded live native code bytes across `Lazy` page emission and `Tiered` promotions; `solana_sbpf::trjitt_jit::runtime_stats()` exposes atomic `trjitt_compiles`, `compile_errors`, `interp_fallbacks`, `stock_jit_fallbacks`, `promotions`, `region_mem_programs`, `active_handles`, and `active_code_bytes`. `trjitt_invocations` and `agave_invocations` stay 0 unless `TRJITT_STATS=1` (`counts_invocations` tells which), because counting costs a locked instruction on every VM call.

---

## 3. Automated Locked Verification

Run [`verify_adapters.sh`](verify_adapters.sh) to execute locked builds and full RPC `logs`, `return_data`, compute-unit, `0`-byte `realloc`, and missing-library fallback tests across both `0.23.0` and `0.27.0`, to compare memory syscalls with the host's own over overlaps, region edges, copy-on-write, exact budgets and foreign prices, and to run random programs over buffers that are cleared only as far as the VM says. The `0.27.0` harness also checks what the adapter does around a run (`verify-agave-4.5/src/adapter.rs`): a mapping of more than 64 regions gets its table from the thread's own store, also for a program that a builtin of another one starts; compiled programs leave `runtime_stats()` in any order; and the last recorded runs of a block profile, ending together, write its file once:

```bash
./adapters/verify_adapters.sh
```
