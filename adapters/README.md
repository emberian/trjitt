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
```

### Production Hardening Guarantees
- **Zero Panics on Missing or Incompatible Library:** If `libleansvm_jit` is missing, unreadable, or fails `lean_svm_jit_abi_version()` / `TrjittNativeCtx` (`0x118` B) negotiation, the error is logged once and recorded in `solana_sbpf::trjitt_jit::trjitt_runtime_status()`, and `Executable::jit_compile()` falls back cleanly to stock Agave JIT without terminating any RPC or replay thread.
- **Direct-Mapping Empty-Account (`0`-Byte) `realloc` & CoW Support:** Initially `0`-byte writable and shared pending-CoW accounts register `TRJITT_EXT_REGION_GROWABLE` / `TRJITT_EXT_REGION_COW` descriptors, invoke the host `AccessViolationHandler` on `AccountInfo::realloc` growth up to `MAX_PERMITTED_DATA_INCREASE` (`10 KiB`), and fault cleanly with `AccessViolation` past reservation bounds.
- **Honest Host Admission Gates:** Legacy `SBPFv0` configurations with `enable_stack_frame_gaps = true` (`!direct_mapping`), non-4-GiB `aligned_region_size`, and debugger / register-tracing VMs cleanly route to stock JIT or the traced interpreter.
- **Dynamic Memory & Observability Telemetry:** `Executable::mem_size()` reports page-rounded live native code bytes across `Lazy` page emission and `Tiered` promotions; `solana_sbpf::trjitt_jit::runtime_stats()` exposes atomic `trjitt_compiles`, `compile_errors`, `trjitt_invocations`, `agave_invocations`, `interp_fallbacks`, `stock_jit_fallbacks`, `promotions`, `active_handles`, and `active_code_bytes`.

---

## 3. Automated Locked Verification

Run [`verify_adapters.sh`](verify_adapters.sh) to execute locked builds and full RPC `logs`, `return_data`, compute-unit, `0`-byte `realloc`, and missing-library fallback tests across both `0.23.0` and `0.27.0`:

```bash
./adapters/verify_adapters.sh
```
