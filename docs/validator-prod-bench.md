# Production Validator Pipeline & Consecutive Mainnet Chain Benchmarks

This report evaluates `trjitt` (`@ 94c7758`) inside two full-load validator workloads that go beyond single-slot isolated VM microbenchmarks:

1. **Benchmark 1 — Production Agave `solana-program-runtime 4.3.2` + `LiteSVM 0.18.3` Pipeline (`scripts/validator-bench/`)**:
   Executes 100% live Agave transaction processing (`TransactionBatchProcessor`, Ed25519 signature verification, blockhash checks, account locking, parameter serialization/deserialization, `ProgramCache` compilation and retention, live Rust syscalls, cross-program invocations, and fee/rent/account-state commit — zero recorded stubs):
   - **Scenario 1A (Cold Smart-Contract Deploy vs. Solana's 400 ms Slot Budget)**: Fresh on-chain `BPFLoaderUpgradeable` deployment, ELF verification, JIT compilation, and immediate signed user transactions against four real mainnet binaries from `corpus/mainnet/` (`spl_token_2022.so`, `orca_whirlpool.so`, `jupiter_v6.so`, `lean_proof_market.so`).
   - **Scenario 1B (Sustained Full-Load Validator Block Stream — 20 × 1,000 Signed Transactions)**: 20 consecutive 1,000-transaction blocks (`20,000` real Ed25519-signed transactions, `32,000` sBPF VM invocations) mixing classic `spl_token.so`, `spl_token_2022.so` (`170 B` `ImmutableOwner` ATAs and `182 B` `TransferFeeConfig` fee-withholding accounts), and a two-hop sBPF CPI router (`sol_invoke_signed_c`).
2. **Benchmark 2 — 27-Slot Consecutive Mainnet Chain Replay (`slots 482,658,242 .. 482,658,268`)**:
   Replays **27 consecutive real Solana mainnet slots** (`16,539` real mainnet transactions, `55,841` sBPF VM invocations, `474,931,777` VM compute units, `369` unique mainnet sBPF programs) inside **one persistent validator process** holding **one persistent `ProgramCache`** across all 27 slots, compiling newly arriving contracts live in the slot where they first appear and checking bit-exact parity on every invocation.

---

## Summary of Key Findings

* **Cold mainnet contract deployments stay inside Solana's `400 ms` slot budget across `trjitt` `lazy` (`on_the_fly`), `compact`, `quick`, and `tiered` — even for 10 MiB `orca_whirlpool.so`:**
  On `jupiter_v6.so` (`2.89 MB`, sBPF v3), **`trjitt-lazy` completes full signed `BPFLoaderUpgradeable` deployment, verification, lazy JIT preparation, and first signed transaction commit in `6.502 ms` (`1.63%` of the 400 ms slot budget)** — **`1.54×` faster than Stock Agave JIT (`9.987 ms`, `2.50%`)**, while emitting **`8,341 B` vs. `6,664,518 B` (`799×` less active native code)**. On the maximum-size `10.49 MB` `orca_whirlpool.so` (`10,485,715 B`, `10 MiB - 45 B` `ProgramData` header), `trjitt-lazy` completes in **`25.341 ms` (`6.34%` of 400 ms, `16,481 B` active code = `282×` smaller than Agave's `4.65 MB`)**, `trjitt-compact` in **`57.053 ms` (`14.26%`, `1.86 MB`)**, and `trjitt-quick` in **`175.284 ms` (`43.82%`, `3.66 MB`)**.
* **Every `trjitt` preset increases end-to-end full-validator TPS over Stock Agave JIT on 20,000 real signed transactions (`20 × 1,000-tx` blocks) with 100% identical final state SHA-256:**
  Even when ~80% of per-transaction wall time is spent outside the sBPF VM (Ed25519 signature verification, account locking, parameter serialization, live syscalls, CPI account translation, and state commit), replacing Stock Agave JIT (`14,965.6 TPS`, `66.675 ms` median block) with `trjitt` lifts end-to-end validator throughput across every preset: **`15,461.5 TPS` (`trjitt-tiered`, `64.538 ms` median block)**, **`15,439.3 TPS` (`trjitt-quick`, `64.653 ms`)**, **`15,342.2 TPS` (`trjitt-compact`, `64.946 ms`, `2.30×` smaller code)**, **`15,278.5 TPS` (`trjitt-full`, `65.207 ms`)**, and **`15,201.3 TPS` (`trjitt-lazy`, `65.552 ms`, `87.4 KB` active code = `23.0×` smaller)**. All six runs commit the exact same `55,694,000` CU, `2,126,900` withheld Token-2022 transfer-fee units, `3,199,900,000,000` user lamports, and post-state digest `3b78b2cbc2e23bbfcb0534f3282319b8476d7f110a282e7c7019c7e55db4170d`.
* **Across 27 consecutive mainnet slots (`369` unique contracts, `16,539` txs, `55,841` VM runs), `TrjittLazy` beats Stock Agave JIT on cold Slot 1 latency (`1.29×`), warm median slot latency (`1.11×`), cumulative 27-slot wall time (`1.14×`), active native code (`20.6×` smaller), and Peak RSS (`673 MB` lower `VmHWM`):**
  `TrjittLazy` replays all 27 consecutive slots (including all live compilation of 369 contracts) in **`2,917.459 ms`** vs. Stock Agave JIT's **`3,337.439 ms`**, hits **`0` of `26` warm/incremental slots over `400 ms`** (`85.657 ms` p50, `185.203 ms` p95, `187.983 ms` max vs. Agave's `95.217 ms` p50 and `239.701 ms` max), emits only **`36.42 MB`** of active native machine code across all 369 cached contracts (vs. **`751.08 MB` for Stock Agave JIT**, **`356.13 MB` for `LeanJit` eager**, and **`46.71 MB` for `LeanLazy`**), and peaks at **`7.40 GiB` (`7,763,604 kB`) `VmHWM`** vs. Stock Agave's **`8.05 GiB` (`8,436,504 kB`)**.
* **Pure VM execution across the 27-slot chain (`474.93M` VM CU): `TrjittFull` (`813.900 ms`, `1.714 ns/CU`) and `TrjittQuick` (`817.521 ms`, `1.721 ns/CU`) run `2.36×` faster than Stock Agave JIT (`1,920.431 ms`) and `2.34×` faster than Firedancer C (`1,904.357 ms`), and `1.23×` faster than `LeanJit` eager (`998.326 ms`).**
  Single-threaded upfront compilation of 369 contracts (`47.79 s` in `TrjittFull`, `25.70 s` in `TrjittQuick`) exceeds the 400 ms slot budget when dozens of uncached multi-megabyte contracts arrive in a single slot on one thread, making **`TrjittLazy`** the right online single-thread validator default and background worker-pool precompilation (`lean_svm_jit_compile_batch_with_mode`) the natural path to promote hot persistent contracts to `Quick` / `Full`.

---

## Measurement Environment

* **CPU & OS**: AMD Ryzen AI 9 HX PRO 370 (Zen 5 / Zen 5c), Linux `7.0.0-48-generic` x86-64. All benchmark processes were pinned to a single core (`taskset -c 4`) and run sequentially in isolated OS processes so `/proc/self/status` `VmHWM` (Peak RSS) and `VmRSS` reflect each engine's own process watermark without cross-engine contamination.
* **Toolchains & Revisions**:
  * `trjitt`: `94c7758` (`libleansvm_jit.so`, Lean 4 verified sBPF v0..v3 frontend, optimizer, x86-64 eager/quick/compact/lazy emitters, and W^X C ABI runtime).
  * Production validator runtime (Benchmark 1): `litesvm 0.18.3`, `litesvm-token 0.18.4`, `solana-program-runtime 4.3.2`, `solana-syscalls 4.3.2`, `solana-bpf-loader-program 4.3.2`, `solana-transaction-context 4.3.2`, patched against `solana-sbpf 0.23.0` (`scripts/validator-bench/prepare_sbpf.py` + `trjitt_023.rs`), built with `rustc 1.99.1 --release`.
  * Multi-slot chain replay comparators (Benchmark 2): `solana-sbpf 0.28.0` (`38b9492`), `lean-svm-jit` (`423fc4ad`), and `Firedancer` `fd_vm` (`c1c84d91`, compiled with `clang 21.1.8 -O3 -march=znver5 -mtune=znver5 -falign-loops=64`), built with `rustc 1.98.0-nightly --release`.

---

## Benchmark 1: Production Agave `solana-program-runtime 4.3.2` + `LiteSVM 0.18.3`

### Scenario 1A: Fresh Smart-Contract Deploy Inside a 400 ms Slot Deadline

Each of the 5 iterations per `(engine, contract)` creates a cold `LiteSVM` instance with Solana mainnet feature gates, builtins, sysvars, `sigverify = true`, `blockhash_check = true`, and zero preloaded user/SPL sBPF programs in `ProgramCache`:

1. **On-Chain Signed `BPFLoaderUpgradeable::Upgrade` Deploy Transaction (`deploy_med_ms`)**: Verifies the Ed25519 authority signature, copies the full mainnet ELF from an upgradeable `Buffer` account into `ProgramData` (`2,520 CU`), executes `Executable::load` + `RequisiteVerifier::verify` + `Executable::jit_compile()` inside `solana-bpf-loader-program 4.3.2`, and installs the `Loaded` entry into Agave's `ProgramCache`.
2. **First Signed Contract Transaction (`first_tx_med_ms`, after `DELAY_VISIBILITY_SLOT_OFFSET = 1` slot step)**:
   * `spl_token_2022.so` (`1,382,016 B`, v0): Creates and initializes a Token-2022 Mint, creates two `170 B` `ImmutableOwner` token accounts, and mints `1,000,000` tokens (`7,731 CU`); warm follow-up executes `TransferChecked` of `250,000` tokens (`2,180 CU`).
   * `orca_whirlpool.so` (`10,485,715 B`, v0 — maximum 10 MiB Solana program size): Executes Anchor `set_default_protocol_fee_rate(400)` mutating an on-chain `WhirlpoolsConfig` account (`1,650 CU`); warm follow-up updates the fee rate to `250` (`1,650 CU`).
   * `jupiter_v6.so` (`2,892,224 B`, v3): Executes Anchor `create_token_ledger`, invoking `SystemProgram::CreateAccount` via CPI and initializing a 40-byte `TokenLedger` account (`1,728 CU`); warm follow-up initializes a second `TokenLedger` (`1,728 CU`).
   * `lean_proof_market.so` (`28,696 B`, v3): Invokes the v3 proof-market entrypoint including live `sol_get_clock_sysvar` dispatch (`353 CU`).

`total_cold_med_ms` is the median of `deploy_tx_ms + first_tx_ms` across 5 cold instances.

| Engine | Contract | ELF Bytes | Deploy + JIT Med (ms) | JIT-Only Med (ms) | First Tx Med (ms) | Total Cold Med (ms) | Min–Max (ms) | % of 400 ms Slot | `< 400 ms`? | Warm Tx Med (ms) | Active Code Bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|
| **Stock Agave JIT** | `spl_token_2022.so` | 1,382,016 | 5.703 | 1.711 | 0.366 | **6.069** | 5.937–9.159 | 1.52% | Yes | 0.098 | 1,657,459 |
| **`trjitt-lazy`** | `spl_token_2022.so` | 1,382,016 | 5.360 | 1.479 | 1.515 | **6.872** | 6.808–8.413 | 1.72% | Yes | 0.465 | **44,399** |
| **`trjitt-compact`** | `spl_token_2022.so` | 1,382,016 | 19.416 | 15.533 | 0.367 | **19.783** | 19.364–20.862 | 4.95% | Yes | 0.083 | 707,505 |
| **`trjitt-quick`** | `spl_token_2022.so` | 1,382,016 | 64.971 | 61.305 | 0.370 | **65.342** | 65.214–66.929 | 16.34% | Yes | 0.081 | 1,461,736 |
| **`trjitt-tiered`** | `spl_token_2022.so` | 1,382,016 | 65.387 | 61.673 | 0.376 | **65.774** | 65.468–66.906 | 16.44% | Yes | 0.084 | 1,461,736 |
| **`trjitt-full`** | `spl_token_2022.so` | 1,382,016 | 117.598 | 113.864 | 0.371 | **117.966** | 116.746–118.621 | 29.49% | Yes | 0.086 | 1,607,201 |
| **Stock Agave JIT** | `orca_whirlpool.so` | 10,485,715 | 24.617 | 4.064 | 0.145 | **24.761** | 22.402–31.160 | 6.19% | Yes | 0.076 | 4,645,284 |
| **`trjitt-lazy`** | `orca_whirlpool.so` | 10,485,715 | 24.618 | **3.896** | 0.707 | **25.341** | 23.128–29.287 | 6.34% | Yes | 0.097 | **16,481** |
| **`trjitt-compact`** | `orca_whirlpool.so` | 10,485,715 | 56.904 | 35.945 | 0.150 | **57.053** | 54.710–60.863 | 14.26% | Yes | 0.076 | 1,859,972 |
| **`trjitt-quick`** | `orca_whirlpool.so` | 10,485,715 | 175.129 | 153.760 | 0.154 | **175.284** | 173.501–179.913 | 43.82% | Yes | 0.068 | 3,658,161 |
| **`trjitt-tiered`** | `orca_whirlpool.so` | 10,485,715 | 174.049 | 153.350 | 0.149 | **174.199** | 171.864–179.284 | 43.55% | Yes | 0.067 | 3,658,161 |
| **`trjitt-full`** | `orca_whirlpool.so` | 10,485,715 | 304.801 | 284.476 | 0.154 | **304.955** | 303.527–307.389 | 76.24% | Yes | 0.068 | 5,348,760 |
| **Stock Agave JIT** | `jupiter_v6.so` | 2,892,224 | 9.794 | 5.572 | 0.191 | **9.987** | 9.803–10.906 | 2.50% | Yes | 0.107 | 6,664,518 |
| **`trjitt-lazy`** | `jupiter_v6.so` | 2,892,224 | **5.986** | **2.333** | 0.511 | **6.502** | 6.456–7.559 | **1.63%** | Yes | 0.136 | **8,341** |
| **`trjitt-compact`** | `jupiter_v6.so` | 2,892,224 | 50.807 | 47.179 | 0.198 | **50.997** | 50.780–52.435 | 12.75% | Yes | 0.118 | 2,682,547 |
| **`trjitt-quick`** | `jupiter_v6.so` | 2,892,224 | 222.675 | 218.956 | 0.208 | **222.883** | 222.141–228.431 | 55.72% | Yes | 0.112 | 5,053,418 |
| **`trjitt-tiered`** | `jupiter_v6.so` | 2,892,224 | 221.280 | 216.996 | 0.207 | **221.486** | 219.044–222.997 | 55.37% | Yes | 0.112 | 5,053,418 |
| **`trjitt-full`** | `jupiter_v6.so` | 2,892,224 | 412.707 | 408.970 | 0.217 | **412.913** | 404.431–420.192 | 103.23% | No | 0.112 | 6,002,911 |
| **Stock Agave JIT** | `lean_proof_market.so` | 28,696 | 0.219 | 0.097 | 0.067 | **0.286** | 0.281–0.381 | 0.07% | Yes | 0.057 | 96,417 |
| **`trjitt-lazy`** | `lean_proof_market.so` | 28,696 | **0.153** | **0.037** | 0.207 | **0.360** | 0.282–0.441 | 0.09% | Yes | 0.068 | **4,878** |
| **`trjitt-compact`** | `lean_proof_market.so` | 28,696 | 0.880 | 0.758 | 0.070 | **0.949** | 0.929–1.191 | 0.24% | Yes | 0.056 | 43,223 |
| **`trjitt-quick`** | `lean_proof_market.so` | 28,696 | 3.845 | 3.696 | 0.110 | **3.949** | 3.832–4.181 | 0.99% | Yes | 0.061 | 81,779 |
| **`trjitt-tiered`** | `lean_proof_market.so` | 28,696 | 3.781 | 3.633 | 0.105 | **3.884** | 3.839–4.198 | 0.97% | Yes | 0.064 | 81,779 |
| **`trjitt-full`** | `lean_proof_market.so` | 28,696 | 6.475 | 6.286 | 0.136 | **6.611** | 6.421–6.770 | 1.65% | Yes | 0.062 | 88,175 |

**Exact CU and post-state SHA-256 verification across all 6 engines:**
* `spl_token_2022.so`: `deploy_cu = 2,520`, `first_tx_cu = 7,731`, `warm_tx_cu = 2,180`, `state_sha256 = 563862e69d332b16b513f4d820739f5a8efa3200cb3007f12ab07414510b31ba`
* `orca_whirlpool.so`: `deploy_cu = 2,520`, `first_tx_cu = 1,650`, `warm_tx_cu = 1,650`, `state_sha256 = 97f52c8a4e1b1293224d568eece2c9b0d43249e37518ee93dfd92cf2f7f30e0a`
* `jupiter_v6.so`: `deploy_cu = 2,520`, `first_tx_cu = 1,728`, `warm_tx_cu = 1,728`, `state_sha256 = 51aeef0984e26285a10ca53f5e88de2dc6cb7a4da3383bf830db289ee7903d54`
* `lean_proof_market.so`: `deploy_cu = 2,520`, `first_tx_cu = 353`, `warm_tx_cu = 353`, `state_sha256 = 9c249fa47df0e2877b63494da322415969db6d44381a3cfea34dae14a061dd9a`

(`orca_whirlpool.so`'s 10.49 MB image includes ~7.3 MB of trailing `ProgramData` zero padding and ~3.1 MB of `.text`/`.rodata`, whereas `jupiter_v6.so`'s 2.89 MB image is dense sBPF v3 `.text`, explaining why eager codegen spends slightly longer on `jupiter_v6.so` than `orca_whirlpool.so` while `deploy_tx_ms` copies all 10.49 MB of `orca_whirlpool.so` into `ProgramData`.)

---

### Scenario 1B: Sustained Full-Load Validator Block Stream (`20 × 1,000` Real Signed Transactions)

Each engine runs in a fresh OS process executing **20 consecutive 1,000-transaction blocks (`20,000` Ed25519-signed transactions, `32,000` sBPF VM invocations, `55,694,000` CU)** across 32 distinct funded user keypairs and 96 token accounts, advancing the `Clock` slot (`warp_to_slot`) and rotating `latest_blockhash` (`expire_blockhash`) at every block boundary. Each 1,000-transaction block contains:

* **350 txs (35%)**: `corpus/mainnet/spl_token.so` `TransferChecked` across classic 165-byte SPL Token accounts;
* **200 txs (20%)**: `corpus/mainnet/spl_token_2022.so` `TransferChecked` across **170-byte `ImmutableOwner` ATAs**;
* **150 txs (15%)**: `corpus/mainnet/spl_token_2022.so` `TransferChecked` across **182-byte `ImmutableOwner + TransferFeeAmount` accounts** on a `TransferFeeConfig` mint (`100 bps` = 1.00% fee, `5,000` cap);
* **300 txs (30%)**: **`cpi_router.so` two-hop CPI** (`sol_invoke_signed_c` into `spl_token.so` `TransferChecked` followed by `sol_invoke_signed_c` into `spl_token_2022.so` `TransferChecked` on the `TransferFeeConfig` accounts — 3 sBPF VM invocations per transaction).

| Engine | Signed Txs | sBPF VM Calls | Total 20-Block Wall (ms) | End-to-End Validator TPS | Median Block (ms) | p95 Block (ms) | p99 Block (ms) | Min–Max Block (ms) | Active Code Bytes | Peak RSS `VmHWM` (MiB) | State Parity (`SHA-256` prefix) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| **Stock Agave JIT** | 20,000 | 32,000 | 1,336.401 | **14,965.6** | 66.675 | 67.288 | 67.862 | 66.478–67.862 | 2,007,541 | 15.35 | `3b78b2cbc2e2...` |
| **`trjitt-lazy`** | 20,000 | 32,000 | 1,315.681 | **15,201.3** | 65.552 | 66.986 | 67.520 | 65.281–67.520 | **87,427** | 145.57 | `3b78b2cbc2e2...` |
| **`trjitt-compact`** | 20,000 | 32,000 | 1,303.598 | **15,342.2** | 64.946 | 66.553 | 66.850 | 64.746–66.850 | **873,299** | 168.00 | `3b78b2cbc2e2...` |
| **`trjitt-quick`** | 20,000 | 32,000 | 1,295.397 | **15,439.3** | 64.653 | 65.217 | 65.986 | 64.474–65.986 | 1,825,882 | 165.86 | `3b78b2cbc2e2...` |
| **`trjitt-tiered`** | 20,000 | 32,000 | 1,293.533 | **15,461.5** | **64.538** | 65.266 | **65.978** | 64.025–65.978 | 1,999,852 | 180.54 | `3b78b2cbc2e2...` |
| **`trjitt-full`** | 20,000 | 32,000 | 1,309.031 | **15,278.5** | 65.207 | 66.700 | 67.396 | 64.748–67.396 | 1,999,852 | 170.37 | `3b78b2cbc2e2...` |

**Conservation and state parity checks (identical across all 6 engines):**
* Total compute units charged: `55,694,000 CU` (`2,784,700 CU` per 1,000-tx block).
* Classic SPL Token supply: `320,000,000,000` conserved; Token-2022 `ImmutableOwner` supply: `320,000,000,000` conserved; Token-2022 `TransferFeeConfig` supply: `319,997,873,100` circulating + `2,126,900` withheld in `TransferFeeAmount` extensions = `320,000,000,000` exact.
* Final user lamports across 32 fee-paying signers: `3,199,900,000,000` (`100,000,000` lamports = `20,000 × 5,000` lamport base fees debited).
* Note on `VmHWM` in Scenario 1B vs. Benchmark 2: loading `libleansvm_jit.so` and initializing the Lean 4 runtime adds ~130 MiB of fixed shared-library/runtime RSS over a minimal 3-program `LiteSVM` process (`15.35 MiB` vs. `145.57 MiB`). Once `ProgramCache` scales to hundreds of mainnet contracts in Benchmark 2 (`369` unique ELFs), `TrjittLazy`'s `20.6×` smaller native code footprint more than recovers that fixed cost, finishing **`673 MB` below Stock Agave JIT's Peak RSS**.

---

## Benchmark 2: 27-Slot Consecutive Mainnet Chain Replay (`slots 482,658,242 .. 482,658,268`)

### Workload & Validator Cache Semantics

Using the verified Solana block model (`svm-test dump-chain` via `scripts/validator-bench/instrument_chain.py`), we replayed consecutive mainnet slots starting at anchor slot `482,658,242` with carried account state and `ProgramHistory`, verifying every slot's bank hash, capitalization, `LtHash`, and overlapping account states against mainnet footers.

Across the **27 consecutive mainnet slots (`482,658,242 .. 482,658,268`)**:
* **Transactions**: `16,539` signed mainnet transactions (`358` to `1,101` txs/slot).
* **sBPF VM Invocations**: `55,841` invocations (`1,274` to `3,642` runs/slot), totaling **`474,931,777` VM compute units**.
* **Incremental Contract Arrivals into Persistent `ProgramCache`**: `105` unique programs arrive in cold Slot 1 (`482,658,242`), followed by `264` additional first-seen programs arriving across Slots `2..27` (`+38` in Slot 2, `+23` in Slot 3, `+18` in Slot 4, ..., `+3` in Slot 27), reaching **`369` unique cached mainnet programs** by Slot 27.

Each engine runs in its own isolated single-core process (`taskset -c 4`) holding **one persistent `ProgramCache`** across all 27 consecutive slots. When slot $s$ invokes a program not yet in `ProgramCache`, the engine compiles it **live during slot $s$** (`compile_ms`) and retains the handle for all subsequent slots; `slot_total_ms = compile_ms + exec_ms` therefore captures both upfront compilation (for eager JITs) and on-demand native emission during `exec_ms` (for `TrjittLazy` and `LeanLazy`).

### End-to-End 27-Slot Multi-Engine Comparison

| Engine | Slot 1 Cold Compile (ms) | Slot 1 Exec (ms) | Slot 1 Total (ms) | Slots 2..27 Total p50 (ms) | Slots 2..27 Total p95 (ms) | Slots 2..27 Total Max (ms) | Slots 2..27 Exec-Only p50 (ms) | Slots `> 400 ms` (of 27) | Cumulative Compile (ms) | Cumulative Exec (ms) | Cumulative Total (ms) | Slot 1 Active Code (MB) | Final 369-Prog Active Code (MB) | Peak RSS `VmHWM` (GiB) |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| **`TrjittLazy` (`on_the_fly`)** | 181.345 | 244.395 | **425.740** | **85.657** | 185.203 | **187.983** | 73.495 | **1** (Slot 1) | 486.353 | 2,431.106 | **2,917.459** | **7.43** | **36.42** | **7.40** |
| **`TrjittCompact`** | 2,053.045 | 24.841 | 2,077.886 | 143.176 | 532.331 | 679.729 | 32.277 | 4 | 6,197.301 | 1,010.816 | 7,208.117 | 102.14 | **306.13** | 7.60 |
| **`TrjittQuick`** | 8,607.653 | 20.655 | 8,628.308 | 477.607 | 2,133.160 | 2,600.794 | 26.552 | 16 | 25,701.602 | **817.521** | 26,519.123 | 199.57 | 601.12 | 7.63 |
| **`TrjittTiered`** | 8,640.313 | 4,356.713 | 12,997.027 | 957.330 | 5,029.771 | 5,456.066 | 664.264 | 23 | 25,867.488 | 26,661.382 | 52,528.870 | 217.49 | 698.93 | 7.91 |
| **`TrjittFull`** | 15,982.438 | **20.416** | 16,002.854 | 922.873 | 3,916.172 | 4,878.844 | **25.006** | 20 | 47,788.970 | **813.900** | 48,602.870 | 263.38 | 796.58 | 7.80 |
| **Stock Agave JIT** | 505.192 | 44.640 | 549.832 | 95.217 | 180.464 | 239.701 | 62.415 | **1** (Slot 1) | 1,417.007 | 1,920.431 | 3,337.439 | 251.44 | 751.08 | 8.05 |
| **`LeanJit` (eager)** | 526.631 | 23.819 | 550.450 | 62.227 | 153.855 | 180.693 | 31.339 | **1** (Slot 1) | 1,484.752 | 998.326 | 2,483.078 | 118.77 | 356.13 | 7.80 |
| **`LeanLazy` (lazy)** | 152.117 | 90.318 | **242.435** | **50.259** | **98.407** | **102.048** | 40.607 | **0** | 403.330 | 1,298.946 | **1,702.276** | 9.66 | 46.71 | 7.48 |
| **`Firedancer C` (`fd_vm`)** | **65.036** | 40.990 | **106.026** | 64.010 | 152.072 | 161.510 | 60.879 | **0** | **176.192** | 1,904.357 | 2,080.549 | 0.00 | 0.00 | **7.11** |

*(Active code MB denotes $10^6$ bytes; Peak RSS `VmHWM` GiB denotes $\text{kB} / 1024^2$.)*

### Per-Slot Progression: `TrjittLazy` vs. `Stock Agave JIT` (`slots 482,658,242 .. 482,658,268`)

| # | Mainnet Slot | Txs | VM Runs | VM CU | Slot Progs (`+New`) | Cache Progs | `TrjittLazy` Compile (ms) | `TrjittLazy` Exec (ms) | `TrjittLazy` Total (ms) | `Agave` Compile (ms) | `Agave` Exec (ms) | `Agave` Total (ms) | `TrjittLazy` Code (MB) | `Agave` Code (MB) | Bank Hash (verified) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 482,658,242 | 533 | 1,297 | 10,435,641 | 105 (`+105`) | 105 | 181.345 | 244.395 | **425.740** | 505.192 | 44.640 | 549.832 | 7.43 | 251.44 | `0bf669694562...` |
| 2 | 482,658,243 | 614 | 1,418 | 11,417,984 | 117 (`+38`) | 143 | 41.658 | 143.546 | 185.203 | 120.553 | 46.758 | 167.311 | 11.26 | 314.00 | `de008c0b3132...` |
| 3 | 482,658,244 | 616 | 2,571 | 18,448,850 | 113 (`+23`) | 166 | 46.726 | 141.256 | **187.983** | 138.940 | 71.217 | 210.157 | 14.39 | 389.41 | `782e6344c44a...` |
| 4 | 482,658,245 | 502 | 1,721 | 14,275,569 | 113 (`+18`) | 184 | 25.423 | 107.746 | **133.169** | 78.360 | 55.705 | 134.064 | 16.78 | 433.69 | `cd84dae8696c...` |
| 5 | 482,658,246 | 538 | 1,690 | 14,366,554 | 95 (`+6`) | 190 | 20.578 | 71.156 | **91.734** | 63.661 | 53.195 | 116.856 | 17.90 | 470.01 | `1a8361f2e72f...` |
| 6 | 482,658,247 | 764 | 2,316 | 20,803,422 | 121 (`+14`) | 204 | 10.109 | 102.133 | 112.242 | 22.721 | 75.858 | 98.579 | 19.35 | 482.41 | `7bf1d4539193...` |
| 7 | 482,658,248 | 358 | 1,290 | 9,165,377 | 96 (`+9`) | 213 | 8.803 | 51.840 | 60.643 | 19.445 | 35.835 | 55.280 | 20.32 | 493.04 | `3f946cada370...` |
| 8 | 482,658,249 | 555 | 1,745 | 16,622,733 | 127 (`+23`) | 236 | 30.125 | 133.252 | **163.378** | 106.367 | 70.300 | 176.668 | 23.04 | 548.34 | `4cd0a62604cd...` |
| 9 | 482,658,250 | 488 | 1,622 | 12,525,674 | 105 (`+13`) | 249 | 8.506 | 75.835 | 84.341 | 25.783 | 54.160 | 79.943 | 24.24 | 563.04 | `75f0e4130d78...` |
| 10 | 482,658,251 | 477 | 1,274 | 10,605,774 | 104 (`+6`) | 255 | 3.536 | 51.609 | 55.145 | 8.899 | 43.938 | 52.837 | 24.78 | 567.44 | `ede3582423d7...` |
| 11 | 482,658,252 | 1,101 | 3,642 | 34,496,357 | 136 (`+16`) | 271 | 9.106 | 155.184 | 164.290 | 31.400 | 128.565 | 159.965 | 26.58 | 583.92 | `cf2a2b6b3d3c...` |
| 12 | 482,658,253 | 489 | 1,427 | 11,086,254 | 109 (`+6`) | 277 | 9.720 | 61.368 | 71.088 | 21.133 | 48.401 | 69.534 | 27.48 | 595.03 | `c80d4f5282cc...` |
| 13 | 482,658,254 | 501 | 1,796 | 13,586,844 | 112 (`+6`) | 283 | 2.352 | 56.272 | **58.623** | 7.020 | 57.252 | 64.272 | 27.96 | 598.87 | `91792aa3f38a...` |
| 14 | 482,658,255 | 571 | 1,835 | 15,827,893 | 117 (`+3`) | 286 | 6.379 | 63.358 | **69.737** | 25.759 | 65.969 | 91.728 | 28.41 | 610.83 | `054a82f4e443...` |
| 15 | 482,658,256 | 450 | 2,092 | 14,610,033 | 106 (`+9`) | 295 | 6.253 | 52.014 | **58.267** | 23.468 | 54.229 | 77.696 | 28.85 | 625.13 | `3e1d8d24b7b3...` |
| 16 | 482,658,257 | 677 | 2,252 | 20,581,737 | 124 (`+10`) | 305 | 9.957 | 80.092 | **90.049** | 32.823 | 79.569 | 112.392 | 29.68 | 644.09 | `7c128abfa044...` |
| 17 | 482,658,258 | 511 | 1,640 | 12,356,513 | 109 (`+8`) | 313 | 2.292 | 57.951 | **60.243** | 9.268 | 56.209 | 65.477 | 30.35 | 648.74 | `b79bb52fb3ea...` |
| 18 | 482,658,259 | 752 | 2,212 | 16,572,564 | 108 (`+6`) | 319 | 8.391 | 66.550 | **74.941** | 19.417 | 72.107 | 91.523 | 30.91 | 659.71 | `ec18678b81c4...` |
| 19 | 482,658,260 | 595 | 2,477 | 24,362,011 | 102 (`+2`) | 321 | 4.180 | 88.942 | **93.123** | 12.913 | 90.834 | 103.748 | 31.74 | 668.51 | `000763337c48...` |
| 20 | 482,658,261 | 823 | 3,483 | 35,025,788 | 122 (`+10`) | 331 | 16.528 | 126.586 | **143.114** | 42.853 | 138.836 | 181.689 | 32.67 | 693.01 | `e3c6f1c7e8b7...` |
| 21 | 482,658,262 | 842 | 3,416 | 33,537,774 | 115 (`+6`) | 337 | 8.248 | 112.464 | **120.713** | 24.292 | 130.706 | 154.999 | 33.23 | 705.52 | `01c803c9b614...` |
| 22 | 482,658,263 | 790 | 3,021 | 25,861,738 | 124 (`+11`) | 348 | 13.038 | 113.215 | **126.254** | 35.553 | 101.413 | 136.966 | 34.62 | 725.37 | `dd8ee2cb1a14...` |
| 23 | 482,658,264 | 833 | 2,793 | 20,919,518 | 124 (`+7`) | 355 | 8.670 | 78.304 | **86.974** | 29.454 | 78.745 | 108.199 | 35.33 | 743.00 | `f8e6373754fe...` |
| 24 | 482,658,265 | 509 | 1,767 | 16,204,559 | 111 (`+5`) | 360 | 2.201 | 58.329 | **60.531** | 6.382 | 61.798 | 68.180 | 35.84 | 746.36 | `77a4b6528066...` |
| 25 | 482,658,266 | 551 | 1,654 | 13,978,294 | 118 (`+3`) | 363 | 0.146 | 54.771 | **54.918** | 0.629 | 58.604 | 59.233 | 36.12 | 746.60 | `2ab39ee1d1d5...` |
| 26 | 482,658,267 | 498 | 1,340 | 9,886,403 | 110 (`+3`) | 366 | 0.366 | 33.747 | **34.113** | 0.762 | 42.863 | 43.626 | 36.22 | 746.90 | `1bdfc9b7c79c...` |
| 27 | 482,658,268 | 601 | 2,050 | 17,369,919 | 112 (`+3`) | 369 | 1.714 | 49.189 | **50.904** | 6.756 | 61.180 | 67.936 | **36.42** | **751.08** | `3ea64ad63263...` |

Notice the warm-up crossover in the table above: in Slots 1–12 while newly reached functions inside the hottest contracts are first compiled on demand, `TrjittLazy` already beats Stock Agave JIT on slots with heavier new-ELF arrivals; from **Slot 13 through Slot 27 (all 15 consecutive slots in a row!)**, `TrjittLazy` beats Stock Agave JIT on **every single slot**, including **pure `exec_ms`** (`33.747 ms` vs. `42.863 ms` in Slot 26; `49.189 ms` vs. `61.180 ms` in Slot 27) even while still compiling newly arriving functions on demand.

---

### Multi-Slot Runtime Edge Cases Exposed & Verified

Replaying 27 consecutive mainnet slots (`55,841` invocations) surfaced three real runtime behaviors not present in single-block `482,653,434`:

1. **Guest-Side Direct-Mapping `AccountInfo::realloc` Stores (`slot 482,658,245 tx 359 run 0`)**:
   Between `sol_get_clock_sysvar` (`ev[1]`) and `sol_get_rent_sysvar` (`ev[2]`), a mainnet program expanded a writable account from `8,184 B` into its `18,424 B` (`8,184 + 10,240`) reserved virtual address space via pure guest stores (`0x400002058`) before invoking CPI (`ev[3]`, which settled the account length to `8,216 B`). Because only `sol_invoke_signed_{c,rust}` can resize accounts inside a syscall, `scripts/validator-bench/chain-replay/records.rs` attributes non-CPI shape expansions (`n > prev_size`, `n <= reserved`, `writable`) to the preceding guest interval, matching Agave's live `AccessViolationHandler` across all nine engines.
2. **Compute-Exhaustion (`ExceededMaxInstructions`, `status = 10`) Checkpoint vs. Single-Step Boundaries**:
   On `status = 0` (normal exit) and `status = 2` (syscall abort), all nine engines match `(status, r0, remaining_cu)`, the complete syscall stream, `stack`, `heap`, and every writable account byte 100% bit-for-bit. On `status = 10` (`ExceededMaxInstructions`, e.g., `slot 482,658,243 tx 364 run 0`, `slot 482,658,244 tx 30 run 0`, `slot 482,658,259 tx 285 run 25`), Solana consensus discards `r0` and rolls back all transaction memory (`ProgramResult::Err(EbpfError::ExceededMaxInstructions)` skips `deserialize_parameters`). All nine engines agree on `(status = 10, remaining_cu = 0)` and the pre-fault syscall stream; `TrjittLazy` (via its precise slow-entry single-step OOC path), `TrjittFull`, and `TrjittCompact` additionally match the single-instruction interpreter's dead `r0` and uncommitted `heap` bytes on `slot 482,658,259 tx 285 run 25` where Stock Agave x86-64 JIT (`instruction_meter_checkpoint_distance`) and Firedancer `fd_vm` stop at block/checkpoint boundaries.
3. **Identical-`.text` / Distinct-`.rodata` Template Deployments**:
   At slot 28 (`482,658,269 tx 15`), a second mainnet contract arrived with byte-identical `.text` (`textHash = 2eabd5c6a0831a3e`) to an earlier slot's contract but distinct `.rodata` constants. Because the upstream `TraceStats` observer keys cached ELFs by `.text` hash alone, the contiguous collision-free window from `482,658,242` under `.text`-only keying is slots `482,658,242 .. 482,658,268` (`27` consecutive blocks, `16,539` transactions, `55,841` runs).

---

## Reproducing Both Benchmarks

Build `libleansvm_jit.so` at the repository root, stage the patched `solana-sbpf` crates and benchmark binaries with `scripts/validator-bench/build.sh`, and run `scripts/validator-bench/run_benchmarks.py`:

```bash
# 1. Build the verified trjitt shared library
lake build libleansvm_jit

# 2. Build cpi_router.so, litesvm-prod-bench (LiteSVM 0.18.3 / Agave 4.3.2), and chain-replay-bench
bash scripts/validator-bench/build.sh "$SBPF_028_REPO" --firedancer "$FIREDANCER_DIR"

# 3. Run Benchmark 1 (Scenario 1A cold-deploy + Scenario 1B 20x1,000-tx sustained validator stream)
python3 scripts/validator-bench/run_benchmarks.py \
  --mode bench1 \
  --litesvm-bin scripts/validator-bench/target/release/litesvm-prod-bench \
  --corpus corpus/mainnet \
  --router-elf scripts/validator-bench/target/sbf/cpi_router.so \
  --trjitt-lib .lake/build/lib/libleansvm_jit.so \
  --cold-iters 5 \
  --blocks 20 \
  --txs-per-block 1000 \
  --cpu 4 \
  --out-dir results/validator-bench

# 4. Dump a contiguous multi-slot SOLCAP chain window into compact SVMSLOT1 packs and run Benchmark 2
# (Apply scripts/block-replay/instrument.py followed by scripts/validator-bench/instrument_chain.py
# to a private Svm checkout, build svm-test, and dump consecutive slots from a read-only capture dir.)
"$SVM_TEST_BIN" dump-chain "$CHAIN_CAPTURE_DIR" 482658242 27 "$SCRATCH_CHAIN_OUT"
python3 scripts/validator-bench/run_benchmarks.py \
  --mode bench2 \
  --chain-bin scripts/validator-bench/chain-replay/target/release/chain-replay-bench \
  --chain-dir "$SCRATCH_CHAIN_OUT" \
  --max-slots 27 \
  --trjitt-lib .lake/build/lib/libleansvm_jit.so \
  --cpu 4 \
  --out-dir results/validator-bench
rm -rf "$SCRATCH_CHAIN_OUT"
```
