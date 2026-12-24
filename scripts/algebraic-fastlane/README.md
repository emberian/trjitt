# Algebraic fast-lane batch executor (prototype)

This harness executes one batch of Jupiter v6 `shared_accounts_route` swaps under two schedules and
compares the resulting banks byte for byte.

* **Serial.** Every transaction write-locks the same two Jupiter program token accounts and the same
  platform-fee account, so Solana's account locks order the whole batch into one chain. The harness runs
  it in order on one core.
* **Fast lane.** The same transactions, in the same relative order within each pool, on 1 to 16 workers.

The programs are the unmodified mainnet ELFs pinned in [`corpus/mainnet.sha256`](../../corpus/mainnet.sha256):
Jupiter v6, Orca Whirlpool and SPL Token, plus the SPL Memo program that Whirlpool's `swap_v2` requires as an
account. They run in LiteSVM 0.18.3 (Agave 4.3.2 `solana-program-runtime`, real syscalls and CPI) with
`solana-sbpf` 0.23.0 replaced by the [release-pinned adapter](../../adapters/agave-4.3-sbpf-0.23), so
`SBPF_JIT_BACKEND=trjitt` compiles and runs all four programs through trjitt. `SBPF_JIT_BACKEND=agave` runs
the same harness on the stock JIT. `solana-program-runtime` carries the
[host patch](../../adapters/agave-4.3-program-runtime.patch), so a VM run clears only the stack and heap its
program wrote; as published it clears 768 KiB after every run, inner calls included. `HOST_PATCH=0 build.sh`
builds against the published crate.

## The batch

[`fixtures/whirlpool-usdc-sol-482653434.bin`](fixtures/whirlpool-usdc-sol-482653434.bin) holds the Whirlpool
USDC/SOL pool that transaction 302 of slot 482,653,434 routed through (pool, both vaults, three tick arrays,
oracle, both mints), the Jupiter event authority and that slot's clock.
[`extract_fixture.py`](extract_fixture.py) cuts it from the captured record of that transaction.

That slot contains no `shared_accounts_route` call, so the harness builds its own:

* **64 pools.** Each is a copy of the captured pool under a fresh `whirlpools_config` key. The pool address,
  bump, tick-array addresses and oracle address are re-derived as program addresses, and the vault keys and
  vault owners are rewritten. The harness first checks that the same derivations reproduce the captured
  pool's own addresses.
* **One user per transaction**, each with a funded USDC account and an empty wrapped-SOL account.
* **Shared accounts.** Jupiter's program authority 0 owns one USDC and one wrapped-SOL token account (its
  associated token addresses). Every swap moves the user's USDC into the first, swaps out of it into the
  second through Whirlpool `swap_v2`, pays 85 bps of the output to one platform-fee account and the rest to
  the user. Transaction `g` uses pool `g % 64` and swaps `1 + (137 g mod 4,000,000) / 10^6` USDC.
* **Failures.** Every 97th transaction quotes an unreachable output and fails Jupiter's slippage check
  (error 6001).

## What the fast lane does

1. **Chains.** Two transactions conflict when one writes an account the other touches, except through the
   two shared vaults and the collector. Connected components of that relation are chains; here there are
   64, one per pool, against one chain under plain account locks. A chain keeps its original order. Workers
   take slices of the longest waiting chain: whole chains at first, shorter slices towards the end, so
   that they finish together. The accounts a chain's transactions share travel with it from worker to worker.
2. **Shared vaults.** Every transaction sees the vaults as they were when the round began. After each
   transaction the worker compares both vaults with that snapshot, account for account. A difference
   refuses the transaction.
3. **Collector.** Every transaction sees the platform-fee account as it was when the round began. The
   worker records the change of its token amount and lamports, refuses any other change, and resets it.
4. **Prefix check.** After the workers join, one pass in original order adds the recorded changes to the
   collector's starting amount and lamports. A prefix outside `[0, 2^64)` refuses that transaction.
5. **Commit or fall back.** With nothing refused, the workers' accounts and the collector's total are
   written to the bank. Otherwise only what came before the first refused transaction is committed (workers
   keep every transaction's writable accounts as it left them, by reference), the refused transaction runs
   on the real bank, and a new round starts behind it. After four refused rounds the remainder runs serially.

The comparison covers every account either bank holds (lamports, owner, data, executable flag, rent epoch)
and, per transaction, success or the error, compute units, fee, return data and a hash of the log lines.

## What this does and does not establish

* Step 2 needs no assumption about the programs: if every earlier transaction left the vaults unchanged,
  the snapshot is what the serial schedule shows the next one.
* Step 3 assumes the programs treat the collector's balance as write-only up to the range check. The
  serial schedule shows a transaction `F0 + prefix`, the fast lane shows it `F0`, and one execution cannot
  observe whether another balance would have changed the outcome. That is the hypothesis of the
  delta-collector theorem, and the bank comparison is the evidence for it on this batch.
* The mainnet SPL Token program credits a destination's token amount without an overflow check. With the
  collector's amount placed just below `2^64` the serial schedule wraps it and no transaction fails
  (`fee-overflow`). A lamport overflow on a wrapped-SOL collector is refused by the runtime's balance check
  (`UnbalancedInstruction`, `lamport-overflow`). The fast lane's prefix check refuses the first transaction
  either way and stays equal to the serial schedule.
* Chains that share a pool are never separated. Splitting one pool's chain across two workers
  (`split-pool`) changes users' outputs, and the comparison reports it.
* The times are those of this harness. LiteSVM builds, sanitizes and loads each transaction; the fast lane
  gives each worker a private copy of the bank where a validator would share one account store. Signature
  verification, the blockhash check, block packing and the bank hash are absent. A failed transaction pays
  its fee and changes nothing else.
* Every swap goes in one direction through copies of one pool, with one swap leg and a wrapped-SOL
  platform fee. Fee-on-input, Token-2022 legs, multi-hop routes through a shared intermediate account and
  partial fills (after which the source vault keeps the remainder) are not exercised.

## Reproduce

Linux x86-64 with Rust and Lean (or a packaged runtime).

```bash
lake build libleansvm_jit && scripts/package_runtime.sh        # ./trjitt-runtime
scripts/fetch_mainnet_corpus.py                                 # corpus/mainnet/*.so, checked against the manifest

# Program ELFs by address. SPL Memo is not in the corpus: fetch the account data of
# MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr (sha256 f520eaf0...46ef67954, 74,800 bytes).
mkdir -p elf
ln -s "$PWD/corpus/mainnet/jupiter_v6.so"     elf/JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4.so
ln -s "$PWD/corpus/mainnet/orca_whirlpool.so" elf/whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc.so
ln -s "$PWD/corpus/mainnet/spl_token.so"      elf/TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA.so
cp /path/to/memo.so                           elf/MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr.so

bash scripts/algebraic-fastlane/build.sh
ELF_DIR="$PWD/elf" TRJITT_RUNTIME_DIR="$PWD/trjitt-runtime" bash scripts/algebraic-fastlane/run.sh
```

`run.sh` runs 1,024 and 4,096 transactions on both backends for each worker count, then a hardware
reference and the four controls, and keeps the raw logs. The reference starts `n` independent serial
processes at once on the CPUs the fast lane gives `n` workers (`--serial-only`). They share no software
state, so what each loses against one process alone is the machine's doing. One configuration by hand:

```bash
SBPF_JIT_BACKEND=trjitt TRJITT_OPT_PRESET=full TRJITT_RUNTIME_DIR="$PWD/trjitt-runtime" \
  scripts/algebraic-fastlane/target/release/fastlane --elf-dir elf \
  --fixture scripts/algebraic-fastlane/fixtures/whirlpool-usdc-sol-482653434.bin \
  --txs 4096 --pools 64 --workers 1,2,4,8,16 --runs 5 --cpus 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
```

`--probe` prints the logs of the first three transactions and what each did to the shared accounts.
`--control split-pool|vault-deposit|fee-overflow|lamport-overflow` selects a control. The process exits 1
when the fast lane differs from the serial schedule, or, for `split-pool`, when the difference goes
unnoticed.

Each timed run starts from a fresh copy of the bank after one discarded serial pass has compiled every
program. The worker threads live through all runs of a worker count, and their first run is discarded too:
Agave keeps 7 MB of VM stacks and heaps per thread, which a new thread first has to allocate and clear. The
serial time covers its executions. The fast-lane time runs from chain construction to the committed bank and
includes handing out the work, execution, validation, the prefix pass and the commit. The workers' private
copies of the bank stand in for a validator's shared account store. Making them for the first round is outside
the time and reported as `snapshot_ms`, and so is freeing them; later rounds copy inside it. Wall times are medians over the timed runs and `runs_ms` lists them all. The phase
times and the workers' CPU time are those of the last run. Every timed run is compared with the serial
bank. Results are in [results.md](results.md).
