# Complected DeFi race

Blocks of a price crash, made to be replayed: arbitrage around several venues, bots on the pools everybody watches, market makers in a shared slab, deep trades, short-lived accounts. The programs are the deployed mainnet ELFs, the state and the transactions come from a seed, and the results come from stock Agave 4.5.1. Any engine that can run a Solana transaction can enter.

[docs/complected-defi-race.md](../../docs/complected-defi-race.md) says why, what is in the blocks and what they do not show.

## Run it

```
./run.sh                                    # 16 slots, about 19,000 transactions: fixture, Agave, judge
TRJITT_LIB=../../.lake/build/lib ./run.sh   # and trjitt: its interpreter, quick and full
DEPS=1 TRJITT_LIB=... ./run.sh 64           # the race fixture, with the graph of real dependencies
```

It needs Linux, Rust 1.100, clang, Python 3.10 and the Solana platform tools (`cargo-build-sbf`). The Python package `cryptography` is optional; without it the judge says that it has not checked signatures. The first build compiles Agave's runtime and takes some minutes. A fixture of 64 slots is 46 MB and takes under two minutes to make.

| file | |
|---|---|
| `run.sh` | all of it, from nothing to judged runs |
| `programs.sha256`, `fetch_programs.py` | the pinned programs, and how to get them from a public RPC node |
| `router/` | the one program that is not from mainnet: a router, arbitrage bot and quote slab, `no_std`, no dependencies |
| `generator/` | `storm-gen make` writes a fixture, `storm-gen replay` is the Agave adapter |
| `state/` | the features of mainnet in epoch 1120, and the eight mainnet accounts that serve as templates or are named by every bonding curve trade |
| `verify_receipts.py` | the judge; it shares no code with an engine or with the generator |
| `trjitt_driver.c` | the trjitt adapter |

Deployed programs get upgraded. After that `fetch_programs.py` reports a file that is not the pinned one, and the file has to come from an archive. The SHA-256 decides.

## Window v3

Use the [proposed replay scripts](upstream/README.md) with a sibling one-hour checkout. Set `HOUR` to its absolute directory. The setup script uses existing runners there or builds any that are missing. The example below uses a fresh output path.

```sh
export HOUR=/path/to/rattlesnake/research/one-hour
JOBS=12 upstream/setup.sh
upstream/generate.sh upstream/windows/development 64
upstream/replay.py upstream/windows/development agave-one-core agave fang
# Also set EMBERDANCER_DIR, EMBERDANCER_TEST and TRJITT_LIB (the shared object itself).
upstream/replay.py upstream/windows/development emberdancer
python3 audit_window.py upstream/windows/development.fixture upstream/windows/development upstream/windows/development.legacy
```

`storm-gen make PROGRAMS FIXTURE --window-v3 WINDOW` writes a normal transaction fixture and an unsealed window. A conflict closes the current entry. No transaction moves. The tick after the entries supplies the next blockhash. The original mode without the option still uses hashes derived from the seed and slot index. This changes signed lifetimes, including reused durable nonces, and therefore also some changed-account digests. Both modes work with `storm-gen replay`.

`generate.sh` records stock serial Agave's bank hashes and receipts, runs `storm-gen finalize WINDOW RECORD` and checks the seal, parent hash, signatures and replay data. It writes the PoH fixture beside the window as `WINDOW.fixture` and the original as `WINDOW.legacy`. Run `compare_window.py FIXTURE WINDOW --legacy LEGACY` to require exact signed wires for the PoH fixture, identical messages outside the lifetime and signature for the original, and agreement on all four judged receipt fields. The [rules](upstream/RULES.md) describe the fields the respective replay engines check.

To assemble the proposed upstream directory, copy the contents of `upstream/` alongside `generator/`, `router/`, `state/`, `programs.sha256`, `fetch_programs.py`, `verify_receipts.py`, `compare_window.py` and `audit_window.py` under `research/complected-defi-race/`. Copy only source files. The setup script fetches and checks the binaries.

## Rules

1. **Right first.** Every receipt (error with its instruction and code, fee, balance of the payer, compute units) and the digest of all changed accounts at the end of every slot have to equal the reference. One difference, and the run has no time.
2. **Every timed run is judged**, not a separate one.
3. **No knowledge of the fixture.** No hints, profiles, recorded paths or precompiled code made from this fixture, its seed or another seed of this generator. An engine may learn while the clock runs. Profiles made from real mainnet blocks are allowed if they are published and the same engine is also shown without them. `oracle/` is for the judge and never read by an adapter.
4. **Order is kept.** An engine may run transactions in any order and on any number of threads as long as the result is that of the order in the file.
5. **Say what the clock covers.** Compiling is either on the clock or reported next to it. Signature checks, loading and committing are either on it or named as left out. Two times with different clocks are not a comparison.
6. **All rounds are reported**, contestants take turns, and the median counts. The seed of a published race is announced after the engines are frozen.

## Format

All numbers are little endian.

`fixture.json`: seed, slots, features, the programs with address, file and SHA-256, and the SHA-256 of the other files.

`accounts.bin`: `STORMACC`, u32 count, then per account: executable (u8), address (32), owner (32), lamports (u64), data length (u64), data. Programs of the upgradeable loader have their 36 byte account here; their ProgramData account is 45 header bytes (`3` as u32, then zeros) and the ELF. The rent and epoch schedule sysvars are here, other sysvars than the clock are not used.

`slots.bin`: `STORMSLT`, u32 count, then per slot:

| | |
|---|---|
| 40 bytes | clock sysvar: slot, epoch start time, epoch, leader schedule epoch, time |
| 32 | the latest blockhash while the slot runs. Transactions name it, and durable nonces advance to its hash |
| u32 | transactions |
| each | kind (u8, 1 to 6, for statistics only), length (u16), the transaction in Solana's wire format |

`oracle/receipts.bin`, and the `receipts.bin` of a run: 40 bytes per transaction.

| at | |
|---|---|
| 0 | length of the error, 0 for success |
| 1 | the error, bincode of `TransactionError`, zeros behind it |
| 16 | fee (u64) |
| 24 | balance of the fee payer afterwards (u64) |
| 32 | compute units (u32) |
| 36 | kind, not judged |

`slots.txt` of a run: a line per slot with slot, transactions, units, changed accounts and SHA-256 in hex, one space between them. The hash is over the accounts that some transaction of the slot named writable and whose lamports, owner or data at the end of the slot are not those of its beginning, sorted by address: address (32), owner (32), lamports (u64), data length (u64), data. An account that is gone has zeros for owner, lamports and length. `oracle/slots.json` has the same values.

`oracle/effects.bin`: per transaction u8 writable accounts, then for each, in the order of the message, u16 n and n numbers (u32) of 64 byte chunks it changed. Chunk 0 is lamports, owner and length, chunk 1 + k is byte 64k and on.

`deps.bin`, optional, from an adapter that can tell: per transaction u16 n and n numbers (u16) of earlier transactions in its slot whose changes it reads or overwrites.

## Another engine

An adapter reads `fixture.json`, `accounts.bin` and `slots.bin` and writes `receipts.bin` and `slots.txt`. Both adapters here do that in one file. Three things are easy to miss:

- a failed transaction still pays its fee, and still advances its nonce;
- a message counts the writable accounts of all its lookup tables first, then the read-only ones of all;
- when a slot closes an account and opens it again, only the end counts.

`verify_receipts.py run FIXTURE RUN` names the first twenty differences. `verify_receipts.py audit FIXTURE RUN` damages a right run in every field and checks that the judge notices.
