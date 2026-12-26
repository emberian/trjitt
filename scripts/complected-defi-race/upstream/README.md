# Complected DeFi Race

How do replay engines handle a long chain of trades through the same pools? Each block here brings new prices, swapped reserves, updated quotes, spent nonces and accounts which open and close within a transaction. A later trade sees the state left by the earlier ones. The generated blocks use the same [Window v3 format](../one-hour/data/FORMAT.md) as the one-hour replay.

The development set has 64 consecutive blocks after slot 484,000,000 in epoch 1120. It contains 76,190 signed transactions, including 2,904 uses of durable nonces and 53,819 v0 messages with lookup tables. The programs consumed 2,882,018,697 units. Of the transactions, 20,759 failed during execution. Those failures are part of the input.

## What runs

* A router trades around cycles of two and three pools. Bots search for an edge, sometimes refusing the trade after reading the pools. Some transactions also take a write lock on a referral account they leave alone.
* Makers move quotes in separate cells of a common account. A maker sends bursts of transfers and quotes, using up to four nonce accounts in a block.
* Large trades cross ticks and bins. Other trades follow bonding curves or open, fund and close a wrapped SOL account.

The seed determines the traders, prices and transactions. The nine downloaded programs are deployed mainnet binaries. They are SPL Token, Token-2022, Associated Token, Memo, Raydium CPMM, Orca Whirlpool, Meteora DLMM, pump.fun and its fee program. The tenth is the open router in `router/`. The window includes eight upgradeable-loader Program and ProgramData pairs. Associated Token and Memo retain their BPFLoader2 accounts with inline code.

These are synthetic blocks with no votes, skipped slots, reward certificates or epoch boundary. All blocks are available on disk from the start. The small program set and the constructed liquidity make this a test of contention. The mainnet windows remain useful for program diversity and the size of the account database.

## Build and check

Use Linux x86-64, Rust 1.100.1, Python 3.10 or later with `cryptography`, libzstd, `cargo-build-sbf` with platform tools v1.53 and the build tools listed in `../one-hour/setup.sh`. Building Fang requires Bazel and a built Rattle compiler as described in the repository README. Nearby one-hour binaries are reused if present. Set `HOUR` to use another copy of that directory.

```sh
JOBS=12 ./setup.sh
./generate.sh windows/development 64 0x5eed202612240001
./replay.py windows/development agave-one-core agave fang
python3 audit_window.py windows/development.fixture windows/development windows/development.legacy
```

Use a fresh output path. The generator checks each ELF against `programs.sha256`. If a deployment has changed, put the pinned file from an archive in `programs/` before setup. The manifest pins this suite independently of other corpora. No deployed ELF is distributed here.

To include Emberdancer, build `test_replay_multitile` in the matching source tree and set `EMBERDANCER_DIR` to that tree, `EMBERDANCER_TEST` to the executable and `TRJITT_LIB` to `libleansvm_jit.so`. Run `./replay.py windows/development emberdancer`. With no names the script runs all four contestants. Use a host with 16 available hardware threads, Linux user, network and mount namespaces, iproute2 and space for a 24 GiB tmpfs. The adapter runs threaded tiles with the tile sandbox disabled in a private mount and network namespace. Use trusted inputs. The blocks carry no finality certificates, so the adapter reserves at least one live bank per slot plus headroom. It rebuilds the account pack for each invocation and reads the actual blocks from the window.

## Two comparisons

`generate.sh` builds the transaction fixture and the window together, records hashes and 72-byte receipts with serial Agave 4.5.1, then runs `parenthash.py`, `reread check` with all signatures, and the independent fixture verifier. It also generates the original fixture from the same seed. The comparator reads each zstd frame and checks every transaction in its slot and position. It compares the common receipt fields, initial accounts and program digests.

The original transaction driver inserts a hash of the seed and slot index after each block. In the window, each conflict ends an entry, whose signatures extend the PoH chain. The final tick becomes the blockhash. Reusing a durable nonce also carries that change into a later message. Consequently the two signed fixtures differ. On the development seed 1,231 original transactions are byte-identical and 74,959 change only in lifetime and signature. Every original receipt row is identical. The PoH fixture and the window have **all 76,190 signed wires in common, byte for byte**.

`audit_window.py` requires a successful comparison before changing a signature byte, a payer key in the original message, and one byte of each shared receipt field in separate temporary copies. It requires each comparison to fail at the intended field and position.

The signed transactions and bank hashes repeat from the seed. Agave's serialization of snapshot metadata can vary. Keep one sealed window and its `SHA256SUMS` for every contestant in a series.

## Results

To be measured under [the rules](RULES.md).

| contestant | right | median | range | ratio to Agave |
|---|---|---|---|---|
| Agave 4.5.1 | | | | |
| Fang | | | | |
| Emberdancer | | | | |

## Sources and licence

The generator, router, state templates and fixture verifier are from the Complected DeFi Race. The snapshot and block writers adapt the Apache-2.0 code in `research/defi-braid/generator`. The activation slots are from that generator and the genesis certificate is from `research/block-race/replay/chain`. The adapter uses the one-hour converter. The scripts and generator are licensed under Apache-2.0. Fetched programs retain their own licences.
