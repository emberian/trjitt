# Complected DeFi race: a proposal to stand beside the block race

The [block race](https://rattlesnake.codes/race) replays consecutive mainnet blocks and compares every receipt and bank hash with the chain. That is the right way to measure an engine on what the chain does on an ordinary day. This proposal adds the other day: blocks of a price crash, where most of the work goes through a few pools and one transaction touches three venues.

The code is in [scripts/complected-defi-race](../scripts/complected-defi-race/README.md). The fixture is made from a seed, runs the deployed programs, and has its results from stock Agave 4.5.1. Four ways of running it already agree completely: Agave replaying from the files, and trjitt's interpreter, quick and full code. On the 64 slot suite that is 76,190 of 76,190 receipts and the changed accounts of all 64 slots, for each of the four. A 16 slot suite from another seed was right in trjitt's interpreter and quick code.

## Replay as a Window v3

The [Window v3 scripts](../scripts/complected-defi-race/README.md#window-v3) package the same orders and trades for the one-hour replay engines. The transaction driver still supports the original fixture. The export builds a parent bank, puts the signed transactions into conflict-free entries without reordering them, and has serial Agave 4.5.1 record the bank hashes and receipts. The independent reader and parent hash check pass on both development sets.

| blocks | transactions | durable nonces | failed | compute units |
|---:|---:|---:|---:|---:|
| 64 | 76,190 | 2,904 | 20,759 | 2,882,018,697 |
| 512 | 613,810 | 22,940 | 168,689 | 23,057,846,768 |

On both sets parallel Agave and Fang reproduced every bank hash and receipt. Fang's checker accepted all ten programs. Emberdancer reproduced the ordered bank hashes and reported no missed or different transactions. Its receipt judge checks errors, fees and units. The Rust judge also checks payer balances, logs, inner instructions, return data and resolved addresses. These checks establish agreement on the fields each judge sees.

The original driver gives each block a synthetic hash derived from the seed and position. A window has to use the PoH tick instead. This changes signed lifetimes and the state of advanced nonce accounts. In the first 64 blocks, **1,231 original wires are unchanged and 74,959 differ only in lifetime and signature**. The original and PoH fixtures agree on every receipt byte. Each PoH fixture and its window agree on every signed wire. The [comparison](../scripts/complected-defi-race/compare_window.py) checks both relationships.

## What ordinary blocks do not show

Measured on every 64th slot of a recorded mainnet hour (slots from 484,398,597 on, 256 slots, the kind of window the race uses) and on the 64 slot suite, with the same model of locks. Means over the slots:

| per slot | recorded hour | this suite |
|---|---:|---:|
| transactions | 462 | 1,190 |
| compute units | 18.8 M (largest 44.4 M) | 45.0 M |
| failed transactions | 39% | 27% |
| most units behind one write lock | 8.3 M | 13.2 M |
| longest chain of conflicting locks | 135 transactions, 7.6 M units | 382 transactions, 20.9 M units |
| units / units of that chain | 2.9 | 2.2 |

- **The load is lower.** Few ordinary blocks come near the size at which an engine has to keep up.
- **The chain is shorter.** What limits a parallel engine is the longest chain. Here it is almost three times as long and runs through real trades.
- **Real blocks cannot be varied.** One cannot ask of them what happens with twice the units per slot, another seed, or more arbitrage. Their state is also gone from public servers after some days.

Synthetic blocks have the opposite fault: they contain only what somebody put in. Neither replaces the other. [DeFi Braid](https://github.com/BastianMIllan/rattlesnake/tree/main/research/defi-braid) made the case for a contended synthetic window first, with four small programs written for it. This suite differs in what runs: the deployed Whirlpool, DLMM, CPMM, Pump.fun, its fee program, both token programs and the associated token program, 26 MB of ELF files with the memory accesses, `u128` helpers and call depth they really have.

## What is in the blocks

Five tokens (one of them Token-2022 with a 1% transfer fee), twelve pools of three venues, four bonding curves, 320 traders and bots, 16 market makers. SOL falls by 10% within 25 slots (ten seconds), wins back most of it in the next twenty seconds, and falls again forty seconds after the first time. Every transaction is built from the state its sender would have seen and executed at once, so later traders meet the prices that earlier ones left.

| kind | transactions | failed | units each | share of units | write locks left unchanged |
|---|---:|---:|---:|---:|---:|
| 1 arbitrage | 12,488 | 23.3% | 84,635 | 36.7% | 56% |
| 2 hot pools | 24,969 | 64.3% | 39,706 | 34.4% | 76% |
| 3 shared slab | 7,485 | 5.0% | 686 | 0.2% | 3% |
| 4 payer bursts | 14,886 | 3.2% | 643 | 0.3% | 2% |
| 5 deep math | 10,013 | 3.0% | 52,866 | 18.4% | 24% |
| 6 account churn | 6,349 | 10.0% | 45,619 | 10.0% | 45% |
| all | 76,190 | 27.2% | 37,827 | 100% | 57.6% |

1. **Arbitrage.** One transaction goes around a cycle of two (5,883) or three (6,605) venues through a router: `CPMM -> Whirlpool`, or `Whirlpool -> CPMM with Token-2022 -> DLMM`. Each leg spends what the last one brought in. It joins the lock sets of pools that have nothing else in common.
2. **Hot pools.** Pools are drawn by Zipf's law. Four in five bots read the live reserves of two venues, search the best size with `u128` arithmetic and give up if there is none (58% of all in this kind). They lock pools, vaults and tick arrays for writing either way. The others swap directly against a price from the start of the slot and fail in the venue's own slippage check. One router transaction in three also locks a referral account that nobody reads or writes: 14% of all transactions wait for each other there for no reason.
3. **Shared slab.** Sixteen makers update their own 64 byte cells of one account. The account conflicts, no byte does.
4. **Payer bursts.** Eight to sixteen transactions of one fee payer in a row. Up to four of them use durable nonces, each a nonce account of its own, since a nonce advances only once per block. The balance of the payer is a chain that nothing in the transactions looks at.
5. **Deep math.** Trades of up to 20,000 dollars that cross many ticks or bins, and trades on bonding curves with their fee program.
6. **Account churn.** Create a wrapped SOL account, fund it, swap out of it, close it. The rent goes and comes back within the transaction.

71% of the transactions are version 0 with lookup tables. The largest is 749 bytes and names 37 accounts.

## How parallel are they?

Three answers for the same 64 slots, by what a transaction has to wait for. The mean over the slots:

| it waits for the earlier ones that | longest chain | units of the heaviest chain | units / that |
|---|---:|---:|---:|
| hold a lock that conflicts with its own | 382 | 20.9 M | 2.16 |
| changed an account that it names | 329 | 13.7 M | 3.33 |
| changed bytes that it reads or overwrites | 173 | 13.7 M | 3.33 |

The last column is the most that any number of cores can gain if transactions run whole. The first two rows come from the fixture and Agave's results alone. The third needs an engine that can tell what a transaction reads: trjitt takes the bytes that one transaction changed out of the memory of the other and looks whether anything touches them.

- **Unused write locks cost a third of the parallelism.** More than half of all write locks leave the account as it was.
- **Looking below the account halves the length of the longest chain and does not shorten its work.** What disappears are slab and payer chains of 700 units a link. What remains are swaps on one pool that really need each other's result, 13.7 M units of them in a slot. An engine gets below that only by running a single trade faster, or by taking trades apart.

## Rules

They follow the block race; [the README](../scripts/complected-defi-race/README.md#rules) has them in full. Every timed run is judged on every receipt and on the state after every slot, and has no time if one differs. Nothing learned from the fixture or its generator may be brought along. The order of the file decides, whatever order an engine uses. All rounds are published and the median counts. The seed is announced after the engines are frozen, which real blocks cannot offer.

The reference is Agave's own `Bank`, committed transaction by transaction. That it can be trusted rests on three checks: the generator writes the same bytes twice; the Agave adapter reads the files back in a fresh bank and gets the same results; and the judge, which shares no code with either, checks all 76,190 signatures and is itself tested by damaging a right run in every field.

## Earlier measurements of the transaction drivers

64 slots, 2.88 billion units. One core of a Ryzen AI 9 HX PRO 370 (Zen 5) at a fixed 4.0 GHz, isolated from the scheduler, with other jobs on the remaining cores. Five rounds in rotating order, every run judged right.

| | median | five rounds | ns per unit |
|---|---:|---|---:|
| Agave 4.5.1, one transaction at a time through its bank | 13,118 ms | 12,986 to 13,183 | 4.55 |
| trjitt quick, in its simulation engine | 2,817 ms | 2,793 to 2,841 | 0.98 |
| trjitt full, in its simulation engine | 2,789 ms | 2,758 to 2,815 | 0.97 |

**This is not a comparison of the two compilers.** The clocks cover different work. Agave's has the checks of blockhash and nonce, its account database, the commit of each transaction, and compiling, which happens inside the first slot. trjitt's has the engine that loads accounts, runs the programs and their calls and copies out what may have changed; compiling (about 550 ms for quick, 1,000 ms for full) and applying the result are off its clock. Neither includes signatures. The table shows that the suite runs, how much it repeats, and how long a race would take. A comparison needs all contestants behind one clock, as in the block race's replay program.

## What it does not show

- **Its traffic is invented.** The kinds are taken from mainnet, their mix is a choice. The weights are constants at the top of `generator/src/traffic.rs`.
- **Ten programs, not a thousand.** Loading and compiling hardly count here.
- **Pools are fresh.** They have simple, regular liquidity. Prices and depths are plausible, not observed. There are no liquidations of loans and no order book program; the slab is a small stand-in.
- **Replay has limits.** The original transaction drivers omit entries and bank hashes. The window includes both. Neither has voting traffic, network ingest or consensus.
- **Two of the units are nearly free.** Kinds 3 and 4 are 29% of the transactions and 0.5% of the units. They measure what surrounds a program, not the program.
- **The programs will be upgraded.** Meteora's was, in the two weeks in which this was made, and the fixture was made again with the new one. Then the pinned files have to be hosted somewhere, which is a question of licences for an upstream repository.

## What it found so far

Making two implementations agree turned up two faults in trjitt, both fixed with a test that fails without the fix:

- its simulation engine numbered the accounts of a version 0 message table by table. Solana numbers the writable ones of all tables first. A transaction with two lookup tables ran on the wrong accounts;
- its interpreter refused a store that native code allowed, behind the directly mapped part of the input.

## Next, if there is interest

1. Agree on the mix, ideally by fitting it to a recorded crash.
2. Review the [proposed rules](../scripts/complected-defi-race/upstream/RULES.md), freeze the engines, draw fresh seeds and race the closed sets. Both sets above are open development data.
