# Rules for the Complected DeFi Race

## Question and inputs

Compare whole block replay on a generated stream of contended trades. Publish the generator, program digests, feature activations and the policy for drawing seeds before the race. Use the public 64-block seed for development only. A longer run of that seed is also development.

Freeze the binaries, compiler versions, settings, allocator, checker mode, machine topology and any learned files by SHA-256 before drawing the closed seeds. Publish two independently drawn seeds, use 512 consecutive blocks per seed, and keep both results. A repair requires a new freeze, disclosure of the change and a repeat for all contestants.

Use one sealed window per set. The stock serial Agave 4.5.1 recorder supplies expected bank hashes and transaction receipts. The one-hour parent hash check and independent reader must pass, including every signature. Compare every signed wire with the PoH fixture and the common receipt fields with both fixtures. No contestant may read the oracle, precompute from a seed or carry code or profiles from this generator. Publish any training data from other sources and include a control without training.

## Correctness

Judge every run. Require a zero exit status and agreement in ledger order on every bank hash and transaction. Keep failed transactions and charged fees. Report a difference with the slot, transaction index and both results. A wrong or incomplete run receives no speed figure. Report any program that Fang's checker refuses, including a fallback that agrees.

The shared Rust judge compares errors, fees, payer balances, units, log and inner-instruction digests, return data and loaded addresses. Emberdancer's current receipt judge compares error, instruction index and code, fee and units. It must report every transaction once, none missed and none different. Check its ordered bank hash digest against all rows of the window. Label its narrower receipt coverage beside any result. No claim of equal full receipts can be made from that check alone.

## Clock and reporting

The scripts in this directory run correctness checks only. A measured series needs a common clock from the first block read to the last bank hash check. Include decompression, PoH and signature verification, lookup resolution, compilation and checking, execution, commit, account hashing and bank freeze. Report parent loading, pack conversion, receipt judging and any outstanding work separately. Disclose differences in work inside the clock, including lookahead. Keep the serial recorder out of the parallel rankings.

Give each engine the same eight physical cores and their siblings. Fix any additional judge cores in advance. Start a fresh process with cold program caches and the same file cache policy each time. In ten rounds per set rotate and reverse the order. Keep all rounds and report interruptions and repeats. Publish raw results, median, range, peak memory and median within-round ratios to stock parallel Agave with 95% bootstrap intervals. Use the smaller ratio of the two closed sets in the headline. Report warm controls separately.

The race excludes network input, consensus, RPC indexing and snapshot creation. A result applies to these blocks and this clock.
