# Static contract analysis census

Tooling behind the census in `docs/static-contract-analysis.md`. It works on a recorded block
in the `block-replay` record format (`elf/<program>.so`, `order.txt`, `tx<N>/run-<I>.bin`).

```sh
# 1. one exemplar shape file per distinct (program, discriminator width, call shape)
python3 -I extract.py RECORDS shapes/
# 2. run trjitt-analyze over every shape (writes census.tsv and foot/<shape>.foot)
python3 -I census.py RECORDS shapes/ .lake/build/bin/trjitt-analyze census.tsv 1
# 3. per-program table, and refusal reasons
python3 -I table.py census.tsv
python3 -I agg.py census.tsv
# 4. confront every certified summary with the recorded execution of each call it covers
python3 -I validate.py RECORDS census.tsv foot/ 1
```

`extract.py` flattens the recorded input regions into one buffer at their recorded offsets and
derives the markers from the serialized layout: keys, owners, lamports, account data and the
instruction bytes after the discriminator vary per call; everything else is fixed.
`validate.py` executes nothing. For each covered call it checks the recorded exit status, the
compute units used against `max_cu`, that every syscall made is a modeled one, and that every
byte that differs between the recorded initial and final input lies in the write footprint.
Extra syscall hashes to accept as modeled are passed as trailing hexadecimal arguments.
