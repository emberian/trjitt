# Agave at the edges

67 instruction fixtures (Firedancer's `test-vectors` format, `protosol`), each one program and one compute budget: exact exhaustion, a system call without the units for it, the deepest call, targets of
`callx` outside the text, calls and entries that lead into the second slot of an `lddw`, texts without `exit`. sBPF v0 and v3. The effects are what Agave 4.5.1 computes: `generator/` runs its
conformance harness (`solana-svm` 4.5.1, feature `conformance`).

They are the specification's answers. Nothing here is taken from trjitt, and a fixture is changed only by running the generator again:

    git clone https://github.com/firedancer-io/test-vectors          # its stored fixtures are the control
    cd generator && cargo run --release --locked -- /path/to/test-vectors/stable/instr/fixtures/vm-programs ..

The generator first computes 61 of the stored fixtures again and prints how many come out the same (all 61, 41 of them compared byte for byte). Two conventions of the format are not in the crate: a
failed run without units left tells no account data, and field 7 of the effects holds the units a failure drained, on top of those the program had used. That field is what tells a fault at a call from one
an instruction later.

`tests/agave_edges.c` runs the programs in every mode and in the Lean semantics. Emberdancer's `test_sol_compat` runs the files as they are.
