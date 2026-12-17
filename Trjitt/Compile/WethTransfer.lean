import Trjitt.Lcnf.ReflectDef

/-!
# A token transfer between two 256-bit balances, as a Lean definition

`wethTransfer` is the `transfer(dst, wad)` path of WETH9 restated for
Solana's account model: balances are 256-bit, as on Ethereum, and each lives
in the data of an account instead of a storage slot. It is an ordinary Lean
function of the address of the runtime's serialized input and the guest
memory, written in the form `#trjitt_reflect_def` reads (`UInt64` scalars,
`GuestMem.load` and `GuestMem.store`, `if`), so that the bytecode
`compileLcnfToSbpf` emits for it is related to this definition by a theorem.

## Accounts and instruction data

| account | role | data |
|---|---|---|
| 0 | the holder, a signer | none (`data_len = 0`) |
| 1 | the holder's balance, writable | 64 bytes: the holder's key, then the balance |
| 2 | the recipient's balance, writable | 64 bytes: the recipient's key, then the balance |

A balance is four little-endian 64-bit limbs, least significant first. The
instruction data is `wad` in the same form (32 bytes). Accounts 1 and 2 are
distinct (a repeated account is serialized as an index, which is rejected).

## The serialized input

The runtime passes one buffer (`serialize_parameters_aligned`): the number of
accounts, then per account a marker byte (255 unless it repeats an earlier
account), `is_signer`, `is_writable`, `executable`, four bytes of padding, the
key, the owner, the lamports, the data length, the data, 10240 spare bytes,
padding to a multiple of eight, and the rent epoch; then the length of the
instruction data, the data, and the program id. With the three data lengths
above the offsets from the start of the buffer are fixed:

| offset | field |
|---|---|
| 0 | number of accounts |
| 9 | account 0 `is_signer` |
| 16 | account 0 key (4 limbs) |
| 88 | account 0 data length |
| 10344 | account 1 marker |
| 10424 | account 1 data length |
| 10432 | account 1 data: holder key (4 limbs), balance at 10464 |
| 20744 | account 2 marker |
| 20824 | account 2 data length |
| 20832 | account 2 data: recipient key, balance at 20864 |
| 31144 | instruction data length |
| 31152 | `wad` (4 limbs) |

## What it does

It returns a nonzero code and changes nothing unless: there are three
accounts (1), account 0 signed (2) and has no data (3), accounts 1 and 2 are
not repeats (4, 6) and hold 64 bytes (5, 7), the instruction data is 32 bytes
(8), the key stored in account 1 is account 0's key (9), and the balance of
account 1 is at least `wad` (10). Otherwise it subtracts `wad` from the
balance of account 1, adds it to the balance of account 2 modulo `2^256`
(WETH9's unchecked addition), and returns zero. It does not check which
program owns accounts 1 and 2: the runtime refuses a transaction that changes
the data of an account the program does not own.

The comparison and both updates run limb by limb with a borrow or carry bit,
so at most six values are live at once and the code needs no stack.
-/

namespace Trjitt.Compile.Weth
open Trjitt.Sbpf Trjitt.Lcnf

def wethTransfer (inp : UInt64) (mem : GuestMem) : LcnfOutcome :=
  match mem.load .b8 (inp) with
  | none => .trap .accessViolation
  | some nAcc =>
  if nAcc != 3 then .abort 1 mem else
  match mem.load .b1 (inp + 9) with
  | none => .trap .accessViolation
  | some signer =>
  if signer == 0 then .abort 2 mem else
  match mem.load .b8 (inp + 88) with
  | none => .trap .accessViolation
  | some len0 =>
  if len0 != 0 then .abort 3 mem else
  match mem.load .b1 (inp + 10344) with
  | none => .trap .accessViolation
  | some dup1 =>
  if dup1 != 255 then .abort 4 mem else
  match mem.load .b8 (inp + 10424) with
  | none => .trap .accessViolation
  | some len1 =>
  if len1 != 64 then .abort 5 mem else
  match mem.load .b1 (inp + 20744) with
  | none => .trap .accessViolation
  | some dup2 =>
  if dup2 != 255 then .abort 6 mem else
  match mem.load .b8 (inp + 20824) with
  | none => .trap .accessViolation
  | some len2 =>
  if len2 != 64 then .abort 7 mem else
  match mem.load .b8 (inp + 31144) with
  | none => .trap .accessViolation
  | some ixLen =>
  if ixLen != 32 then .abort 8 mem else
  match mem.load .b8 (inp + 16) with
  | none => .trap .accessViolation
  | some k0 =>
  match mem.load .b8 (inp + 10432) with
  | none => .trap .accessViolation
  | some o0 =>
  if k0 != o0 then .abort 9 mem else
  match mem.load .b8 (inp + 24) with
  | none => .trap .accessViolation
  | some k1 =>
  match mem.load .b8 (inp + 10440) with
  | none => .trap .accessViolation
  | some o1 =>
  if k1 != o1 then .abort 9 mem else
  match mem.load .b8 (inp + 32) with
  | none => .trap .accessViolation
  | some k2 =>
  match mem.load .b8 (inp + 10448) with
  | none => .trap .accessViolation
  | some o2 =>
  if k2 != o2 then .abort 9 mem else
  match mem.load .b8 (inp + 40) with
  | none => .trap .accessViolation
  | some k3 =>
  match mem.load .b8 (inp + 10456) with
  | none => .trap .accessViolation
  | some o3 =>
  if k3 != o3 then .abort 9 mem else
  match mem.load .b8 (inp + 10464) with
  | none => .trap .accessViolation
  | some a0 =>
  match mem.load .b8 (inp + 31152) with
  | none => .trap .accessViolation
  | some w0 =>
  let b0 : UInt64 := if a0 < w0 then 1 else 0
  match mem.load .b8 (inp + 10472) with
  | none => .trap .accessViolation
  | some a1 =>
  match mem.load .b8 (inp + 31160) with
  | none => .trap .accessViolation
  | some w1 =>
  let t1 := a1 - w1
  let b1 : UInt64 := (if a1 < w1 then 1 else 0) ||| (if t1 < b0 then 1 else 0)
  match mem.load .b8 (inp + 10480) with
  | none => .trap .accessViolation
  | some a2 =>
  match mem.load .b8 (inp + 31168) with
  | none => .trap .accessViolation
  | some w2 =>
  let t2 := a2 - w2
  let b2 : UInt64 := (if a2 < w2 then 1 else 0) ||| (if t2 < b1 then 1 else 0)
  match mem.load .b8 (inp + 10488) with
  | none => .trap .accessViolation
  | some a3 =>
  match mem.load .b8 (inp + 31176) with
  | none => .trap .accessViolation
  | some w3 =>
  let t3 := a3 - w3
  let b3 : UInt64 := (if a3 < w3 then 1 else 0) ||| (if t3 < b2 then 1 else 0)
  if b3 != 0 then .abort 10 mem else
  match mem.load .b8 (inp + 10464) with
  | none => .trap .accessViolation
  | some x0 =>
  match mem.load .b8 (inp + 31152) with
  | none => .trap .accessViolation
  | some v0 =>
  let c0 : UInt64 := if x0 < v0 then 1 else 0
  match mem.store .b8 (inp + 10464) (x0 - v0) with
  | none => .trap .accessViolation
  | some m1 =>
  match m1.load .b8 (inp + 10472) with
  | none => .trap .accessViolation
  | some x1 =>
  match m1.load .b8 (inp + 31160) with
  | none => .trap .accessViolation
  | some v1 =>
  let u1 := x1 - v1
  let c1 : UInt64 := (if x1 < v1 then 1 else 0) ||| (if u1 < c0 then 1 else 0)
  match m1.store .b8 (inp + 10472) (u1 - c0) with
  | none => .trap .accessViolation
  | some m2 =>
  match m2.load .b8 (inp + 10480) with
  | none => .trap .accessViolation
  | some x2 =>
  match m2.load .b8 (inp + 31168) with
  | none => .trap .accessViolation
  | some v2 =>
  let u2 := x2 - v2
  let c2 : UInt64 := (if x2 < v2 then 1 else 0) ||| (if u2 < c1 then 1 else 0)
  match m2.store .b8 (inp + 10480) (u2 - c1) with
  | none => .trap .accessViolation
  | some m3 =>
  match m3.load .b8 (inp + 10488) with
  | none => .trap .accessViolation
  | some x3 =>
  match m3.load .b8 (inp + 31176) with
  | none => .trap .accessViolation
  | some v3 =>
  let u3 := x3 - v3
  match m3.store .b8 (inp + 10488) (u3 - c2) with
  | none => .trap .accessViolation
  | some m4 =>
  match m4.load .b8 (inp + 20864) with
  | none => .trap .accessViolation
  | some y0 =>
  match m4.load .b8 (inp + 31152) with
  | none => .trap .accessViolation
  | some z0 =>
  let s0 := y0 + z0
  let e0 : UInt64 := if s0 < y0 then 1 else 0
  match m4.store .b8 (inp + 20864) (s0) with
  | none => .trap .accessViolation
  | some m5 =>
  match m5.load .b8 (inp + 20872) with
  | none => .trap .accessViolation
  | some y1 =>
  match m5.load .b8 (inp + 31160) with
  | none => .trap .accessViolation
  | some z1 =>
  let p1 := y1 + z1
  let s1 := p1 + e0
  let e1 : UInt64 := (if p1 < y1 then 1 else 0) ||| (if s1 < p1 then 1 else 0)
  match m5.store .b8 (inp + 20872) (s1) with
  | none => .trap .accessViolation
  | some m6 =>
  match m6.load .b8 (inp + 20880) with
  | none => .trap .accessViolation
  | some y2 =>
  match m6.load .b8 (inp + 31168) with
  | none => .trap .accessViolation
  | some z2 =>
  let p2 := y2 + z2
  let s2 := p2 + e1
  let e2 : UInt64 := (if p2 < y2 then 1 else 0) ||| (if s2 < p2 then 1 else 0)
  match m6.store .b8 (inp + 20880) (s2) with
  | none => .trap .accessViolation
  | some m7 =>
  match m7.load .b8 (inp + 20888) with
  | none => .trap .accessViolation
  | some y3 =>
  match m7.load .b8 (inp + 31176) with
  | none => .trap .accessViolation
  | some z3 =>
  let p3 := y3 + z3
  let s3 := p3 + e2
  match m7.store .b8 (inp + 20888) (s3) with
  | none => .trap .accessViolation
  | some m8 =>
  .ok 0 m8

/-! `wethTransferLcnf` is `wethTransfer` as an LCNF function; `wethTransferLcnf_eq_lean_def`
states that for every input address, memory and `fuel ≥ 181` its evaluation is
`wethTransfer inp mem`, and `wethTransferLcnf_ne_outOfFuel` that it does not run out of fuel. -/
#trjitt_reflect_def wethTransfer as wethTransferLcnf

#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_qtt_linear
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_eq_lean_def
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_ne_outOfFuel
#trjitt_verify_axioms Trjitt.Compile.Weth.wethTransferLcnf_erased_and_imp_eq_lean_def

end Trjitt.Compile.Weth
