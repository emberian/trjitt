import Trjitt.Decompile.Update

/-! Token-2022 balance updates. Symbolic transformers check the live
stack reads and the actual verified instructions at each cutpoint. -/
namespace Trjitt.Decompile.Token2022
open Sbpf Layout

/-- The four distinct headers in TransferChecked are source, mint,
destination and authority. All cursor advances use serialized lengths. -/
structure Fields where
  mint : Nat
  dest : Nat
  auth : Nat
  ix : Nat
  deriving Repr

def fields (b : ByteArray) : Fields :=
  let m := next b first
  let d := next b m
  let a := next b d
  ⟨m, d, a, next b a + 8⟩

abbrev src := amountField first
abbrev dst (f : Fields) := amountField f.dest
abbrev supply (f : Fields) := data f.mint + 36
def request (f : Fields) (b : ByteArray) := readU64LE b (f.ix + 1)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

#derive_update settle postBalances (f : Fields, b, fee)
  reads [request f b, readU64LE b src, base + UInt64.ofNat (data first),
    fee, request f b, fee, readU64LE b (dst f)]
  writes [src, dst f] until 31796 from [
  31775 "79a1d0fd00000000 79a398fd00000000 1f13000000000000 79a2b0fd00000000 7b32400000000000",
  31780 "b70900000e000000 79a288fd00000000 ad21800000000000 79a2d0fd00000000 79a188fd00000000",
  31785 "1f12000000000000 7963400000000000 bf31000000000000 0f21000000000000 b707000000000000",
  31790 "b702000001000000 ad31010000000000 b702000000000000 5702000001000000 5502750000000000",
  31795 "7b16400000000000"
]

#derive_update withhold postWithheld (pos : Nat, b, fee)
  reads [readU64LE b pos, fee] writes [pos] until 31918 from [
  31807 "7913000000000000 bf32000000000000 79a488fd00000000 0f42000000000000 b704000001000000",
  31812 "ad32010000000000 b704000000000000 b70300000e000000 5704000001000000 1504640000000000",
  31917 "7b21000000000000"
]

#trjitt_verify_axioms postBalances
#trjitt_verify_axioms postWithheld
end Trjitt.Decompile.Token2022
