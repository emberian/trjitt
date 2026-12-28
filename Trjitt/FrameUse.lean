import Trjitt.AxiomGate
import Trjitt.Sbpf

/-!
# What a program asks of the stack before entry (`Trjitt.FrameUse`)

Native code for the fixed-frame versions v0 and v3 reaches `[r10 + off]` with no bounds check.
`Trjitt.Ir.frameAccess_in_stack` proves those accesses stay in the stack when it covers every
frame (`Trjitt.Ir.StackCovers`). `frameUse` tells the host entry points what "every frame" is for
one program, so a leaf program can still run on a one-frame stack.
-/

namespace Trjitt.FrameUse

open Trjitt.Sbpf

/-- Some instruction names `r10`, so frame-relative accesses are possible. -/
def usesFrame : UInt32 := 1
/-- Some instruction calls inside the program, so frames below the entry frame are possible. -/
def callsInside : UInt32 := 2

/-- One pass over `text`. `anyCall` counts every `call` as internal: the host passes it when a
    function registry may turn a hash into an internal call. The second slot of `lddw` has a zero
    opcode and zero registers. -/
def scan (text : ByteArray) (anyCall : Bool) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let opc := text.get! off
    let regs := text.get! (off + 1)
    let acc := if regs &&& 15 == 10 || regs >>> 4 == 10 then acc ||| usesFrame else acc
    let acc :=
      if opc == 0x8d || (opc == 0x85 && (anyCall || regs >>> 4 == 1)) then acc ||| callsInside
      else acc
    if acc == usesFrame ||| callsInside then acc else scan text anyCall rem (off + 8) acc

private theorem pred_words {n : UInt32} (h : ¬ n = 0) : (n - 1).toNat = n.toNat - 1 ∧ n.toNat ≠ 0 := by
  have z : n.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  have one : (1 : UInt32).toNat = 1 := rfl
  exact ⟨UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), z⟩

/-- `scan` with its place and its count in machine words. -/
private def scanWords (text : ByteArray) (anyCall : Bool) (rem off acc : UInt32) : UInt32 :=
  if h : rem = 0 then acc else
    let opc := text.get! off.toNat
    let regs := text.get! (off + 1).toNat
    let acc := if regs &&& 15 == 10 || regs >>> 4 == 10 then acc ||| usesFrame else acc
    let acc :=
      if opc == 0x8d || (opc == 0x85 && (anyCall || regs >>> 4 == 1)) then acc ||| callsInside
      else acc
    if acc == usesFrame ||| callsInside then acc else scanWords text anyCall (rem - 1) (off + 8) acc
termination_by rem.toNat
decreasing_by have := pred_words h; omega

private def scanFast (text : ByteArray) (anyCall : Bool) (rem off : Nat) (acc : UInt32) : UInt32 :=
  if off + 8 * rem < 4294967296 then scanWords text anyCall rem.toUInt32 off.toUInt32 acc else scan text anyCall rem off acc

private theorem scanWords_eq (text : ByteArray) (anyCall : Bool) : ∀ n (rem off acc : UInt32), rem.toNat = n →
    off.toNat + 8 * n < 4294967296 → scanWords text anyCall rem off acc = scan text anyCall n off.toNat acc
  | 0, rem, off, acc, hn, _ => by
    rw [scanWords, dite_eq_left (UInt32.toNat_inj.mp hn), scan]
  | n + 1, rem, off, acc, hn, hs => by
    have nz : ¬ rem = 0 := fun e => by rw [e] at hn; exact absurd hn.symm (Nat.succ_ne_zero n)
    have a : (off + 1).toNat = off.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 1 < _; omega)
    rw [scanWords, dite_eq_right nz, scan]
    dsimp only
    rw [a]
    by_cases last : n = 0
    · subst last
      have one : rem - 1 = 0 := UInt32.toNat_inj.mp (by rw [(pred_words nz).1, hn]; rfl)
      rw [one, scanWords, dite_eq_left rfl, scan]
    · have b : (off + 8).toNat = off.toNat + 8 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 8 < _; omega)
      rw [scanWords_eq text anyCall n (rem - 1) (off + 8) _ (by rw [(pred_words nz).1]; omega) (by rw [b]; omega), b]

@[csimp] private theorem scan_eq_fast : @scan = @scanFast := by
  funext text anyCall rem off acc
  unfold scanFast
  split
  · have r : rem.toUInt32.toNat = rem := Nat.mod_eq_of_lt (by show _ < 4294967296; omega)
    have o : off.toUInt32.toNat = off := Nat.mod_eq_of_lt (by show _ < 4294967296; omega)
    rw [scanWords_eq text anyCall rem _ _ acc r (by rw [o]; omega), o]
  · rfl

#trjitt_verify_axioms scan_eq_fast

/-- 0 for v1 and v2, whose stack accesses are all checked. -/
def frameUse (ver : Version) (text : ByteArray) (anyCall : Bool := false) : UInt32 :=
  if ver.manualStackFrameBump then 0 else scan text anyCall (text.size / 8) 0 0

@[export trjitt_frame_use]
def frameUseCAbi (ver : UInt32) (text : ByteArray) (anyCall : UInt8) : UInt32 :=
  match Version.ofFlags ver with
  | none => 0
  | some v => frameUse v text (anyCall != 0)

end Trjitt.FrameUse
