import Trjitt.Backend.Simd8Select
import Trjitt.Backend.BitVecBridges
import Trjitt.AxiomGate

/-!
# Soundness of the 8-lane lane-operation selection (`Trjitt.Backend.Simd8SelectSound`)

For the lane operations `Trjitt.Backend.Simd8Select` selects (the lists the emitter encodes):

* in a lane whose mask bit is set, the operations selected for a 64-bit ALU instruction leave
  `evalAlu64` of the operands in the destination register (`alu64Sel_active`) and change no
  other guest register (`alu64Sel_frame`); likewise `evalEndian` (`endianSel_active`,
  `endianSel_frame`);
* in a lane whose mask bit is clear they change no guest register (`alu64Sel_inactive`,
  `endianSel_inactive`);
* the predicate selected for a 64-bit branch is `evalJcc64` (`jccSel_eval64`);
* eight lanes run under an opmask are eight independent machines (`alu64_lanes8`).

Guest registers are vector registers `0..15` (`r0..r10` and the compute meter are `0..11`); the
selection's scratch registers are `16` and `17`.

Not proved here: the 32-bit selections (`alu32Sel`, the 32-bit `jccSel`), that the processor's
instructions behave as `LOp.eval` and `LCmp.eval` say, that the encoder's bytes are those
instructions (compared with `llvm-mc` by `tests/avx512_encoder_llvm_mc.py`), and everything
outside ALU and branch predicates: memory, control transfer, compute metering and the runtime.
`tests/simd8_conformance.c` tests all of those against scalar trjitt.
-/

namespace Trjitt.Backend.Simd8Select

open Trjitt Trjitt.Sbpf

/-- The constant vectors hold their constants in this lane. -/
structure ConstsOk (st : Lane) : Prop where
  h63  : st z63 = 63
  hM16 : st zM16 = 0xFFFF
  hM32 : st zM32 = 0xFFFFFFFF

/-- A register operand is a guest register. -/
def LSrc.Guest : LSrc → Prop
  | .reg z => z < 16
  | .const _ => True

@[simp] theorem Lane.set_same (st : Lane) (r : Nat) (v : UInt64) : st.set r v r = v := by
  simp [Lane.set]

theorem Lane.set_ne (st : Lane) {r i : Nat} (v : UInt64) (h : i ≠ r) : st.set r v i = st i := by
  simp [Lane.set, h]

/-! ## Arithmetic facts -/

theorem and63_lt (x : UInt64) : (x &&& 63) < 64 := by
  rw [UInt64.lt_iff_toNat_lt, Trjitt.Backend.BitVecBridges.uint64_and63_eq_cl_mod64]
  exact Nat.mod_lt _ (by decide)

theorem and31_lt (x : UInt64) : (x &&& 31) < 64 := by
  rw [UInt64.lt_iff_toNat_lt, Trjitt.Backend.BitVecBridges.uint64_and31_eq_cl_mod32]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem and63_toNat_lt (x : UInt64) : (x &&& 63).toNat < 64 := by
  rw [Trjitt.Backend.BitVecBridges.uint64_and63_eq_cl_mod64]
  exact Nat.mod_lt _ (by decide)

theorem toNat_toUInt64 (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat

theorem arsh64_and63 (a b : UInt64) : arsh64 a (b &&& 63) = arsh64 a b := by
  have h : (b &&& 63) &&& 63 = b &&& 63 := by
    rw [UInt64.and_assoc]
    rfl
  unfold arsh64
  rw [h]

theorem shl32_zext (b : UInt64) : (b &&& 0xFFFFFFFF) <<< (32 : UInt64) = b <<< (32 : UInt64) := by
  trjitt_bv_arith

/-! ## 64-bit ALU -/

/-- Unfolds a selected list on a lane. -/
macro "lane_simp" : tactic =>
  `(tactic| simp only [run, List.foldl, LOp.eval, LSrc.val, LBin.eval, LSh.eval, Lane.set,
      Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, zT0, zT1, z63, zM16, zM32])

theorem alu64Sel_active (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (hd : d < 16) (hr : rhs.Guest) (hc : ConstsOk st)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    evalAlu64 ver op isImm (st d) (rhs.val st) = some (run true st ops d) := by
  have h63 := hc.h63
  simp only [z63] at h63
  have hd16 : d ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h
  case add | mul | or | and | xor =>
    cases h; lane_simp; simp [evalAlu64]
  case sub =>
    split at h
    · rename_i hsw
      cases rhs with
      | const c => cases h; lane_simp; simp [evalAlu64, hsw, hd16]
      | reg z => cases h; lane_simp; simp [evalAlu64, hsw]
    · rename_i hsw
      cases h; lane_simp; simp [evalAlu64, hsw]
  case lsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64]
      omega
    | reg z =>
      have hz : z < 16 := hr
      have hz16 : z ≠ 16 := by omega
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt]
  case rsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64]
      omega
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt]
  case arsh =>
    cases rhs with
    | const c =>
      have hle : c.toNat &&& 63 ≤ 63 := Nat.and_le_right
      cases h; lane_simp
      simp [evalAlu64, arsh64_and63]
      omega
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, hd16, h63, and63_lt, arsh64_and63]
  case neg =>
    cases h; lane_simp; simp [evalAlu64, hd16]
  case mov =>
    cases h; lane_simp; simp [evalAlu64]
  case hor64 =>
    cases rhs with
    | const c => cases h; lane_simp; simp [evalAlu64, zext32]
    | reg z =>
      cases h; lane_simp
      simp [evalAlu64, zext32, hd16, shl32_zext]
  all_goals cases h

/-- No guest register other than the destination changes in an active lane. -/
theorem alu64Sel_frame (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (act : Bool) (r : Nat) (hr16 : r < 16) (hrd : r ≠ d)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    run act st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try cases h) <;>
    cases act <;> lane_simp <;> simp [hr0, hrd]

/-- No guest register changes in a lane whose mask bit is clear. -/
theorem alu64Sel_inactive (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (r : Nat) (hr16 : r < 16)
    (h : alu64Sel ver op d rhs isImm = some ops) :
    run false st ops r = st r := by
  have hr0 : r ≠ 16 := by omega
  cases op <;> simp only [alu64Sel] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try cases h) <;>
    lane_simp <;> simp [hr0]

/-! ## Endianness -/

theorem endianSel_active (kind : EndianKind) (d : Nat) (st : Lane) (hc : ConstsOk st) :
    run true st (endianSel kind d) d = evalEndian kind (st d) := by
  have h16 := hc.hM16
  have h32 := hc.hM32
  simp only [zM16, zM32] at h16 h32
  cases kind <;> simp only [endianSel] <;> lane_simp <;>
    simp [evalEndian, bswapVal, h16, h32, run]

theorem endianSel_frame (kind : EndianKind) (d : Nat) (st : Lane) (act : Bool) (r : Nat)
    (hrd : r ≠ d) : run act st (endianSel kind d) r = st r := by
  cases kind <;> cases act <;> simp only [endianSel] <;> lane_simp <;> simp [hrd, run]

theorem endianSel_inactive (kind : EndianKind) (d : Nat) (st : Lane) (r : Nat) :
    run false st (endianSel kind d) r = st r := by
  cases kind <;> simp only [endianSel] <;> lane_simp <;> simp [run]

/-! ## 64-bit branch predicates -/

theorem jccSel_eval64 (c : JmpCond) (d : Nat) (rhs : LSrc) (st : Lane) :
    (jccSel true c d rhs).eval st = evalJcc64 c (st d) (rhs.val st) := by
  cases c <;> simp [jccSel, JccSel.eval, run, condCmp, LCmp.eval, evalJcc64]

/-! ## 32-bit ALU and branch predicates

Proved for the operations whose 32-bit result is an extension of the 64-bit operation's low
half without further shifting: `add`, `sub`, `or`, `and`, `xor`, `neg`, `mov`. -/

theorem and_m32 (x : UInt64) : x &&& 0xFFFFFFFF = x.toUInt32.toUInt64 := by
  trjitt_bv_arith

theorem sext_shl_sra (x : UInt64) :
    arsh64 (x <<< (32 : UInt64)) 32 = sext32To64 (Int32.ofUInt32 x.toUInt32) := by
  have h := Trjitt.Backend.BitVecBridges.sbpf_sext32_eq_shl32_arsh32 x
  have h32m : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  have h32 : sext32To64 32 = (32 : UInt64) := by decide
  rw [h32m, h32] at h
  exact h

/-- The 32-bit operations covered by `alu32Sel_active`. -/
def Alu32Proved : AluOp → Prop
  | .add | .sub | .or | .and | .xor | .neg | .mov => True
  | _ => False

theorem alu32Sel_active (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (st : Lane) (hd : d < 16) (hr : rhs.Guest) (hc : ConstsOk st)
    (hop : Alu32Proved op) (h : alu32Sel ver op d rhs isImm = some ops) :
    evalAlu32 ver op isImm (st d) (rhs.val st) = some (run true st ops d) := by
  have hM32 := hc.hM32
  simp only [zM32] at hM32
  have hd16 : d ≠ 16 := by omega
  have hd17 : d ≠ 17 := by omega
  have h32 : (32 : Nat).toUInt64 = (32 : UInt64) := rfl
  cases op <;> simp only [Alu32Proved] at hop <;> cases ver <;> cases isImm <;> cases rhs <;>
    simp only [alu32Sel, ext32, Version.explicitSignExt, Version.swapSubImm, Version.enablePqr,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;>
    subst h <;> lane_simp <;>
    simp [evalAlu32, Version.explicitSignExt, Version.swapSubImm, hd16, hd17, hM32, h32,
      sext_shl_sra, and_m32]

/-- The predicate selected for a 32-bit branch on equality or unsigned order. -/
theorem jccSel_eval32_eq (d : Nat) (rhs : LSrc) (st : Lane) (hd : d < 16) (hr : rhs.Guest) :
    (jccSel false .eq d rhs).eval st = evalJcc32 .eq (st d) (rhs.val st) := by
  have h32 : (32 : Nat).toUInt64 = (32 : UInt64) := rfl
  have key : ∀ a b : UInt64, (a <<< (32 : UInt64) == b <<< (32 : UInt64)) = (a.toUInt32 == b.toUInt32) := by
    intro a b; trjitt_bv_arith
  have hd16 : d ≠ 16 := by omega
  cases rhs with
  | const v =>
    simp [jccSel, JccSel.eval, run, LOp.eval, LSh.eval, Lane.set, LSrc.val, condCmp, LCmp.eval,
      evalJcc32, zT0, h32, key]
  | reg z =>
    have hz : z < 16 := hr
    have hz16 : z ≠ 16 := by omega
    simp [jccSel, JccSel.eval, run, LOp.eval, LSh.eval, Lane.set, LSrc.val, condCmp, LCmp.eval,
      evalJcc32, zT0, zT1, h32, key, hz16]

/-! ## Eight lanes -/

/-- Eight lanes of vector registers. -/
abbrev Lanes8 := Fin 8 → Lane

/-- A selected list applied to all lanes under opmask `k`. -/
def run8 (k : Fin 8 → Bool) (s : Lanes8) (ops : List LOp) : Lanes8 := fun i => run (k i) (s i) ops

/-- Under an opmask, the lanes are eight independent machines: a lane in the mask gets the sBPF
    result in the destination and keeps its other guest registers; a lane outside the mask keeps
    all of them. -/
theorem alu64_lanes8 (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (k : Fin 8 → Bool) (s : Lanes8) (hd : d < 16) (hr : rhs.Guest)
    (hc : ∀ i, ConstsOk (s i)) (h : alu64Sel ver op d rhs isImm = some ops) (i : Fin 8) :
    (k i = true →
      evalAlu64 ver op isImm (s i d) (rhs.val (s i)) = some (run8 k s ops i d) ∧
      ∀ r, r < 16 → r ≠ d → run8 k s ops i r = s i r) ∧
    (k i = false → ∀ r, r < 16 → run8 k s ops i r = s i r) := by
  constructor
  · intro hk
    simp only [run8, hk]
    exact ⟨alu64Sel_active ver op d rhs isImm ops (s i) hd hr (hc i) h,
      fun r hr16 hrd => alu64Sel_frame ver op d rhs isImm ops (s i) true r hr16 hrd h⟩
  · intro hk r hr16
    simp only [run8, hk]
    exact alu64Sel_inactive ver op d rhs isImm ops (s i) r hr16 h

#trjitt_verify_axioms alu64Sel_active
#trjitt_verify_axioms alu64Sel_frame
#trjitt_verify_axioms alu64Sel_inactive
#trjitt_verify_axioms endianSel_active
#trjitt_verify_axioms endianSel_inactive
#trjitt_verify_axioms jccSel_eval64
#trjitt_verify_axioms alu64_lanes8
#trjitt_verify_axioms alu32Sel_active
#trjitt_verify_axioms jccSel_eval32_eq

end Trjitt.Backend.Simd8Select
