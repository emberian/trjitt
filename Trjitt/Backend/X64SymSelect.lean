import Trjitt.Backend.X64SymFork

/-!
# The code of `csel64` and `boolCset64`

The comparison is any condition over two registers, or over a register and an immediate.
-/

namespace Trjitt.Backend.X64SymRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimLatch

theorem regOk {r : Sbpf.Reg} (h : r.toNat < 11) : r.toNat < 10 ∨ r = 10 := by
  by_cases h' : r.toNat < 10
  · exact .inl h'
  · exact .inr (UInt8.toNat_inj.mp (by show _ = 10; omega))

theorem bv_ite (c : Bool) (x y : UInt64) : (if c then x.toBitVec else y.toBitVec) = (if c then x else y).toBitVec := by cases c <;> rfl

section
variable (prof : Profile) (vm : VmState) (ct ca : UInt8) (a0 a1 : UInt32)

/-- The comparison both macros make: of `l` with the immediate `a1` or with `r`. -/
def macroCmp (b : CodeBuf) (l r : Sbpf.Reg) (a0 a1 : UInt32) : CodeBuf :=
  if ((a0 >>> 8) &&& 1) == 1 then emitX64Cmp64Imm b (jmpCondOfU8 a0.toUInt8) l (Int32.ofUInt32 a1) else emitX64Cmp64Reg b (jmpCondOfU8 a0.toUInt8) l r

/-- The operand it loads. -/
def macroRho (l r : Sbpf.Reg) (a0 : UInt32) : Sbpf.Reg := if ((a0 >>> 8) &&& 1) == 1 then l else cmpRho l r

theorem macroRho_lt {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ r.toNat < 11) : (macroRho l r a0).toNat < 11 := by
  unfold macroRho cmpRho
  split
  · exact hl
  · rename_i h; split
    · exact hr.resolve_left (by simpa using h)
    · exact hl

theorem macroCmp_cond (b : CodeBuf) {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ r.toNat < 11) :
    CondBuf prof vm b (macroCmp b l r a0 a1) (macroRho l r a0) (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (csetTaken vm l r a0 a1) := by
  rw [csetTaken_eq]
  unfold macroCmp macroRho
  by_cases h : (((a0 >>> 8) &&& 1) == 1) = true
  · simp only [h, ↓reduceIte]; exact condBuf_cmp64Imm prof vm b _ _ _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact condBuf_cmp64Reg prof vm b _ (regOk hl) (regOk (hr.resolve_left (by simpa using h)))

/-- The host behind it. -/
theorem macroCmp_run {G0 : Gprs} (b : CodeBuf) (H : Holds vm G0) {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ r.toNat < 11) :
    ∃ G', Sym prof (vm.getReg 10) G0 b (macroCmp b l r a0 a1) G' (Verdict (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (csetTaken vm l r a0 a1)) ∧
      ∀ q, q ≠ rax → G'.get q = G0.get q :=
  Sym.cond .start true_stable H (macroRho_lt a0 hl hr) (macroCmp_cond prof vm a0 a1 b hl hr)

theorem invert_verdict {cc : X64Cond} {t : Bool} {f : Rflags} (h : Verdict cc t f) : f.cond (invertCond cc).code = !t := by
  rw [rflags_cond_invertCond]; exact congrArg (!·) h

variable (d : Fin 10)

theorem pays_cset {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ r.toNat < 11) (r3 : UInt8) :
    Pays prof vm (fun b => (emitX64MacroStraightLine b .boolCset64 ct ca d.val.toUInt8 l r r3 a0 a1).1) d
      (if (csetTaken vm l r a0 a1 != (((a0 >>> 16) &&& 1) == 1)) then 1 else 0) ct ca (csetTaken vm l r a0 a1) := fun b G0 H => by
  obtain ⟨G1, S1, k1⟩ := macroCmp_run prof vm a0 a1 b H hl hr
  have hset : ∀ f, Verdict (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (csetTaken vm l r a0 a1) f →
      f.cond (if ((a0 >>> 16) &&& 1) == 1 then invertCond (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) else jmpCondToX64 (jmpCondOfU8 a0.toUInt8)).code =
        (csetTaken vm l r a0 a1 != (((a0 >>> 16) &&& 1) == 1)) := fun f hf => by
    cases ((a0 >>> 16) &&& 1) == 1 with
    | true => simp only [↓reduceIte, invert_verdict hf, Bool.bne_true]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_false]; exact hf
  have S2 := (S1.setcc (verdict_stable _ _) (hot_host d) hset).movzx8 (S := hostReg d) (verdict_stable _ _) (hot_host d)
  refine pays_end S2 (verdict_stable _ _) (fun f hf => hf) ?_ ?_ fun q hq hn => ?_
  · dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
    rfl
  · rw [gprs_get_set_self, gprs_get_set_self]
    rw [BitVec.setWidth_or, BitVec.setWidth_and, show (BitVec.ofNat 64 0xFFFFFFFFFFFFFF00).setWidth 8 = 0#8 by decide, BitVec.and_zero, BitVec.zero_or]
    cases (csetTaken vm l r a0 a1 != (((a0 >>> 16) &&& 1) == 1)) <;> decide
  · rw [gprs_get_set_ne _ (Ne.symm hq), gprs_get_set_ne _ (Ne.symm hq), k1 q (fun h => hn (.inl h))]

theorem pays_csel {l t f : Sbpf.Reg} (hl : l.toNat < 11) (hr : ((a0 >>> 8) &&& 1) = 1 ∨ (a0 >>> 16).toUInt8.toNat < 11) (ht : t.toNat < 11) (hf : f.toNat < 11) :
    Pays prof vm (fun b => (emitX64MacroStraightLine b .csel64 ct ca d.val.toUInt8 l t f a0 a1).1) d
      (if cselTaken vm l a0 a1 then vm.getReg t else vm.getReg f) ct ca (cselTaken vm l a0 a1) := fun b G0 H => by
  obtain ⟨G1, S1, k1⟩ := macroCmp_run prof vm a0 a1 b H hl hr
  have ec : csetTaken vm l (a0 >>> 16).toUInt8 a0 a1 = cselTaken vm l a0 a1 := by rw [csetTaken_eq, cselTaken_eq]
  rw [ec] at S1
  have H1 : Holds vm G1 := fun i => (k1 _ (hostReg_ne_rax i)).trans (H i)
  have hv := verdict_stable (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (cselTaken vm l a0 a1)
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  change ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emitX64MacroCuRefund (if d.val.toUInt8 == t then
      emitCmovcc64rr (resolveGuestSrc (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) f rax).1 (invertCond (jmpCondToX64 (jmpCondOfU8 a0.toUInt8))) (hostReg d) (resolveGuestSrc (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) f rax).2
    else if d.val.toUInt8 == f then
      emitCmovcc64rr (resolveGuestSrc (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) t rax).1 (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (hostReg d) (resolveGuestSrc (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) t rax).2
    else
      emitCmovcc64rr (resolveGuestSrc (emitLoadGuestReg (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) (hostReg d) f) t rax).1 (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (hostReg d)
        (resolveGuestSrc (emitLoadGuestReg (macroCmp b l (a0 >>> 16).toUInt8 a0 a1) (hostReg d) f) t rax).2) rax (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) ct ca) G Φ ∧ _
  generalize macroCmp b l (a0 >>> 16).toUInt8 a0 a1 = b1 at S1 ⊢
  cases e1 : d.val.toUInt8 == t with
  | true =>
    obtain rfl := dst_eq e1
    simp only [↓reduceIte]
    obtain ⟨G2, S2, j1, j2, -⟩ := S1.src hv (fun h => H1.at h) hf hot_rax
    obtain ⟨G3, S3, k3⟩ := S2.cmov (S := (resolveGuestSrc b1 f rax).2) hv (hot_host d) (fun _ h => invert_verdict h)
    refine pays_end S3 hv (fun _ h => h) rfl ?_ fun q hq hn => ?_
    · rw [k3, ite_eq_left rfl, j1, j2 _ (hostReg_ne_rax d), H1 d, bv_ite]; cases cselTaken vm l a0 a1 <;> rfl
    · rw [k3, ite_eq_right (Ne.symm hq), j2 q (fun h => hn (.inl h)), k1 q (fun h => hn (.inl h))]
  | false =>
    cases e2 : d.val.toUInt8 == f with
    | true =>
      obtain rfl := dst_eq e2
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨G2, S2, j1, j2, -⟩ := S1.src hv (fun h => H1.at h) ht hot_rax
      obtain ⟨G3, S3, k3⟩ := S2.cmov (S := (resolveGuestSrc b1 t rax).2) hv (hot_host d) (fun _ h => h)
      refine pays_end S3 hv (fun _ h => h) rfl ?_ fun q hq hn => ?_
      · rw [k3, ite_eq_left rfl, j1, j2 _ (hostReg_ne_rax d), H1 d, bv_ite]
      · rw [k3, ite_eq_right (Ne.symm hq), j2 q (fun h => hn (.inl h)), k1 q (fun h => hn (.inl h))]
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨G2, S2, i1⟩ := S1.load (D := hostReg d) hv (fun h => H1.at h) hf (hot_host d)
      obtain ⟨G3, S3, j1, j2, -⟩ := S2.src hv (r := t) (fun h => by rw [i1, ite_eq_right (dst_ne e1 h), H1.at h]) ht hot_rax
      obtain ⟨G4, S4, k3⟩ := S3.cmov (S := (resolveGuestSrc (emitLoadGuestReg b1 (hostReg d) f) t rax).2) hv (hot_host d) (fun _ h => h)
      refine pays_end S4 hv (fun _ h => h) rfl ?_ fun q hq hn => ?_
      · rw [k3, ite_eq_left rfl, j1, j2 _ (hostReg_ne_rax d), i1, ite_eq_left rfl, bv_ite]
      · rw [k3, ite_eq_right (Ne.symm hq), j2 q (fun h => hn (.inl h)), i1, ite_eq_right (Ne.symm hq), k1 q (fun h => hn (.inl h))]

end

#trjitt_verify_axioms pays_cset
#trjitt_verify_axioms pays_csel

end Trjitt.Backend.X64SymRun
