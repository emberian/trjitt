import Trjitt.Backend.X64WinResolverCall
import Trjitt.Backend.X64OpSimWinGuard

/-!
# Steps and registers of the shared window probe

Three instructions the tracked-step kit lacked, the call of a helper from tracked code, and the four
registers the probe stub works with.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

open Trjitt.Backend.X64OpSimMem

open Trjitt.Backend.X64OpSimWinGuard (is_of_stateAt table_hit entryWord entryLen_le bv_beq tagOff)
open Trjitt.Backend.X64Adequacy (tblWords)

/-! ## 1. Instructions -/

namespace K
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `CMP r32, r32`. -/
theorem cmp32rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : X64Reg)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32rr .cmp a b)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (alu32rr .cmp a b).length), g, mem, vec,
        decide (((g.get a).setWidth 32).toNat < ((g.get b).setWidth 32).toNat),
        (g.get a).setWidth 32 == (g.get b).setWidth 32⟩) := by
  refine (step_cmp32rr prof s a b h.tf (by rw [h.rip]; exact hc)).mono fun s' hs => ?_
  obtain ⟨cf', zf', h'⟩ := is_of_stateAt h hs.base
  have hf := hs.flags
  dsimp only at hf
  rw [h.gpr] at hf
  rw [h.rip, addr_add_add, h.gpr] at h'
  have h1 : cf' = decide (((g.get a).setWidth 32).toNat < ((g.get b).setWidth 32).toNat) := by
    rw [← (show s'.cpu.rflags.cf = cf' from h'.cf), hf]
    simp [Rflags.arith, borrowSub, Bool.toNat]
  have h2 : zf' = ((g.get a).setWidth 32 == (g.get b).setWidth 32) := by
    rw [← (show s'.cpu.rflags.zf = zf' from h'.zf), hf]
    simp only [Rflags.arith]
    exact bitvec_sub_eq_zero_iff _ _
  rw [← h1, ← h2]
  exact h'

/-- `SHL r32, imm8`. The flags after it are not tracked. -/
theorem shl32imm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt8)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.shift32imm .shl dst imm)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.shift32imm .shl dst imm).length),
        g.set dst ((evalX64Shift .shl ((g.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64), mem,
        vec, cf', zf'⟩) := by
  refine (Trjitt.Backend.IndexedWinGuard.step_shift32imm_ac prof s .shl dst imm h.tf h.ac
    (by rw [h.rip]; exact hc)).mono fun s' hs => ?_
  have h' := is_of_stateAt h hs.base
  rwa [h.rip, addr_add_add, h.gpr] at h'

/-- `ADD r64, [base + disp]`. The flags after it are not tracked. -/
theorem add64rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Backend.X64EmitOps.add64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Backend.X64EmitOps.add64rm dst base disp).length),
        g.set dst (g.get dst + rd64 mem (Addr.add sp.base off)), mem, vec, cf', zf'⟩) := by
  refine (Trjitt.Backend.IndexedWinGuard.step_add64rm_ac prof s dst base disp sp off h.tf h.ac hperm hin
    (by rw [h.gpr]; exact hea) (by rw [h.rip]; exact hc)).mono fun s' hs => ?_
  have h' := is_of_stateAt h hs.base
  rw [h.rip, addr_add_add, h.gpr, h.mem] at h'
  exact h'

end K

/-- `CALL rel32`: a push of the return address and a jump. -/
theorem Run.call {prof : Profile} {X : Act} {s : State} {e : Addr} {k o : Nat} {g : Gprs}
    {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {vs : List (BitVec 64)}
    (hX : ActOk prof.feat X) (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ (o + 8) vs) (off : Int32)
    (kt : Nat) (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.callRel32 off))
    (hW : ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (hkt : Addr.add e (k + 5) + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨Addr.add e kt, g.set rsp (Addr.add X.stack.base o),
        wr64 mem (Addr.add X.stack.base o) (Addr.add e (k + 5)), vec, cf, zf⟩ o
      (Addr.add e (k + 5) :: vs)) := by
  have hfit := h.fit
  have hperm := h.perm (prof := prof) hX.write
  refine (K.callRel32 h.is off (k + 5) kt X.stack o (h.code c) hperm (by omega) h.sp hkt hcan rfl).mono
    fun s' hs => ?_
  refine ⟨hs, h.frame.wr64 _ _ hW,
    (gprs_get_set_self g rsp (Addr.add X.stack.base o) : (g.set rsp _).get rsp = _),
    by simp only [List.length_cons]; omega, ?_⟩
  intro i hi
  have hna := h.frame.noalias
  show rd64 (wr64 mem (Addr.add X.stack.base o) (Addr.add e (k + 5)))
    (Addr.add X.stack.base (o + 8 * i)) = (Addr.add e (k + 5) :: vs)[i]
  cases i with
  | zero =>
    have hnat := span_add_toNat hX.canon (i := o) (by omega)
    have hcan := hX.canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    rw [show o + 8 * 0 = o by omega,
      rd64_wr64_same hna (by rw [hnat]; omega) (fun j hj => by
        have := mapped_of_spanPerm hperm (o := o) (n := 8) (by omega) j hj
        rwa [h.is.mem] at this)]
    rfl
  | succ j =>
    simp only [List.length_cons] at hi
    rw [rd64_wr64_other hna (sep_span hX.canon (by omega) (by omega) (by omega)),
      show o + 8 * (j + 1) = o + 8 + 8 * j by omega]
    exact h.words j (by omega)

/-! ## 2. The registers of the stub -/

/-- The window register `w` and its sibling `o`. -/
def Pair (w o : X64Reg) : Prop := (w = rdx ∧ o = rcx) ∨ (w = rcx ∧ o = rdx)

/-- `g` with new values of `rsp`, the sibling, `rax` and the window register. -/
def pr (w o : X64Reg) (g : Gprs) (sp ov av wv : BitVec 64) : Gprs :=
  (((g.set rsp sp).set o ov).set rax av).set w wv

section Regs

variable {w o : X64Reg} {g : Gprs} {sp ov av wv x : BitVec 64}

theorem pr_init (h : Pair w o) : g.set rsp x = pr w o g x (g.get o) (g.get rax) (g.get w) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_sp (h : Pair w o) : (pr w o g sp ov av wv).get rsp = sp := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_o (h : Pair w o) : (pr w o g sp ov av wv).get o = ov := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_a (h : Pair w o) : (pr w o g sp ov av wv).get rax = av := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_w (h : Pair w o) : (pr w o g sp ov av wv).get w = wv := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_set_sp (h : Pair w o) : (pr w o g sp ov av wv).set rsp x = pr w o g x ov av wv := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_set_o (h : Pair w o) : (pr w o g sp ov av wv).set o x = pr w o g sp x av wv := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_set_a (h : Pair w o) : (pr w o g sp ov av wv).set rax x = pr w o g sp ov x wv := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_set_w (h : Pair w o) : (pr w o g sp ov av wv).set w x = pr w o g sp ov av x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
theorem pr_keep (h : Pair w o) : Keep [rax, w, rsp] g (pr w o g sp (g.get o) av wv) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  unfold pr
  rw [gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h1)]
  by_cases h4 : o = r
  · subst h4; exact gprs_get_set_self _ _ _
  · rw [gprs_get_set_ne _ h4, gprs_get_set_ne _ (Ne.symm h3)]

theorem Pair.ne (h : Pair w o) : w ≠ rax ∧ w ≠ rsp ∧ w ≠ rbp ∧ w ≠ x64Cu ∧ o ≠ rax ∧ o ≠ rsp ∧
    o ≠ rbp ∧ o ≠ x64Cu ∧ w ≠ o ∧ (∀ i : Fin 10, w ≠ hostReg i) ∧ ∀ i : Fin 10, o ≠ hostReg i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end Regs

end Trjitt.Backend.X64StoreFault

#trjitt_verify_axioms Trjitt.Backend.X64StoreFault.K.cmp32rr
#trjitt_verify_axioms Trjitt.Backend.X64StoreFault.Run.call
