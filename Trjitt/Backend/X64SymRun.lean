import Trjitt.Backend.X64OpSimLatch

/-!
# Runs of straight-line code with flags

`Sym b b' G Φ`: the bytes between the cursors `b` and `b'` take a host whose registers are `G0` to one whose registers are `G` and whose
flags satisfy `Φ`. There is one lemma for each instruction a macro is made of, `mov D, [rsp + 32]` for the guest's `r10` among them.
`span_of_sym` turns such a run into the step of a macro.
-/

namespace Trjitt.Backend.X64SymRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimLatch

/-- A register a slot may write. -/
def Hot (r : X64Reg) : Prop := ((hotMask &&& FrameSpec.regBit r.val) == 0) = false

theorem hot_host : ∀ i : Fin 10, Hot (hostReg i) := by unfold Hot; decide
theorem hot_rax : Hot rax := by unfold Hot; decide
theorem hot_rcx : Hot rcx := by unfold Hot; decide
theorem hot_rdx : Hot rdx := by unfold Hot; decide
theorem hot_cu : Hot x64Cu := by unfold Hot; decide

theorem Hot.ne {r q : X64Reg} (h : Hot r) (hq : ((hotMask &&& FrameSpec.regBit q.val) == 0) = true) : r ≠ q := by
  rintro rfl; rw [h] at hq; cases hq

theorem get_set (G : Gprs) (r q : X64Reg) (v : BitVec 64) : (G.set r v).get q = if r = q then v else G.get q := by
  split
  · rename_i h; subst h; exact gprs_get_set_self _ _ _
  · rename_i h; exact gprs_get_set_ne _ h _

/-- `GuestR10` behind instructions that keep `rsp`. -/
theorem r10_on {feat : Features} {s t : State} {v : UInt64} {rip : Addr} {G : Gprs} (h : GuestR10 feat s v) (hst : StateAt s t rip G)
    (hsp : G.get rsp = s.cpu.gpr.get rsp) : GuestR10 feat t v := by
  obtain ⟨h1, sp, o, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [hst.ac_eq]; exact h1, sp, o, fun i hi => ?_, h3, by rw [hst.gprs_eq, hsp]; exact h4, by rw [hst.proc_eq]; exact h5⟩
  rw [hst.proc_eq, hst.pkru_eq]; exact h2 i hi

/-- **A run from the cursor `b` to the cursor `b'`.** -/
def Sym (prof : Profile) (v10 : UInt64) (G0 : Gprs) (b b' : CodeBuf) (G : Gprs) (Φ : Rflags → Prop) : Prop :=
  ∃ (bs : List Byte) (k : Nat), b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8) ∧ b'.fixups = b.fixups ∧
    (∀ r : X64Reg, ((hotMask &&& FrameSpec.regBit r.val) == 0) = true → G.get r = G0.get r) ∧
    ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G0 → GuestR10 prof.feat s v10 → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof k s (fun t => StateAtFlags s t (s.cpu.rip.add bs.length) G Φ)

/-- Flags that differ in no condition satisfy the same `Φ`. -/
def Stable (Φ : Rflags → Prop) : Prop := ∀ f f' : Rflags, (∀ cc : X64Cond, f'.cond cc.code = f.cond cc.code) → Φ f → Φ f'

section
variable {prof : Profile} {v10 : UInt64} {G0 G : Gprs} {b b' : CodeBuf} {Φ Ψ : Rflags → Prop}

theorem Sym.start : Sym prof v10 G0 b b G0 (fun _ => True) :=
  ⟨[], 0, rfl, rfl, fun _ _ => rfl, fun s h1 h2 _ _ => ExecSteps.zero ⟨by rw [← h2]; exact stateAt_refl s h1, trivial⟩⟩

theorem Sym.mono (h : Sym prof v10 G0 b b' G Φ) (hi : ∀ f, Φ f → Ψ f) : Sym prof v10 G0 b b' G Ψ := by
  obtain ⟨bs, k, h1, h2, h3, h4⟩ := h
  exact ⟨bs, k, h1, h2, h3, fun s a1 a2 a3 a4 => (h4 s a1 a2 a3 a4).mono fun t ht => ⟨ht.base, hi _ ht.flags⟩⟩

/-- One more piece. -/
theorem Sym.piece {b2 : CodeBuf} {G' : Gprs} (h : Sym prof v10 G0 b b' G Φ) (bs : List Byte) (k : Nat)
    (hb : b2.bytes = CodeBuf.pushBytes b'.bytes (bs.map byteToU8)) (hf : b2.fixups = b'.fixups)
    (hk : ∀ r : X64Reg, ((hotMask &&& FrameSpec.regBit r.val) == 0) = true → G'.get r = G.get r)
    (step : ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G → Φ s.cpu.rflags → GuestR10 prof.feat s v10 →
      BytesAt prof.feat s s.cpu.rip bs → ExecSteps prof k s (fun t => StateAtFlags s t (s.cpu.rip.add bs.length) G' Ψ)) :
    Sym prof v10 G0 b b2 G' Ψ := by
  obtain ⟨bs0, k0, h1, h2, h3, h4⟩ := h
  refine ⟨bs0 ++ bs, k0 + k, by rw [hb, h1, List.map_append, CodeBuf.pushBytes_append], hf.trans h2, fun r hr => (hk r hr).trans (h3 r hr),
    fun s a1 a2 a3 a4 => ExecSteps.trans (h4 s a1 a2 a3 a4.append_left) fun t ht => ?_⟩
  have hb2 : BytesAt prof.feat t t.cpu.rip bs := by rw [ht.base.rip_eq]; exact ht.base.bytesAt a4.append_right
  refine (step t ht.base.tf_false ht.base.gprs_eq ht.flags
    (r10_on a3 ht.base (by rw [a2]; exact h3 _ hotMask_spares_rsp)) hb2).mono fun u hu => ⟨?_, hu.flags⟩
  have := ht.base.trans hu.base
  rw [ht.base.rip_eq, addr_add_add] at this
  rw [List.length_append]; exact this

/-- An instruction that writes `D`. -/
theorem Sym.write {b2 : CodeBuf} {D : X64Reg} {v : BitVec 64} (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (bs : List Byte)
    (hb : b2.bytes = CodeBuf.pushBytes b'.bytes (bs.map byteToU8)) (hf : b2.fixups = b'.fixups)
    (step : ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G → Φ s.cpu.rflags → GuestR10 prof.feat s v10 →
      BytesAt prof.feat s s.cpu.rip bs → ExecSteps prof 1 s (fun t => StateAtFlags s t (s.cpu.rip.add bs.length) (G.set D v) Ψ)) :
    Sym prof v10 G0 b b2 (G.set D v) Ψ :=
  h.piece bs 1 hb hf (fun _ hr => gprs_get_set_ne _ (hD.ne hr) _) step

theorem stable_rf (hΦ : Stable Φ) {f f' : Rflags} (h : Φ f) (e : f' = { f with rf := false }) : Φ f' :=
  hΦ _ _ (fun cc => by rw [e]; exact rflags_cond_rf_false _ _) h

/-! ## The instructions -/

/-- Any sequence of register instructions. -/
theorem Sym.seq {b2 : CodeBuf} (h : Sym prof v10 G0 b b' G Φ) (is : List (RegInsn prof)) (he : Emits b' b2 is) (hp : RegInsn.Pre is G)
    {m : UInt32} (hw : RegInsn.Within m is) (hm : ((m &&& hotMask) == m) = true) : Sym prof v10 G0 b b2 (RegInsn.run is G) (fun _ => True) :=
  h.piece _ is.length he.1 he.2 (fun r hr => RegInsn.run_frame is hw _ r (u32_and_subset_zero hm hr))
    fun s a1 a2 _ _ a5 => (RegInsn.exec is s a1 (by rw [a2]; exact hp) a5).mono fun t ht => ⟨by rw [← a2]; exact ht, trivial⟩

variable {D S A B : X64Reg}

theorem Sym.mov (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) : Sym prof v10 G0 b (emitMov64rr b' D S) (G.set D (G.get S)) Φ :=
  h.write hD _ (emitMov64rr_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_mov64rr_flags prof s D S a1 a5).mono fun t ht => ⟨by rw [← a2]; exact ht.base, stable_rf hΦ a3 ht.flags⟩

/-- The guest's `r10`, from the host frame. -/
theorem Sym.r10 (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMov64rm b' D rsp frameOffGuestR10) (G.set D v10.toBitVec) Φ :=
  h.write hD _ (emitMov64rm_bytes _ _ _ _) (by unfold emitMov64rm; x64_fix) fun s a1 a2 a3 a4 a5 => by
    obtain ⟨g1, sp, o, g2, g3, g4, g5⟩ := a4
    refine (step_mov64rm_ac prof s D rsp frameOffGuestR10 sp o a1 g1 g2 g3 (by rw [← g4]; rfl) a5).mono fun t ht =>
      ⟨by rw [← a2, ← g5]; exact ht.base, stable_rf hΦ a3 ht.flags⟩

theorem Sym.mov32ri (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) (imm : UInt32) :
    Sym prof v10 G0 b (emitMov32ri b' D imm) (G.set D (imm.toBitVec.setWidth 64)) Φ :=
  h.write hD _ (emitMov32ri_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_mov32ri_flags prof s D imm a1 a5).mono fun t ht => ⟨by rw [← a2]; exact ht.base, stable_rf hΦ a3 ht.flags⟩

theorem Sym.lea (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) (disp : Int32) :
    Sym prof v10 G0 b (emitLea64Disp b' D S disp) (G.set D (G.get S + disp.toBitVec.signExtend 64)) Φ :=
  h.write hD _ (emitLea64Disp_bytes _ _ _ _) (by unfold emitLea64Disp; x64_fix) fun s a1 a2 a3 _ a5 =>
    (step_lea64Disp prof s D S disp a1 a5).mono fun t ht => ⟨by rw [← a2]; exact ht.base, stable_rf hΦ a3 ht.flags⟩

theorem Sym.leaSib (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) (sc : Fin 4) (hB : B ≠ rsp) :
    Sym prof v10 G0 b (emitLea64Sib b' D A B sc 0) (G.set D (G.get A + G.get B * BitVec.ofNat 64 (2 ^ sc.val))) Φ :=
  h.write hD _ (emitLea64Sib_bytes _ _ _ _ _ _) (by unfold emitLea64Sib; x64_fix) fun s a1 a2 a3 _ a5 =>
    (step_lea64Sib prof s D A B sc 0 hB a1 a5).mono fun t ht => ⟨by
      have := ht.base
      rw [show (0 : Int32).toBitVec.signExtend 64 = 0#64 by decide, BitVec.add_zero] at this
      rw [← a2]; exact this, stable_rf hΦ a3 ht.flags⟩

theorem Sym.setcc (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) {cc : X64Cond} {t : Bool} (ht : ∀ f, Φ f → f.cond cc.code = t) :
    Sym prof v10 G0 b (emitSetcc8r b' cc D) (G.set D ((G.get D &&& BitVec.ofNat 64 0xFFFFFFFFFFFFFF00) ||| if t then 1#64 else 0#64)) Φ :=
  h.write hD _ (emitSetcc8r_bytes _ _ _) (by unfold emitSetcc8r; x64_fix) fun s a1 a2 a3 _ a5 =>
    (step_setcc8r prof s cc D a1 a5).mono fun u hu => ⟨by rw [← a2, ← ht _ a3]; exact hu.base, stable_rf hΦ a3 hu.flags⟩

theorem Sym.movzx8 (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMovzx8_64 b' D S) (G.set D (((G.get S).setWidth 8).setWidth 64)) Φ :=
  h.write hD _ (emitMovzx8_64_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_movzx8_64 prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu.base, stable_rf hΦ a3 hu.flags⟩

theorem Sym.movzx16 (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMovzx16_64 b' D S) (G.set D (((G.get S).setWidth 16).setWidth 64)) Φ :=
  h.write hD _ (emitMovzx16_64_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_movzx16_64 prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu.base, stable_rf hΦ a3 hu.flags⟩

theorem Sym.movsx8 (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMovsx8_64 b' D S) (G.set D (((G.get S).setWidth 8).signExtend 64)) (fun _ => True) :=
  h.write hD _ (emitMovsx8_64_bytes _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_movsx8_64 prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.movsx16 (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMovsx16_64 b' D S) (G.set D (((G.get S).setWidth 16).signExtend 64)) (fun _ => True) :=
  h.write hD _ (emitMovsx16_64_bytes _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_movsx16_64 prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.movsxd (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMovsxd b' D S) (G.set D (((G.get S).setWidth 32).signExtend 64)) (fun _ => True) :=
  h.write hD _ (emitMovsxd_bytes _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_movsxd prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.mov32 (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitMov32rr b' D S) (G.set D (((G.get S).setWidth 32).setWidth 64)) (fun _ => True) :=
  h.write hD _ (emitMov32rr_bytes _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_mov32rr prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.ror64 (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (n : UInt8) :
    Sym prof v10 G0 b (emitRor64ri8 b' D n) (G.set D ((G.get D).rotateRight (n.toNat % 64))) (fun _ => True) :=
  h.write hD _ (emitRor64ri8_bytes _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_ror64ri8 prof s D n a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.ror32 (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (n : UInt8) :
    Sym prof v10 G0 b (emitRor32ri8 b' D n) (G.set D ((((G.get D).setWidth 32).rotateRight (n.toNat % 32)).setWidth 64)) (fun _ => True) :=
  h.write hD _ (emitRor32ri8_bytes _ _ _) (by unfold emitRor32ri8; x64_fix) fun s a1 a2 _ _ a5 =>
    (step_ror32ri8 prof s D n a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.shift (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (op : X64ShiftOp) (n : UInt8) :
    Sym prof v10 G0 b (emitShift64imm b' op D n) (G.set D (evalX64Shift op (G.get D) (n.toNat % 64))) (fun _ => True) :=
  h.write hD _ (emitShift64imm_bytes _ _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_shift64imm prof s op D n a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.alu (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (op : X64AluOp) (hop : op ≠ .cmp) :
    Sym prof v10 G0 b (emitAlu64rr b' op D S) (G.set D (evalX64Alu op (G.get D) (G.get S))) (fun _ => True) :=
  h.write hD _ (emitAlu64rr_bytes _ _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_alu64rr prof s op hop D S a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu, trivial⟩

theorem Sym.zero (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) :
    Sym prof v10 G0 b (emitAlu32rr b' .xor D D) (G.set D 0#64) (fun _ => True) :=
  h.write hD _ (emitAlu32rr_bytes _ _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_alu32rr prof s .xor (by decide) D D a1 a5).mono fun u hu => ⟨by
      have := hu
      rw [← a2]
      simpa [evalX64Alu] using this, trivial⟩

/-- The conditions behind the comparison of `x` with `y`. -/
def Cmp (x y : UInt64) (f : Rflags) : Prop := ∀ c : JmpCond, c ≠ .set → f.cond (jmpCondToX64 c).code = evalJcc64 c x y

/-- The carry. -/
def Carry (t : Bool) (f : Rflags) : Prop := f.cf = t

theorem cmp_stable (x y : UInt64) : Stable (Cmp x y) := fun _ _ h h1 c hc => (h _).trans (h1 c hc)
theorem carry_stable (t : Bool) : Stable (Carry t) := fun _ _ h h1 => (h .b).trans h1
theorem true_stable : Stable (fun _ => True) := fun _ _ _ _ => trivial

theorem Sym.cmp {x y : UInt64} (h : Sym prof v10 G0 b b' G Φ) (hA : G.get A = x.toBitVec) (hB : G.get B = y.toBitVec) :
    Sym prof v10 G0 b (emitAlu64rr b' .cmp A B) G (Cmp x y) :=
  h.piece _ 1 (emitAlu64rr_bytes _ _ _ _) rfl (fun _ _ => rfl) fun s a1 a2 _ _ a5 =>
    (step_cmp64rr prof s A B a1 a5).mono fun u hu => ⟨by rw [← a2]; exact hu.base, fun c hc => by
      rw [hu.flags, a2, hA, hB]; exact rflags_cond_eq_evalJcc64 c hc x y _⟩

theorem Sym.sub {x y : UInt64} (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (hA : G.get D = x.toBitVec) (hB : G.get S = y.toBitVec) :
    Sym prof v10 G0 b (emitAlu64rr b' .sub D S) (G.set D (x - y).toBitVec) (Carry (decide (x < y))) :=
  h.write hD _ (emitAlu64rr_bytes _ _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_sub64rr_cf prof s D S a1 a5).mono fun u hu => ⟨by rw [UInt64.toBitVec_sub, ← hA, ← hB, ← a2]; exact hu.base, by
      have := hu.flags
      rw [a2, hA, hB] at this
      exact this⟩

theorem Sym.add {x y : UInt64} (h : Sym prof v10 G0 b b' G Φ) (hD : Hot D) (hA : G.get D = x.toBitVec) (hB : G.get S = y.toBitVec) :
    Sym prof v10 G0 b (emitAlu64rr b' .add D S) (G.set D (x + y).toBitVec) (Carry (decide (2 ^ 64 ≤ x.toNat + y.toNat))) :=
  h.write hD _ (emitAlu64rr_bytes _ _ _ _) rfl fun s a1 a2 _ _ a5 =>
    (step_add64rr_cf prof s D S a1 a5).mono fun u hu => ⟨by rw [UInt64.toBitVec_add, ← hA, ← hB, ← a2]; exact hu.base, by
      have := hu.flags
      rw [a2, hA, hB] at this
      exact this⟩

theorem Sym.adc {t : Bool} (h : Sym prof v10 G0 b b' G (Carry t)) (hD : Hot D) :
    Sym prof v10 G0 b (emitAdc64rr b' D S) (G.set D (G.get D + G.get S + if t then 1#64 else 0#64)) (fun _ => True) :=
  h.write hD _ (emitAdc64rr_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_adc64rr prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2, ← a3]; exact hu, trivial⟩

theorem Sym.sbb {t : Bool} (h : Sym prof v10 G0 b b' G (Carry t)) (hD : Hot D) :
    Sym prof v10 G0 b (emitSbb64rr b' D S) (G.set D (G.get D - G.get S - if t then 1#64 else 0#64)) (fun _ => True) :=
  h.write hD _ (emitSbb64rr_bytes _ _ _) rfl fun s a1 a2 a3 _ a5 =>
    (step_sbb64rr prof s D S a1 a5).mono fun u hu => ⟨by rw [← a2, ← a3]; exact hu, trivial⟩

/-- `CMOVcc`, written as a write of `D` in either case. -/
theorem Sym.cmov (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) (hD : Hot D) {cc : X64Cond} {t : Bool} (ht : ∀ f, Φ f → f.cond cc.code = t) :
    ∃ G', Sym prof v10 G0 b (emitCmovcc64rr b' cc D S) G' Φ ∧ ∀ q, G'.get q = if D = q then (if t then G.get S else G.get D) else G.get q := by
  refine ⟨if t then G.set D (G.get S) else G, h.piece _ 1 (emitCmovcc64rr_bytes _ _ _ _) rfl (fun r hr => ?_) fun s a1 a2 a3 _ a5 =>
    (step_cmovcc64rr_flags prof s cc D S a1 a5).mono fun u hu => ⟨by have := hu.base; rw [ht _ a3, a2] at this; exact this, stable_rf hΦ a3 hu.flags⟩,
    fun q => ?_⟩
  · cases t
    · rfl
    · exact gprs_get_set_ne _ (hD.ne hr) _
  · cases t
    · simp only [Bool.false_eq_true, ↓reduceIte]; split
      · rename_i e; rw [e]
      · rfl
    · exact get_set _ _ _ _

theorem cu_lt (x : UInt8) : decodeMacroCu x < 256 := by
  unfold decodeMacroCu; have := x.toNat_lt; split <;> omega

/-- **The refund of a macro**: `t` is the verdict the price follows. -/
theorem Sym.refund (h : Sym prof v10 G0 b b' G Φ) (hΦ : Stable Φ) {tmp : X64Reg} (hT : Hot tmp) (hn : tmp ≠ x64Cu) {cc : X64Cond} {t : Bool}
    (ht : ∀ f, Φ f → f.cond cc.code = t) (cuT cuA : UInt8) :
    ∃ G', Sym prof v10 G0 b (emitX64MacroCuRefund b' tmp cc cuT cuA) G' Φ ∧ (∀ q, q ≠ tmp → q ≠ x64Cu → G'.get q = G.get q) ∧
      G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 (max (decodeMacroCu cuT) (decodeMacroCu cuA) - (if t then decodeMacroCu cuT else decodeMacroCu cuA)) := by
  have e : ∀ c, decodeMacroCuX64 c = decodeMacroCu c := fun _ => rfl
  have b1 := cu_lt cuT
  have b2 := cu_lt cuA
  unfold emitX64MacroCuRefund
  simp only [e]
  by_cases h0 : decodeMacroCu cuT = decodeMacroCu cuA
  · refine ⟨G, by simp only [h0, beq_self_eq_true, ↓reduceIte]; exact h, fun _ _ _ => rfl, ?_⟩
    rw [h0]; cases t <;> simp
  have h0' : (decodeMacroCu cuT == decodeMacroCu cuA) = false := beq_eq_false_iff_ne.mpr h0
  simp only [h0', Bool.false_eq_true, ↓reduceIte]
  have side : ∀ (n : Nat) (c2 : X64Cond) (t2 : Bool), n < 2 ^ 31 → (∀ f, Φ f → f.cond c2.code = t2) →
      ∃ G', Sym prof v10 G0 b (emitCmovcc64rr (emitLea64Disp b' tmp x64Cu (Int32.ofInt n)) c2 x64Cu tmp) G' Φ ∧ (∀ q, q ≠ tmp → q ≠ x64Cu → G'.get q = G.get q) ∧
        G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 (if t2 then n else 0) := fun n c2 t2 hn31 h2 => by
    obtain ⟨G', g1, g2⟩ := (h.lea (S := x64Cu) hΦ hT (Int32.ofInt n)).cmov (S := tmp) hΦ hot_cu h2
    refine ⟨G', g1, fun q q1 q2 => ?_, ?_⟩
    · rw [g2, ite_eq_right (Ne.symm q2), gprs_get_set_ne _ (Ne.symm q1)]
    · rw [g2, ite_eq_left rfl, gprs_get_set_self, gprs_get_set_ne _ hn, int32_ofNat_lt31_sext64 n hn31]
      cases t2 <;> simp
  by_cases h1 : decodeMacroCu cuT < decodeMacroCu cuA
  · simp only [h1, ↓reduceIte]
    obtain ⟨G', g1, g2, g3⟩ := side (decodeMacroCu cuA - decodeMacroCu cuT) cc t (by omega) ht
    refine ⟨G', by rw [show ((decodeMacroCu cuA - decodeMacroCu cuT : Nat) : Int) = (decodeMacroCu cuA : Int) - decodeMacroCu cuT by omega] at g1; exact g1, g2, ?_⟩
    rw [g3]; congr 2; cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · simp only [h1, ↓reduceIte]
    obtain ⟨G', g1, g2, g3⟩ := side (decodeMacroCu cuT - decodeMacroCu cuA) (invertCond cc) (!t) (by omega)
      (fun f hf => by rw [rflags_cond_invertCond, ht f hf])
    refine ⟨G', by rw [show ((decodeMacroCu cuT - decodeMacroCu cuA : Nat) : Int) = (decodeMacroCu cuT : Int) - decodeMacroCu cuA by omega] at g1; exact g1, g2, ?_⟩
    rw [g3]; congr 2; cases t <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The operand registers of the guest, in the host's. -/
def Holds (vm : VmState) (G : Gprs) : Prop := ∀ i : Fin 10, G.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec

/-- One condition is known. -/
def Verdict (cc : X64Cond) (t : Bool) (f : Rflags) : Prop := f.cond cc.code = t

theorem verdict_stable (cc : X64Cond) (t : Bool) : Stable (Verdict cc t) := fun _ _ h h1 => (h cc).trans h1

theorem Holds.at {vm : VmState} (H : Holds vm G) {r : Sbpf.Reg} (hr : r.toNat < 10) : G.get (hostReg ⟨r.toNat, hr⟩) = (vm.getReg r).toBitVec := by
  rw [H ⟨r.toNat, hr⟩, reg_fin hr]

/-- A source operand: the host register of `r0..r9`, or `r10` in the scratch register `T`. -/
theorem Sym.src {r : Sbpf.Reg} {vm : VmState} (h : Sym prof (vm.getReg 10) G0 b b' G Φ) (hΦ : Stable Φ)
    (H : ∀ hr : r.toNat < 10, G.get (hostReg ⟨r.toNat, hr⟩) = (vm.getReg r).toBitVec) (hr : r.toNat < 11)
    {T : X64Reg} (hT : Hot T) : ∃ G', Sym prof (vm.getReg 10) G0 b (resolveGuestSrc b' r T).1 G' Φ ∧ G'.get (resolveGuestSrc b' r T).2 = (vm.getReg r).toBitVec ∧
      (∀ q, q ≠ T → G'.get q = G.get q) ∧ (r.toNat < 10 → G' = G) := by
  unfold resolveGuestSrc
  by_cases hlt : r.toNat < 10
  · simp only [hlt, ↓reduceIte]
    refine ⟨G, h, ?_, fun _ _ => rfl, fun _ => rfl⟩
    rw [hostRegOf_lt hlt, H hlt]
  · obtain rfl : r = 10 := UInt8.toNat_inj.mp (by show r.toNat = 10; omega)
    simp only [show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, ↓reduceIte]
    exact ⟨_, h.r10 hΦ hT, gprs_get_set_self _ _ _, fun q hq => gprs_get_set_ne _ (Ne.symm hq) _, fun h => absurd h (by decide)⟩

/-- A guest register moved to `D`. -/
theorem Sym.load {r : Sbpf.Reg} {vm : VmState} (h : Sym prof (vm.getReg 10) G0 b b' G Φ) (hΦ : Stable Φ) (H : ∀ hr : r.toNat < 10, G.get (hostReg ⟨r.toNat, hr⟩) = (vm.getReg r).toBitVec) (hr : r.toNat < 11)
    (hD : Hot D) : ∃ G', Sym prof (vm.getReg 10) G0 b (emitLoadGuestReg b' D r) G' Φ ∧ ∀ q, G'.get q = if D = q then (vm.getReg r).toBitVec else G.get q := by
  unfold emitLoadGuestReg
  by_cases hlt : r.toNat < 10
  · simp only [hlt, ↓reduceIte, hostRegOf_lt hlt]
    by_cases he : hostReg ⟨r.toNat, hlt⟩ = D
    · refine ⟨G, by simp only [he, beq_self_eq_true, ↓reduceIte]; exact h, fun q => ?_⟩
      split
      · rename_i e; rw [← e, ← he, H hlt]
      · rfl
    · refine ⟨_, by simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte]; exact h.mov hΦ hD, fun q => ?_⟩
      rw [get_set, H hlt]
  · obtain rfl : r = 10 := UInt8.toNat_inj.mp (by show r.toNat = 10; omega)
    simp only [show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, ↓reduceIte]
    exact ⟨_, h.r10 hΦ hD, fun q => get_set _ _ _ _⟩

/-- A comparison of the emitter. -/
theorem Sym.cond {vm : VmState} (h : Sym prof (vm.getReg 10) G0 b b' G Φ) (hΦ : Stable Φ) (H : Holds vm G) {b3 : CodeBuf} {rho : Sbpf.Reg} (hr : rho.toNat < 11)
    {cc : X64Cond} {t : Bool} (hc : CondBuf prof vm b' b3 rho cc t) :
    ∃ G', Sym prof (vm.getReg 10) G0 b b3 G' (Verdict cc t) ∧ ∀ q, q ≠ rax → G'.get q = G.get q := by
  obtain ⟨b2, is, bs, he, hb, hf, hw, hc⟩ := hc
  obtain ⟨G1, s1, r1, k1, -⟩ := h.src hΦ (fun h => H.at h) hr hot_rax
  have hR : Reads vm rho G1 := ⟨fun i => (k1 _ (hostReg_ne_rax i)).trans (H i), fun hn => by
    have : (resolveGuestSrc b' rho rax).2 = rax := by unfold resolveGuestSrc; rw [ite_eq_right hn]
    rw [this] at r1; exact r1⟩
  obtain ⟨hp, hF⟩ := hc G1 hR
  have s2 := s1.seq is he hp hw (by decide)
  have k2 : ∀ q, q ≠ rax → (RegInsn.run is G1).get q = G1.get q := fun q hq => RegInsn.run_frame is hw _ q
    ((by decide : ∀ q : X64Reg, q ≠ rax → ((raxMask &&& FrameSpec.regBit q.val) == 0) = true) q hq)
  exact ⟨_, s2.piece bs 1 hb hf (fun _ _ => rfl) fun s a1 a2 _ _ a5 => (hF s a1 a2 a5).mono fun u hu => ⟨by rw [← a2]; exact hu.base, hu.flags⟩,
    fun q hq => (k2 q hq).trans (k1 q hq)⟩

end

/-! ## From a run to a step -/

/-- What a macro leaves: a quiet step, with the registers of its run but for a reloaded window. -/
def RanTo (feat : Features) (r0 r1 : Bool) (G : Gprs) : Effect := fun st s st' t => Quiet feat st s st' t ∧ t.cpu.gpr = reloadGprs s r0 r1 G

/-- **The step of a macro of cost `c`** out of a debit of `mx`, from a run that leaves the successor's registers and the difference on the
    meter. A window reload may follow the run. -/
theorem span_of_sym_to (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n : Int} {c mx : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st st' : PackedIrState} {ms : X64Arch.MachineState} {vmR : VmState} {G : Gprs} {Φ : Rflags → Prop} (c0 c1 w0 w1 : Bool)
    (hrel : X64Boundary ms.1 st (n + mx)) (hc : c ≤ mx)
    (guest : (stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨ ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c)
    (succ : SpanSucc st st' c vmR) (h10 : SrcOk a.profile.feat ms.1 st.vm 10)
    (S : Sym a.profile (st.vm.getReg 10) ms.1.cpu.gpr b b1 G Φ) (hr : Holds vmR G)
    (hcu : G.get x64Cu = ms.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 (mx - c))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (reloadWindows b1 c0 c1 w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (RanTo a.profile.feat (c0 && w0) (c1 && w1) G) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n st'.vm.pc
      (x64RemapOff cb offs (reloadWindows b1 c0 c1 w0 w1).bytes.size) := by
  obtain ⟨bs, k, h1, h2, h3, h4⟩ := S
  obtain ⟨e2b, e2f⟩ := reloadWindows_emits b1 c0 c1 w0 w1
  have p01 : CodeBuf.IsPrefix b.bytes b1.bytes := by rw [h1]; exact CodeBuf.isPrefix_pushBytes _ _
  have x1 := (X64Ext.of_pure (b := b1) (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f).trans ext
  have hw1 : CodeBufFixupsWf b1 := X64BranchSites.wf_of_ext_count hw (X64Ext.of_pure p01 h2) (by rw [h2])
  obtain ⟨p1, o1⟩ := lay_bytes offs tid hw wf h1 h2 x1
  obtain ⟨p2, o2⟩ := lay_bytes offs tid hw1 wf e2b e2f ext
  have g10 : GuestR10 a.profile.feat ms.1 (st.vm.getReg 10) := h10.elim (fun h => absurd h (by decide)) And.right
  have r1 : Run a.profile base ms.1 k (x64RemapOff cb offs b.bytes.size + bs.length) G :=
    (h4 ms.1 hrel.1.1 rfl g10 (by rw [hat.1]; exact zellic_bytesAt_of_x64BytesAt_enc hat.2 p1)).mono fun t ht => by
      have := ht.base; rw [hat.1, addr_add_add] at this; exact this
  rw [← o1] at r1
  obtain ⟨k', r2⟩ := r1.reload hat.2 _ _ p2
  rw [← o2] at r2
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps r2 ms.2
  have keep : ∀ q, q ≠ x64Win0 → q ≠ x64Win1 → (reloadGprs ms.1 (c0 && w0) (c1 && w1) G).get q = G.get q := fun q q0 q1 => by
    unfold reloadGprs
    cases (c0 && w0) <;> cases (c1 && w1) <;> simp only [Bool.false_eq_true, ↓reduceIte, gprs_get_set_ne _ (Ne.symm q0), gprs_get_set_ne _ (Ne.symm q1)]
  have hf : X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 := x64Frame_of_stateAt_mask hst (fun r hr => by
    rw [keep r (Ne.symm (hot_ne_win (.inl rfl) r hr)) (Ne.symm (hot_ne_win (.inr rfl) r hr))]; exact h3 r hr) (by decide)
  have hsz : 11 ≤ vmR.regs.size := by rw [← succ.regs, succ.size]; exact hrel.1.2.1
  refine ⟨st', mt, k', guest, rfl, succ.cu, succ.size, succ.cold, hstep, ⟨x64SimRel_of_regs (vm := vmR) ⟨hst.tf_false, hsz, fun i => ?_⟩ succ.regs, ?_⟩,
    ⟨hst.rip_eq, loadedX64_of_same_mem_pkru hat.2 (by rw [hst.proc_eq]) hst.pkru_eq⟩, ⟨⟨hf, succ.mem, succ.frames, succ.r10⟩, hst.gprs_eq⟩⟩
  · rw [hst.gprs_eq, keep _ (Ne.symm (win_ne_hostReg (.inl rfl) i)) (Ne.symm (win_ne_hostReg (.inr rfl) i))]; exact hr i
  · rw [hst.gprs_eq, keep _ (Ne.symm (win_ne_cu (.inl rfl))) (Ne.symm (win_ne_cu (.inr rfl))), hcu, hrel.2, succ.cu]
    exact cu_refund_span st.vm.cu n c mx hc

/-- The same, without the registers. -/
theorem span_of_sym (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n : Int} {c mx : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st st' : PackedIrState} {ms : X64Arch.MachineState} {vmR : VmState} {G : Gprs} {Φ : Rflags → Prop} (c0 c1 w0 w1 : Bool)
    (hrel : X64Boundary ms.1 st (n + mx)) (hc : c ≤ mx)
    (guest : (stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨ ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c)
    (succ : SpanSucc st st' c vmR) (h10 : SrcOk a.profile.feat ms.1 st.vm 10)
    (S : Sym a.profile (st.vm.getReg 10) ms.1.cpu.gpr b b1 G Φ) (hr : Holds vmR G)
    (hcu : G.get x64Cu = ms.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 (mx - c))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (reloadWindows b1 c0 c1 w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n st'.vm.pc
      (x64RemapOff cb offs (reloadWindows b1 c0 c1 w0 w1).bytes.size) := by
  obtain ⟨st1, mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := span_of_sym_to a base c0 c1 w0 w1 hrel hc guest succ h10 S hr hcu hw wf ext hat
  exact ⟨st1, mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9.1⟩

#trjitt_verify_axioms span_of_sym_to
#trjitt_verify_axioms span_of_sym

end Trjitt.Backend.X64SymRun
