import Trjitt.Backend.X64ColdAlu

/-!
# Every arithmetic tag of the cold stepper

`alu64_run` and `alu32_run` run a whole group of the dispatch: a tag of the group ends as `Out` says of
the guest's own `evalAlu64`/`evalAlu32`, any other tag goes past the group.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-- The canonical tag of a 64-bit operation. -/
def tag64 (ver : Version) (imm : Bool) : AluOp → UInt8
  | .add => coldOpcAdd64
  | .sub => if imm && ver.swapSubImm then coldOpcSub64Rev else coldOpcSub64
  | .mul => coldOpcMul64
  | .div => if imm && ver.enablePqr then coldOpcDiv64Zext else coldOpcDiv64
  | .or => coldOpcOr64
  | .and => coldOpcAnd64
  | .lsh => coldOpcLsh64
  | .rsh => coldOpcRsh64
  | .neg => coldOpcNeg64
  | .mod => if imm && ver.enablePqr then coldOpcMod64Zext else coldOpcMod64
  | .xor => coldOpcXor64
  | .mov => coldOpcMov64
  | .arsh => coldOpcArsh64
  | .sdiv => coldOpcSdiv64
  | .smod => coldOpcSmod64
  | .hor64 => coldOpcHor64
  | .uhmul => coldOpcUhmul64
  | .shmul => coldOpcShmul64

/-- `test r, imm; cmovcc`. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.testCmov (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {bs : List Byte} {cc : X64Cond} {taken : Bool} (d r : X64Reg) (hfl : FlagInsn prof bs g cc taken)
    (hc : ItemsAt img off k [.ins bs, .ins (cmovcc64rr cc d r)]) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + bs.length + (cmovcc64rr cc d r).length)
      (g.set d (if taken then g.get r else g.get d)) F) := by
  obtain ⟨hc1, hc2, -⟩ := hc
  have hb := h.code z hc1
  rw [← h.rip] at hb
  refine ExecSteps.step (hfl s h.tf h.gpr hb) fun s1 hs => ?_
  have hs1 := hs.base
  rw [h.rip, addr_add_add, h.gpr] at hs1
  have h1 := h.of_stateAt hs1
  have hb2 : BytesAt prof.feat s1 s1.cpu.rip (cmovcc64rr cc d r) := by rw [h1.rip]; exact h1.code z hc2
  refine (step_cmovcc64rr prof s1 cc d r h1.tf hb2).mono fun s2 h2 => ?_
  rw [hs.flags, h1.rip, addr_add_add, h1.gpr] at h2
  have hl : (cmovcc64rr cc d r).length = 4 := rfl
  refine h1.of_stateAt ?_
  rw [hl]
  cases taken
  · simpa only [Bool.false_eq_true, ↓reduceIte, gprs_set_get] using h2
  · exact h2

/-- Whether the form bit of the opcode in `r10` is clear. -/
theorem flag_form {op : BitVec 64} (h : g.get r10 = op) :
    FlagInsn prof (test32ri32 r10 0x80) g .e (op.setWidth 32 &&& (0x80 : UInt32).toBitVec == 0) := by
  intro s htf hG hb
  refine (step_test32ri32 prof s r10 _ htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  obtain ⟨af, hf⟩ := h'.flags
  rw [hf]
  show (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, hG, h]
  rfl

/-- What the decoder leaves for an ALU case: the operands, the zero-extended immediate and the form. -/
structure AluIn (imm : Bool) (x y : UInt64) (g : Gprs) : Prop where
  dst  : g.get r12 = x.toBitVec
  rhs  : g.get r13 = y.toBitVec
  zext : imm = true → g.get r14 = (zext32 y).toBitVec
  form : ((g.get r10).setWidth 32 &&& (0x80 : UInt32).toBitVec == 0) = imm

/-- An operation whose immediate form is its register form. -/
theorem eval64_imm (ver : Version) (imm : Bool) {op : AluOp} (hok : IsPureAlu64Reg op) (hs : op ≠ .sub) (hu : op ≠ .uhmul)
    (x y : UInt64) : evalAlu64 ver op imm x y = evalAlu64 ver op false x y := by
  cases op <;> first | rfl | exact absurd rfl hs | exact absurd rfl hu | exact hok.elim

theorem pure64_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) (ver : Version)
    {op : AluOp} (hok : IsPureAlu64Reg op) {x y : UInt64} (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec)
    (hc : ItemsAt img off k (insItems (seq64 prof op) ++ [jm done])) (ht : off done < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F (evalAlu64 ver op false x y)) := by
  cases hv : evalAlu64 ver op false x y with
  | none => exact absurd hv (by cases op <;> first | exact hok.elim | (simp [evalAlu64]))
  | some v => exact seq_out z h _ rfl (seq64_pre op g) (seq64_in op) (seq64_val ver hok x y v hv g hx hy) hc ht

theorem zext32_bv (y : UInt64) : (zext32 y).toBitVec = (y.toBitVec.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext32, BitVec.toNat_setWidth]
  have h : (y &&& 0xFFFFFFFF).toNat = y.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have e : (y &&& 0xFFFFFFFF).toBitVec.toNat = (y &&& 0xFFFFFFFF).toNat := rfl
  have e2 : y.toBitVec.toNat = y.toNat := rfl
  first
    | (rw [e, h, e2]; omega)
    | (change (y &&& 0xFFFFFFFF).toNat = _; rw [h, e2]; omega)

/-- The case of a table that holds the tag. -/
theorem cases_hit (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {t : UInt8} {done : UInt32}
    {tab : List (UInt8 × List Item)} {x : UInt8 × List Item} (hg : g.get rax = BitVec.ofNat 64 t.toNat)
    (hf : tab.find? (fun x => x.1 == t) = some x) (hc : LAt img off n k (casesL n done m tab))
    (hend : k + codeLen (casesL n done m tab) < img.size) :
    ExecReach prof s (fun s' => ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (x.2 ++ [jm done])) := by
  have := cases_run z hg tab m h hc hend
  rw [hf] at this
  exact this

theorem cases_miss (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {t : UInt8} {done : UInt32}
    {tab : List (UInt8 × List Item)} (hg : g.get rax = BitVec.ofNat 64 t.toNat)
    (hf : tab.find? (fun x => x.1 == t) = none) (hc : LAt img off n k (casesL n done m tab))
    (hend : k + codeLen (casesL n done m tab) < img.size) :
    ExecReach prof s (CS a lo hi c s0 (k + codeLen (casesL n done m tab)) g F) := by
  have := cases_run z hg tab m h hc hend
  rw [hf] at this
  exact this

/-- A table whose tags lie in a range the tag is not in. -/
theorem find_none {tab : List (UInt8 × List Item)} (l u : Nat) (hall : tab.all (fun x => decide (l ≤ x.1.toNat ∧ x.1.toNat ≤ u)) = true)
    {t : UInt8} (h : t.toNat < l ∨ u < t.toNat) : tab.find? (fun x => x.1 == t) = none := by
  rw [List.find?_eq_none]
  intro x hx he
  have h1 := List.all_eq_true.mp hall x hx
  simp only [decide_eq_true_eq] at h1
  rw [beq_iff_eq.mp he] at h1
  omega

theorem isZero_bv (w32 : Bool) (y : UInt64) : isZero w32 y = if w32 then y.toUInt32 == 0 else y == 0 := rfl

/-- The unsigned divisions of the 64-bit table. -/
theorem udiv64_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) (ver : Version)
    (q imm : Bool) {x y : UInt64} (hin : AluIn imm x y g)
    (hc : ItemsAt img off k ((udiv64 (if imm && ver.enablePqr then r14 else r13) (if q then rax else rdx) dz) ++ [jm done]))
    (ht : off done < img.size) (hz : off dz < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F (evalAlu64 ver (divOp false q) imm x y)) := by
  have key : evalAlu64 ver (divOp false q) imm x y = (let d := if imm && ver.enablePqr then zext32 y else y
      if isZero false d then none else some (divVal false false q x d)) := by
    cases q <;> rfl
  rw [key]
  dsimp only
  refine udiv_out z h false q (if imm && ver.enablePqr then r14 else r13) ?_ hin.dst ?_ (by cases q <;> exact hc) ht hz
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · split
    · rename_i hi; exact hin.zext (by simp only [Bool.and_eq_true] at hi; exact hi.1)
    · exact hin.rhs

/-- `r12 := rhs - r12`. -/
theorem subRev64_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) {x y : UInt64}
    (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec)
    (hc : ItemsAt img off k ([.ins (mov64rr rdx r13), .ins (alu64rr .sub rdx r12), .ins (mov64rr r12 rdx)] ++ [jm done]))
    (ht : off done < img.size) : ExecReach prof s (Out a lo hi c s0 off done dz dv g F (some (y - x))) := by
  refine seq_out z h [iMov64rr prof rdx r13, iAlu64rr prof .sub (by decide) rdx r12, iMov64rr prof r12 rdx] rfl
    ⟨trivial, trivial, trivial, trivial⟩ ⟨in_rdx, in_rdx, in_r12, trivial⟩ ?_ hc ht
  simp only [run_cons, run_nil, iMov64rr, iAlu64rr, set1, gprs_get_set_self, gprs_get_set_ne _ (show rdx ≠ r12 by decide),
    hx, hy]
  rfl

theorem hor_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) {x y : UInt64}
    (hin : AluIn true x y g)
    (hc : ItemsAt img off k ([.ins (mov64rr rdx r14), .ins (shift64imm .shl rdx 32), .ins (alu64rr .or r12 rdx)] ++ [jm done]))
    (ht : off done < img.size) : ExecReach prof s (Out a lo hi c s0 off done dz dv g F (some (x ||| ((zext32 y) <<< 32)))) := by
  refine seq_out z h [iMov64rr prof rdx r14, iShift64imm prof .shl rdx 32, iAlu64rr prof .or (by decide) r12 rdx] rfl
    ⟨trivial, trivial, trivial, trivial⟩ ⟨in_rdx, in_rdx, in_r12, trivial⟩ ?_ hc ht
  simp only [run_cons, run_nil, iMov64rr, iAlu64rr, iShift64imm, set1, gprs_get_set_self,
    gprs_get_set_ne _ (show rdx ≠ r12 by decide), hin.dst, hin.zext rfl]
  rfl

theorem uhmul_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) (ver : Version)
    {imm : Bool} {x y : UInt64} (hin : AluIn imm x y g)
    (hc : ItemsAt img off k ([.ins (mov64rr rax r12), .ins (mov64rr rcx r13), .ins (test32ri32 r10 0x80),
     .ins (cmovcc64rr .e rcx r14), .ins (mul64 rcx), .ins (mov64rr r12 rdx)] ++ [jm done]))
    (ht : off done < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F (evalAlu64 ver .uhmul imm x y)) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  refine ExecReach.step (h.insn z (iMov64rr prof rax r12) trivial c1) fun s1 h1 => ?_
  refine ExecReach.step (h1.insn z (iMov64rr prof rcx r13) trivial c2) fun s2 h2 => ?_
  have e10 : (iMov64rr prof rcx r13).upd ((iMov64rr prof rax r12).upd g) = (g.set rax x.toBitVec).set rcx y.toBitVec := by
    simp only [iMov64rr, set1, gprs_get_set_ne _ (show rax ≠ r13 by decide), hin.dst, hin.rhs]
  rw [e10] at h2
  refine ExecReach.trans (ExecReach.of_steps (h2.testCmov (off := off) z rcx r14 (flag_form (gprs_get_set_ne _ (by decide) _ |>.trans
    (gprs_get_set_ne _ (by decide) _))) ⟨c3, c4, trivial⟩)) fun s3 h3 => ?_
  rw [hin.form, gprs_get_set_self, gprs_get_set_ne _ (show rcx ≠ r14 by decide),
    gprs_get_set_ne _ (show rax ≠ r14 by decide)] at h3
  have e : (if imm = true then g.get r14 else y.toBitVec) = (if imm then zext32 y else y).toBitVec := by
    cases imm
    · rfl
    · exact hin.zext rfl
  rw [e] at h3
  generalize hd : (if imm then zext32 y else y) = d at h3
  have hv : evalAlu64 ver .uhmul imm x y = some (UInt64.ofNat (x.toNat * d.toNat / 2 ^ 64)) := by rw [← hd]; rfl
  rw [hv]
  refine ExecReach.mono (P := Out a lo hi c s0 off done dz dv _ F (some (UInt64.ofNat (x.toNat * d.toNat / 2 ^ 64))))
    (seq_out (dz := dz) (dv := dv) z h3 [iMul64 prof rcx, iMov64rr prof r12 rdx] rfl
    ⟨trivial, trivial, trivial⟩ ⟨in_ad, in_r12, trivial⟩ ?_ c5 ht) ?_
  · simp only [run_cons, run_nil, iMov64rr, iMul64, set1, set2, gprs_get_set_self,
      gprs_get_set_ne _ (show rcx ≠ rax by decide)]
    exact (uhmul_toBitVec x d).symm
  · rintro s4 ⟨g4, r1, r2, r3⟩
    refine ⟨g4, r1, r2, fun r hr => (r3 r hr).trans ?_⟩
    have n1 : r ≠ rcx := fun e => hr (by rw [e]; decide)
    have n2 : r ≠ rax := fun e => hr (by rw [e]; decide)
    rw [gprs_get_set_ne _ n1.symm, gprs_get_set_ne _ n1.symm, gprs_get_set_ne _ n2.symm]

/-! ## The 64-bit group -/

/-- The stages of the group, as `lat_append` sees them. -/
theorem alu64_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {store dz dv : UInt32}
    {ver : Version} {imm : Bool} {op : AluOp} {x y : UInt64} (hreg : op = .hor64 → imm = true) (hin : AluIn imm x y g)
    (hg : g.get rax = BitVec.ofNat 64 (tag64 ver imm op).toNat) (hc : LAt img off n k (alu64L n m store dz dv))
    (hend : k + codeLen (alu64L n m store dz dv) < img.size) (ht : off store < img.size) (hz : off dz < img.size)
    (hv : off dv < img.size) :
    ExecReach prof s (Out a lo hi c s0 off store dz dv g F (evalAlu64 ver op imm x y)) := by
  unfold alu64L at hc hend
  simp only [codeLen_append] at hend
  obtain ⟨hc, c4⟩ := lat_append.mp hc
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 c4 hend
  have hit : ∀ {ys}, (tab64a dz).find? (fun x => x.1 == tag64 ver imm op) = some (tag64 ver imm op, ys) →
      ExecReach prof s (fun s' => ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (ys ++ [jm store])) := fun hf =>
    cases_hit z h hg hf c1 (by omega)
  have pure : ∀ o : AluOp, IsPureAlu64Reg o → (tab64a dz).find? (fun x => x.1 == tag64 ver imm op) =
      some (tag64 ver imm op, insItems (seq64 prof o)) → evalAlu64 ver op imm x y = evalAlu64 ver o false x y →
      ExecReach prof s (Out a lo hi c s0 off store dz dv g F (evalAlu64 ver op imm x y)) := fun o ho hf he => by
    refine ExecReach.trans (hit hf) ?_
    rintro s1 ⟨kb, h1, hb⟩
    rw [he]
    exact pure64_out z h1 ver ho hin.dst hin.rhs hb ht
  have udiv : ∀ q, op = divOp false q → (tab64a dz).find? (fun x => x.1 == tag64 ver imm op) =
      some (tag64 ver imm op, udiv64 (if imm && ver.enablePqr then r14 else r13) (if q then rax else rdx) dz) →
      ExecReach prof s (Out a lo hi c s0 off store dz dv g F (evalAlu64 ver op imm x y)) := fun q ho hf => by
    refine ExecReach.trans (hit hf) ?_
    rintro s1 ⟨kb, h1, hb⟩
    rw [ho]
    exact udiv64_out z h1 ver q imm hin hb ht hz
  have past : (tab64a dz).find? (fun x => x.1 == tag64 ver imm op) = none →
      ExecReach prof s (CS a lo hi c s0 (k + codeLen (casesL n store m (tab64a dz))) g F) := fun hf =>
    cases_miss z h hg hf c1 (by omega)
  have sdiv : ∀ {s1 : State}, CS a lo hi c s0 (k + codeLen (casesL n store m (tab64a dz))) g F s1 → _ := fun h1 =>
    sdiv_run z h1 hg c2 (by omega) ht hz hv hin.dst hin.rhs
  have smod : ∀ {s1 : State}, CS a lo hi c s0 (k + codeLen (casesL n store m (tab64a dz)) +
      codeLen (sdivL n (m + 16) coldOpcSdiv64 false false dz dv store)) g F s1 → _ := fun h1 =>
    sdiv_run z h1 hg c3 (by omega) ht hz hv hin.dst hin.rhs
  have last : (tab64a dz).find? (fun x => x.1 == tag64 ver imm op) = none → tag64 ver imm op ≠ coldOpcSdiv64 →
      tag64 ver imm op ≠ coldOpcSmod64 → ∀ {ys}, tab64b.find? (fun x => x.1 == tag64 ver imm op) =
        some (tag64 ver imm op, ys) →
      ExecReach prof s (fun s' => ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (ys ++ [jm store])) := by
    intro hf n1 n2 ys hf2
    refine ExecReach.trans (past hf) fun s1 h1 => ExecReach.trans (sdiv h1) fun s2 h2 => ?_
    rw [ite_eq_right n1] at h2
    refine ExecReach.trans (smod h2) fun s3 h3 => ?_
    rw [ite_eq_right n2] at h3
    exact cases_hit z h3 hg hf2 c4 (by omega)
  cases op with
  | add => exact pure .add trivial rfl rfl
  | mul => exact pure .mul trivial rfl rfl
  | or => exact pure .or trivial rfl rfl
  | and => exact pure .and trivial rfl rfl
  | lsh => exact pure .lsh trivial rfl rfl
  | rsh => exact pure .rsh trivial rfl rfl
  | neg => exact pure .neg trivial rfl rfl
  | xor => exact pure .xor trivial rfl rfl
  | mov => exact pure .mov trivial rfl rfl
  | arsh => exact pure .arsh trivial rfl rfl
  | sub =>
    cases hs : imm && ver.swapSubImm with
    | false =>
      refine pure .sub trivial ?_ ?_
      · simp only [tag64, hs]; rfl
      · simp only [evalAlu64, hs, Bool.false_and]
    | true =>
      have e : tag64 ver imm .sub = coldOpcSub64Rev := by simp only [tag64, hs, ↓reduceIte]
      refine ExecReach.trans (hit (by rw [e]; rfl)) ?_
      rintro s1 ⟨kb, h1, hb⟩
      have he : evalAlu64 ver .sub imm x y = some (y - x) := by simp only [evalAlu64, hs, ↓reduceIte]
      rw [he]
      exact subRev64_out z h1 hin.dst hin.rhs hb ht
  | div =>
    refine udiv true rfl ?_
    cases hs : imm && ver.enablePqr <;> simp only [tag64, hs] <;> rfl
  | mod =>
    refine udiv false rfl ?_
    cases hs : imm && ver.enablePqr <;> simp only [tag64, hs] <;> rfl
  | sdiv =>
    refine ExecReach.trans (past rfl) fun s1 h1 => ExecReach.mono (sdiv h1) fun s2 h2 => ?_
    rw [show tag64 ver imm .sdiv = coldOpcSdiv64 from rfl, ite_eq_left rfl] at h2
    have := eval_div ver false true true imm x y (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at this
    rw [show evalAlu64 ver .sdiv imm x y = _ from this]
    exact h2
  | smod =>
    refine ExecReach.trans (past rfl) fun s1 h1 => ExecReach.trans (sdiv h1) fun s2 h2 => ?_
    rw [show tag64 ver imm .smod = coldOpcSmod64 from rfl, ite_eq_right (by decide)] at h2
    refine ExecReach.mono (smod h2) fun s3 h3 => ?_
    rw [show tag64 ver imm .smod = coldOpcSmod64 from rfl, ite_eq_left rfl] at h3
    have := eval_div ver false true false imm x y (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at this
    rw [show evalAlu64 ver .smod imm x y = _ from this]
    exact h3
  | hor64 =>
    obtain rfl := hreg rfl
    refine ExecReach.trans (last rfl (show coldOpcHor64 ≠ coldOpcSdiv64 by decide)
      (show coldOpcHor64 ≠ coldOpcSmod64 by decide) rfl) ?_
    rintro s1 ⟨kb, h1, hb⟩
    exact hor_out z h1 hin hb ht
  | uhmul =>
    refine ExecReach.trans (last rfl (show coldOpcUhmul64 ≠ coldOpcSdiv64 by decide)
      (show coldOpcUhmul64 ≠ coldOpcSmod64 by decide) rfl) ?_
    rintro s1 ⟨kb, h1, hb⟩
    exact uhmul_out z h1 ver hin hb ht
  | shmul =>
    refine ExecReach.trans (last rfl (show coldOpcShmul64 ≠ coldOpcSdiv64 by decide)
      (show coldOpcShmul64 ≠ coldOpcSmod64 by decide) rfl) ?_
    rintro s1 ⟨kb, h1, hb⟩
    exact pure64_out z h1 ver (op := .shmul) trivial hin.dst hin.rhs hb ht

/-- A tag of another group passes. -/
theorem alu64_pass (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {store dz dv : UInt32}
    {t : UInt8} (h21 : 21 < t.toNat) {x y : UInt64} (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec)
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hc : LAt img off n k (alu64L n m store dz dv))
    (hend : k + codeLen (alu64L n m store dz dv) < img.size) (ht : off store < img.size) (hz : off dz < img.size)
    (hv : off dv < img.size) :
    ExecReach prof s (CS a lo hi c s0 (k + codeLen (alu64L n m store dz dv)) g F) := by
  unfold alu64L at hc hend ⊢
  simp only [codeLen_append] at hend ⊢
  obtain ⟨hc, c4⟩ := lat_append.mp hc
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 c4 hend ⊢
  refine ExecReach.trans (cases_miss z h hg ?_ c1 (by omega)) fun s1 h1 => ?_
  · exact find_none 1 21 rfl (Or.inr h21)
  refine ExecReach.trans (sdiv_run z h1 hg c2 (by omega) ht hz hv hx hy) fun s2 h2 => ?_
  rw [ite_eq_right (fun e => by rw [e] at h21; exact absurd h21 (by decide))] at h2
  refine ExecReach.trans (sdiv_run z h2 hg c3 (by omega) ht hz hv hx hy) fun s3 h3 => ?_
  rw [ite_eq_right (fun e => by rw [e] at h21; exact absurd h21 (by decide))] at h3
  refine cases_miss z h3 hg ?_ c4 (by omega)
  exact find_none 1 21 rfl (Or.inr h21)

#trjitt_verify_axioms alu64_run
#trjitt_verify_axioms alu64_pass
#trjitt_verify_axioms uhmul_out
#trjitt_verify_axioms udiv64_out

end

end Trjitt.Backend.X64ColdSim
