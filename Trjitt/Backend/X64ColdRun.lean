import Trjitt.Backend.X64ColdList
import Trjitt.Backend.X64OpSimAluAll

/-!
# Running the listed stepper

Register instructions and generic flag tests on a tracked run (`CS`), and the dispatch chain:
`cases_run` takes the host from the head of a group of cases to the body of the case whose tag is
in `eax`, or past the group.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 (RegInsn)
open Trjitt.Backend.X64RunKit (FlagInsn)

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

theorem _root_.Trjitt.Backend.X64CallKit.CS.of_stateAt (h : CS a lo hi c s0 k g F s) {k' : Nat} {g' : Gprs} {s' : State}
    (hs : StateAt s s' (a.codeBase.add k') g') : CS a lo hi c s0 k' g' F s' := by
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  exact ⟨mem, vec, _, _, ⟨hs.rip_eq, hs.gprs_eq, (congrArg (·.mm.mem) hs.proc_eq).trans is.mem,
    hs.vec_eq.trans is.vec, rfl, rfl, hs.tf_false, hs.ac_eq.trans is.ac,
    (congrArg Prod.snd hs.acdf_eq).trans is.df, hs.pkru_eq.trans is.pkru,
    (congrArg (·.shstk) hs.thread_eq).trans is.shstk⟩, fr, hF⟩

theorem _root_.Trjitt.Backend.X64CallKit.CS.tf (h : CS a lo hi c s0 k g F s) : s.cpu.rflags.tf = false := by
  obtain ⟨_, _, _, _, is, -, -⟩ := h; exact is.tf

/-- One register instruction leaves the process alone. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.insnP (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    (i : RegInsn prof) (hp : i.pre g) (hc : CodeBuf.SliceAt img k (i.bs.map byteToU8)) :
    ExecSteps prof 1 s (fun s' => CS a lo hi c s0 (k + i.bs.length) (i.upd g) F s' ∧ s'.proc = s.proc) := by
  have hb := h.code z hc
  rw [← h.rip] at hb
  refine (i.step s h.tf (by rw [h.gpr]; exact hp) hb).mono fun s' hs => ⟨h.of_stateAt ?_, hs.proc_eq⟩
  rw [h.rip, addr_add_add, h.gpr] at hs
  exact hs

/-- One register instruction. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.insn (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    (i : RegInsn prof) (hp : i.pre g) (hc : CodeBuf.SliceAt img k (i.bs.map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + i.bs.length) (i.upd g) F) :=
  (h.insnP z i hp hc).mono fun _ h => h.1

abbrev insItems (is : List (RegInsn prof)) : List Item := is.map fun i => .ins i.bs

/-- A sequence of register instructions. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.insns (z : RunIn prof a img hi s0) (is : List (RegInsn prof)) :
    ∀ {k : Nat} {g : Gprs} {s : State}, CS a lo hi c s0 k g F s → RegInsn.Pre is g →
      ItemsAt img off k (insItems is) →
      ExecReach prof s (CS a lo hi c s0 (k + itemsLen (insItems is)) (RegInsn.run is g) F) := by
  induction is with
  | nil => intro k g s h _ _; exact ExecReach.refl h
  | cons i is ih =>
    intro k g s h hp hc
    refine ExecReach.step (h.insn z i hp.1 hc.1) fun s1 h1 => ?_
    refine (ih h1 hp.2 hc.2).mono fun s2 h2 => h2.cast ?_ rfl fun _ hf => hf
    simp only [insItems, itemsLen, List.map_cons, List.sum_cons, Item.len]; omega

/-- A flag test, then `jcc rel32`, for any condition. The process is left alone. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.testJccP (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {bs : List Byte} {cc : X64Cond}
    {taken : Bool} {t : UInt32} (hfl : FlagInsn prof bs g cc taken) (ht : off t < img.size)
    (hc : ItemsAt img off k [.ins bs, jc cc t]) :
    ExecSteps prof 2 s (fun s' => CS a lo hi c s0 (if taken then off t else k + bs.length + 6) g F s' ∧
      s'.proc = s.proc) := by
  obtain ⟨hc1, hc2, -⟩ := hc
  have hb := h.code z hc1
  rw [← h.rip] at hb
  refine ExecSteps.step (hfl s h.tf h.gpr hb) fun s1 hs => ?_
  have hs1 := hs.base
  rw [h.rip, addr_add_add, h.gpr] at hs1
  have h1 := h.of_stateAt hs1
  have hb2 : BytesAt prof.feat s1 s1.cpu.rip (jccRel32 cc (rel32Disp (k + bs.length + 6) (off t))) := by
    rw [h1.rip]; exact h1.code z hc2
  have hflag : ({ s1.cpu.rflags with rf := false } : Rflags).cond cc.code = taken := by
    rw [← hs.flags]; cases cc <;> rfl
  have hsz : k + bs.length + 6 ≤ img.size := by
    have := hc2.1
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, le32i, le32] at this
    omega
  have hexact := rel_exact z hsz ht
  have hrip6 : s1.cpu.rip.add 6 = a.codeBase.add (k + bs.length + 6) := by rw [h1.rip]; exact addr_add_add _ _ _
  refine (step_jccRel32 prof s1 cc _ h1.tf (fun _ => by rw [hrip6, hexact]; exact code_canon z ht) hb2).mono
    fun s2 h2 => ?_
  dsimp only at h2
  rw [hflag, hrip6, hexact, h1.gpr] at h2
  refine ⟨h1.of_stateAt ?_, h2.proc_eq.trans hs1.proc_eq⟩
  cases taken <;> exact h2

theorem _root_.Trjitt.Backend.X64CallKit.CS.testJcc (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {bs : List Byte} {cc : X64Cond} {taken : Bool} {t : UInt32} (hfl : FlagInsn prof bs g cc taken) (ht : off t < img.size)
    (hc : ItemsAt img off k [.ins bs, jc cc t]) :
    ExecSteps prof 2 s (CS a lo hi c s0 (if taken then off t else k + bs.length + 6) g F) :=
  (h.testJccP z hfl ht hc).mono fun _ h => h.1

theorem _root_.Trjitt.Backend.X64CallKit.CS.testT (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {bs : List Byte} {cc : X64Cond} {t : UInt32} (hfl : FlagInsn prof bs g cc true) (ht : off t < img.size)
    (hc : ItemsAt img off k [.ins bs, jc cc t]) : ExecSteps prof 2 s (CS a lo hi c s0 (off t) g F) :=
  h.testJcc z hfl ht hc

theorem _root_.Trjitt.Backend.X64CallKit.CS.testF (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {bs : List Byte} {cc : X64Cond} {t : UInt32} (hfl : FlagInsn prof bs g cc false) (ht : off t < img.size)
    (hc : ItemsAt img off k [.ins bs, jc cc t]) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + bs.length + 6) g F) :=
  h.testJcc z hfl ht hc

theorem _root_.Trjitt.Backend.X64CallKit.CS.goto (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {t : UInt32} (ht : off t < img.size)
    (hc : ItemsAt img off k [jm t]) : ExecSteps prof 1 s (CS a lo hi c s0 (off t) g F) :=
  h.jmp z (off t) ht hc.1

/-! ## Dispatch -/

theorem flag_tag {t tag : UInt8} (hg : g.get rax = BitVec.ofNat 64 t.toNat) :
    FlagInsn prof (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)) g .ne (t != tag) := by
  intro s htf hG hb
  refine (step_cmp32ri32 prof s rax _ htf hb).mono fun s' h => ⟨h.base, ?_⟩
  rw [h.flags]
  show (Rflags.arith _ _ _ _ _).cond 5 = _
  rw [rflags_cond_ne_sub, hG, hg]
  have e : (BitVec.ofNat 64 t.toNat).setWidth 32 = BitVec.ofNat 32 t.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := t.toNat_lt; omega
  have e2 : (Int32.ofInt (tag.toNat : Int)).toBitVec = BitVec.ofNat 32 tag.toNat := by
    show BitVec.ofInt 32 (tag.toNat : Int) = _; rw [BitVec.ofInt_natCast]
  rw [e, e2]
  have h1 := t.toNat_lt
  have h2 := tag.toNat_lt
  by_cases he : t = tag
  · subst he; simp
  · have hne : BitVec.ofNat 32 t.toNat ≠ BitVec.ofNat 32 tag.toNat := fun hh => he (by
      have := congrArg BitVec.toNat hh
      simp only [BitVec.toNat_ofNat] at this
      exact UInt8.toNat_inj.mp (by omega))
    have : (t != tag) = true := by simpa using he
    rw [this]; simpa using hne

theorem codeLen_caseL (n c : Nat) (tag : UInt8) (ys : List Item) (done : UInt32) :
    codeLen (caseL n c tag ys done) = (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)).length + 6 + itemsLen ys + 5 := by
  unfold caseL codeLen
  simp only [code, code_append, code_items, itemsLen, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Item.len, List.length_cons, List.length_nil]
  omega

/-- Where a case of the tag `t` sends the host: its body, or on to the next case. -/
theorem case_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {t tag : UInt8}
    {ys : List Item} {done : UInt32} (hg : g.get rax = BitVec.ofNat 64 t.toNat)
    (hc : LAt img off n k (caseL n m tag ys done)) (hend : k + codeLen (caseL n m tag ys done) < img.size) :
    ExecSteps prof 2 s (fun s' => if t = tag then ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (ys ++ [jm done])
      else CS a lo hi c s0 (k + codeLen (caseL n m tag ys done)) g F s') := by
  have hl := codeLen_caseL n m tag ys done
  have hi := hc.items
  have hlab : off (lid n m) = k + codeLen (caseL n m tag ys done) := by
    have e : caseL n m tag ys done = ([.al, .i (.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat))),
        .i (jc .ne (lid n m))] ++ ys.map .i ++ [.i (jm done)]) ++ [.lab m] := by simp [caseL]
    have h2 : LAt img off n (k + codeLen _) [L.lab m] := (lat_append.mp (e ▸ hc)).2
    rw [show off (lid n m) = _ from h2.1]
    have e3 : codeLen [L.lab m] = 0 := rfl
    rw [e, codeLen_append _ [.lab m], e3, Nat.add_zero]
  have hcode : code (caseL n m tag ys done) = [.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)), jc .ne (lid n m)] ++
      (ys ++ [jm done]) := by simp [caseL, code, code_append, code_items]
  rw [hcode] at hi
  obtain ⟨i1, i2⟩ := itemsAt_append.mp hi
  refine (h.testJcc z (flag_tag hg) (by rw [hlab]; exact hend) i1).mono fun s' h' => ?_
  by_cases ht : t = tag
  · subst ht
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h' ⊢
    exact ⟨_, h', by simpa only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len,
      List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add, Nat.add_zero, Nat.reduceAdd] using i2⟩
  · have : (t != tag) = true := by simpa using ht
    rw [ite_eq_right ht]
    rw [this, ite_eq_left rfl, hlab] at h'
    exact h'

/-- **The dispatch chain.** -/
theorem cases_run (z : RunIn prof a img hi s0) {n : Nat} {t : UInt8} {done : UInt32}
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) : ∀ (tab : List (UInt8 × List Item)) (m : Nat) {k : Nat} {s : State},
    CS a lo hi c s0 k g F s → LAt img off n k (casesL n done m tab) → k + codeLen (casesL n done m tab) < img.size →
    ExecReach prof s (fun s' => match tab.find? (fun x => x.1 == t) with
      | some x => ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (x.2 ++ [jm done])
      | none => CS a lo hi c s0 (k + codeLen (casesL n done m tab)) g F s') := by
  intro tab
  induction tab with
  | nil => intro m k s h _ _; exact ExecReach.refl h
  | cons x tab ih =>
    intro m k s h hc hend
    rw [casesL] at hc hend ⊢
    rw [codeLen_append] at hend ⊢
    obtain ⟨c1, c2⟩ := lat_append.mp hc
    refine ExecReach.trans (ExecReach.of_steps (case_run z h hg c1 (by omega))) fun s1 h1 => ?_
    by_cases ht : t = x.1
    · rw [ite_eq_left ht] at h1
      have : (x.1 == t) = true := by simp [ht]
      simp only [List.find?_cons, this]
      exact ExecReach.refl h1
    · rw [ite_eq_right ht] at h1
      have : (x.1 == t) = false := by simpa using fun e => ht e.symm
      simp only [List.find?_cons, this]
      rw [← Nat.add_assoc] at hend ⊢
      exact ih (m + 1) h1 c2 hend

#trjitt_verify_axioms cases_run
#trjitt_verify_axioms CS.insns
#trjitt_verify_axioms CS.testJcc

end

end Trjitt.Backend.X64ColdSim
