import Trjitt.Decompile.FissionTapeCall

/-!
# A program's run

`run_spec`: where the checker takes a program from its entry to its exit, the machine goes, on every
input the facts hold of.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## What is counted only grows -/

structure Keeps (τ τ' : XSt) : Prop where
  used : τ.used ≤ τ'.used
  hops : τ'.hops = τ.hops
  calls : ∃ l, τ'.calls = l ++ τ.calls

theorem Keeps.refl (τ : XSt) : Keeps τ τ := ⟨Nat.le_refl _, rfl, [], rfl⟩
theorem Keeps.trans {a b c : XSt} (h : Keeps a b) (g : Keeps b c) : Keeps a c :=
  ⟨Nat.le_trans h.used g.used, g.hops.trans h.hops, by
    obtain ⟨l, hl⟩ := h.calls
    obtain ⟨k, hk⟩ := g.calls
    exact ⟨k ++ l, by rw [hk, hl, List.append_assoc]⟩⟩
theorem Keeps.of_same {a b : XSt} (h : SameRest a b) : Keeps a b := ⟨Nat.le_of_eq h.used.symm, h.hops, [], h.calls⟩

theorem Keeps.charge {E : World} {τ τ' : XSt} (h : Keeps τ τ') : charge E τ ≤ charge E τ' := by
  have := h.used
  obtain ⟨l, hl⟩ := h.calls
  simp only [FissionCert.charge, h.hops, hl, List.map_append, List.sum_append]
  omega

section
variable {E : World} {F : FEnv} {τ τ' : XSt}

theorem pin_keeps (r : Reg) : Spec E (pin F τ r) fun q => Keeps τ q.2 := by
  unfold pin
  refine Spec.bind Spec.trivial fun x _ => Spec.bind Spec.trivial fun t _ => ?_
  split
  · exact Spec.pure ⟨Nat.le_refl _, rfl, [], rfl⟩
  · exact Spec.fail

theorem aluStep_keeps (i : Insn) : Spec E (aluStep F i τ) fun τ' => Keeps τ τ' := by
  have k : ∀ (d : Reg) (x : Atom), Keeps τ (τ.put d x) := fun _ _ => ⟨Nat.le_refl _, rfl, [], rfl⟩
  unfold aluStep
  split
  · exact Spec.pure ⟨Nat.le_refl _, rfl, [], rfl⟩
  split
  · split
    · exact Spec.pure (k _ _)
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
  · split
    · exact Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
  · split
    · exact Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
  · split
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure (k _ _)
  · exact Spec.fail

theorem charged_keeps (cost : Nat) : Keeps τ (τ.charged cost) := ⟨by simp only [XSt.charged]; omega, rfl, [], rfl⟩

theorem put_keeps (r : Reg) (x : Atom) : Keeps τ (τ.put r x) := ⟨Nat.le_refl _, rfl, [], rfl⟩

theorem written_keeps {τ1 : XSt} (h : Keeps τ τ1) {p : Place} {i : Nat} {cs : List Cell} {r : Reg} {x : Atom} :
    Spec E (ofExcept (writeCells F p i cs τ1) >>= fun t => (pure (t.put r x) : TM XSt)) fun τ' => Keeps τ τ' :=
  Spec.bind (Spec.except fun _ hc => h.trans (.of_same (writeCells_same _ _ _ hc))) fun _ h' => Spec.pure (h'.trans (put_keeps _ _))

theorem ret_keeps {τ1 : XSt} (h : Keeps τ τ1) (r : Option (List Cell)) (p : ByteArray) : Keeps τ { τ1 with ret := r, retPid := p } := ⟨h.used, h.hops, h.calls⟩

theorem putCreated_keeps (τ : XSt) (out : UInt64) (cs : List Cell) : Spec E (putCreated F τ out cs) fun τ' => Keeps τ τ' := by
  unfold putCreated
  split
  · exact written_keeps (charged_keeps _)
  · exact Spec.fail

theorem createTo_keeps (τ : XSt) (h : ByteArray) (out : UInt64) : Spec E (createTo F τ h out) fun τ' => Keeps τ τ' := by
  unfold createTo
  exact Spec.ite (fun _ => Spec.pure ((charged_keeps _).trans (put_keeps _ _))) fun _ => Spec.guard fun _ => putCreated_keeps _ _ _

theorem putFound_keeps (τ : XSt) (out bp : UInt64) (cost : Nat) (more : List Atom) (cs : List Cell) (b : Cell) :
    Spec E (putFound F τ out bp cost more cs b) fun τ' => Keeps τ τ' := by
  unfold putFound
  split
  · split
    · refine Spec.guard fun _ => Spec.bind (Spec.except fun _ hc => (charged_keeps cost).trans (.of_same (writeCells_same _ _ _ hc))) fun τ1 g =>
        Spec.bind (Spec.except fun _ hc => g.trans (.of_same (writeCells_same _ _ _ hc))) fun τ2 g => Spec.pure ?_
      obtain ⟨l, hl⟩ := g.calls
      exact ⟨g.used, g.hops, more ++ l, by show more ++ τ2.calls = _; rw [hl, List.append_assoc]⟩
    · exact Spec.fail
  · exact Spec.fail

theorem hashTo_keeps (τ : XSt) (cost : Nat) (h : ByteArray) (out : UInt64) : Spec E (hashTo F τ cost h out) fun τ' => Keeps τ τ' := by
  unfold hashTo
  split
  · exact Spec.guard fun _ => written_keeps (charged_keeps _)
  · exact Spec.fail

theorem sysCall_keeps (k : UInt32) : Spec E (sysCall F τ k) fun τ' => Keeps τ τ' := by
  have copy : ∀ far, Spec E (sysCopy F far τ) fun τ' => Keeps τ τ' := fun far => by
    unfold sysCopy
    refine Spec.bind (pin_keeps 3) fun q h => ?_
    dsimp only
    split
    · exact Spec.pure ((h.trans (charged_keeps _)).trans (put_keeps _ _))
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
        Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => written_keeps (h.trans (charged_keeps _))
  delta sysCall
  refine Spec.ite (fun _ => copy true) fun _ => Spec.ite (fun _ => copy false) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ =>
    Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ =>
    Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ => Spec.ite (fun _ => ?_) fun _ =>
    Spec.ite (fun _ => ?_) fun _ => Spec.fail
  · unfold sysSet
    refine Spec.bind (pin_keeps 3) fun q h => ?_
    dsimp only
    split
    · exact Spec.pure ((h.trans (charged_keeps _)).trans (put_keeps _ _))
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
        Spec.bind Spec.trivial fun _ _ => written_keeps (h.trans (charged_keeps _))
  · unfold sysCmp
    refine Spec.bind (pin_keeps 3) fun q h => ?_
    dsimp only
    refine Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
      Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
    split
    · exact Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
        Spec.bind Spec.trivial fun _ _ => written_keeps (h.trans (charged_keeps _))
    · exact Spec.fail
  · unfold sysLog
    refine Spec.bind (pin_keeps 1) fun q h => ?_
    obtain ⟨ptr, τ1⟩ := q
    dsimp only
    refine Spec.bind (pin_keeps 2) fun q' h' => ?_
    obtain ⟨len, τ2⟩ := q'
    dsimp only
    split
    · refine Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => ?_
      split
      · exact Spec.guard fun _ => Spec.pure (((h.trans h').trans (charged_keeps _)).trans (put_keeps _ _))
      · exact Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => Spec.pure (((h.trans h').trans (charged_keeps _)).trans (put_keeps _ _))
    · exact Spec.fail
  · unfold sysLogPubkey
    refine Spec.bind (pin_keeps 1) fun q h => ?_
    dsimp only
    split
    · exact Spec.pure ((h.trans (charged_keeps _)).trans (put_keeps _ _))
    · exact Spec.fail
  · unfold sysClock
    refine Spec.bind (pin_keeps 1) fun q h => ?_
    dsimp only
    refine Spec.guard fun _ => ?_
    split
    · exact Spec.guard fun _ => written_keeps (h.trans (charged_keeps _))
    · exact Spec.fail
  · unfold sysFind
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.bind (pin_keeps 3) fun q3 h3 =>
      Spec.bind (pin_keeps 4) fun q4 h4 => Spec.bind (pin_keeps 5) fun q5 h5 => ?_
    have hk := (((h1.trans h2).trans h3).trans h4).trans h5
    unfold findAt
    refine Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
    split
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => (putFound_keeps _ _ _ _ _ _ _).mono fun _ h => hk.trans h
    · refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
      split
      · exact Spec.guard fun _ => (putFound_keeps _ _ _ _ _ _ _).mono fun _ h => hk.trans h
      · exact Spec.fail
  · unfold sysCreate
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.bind (pin_keeps 3) fun q3 h3 =>
      Spec.bind (pin_keeps 4) fun q4 h4 => ?_
    have hk := ((h1.trans h2).trans h3).trans h4
    unfold createAt
    refine Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
    split
    · exact Spec.bind Spec.trivial fun _ _ => (putCreated_keeps _ _ _).mono fun _ h => hk.trans h
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => (createTo_keeps _ _ _).mono fun _ h => hk.trans h
  · unfold sysRent
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.guard fun _ => ?_
    split
    · exact Spec.guard fun _ => written_keeps (h1.trans (charged_keeps _))
    · exact Spec.fail
  · unfold sysGetSysvar
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.bind (pin_keeps 3) fun q3 h3 =>
      Spec.bind (pin_keeps 4) fun q4 h4 => Spec.bind Spec.trivial fun _ _ => ?_
    split
    · refine Spec.guard fun _ => ?_
      split
      · exact written_keeps (((((h1.trans h2).trans h3).trans h4)).trans (charged_keeps _))
      · exact Spec.fail
    · exact Spec.fail
  · unfold sysSetRet
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.guard fun _ => ?_
    split
    · exact Spec.bind Spec.trivial fun _ _ => Spec.pure (ret_keeps (((h1.trans h2).trans (charged_keeps _)).trans (put_keeps _ _)) _ _)
    · exact Spec.fail
  · unfold sysGetRet
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.bind (pin_keeps 3) fun q3 h3 => ?_
    have hk := (h1.trans h2).trans h3
    split
    · refine Spec.guard fun _ => ?_
      dsimp only
      refine Spec.ite (fun _ => Spec.pure ((hk.trans (charged_keeps _)).trans (put_keeps _ _))) fun _ => Spec.guard fun _ => ?_
      split
      · split
        · exact Spec.bind (Spec.except fun _ hc => (hk.trans (charged_keeps _)).trans (.of_same (writeCells_same _ _ _ hc))) fun _ g => written_keeps g
        · exact Spec.fail
      · exact Spec.fail
    · exact Spec.fail
  · unfold sysLogData
    refine Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ =>
      Spec.bind Spec.trivial fun _ _ => Spec.guard fun _ => Spec.pure (((h1.trans h2).trans (charged_keeps _)).trans (put_keeps _ _))
  · unfold sysSha
    exact Spec.bind (pin_keeps 1) fun q1 h1 => Spec.bind (pin_keeps 2) fun q2 h2 => Spec.bind (pin_keeps 3) fun q3 h3 => Spec.guard fun _ =>
      Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => (hashTo_keeps _ _ _ _).mono fun _ h => ((h1.trans h2).trans h3).trans h
  · exact Spec.pure ((charged_keeps _).trans (put_keeps _ _))

theorem putOuts_keeps (j at' : Nat) : ∀ (l : List Nat) (τ : XSt), Spec E (applyCall.putOuts j F at' l τ) fun τ' => Keeps τ τ' := by
  intro l
  induction l with
  | nil => intro τ; exact Spec.pure (.refl _)
  | cons i l ih =>
    intro τ
    unfold applyCall.putOuts
    dsimp only
    split
    · refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ =>
        Spec.bind (Spec.except fun _ hc => Keeps.of_same (writeCells_same _ _ _ hc)) fun τ1 h1 => (ih τ1).mono fun _ h2 => h1.trans h2
    · exact Spec.fail

def Next.st : Next → XSt
  | .go τ | .done τ => τ

/-- An inner call never gives units back. -/
def Grows (F : FEnv) (E : World) : Prop := ∀ (τ : XSt) (r : Bool), Spec E (F.cpi τ r) fun n => charge E τ ≤ charge E n.st

theorem step_grows (hg : Grows F E) : Spec E (step F τ) fun n => charge E τ ≤ charge E n.st := by
  have nx : ∀ i : Insn, Keeps τ (τ.next i) := fun i => ⟨by simp only [XSt.next]; omega, rfl, [], rfl⟩
  have st : ∀ (w : MemWidth) (d : Reg) (off : Int16) (v : Option Atom), Spec E (store F τ w d off v) fun τ' => Keeps τ τ' := fun w d off v => by
    unfold store
    refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun q _ => Spec.bind Spec.trivial fun _ _ => Spec.except fun _ hc => ?_
    have h := Keeps.of_same (writeCells_same _ _ _ hc)
    exact ⟨by have := h.used; simp only [XSt.put] at this; omega, h.hops, h.calls⟩
  have br : ∀ (w32 : Bool) (c : JmpCond) (a b : Atom) (off : Int16), Spec E (branch F τ w32 c a b off) fun n => charge E τ ≤ charge E n.st :=
      fun w32 c a b off => by
    have one : ∀ pc, charge E τ ≤ charge E (Next.go { τ with used := τ.used + 1, pc := pc }).st := fun pc =>
      Keeps.charge ⟨by simp only [Next.st]; omega, rfl, [], rfl⟩
    unfold branch
    split
    · exact Spec.pure (one _)
    · refine Spec.bind Spec.trivial fun n _ => ?_
      split
      · refine Spec.bind Spec.trivial fun _ _ => ?_
        split
        · exact Spec.pure (one _)
        · exact Spec.fail
      · refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure ?_
        simp only [Next.st, charge, List.map_cons, List.sum_cons]
        omega
  have en : ∀ (r10 : Atom) (tgt : Nat), Keeps τ (enter τ r10 tgt) := fun _ _ => ⟨by simp only [enter]; omega, rfl, [], rfl⟩
  unfold step
  refine Spec.guard fun _ => ?_
  split
  · rename_i i _
    split
    · exact Spec.bind (aluStep_keeps _) fun _ h => Spec.pure ((nx _).trans h).charge
    · exact Spec.bind (aluStep_keeps _) fun _ h => Spec.pure ((nx _).trans h).charge
    · exact Spec.bind (aluStep_keeps _) fun _ h => Spec.pure ((nx _).trans h).charge
    · exact Spec.bind (aluStep_keeps _) fun _ h => Spec.pure ((nx _).trans h).charge
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure ((nx _).trans (put_keeps _ _)).charge
    · exact Spec.pure ((nx _).trans (put_keeps _ _)).charge
    · refine Spec.bind (P := fun τ' => Keeps τ τ') ?_ fun _ h => Spec.pure h.charge
      unfold ldx
      refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
      split
      · exact Spec.bind Spec.trivial fun _ _ => Spec.pure ⟨by simp only [XSt.put]; omega, rfl, [], rfl⟩
      · refine Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
        split
        · exact Spec.pure ⟨by simp only [XSt.put]; omega, rfl, [], rfl⟩
        · exact Spec.bind Spec.trivial fun _ _ => Spec.pure ⟨by simp only [XSt.put]; omega, rfl, [], rfl⟩
    · exact Spec.bind (st _ _ _ _) fun _ h => Spec.pure h.charge
    · exact Spec.bind (st _ _ _ _) fun _ h => Spec.pure h.charge
    · exact Spec.pure (Keeps.charge ⟨by simp only [Next.st]; omega, rfl, [], rfl⟩)
    · exact Spec.bind Spec.trivial fun _ _ => br _ _ _ _ _
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => br _ _ _ _ _
    · exact Spec.bind Spec.trivial fun _ _ => br _ _ _ _ _
    · exact Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => br _ _ _ _ _
    · refine Spec.guard fun _ => Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => ?_
      split
      · refine Spec.bind (P := fun τ' => charge E τ ≤ charge E τ') ?_ fun _ h => Spec.pure h
        unfold applyCall
        dsimp only
        split
        · split
          case h_2 => exact Spec.fail
          refine Spec.bind (putOuts_keeps _ _ _ _) fun τ1 h1 => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure ?_
          have h2 := h1.charge (E := E)
          simp only [charge, List.map_cons, List.sum_cons] at h2 ⊢
          omega
        · exact Spec.fail
      · exact Spec.pure (en _ _).charge
    · refine Spec.guard fun _ => Spec.bind (pin_keeps _) fun q h => ?_
      dsimp only
      refine Spec.guard fun _ => Spec.bind Spec.trivial fun _ _ => Spec.bind Spec.trivial fun _ _ => Spec.pure ?_
      exact (h.trans (show Keeps q.2 (enter q.2 _ _) from ⟨by simp only [enter]; omega, rfl, [], rfl⟩)).charge
    · split
      · exact hg _ _
      · exact Spec.bind (sysCall_keeps _) fun _ h => Spec.pure h.charge
    · split
      · exact Spec.pure (Keeps.charge ⟨by simp only [Next.st]; omega, rfl, [], rfl⟩)
      · exact Spec.pure (Keeps.charge ⟨by simp only [Next.st]; omega, rfl, [], rfl⟩)
  · exact Spec.fail

theorem run_grows (hg : Grows F E) : ∀ (n : Nat) (τ : XSt), Spec E (run F n τ) fun τ' => charge E τ ≤ charge E τ' := by
  intro n
  induction n with
  | zero => intro τ; exact Spec.fail
  | succ n ih =>
    intro τ
    unfold run
    refine Spec.bind (step_grows hg) fun x hx => ?_
    split
    · exact Spec.pure hx
    · exact (ih _).mono fun _ h => Nat.le_trans hx h

/-! ## A call that is re-run -/

/-- The tape's re-runs came to what its values say. -/
def CallsOk (E : World) (X : XEnv) : Prop :=
  ∀ j, j < X.calls.size → X.calls[j]!.spec.derive = none → ∀ P, X.Ps[X.calls[j]!.spec.prog]? = some P →
    ∃ k r0 outs, replay P X.calls[j]!.spec (X.calls[j]!.regs.map (Atom.val E)) (X.calls[j]!.ins.map (Atom.val E)) = some (k, r0, outs) ∧
      E.T.getD X.calls[j]!.at' 0 = r0 ∧ (∀ i, i < X.calls[j]!.spec.nres → E.T.getD (X.calls[j]!.at' + 1 + i) 0 = outs.getD i 0) ∧
      E.T.getD (X.calls[j]!.at' + 1 + X.calls[j]!.spec.nres) 0 = k.toUInt64

variable {δ : Nat → Int} {c0 : Int} {s : VmState} {sys : SyscallHandler}

/-- What a found call has in common with the one at hand. -/
structure Found (F : FEnv) (E : World) (s : VmState) (τ : XSt) (tgt : Nat) (r10 : UInt64) (args : List (Option Atom)) (j : Nat) : Prop where
  lt : j < F.X.calls.size
  plain : F.X.calls[j]!.spec.derive = none
  entry : F.X.calls[j]!.spec.entry = tgt
  prog : F.X.calls[j]!.spec.prog = F.pi
  r10 : F.X.calls[j]!.spec.r10 = r10
  regs : argsAre F.X.calls[j]!.spec.unread F.X.calls[j]!.regs.toList args = true
  ins : F.X.calls[j]!.ins.size = F.X.calls[j]!.spec.ins.size
  vals : ∀ i, i < F.X.calls[j]!.spec.ins.size → ∃ r o, Sym.loadRegion F.cx F.X.calls[j]!.spec.ins[i]!.1 F.X.calls[j]!.spec.ins[i]!.2.1.bytes = some (r, o) ∧
    (F.X.calls[j]!.ins[i]!).val E = readInput (rgnData s.mem r) F.X.calls[j]!.spec.ins[i]!.2.1 o

theorem sameIns_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (c : CanonCall) : ∀ l : List Nat,
    Spec E (sameIns F τ c l) fun b => b = true → ∀ i ∈ l, ∃ r o, Sym.loadRegion F.cx c.spec.ins[i]!.1 c.spec.ins[i]!.2.1.bytes = some (r, o) ∧
      (c.ins[i]!).val E = readInput (rgnData s.mem r) c.spec.ins[i]!.2.1 o := by
  intro l
  induction l with
  | nil => exact Spec.pure fun _ i hi => by cases hi
  | cons i l ih =>
    unfold sameIns
    split
    · exact Spec.pure fun h => by cases h
    · rename_i r o hreg
      split
      · exact Spec.pure fun h => by cases h
      · rename_i cs hcs
        split
        · exact Spec.pure fun h => by cases h
        · obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
          have hfit := (Sym.load_dispatch hG hreg).2
          rw [shape_size hF] at hfit
          refine Spec.bind (read_word hX h (wr := false) (show PlaceAt F E _ false r o (.flat r o) from ⟨rfl, rfl⟩) hfit hcs) fun x hx => ?_
          split
          · rename_i e
            refine ih.mono fun b hb hbt k hk => ?_
            rcases List.mem_cons.mp hk with rfl | hk
            · exact ⟨r, o, hreg, by rw [← e]; exact hx⟩
            · exact hb hbt k hk
          · exact Spec.pure fun h => by cases h

theorem findCall_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (tgt : Nat) (r10 : UInt64) (args : List (Option Atom)) : ∀ n, n ≤ F.X.calls.size →
    Spec E (findCall F τ tgt r10 args n) fun o => ∀ j, o = some j → Found F E s τ tgt r10 args j := by
  intro n
  induction n with
  | zero => intro _; exact Spec.pure fun j hj => by cases hj
  | succ n ih =>
    intro hn
    unfold findCall
    dsimp only
    split
    · rename_i hc
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
      refine Spec.bind (sameIns_spec hX hF h _ _) fun b hb => ?_
      split
      · rename_i hbt
        refine Spec.pure fun j hj => ?_
        cases hj
        exact ⟨by omega, c0, c1, c2, c3, c4, c5, fun i hi => hb hbt i (List.mem_range.mpr hi)⟩
      · exact ih (by omega)
    · exact ih (by omega)

theorem rrun_le {P : Prog} {c : CallSpec} {iv : Array UInt64} : ∀ (fuel k : Nat) (r : RSt) (k' : Nat) (t : RSt),
    rrun P c iv fuel k r = some (k', t) → k' ≤ k + fuel := by
  intro fuel
  induction fuel with
  | zero => intro k r k' t h; cases h
  | succ fuel ih =>
    intro k r k' t h
    unfold rrun at h
    split at h
    · cases h
    · cases h; omega
    · have := ih _ _ _ _ h; omega

/-- What `calleeOk` found, as the simulation needs it. -/
theorem calleeOk_spec {C : CalleeEnv} {args : List Atom} (h : calleeOk C args = true) : args.length = 5 ∧
    ∃ S : Stand → Prop, (∀ d pc A, S (d, pc, A) → ∃ l, succs C d pc A = some l ∧ ∀ q ∈ l, Within S q) ∧
      Within S (0, C.spec.entry, { r := [.undef, avOf C.spec.unread args 0, avOf C.spec.unread args 1, avOf C.spec.unread args 2, avOf C.spec.unread args 3, avOf C.spec.unread args 4, .undef, .undef, .undef, .undef, .const C.spec.r10] }) ∧
      cellsOk C = true ∧ retsOk C.spec = true := by
  unfold calleeOk at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  generalize explore C _ _ _ = m at h1 h2
  refine ⟨h4, fun q => ∃ t : UInt64, m[(q.1, q.2.1, t)]? = some q.2.2, fun d pc A hA => ?_, ?_, h3, h5⟩
  · obtain ⟨t, hA⟩ := hA
    unfold closed at h2
    rw [List.all_eq_true] at h2
    have := h2 ((d, pc, t), A) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hA)
    dsimp only at this
    split at this
    · cases this
    · rename_i l hl
      refine ⟨l, hl, fun q hq => ?_⟩
      have := List.all_eq_true.mp this q hq
      split at this
      · cases this
      · rename_i B hB
        exact ⟨B, ⟨_, hB⟩, this⟩
  · cases hB : m[standKey C (0, C.spec.entry, _)]? with
    | none => rw [hB] at h1; cases h1
    | some B => rw [hB] at h1; exact ⟨B, ⟨_, hB⟩, h1⟩

theorem getElem!_mem' {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h]; exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

theorem cellAt_spec {C : CalleeEnv} {q : UInt64 × MemWidth} (h : (cellAt C q).isSome = true) :
    ∃ r o, cellAt C q = some (r, o) ∧ Sym.loadRegion C.F.cx q.1 q.2.bytes = some (r, o) ∧ (r = .stack → o + q.2.bytes.toNat ≤ C.own) := by
  obtain ⟨⟨r, o⟩, hc⟩ := Option.isSome_iff_exists.mp h
  refine ⟨r, o, hc, ?_⟩
  unfold cellAt at hc
  split at hc
  · rename_i r' o' h1
    split at hc
    · rename_i h2
      cases hc
      exact ⟨h1, fun e => by rcases h2.2 with g | g; exact absurd e g; exact g⟩
    · cases hc
  · cases hc

theorem cellsApart_symm {C : CalleeEnv} {p q : UInt64 × MemWidth} (h : cellsApart C p q = true) : cellsApart C q p = true := by
  unfold cellsApart at h ⊢
  split at h
  · rename_i r o r' o' h1 h2
    rw [h1, h2]
    simp only [decide_eq_true_eq] at h ⊢
    rcases h with h | h | h
    · exact .inl fun e => h e.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · cases h

theorem pairwise_get {α : Type} [Inhabited α] {R : α → α → Prop} (sym : ∀ {a b}, R a b → R b a) {a : Array α} (h : a.toList.Pairwise R) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (hij : i ≠ j) : R a[i]! a[j]! := by
  rw [List.pairwise_iff_getElem] at h
  rw [getElem!_pos a i hi, getElem!_pos a j hj]
  rcases Nat.lt_or_gt_of_ne hij with g | g
  · have := h i j (by simpa using hi) (by simpa using hj) g
    simpa using this
  · have := h j i (by simpa using hj) (by simpa using hi) g
    exact sym (by simpa using this)

/-- A stack byte the filtered state still names, or does not know. -/
theorem stackCell_filter (own : Nat) (j : Nat) :
    stackCell { τ with stack := τ.stack.filter fun o _ => o < own, stk0 := min τ.stk0 own } j = if j < own then stackCell τ j else .unk := by
  unfold stackCell
  simp only [Std.HashMap.getElem?_filter']
  by_cases h : j < own
  · rw [if_pos h]
    cases τ.stack[j]? with
    | none =>
      simp only [Option.filter_none]
      by_cases g : j < τ.stk0
      · rw [if_pos (by omega), if_pos g]
      · rw [if_neg (by omega), if_neg g]
    | some c => simp only [h, decide_true, Option.filter_some, if_true]
  · rw [if_neg h]
    cases τ.stack[j]? with
    | none => simp only [Option.filter_none]; rw [if_neg (by omega)]
    | some c => simp [h]; omega

theorem putOuts_spec (hX : XOk E F.X δ) (hF : FOk F) {j at' : Nat} {t : VmState}
    (hv : ∀ i, i < F.X.calls[j]!.spec.outs.size → ∀ g o, Sym.storeRegion F.cx F.X.calls[j]!.spec.outs[i]!.1 F.X.calls[j]!.spec.outs[i]!.2.bytes = some (g, o) →
      WordIs (E.T.getD (at' + 1 + i) 0) (fun q => bytesOf t.mem g (o + q)) F.X.calls[j]!.spec.outs[i]!.2.bytes.toNat) :
    ∀ (l : List Nat) (τ : XSt) (B : Rgn → Nat → UInt8) (Mc : Mem), (∀ i ∈ l, i < F.X.calls[j]!.spec.outs.size) → MemRel F E τ B Mc →
      Spec E (applyCall.putOuts j F at' l τ) fun τ' => ∃ B' Mc', MemRel F E τ' B' Mc' ∧ SameRest τ τ' ∧
        ∀ g q, (B' g q = B g q ∧ ∀ i ∈ l, ∀ o, Sym.storeRegion F.cx F.X.calls[j]!.spec.outs[i]!.1 F.X.calls[j]!.spec.outs[i]!.2.bytes = some (g, o) →
          ¬ (o ≤ q ∧ q < o + F.X.calls[j]!.spec.outs[i]!.2.bytes.toNat)) ∨ B' g q = bytesOf t.mem g q := by
  intro l
  induction l with
  | nil => intro τ B Mc _ m; exact Spec.pure ⟨B, Mc, m, same_refl _, fun g q => .inl ⟨rfl, fun i hi => by cases hi⟩⟩
  | cons i l ih =>
    intro τ B Mc hl m
    have hi := hl i List.mem_cons_self
    unfold applyCall.putOuts
    dsimp only
    split
    · rename_i r o hreg
      refine Spec.bind (node_spec _) fun x hx => Spec.bind Spec.table fun tb ok => Spec.bind (Spec.except (P := fun τ1 =>
        writeCells F (.flat r o) 0 ((List.range F.X.calls[j]!.spec.outs[i]!.2.bytes.toNat).map (storeCell F tb x)) τ = .ok τ1) fun _ h => h) fun τ1 h1 => ?_
      have hw := hv i hi r o hreg
      have hwd := width_pos F.X.calls[j]!.spec.outs[i]!.2
      simp only [Node.val] at hx
      obtain ⟨B1, Mc1, m1, s1, e1⟩ := writeCells_sound hX hF.frame (len := F.X.calls[j]!.spec.outs[i]!.2.bytes.toNat)
        (show PlaceAt F E _ true r o (.flat r o) from ⟨rfl, rfl⟩) (b := fun q => bytesOf t.mem r (o + q)) _ 0 τ B Mc m (by simp) (fun q hq => by
          simp only [List.length_map, List.length_range] at hq
          simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
          have := storeCell_spec hX.wins ok x (i := q) (by omega)
          rw [hx, hw q (by omega), if_pos hq] at this
          exact this) h1
      refine (ih τ1 B1 Mc1 (fun k hk => hl k (List.mem_cons_of_mem _ hk)) m1).mono fun τ' h' => ?_
      obtain ⟨B', Mc', m', s', e'⟩ := h'
      refine ⟨B', Mc', m', ⟨s'.pc.trans s1.pc, s'.regs.trans s1.regs, s'.frames.trans s1.frames, s'.stk0.trans s1.stk0,
        s'.used.trans s1.used, s'.hops.trans s1.hops, s'.calls.trans s1.calls, s'.ret.1.trans s1.ret.1, s'.ret.2.trans s1.ret.2⟩, fun g q => ?_⟩
      rcases e' g q with ⟨a, b⟩ | a
      · rw [e1] at a
        simp only [Nat.add_zero, List.length_map, List.length_range] at a
        split at a
        · rename_i hc
          refine .inr (a.trans ?_)
          rw [hc.1, show o + (q - o) = q by omega]
        · rename_i hc
          refine .inl ⟨a, fun k hk o' ho' => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · rw [hreg] at ho'
            cases ho'
            exact fun h => hc ⟨rfl, h.1, h.2⟩
          · exact b k hk o' ho'
      · exact .inr a
    · exact Spec.fail

theorem Goes.trans {τ1 τ2 : XSt} {s1 : VmState} {k : Nat} (h : ∀ fuel, runFuel F.P.p sys (k + fuel) s = runFuel F.P.p sys fuel s1)
    (g : Sim F E c0 τ2 s1) (hc : charge E τ1 + k ≤ charge E τ2) : Goes F E sys c0 τ1 τ2 s := ⟨s1, k, h, g, hc⟩

theorem applyCall_charge {c : CanonCall} {τ1 : XSt} {own : Nat} {r0 k : Atom} {rs : Array (Option Atom)} {pc : Nat}
    (h : SameRest { τ with stack := τ.stack.filter fun o _ => o < own, stk0 := min τ.stk0 own } τ1) (hu : τ1.used = τ.used) :
    charge E { τ1 with regs := rs, pc := pc, used := τ1.used + 1, calls := k :: τ1.calls } = charge E τ + 1 + (k.val E).toNat := by
  have h1 := h.hops
  have h2 := h.calls
  simp only at h1 h2
  simp only [charge, List.map_cons, List.sum_cons, h1, h2, hu]
  omega

theorem clear6 (a : Array (Option Atom)) (h : a.size = 11) (x : Option Atom) (i : Nat) (hi : i < 11) :
    (((List.range 6).foldl (fun a i => a.set! i none) a).set! 0 x).getD i none = if i = 0 then x else if i < 6 then none else a.getD i none := by
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, h]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 800000 in
/-- What the call leaves, on the machine. -/
structure Called (F : FEnv) (E : World) (c : CanonCall) (own : Nat) (quiet : Bool) (s s2 : VmState) (k' : Nat) : Prop where
  cu : s2.cu.toInt = s.cu.toInt - 1 - k'
  pc : s2.pc = s.pc + 1
  nframes : s2.frames.size = s.frames.size
  frames : ∀ i, i < s.frames.size → s2.frames[i]! = s.frames[i]!
  nregs : s2.regs.size = 11
  r0 : quiet = false → s2.regs[0]! = E.T.getD c.at' 0
  r6 : s2.regs[6]! = s.regs[6]!
  r7 : s2.regs[7]! = s.regs[7]!
  r8 : s2.regs[8]! = s.regs[8]!
  r9 : s2.regs[9]! = s.regs[9]!
  r10 : s2.regs[10]! = s.regs[10]!
  shape : Shaped F s2.mem
  outs : ∀ i, i < c.spec.outs.size → ∀ g o, Sym.storeRegion F.cx c.spec.outs[i]!.1 c.spec.outs[i]!.2.bytes = some (g, o) →
    WordIs (E.T.getD (c.at' + 1 + i) 0) (fun q => bytesOf s2.mem g (o + q)) c.spec.outs[i]!.2.bytes.toNat
  same : ∀ g q, (g = .stack ∧ own ≤ q) ∨ (∃ i o, i < c.spec.outs.size ∧
      Sym.storeRegion F.cx c.spec.outs[i]!.1 c.spec.outs[i]!.2.bytes = some (g, o) ∧ o ≤ q ∧ q < o + c.spec.outs[i]!.2.bytes.toNat) ∨
    bytesOf s2.mem g q = bytesOf s.mem g q
  rd : s2.returnData = s.returnData ∧ s2.returnProgramId = s.returnProgramId
  rets : ∀ q, q < c.spec.rets.length → s2.regs[(c.spec.rets.getD q 0).toNat]! = E.T.getD (c.at' + 1 + c.spec.outs.size + q) 0

theorem call_run (hF : FOk F) (h : Sim F E c0 τ s) {c : CanonCall} {tgt own : Nat} {quiet fine : Bool} (hi : At F s (.callImm tgt))
    (ht : tgt < F.P.p.numSlots ∧ F.P.p.insns[tgt]!.isNone = false) (hd : τ.frames.size + 1 < F.P.p.cfg.maxCallDepth) {r10 : UInt64}
    (hr : r10 = s.regs[10]! + callFrameBump F.P.p.version F.P.p.cfg) (jentry : c.spec.entry = tgt) (jr10 : c.spec.r10 = r10)
    (jregs : argsAre c.spec.unread c.regs.toList (τ.regs.toList.drop 1 |>.take 5) = true) (jins : c.ins.size = c.spec.ins.size)
    (jvals : ∀ i, i < c.spec.ins.size → ∃ r o, Sym.loadRegion F.cx c.spec.ins[i]!.1 c.spec.ins[i]!.2.1.bytes = some (r, o) ∧
      (c.ins[i]!).val E = readInput (rgnData s.mem r) c.spec.ins[i]!.2.1 o)
    (hok : calleeOk { F := F, spec := c.spec, ins := c.ins, depth := τ.frames.size, own := own, quiet := quiet, fine := fine } c.regs.toList = true)
    {k' : Nat} {r0 : UInt64} {outs : Array UInt64}
    (hrep : replay F.P c.spec (c.regs.map (Atom.val E)) (c.ins.map (Atom.val E)) = some (k', r0, outs))
    (hT0 : E.T.getD c.at' 0 = r0) (hTo : ∀ i, i < c.spec.nres → E.T.getD (c.at' + 1 + i) 0 = outs.getD i 0)
    (hroom : ((charge E τ + 1 + k' : Nat) : Int) ≤ c0) :
    ∃ s2, (∀ fuel, runFuel F.P.p sys (k' + 1 + fuel) s = runFuel F.P.p sys fuel s2) ∧ Called F E c own quiet s s2 k' := by
  let C : CalleeEnv := { F := F, spec := c.spec, ins := c.ins, depth := τ.frames.size, own := own, quiet := quiet, fine := fine }
  obtain ⟨h5, S, hclosed, hstand, hcells, hrets⟩ := calleeOk_spec (C := C) hok
  unfold replay at hrep
  rw [Option.map_eq_some_iff] at hrep
  obtain ⟨⟨k', t⟩, hrun, he⟩ := hrep
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hr0, hout⟩ := he
  unfold cellsOk at hcells
  dsimp only at hcells
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcells
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hcells
  have insMem : ∀ i, i < c.spec.ins.size → (c.spec.ins[i]!.1, c.spec.ins[i]!.2.1) ∈ c.spec.ins.toList.map fun q => (q.1, q.2.1) := fun i hi =>
    List.mem_map.mpr ⟨_, getElem!_mem' hi, rfl⟩
  have ht1 := h.tick (by omega)
  have hcu := h.cu
  let f0 : CallFrame := ⟨s.regs[6]!, s.regs[7]!, s.regs[8]!, s.regs[9]!, s.regs[10]!, s.pc + 1⟩
  let s1 : VmState := { s with cu := s.cu - 1, regs := s.regs.set! 10 r10, pc := tgt, frames := s.frames.push f0 }
  have hstep : stepInsn F.P.p sys s = .cont s1 := by
    rw [stepInsn, if_neg ht1.1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
    have g1 : ¬ (decide (tgt ≥ F.P.p.numSlots) || F.P.p.insns[tgt]!.isNone) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ht.2]; exact ⟨by omega, by simp⟩
    have g2 : ¬ s.frames.size + 1 ≥ F.P.p.cfg.maxCallDepth := by rw [h.nframes]; omega
    simp only [g1, if_false, g2]
    simp only [s1, hr, f0]
    rfl
  have hC' : CallOk C S (c.ins.map (Atom.val E)) s f0 := {
    fok := hF, shape := h.shape, depth := h.nframes, closed := hclosed
    outs := fun i hi' => by
      obtain ⟨g1, g2⟩ := w1 _ (getElem!_mem' hi')
      obtain ⟨r, o, e1, e2, e3⟩ := cellAt_spec g1
      exact ⟨r, o, e1, e2, g2.trans e2, e3⟩
    ins := fun i hi' => by
      obtain ⟨r, o, e1, e2, e3⟩ := cellAt_spec (w2 _ (insMem i hi'))
      refine ⟨r, o, e1, e2, e3, ?_⟩
      obtain ⟨r', o', e4, e5⟩ := jvals i hi'
      have e2' : Sym.loadRegion F.cx c.spec.ins[i]!.1 c.spec.ins[i]!.2.1.bytes = some (r, o) := e2
      rw [e2'] at e4
      cases e4
      have hv : (c.ins.map (Atom.val E)).getD i 0 = (c.ins[i]!).val E := by
        have hi2 : i < c.ins.size := by rw [jins]; exact hi'
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi2, getElem!_pos c.ins i hi2]; rfl
      rw [hv, e5]
      exact readInput_is _ _ _
    apart := fun i k hi' hk hik => pairwise_get cellsApart_symm w3 hi' hk hik
    inout := fun i k hi' hk => by
      have := w4 _ (insMem i hi') _ (getElem!_mem' hk)
      rcases this with g | g
      · exact .inl g
      · exact .inr g
    known := fun i v hv => by
      have hv : c.ins.getD i (.v 0) = .k v := hv
      rw [Array.getD_eq_getD_getElem?] at hv ⊢
      rw [Array.getElem?_map]
      cases hq : c.ins[i]? with
      | none => rw [hq] at hv; cases hv
      | some a => rw [hq] at hv; obtain rfl : a = .k v := hv; rfl }
  have hreg : ∀ i, i < 5 → AVIs (avOf c.spec.unread c.regs.toList i) ((c.regs.map (Atom.val E)).getD i 0) s.regs[i + 1]! := fun i hi' => by
    have hi2 : i < c.regs.size := by simpa using (show i < c.regs.toList.length by omega)
    unfold argsAre at jregs
    rw [List.all_eq_true] at jregs
    have e1 := jregs i (List.mem_range.mpr hi')
    unfold avOf
    split
    · trivial
    rename_i hun
    rw [Bool.or_eq_true, decide_eq_true_eq] at e1
    replace e1 := e1.resolve_left hun
    have e2 : τ.regs.getD (i + 1) none = some c.regs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi', List.getElem?_drop, Nat.add_comm 1 i] at e1
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e1]
      simp [List.getD_eq_getElem?_getD, hi2]
    have e3 := h.rr.get e2
    have e4 : (c.regs.map (Atom.val E)).getD i 0 = c.regs[i].val E := by simp [Array.getD_eq_getD_getElem?, hi2]
    have e5 : c.regs.toList.getD i (.k 0) = c.regs[i] := by simp [List.getD_eq_getElem?_getD, hi2]
    rw [e4, e3, e5]
    cases c.regs[i] with
    | k v => exact ⟨rfl, rfl⟩
    | v n => rfl
  let rv := c.regs.map (Atom.val E)
  have hrel : CRel C S (c.ins.map (Atom.val E)) s f0 _ {
      pc := c.spec.entry
      regs := #[0, rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0, 0, 0, 0, 0, c.spec.r10]
      frames := #[], own := {}, out := Array.replicate c.spec.outs.size none } s1 := {
    pc := jentry.symm
    rn := rfl
    sn := by simp [s1, h.nregs]
    an := rfl
    regs := fun i hi' => by
      have e : (s.regs.set! 10 r10)[i]! = if 10 = i then r10 else s.regs[i]! := set!_get! _ _ _ _ (by rw [h.nregs]; exact hi')
      show AVIs _ _ (s.regs.set! 10 r10)[i]!
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact hreg 0 (by omega)
      · exact hreg 1 (by omega)
      · exact hreg 2 (by omega)
      · exact hreg 3 (by omega)
      · exact hreg 4 (by omega)
      · trivial
      · trivial
      · trivial
      · trivial
      · exact ⟨rfl, jr10.symm⟩
    stand := hstand
    calls := rfl
    nframes := by simp [s1, h.nframes, C]
    outer := fun i hi' => by
      have hi' : i < τ.frames.size := hi'
      show (s.frames.push f0)[i]! = _
      rw [Sym.push_get!, if_pos (by rw [h.nframes]; exact hi')]
    mine := by
      show (s.frames.push f0)[τ.frames.size]! = _
      rw [Sym.push_get!, if_neg (by rw [h.nframes]; omega), if_pos h.nframes.symm]
    frames := fun k hk => absurd hk (by simp)
    shape := h.shape
    consts := fun q hq => by cases hq
    own := fun n b hb => by simp at hb
    outn := by simp [C]
    outs := fun i v hi' hv => by
      have hi2 : i < c.spec.outs.size := hi'
      rw [getElem!_pos _ i (by simpa using hi2)] at hv
      simp at hv
    same := fun g q => .inr (.inr rfl)
    rd := ⟨rfl, rfl⟩ }
  obtain ⟨s2, q1, q2, q3, qr, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17⟩ := callee_sound (sys := sys) hC' hrel hrun (by
    show _ ≤ (s.cu - 1).toInt; rw [ht1.2]; omega)
  have run2 : ∀ fuel, runFuel F.P.p sys (k' + 1 + fuel) s = runFuel F.P.p sys fuel s2 := fun fuel => by
    rw [show k' + 1 + fuel = (k' + fuel) + 1 by omega, runFuel, hstep]
    exact q1 fuel
  refine ⟨s2, run2, ?_⟩
  exact {
    cu := by rw [q2]; show (s.cu - 1).toInt - _ = _; rw [ht1.2]
    pc := q3
    rd := qr
    nframes := by rw [q4]; exact h.nframes.symm
    frames := fun i hi' => q5 i (by show i < τ.frames.size; rw [← h.nframes]; exact hi')
    nregs := q6
    r0 := fun hq => by rw [q7 hq, hT0, hr0]
    r6 := q8, r7 := q9, r8 := q10, r9 := q11, r10 := q12, shape := q13
    outs := fun i hi' g o hg => by
      obtain ⟨v, e1, e2⟩ := q15 i hi'
      obtain ⟨r, o', e3, -, e4, -⟩ := hC'.outs i hi'
      have e4' : Sym.storeRegion F.cx c.spec.outs[i]!.1 c.spec.outs[i]!.2.bytes = some (r, o') := e4
      rw [e4'] at hg
      cases hg
      have : E.T.getD (c.at' + 1 + i) 0 = v := by
        have hi2 : i < t.out.size := by rw [q14]; exact hi'
        rw [hTo i (Nat.lt_of_lt_of_le hi' (Nat.le_add_right _ _)), ← hout, results_cell _ _ hi2, e1]
        rfl
      rw [this]
      exact e2 _ _ e3
    same := fun g q => by
      rcases q16 g q with e | ⟨i, o, h1, h2, h3⟩ | e
      · exact .inl e
      · obtain ⟨r, o', e3, -, e4, -⟩ := hC'.outs i h1
        rw [h2] at e3
        cases e3
        exact .inr (.inl ⟨i, o, h1, e4, h3⟩)
      · exact .inr (.inr e)
    rets := fun q hq => by
      have hq2 : c.spec.outs.size + q < c.spec.nres := Nat.add_lt_add_left hq _
      have hmem : c.spec.rets.getD q 0 ∈ c.spec.rets := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; exact List.getElem_mem hq
      unfold retsOk at hrets
      have hr := List.all_eq_true.mp hrets _ hmem
      rw [decide_eq_true_eq] at hr
      have e : outs.getD (c.spec.outs.size + q) 0 = t.regs[(c.spec.rets.getD q 0).toNat]! := by
        have hs : t.out.size = c.spec.outs.size := q14
        rw [← hout, ← hs, results_reg]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq, Option.map_some, Option.getD_some]
        rfl
      rw [show c.at' + 1 + c.spec.outs.size + q = c.at' + 1 + (c.spec.outs.size + q) by omega, hTo _ hq2, e]
      exact q17 _ hmem (by omega) }

/-- The registers get what the machine has there. -/
theorem putRets_spec {ms : Array UInt64} : ∀ (l : List Reg) (i : Nat) (rs : Array (Option Atom)), rs.size = 11 → (∀ q, q < l.length → ms[(l.getD q 0).toNat]! = E.T.getD (i + q) 0) →
    (∀ k, k < 11 → RegIs E (rs.getD k none) ms[k]!) → Spec E (putRets i l rs) fun rs' => rs'.size = 11 ∧ ∀ k, k < 11 → RegIs E (rs'.getD k none) ms[k]!
  | [], _, _, hs, _, h => Spec.pure ⟨hs, h⟩
  | r :: l, i, rs, hs, hv, h => by
    unfold putRets
    refine Spec.bind (node_spec _) fun x hx => putRets_spec l (i + 1) _ (by simp [hs]) (fun q hq => ?_) fun k hk => ?_
    · have := hv (q + 1) (by simpa using hq)
      rw [show i + 1 + q = i + (q + 1) by omega]; simpa using this
    · rw [getD_set! _ _ _ _ _ (by omega)]
      split
      · rename_i e
        intro a ha; cases ha
        have := hv 0 (by simp)
        rw [← e, hx]; simpa [Node.val] using this
      · exact h k hk

/-- The registers behind the call, but for those that are results: `r0`, and the ones it gives back. -/
theorem called_regs (h : Sim F E c0 τ s) {c : CanonCall} {own k' : Nat} {quiet : Bool} {s2 : VmState} (hq : Called F E c own quiet s s2 k') {a0 : Atom}
    (ha0 : a0.val E = E.T.getD c.at' 0) {rs : Array (Option Atom)}
    (hget : ∀ i, i < 11 → rs.getD i none = if i = 0 then (if quiet then none else some a0) else if i < 6 then none else τ.regs.getD i none) :
    ∀ i, i < 11 → RegIs E (rs.getD i none) s2.regs[i]! := fun i hi' => by
  rw [hget i hi']
  by_cases i0 : i = 0
  · subst i0
    intro x hx
    cases hqu : quiet with
    | true => rw [hqu] at hx; cases hx
    | false => rw [hqu] at hx; cases hx; rw [hq.r0 hqu, ha0]
  · rw [if_neg i0]
    by_cases i6 : i < 6
    · rw [if_pos i6]; intro x hx; cases hx
    · rw [if_neg i6]
      rcases (by omega : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with rfl | rfl | rfl | rfl | rfl
      · rw [hq.r6]; exact h.regs 6 (by omega)
      · rw [hq.r7]; exact h.regs 7 (by omega)
      · rw [hq.r8]; exact h.regs 8 (by omega)
      · rw [hq.r9]; exact h.regs 9 (by omega)
      · rw [hq.r10]; exact h.regs 10 (by omega)

/-- The checker's state after the call says what the machine's says. -/
theorem called_sim (h : Sim F E c0 τ s) {c : CanonCall} {own k' : Nat} {quiet : Bool} {s2 : VmState} (hq : Called F E c own quiet s s2 k') {τ1 : XSt} {Mc : Mem}
    (s' : SameRest { τ with stack := τ.stack.filter fun o _ => o < own, stk0 := min τ.stk0 own } τ1) (m' : MemRel F E τ1 (bytesOf s2.mem) Mc)
    {ak : Atom} (hak : (ak.val E).toNat = k') {rs : Array (Option Atom)} (hrs : rs.size = 11)
    (hregs : ∀ i, i < 11 → RegIs E (rs.getD i none) s2.regs[i]!) :
    charge E { τ1 with regs := rs, pc := τ1.pc + 1, used := τ1.used + 1, calls := ak :: τ1.calls } = charge E τ + 1 + k' ∧
    Sim F E c0 { τ1 with regs := rs, pc := τ1.pc + 1, used := τ1.used + 1, calls := ak :: τ1.calls } s2 := by
  have hcharge := applyCall_charge (E := E) (c := c) (r0 := ak) (k := ak) (rs := rs) (pc := τ1.pc + 1) s' s'.used
  rw [hak] at hcharge
  have sframes : τ1.frames = τ.frames := s'.frames
  have hcu := h.cu
  refine ⟨hcharge, ?_⟩
  exact {
    pc := by rw [hq.pc]; show s.pc + 1 = τ1.pc + 1; rw [h.pc, s'.pc]
    nregs := hq.nregs
    nsym := hrs
    regs := hregs
    nframes := by rw [hq.nframes]; show _ = τ1.frames.size; rw [sframes]; exact h.nframes
    frames := fun i hi' => by
      have hi' : i < τ.frames.size := by rw [← sframes]; exact hi'
      show FrameIs E τ1.frames[i]! _
      rw [hq.frames i (by rw [h.nframes]; exact hi'), sframes]
      exact h.frames i hi'
    cu := by rw [hq.cu, hcharge]; omega
    shape := hq.shape
    mem := ⟨Mc, m'.stack, m'.heap, m'.pad, m'.input, m'.acct, m'.out⟩
    ret := fun cs hc => by
      have e1 : τ1.ret = τ.ret := s'.ret.1
      have e2 : τ1.retPid = τ.retPid := s'.ret.2
      have hc : τ1.ret = some cs := hc
      show _ ∧ _ ∧ s2.returnProgramId = τ1.retPid
      rw [hq.rd.1, hq.rd.2, e2]
      exact h.ret cs (e1 ▸ hc) }

theorem applyCall_spec (hX : XOk E F.X δ) (hF : FOk F) (hC : CallsOk E F.X) (hPs : F.X.Ps[F.pi]? = some F.P) (h : Sim F E c0 τ s)
    {tgt j : Nat} (hi : At F s (.callImm tgt)) (ht : tgt < F.P.p.numSlots ∧ F.P.p.insns[tgt]!.isNone = false)
    (hd : τ.frames.size + 1 < F.P.p.cfg.maxCallDepth) {r10 : UInt64} (hr : r10 = s.regs[10]! + callFrameBump F.P.p.version F.P.p.cfg)
    (hj : Found F E s τ tgt r10 (τ.regs.toList.drop 1 |>.take 5) j) :
    Spec E (applyCall F τ j) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨jlt, jplain, jentry, jprog, jr10, jregs, jins, jvals⟩ := hj
  have hCj := hC j jlt jplain F.P (by rw [jprog]; exact hPs)
  unfold applyCall
  dsimp only
  have outsSpec := fun (t : VmState) (at' : Nat) => putOuts_spec (t := t) (at' := at') (j := j) hX hF
  have outsKeep := fun (at' : Nat) (l : List Nat) (τ : XSt) => putOuts_keeps (E := E) (F := F) j at' l τ
  generalize hc : F.X.calls[j]! = c at *
  split
  · rename_i own hown
    split
    case h_2 => exact Spec.fail
    rename_i quiet fine hfind
    have hok := List.find?_some hfind
    obtain ⟨k', r0, outs, hrep, hT0, hTo, hTk⟩ := hCj
    have hkl : k' ≤ replayLimit := by
      unfold replay at hrep
      rw [Option.map_eq_some_iff] at hrep
      obtain ⟨⟨k2, t⟩, hrun, he⟩ := hrep
      cases he
      simpa using rrun_le _ _ _ _ _ hrun
    have hknat : (E.T.getD (c.at' + 1 + c.spec.nres) 0).toNat = k' := by
      rw [hTk, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold replayLimit at hkl; omega)]
    by_cases hroom : ((charge E τ + 1 + k' : Nat) : Int) ≤ c0
    · obtain ⟨s2, run2, hq⟩ := call_run (sys := sys) hF h hi ht hd hr jentry jr10 jregs jins jvals hok hrep hT0 hTo hroom
      obtain ⟨Mc, m⟩ := h.mem
      have m1 : MemRel F E { τ with stack := τ.stack.filter fun o _ => o < own, stk0 := min τ.stk0 own }
          (fun g q => if g = .stack ∧ own ≤ q then bytesOf s2.mem g q else bytesOf s.mem g q) Mc := {
        stack := fun q hq => by
          rw [stackCell_filter]
          by_cases g : q < own
          · have := m.stack q hq
            simp only [g, if_true, true_and, show ¬ own ≤ q from Nat.not_le.mpr g, if_false]
            exact this
          · rw [if_neg g]; exact ⟨trivial, trivial⟩
        heap := fun q hq => by simpa using m.heap q hq
        pad := fun q hq hl => by simpa using m.pad q hq hl
        input := fun q a hl => by simpa using m.input q a hl
        acct := m.acct
        out := m.out }
      refine Spec.bind (outsSpec s2 c.at' hq.outs (List.range c.spec.outs.size) _ _ Mc (fun i hi' => List.mem_range.mp hi') m1) fun τ1 h1 =>
        Spec.bind (node_spec _) fun a0 ha0 => Spec.bind (node_spec _) fun ak hak => ?_
      obtain ⟨B', Mc', m', s', e'⟩ := h1
      simp only [Node.val] at ha0 hak
      have hB : B' = bytesOf s2.mem := by
        funext g q
        rcases e' g q with ⟨a, b⟩ | a
        · rw [a]
          split
          · rfl
          · rename_i hn
            rcases hq.same g q with e | ⟨i, o, h1, h2, h3⟩ | e
            · exact absurd e hn
            · exact absurd h3 (b i (List.mem_range.mpr h1) o h2)
            · exact e.symm
        · exact a
      rw [hB] at m'
      have sregs : τ1.regs = τ.regs := s'.regs
      have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
      have base := called_regs h hq ha0 (rs := ((List.range 6).foldl (fun a i => a.set! i none) τ1.regs).set! 0 (if quiet then none else some a0))
        (fun i hi' => by rw [sregs]; exact clear6 _ h.nsym _ i hi')
      refine Spec.bind (putRets_spec c.spec.rets _ _ (by simp [hr6, sregs, h.nsym]) hq.rets base) fun rs hrs => Spec.pure fun hch => ?_
      obtain ⟨g1, g2⟩ := called_sim h hq s' m' (by rw [hak]; exact hknat) hrs.1 hrs.2
      exact ⟨s2, k' + 1, run2, g2, by omega⟩
    · -- it costs more than there is
      refine Spec.bind (outsKeep _ _ _) fun τ1 h1 => Spec.bind (node_spec _) fun a0 ha0 => Spec.bind (node_spec _) fun ak hak => Spec.bind Spec.trivial fun _ _ => Spec.pure fun hch => ?_
      exfalso
      simp only [Node.val] at hak
      have hu := h1.used
      have hh := h1.hops
      obtain ⟨l, hcs⟩ := h1.calls
      simp only at hu hh hcs
      apply hroom
      refine Int.le_trans ?_ hch
      simp only [charge, List.map_cons, List.sum_cons, hh, hcs, List.map_append, List.sum_append, hak, hknat]
      omega
  · exact Spec.fail

/-! ## One instruction, and all of them -/

/-- Where an instruction takes the machine. -/
def Lands (F : FEnv) (E : World) (sys : SyscallHandler) (c0 : Int) (τ : XSt) (s : VmState) : Next → Prop
  | .go τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s
  | .done τ' => (charge E τ' : Int) ≤ c0 → ∃ s', stepInsn F.P.p sys s = .halt .ok s' ∧ Sim F E c0 τ' s' ∧ charge E τ + 1 ≤ charge E τ'

/-- All that is assumed of a program's run. -/
structure Hyp (F : FEnv) (E : World) (δ : Nat → Int) (sys : SyscallHandler) (c0 : Int) : Prop where
  xok : XOk E F.X δ
  fok : FOk F
  calls : CallsOk E F.X
  prog : F.X.Ps[F.pi]? = some F.P
  progs : E.Ps = F.X.Ps
  grows : Grows F E
  cpi : ∀ (τ : XSt) (s : VmState) (k : UInt32), Sim F E c0 τ s → At F s (.callSyscall k) → k = INVOKE_RUST ∨ k = INVOKE_C →
    Spec E (F.cpi τ (k = INVOKE_RUST)) (Lands F E sys c0 τ s)
  sys : SysFor F E.M sys

theorem step_spec (H : Hyp F E δ sys c0) (h : Sim F E c0 τ s) : Spec E (step F τ) (Lands F E sys c0 τ s) := by
  have hX := H.xok
  have hF := H.fok
  have alu : ∀ i, At F s i → Spec E (aluStep F i (τ.next i)) fun τ' => i.slots = 1 → (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := fun i hi => by
    refine (aluStep_spec hX i (τ.next i)).mono fun τ' h' hsl hc => ?_
    obtain ⟨rs, rfl, hsz, g⟩ := h'
    have hch : charge E { τ.next i with regs := rs } = charge E τ + 1 := by simp only [charge, XSt.next]; omega
    have hc2 : ((charge E τ + 1 : Nat) : Int) ≤ c0 := by rw [← hch]; exact hc
    have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
    obtain ⟨ms, e1, e2⟩ := g sys s h.rr hi.lt hi.insn (h.tick hc').1
    refine Goes.one e1 ?_ (Nat.le_of_eq hch.symm)
    have := h.regsOnly hc' e2 (s.pc + 1)
    simp only [XSt.next, hsl, ← h.pc]
    exact this
  have br : ∀ (w32 : Bool) (c : JmpCond) (a b : Atom) (off : Int16) (x y : UInt64), a.val E = x → b.val E = y →
      (¬ s.cu ≤ 0 → stepInsn F.P.p sys s = .cont { s with cu := s.cu - 1, pc := if (if w32 then evalJcc32 c x y else evalJcc64 c x y) then jumpTargetPc s.pc off else s.pc + 1 }) →
      Spec E (branch F τ w32 c a b off) (Lands F E sys c0 τ s) := fun w32 c a b off x y hx hy hs => by
    subst hx; subst hy
    refine (branch_spec hX h ⟨hs⟩).mono fun n hn => ?_
    obtain ⟨τ', rfl, g⟩ := hn
    exact g
  have gr : ∀ x : Reg, ({ s with cu := s.cu - 1 } : VmState).getReg x = s.getReg x := fun _ => rfl
  unfold step
  refine Spec.guard fun hlt => ?_
  split
  · rename_i i hins
    have hi : At F s i := ⟨by rw [h.pc]; exact hlt, by rw [h.pc]; exact hins⟩
    split
    · exact Spec.bind (alu _ hi) fun τ' g => Spec.pure (g rfl)
    · exact Spec.bind (alu _ hi) fun τ' g => Spec.pure (g rfl)
    · exact Spec.bind (alu _ hi) fun τ' g => Spec.pure (g rfl)
    · exact Spec.bind (alu _ hi) fun τ' g => Spec.pure (g rfl)
    · rename_i k d
      refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (endian_spec _ _) fun x hx => Spec.pure fun hc => ?_
      have hch : charge E ((τ.next (.endian k d)).put d x) = charge E τ + 1 := by simp only [charge, XSt.next, XSt.put]; omega
      have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
      have hg : s.getReg d = a.val E := h.rr.get ha
      refine Goes.one (s' := { s with pc := τ.pc + 1, cu := s.cu - 1, regs := s.regs.set! d.toNat (x.val E) }) ?_
        (h.regsOnly hc' (h.rr.set _ fun q hq => by cases hq; rfl) _) (by omega)
      rw [stepInsn, if_neg (h.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, hg, ← hx]
      rw [← h.pc]
      rfl
    · rename_i d v
      refine Spec.pure fun hc => ?_
      have hch : charge E ((τ.next (.lddw d v)).put d (.k v)) = charge E τ + 1 := by simp only [charge, XSt.next, XSt.put]; omega
      have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
      refine Goes.one (s' := { s with pc := τ.pc + 2, cu := s.cu - 1, regs := s.regs.set! d.toNat v }) ?_
        (h.regsOnly hc' (h.rr.set _ fun q hq => by cases hq; rfl) _) (by omega)
      rw [stepInsn, if_neg (h.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only
      rw [← h.pc]
      rfl
    · exact Spec.bind (ldx_spec hX hF H.prog H.progs h hi) fun τ' g => Spec.pure g
    · rename_i w d x off
      refine Spec.bind (store_spec hX hF h (u := s.getReg x) (fun v hv => h.rr.get hv) fun y hy m' hm hpos => ?_) fun τ' g => Spec.pure g
      have h1 : s.getReg d = y.val E := h.rr.get hy
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1]
      change (match s.mem.storeWithCfg F.P.p.cfg w (y.val E + offU off) (s.getReg x) with | none => _ | some v => _) = _
      rw [hm]
      rfl
    · rename_i w d off imm
      refine Spec.bind (store_spec hX hF h (u := sext32To64 imm) (fun v hv => by cases hv; rfl) fun y hy m' hm hpos => ?_) fun τ' g => Spec.pure g
      have h1 : s.getReg d = y.val E := h.rr.get hy
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1]
      change (match s.mem.storeWithCfg F.P.p.cfg w (y.val E + offU off) (sext32To64 imm) with | none => _ | some v => _) = _
      rw [show s.mem.storeWithCfg F.P.p.cfg w (y.val E + offU off) (sext32To64 imm) = some m' from hm]
      rfl
    · rename_i off
      refine Spec.pure fun hc => ?_
      have hch : charge E { τ with pc := jumpTargetPc τ.pc off, used := τ.used + 1 } = charge E τ + 1 := by simp only [charge]; omega
      have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
      refine Goes.one (s' := { s with pc := jumpTargetPc τ.pc off, cu := s.cu - 1, regs := s.regs }) ?_ (h.regsOnly hc' h.rr _) (by omega)
      rw [stepInsn, if_neg (h.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only
      rw [← h.pc]
    · rename_i c d off imm
      refine Spec.bind (reg_spec _ _) fun a ha => br false c a _ off _ _ rfl rfl fun hpos => ?_
      have h1 : s.getReg d = a.val E := h.rr.get ha
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1]
      rfl
    · rename_i c d x off
      refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (reg_spec _ _) fun b hb => br false c a b off _ _ rfl rfl fun hpos => ?_
      have h1 : s.getReg d = a.val E := h.rr.get ha
      have h2 : s.getReg x = b.val E := h.rr.get hb
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1, h2]
      rfl
    · rename_i c d off imm
      refine Spec.bind (reg_spec _ _) fun a ha => br true c a _ off _ _ rfl rfl fun hpos => ?_
      have h1 : s.getReg d = a.val E := h.rr.get ha
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1]
      rfl
    · rename_i c d x off
      refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (reg_spec _ _) fun b hb => br true c a b off _ _ rfl rfl fun hpos => ?_
      have h1 : s.getReg d = a.val E := h.rr.get ha
      have h2 : s.getReg x = b.val E := h.rr.get hb
      rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      simp only [gr, h1, h2]
      rfl
    · rename_i tgt
      refine Spec.guard fun ht => Spec.guard fun hd => Spec.bind (reg_spec _ _) fun a ha => Spec.bind (bin_spec _ _ _) fun r hr => ?_
      have h10 : s.regs[10]! = a.val E := h.rr.get ha
      have hr' : r.val E = s.regs[10]! + callFrameBump F.P.p.version F.P.p.cfg := by rw [hr, h10]; rfl
      have found : Spec E (callee F τ r tgt) fun o => ∀ j, o = some j → Found F E s τ tgt (r.val E) (τ.regs.toList.drop 1 |>.take 5) j := by
        unfold callee
        split
        · exact findCall_spec hX hF h _ _ _ _ (Nat.le_refl _)
        · exact Spec.pure fun j hj => by cases hj
      refine Spec.bind found fun o ho => ?_
      split
      · rename_i j
        exact Spec.bind (applyCall_spec hX hF H.calls H.prog h hi ht hd hr' (ho j rfl)) fun τ' g => Spec.pure g
      · refine Spec.pure fun hc => ?_
        have hch : charge E (enter τ r tgt) = charge E τ + 1 := by simp only [charge, enter, XSt.put]; omega
        have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
        refine Goes.one ?_ (enter_sim h hc' hr' tgt) (by omega)
        rw [stepInsn, if_neg (h.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
        have g1 : ¬ (decide (tgt ≥ F.P.p.numSlots) || F.P.p.insns[tgt]!.isNone) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ht.2]; exact ⟨by omega, by simp⟩
        have g2 : ¬ s.frames.size + 1 ≥ F.P.p.cfg.maxCallDepth := by rw [h.nframes]; omega
        simp only [g1, if_false, g2]
        rfl
    · rename_i r
      refine Spec.guard fun hd => Spec.bind (pin_spec hX h r) fun q hq => ?_
      obtain ⟨v, τ1⟩ := q
      obtain ⟨hv, h1, hch1, hfr, hpc⟩ := hq
      dsimp only at hv h1 hch1 hfr hpc ⊢
      refine Spec.guard fun ht => Spec.bind (reg_spec _ _) fun a ha => Spec.bind (bin_spec _ _ _) fun r1 hr => Spec.pure fun hc => ?_
      have h10 : s.regs[10]! = a.val E := h1.rr.get ha
      have hr' : r1.val E = s.regs[10]! + callFrameBump F.P.p.version F.P.p.cfg := by rw [hr, h10]; rfl
      have hch : charge E (enter τ1 r1 ((v - F.P.p.cfg.textVaddr).toNat / 8)) = charge E τ1 + 1 := by simp only [charge, enter, XSt.put]; omega
      have hc' : (charge E τ1 : Int) + 1 ≤ c0 := by omega
      refine Goes.one ?_ (enter_sim h1 hc' hr' _) (by omega)
      rw [stepInsn, if_neg (h1.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
      have g2 : ¬ s.frames.size + 1 ≥ F.P.p.cfg.maxCallDepth := by rw [h.nframes]; omega
      have g3 : ¬ v < F.P.p.cfg.textVaddr := UInt64.not_lt.mpr ht.1
      have g4 : ¬ (v - F.P.p.cfg.textVaddr).toNat / 8 ≥ F.P.p.numSlots := Nat.not_le.mpr ht.2
      simp only [g2, if_false, gr, hv, g3, g4]
      rfl
    · split
      · rename_i hk
        exact H.cpi _ _ _ h hi hk
      · exact Spec.bind (sysCall_spec hX hF H.sys h hi) fun τ' g => Spec.pure g
    · split
      · rename_i hf
        exact Spec.pure fun hc => exit_go h hi hf _ rfl hc
      · rename_i hf
        refine Spec.pure fun hc => ?_
        have hch : charge E { τ with used := τ.used + 1 } = charge E τ + 1 := by simp only [charge]; omega
        obtain ⟨e1, e2⟩ := exit_done (sys := sys) h hi hf (by omega)
        exact ⟨_, e1, e2, Nat.le_of_eq hch.symm⟩
  · exact Spec.fail

theorem run_spec (H : Hyp F E δ sys c0) : ∀ (n : Nat) (τ : XSt) (s : VmState), Sim F E c0 τ s → Spec E (run F n τ) fun τ' => (charge E τ' : Int) ≤ c0 →
    ∃ s' k, (∀ fuel, runFuel F.P.p sys (k + fuel) s = .halt .ok s') ∧ Sim F E c0 τ' s' ∧ charge E τ + k ≤ charge E τ' := by
  intro n
  induction n with
  | zero => intro τ s _; exact Spec.fail
  | succ n ih =>
    intro τ s h
    unfold run
    refine Spec.bind (step_spec H h) fun x hx => ?_
    split
    · refine Spec.pure fun hc => ?_
      obtain ⟨s', e1, e2, e3⟩ := hx hc
      exact ⟨s', 1, fun fuel => by rw [Nat.add_comm, runFuel, e1], e2, by omega⟩
    · rename_i τ1
      intro t τ' t' hrun ok hc
      have hg := run_grows H.grows n τ1 t τ' t' hrun ok
      obtain ⟨s1, k1, e1, e2, e3⟩ := hx (by omega)
      obtain ⟨s', k, g1, g2, g3⟩ := ih τ1 s1 e2 t τ' t' hrun ok hc
      exact ⟨s', k1 + k, fun fuel => by rw [Nat.add_assoc, e1, g1], g2, by omega⟩

end

end Trjitt.Decompile.FissionCert
