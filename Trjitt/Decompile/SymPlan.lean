import Trjitt.Decompile.SymStep

/-!
# A run as a plan of segment instances

A recorded run is cut into segments (at its syscalls, loop heads, calls); each segment is a run of
the symbolic executor (`segRun`: one step, then `run` to the segment's stop) from an entry state of
its own, under an environment of its own. Between instances the receiver knows the machine only
abstractly: a value that is a constant or an input byte stays what it is; any other value becomes
a link word, a variable of the next instance's environment whose value is the previous instance's
expression (`absSt`, `linkVals`). This is rvlift's `AState` for sBPF.

`Same cx ρ ρ' σ σ'` says `σ'` under `ρ'` holds what `σ` holds under `ρ` (registers, frames,
every non-read-only byte, units); `Rel.transfer` carries the machine relation across it, and
`absSt_same` shows the abstraction meets it when the next environment's link words are
`linkVals`. `plan_sound`: a chain of instances, each a successful `segRun` whose conditions hold,
each linked to the next (`Linked`), the last ending at the outermost exit, is a halting run of the
reference machine from any state related to the first instance's entry.
-/

namespace Trjitt.Decompile.Sym
open Sbpf SvmSyscalls

/-! ## Carrying the relation to another state and environment -/

/-- `σ'` under `ρ'` holds what `σ` holds under `ρ`. -/
structure Same (cx : Ctx) (ρ ρ' : Env) (σ σ' : St) : Prop where
  pc : σ'.pc = σ.pc
  nsym : σ'.regs.size = σ.regs.size
  regs : ∀ i, i < 11 → (σ'.regs[i]!).eval ρ' = (σ.regs[i]!).eval ρ
  nframes : σ'.frames.size = σ.frames.size
  frames : ∀ i, i < σ.frames.size → ∀ cf, FrameRel ρ σ.frames[i]! cf → FrameRel ρ' σ'.frames[i]! cf
  used : σ'.used = σ.used
  cells : ∀ r, r ≠ .rodata → ∀ j, ((σ'.cell cx r j).eval ρ').toUInt8 = ((σ.cell cx r j).eval ρ).toUInt8

theorem Region.transfer {ρ ρ' : Env} {sh : Shape} {r : MemRegion} {c c' : Nat → E}
    (h : Region ρ sh r c) (hc : ∀ j, ((c' j).eval ρ').toUInt8 = ((c j).eval ρ).toUInt8) :
    Region ρ' sh r c' :=
  ⟨h.vaddr, h.size, h.writable, fun j hj => by rw [h.bytes j hj, hc]⟩

theorem XRegion.transfer {ρ ρ' : Env} {sh : ExtShape} {r : MemRegion} {c c' : Nat → E}
    (h : XRegion ρ sh r c) (hc : ∀ j, ((c' j).eval ρ').toUInt8 = ((c j).eval ρ).toUInt8) :
    XRegion ρ' sh r c' :=
  ⟨h.vaddr, h.size, h.writable, fun j hj => by rw [h.bytes j hj, hc]⟩

/-- The machine relation holds of a state that holds the same values. -/
theorem Rel.transfer {cx : Ctx} {ρ ρ' : Env} {c0 : Int} {σ σ' : St} {s : VmState}
    (hR : Rel cx ρ c0 σ s) (h : Same cx ρ ρ' σ σ') : Rel cx ρ' c0 σ' s where
  pc := hR.pc.trans h.pc.symm
  nregs := hR.nregs
  nsym := h.nsym.trans hR.nsym
  regs := fun i hi => by rw [hR.regs i hi, h.regs i hi]
  nframes := hR.nframes.trans h.nframes.symm
  frames := fun i hi => h.frames i (h.nframes ▸ hi) _ (hR.frames i (h.nframes ▸ hi))
  cu := by rw [hR.cu, h.used]
  stack := hR.stack.transfer (h.cells .stack (by decide))
  heap := hR.heap.transfer (h.cells .heap (by decide))
  input := hR.input.transfer (h.cells .input (by decide))
  rodata := hR.rodata
  next := hR.next
  ext := fun i hi => (hR.ext i hi).transfer (h.cells (.ext i) (by intro h; cases h))

/-! ## A segment's run -/

/-- A segment: one step from its entry, then the executor's run to `stop`. Unlike `run`, the entry
pc may itself be a stop (a loop head runs from one visit to the next). -/
def segRun (cx : Ctx) (stop : Nat → Bool) (budget n : Nat) (σ : St) (hints : List Bool) :
    Except String (Out × List Bool × List Cond) :=
  match step cx none σ hints with
  | .error e => .error e
  | .ok (.exit t, h, c) => if t.used ≤ budget then .ok (.exit t, h, c) else .error "compute budget exceeded"
  | .ok (.next t, h, c) =>
    if t.used ≤ budget then run cx none stop budget n t h c else .error "compute budget exceeded"

/-- Where the reference machine is after a segment's steps and `fuel` more: from `s'` on when the
segment stopped, halted successfully in `s'` when it reached the outermost exit. -/
def Out.after (p : VerifiedProgram) (sys : SyscallHandler) (o : Out) (fuel : Nat) (s' : VmState) :
    StepOutcome :=
  match o with
  | .next _ => runFuel p sys fuel s'
  | .exit _ => .halt .ok s'

/-- A successful segment is sound, as `run_sound`. -/
theorem segRun_sound {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env} {c0 : Int}
    {stop : Nat → Bool} {budget n : Nat} {sv : SysvarTable} (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : SvRel cx ρ sv)
    (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0)
    {σ : St} {s : VmState} {hints h' : List Bool} {o : Out} {conds : List Cond}
    (hR : Rel cx ρ c0 σ s) (h : segRun cx stop budget n σ hints = .ok (o, h', conds))
    (hc : ∀ x ∈ conds, x.holds ρ) :
    ∃ s', Rel cx ρ c0 o.st s' ∧ ∃ k, ∀ fuel, runFuel p sys (k + fuel) s = o.after p sys fuel s' := by
  unfold segRun at h
  cases hst : step cx none σ hints with
  | error e => rw [hst] at h; cases h
  | ok r =>
    obtain ⟨o1, h1, c1⟩ := r
    rw [hst] at h
    cases o1 with
    | exit t =>
      dsimp only at h
      split at h
      · rename_i hu
        cases h
        have hres := step_sound ha hv hsys hsv hR hst hc hcr (by simp only [Out.st]; omega)
        cases hstep : stepInsn p sys s with
        | cont s1 => rw [hstep] at hres; exact hres.elim
        | halt code s1 =>
          rw [hstep] at hres
          cases code <;> first
            | exact hres.elim
            | exact ⟨s1, hres, 1, fun fuel => by rw [Nat.add_comm, runFuel, hstep]; rfl⟩
      · cases h
    | next t =>
      dsimp only at h
      split at h
      · rename_i hu
        have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx => hc x (run_acc _ _ _ _ _ _ _ h x hx)
        have hres := step_sound ha hv hsys hsv hR hst hc1 hcr (by simp only [Out.st]; omega)
        cases hstep : stepInsn p sys s with
        | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
        | cont s1 =>
          rw [hstep] at hres
          obtain ⟨s', hR', k, hk⟩ := run_sound ha hv hsys hsv hcr hbud n t s1 h1 c1 o h' conds hres h hc
          refine ⟨s', hR', k + 1, fun fuel => ?_⟩
          rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
          dsimp only
          rw [hk fuel]
          cases o <;> rfl
      · cases h

/-! ## The abstraction between instances -/

/-- Values an instance's entry keeps as they are: constants and the run's input. -/
def keepE : E → Bool
  | .k _ | .byte _ | .rd _ _ => true
  | _ => false

theorem keepE_eval {ρ ρ' : Env} (hin : ρ'.input = ρ.input) {e : E} (h : keepE e = true) :
    e.eval ρ' = e.eval ρ := by
  cases e <;> simp_all [keepE, E.eval]

/-- `e`, or the link word `b` when the receiver does not know `e`. -/
def absAt (b : Nat) (e : E) : E := if keepE e then e else .var b

theorem absAt_eval {ρ ρ' : Env} (hin : ρ'.input = ρ.input) {b : Nat} {e : E}
    (hb : ρ'.vars.getD b 0 = e.eval ρ) : (absAt b e).eval ρ' = e.eval ρ := by
  unfold absAt
  split
  · exact keepE_eval hin (by assumption)
  · simpa [E.eval] using hb

/-- A store log with each value replaced by its link word, numbered from `b`. -/
def absLog (b : Nat) : Log → Log
  | [] => []
  | (o, w, v) :: l => (o, w, absAt b v) :: absLog (b + 1) l

def absExt (b : Nat) : List (Nat × Nat × MemWidth × E) → List (Nat × Nat × MemWidth × E)
  | [] => []
  | (i, o, w, v) :: l => (i, o, w, absAt b v) :: absExt (b + 1) l

/-- The values a log's link words take: each stored value's. -/
def logVals (ρ : Env) (l : Log) : List UInt64 := l.map fun x => x.2.2.eval ρ

def extVals (ρ : Env) (l : List (Nat × Nat × MemWidth × E)) : List UInt64 :=
  l.map fun x => x.2.2.2.eval ρ

theorem absLog_byteAt {ρ ρ' : Env} (hin : ρ'.input = ρ.input) (j : Nat) :
    ∀ (l : Log) (b : Nat), (∀ m, m < l.length → ρ'.vars.getD (b + m) 0 = (logVals ρ l).getD m 0) →
      ((Log.byteAt (absLog b l) j).map (·.eval ρ')) = ((Log.byteAt l j).map (·.eval ρ))
  | [], _, _ => rfl
  | (o, w, v) :: l, b, hv => by
    simp only [absLog, Log.byteAt]
    split
    · have h0 := hv 0 (by simp)
      simp only [Nat.add_zero, logVals, List.map_cons, List.getD_cons_zero] at h0
      simp only [Option.map_some, mkBsel_eval, E.eval, absAt_eval hin h0]
    · exact absLog_byteAt hin j l (b + 1) fun m hm => by
        have := hv (m + 1) (by simp; omega)
        simpa [logVals, Nat.add_assoc, Nat.add_comm 1 m] using this

theorem absExt_byteAt {ρ ρ' : Env} (hin : ρ'.input = ρ.input) (i j : Nat) :
    ∀ (l : List (Nat × Nat × MemWidth × E)) (b : Nat),
      (∀ m, m < l.length → ρ'.vars.getD (b + m) 0 = (extVals ρ l).getD m 0) →
      ((extByteAt (absExt b l) i j).map (·.eval ρ')) = ((extByteAt l i j).map (·.eval ρ))
  | [], _, _ => rfl
  | (i', o, w, v) :: l, b, hv => by
    simp only [absExt, extByteAt]
    split
    · have h0 := hv 0 (by simp)
      simp only [Nat.add_zero, extVals, List.map_cons, List.getD_cons_zero] at h0
      simp only [Option.map_some, mkBsel_eval, E.eval, absAt_eval hin h0]
    · exact absExt_byteAt hin i j l (b + 1) fun m hm => by
        have := hv (m + 1) (by simp; omega)
        simpa [extVals, Nat.add_assoc, Nat.add_comm 1 m] using this

/-- The link words of a state, in order: its 11 registers, its frames' five saved registers each,
then the values of its stack, heap, input and further-region stores. -/
def linkVals (ρ : Env) (σ : St) : List UInt64 :=
  (List.range 11).map (fun i => (σ.regs[i]!).eval ρ) ++
  σ.frames.toList.flatMap (fun f => [f.r6.eval ρ, f.r7.eval ρ, f.r8.eval ρ, f.r9.eval ρ, f.r10.eval ρ]) ++
  logVals ρ σ.stack ++ logVals ρ σ.heap ++ logVals ρ σ.input ++ extVals ρ σ.ext

/-- The entry state of the next instance: `σ` with every value the receiver does not know
replaced by its link word, numbered from `b` in the order of `linkVals`; the instance's calls take
their result words after the link words (`St.nvar`). -/
def absSt (b : Nat) (σ : St) : St :=
  let nf := 5 * σ.frames.size
  let bs := b + 11 + nf
  let bh := bs + σ.stack.length
  let bi := bh + σ.heap.length
  let be := bi + σ.input.length
  { σ with
    nvar := be + σ.ext.length
    regs := (List.range 11).toArray.map fun i => absAt (b + i) (σ.regs[i]!)
    frames := (List.range σ.frames.size).toArray.map fun f =>
      let fr := σ.frames[f]!
      { r6 := absAt (b + 11 + 5 * f) fr.r6, r7 := absAt (b + 11 + 5 * f + 1) fr.r7,
        r8 := absAt (b + 11 + 5 * f + 2) fr.r8, r9 := absAt (b + 11 + 5 * f + 3) fr.r9,
        r10 := absAt (b + 11 + 5 * f + 4) fr.r10, ret := fr.ret }
    stack := absLog bs σ.stack, heap := absLog bh σ.heap, input := absLog bi σ.input,
    ext := absExt be σ.ext }

/-! ### Positions of the link words -/

theorem getD_mid {α : Type} (pre l rest : List α) (d : α) (m : Nat) (hm : m < l.length) :
    (pre ++ (l ++ rest)).getD (pre.length + m) d = l.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hm]

/-- Five words per frame. -/
def frameWords (ρ : Env) (f : Frame) : List UInt64 :=
  [f.r6.eval ρ, f.r7.eval ρ, f.r8.eval ρ, f.r9.eval ρ, f.r10.eval ρ]

theorem frameWords_length (ρ : Env) : ∀ l : List Frame, (l.flatMap (frameWords ρ)).length = 5 * l.length
  | [] => rfl
  | f :: l => by
    simp only [List.flatMap_cons, List.length_append, frameWords_length ρ l, List.length_cons]
    simp [frameWords]; omega

theorem frameWords_getD (ρ : Env) : ∀ (l : List Frame) (i j : Nat), i < l.length → j < 5 →
    (l.flatMap (frameWords ρ)).getD (5 * i + j) 0 = (frameWords ρ l[i]!).getD j 0
  | [], _, _, h, _ => by simp at h
  | f :: l, 0, j, _, hj => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [frameWords]; omega)]
    simp [List.getD_eq_getElem?_getD]
  | f :: l, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons]
    rw [show 5 * (i + 1) + j = (frameWords ρ f).length + (5 * i + j) by simp [frameWords]; omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD,
      frameWords_getD ρ l i j (by simp at hi; omega) hj]
    simp

/-- The abstraction holds what the state holds, when the next environment's link words are the
state's values (`linkVals`) after `pre` (the sysvar words), whatever words `extra` follow them (the
next instance's call records take theirs there, `St.nvar`). -/
theorem absSt_same_ext (cx : Ctx) (ρ : Env) (σ : St) (pre extra : List UInt64) (hsz : σ.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkVals ρ σ ++ extra } σ (absSt pre.length σ) := by
  let ρ' : Env := { ρ with vars := pre ++ linkVals ρ σ ++ extra }
  have hin : ρ'.input = ρ.input := rfl
  let R := (List.range 11).map (fun i => (σ.regs[i]!).eval ρ)
  let F := σ.frames.toList.flatMap (frameWords ρ)
  let S := logVals ρ σ.stack
  let H := logVals ρ σ.heap
  let I := logVals ρ σ.input
  let X := extVals ρ σ.ext
  have hR : R.length = 11 := by simp [R]
  have hF : F.length = 5 * σ.frames.size := by
    simp only [F]; rw [frameWords_length]; simp
  have hv : ρ'.vars = pre ++ (R ++ (F ++ (S ++ (H ++ (I ++ (X ++ extra)))))) := by
    simp only [ρ', linkVals, List.append_assoc]; rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [absSt, hsz]
  · intro i hi
    simp only [absSt]
    rw [show ((List.range 11).toArray.map fun i => absAt (pre.length + i) (σ.regs[i]!))[i]! =
        absAt (pre.length + i) (σ.regs[i]!) by simp [hi]]
    apply absAt_eval hin
    rw [hv, getD_mid pre R _ 0 i (by omega)]
    simp [R, hi]
  · simp [absSt]
  · intro i hi cf hfr
    have hfi : (absSt pre.length σ).frames[i]! =
        let fr := σ.frames[i]!
        { r6 := absAt (pre.length + 11 + 5 * i) fr.r6, r7 := absAt (pre.length + 11 + 5 * i + 1) fr.r7,
          r8 := absAt (pre.length + 11 + 5 * i + 2) fr.r8, r9 := absAt (pre.length + 11 + 5 * i + 3) fr.r9,
          r10 := absAt (pre.length + 11 + 5 * i + 4) fr.r10, ret := fr.ret } := by
      simp [absSt, hi]
    have hw : ∀ j, j < 5 → ρ'.vars.getD (pre.length + 11 + 5 * i + j) 0 =
        (frameWords ρ σ.frames[i]!).getD j 0 := by
      intro j hj
      rw [hv, ← List.append_assoc pre R, show pre.length + 11 + 5 * i + j = (pre ++ R).length + (5 * i + j)
        by simp [hR]; omega, getD_mid (pre ++ R) F _ 0 _ (by rw [hF]; omega)]
      rw [frameWords_getD ρ σ.frames.toList i j (by simpa using hi) hj]
      simp [getElem!_pos, hi]
    rw [hfi]
    exact ⟨by rw [hfr.r6]; exact (absAt_eval hin (by simpa [frameWords] using hw 0 (by omega))).symm,
      by rw [hfr.r7]; exact (absAt_eval hin (by simpa [frameWords] using hw 1 (by omega))).symm,
      by rw [hfr.r8]; exact (absAt_eval hin (by simpa [frameWords] using hw 2 (by omega))).symm,
      by rw [hfr.r9]; exact (absAt_eval hin (by simpa [frameWords] using hw 3 (by omega))).symm,
      by rw [hfr.r10]; exact (absAt_eval hin (by simpa [frameWords] using hw 4 (by omega))).symm,
      hfr.ret⟩
  · have hS : ∀ m, m < σ.stack.length →
        ρ'.vars.getD (pre.length + 11 + 5 * σ.frames.size + m) 0 = S.getD m 0 := by
      intro m hm
      have e : ρ'.vars = (pre ++ R ++ F) ++ (S ++ (H ++ (I ++ (X ++ extra)))) := by
        rw [hv]; simp only [List.append_assoc]
      rw [e, show pre.length + 11 + 5 * σ.frames.size + m = (pre ++ R ++ F).length + m by
        simp [hR, hF]; omega, getD_mid _ S _ 0 m (by simpa [S, logVals] using hm)]
    have hH : ∀ m, m < σ.heap.length →
        ρ'.vars.getD (pre.length + 11 + 5 * σ.frames.size + σ.stack.length + m) 0 = H.getD m 0 := by
      intro m hm
      have e : ρ'.vars = (pre ++ R ++ F ++ S) ++ (H ++ (I ++ (X ++ extra))) := by
        rw [hv]; simp only [List.append_assoc]
      rw [e, show pre.length + 11 + 5 * σ.frames.size + σ.stack.length + m =
        (pre ++ R ++ F ++ S).length + m by simp [hR, hF, S, logVals]; omega,
        getD_mid _ H _ 0 m (by simpa [H, logVals] using hm)]
    have hI : ∀ m, m < σ.input.length →
        ρ'.vars.getD (pre.length + 11 + 5 * σ.frames.size + σ.stack.length + σ.heap.length + m) 0 =
          I.getD m 0 := by
      intro m hm
      have e : ρ'.vars = (pre ++ R ++ F ++ S ++ H) ++ (I ++ (X ++ extra)) := by
        rw [hv]; simp only [List.append_assoc]
      rw [e, show pre.length + 11 + 5 * σ.frames.size + σ.stack.length + σ.heap.length + m =
        (pre ++ R ++ F ++ S ++ H).length + m by simp [hR, hF, S, H, logVals]; omega,
        getD_mid _ I _ 0 m (by simpa [I, logVals] using hm)]
    have hX : ∀ m, m < σ.ext.length →
        ρ'.vars.getD (pre.length + 11 + 5 * σ.frames.size + σ.stack.length + σ.heap.length +
          σ.input.length + m) 0 = X.getD m 0 := by
      intro m hm
      have e : ρ'.vars = (pre ++ R ++ F ++ S ++ H ++ I) ++ (X ++ extra) := by
        rw [hv]; simp only [List.append_assoc]
      rw [e, show pre.length + 11 + 5 * σ.frames.size + σ.stack.length + σ.heap.length +
        σ.input.length + m = (pre ++ R ++ F ++ S ++ H ++ I).length + m by
        simp [hR, hF, S, H, I, logVals]; omega,
        getD_mid _ X _ 0 m (by simpa [X, extVals] using hm)]
    have ge : ∀ {x y : Option E} {d : E}, keepE d = true → x.map (·.eval ρ') = y.map (·.eval ρ) →
        ((x.getD d).eval ρ').toUInt8 = ((y.getD d).eval ρ).toUInt8 := by
      intro x y d hd h
      cases x <;> cases y <;> simp_all [keepE_eval hin hd]
    have inp : ∀ (τ : St) j, τ.cell cx .input j = (Log.byteAt τ.input j).getD (inputByte cx j) := by
      intro τ j
      simp only [St.cell, inputByte]
      cases Log.byteAt τ.input j <;> rfl
    have kin : ∀ j, keepE (inputByte cx j) = true := by
      intro j; unfold inputByte; split <;> rfl
    intro r hr j
    cases r with
    | stack =>
      exact ge (d := .k 0) rfl (absLog_byteAt hin j σ.stack _ fun m hm => hS m hm)
    | heap =>
      exact ge (d := .k 0) rfl (absLog_byteAt hin j σ.heap _ fun m hm => hH m hm)
    | input =>
      rw [inp, inp]
      exact ge (kin j) (absLog_byteAt hin j σ.input _ fun m hm => hI m hm)
    | rodata => exact absurd rfl hr
    | ext i =>
      exact ge (by unfold inputByte; split <;> rfl)
        (absExt_byteAt hin i j σ.ext _ fun m hm => hX m hm)

theorem absSt_same (cx : Ctx) (ρ : Env) (σ : St) (pre : List UInt64) (hsz : σ.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkVals ρ σ } σ (absSt pre.length σ) := by
  simpa using absSt_same_ext cx ρ σ pre [] hsz

/-! ## Plans -/

/-- One instance of a plan: a segment run from the entry state `σ` under the environment `ρ` to
`stop`, with the branch directions `hints`; `out` and `conds` are what it returns. -/
structure Inst where
  σ : St
  ρ : Env
  stop : Nat → Bool
  n : Nat
  hints : List Bool
  out : Out
  conds : List Cond

/-- The instance ran (`segRun` returns its outcome and conditions) and its conditions hold. -/
def Inst.Ok (cx : Ctx) (budget : Nat) (I : Inst) : Prop :=
  (∃ h', segRun cx I.stop budget I.n I.σ I.hints = .ok (I.out, h', I.conds)) ∧
    ∀ x ∈ I.conds, x.holds I.ρ

/-- Consecutive instances are linked: each but the last stops (`.next`) in a state the next one's
entry holds the same values as (`Same`); the last reaches the outermost exit. -/
def Linked (cx : Ctx) : List Inst → Prop
  | [] => False
  | [I] => ∃ t, I.out = .exit t
  | I :: J :: rest => (∃ t, I.out = .next t ∧ Same cx I.ρ J.ρ t J.σ) ∧ Linked cx (J :: rest)

/-- The receiver's link: the next instance starts from `absSt` of where this one stopped, its link
words (after the words `pre`, the sysvars') being this one's values there. -/
theorem same_abs (cx : Ctx) (ρ : Env) (t : St) (pre : List UInt64) (hsz : t.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkVals ρ t } t (absSt pre.length t) :=
  absSt_same cx ρ t pre hsz

/-- **A plan of linked instances is a halting run.** For instances that each ran with their
conditions holding (`hok`; the conditions are what each instance's circuit asserts), linked one to
the next (`hl`: the link words, which the proof's wiring makes equal to the previous instance's
values), the last ending at the outermost exit: from any machine state related to the first
instance's entry (`hR`), the reference machine halts successfully in a state related to the last
instance's final state.

Who discharges the hypotheses: `ha` (`Agrees`) and `hsys` as for `run_sound`; `hok`'s runs are
computations (the receiver expands the plan), its conditions and `hl`'s link values the lanes'
circuits and links; `hv`, `hsv` and each environment's `crypto` (`cx.crypto`) the environments' construction; `hR` the entry relation
(`run_entry_rel` for the runtime's entry machine). -/
theorem plan_sound {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {c0 : Int} {budget : Nat}
    {sv : SysvarTable} (ha : Agrees cx p) (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hbud : (budget : Int) ≤ c0) :
    ∀ (rest : List Inst) (I : Inst) (s : VmState), Linked cx (I :: rest) →
      (∀ J ∈ I :: rest, J.Ok cx budget ∧ J.ρ.ver = cx.ver ∧ SvRel cx J.ρ sv ∧ J.ρ.crypto = cx.crypto) →
      Rel cx I.ρ c0 I.σ s →
      ∃ s', Rel cx ((I :: rest).getLast (List.cons_ne_nil _ _)).ρ c0
          ((I :: rest).getLast (List.cons_ne_nil _ _)).out.st s' ∧
        ∃ k, ∀ fuel, runFuel p sys (k + fuel) s = .halt .ok s'
  | [], I, s, hl, hj, hR => by
    obtain ⟨t, ht⟩ := hl
    obtain ⟨⟨⟨h', hrun⟩, hc⟩, hv, hsv, hcr⟩ := hj I (List.mem_singleton_self _)
    obtain ⟨s', hR', k, hk⟩ := segRun_sound ha hv hsys hsv hcr hbud hR hrun hc
    refine ⟨s', hR', k, fun fuel => ?_⟩
    rw [hk fuel, ht]; rfl
  | J :: rest, I, s, hl, hj, hR => by
    obtain ⟨⟨t, ht, hsame⟩, hl'⟩ := hl
    obtain ⟨⟨⟨h', hrun⟩, hc⟩, hv, hsv, hcr⟩ := hj I (List.mem_cons_self ..)
    obtain ⟨s1, hR1, k1, hk1⟩ := segRun_sound ha hv hsys hsv hcr hbud hR hrun hc
    rw [ht] at hR1
    obtain ⟨s', hR', k2, hk2⟩ := plan_sound ha hsys hbud rest J s1 hl'
      (fun K hK => hj K (List.mem_cons_of_mem _ hK)) (hR1.transfer hsame)
    refine ⟨s', by simpa [List.getLast_cons] using hR', k1 + k2, fun fuel => ?_⟩
    have := hk1 (k2 + fuel)
    rw [ht] at this
    rw [Nat.add_assoc, this]
    exact hk2 fuel

#trjitt_verify_axioms plan_sound
#trjitt_verify_axioms absSt_same

/-! ## Compacting the store logs between instances

A log keeps every store, newest first; a byte a newer store covers is never read through an older
one (`Log.byteAt` finds the newest). Between instances only the entries some byte of which is still
the newest need link words: `compactLog` drops the others, and `compactLog_byteAt` shows every byte
reads the same. `absStC` is `absSt` of the compacted state, and `absStC_same` the receiver's link
for it. -/

/-- Every byte of the store `(o, w)` has a store in `newer`. -/
def covered (newer : Log) (o : Nat) (w : MemWidth) : Bool :=
  (List.range w.bytes.toNat).all fun i => (Log.byteAt newer (o + i)).isSome

/-- `l` without the entries every byte of which `newer` or a kept newer entry of `l` covers. -/
def compactGo (newer : Log) : Log → Log
  | [] => []
  | (o, w, v) :: l =>
    if covered newer o w then compactGo newer l else (o, w, v) :: compactGo ((o, w, v) :: newer) l

def compactLog (l : Log) : Log := compactGo [] l

theorem compactGo_byteAt : ∀ (l newer : Log) (j : Nat), Log.byteAt newer j = none →
    Log.byteAt (compactGo newer l) j = Log.byteAt l j
  | [], _, _, _ => rfl
  | (o, w, v) :: l, newer, j, hn => by
    unfold compactGo
    split
    · rename_i hc
      have hj : ¬ (o ≤ j ∧ j < o + w.bytes.toNat) := by
        intro ⟨h1, h2⟩
        have := List.all_eq_true.1 hc (j - o) (List.mem_range.2 (by omega))
        rw [show o + (j - o) = j by omega, hn] at this
        cases this
      rw [compactGo_byteAt l newer j hn]
      simp only [Log.byteAt, hj, ite_false]
    · simp only [Log.byteAt]
      split
      · rfl
      · rename_i hj
        refine compactGo_byteAt l _ j ?_
        simp only [Log.byteAt, hj, ite_false, hn]

theorem compactLog_byteAt (l : Log) (j : Nat) : Log.byteAt (compactLog l) j = Log.byteAt l j :=
  compactGo_byteAt l [] j rfl

/-- Every byte of the store `(r, o, w)` has a store in `newer`. -/
def coveredExt (newer : List (Nat × Nat × MemWidth × E)) (r o : Nat) (w : MemWidth) : Bool :=
  (List.range w.bytes.toNat).all fun i => (extByteAt newer r (o + i)).isSome

def compactExtGo (newer : List (Nat × Nat × MemWidth × E)) :
    List (Nat × Nat × MemWidth × E) → List (Nat × Nat × MemWidth × E)
  | [] => []
  | (r, o, w, v) :: l =>
    if coveredExt newer r o w then compactExtGo newer l
    else (r, o, w, v) :: compactExtGo ((r, o, w, v) :: newer) l

def compactExt (l : List (Nat × Nat × MemWidth × E)) : List (Nat × Nat × MemWidth × E) :=
  compactExtGo [] l

theorem compactExtGo_byteAt : ∀ (l newer : List (Nat × Nat × MemWidth × E)) (i j : Nat),
    extByteAt newer i j = none → extByteAt (compactExtGo newer l) i j = extByteAt l i j
  | [], _, _, _, _ => rfl
  | (r, o, w, v) :: l, newer, i, j, hn => by
    unfold compactExtGo
    split
    · rename_i hc
      have hj : ¬ (r = i ∧ o ≤ j ∧ j < o + w.bytes.toNat) := by
        intro ⟨hr, h1, h2⟩
        subst hr
        have := List.all_eq_true.1 hc (j - o) (List.mem_range.2 (by omega))
        rw [show o + (j - o) = j by omega, hn] at this
        cases this
      rw [compactExtGo_byteAt l newer i j hn]
      simp only [extByteAt, hj, ite_false]
    · simp only [extByteAt]
      split
      · rfl
      · rename_i hj
        refine compactExtGo_byteAt l _ i j ?_
        simp only [extByteAt, hj, ite_false, hn]

theorem compactExt_byteAt (l : List (Nat × Nat × MemWidth × E)) (i j : Nat) :
    extByteAt (compactExt l) i j = extByteAt l i j :=
  compactExtGo_byteAt l [] i j rfl

/-- `σ` with its store logs compacted. -/
def St.compact (σ : St) : St :=
  { σ with stack := compactLog σ.stack, heap := compactLog σ.heap, input := compactLog σ.input,
           ext := compactExt σ.ext }

theorem St.compact_cell (cx : Ctx) (σ : St) (r : Rgn) (j : Nat) :
    σ.compact.cell cx r j = σ.cell cx r j := by
  cases r <;> simp only [St.cell, St.compact, compactLog_byteAt, compactExt_byteAt]

theorem same_compact (cx : Ctx) (ρ : Env) (σ : St) : Same cx ρ ρ σ σ.compact where
  pc := rfl
  nsym := rfl
  regs := fun _ _ => rfl
  nframes := rfl
  frames := fun _ _ _ h => h
  used := rfl
  cells := fun r _ j => by rw [St.compact_cell]

theorem Same.trans {cx : Ctx} {ρ1 ρ2 ρ3 : Env} {σ1 σ2 σ3 : St} (h1 : Same cx ρ1 ρ2 σ1 σ2)
    (h2 : Same cx ρ2 ρ3 σ2 σ3) : Same cx ρ1 ρ3 σ1 σ3 where
  pc := h2.pc.trans h1.pc
  nsym := h2.nsym.trans h1.nsym
  regs := fun i hi => (h2.regs i hi).trans (h1.regs i hi)
  nframes := h2.nframes.trans h1.nframes
  frames := fun i hi cf h => h2.frames i (h1.nframes ▸ hi) cf (h1.frames i hi cf h)
  used := h2.used.trans h1.used
  cells := fun r hr j => (h2.cells r hr j).trans (h1.cells r hr j)

/-- The link words of the compacted state. -/
def linkValsC (ρ : Env) (σ : St) : List UInt64 := linkVals ρ σ.compact

/-- The next instance's entry: the abstraction of the compacted state. -/
def absStC (b : Nat) (σ : St) : St := absSt b σ.compact

/-- **The receiver's link, with compacted logs**: as `same_abs`, with one link word per store
entry that some byte still reads. -/
theorem absStC_same (cx : Ctx) (ρ : Env) (σ : St) (pre : List UInt64) (hsz : σ.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkValsC ρ σ } σ (absStC pre.length σ) :=
  (same_compact cx ρ σ).trans (absSt_same cx ρ σ.compact pre hsz)

/-- `absStC_same` with the next instance's call-record words after the link words. -/
theorem absStC_same_ext (cx : Ctx) (ρ : Env) (σ : St) (pre extra : List UInt64)
    (hsz : σ.regs.size = 11) :
    Same cx ρ { ρ with vars := pre ++ linkValsC ρ σ ++ extra } σ (absStC pre.length σ) :=
  (same_compact cx ρ σ).trans (absSt_same_ext cx ρ σ.compact pre extra hsz)

#trjitt_verify_axioms absStC_same
#trjitt_verify_axioms absStC_same_ext

end Trjitt.Decompile.Sym
