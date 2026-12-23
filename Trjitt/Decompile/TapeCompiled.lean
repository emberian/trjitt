import Trjitt.Decompile.TapeWalk

/-!
# The code of a tape does what the tape says

`TapeCode` is what the unproved allocator hands over beside the program: which words of memory the caller puts in the frame,
the notes `walk` follows, and where the results lie. `codeOk` is the check. `code_sound`: a run that ends well with `r0 = 1`
is one on which the tape evaluates, and writing the results where `writes` says gives the memory the tape gives.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- The results as stores, the newest first. -/
def TapeCode.writes (C : TapeCode) (d : ByteArray) : List (Nat × MemWidth × UInt64) := (C.puts.map (Put.write d)).reverse

/-- The caller's part before the run: the inputs lie in the frame. -/
def TapeCode.Loaded (C : TapeCode) (M : Mem) (d : ByteArray) : Prop := ∀ p ∈ C.inputs, readU64LE d (8 * p.1) = readM M p.2 .b8

section
variable {t : FissionTape} {M : Mem} {T : Nat → UInt64} {σ : SSt} {d : ByteArray}

/-! ## The table exists -/

def valsFrom (M : Mem) : List FissionOp → Array UInt64 → Array UInt64
  | [], v => v
  | o :: l, v => valsFrom M l (v.push (opVal M (fun k => v.getD k 0) o))

theorem valsFrom_spec (M : Mem) : ∀ (l : List FissionOp) (v : Array UInt64), (valsFrom M l v).size = v.size + l.length ∧
    ∀ k, k < v.size → (valsFrom M l v).getD k 0 = v.getD k 0 := by
  intro l
  induction l with
  | nil => intro v; exact ⟨rfl, fun _ _ => rfl⟩
  | cons o l ih =>
    intro v
    obtain ⟨h1, h2⟩ := ih (v.push (opVal M (fun k => v.getD k 0) o))
    refine ⟨by rw [valsFrom, h1]; simp; omega, fun k hk => ?_⟩
    rw [valsFrom, h2 k (by simp; omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hk]

theorem opVal_congr {T T' : Nat → UInt64} {o : FissionOp} (h : ∀ a ∈ o.refs, T a = T' a) : opVal M T o = opVal M T' o := by
  cases o <;> simp_all [opVal, FissionOp.refs]

theorem exists_values (hok : tapeOk t = true) (M : Mem) : ∃ T, Values t M T := by
  refine ⟨fun k => (valsFrom M t.ops.toList t.consts).getD k 0, fun k hk => (valsFrom_spec M _ _).2 k hk, fun i hi => ?_⟩
  have key : ∀ (l : List FissionOp) (v : Array UInt64) (j : Nat) (hj : j < l.length), (∀ i, (hi : i < l.length) → ∀ a ∈ l[i].refs, a < v.size + i) →
      (valsFrom M l v).getD (v.size + j) 0 = opVal M (fun k => (valsFrom M l v).getD k 0) l[j] := by
    intro l
    induction l with
    | nil => intro v j hj; cases hj
    | cons o l ih =>
      intro v j hj hr
      have hs := (valsFrom_spec M l (v.push (opVal M (fun k => v.getD k 0) o))).2
      cases j with
      | zero =>
        simp only [valsFrom, Nat.add_zero, List.getElem_cons_zero]
        rw [hs v.size (by simp)]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
        refine opVal_congr fun a ha => ?_
        have hv : a < v.size := by simpa using hr 0 (by simp) a (by simpa using ha)
        have := hs a (by simp; omega)
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hv, ite_false] at this
        exact this.symm
      | succ j =>
        have := ih (v.push (opVal M (fun k => v.getD k 0) o)) j (by simpa using hj) (fun i hi a ha => by
          have := hr (i + 1) (by simpa using hi) a (by simpa using ha)
          simp; omega)
        simp only [Array.size_push] at this
        rw [show v.size + (j + 1) = v.size + 1 + j by omega]
        simpa [valsFrom] using this
  have := key t.ops.toList t.consts i (by simpa using hi) (fun i hi a ha => refs_of hok (by simpa using hi) (by
    rw [getElem!_pos t.ops i (by simpa using hi)]; simpa using ha))
  rw [getElem!_pos t.ops i hi]
  simpa using this

/-! ## The start -/

theorem start_holds {C : TapeCode} {s : VmState} (h1 : RegsWf s) (h2 : s.getReg 10 = 0x200001000) (h3 : s.frames = #[]) (h4 : s.mem.stack.vaddr = Trjitt.Backend.FrameGuest.stackBase)
    (h5 : 4096 ≤ s.mem.stack.data.size) (h6 : s.mem.stack.writable = true) (h7 : C.Loaded M s.mem.stack.data) : Holds M T C.start s where
  nregs := h1
  sregs := by simp [TapeCode.start]
  regs := fun r x hx => by
    simp only [SSt.reg, TapeCode.start, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hx
    split at hx <;> simp_all
  r10 := h2
  frames := h3
  base := h4
  size := h5
  wr := h6
  frame := by
    have fold : ∀ (l : List (Nat × Nat)) (f : Array (Option Sx)), f.size = 512 → (∀ p ∈ l, readU64LE s.mem.stack.data (8 * p.1) = readM M p.2 .b8) →
        (∀ j x, f.getD j none = some x → j < 512 ∧ readU64LE s.mem.stack.data (8 * j) = x.eval M T) →
        ∀ j x, (l.foldl (fun f p => f.setIfInBounds p.1 (some (.mem .b8 p.2))) f).getD j none = some x → j < 512 ∧ readU64LE s.mem.stack.data (8 * j) = x.eval M T := by
      intro l
      induction l with
      | nil => intro f _ _ hf; exact hf
      | cons p l ih =>
        intro f hs hl hf
        refine ih _ (by simpa using hs) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) fun j x hx => ?_
        by_cases e : p.1 = j
        · subst e
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_true] at hx
          split at hx
          · rename_i hlt
            simp only [Option.getD_some, Option.some.injEq] at hx
            subst hx
            exact ⟨by omega, hl p (by simp)⟩
          · simp at hx
        · exact hf j x (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne e] using hx)
    intro j x hx
    refine fold C.inputs.toList (Array.replicate 512 none) (by simp) (fun p hp => h7 p (by simpa using hp)) (fun j x h => ?_) j x (by simpa [SSt.word, TapeCode.start] using hx)
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp_all

/-! ## The end -/

theorem srcOk_sound (hV : Values t M T) (hF : FrameIs M T σ d) {a : Nat} {q : Src} (h : srcOk t σ a q = true) : q.read d = T a := by
  cases q with
  | lit c => exact isRef_sound hV h
  | word j =>
    simp only [srcOk] at h
    split at h
    · rename_i x hx
      rw [Src.read, (hF j x hx).2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨h1, h2⟩, h3⟩
      · exact isRef_sound hV h
      · rw [isOp_sound hV h3, ← hV.op _ h2, show t.consts.size + (a - t.consts.size) = a by omega]
    · cases h

theorem putsOk_sound (hV : Values t M T) (hF : FrameIs M T σ d) : ∀ (l : List FissionOp) (ps : List Put), putsOk t σ l ps = true →
    (ps.map (Put.write d)).reverse = storesOn T l := by
  intro l
  induction l with
  | nil => intro ps h; cases ps with
    | nil => rfl
    | cons => cases h
  | cons o l ih =>
    intro ps h
    cases o
    case store w a at' =>
      cases ps with
      | nil => cases h
      | cons p ps =>
        simp only [putsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
        simp only [List.map_cons, List.reverse_cons, storesOn, ih ps h5, Put.write, h1, h2, h3, srcOk_sound hV hF h4]
    case storex w a b at' =>
      cases ps with
      | nil => cases h
      | cons p ps =>
        simp only [putsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        split at h4
        · rename_i y hy
          simp only [List.map_cons, List.reverse_cons, storesOn, ih ps h5, Put.write, h1, h2, hy, srcOk_sound hV hF h3, srcOk_sound hV hF h4]
        · cases h4
    all_goals exact ih ps (by simpa [putsOk] using h)

theorem unitsOn_at : ∀ (l : List FissionOp) (u0 : Option Nat) (u : Nat) (x : UInt64), unitsAt l u0 = some u → (∀ a, u0 = some a → x = T a) → unitsOn T l x = T u := by
  intro l
  induction l with
  | nil => intro u0 u x h h0; exact h0 u h
  | cons o l ih =>
    intro u0 u x h h0
    cases o
    case out a slot =>
      simp only [unitsAt] at h
      refine ih _ u _ h fun b hb => ?_
      split at hb
      · rename_i e; cases hb; simp [e]
      · rename_i e; rw [ite_eq_right e]; exact h0 b hb
    all_goals exact ih u0 u x (by simpa [unitsAt] using h) h0

/-- What a run of checked code that ends well with `r0 = 1` shows: the tape runs, to values that lie where the notes say. -/
theorem code_run {Ps : Array Prog} {prog : VerifiedProgram} {C : TapeCode} (hc : codeOk prog t C = true) {sys : SyscallHandler} {n : Nat} {s sF : VmState}
    (hpc : s.pc = prog.entryPc) (h1 : RegsWf s) (h2 : s.getReg 10 = 0x200001000) (h3 : s.frames = #[]) (h4 : s.mem.stack.vaddr = Trjitt.Backend.FrameGuest.stackBase)
    (h5 : 4096 ≤ s.mem.stack.data.size) (h6 : s.mem.stack.writable = true) (h7 : C.Loaded M s.mem.stack.data)
    (hrun : runFuel prog sys n s = .halt .ok sF) (h0 : sF.getReg 0 = 1) :
    ∃ fin σ T, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ Values t M T ∧ FrameIs M T σ sF.mem.stack.data ∧ (∀ k, k < t.consts.size + t.ops.size → fin.vals.getD k 0 = T k) ∧
      evalTape Ps t M = some (applyStores M (storesOn T t.ops.toList), unitsOn T t.ops.toList 0) ∧ putsOk t σ t.ops.toList C.puts = true ∧
      (∃ u, unitsAt t.ops.toList none = some u ∧ srcOk t σ u C.units = true) ∧ ∀ p ∈ C.rets, p.1 < t.consts.size + t.ops.size ∧ srcOk t σ p.1 p.2 = true := by
  simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  obtain ⟨T, hV⟩ := exists_values c1 M
  split at c6
  · cases c6
  · rename_i σ l hw
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at c6
    obtain ⟨⟨c6, c7⟩, c8⟩ := c6
    obtain ⟨g1, g2⟩ := walk_sound c3 c4 hV c5 _ _ _ _ _ _ hw n s sF hpc (start_holds h1 h2 h3 h4 h5 h6 h7) (fun i hi => by cases hi) ⟨hrun, h0⟩
    have hg : ∀ i, i < t.ops.size → Passed T t.ops[i]! := fun i hi => by
      have := c6 i hi
      unfold tested at this
      split at this
      · exact g1 i (by simpa using this)
      · exact g1 i (by simpa using this)
      · rename_i n1 n2
        cases ho : t.ops[i]! <;> first | trivial | exact absurd ho (n1 _ _) | exact absurd ho (n2 _ _ _)
    obtain ⟨fin, f1, f2⟩ := trun_of_passed (Ps := Ps) hV c1 c2 hg
    split at c8
    · rename_i u hu
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c8
      exact ⟨fin, σ, T, f1, hV, g2.frame, fun k hk => f2.vals k (by rw [f2.size]; exact hk), evalTape_of_passed hV c1 c2 hg, c7, ⟨u, hu, c8.1⟩, c8.2⟩
    · cases c8

/-- **A run of checked code that ends well with `r0 = 1` is the tape's**: the tape evaluates on the memory the inputs came from,
and gives the results of the run. -/
theorem code_sound {Ps : Array Prog} {prog : VerifiedProgram} {C : TapeCode} (hc : codeOk prog t C = true) {sys : SyscallHandler} {n : Nat} {s sF : VmState}
    (hpc : s.pc = prog.entryPc) (h1 : RegsWf s) (h2 : s.getReg 10 = 0x200001000) (h3 : s.frames = #[]) (h4 : s.mem.stack.vaddr = Trjitt.Backend.FrameGuest.stackBase)
    (h5 : 4096 ≤ s.mem.stack.data.size) (h6 : s.mem.stack.writable = true) (h7 : C.Loaded M s.mem.stack.data)
    (hrun : runFuel prog sys n s = .halt .ok sF) (h0 : sF.getReg 0 = 1) :
    evalTape Ps t M = some (applyStores M (C.writes sF.mem.stack.data), C.units.read sF.mem.stack.data) := by
  obtain ⟨fin, σ, T, -, hV, hF, -, he, c7, ⟨u, hu, c8⟩, -⟩ := code_run (Ps := Ps) hc hpc h1 h2 h3 h4 h5 h6 h7 hrun h0
  rw [he, ← putsOk_sound hV hF _ _ c7, unitsOn_at _ _ u 0 hu (fun a ha => by cases ha), ← srcOk_sound hV hF c8]
  rfl

/-- ... and the other values that were wanted are the tape's. -/
theorem code_rets {Ps : Array Prog} {prog : VerifiedProgram} {C : TapeCode} (hc : codeOk prog t C = true) {sys : SyscallHandler} {n : Nat} {s sF : VmState}
    (hpc : s.pc = prog.entryPc) (h1 : RegsWf s) (h2 : s.getReg 10 = 0x200001000) (h3 : s.frames = #[]) (h4 : s.mem.stack.vaddr = Trjitt.Backend.FrameGuest.stackBase)
    (h5 : 4096 ≤ s.mem.stack.data.size) (h6 : s.mem.stack.writable = true) (h7 : C.Loaded M s.mem.stack.data)
    (hrun : runFuel prog sys n s = .halt .ok sF) (h0 : sF.getReg 0 = 1) :
    ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ ∀ p ∈ C.rets, p.2.read sF.mem.stack.data = fin.vals.getD p.1 0 := by
  obtain ⟨fin, σ, T, hf, hV, hF, hT, -, -, -, hr⟩ := code_run (Ps := Ps) hc hpc h1 h2 h3 h4 h5 h6 h7 hrun h0
  exact ⟨fin, hf, fun p hp => by rw [hT p.1 (hr p hp).1]; exact srcOk_sound hV hF (hr p hp).2⟩

end

#trjitt_verify_axioms code_sound

end Trjitt.Decompile.TapeCode
