import Trjitt.Decompile.FissionTapeState

/-!
# One instruction

If the checker takes an instruction from `τ` to `τ'`, the machine, from any state `τ` describes,
goes to one `τ'` describes (`Goes`), and what it charges is what `τ'` counts.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData setRgn)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Addresses -/

theorem stripAdd_sound {E : World} {t : Tab} (ok : Ok E t) : ∀ (d : Nat) (x : Atom) (c : UInt64),
    x.val E + c = (stripAdd t d x c).1.val E + (stripAdd t d x c).2 := by
  intro d
  induction d with
  | zero => intro x c; rfl
  | succ d ih =>
    intro x c
    unfold stripAdd
    split
    · rename_i a b hg
      rw [← ih a (c + b), ok.get hg]
      simp only [Node.val, BinOp.eval, Atom.val_k]
      rw [UInt64.add_comm c b, UInt64.add_assoc]
    · rename_i a b hg
      rw [← ih a (c - b), ok.get hg]
      simp only [Node.val, BinOp.eval, Atom.val_k]
      rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.add_comm (-b) c]
    · rfl

/-- `region` places every input address in the input. -/
def InputRegion (F : FEnv) (len : Nat) (region : UInt64 → Option (Rgn × Nat)) : Prop :=
  ∀ j, j + len ≤ F.f.base.size → region (0x400000000 + j.toUInt64) = some (.input, j)

theorem input_toNat {j : Nat} (h : j < 2 ^ 32) : (0x400000000 + j.toUInt64 : UInt64).toNat = 0x400000000 + j := by
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  change (17179869184 + j % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem offsetOf_none {v a l : UInt64} {n : Nat} (h : v.toNat + n < a.toNat) : Shape.offsetOf ⟨v, n⟩ a l = none := by
  unfold Shape.offsetOf
  dsimp only
  split
  · rw [if_neg]
    have : v ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ this]
    omega
  · rfl

theorem offsetOf_input {n j : Nat} {l : UInt64} (hn : n < 2 ^ 32) (hj : j + l.toNat ≤ n) :
    Shape.offsetOf ⟨0x400000000, n⟩ (0x400000000 + j.toUInt64) l = some j := by
  have e := input_toNat (j := j) (by omega)
  have hle : (0x400000000 : UInt64) ≤ 0x400000000 + j.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [e]; exact Nat.le_add_right _ _)
  unfold Shape.offsetOf
  dsimp only
  have h2 : (0x400000000 + j.toUInt64 - 0x400000000 : UInt64).toNat = j := by
    rw [UInt64.toNat_sub_of_le _ _ hle, e]
    exact Nat.add_sub_cancel_left _ _
  rw [if_pos hle, h2, if_pos hj]

/-- With gaps between frames, a place at least twice the stack's size up is not in it. -/
theorem phys_big {o fs n l : Nat} (hq : o / fs % 2 ≠ 1) (h : 2 * n < o) : ¬ o / fs / 2 * fs + o % fs + l ≤ n := by
  have h3 := Nat.div_add_mod o fs
  have h4 : fs * (o / fs) = 2 * (o / fs / 2 * fs) := by
    have : o / fs = 2 * (o / fs / 2) := by omega
    calc fs * (o / fs) = fs * (2 * (o / fs / 2)) := by rw [← this]
      _ = 2 * (o / fs / 2 * fs) := by rw [Nat.mul_left_comm, Nat.mul_comm fs]
  omega

theorem stack_off {j : Nat} (hj : j < 2 ^ 32) : (0x200000000 : UInt64) ≤ 0x400000000 + j.toUInt64 ∧
    (0x400000000 + j.toUInt64 - 0x200000000 : UInt64).toNat = 0x200000000 + j := by
  have e := input_toNat hj
  have hle : (0x200000000 : UInt64) ≤ 0x400000000 + j.toUInt64 :=
    UInt64.le_iff_toNat_le.mpr (by rw [e]; change 8589934592 ≤ _; omega)
  exact ⟨hle, by rw [UInt64.toNat_sub_of_le _ _ hle, e]; change _ - 8589934592 = _; omega⟩

theorem gap_none {n j fs : Nat} {l : UInt64} (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Shape.offsetOfGapped ⟨0x200000000, n⟩ fs (0x400000000 + j.toUInt64) l = none := by
  obtain ⟨hle, h2⟩ := stack_off hj
  unfold Shape.offsetOfGapped
  split
  · exact offsetOf_none (by rw [input_toNat hj]; change 8589934592 + n < _; omega)
  · dsimp only
    rw [h2]
    split
    · rfl
    · rename_i hq
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq
      rw [if_neg (phys_big hq.1 (by omega))]

theorem slice_none {n j : Nat} {cfg : AgaveConfig} {l : UInt64} (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Shape.sliceOffset ⟨0x200000000, n⟩ cfg (0x400000000 + j.toUInt64) l = none := by
  obtain ⟨hle, h2⟩ := stack_off hj
  unfold Shape.sliceOffset
  split
  · dsimp only
    rw [h2]
    split
    · rfl
    · rename_i hq
      simp only [beq_iff_eq] at hq
      rw [if_neg (phys_big hq (by omega))]
  · exact offsetOf_none (by rw [input_toNat hj]; change 8589934592 + n < _; omega)

theorem gapFault_false {n j : Nat} {cfg : AgaveConfig} {l : UInt64} (hn : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Shape.isStackGapFault ⟨0x200000000, n⟩ cfg (0x400000000 + j.toUInt64) l = false := by
  obtain ⟨hle, h2⟩ := stack_off hj
  unfold Shape.isStackGapFault
  split
  · rfl
  · dsimp only
    rw [h2, if_neg (by omega)]

section
variable {F : FEnv} (hF : FOk F)
include hF

theorem inputRegion_read (len : UInt64) (hl : len ≠ 0) : InputRegion F len.toNat (Sym.readRegion F.cx · len) := by
  intro j hj
  have hl' : 0 < len.toNat := by
    rcases Nat.eq_zero_or_pos len.toNat with h | h
    · exact absurd (UInt64.toNat.inj h) hl
    · exact h
  have hn := hF.frame.2.2.2.1
  rw [hF.cx]
  show Sym.readRegion (ctxOf F.P F.f) _ len = _
  unfold Sym.readRegion
  simp only [ctxOf]
  rw [slice_none hF.frame.2.2.2.2.1 (by omega), offsetOf_input hn hj]

theorem inputRegion_write (len : UInt64) (hl : len ≠ 0) : InputRegion F len.toNat (Sym.writeRegion F.cx · len) := by
  intro j hj
  have hl' : 0 < len.toNat := by
    rcases Nat.eq_zero_or_pos len.toNat with h | h
    · exact absurd (UInt64.toNat.inj h) hl
    · exact h
  have hn := hF.frame.2.2.2.1
  rw [hF.cx]
  show Sym.writeRegion (ctxOf F.P F.f) _ len = _
  unfold Sym.writeRegion
  simp only [ctxOf]
  rw [slice_none hF.frame.2.2.2.2.1 (by omega), offsetOf_input hn hj]

theorem inputRegion_load (w : MemWidth) : InputRegion F w.bytes.toNat (Sym.loadRegion F.cx · w.bytes) := by
  have hw : w.bytes ≠ 0 := by cases w <;> decide
  have hp : 0 < w.bytes.toNat := by cases w <;> decide
  intro j hj
  have hn := hF.frame.2.2.2.1
  show Sym.loadRegion F.cx _ w.bytes = _
  unfold Sym.loadRegion
  split
  · exact inputRegion_read hF w.bytes hw j hj
  · rw [hF.cx]
    simp only [ctxOf]
    simp only [gap_none hF.frame.2.2.2.2.1 (show j < 2 ^ 32 by omega), gapFault_false hF.frame.2.2.2.2.1 (show j < 2 ^ 32 by omega),
      offsetOf_input hn hj, Bool.false_eq_true, if_false]

theorem inputRegion_store (w : MemWidth) : InputRegion F w.bytes.toNat (Sym.storeRegion F.cx · w.bytes) := by
  have hw : w.bytes ≠ 0 := by cases w <;> decide
  have hp : 0 < w.bytes.toNat := by cases w <;> decide
  intro j hj
  have hn := hF.frame.2.2.2.1
  show Sym.storeRegion F.cx _ w.bytes = _
  unfold Sym.storeRegion
  split
  · exact inputRegion_write hF w.bytes hw j hj
  · rw [hF.cx]
    simp only [ctxOf]
    simp only [gap_none hF.frame.2.2.2.2.1 (show j < 2 ^ 32 by omega), gapFault_false hF.frame.2.2.2.2.1 (show j < 2 ^ 32 by omega),
      offsetOf_input hn hj, Bool.false_eq_true, if_false]

end

theorem ofInt_add_nat {b D : UInt64} {j : Nat} {δ : Int} (hd : (D.toNat : Int) = δ ∨ (D.toNat : Int) = δ + 2 ^ 64)
    (hj : j < 2 ^ 32) (h0 : 0 ≤ (j : Int) + δ) (h1 : (j : Int) + δ < 2 ^ 32) (hb : b = 0x400000000 + j.toUInt64) :
    b + D = 0x400000000 + ((j : Int) + δ).toNat.toUInt64 := by
  apply UInt64.toNat.inj
  rw [input_toNat (by omega), UInt64.toNat_add, hb, input_toNat hj]
  rcases hd with e | e <;> omega

/-- **Where an access goes.** The place the checker takes for `x + off` is where the machine's own
translation finds that address. -/
theorem place_spec {E : World} {F : FEnv} {δ : Nat → Int} (hX : XOk E F.X δ) (hF : FOk F) (τ : XSt) (x : Atom) (off : UInt64)
    {len : Nat} (hlen : 0 < len) (wr : Bool) {region : UInt64 → Option (Rgn × Nat)} (hr : InputRegion F len region) :
    Spec E (place F τ x off len wr region) fun q =>
      q.2.1.val E = x.val E ∧ (∃ r o, region (x.val E + off) = some (r, o) ∧ PlaceAt F E len wr r o q.1) ∧
      (∀ v, q.2.2 = some v → v = x.val E + off) ∧
      (q.2.2 = none → ∃ j, j + len ≤ F.f.base.size ∧ x.val E + off = 0x400000000 + j.toUInt64) := by
  unfold place
  refine Spec.bind Spec.table fun t ok => ?_
  have flat : ∀ v, x.val E = v → Spec E (match region (v + off) with
      | some (r, o) => pure (Place.flat r o, Atom.k v, some (v + off))
      | none => fail s!"fault at {τ.pc}: address {v + off}") fun q =>
      q.2.1.val E = x.val E ∧ (∃ r o, region (x.val E + off) = some (r, o) ∧ PlaceAt F E len wr r o q.1) ∧
      (∀ v, q.2.2 = some v → v = x.val E + off) ∧
      (q.2.2 = none → ∃ j, j + len ≤ F.f.base.size ∧ x.val E + off = 0x400000000 + j.toUInt64) := fun v hv => by
    split
    · rename_i r o hro
      refine Spec.pure ⟨hv.symm, ⟨r, o, by rw [hv]; exact hro, rfl, rfl⟩, fun w hw => ?_, fun h => by cases h⟩
      cases hw
      rw [hv]
    · exact Spec.fail
  split
  · rename_i v
    exact flat v rfl
  · rename_i n
    split
    · rename_i w a j hfw
      unfold findWin at hfw
      have hs := stripAdd_sound ok 24 (.v n) off
      generalize stripAdd t 24 (.v n) off = rc at hs hfw
      obtain ⟨root, c⟩ := rc
      dsimp only at hs hfw
      obtain ⟨w', hw', hfw⟩ := List.exists_of_findSome?_eq_some hfw
      have hlt := List.mem_range.mp hw'
      split at hfw
      · rename_i hroot
        split at hfw
        · rename_i a' b' hla hlb
          split at hfw
          · rename_i hc
            cases hfw
            obtain ⟨hb, -, h1, h2, h3⟩ := hc
            subst hb
            have hW := hX.wins.ok _ hlt
            generalize hj : (F.X.wins[w]!.r0 + c - 0x400000000).toNat = j at hla hlb ⊢
            have hjs := lay_lt hF.frame hlb
            have hsz := hF.frame.2.2.2.1
            -- the recorded address
            have hrec : F.X.wins[w]!.r0 + c = 0x400000000 + j.toUInt64 := by
              rw [← hj]
              simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]
              grind
            have haddr : (Atom.v n).val E + off = (0x400000000 + j.toUInt64) + F.X.wins[w]!.d.val E := by
              rw [hs, ← hroot, hW.d, ← hrec]
              grind
            -- its span holds the whole reach
            obtain ⟨sp, hsp, s1, s2, s3⟩ := lay_span hla
            have hmem : F.X.wins[w]! ∈ F.X.wins.toList := by
              rw [getElem!_pos F.X.wins w hlt]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
            have hz1 := hW.zlo
            have hz2 := hW.zhi
            have hl := hW.low
            have hh := hW.high
            have hsub : sp.at' ≤ F.X.wins[w]!.zlo ∧ F.X.wins[w]!.zhi ≤ sp.at' + sp.len := by
              rcases hF.wins _ hmem sp hsp with g | g | g
              · omega
              · omega
              · exact g
            have hspan := hF.frame.1 sp hsp
            have hmove := ofInt_add_nat (δ := δ w) hW.disp (j := j) (by omega) (by omega) (by omega) rfl
            rw [← haddr] at hmove
            split
            · rename_i hfix
              have h0 : δ w = 0 := by
                unfold Win.fixedAt at hfix
                simp only [decide_eq_true_eq] at hfix
                omega
              rw [h0] at hmove
              simp only [Int.add_zero, Int.toNat_natCast] at hmove
              refine Spec.pure ⟨rfl, ⟨.input, j, ?_, rfl, rfl⟩, fun v hv => ?_, fun h => by cases h⟩
              · rw [hmove]; exact hr j (by omega)
              · cases hv; exact hmove.symm
            · rename_i hfix
              have hfix : F.X.wins[w]!.fixedAt = false := by simpa using hfix
              have hreg := hr ((j : Int) + δ w).toNat (by omega)
              refine Spec.pure ⟨rfl, ⟨.input, _, by rw [hmove]; exact hreg, rfl, hfix, fun hwr => ?_, fun i hi => ?_⟩,
                fun v hv => (by cases hv), fun _ => ⟨_, by omega, hmove⟩⟩
              · rcases h3 with g | g | g
                · rw [g] at hwr; cases hwr
                · exact g
                · rw [hfix] at g; cases g
              · have hin : InWin F.X.wins w (a + i) := ⟨hlt, by omega, by omega⟩
                refine ⟨hin, ?_⟩
                have hat := (hin.at hX).1
                rw [lay_of hF.frame hsp (by omega)]
                congr 1
                omega
          · cases hfw
        · cases hfw
      · cases hfw
    · split
      · rename_i v hv
        exact flat v (Facts.value_sound hX.facts ok hv)
      · exact Spec.fail

/-! ## Registers -/

/-- The registers `ms` of the machine are what `rs` says. -/
def RegsRel (E : World) (rs : Array (Option Atom)) (ms : Array UInt64) : Prop :=
  rs.size = 11 ∧ ms.size = 11 ∧ ∀ i, i < 11 → RegIs E (rs.getD i none) ms[i]!

theorem getD_set! {α : Type} (a : Array α) (i j : Nat) (x d : α) (h : j < a.size) :
    (a.set! i x).getD j d = if i = j then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

theorem set!_get! (a : Array UInt64) (i j : Nat) (x : UInt64) (h : j < a.size) :
    (a.set! i x)[j]! = if i = j then x else a[j]! := by
  simp only [getElem!_def, Array.set!, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

theorem RegsRel.set {E : World} {rs : Array (Option Atom)} {ms : Array UInt64} (h : RegsRel E rs ms) (r : Nat)
    {x : Option Atom} {v : UInt64} (hx : RegIs E x v) : RegsRel E (rs.set! r x) (ms.set! r v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun i hi => ?_⟩
  rw [getD_set! _ _ _ _ _ (by omega), set!_get! _ _ _ _ (by omega)]
  split
  · exact hx
  · exact h3 i hi

theorem reg_spec {E : World} (τ : XSt) (r : Reg) : Spec E (τ.reg r) fun x => τ.regs.getD r.toNat none = some x := by
  unfold XSt.reg
  split
  · rename_i x h; exact Spec.pure h
  · exact Spec.fail

theorem RegsRel.get {E : World} {rs : Array (Option Atom)} {ms : Array UInt64} (h : RegsRel E rs ms) {r : Nat} {x : Atom}
    (hx : rs.getD r none = some x) : ms[r]! = x.val E := by
  have hr : r < 11 := by
    by_cases hr : r < rs.size
    · rw [← h.1]; exact hr
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hx
      cases hx
  exact h.2.2 r hr x hx

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ τ' : XSt} {s s' : VmState} {sys : SyscallHandler}

theorem Sim.rr (h : Sim F E c0 τ s) : RegsRel E τ.regs s.regs := ⟨h.nsym, h.nregs, h.regs⟩

theorem Sim.tick (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) : ¬ s.cu ≤ 0 ∧ (s.cu - 1).toInt = s.cu.toInt - 1 := by
  have hcu := h.cu
  have hpos : ¬ s.cu ≤ 0 := by
    rw [Int64.le_iff_toInt_le]
    change ¬ s.cu.toInt ≤ 0
    omega
  exact ⟨hpos, Sym.cu_pred hpos⟩

/-- The machine goes from `s` to a state `τ'` describes, in no more steps than `τ'` has charged more
units than `τ`. -/
def Goes (F : FEnv) (E : World) (sys : SyscallHandler) (c0 : Int) (τ τ' : XSt) (s : VmState) : Prop :=
  ∃ s' k, (∀ fuel, runFuel F.P.p sys (k + fuel) s = runFuel F.P.p sys fuel s') ∧ Sim F E c0 τ' s' ∧
    charge E τ + k ≤ charge E τ'

theorem Goes.one (hs : stepInsn F.P.p sys s = .cont s') (h : Sim F E c0 τ' s') (hc : charge E τ + 1 ≤ charge E τ') :
    Goes F E sys c0 τ τ' s := by
  refine ⟨s', 1, fun fuel => ?_, h, hc⟩
  rw [Nat.add_comm, runFuel, hs]

/-- A step that changes registers, the program counter and the meter. -/
theorem Sim.regsOnly (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {rs : Array (Option Atom)} {ms : Array UInt64}
    (hr : RegsRel E rs ms) (pc : Nat) :
    Sim F E c0 { τ with pc := pc, used := τ.used + 1, regs := rs } { s with pc := pc, cu := s.cu - 1, regs := ms } where
  pc := rfl
  nregs := hr.2.1
  nsym := hr.1
  regs := hr.2.2
  nframes := h.nframes
  frames := h.frames
  cu := by
    have h1 := (h.tick hc).2
    have h2 := h.cu
    change (s.cu - 1).toInt = c0 - (charge E { τ with pc := pc, used := τ.used + 1, regs := rs } : Nat)
    simp only [charge] at h2 ⊢
    omega
  shape := h.shape
  mem := by
    obtain ⟨Mc, m⟩ := h.mem
    exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
  ret := h.ret

/-! ## Arithmetic instructions -/

/-- What `blurs` says is so: the instruction sets that register to some value and does nothing else. -/
theorem blurs_step {i : Insn} {τ : XSt} {d : Reg} (h : blurs τ i = some d) (sys : SyscallHandler) (s : VmState) (h1 : s.pc < F.P.p.numSlots) (h2 : F.P.p.insns[s.pc]! = some i)
    (h3 : ¬ s.cu ≤ 0) : ∃ v, stepInsn F.P.p sys s = .cont { s with pc := s.pc + 1, cu := s.cu - 1, regs := s.regs.set! d.toNat v } := by
  cases i with
  | alu64Imm op d' m =>
    simp only [blurs] at h
    split at h
    · rename_i hh
      cases h
      obtain ⟨u, hu⟩ := neverFaults_sound (ver := F.P.p.version) (imm := true) (x := ({ s with cu := s.cu - 1 } : VmState).getReg d) (y := sext32To64 m) hh.2.1
      refine ⟨u, ?_⟩
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [Bool.false_eq_true, if_false] at hu
      simp only [hu]
      rfl
    · cases h
  | alu64Reg op d' q =>
    simp only [blurs] at h
    split at h
    · rename_i hh
      cases h
      obtain ⟨u, hu⟩ := neverFaults_sound (ver := F.P.p.version) (imm := false) (x := ({ s with cu := s.cu - 1 } : VmState).getReg d) (y := ({ s with cu := s.cu - 1 } : VmState).getReg q) hh.1
      refine ⟨u, ?_⟩
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [Bool.false_eq_true, if_false] at hu
      simp only [hu]
      rfl
    · cases h
  | alu32Imm op d' m =>
    simp only [blurs] at h
    split at h
    · rename_i hh
      cases h
      obtain ⟨u, hu⟩ := neverFaults_sound (ver := F.P.p.version) (imm := true) (x := ({ s with cu := s.cu - 1 } : VmState).getReg d) (y := sext32To64 m) hh.2.1
      refine ⟨u, ?_⟩
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true] at hu
      simp only [hu]
      rfl
    · cases h
  | alu32Reg op d' q =>
    simp only [blurs] at h
    split at h
    · rename_i hh
      cases h
      obtain ⟨u, hu⟩ := neverFaults_sound (ver := F.P.p.version) (imm := false) (x := ({ s with cu := s.cu - 1 } : VmState).getReg d) (y := ({ s with cu := s.cu - 1 } : VmState).getReg q) hh.1
      refine ⟨u, ?_⟩
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true] at hu
      simp only [hu]
      rfl
    · cases h
  | _ => simp only [blurs, reduceCtorEq] at h

theorem aluStep_spec (hX : XOk E F.X δ) (i : Insn) (τ : XSt) :
    Spec E (aluStep F i τ) fun τ' => ∃ rs, τ' = { τ with regs := rs } ∧ rs.size = τ.regs.size ∧
      ∀ (sys : SyscallHandler) (s : VmState), RegsRel E τ.regs s.regs → s.pc < F.P.p.numSlots → F.P.p.insns[s.pc]! = some i →
        ¬ s.cu ≤ 0 → ∃ ms, stepInsn F.P.p sys s = .cont { s with pc := s.pc + 1, cu := s.cu - 1, regs := ms } ∧ RegsRel E rs ms := by
  have fin : ∀ (d : Reg) (x : Atom),
      (∀ (sys : SyscallHandler) (s : VmState), RegsRel E τ.regs s.regs → s.pc < F.P.p.numSlots → F.P.p.insns[s.pc]! = some i →
        ¬ s.cu ≤ 0 → stepInsn F.P.p sys s = .cont { s with pc := s.pc + 1, cu := s.cu - 1, regs := s.regs.set! d.toNat (x.val E) }) →
      ∃ rs, τ.put d x = { τ with regs := rs } ∧ rs.size = τ.regs.size ∧
        ∀ (sys : SyscallHandler) (s : VmState), RegsRel E τ.regs s.regs → s.pc < F.P.p.numSlots → F.P.p.insns[s.pc]! = some i →
          ¬ s.cu ≤ 0 → ∃ ms, stepInsn F.P.p sys s = .cont { s with pc := s.pc + 1, cu := s.cu - 1, regs := ms } ∧ RegsRel E rs ms :=
    fun d x h => ⟨τ.regs.set! d.toNat (some x), rfl, by simp, fun sys s hr h1 h2 h3 =>
      ⟨_, h sys s hr h1 h2 h3, hr.set _ fun a ha => by cases ha; rfl⟩⟩
  unfold aluStep
  split
  · rename_i d hd
    exact Spec.pure ⟨_, rfl, by simp, fun sys s hr h1 h2 h3 => by
      obtain ⟨v, hv⟩ := blurs_step hd sys s h1 h2 h3
      exact ⟨_, hv, hr.set _ fun a ha => by cases ha⟩⟩
  split
  · rename_i op d imm _
    split
    · rename_i hm
      subst hm
      refine Spec.pure (fin d _ fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      rfl
    · refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx => Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [Bool.false_eq_true, if_false, Atom.val_k] at hx
      have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = a.val E := hr.get ha
      simp only [hg, hx]
      rfl
  · rename_i op d r _
    split
    · rename_i hm
      subst hm
      refine Spec.bind (reg_spec _ _) fun a ha => Spec.pure (fin d a fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      have hg : ({ s with cu := s.cu - 1 } : VmState).getReg r = a.val E := hr.get ha
      simp only [hg]
      rfl
    · refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (reg_spec _ _) fun b hb => Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx =>
        Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [Bool.false_eq_true, if_false] at hx
      have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = a.val E := hr.get ha
      have hg' : ({ s with cu := s.cu - 1 } : VmState).getReg r = b.val E := hr.get hb
      simp only [hg, hg', hx]
      rfl
  · rename_i op d imm _
    split
    · rename_i hm
      subst hm
      refine Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx => Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true, Atom.val_k] at hx
      have : evalAlu32 F.P.p.version .mov true (({ s with cu := s.cu - 1 } : VmState).getReg d) (sext32To64 imm) = some (x.val E) := hx
      simp only [this]
      rfl
    · refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx => Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true, Atom.val_k] at hx
      have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = a.val E := hr.get ha
      simp only [hg, hx]
      rfl
  · rename_i op d r _
    split
    · rename_i hm
      subst hm
      refine Spec.bind (reg_spec _ _) fun b hb => Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx => Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true] at hx
      have hg' : ({ s with cu := s.cu - 1 } : VmState).getReg r = b.val E := hr.get hb
      have : evalAlu32 F.P.p.version .mov false (({ s with cu := s.cu - 1 } : VmState).getReg d) (b.val E) = some (x.val E) := hx
      simp only [hg', this]
      rfl
    · refine Spec.bind (reg_spec _ _) fun a ha => Spec.bind (reg_spec _ _) fun b hb => Spec.bind (alu_spec hX.facts _ _ _ _ _ _) fun x hx =>
        Spec.pure (fin d x fun sys s hr h1 h2 h3 => ?_)
      rw [stepInsn, if_neg h3, if_neg (Nat.not_le.mpr h1), h2]
      simp only [if_true] at hx
      have hg : ({ s with cu := s.cu - 1 } : VmState).getReg d = a.val E := hr.get ha
      have hg' : ({ s with cu := s.cu - 1 } : VmState).getReg r = b.val E := hr.get hb
      simp only [hg, hg', hx]
      rfl
  · exact Spec.fail

/-! ## Loads and stores -/

theorem selByte_eq (v : UInt64) (i : Nat) (hi : i < 8) : Sym.selByte v i = byteOf v i := by
  apply byte_ext
  intro k hk
  unfold Sym.selByte
  rw [byteOf_bit _ hi, Sym.toUInt8_bit, Sym.bsel_bit _ _ _ hi]
  simp [hk]

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem rgn_ne_ext {F : FEnv} {r : Rgn} {o n : Nat} (h : o + n ≤ Rgn.size F r) (hn : 0 < n) : ∀ i, r ≠ .ext i := by
  rintro i rfl
  simp only [Rgn.size] at h
  omega

theorem Shaped.set {m : GuestMem} (h : Shaped F m) {r : Rgn} (hr : ∀ i, r ≠ .ext i) (hro : r ≠ .rodata) {d : ByteArray}
    (hd : d.size = (rgnData m r).size) : Shaped F (setRgn m r d) := by
  cases r with
  | stack => exact { h with stackN := hd.trans h.stackN }
  | heap => exact { h with heapN := hd.trans h.heapN }
  | input => exact { h with inputN := hd.trans h.inputN }
  | rodata => exact absurd rfl hro
  | ext i => exact absurd rfl (hr i)

theorem bytesOf_set {m : GuestMem} {r : Rgn} (hr : ∀ i, r ≠ .ext i) (hro : r ≠ .rodata) (d : ByteArray) (r' : Rgn) (j : Nat) :
    bytesOf (setRgn m r d) r' j = if r' = r then d.get! j else bytesOf m r' j := by
  cases r with
  | stack => cases r' <;> simp [bytesOf, setRgn, rgnData]
  | heap => cases r' <;> simp [bytesOf, setRgn, rgnData]
  | input => cases r' <;> simp [bytesOf, setRgn, rgnData]
  | rodata => exact absurd rfl hro
  | ext i => exact absurd rfl (hr i)

theorem Shaped.roBytes {m : GuestMem} (h : Shaped F m) (j : Nat) : bytesOf m .rodata j = F.P.ro.get! j := by
  simp only [bytesOf, rgnData, h.ro]

/-- The word the checker reads at a place is the word the machine reads there. -/
theorem read_word (hX : XOk E F.X δ) (h : Sim F E c0 τ s) {w : MemWidth} {wr : Bool} {r : Rgn} {o : Nat} {p : Place}
    (hp : PlaceAt F E w.bytes.toNat wr r o p) (hfit : o + w.bytes.toNat ≤ Rgn.size F r) {cs : List Cell}
    (hc : readCells F τ p 0 w.bytes.toNat = .ok cs) :
    Spec E (word F cs) fun x => x.val E = readInput (rgnData s.mem r) w o := by
  obtain ⟨Mc, m⟩ := h.mem
  obtain ⟨h1, h2⟩ := readCells_sound hX m h.shape.roBytes hp hfit _ 0 cs (by omega) hc
  refine (word_spec hX.wins (b := fun i => bytesOf s.mem r (o + i)) (by rw [h1]; exact (width_pos w).2) fun i hi => ?_).mono fun x hx => ?_
  · have := h2 i hi
    simp only [Nat.zero_add] at this
    exact ⟨by simpa using this.1, this.2⟩
  · rw [h1] at hx
    exact hx.eq (readInput_is _ _ _)

/-- Where the program stands. -/
structure At (F : FEnv) (s : VmState) (i : Insn) : Prop where
  lt : s.pc < F.P.p.numSlots
  insn : F.P.p.insns[s.pc]! = some i

theorem cfg_eq (hF : FOk F) : F.cx.cfg = F.P.p.cfg := by rw [hF.cx]; rfl

theorem offsetOf_below {v a l : UInt64} {n : Nat} (h : a.toNat < v.toNat) : Shape.offsetOf ⟨v, n⟩ a l = none := by
  unfold Shape.offsetOf
  dsimp only
  rw [if_neg]
  intro g
  have := UInt64.le_iff_toNat_le.mp g
  omega

/-- An address below the stack and in the read-only data is found there. -/
theorem region_ro (hF : FOk F) (w : MemWidth) {a : UInt64} (h1 : roBase F.P ≤ a) (h2 : (a - roBase F.P).toNat + w.bytes.toNat ≤ F.P.ro.size)
    (h3 : a.toNat < 0x200000000) : Sym.loadRegion F.cx a w.bytes = some (.rodata, (a - roBase F.P).toNat) := by
  have s1 : ∀ n, Shape.offsetOf ⟨0x200000000, n⟩ a w.bytes = none := fun n => offsetOf_below h3
  have s2 : ∀ n, Shape.offsetOf ⟨0x400000000, n⟩ a w.bytes = none := fun n => offsetOf_below (by change _ < 17179869184; omega)
  have s3 : ∀ n, Shape.offsetOf ⟨0x300000000, n⟩ a w.bytes = none := fun n => offsetOf_below (by change _ < 12884901888; omega)
  have nle : ¬ a ≥ 0x200000000 := fun g => by have := UInt64.le_iff_toNat_le.mp g; change 8589934592 ≤ _ at this; omega
  have s4 : Shape.offsetOf ⟨roBase F.P, F.P.ro.size⟩ a w.bytes = some (a - roBase F.P).toNat := by
    unfold Shape.offsetOf
    dsimp only
    rw [if_pos h1, if_pos h2]
  have g1 : ∀ n fs, Shape.offsetOfGapped ⟨0x200000000, n⟩ fs a w.bytes = none := fun n fs => by
    unfold Shape.offsetOfGapped
    split
    · exact s1 n
    · first | rfl | exact if_neg nle
  have g2 : ∀ n c, Shape.sliceOffset ⟨0x200000000, n⟩ c a w.bytes = none := fun n c => by
    unfold Shape.sliceOffset
    split
    · first | rfl | exact if_neg nle
    · exact s1 n
  have g3 : ∀ n c, Shape.isStackGapFault ⟨0x200000000, n⟩ c a w.bytes = false := fun n c => by
    unfold Shape.isStackGapFault
    split
    · rfl
    · first | rfl | exact if_neg nle
  rw [hF.cx]
  unfold Sym.loadRegion Sym.readRegion
  simp only [ctxOf]
  change (if _ then (match Shape.sliceOffset ⟨0x200000000, F.f.stack⟩ _ a w.bytes with | some o => _ | none => _) else _) = _
  have s4' := s4
  unfold roBase at s4'
  simp only [g1, g2, g3, s2, s3, s4', Bool.false_eq_true, if_false, ite_self]
  rfl

theorem ldx_spec (hX : XOk E F.X δ) (hF : FOk F) (hPs : F.X.Ps[F.pi]? = some F.P) (hE : E.Ps = F.X.Ps) (h : Sim F E c0 τ s)
    {w : MemWidth} {d r : Reg} {off : Int16} (hi : At F s (.ldx w d r off)) :
    Spec E (ldx F τ w d r off) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
  have finish : ∀ (x : Atom) (rs : Array (Option Atom)) (v : UInt64), τ.regs.getD r.toNat none = some x →
      s.mem.loadWithCfg F.P.p.cfg w (x.val E + offU off) = some v →
      RegsRel E rs (s.regs.set! d.toNat v) →
      (charge E { τ with pc := τ.pc + 1, used := τ.used + 1, regs := rs } : Int) ≤ c0 →
      Goes F E sys c0 τ { τ with pc := τ.pc + 1, used := τ.used + 1, regs := rs } s := fun x rs v hx hv hr hc => by
    have hch : charge E { τ with pc := τ.pc + 1, used := τ.used + 1, regs := rs } = charge E τ + 1 := by simp only [charge]; omega
    have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
    have hg : ({ s with cu := s.cu - 1 } : VmState).getReg r = x.val E := h.rr.get hx
    refine Goes.one (s' := { s with pc := τ.pc + 1, cu := s.cu - 1, regs := s.regs.set! d.toNat v }) ?_ (h.regsOnly hc' hr _) (by omega)
    rw [stepInsn, if_neg (h.tick hc').1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
    simp only [hg]
    change (match s.mem.loadWithCfg F.P.p.cfg w (x.val E + offU off) with | none => _ | some v => _) = _
    rw [hv]
    simp only [← h.pc]
    rfl
  unfold ldx
  refine Spec.bind (reg_spec _ _) fun x hx => Spec.bind (P := fun o => ∀ a, o = some a →
      a.val E = x.val E + offU off ∧ (roBase F.P) ≤ a.val E ∧ (a.val E - roBase F.P).toNat + w.bytes.toNat ≤ F.P.ro.size ∧
        (a.val E).toNat < 0x200000000) ?_ fun o ho => ?_
  · -- the table
    unfold tableAt
    refine Spec.bind Spec.table fun t ok => ?_
    split
    · exact Spec.pure fun a ha => by cases ha
    · refine Spec.bind (bin_spec _ _ _) fun a ha => Spec.bind (bin_spec _ _ _) fun lo hlo => Spec.bind (bin_spec _ _ _) fun hi' hhi =>
        Spec.bind Spec.table fun t ok => ?_
      split
      · rename_i hc
        obtain ⟨h1, h2, h3, h4⟩ := hc
        refine Spec.pure fun a' ha' => ?_
        cases ha'
        have hb : F.cx.rodata.vaddr = roBase F.P := by rw [hF.cx]; rfl
        rw [hb] at hlo hhi h4
        have g1 := Facts.decide_sound hX.facts ok h1
        have g2 := Facts.decide_sound hX.facts ok h2
        rw [hlo] at g1
        rw [hhi] at g2
        simp only [BinOp.eval, Atom.val_k, bit_ne] at g1 g2
        replace g1 := of_decide_eq_true g1
        replace g2 := of_decide_eq_true g2
        have g3 := UInt64.le_iff_toNat_le.mp g1
        have g4 := UInt64.le_iff_toNat_le.mp g2
        have hw := width_pos w
        rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := F.P.ro.size - w.bytes.toNat) (by omega),
          Nat.mod_eq_of_lt (by omega)] at g4
        refine ⟨ha, g1, ?_, by omega⟩
        rw [UInt64.toNat_sub_of_le _ _ g1]
        omega
      · exact Spec.pure fun a ha => by cases ha
  · split
    · rename_i a
      obtain ⟨h1, h2, h3, h4⟩ := ho a rfl
      refine Spec.bind (node_spec _) fun y hy => Spec.pure ?_
      refine finish x _ (y.val E) hx ?_ (h.rr.set _ fun q hq => by cases hq; rfl)
      obtain ⟨hld, -⟩ := Sym.load_dispatch hG (region_ro hF w h2 h3 h4)
      rw [cfg_eq hF, h1] at hld
      rw [hld, hy, show rgnData s.mem .rodata = F.P.ro from h.shape.ro]
      show _ = some (match E.Ps[F.pi]? with | some P => readInput P.ro w (a.val E - roBase P).toNat | none => 0)
      rw [hE, hPs, h1]
    · refine Spec.bind (place_spec hX hF τ x _ (width_pos w).1 false (inputRegion_load hF w)) fun q hq => ?_
      obtain ⟨p, y, ka⟩ := q
      obtain ⟨hy, ⟨r', o', hreg, hp⟩, -, -⟩ := hq
      dsimp only at hy hp ⊢
      obtain ⟨hld, hfit⟩ := Sym.load_dispatch hG hreg
      rw [cfg_eq hF] at hld
      rw [shape_size hF] at hfit
      have hpin : RegsRel E (τ.regs.set! r.toNat (some y)) s.regs := by
        have := h.rr.set r.toNat (x := some y) (v := s.regs[r.toNat]!) fun q hq => by cases hq; rw [h.rr.get hx, hy]
        refine ⟨this.1, h.nregs, fun i hi => ?_⟩
        have g := this.2.2 i hi
        rw [set!_get! _ _ _ _ (by rw [h.nregs]; exact hi)] at g
        split at g
        · rename_i e; subst e; exact g
        · exact g
      refine Spec.bind (Spec.except (P := fun cs => readCells F τ p 0 w.bytes.toNat = .ok cs) fun cs hcs => hcs) fun cs hcs => ?_
      split
      · exact Spec.pure (finish x _ _ hx hld (hpin.set _ fun q hq => by cases hq))
      · refine Spec.bind (read_word hX h hp hfit hcs) fun z hz => Spec.pure ?_
        exact finish x _ _ hx (by rw [hld, ← hz]) (hpin.set _ fun q hq => by cases hq; rfl)

/-- Writing at a place: the machine's memory with `w` bytes of `v` there is what the cells say. -/
theorem write_mem (hX : XOk E F.X δ) (hF : FOk F) {n : Nat} {r : Rgn} {o : Nat} {p : Place} {B : Rgn → Nat → UInt8} {Mc : Mem}
    (hp : PlaceAt F E n true r o p) {b : Nat → UInt8} {cs : List Cell} (hn : cs.length = n)
    (hg : ∀ i, (hi : i < cs.length) → cs[i].Good E F.X.wins (b i)) (m : MemRel F E τ B Mc)
    (hc : writeCells F p 0 cs τ = .ok τ') {B' : Rgn → Nat → UInt8}
    (hB : ∀ r' j, B' r' j = if r' = r ∧ o ≤ j ∧ j < o + n then b (j - o) else B r' j) :
    (∃ Mc', MemRel F E τ' B' Mc') ∧ SameRest τ τ' := by
  obtain ⟨B1, Mc', m1, s1, e1⟩ := writeCells_sound hX hF.frame hp (b := b) cs 0 τ B Mc m (by omega) (by simpa using hg) hc
  have : B1 = B' := by
    funext r' j
    rw [e1, hB]
    simp only [Nat.add_zero, hn]
  exact ⟨⟨Mc', this ▸ m1⟩, s1⟩

theorem store_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s)
    {w : MemWidth} {d : Reg} {off : Int16} {v : Option Atom} {u : UInt64} (hu : RegIs E v u)
    (hs : ∀ (x : Atom), τ.regs.getD d.toNat none = some x → ∀ m', s.mem.storeWithCfg F.P.p.cfg w (x.val E + offU off) (u) = some m' →
      ¬ s.cu ≤ 0 → stepInsn F.P.p sys s = .cont { s with cu := s.cu - 1, mem := m', pc := s.pc + 1 }) :
    Spec E (store F τ w d off v) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
  unfold store
  refine Spec.bind (reg_spec _ _) fun x hx => Spec.bind (place_spec hX hF τ x _ (width_pos w).1 true (inputRegion_store hF w)) fun q hq =>
    Spec.bind Spec.table fun t ok => Spec.except fun τ' hτ => ?_
  obtain ⟨p, y, ka⟩ := q
  obtain ⟨hy, ⟨r', o', hreg, hp⟩, -, -⟩ := hq
  dsimp only at hy hp hτ
  obtain ⟨hro, hst, hfit⟩ := Sym.store_dispatch hG (v := u) hreg
  rw [cfg_eq hF] at hst
  rw [shape_size hF] at hfit
  have hne := rgn_ne_ext hfit (width_pos w).1
  have hsz : (rgnData s.mem r').size = Rgn.size F r' := by
    cases r' with
    | stack => exact h.shape.stackN
    | heap => exact h.shape.heapN
    | input => exact h.shape.inputN
    | rodata => exact absurd rfl hro
    | ext i => exact absurd rfl (hne i)
  obtain ⟨Mc, m⟩ := h.mem
  have m0 : MemRel F E (XSt.put { τ with pc := τ.pc + 1, used := τ.used + 1 } d y) (bytesOf s.mem) Mc :=
    ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
  obtain ⟨m1, sr⟩ := write_mem hX hF (n := w.bytes.toNat) hp (b := byteOf (u)) (by simp) (fun i hi => by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      cases v with
      | none => exact ⟨trivial, trivial⟩
      | some v => rw [hu v rfl]; exact storeCell_spec hX.wins ok v (by have := (width_pos w).2; omega)) m0 hτ
    (B' := bytesOf (setRgn s.mem r' (writeBytesLE (rgnData s.mem r') o' w (u)))) (fun r'' j => by
      rw [bytesOf_set hne hro]
      by_cases e : r'' = r'
      · subst e
        simp only [if_true, true_and]
        rw [Sym.writeBytesLE_get! _ _ _ _ _ (by rw [hsz]; exact hfit)]
        split
        · exact selByte_eq _ _ (by have := (width_pos w).2; omega)
        · rfl
      · simp [e])
  intro hc
  have hch : charge E τ' = charge E τ + 1 := by
    simp only [charge, sr.used, sr.hops, sr.calls, XSt.put]; omega
  have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
  have ht := h.tick hc'
  refine Goes.one (hs x hx _ hst ht.1) ?_ (by omega)
  have hregs : RegsRel E τ'.regs s.regs := by
    rw [sr.regs]
    simp only [XSt.put]
    have := h.rr.set d.toNat (x := some y) (v := s.regs[d.toNat]!) fun q hq => by cases hq; rw [h.rr.get hx, hy]
    refine ⟨this.1, h.nregs, fun i hi => ?_⟩
    have g := this.2.2 i hi
    rw [set!_get! _ _ _ _ (by rw [h.nregs]; exact hi)] at g
    split at g
    · rename_i e; subst e; exact g
    · exact g
  exact {
    pc := by rw [sr.pc]; simp only [XSt.put, h.pc]
    nregs := h.nregs
    nsym := hregs.1
    regs := hregs.2.2
    nframes := by rw [sr.frames]; exact h.nframes
    frames := by rw [sr.frames]; exact h.frames
    cu := by have := h.cu; show (s.cu - 1).toInt = _; omega
    shape := h.shape.set hne hro (by simp [writeBytesLE_size])
    mem := m1
    ret := fun cs hc => by rw [sr.ret.1] at hc; rw [sr.ret.2]; exact h.ret cs hc }

/-! ## Branches -/

/-- What a branch on `c` does. `off` of a hop is the number of instructions it skips. -/
structure BranchAt (F : FEnv) (sys : SyscallHandler) (s : VmState) (c : Bool) (off : Int16) : Prop where
  step : ¬ s.cu ≤ 0 → stepInsn F.P.p sys s = .cont { s with cu := s.cu - 1, pc := if c then jumpTargetPc s.pc off else s.pc + 1 }

theorem hopInsns_spec {p : VerifiedProgram} : ∀ (n pc : Nat) (l : List Insn), hopInsns p pc n = some l →
    l.length = n ∧ ∀ k, (hk : k < l.length) → p.insns[pc + k]! = some l[k] := by
  intro n
  induction n with
  | zero => intro pc l h; cases h; exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | succ n ih =>
    intro pc l h
    simp only [hopInsns] at h
    split at h
    · rename_i i l' h1 h2
      split at h
      · cases h
        obtain ⟨g1, g2⟩ := ih _ _ h2
        refine ⟨by simp [g1], fun k hk => ?_⟩
        cases k with
        | zero => simpa using h1
        | succ k =>
          have := g2 k (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · cases h
    · cases h

theorem hopOf_spec {p : VerifiedProgram} {pc : Nat} {off : Int16} {i : Insn} {l : List Insn} (h : hopOf p pc off = i :: l) :
    jumpTargetPc pc off = pc + 1 + (i :: l).length ∧ pc + (i :: l).length < p.numSlots ∧
      ∀ k, (hk : k < (i :: l).length) → p.insns[pc + 1 + k]! = some (i :: l)[k] := by
  unfold hopOf at h
  dsimp only at h
  split at h
  · rename_i hc
    cases hh : hopInsns p (pc + 1) off.toInt.toNat with
    | none => rw [hh] at h; cases h
    | some L =>
      rw [hh] at h
      obtain rfl : L = i :: l := h
      obtain ⟨g1, g2⟩ := hopInsns_spec _ _ _ hh
      refine ⟨?_, by rw [g1]; exact hc.2.2, g2⟩
      unfold jumpTargetPc
      rw [g1]
      omega
  · cases h

/-- The skipped instructions, executed. -/
theorem hop_run (hX : XOk E F.X δ) : ∀ (l : List Insn) (τ : XSt), Spec E (l.foldlM (fun τ i => aluStep F i τ) τ) fun u =>
    ∃ rs, u = { τ with regs := rs } ∧ rs.size = τ.regs.size ∧ ∀ (s : VmState), RegsRel E τ.regs s.regs →
      (∀ k, (hk : k < l.length) → s.pc + k < F.P.p.numSlots ∧ F.P.p.insns[s.pc + k]! = some l[k]) → (l.length : Int) ≤ s.cu.toInt →
      ∃ ms cu, (∀ fuel, runFuel F.P.p sys (l.length + fuel) s = runFuel F.P.p sys fuel { s with pc := s.pc + l.length, cu := cu, regs := ms }) ∧
        RegsRel E rs ms ∧ cu.toInt = s.cu.toInt - l.length := by
  intro l
  induction l with
  | nil =>
    intro τ
    refine Spec.pure ⟨τ.regs, rfl, rfl, fun s hr _ _ => ⟨s.regs, s.cu, fun fuel => by simp, hr, by simp⟩⟩
  | cons i l ih =>
    intro τ
    rw [List.foldlM_cons]
    refine Spec.bind (aluStep_spec hX i τ) fun τ1 h1 => (ih τ1).mono fun u h2 => ?_
    obtain ⟨rs1, rfl, z1, g1⟩ := h1
    obtain ⟨rs, rfl, z2, g2⟩ := h2
    refine ⟨rs, rfl, z2.trans z1, fun s hr hf hcu => ?_⟩
    have hpos : ¬ s.cu ≤ 0 := by
      rw [Int64.le_iff_toInt_le]
      change ¬ s.cu.toInt ≤ 0
      simp only [List.length_cons] at hcu
      omega
    obtain ⟨f1, f2⟩ := hf 0 (by simp)
    obtain ⟨ms1, e1, r1⟩ := g1 sys s hr f1 (by simpa using f2) hpos
    have hp := Sym.cu_pred hpos
    obtain ⟨ms, cu, e2, r2, c2⟩ := g2 { s with pc := s.pc + 1, cu := s.cu - 1, regs := ms1 } r1 (fun k hk => by
        have := hf (k + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) (by
        simp only [List.length_cons] at hcu
        show _ ≤ (s.cu - 1).toInt
        omega)
    refine ⟨ms, cu, fun fuel => ?_, r2, ?_⟩
    · rw [List.length_cons, show l.length + 1 + fuel = (l.length + fuel) + 1 by omega, runFuel, e1]
      show runFuel _ _ (l.length + fuel) _ = _
      rw [e2]
      simp only [show s.pc + 1 + l.length = s.pc + (l.length + 1) by omega]
    · rw [c2]
      show (s.cu - 1).toInt - _ = _
      simp only [List.length_cons]
      omega

theorem regIs_ex (E : World) (x : Option Atom) : ∃ v, RegIs E x v := by
  cases x with
  | none => exact ⟨0, fun a ha => by cases ha⟩
  | some a => exact ⟨a.val E, fun b hb => by cases hb; rfl⟩

theorem choose_spec {n : Atom} {c : Bool} (hn : n.val E = bit c) : ∀ (ts fs : List (Option Atom)),
    Spec E (choose n ts fs) fun out => out.length = min ts.length fs.length ∧ ∀ (i : Nat) (vt vf : UInt64),
      RegIs E (ts.getD i none) vt → RegIs E (fs.getD i none) vf → RegIs E (out.getD i none) (if c then vt else vf) := by
  intro ts
  induction ts with
  | nil =>
    intro fs
    exact Spec.pure ⟨by simp, fun i vt vf _ _ a ha => by simp at ha⟩
  | cons ot ts ih =>
    intro fs
    cases fs with
    | nil => exact Spec.pure ⟨by simp, fun i vt vf _ _ a ha => by simp at ha⟩
    | cons of fs =>
      have one : Spec E (chooseOne n ot of) fun r => ∀ vt vf, RegIs E ot vt → RegIs E of vf → RegIs E r (if c then vt else vf) := by
        unfold chooseOne
        split
        · rename_i e
          subst e
          exact Spec.pure fun vt vf h1 h2 => by cases c <;> assumption
        · split
          · rename_i a b _
            refine Spec.bind (bin_spec _ _ _) fun d hd => Spec.bind (bin_spec _ _ _) fun m hm => Spec.map ((bin_spec _ _ _).mono fun r hr vt vf h1 h2 q hq => ?_)
            cases hq
            rw [hr, hm, hd, hn, h1 a rfl, h2 b rfl]
            simp only [BinOp.eval]
            cases c
            · simp [bit]
            · simp only [bit, if_true]
              grind
          · exact Spec.pure fun vt vf _ _ a ha => by cases ha
      unfold choose
      refine Spec.bind one fun r hr => Spec.bind (ih fs) fun out ho => Spec.pure ⟨by simp only [List.length_cons, ho.1]; omega, fun i vt vf h1 h2 => ?_⟩
      cases i with
      | zero => exact hr vt vf h1 h2
      | succ i => exact ho.2 i vt vf h1 h2

theorem branch_spec (hX : XOk E F.X δ) (h : Sim F E c0 τ s) {w32 : Bool} {c : JmpCond} {a b : Atom} {off : Int16}
    (hb : BranchAt F sys s (if w32 then evalJcc32 c (a.val E) (b.val E) else evalJcc64 c (a.val E) (b.val E)) off) :
    Spec E (branch F τ w32 c a b off) fun n => ∃ τ', n = .go τ' ∧ ((charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s) := by
  generalize hv : (if w32 then evalJcc32 c (a.val E) (b.val E) else evalJcc64 c (a.val E) (b.val E)) = v at hb
  have go : ∀ taken, taken = v → ∃ τ', Next.go { τ with used := τ.used + 1, pc := if taken then jumpTargetPc τ.pc off else τ.pc + 1 } = .go τ' ∧
      ((charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s) := fun taken ht => by
    subst ht
    refine ⟨_, rfl, fun hc => ?_⟩
    have hch : charge E { τ with used := τ.used + 1, pc := if taken then jumpTargetPc τ.pc off else τ.pc + 1 } = charge E τ + 1 := by
      simp only [charge]; omega
    have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
    refine Goes.one (hb.step (h.tick hc').1) ?_ (by omega)
    rw [h.pc]
    exact h.regsOnly hc' h.rr _
  unfold branch
  split
  · exact Spec.pure (go _ hv)
  · refine Spec.bind (cond_spec _ _ _ _) fun n hn => ?_
    rw [hv] at hn
    split
    · refine Spec.bind Spec.table fun t ok => ?_
      split
      · rename_i taken hd
        refine Spec.pure (go taken ?_)
        have := Facts.decide_sound hX.facts ok hd
        rw [hn, bit_ne] at this
        exact this.symm
      · exact Spec.fail
    · rename_i i l' hl
      dsimp only
      generalize hL : i :: l' = L at *
      obtain ⟨hj, hlt, hins⟩ : jumpTargetPc τ.pc off = τ.pc + 1 + L.length ∧ τ.pc + L.length < F.P.p.numSlots ∧
          ∀ k, (hk : k < L.length) → F.P.p.insns[τ.pc + 1 + k]! = some L[k] := by
        subst hL; exact hopOf_spec hl
      refine Spec.bind (hop_run (sys := sys) hX L τ) fun u hu => Spec.bind (choose_spec hn _ _) fun rs hrs => Spec.pure ⟨_, rfl, fun hc => ?_⟩
      obtain ⟨ru, rfl, hru, hrun⟩ := hu
      rw [h.nsym] at hru
      obtain ⟨hlen, hrs⟩ := hrs
      have hch : charge E { τ with used := τ.used + 1, pc := τ.pc + 1 + L.length, regs := rs.toArray, hops := (n, L.length) :: τ.hops } =
          charge E τ + 1 + (if v then 0 else L.length) := by
        simp only [charge, List.map_cons, List.sum_cons, hn]
        cases v <;> simp [bit] <;> omega
      have getL : ∀ (a : Array (Option Atom)) (i : Nat), a.toList.getD i none = a.getD i none := fun a i => by
        simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
      have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
      have ht := h.tick hc'
      have hcu := h.cu
      have hs := hb.step ht.1
      -- what the machine's registers are where the two ways meet
      have sim : ∀ (ms : Array UInt64) (cu : Int64), ms.size = 11 → ru.size = 11 → (∀ i, i < 11 → RegIs E (rs.getD i none) ms[i]!) →
          cu.toInt = s.cu.toInt - 1 - (if v then 0 else L.length : Nat) →
          Sim F E c0 { τ with used := τ.used + 1, pc := τ.pc + 1 + L.length, regs := rs.toArray, hops := (n, L.length) :: τ.hops }
            { s with pc := τ.pc + 1 + L.length, cu := cu, regs := ms } := fun ms cu h1 h2 h3 h4 => {
        pc := rfl
        nregs := h1
        nsym := by simp [hlen, h.nsym, h2]
        regs := fun i hi => by simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using h3 i hi
        nframes := h.nframes
        frames := h.frames
        cu := by rw [hch]; show cu.toInt = _; omega
        shape := h.shape
        mem := by obtain ⟨Mc, m⟩ := h.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
        ret := h.ret }
      have hstart : ∀ k, (hk : k < L.length) → s.pc + 1 + k < F.P.p.numSlots ∧ F.P.p.insns[s.pc + 1 + k]! = some L[k] := fun k hk =>
        ⟨by rw [h.pc]; omega, by rw [h.pc]; exact hins k hk⟩
      cases v with
      | true =>
        simp only [if_true] at hs hch sim
        refine Goes.one hs ?_ (by omega)
        rw [h.pc, hj]
        refine sim s.regs _ h.nregs hru (fun i hi => ?_) (by rw [ht.2]; simp)
        obtain ⟨vf, hvf⟩ := regIs_ex E (ru.getD i none)
        have := hrs i s.regs[i]! vf (by rw [getL]; exact h.regs i hi) (by rw [getL]; exact hvf)
        simpa using this
      | false =>
        simp only [Bool.false_eq_true, if_false] at hs hch sim
        have hroom : (L.length : Int) ≤ (s.cu - 1).toInt := by rw [ht.2]; omega
        obtain ⟨ms, cu, e1, e2, e3⟩ := hrun { s with pc := s.pc + 1, cu := s.cu - 1 } h.rr hstart hroom
        refine ⟨{ s with pc := τ.pc + 1 + L.length, cu := cu, regs := ms }, L.length + 1, fun fuel => ?_, sim ms cu e2.2.1 e2.1 (fun i hi => ?_)
          (by rw [e3]; show (s.cu - 1).toInt - _ = _; rw [ht.2]), by omega⟩
        · rw [show L.length + 1 + fuel = (L.length + fuel) + 1 by omega, runFuel, hs]
          show runFuel _ _ (L.length + fuel) _ = _
          rw [e1]
          simp only [h.pc]
        · have := hrs i s.regs[i]! ms[i]! (by rw [getL]; exact h.regs i hi) (by rw [getL]; exact e2.2.2 i hi)
          simpa using this

/-! ## Calls and returns -/

theorem enter_sim (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {r10 : Atom} {v : UInt64} (hr : r10.val E = v) (tgt : Nat) :
    Sim F E c0 (enter τ r10 tgt) { s with
      cu := s.cu - 1, regs := s.regs.set! 10 v, pc := tgt
      frames := s.frames.push ⟨s.regs[6]!, s.regs[7]!, s.regs[8]!, s.regs[9]!, s.regs[10]!, s.pc + 1⟩ } := by
  have hregs := h.rr.set 10 (x := some r10) (v := v) fun a ha => by cases ha; exact hr.symm
  exact {
    pc := rfl
    nregs := hregs.2.1
    nsym := hregs.1
    regs := hregs.2.2
    nframes := by simp [enter, h.nframes]
    frames := fun i hi => by
      simp only [enter, Array.size_push] at hi ⊢
      rw [Sym.push_get!, Sym.push_get!, h.nframes]
      by_cases e : i < τ.frames.size
      · rw [if_pos e, if_pos e]; exact h.frames i e
      · rw [if_neg e, if_neg e, if_pos (by omega), if_pos (by omega)]
        exact ⟨h.regs 6 (by omega), h.regs 7 (by omega), h.regs 8 (by omega), h.regs 9 (by omega), h.regs 10 (by omega), by rw [h.pc]⟩
    cu := by
      have h1 := (h.tick hc).2
      have h2 := h.cu
      show (s.cu - 1).toInt = _
      simp only [charge, enter, XSt.put] at h2 ⊢
      omega
    shape := h.shape
    mem := by obtain ⟨Mc, m⟩ := h.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    ret := h.ret }

theorem ret_sim (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {rs : Array (Option Atom)} {ms : Array UInt64}
    (hr : RegsRel E rs ms) {pc pc' : Nat} (hpc : pc' = pc) :
    Sim F E c0 { τ with used := τ.used + 1, regs := rs, frames := τ.frames.pop, pc := pc }
      { s with cu := s.cu - 1, frames := s.frames.pop, pc := pc', regs := ms } where
  pc := hpc
  nregs := hr.2.1
  nsym := hr.1
  regs := hr.2.2
  nframes := by simp [h.nframes]
  frames := fun i hi => by
    simp only [Array.size_pop] at hi ⊢
    rw [Sym.pop_get! _ _ hi, Sym.pop_get! _ _ (by rw [h.nframes]; exact hi)]
    exact h.frames i (by omega)
  cu := by
    have h1 := (h.tick hc).2
    have h2 := h.cu
    show (s.cu - 1).toInt = _
    simp only [charge] at h2 ⊢
    omega
  shape := h.shape
  mem := by obtain ⟨Mc, m⟩ := h.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
  ret := h.ret

theorem exit_step (hi : At F s .exit) (hf : 0 < s.frames.size) (hpos : ¬ s.cu ≤ 0) (g : CallFrame) (hg : s.frames.back! = g) :
    stepInsn F.P.p sys s = .cont { s with
      cu := s.cu - 1, frames := s.frames.pop, pc := g.returnPc
      regs := retRegs s.regs g.savedR6 g.savedR7 g.savedR8 g.savedR9 g.savedR10 } := by
  rw [stepInsn, if_neg hpos, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
  have hn : s.frames.size > 0 := hf
  have e6 : (6 : UInt8).toNat = 6 := rfl
  have e7 : (7 : UInt8).toNat = 7 := rfl
  have e8 : (8 : UInt8).toNat = 8 := rfl
  have e9 : (9 : UInt8).toNat = 9 := rfl
  have e10 : (10 : UInt8).toNat = 10 := rfl
  simp only [hn, if_true, hg, VmState.setReg, e6, e7, e8, e9, e10, retRegs]

theorem exit_go (h : Sim F E c0 τ s) (hi : At F s .exit) (hf : 0 < τ.frames.size) (f : FrameA) (hfe : τ.frames.back! = f)
    (hc : (charge E { τ with used := τ.used + 1, regs := retRegs τ.regs f.r6 f.r7 f.r8 f.r9 f.r10, frames := τ.frames.pop, pc := f.ret } : Int) ≤ c0) :
    Goes F E sys c0 τ { τ with used := τ.used + 1, regs := retRegs τ.regs f.r6 f.r7 f.r8 f.r9 f.r10, frames := τ.frames.pop, pc := f.ret } s := by
  have hch : charge E { τ with used := τ.used + 1, regs := retRegs τ.regs f.r6 f.r7 f.r8 f.r9 f.r10, frames := τ.frames.pop, pc := f.ret } =
      charge E τ + 1 := by simp only [charge]; omega
  have hc' : (charge E τ : Int) + 1 ≤ c0 := by omega
  have hfr := h.frames (τ.frames.size - 1) (by omega)
  have b1 : τ.frames.back! = τ.frames[τ.frames.size - 1]! := by simp [Array.back!]
  have b2 : s.frames.back! = s.frames[τ.frames.size - 1]! := by simp [Array.back!, h.nframes]
  rw [← b1, ← b2, hfe] at hfr
  generalize hg : s.frames.back! = g at hfr
  exact Goes.one (exit_step hi (by rw [h.nframes]; exact hf) (h.tick hc').1 g hg)
    (ret_sim h hc' ((((h.rr.set 6 hfr.r6).set 7 hfr.r7).set 8 hfr.r8).set 9 hfr.r9 |>.set 10 hfr.r10) hfr.ret) (by omega)

theorem exit_done (h : Sim F E c0 τ s) (hi : At F s .exit) (hf : ¬ 0 < τ.frames.size) (hc : (charge E τ : Int) + 1 ≤ c0) :
    stepInsn F.P.p sys s = .halt .ok { s with cu := s.cu - 1 } ∧
      Sim F E c0 { τ with used := τ.used + 1 } { s with cu := s.cu - 1 } := by
  refine ⟨?_, ?_⟩
  · rw [stepInsn, if_neg (h.tick hc).1, if_neg (Nat.not_le.mpr hi.lt), hi.insn]
    simp only
    rw [if_neg (by rw [h.nframes]; exact hf)]
  · exact { h with
      cu := by
        have h1 := (h.tick hc).2
        have h2 := h.cu
        show (s.cu - 1).toInt = _
        simp only [charge] at h2 ⊢
        omega
      mem := by obtain ⟨Mc, m⟩ := h.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
      ret := h.ret }

theorem pin_spec (hX : XOk E F.X δ) (h : Sim F E c0 τ s) (r : Reg) :
    Spec E (pin F τ r) fun q => s.getReg r = q.1 ∧ Sim F E c0 q.2 s ∧ charge E q.2 = charge E τ ∧ q.2.frames = τ.frames ∧ q.2.pc = τ.pc := by
  unfold pin
  refine Spec.bind (reg_spec _ _) fun x hx => Spec.bind Spec.table fun t ok => ?_
  split
  · rename_i v hv
    have hg : s.getReg r = x.val E := h.rr.get hx
    have hv' := Facts.value_sound hX.facts ok hv
    refine Spec.pure ⟨hg.trans hv', ?_, rfl, rfl, rfl⟩
    have := h.rr.set r.toNat (x := some (.k v)) (v := s.regs[r.toNat]!) fun q hq => by cases hq; exact hg.trans hv'
    exact { h with
      nsym := this.1
      regs := fun i hi => by
        have g := this.2.2 i hi
        rw [set!_get! _ _ _ _ (by rw [h.nregs]; exact hi)] at g
        split at g
        · rename_i e; subst e; exact g
        · exact g
      mem := by obtain ⟨Mc, m⟩ := h.mem; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
      ret := h.ret }
  · exact Spec.fail

end

end Trjitt.Decompile.FissionCert
