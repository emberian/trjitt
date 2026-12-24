-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindUndoText
import Trjitt.Decompile.KindCodeWalk

/-!
# Taking back what a graph's code did

`undo_sound`: from a memory whose journal is good (`Undoable`), `undoProg` ends well, and every region but the stack and the heap has the bytes it
had when the code started.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

theorem undo_code : undoProg.numSlots = 11 ∧ undoProg.cfg.enableStackFrameGaps = false ∧ undoProg.version = .v0 ∧ undoProg.entryPc = 0 ∧
    undoProg.insns[0]! = some (.jcc64Reg .eq 1 2 8) ∧ undoProg.insns[1]! = some (.alu64Imm .add 1 (-16)) ∧ undoProg.insns[2]! = some (.ldx .b8 3 1 0) ∧
    undoProg.insns[3]! = some (.jcc64Imm .eq 3 (-4) 0) ∧ undoProg.insns[4]! = some (.ldx .b8 4 1 8) ∧ undoProg.insns[5]! = some (.ldx .b8 5 3 0) ∧
    undoProg.insns[6]! = some (.jcc64Reg .eq 4 5 (-7)) ∧ undoProg.insns[7]! = some (.stx .b8 3 4 0) ∧ undoProg.insns[8]! = some (.ja (-9)) ∧
    undoProg.insns[9]! = some (.alu64Imm .mov 0 1) ∧ undoProg.insns[10]! = some .exit := by decide +kernel

section
variable {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem}

/-- The pairs below `k` that are still to be put back. -/
structure Rest (L : Lims) (Y : Lay) (m₀ : GuestMem) (k : Nat) (es : List (UInt64 × UInt64)) (m : GuestMem) : Prop where
  le : es.length ≤ k
  room : k ≤ Y.pairs
  held : ∀ j e, es[j]? = some e → m.load .b8 (Y.at (2 * j)) = some e.1 ∧ m.load .b8 (Y.at (2 * j + 1)) = some e.2
  free : ∀ j, es.length ≤ j → j < k → m.load .b8 (Y.at (2 * j)) = some 0
  away : ∀ e ∈ es, e.1 ≠ 0 → e.1.toNat + 8 ≤ Y.jnl.toNat ∨ Y.jEnd ≤ e.1.toNat
  takes : Takes L m₀ (es.filter (·.1 != 0)) m
  world : World L m

/-- After `n` steps from `u₀`, for a unit each: at `pc`, with the registers `R` and the memory `m`. -/
def Go (sys : SyscallHandler) (u₀ : VmState) (n pc : Nat) (R : Nat → UInt64) (m : GuestMem) : Prop :=
  ∃ u, Steps undoProg sys n u₀ u ∧ u.cu.toInt = u₀.cu.toInt - n ∧ u.pc = pc ∧ u.regs.size = 11 ∧ u.frames = #[] ∧ u.mem = m ∧ ∀ r, r < 11 → u.regs[r]! = R r

def put (R : Nat → UInt64) (d : Nat) (v : UInt64) : Nat → UInt64 := fun r => if r = d then v else R r

section
variable {u₀ : VmState} {n pc : Nat} {R : Nat → UInt64} {m : GuestMem}

theorem Go.step (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) {pc' : Nat} {R' : Nat → UInt64} {m' : GuestMem}
    (hs : ∀ u : VmState, 0 < u.cu → u.pc = pc → u.regs.size = 11 → u.frames = #[] → u.mem = m → (∀ r, r < 11 → u.regs[r]! = R r) →
      ∃ v, stepInsn undoProg sys u = .cont v ∧ v.cu = u.cu - 1 ∧ v.pc = pc' ∧ v.regs.size = 11 ∧ v.frames = #[] ∧ v.mem = m' ∧ ∀ r, r < 11 → v.regs[r]! = R' r) : Go sys u₀ (n + 1) pc' R' m' := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hpos : 0 < u.cu := by rw [Int64.lt_iff_toInt_lt, h2]; show (0 : Int) < _; omega
  obtain ⟨v, k1, k2, k3⟩ := hs u hpos h3 h4 h5 h6 h7
  exact ⟨v, h1.trans (.cons k1 (.nil v)), by rw [k2, cu_pred hpos, h2]; omega, k3⟩

theorem slots_ok {u : VmState} (h : u.pc = pc) (hp : pc < 11) : ¬ u.pc ≥ undoProg.numSlots := by rw [h, undo_code.1]; omega

theorem put_ok {u : VmState} (hs : u.regs.size = 11) (hr : ∀ r, r < 11 → u.regs[r]! = R r) (d : Reg) (hd : d.toNat < 11) (v : UInt64) : ∀ r, r < 11 → (u.setReg d v).regs[r]! = put R d.toNat v r := by
  intro r h
  rw [setReg_get u d v hs hd r h, put]
  split
  · rfl
  · exact hr r h

theorem Go.jccr (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {c : JmpCond} {d r : Reg} {off : Int16} (hd : d.toNat < 11 ∧ r.toNat < 11)
    (hi : undoProg.insns[pc]! = some (.jcc64Reg c d r off)) : Go sys u₀ (n + 1) (if evalJcc64 c (R d.toNat) (R r.toNat) then jumpTargetPc pc off else pc + 1) R m :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u with cu := u.cu - 1, pc := if evalJcc64 c (R d.toNat) (R r.toNat) then jumpTargetPc pc off else pc + 1 }, ?_, rfl, rfl, k3, k4, k5, k6⟩
    unfold stepInsn
    rw [ite_eq_right (not_le_zero k1), ite_eq_right (slots_ok k2 hp), k2, hi, ← k6 _ hd.1, ← k6 _ hd.2]; rfl

theorem Go.jcci (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} (hd : d.toNat < 11)
    (hi : undoProg.insns[pc]! = some (.jcc64Imm c d off imm)) : Go sys u₀ (n + 1) (if evalJcc64 c (R d.toNat) (sext32To64 imm) then jumpTargetPc pc off else pc + 1) R m :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u with cu := u.cu - 1, pc := if evalJcc64 c (R d.toNat) (sext32To64 imm) then jumpTargetPc pc off else pc + 1 }, ?_, rfl, rfl, k3, k4, k5, k6⟩
    unfold stepInsn
    rw [ite_eq_right (not_le_zero k1), ite_eq_right (slots_ok k2 hp), k2, hi, ← k6 _ hd]; rfl

theorem Go.alu (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {op : AluOp} {d : Reg} {imm : Int32} (hd : d.toNat < 11)
    (hi : undoProg.insns[pc]! = some (.alu64Imm op d imm)) {v : UInt64} (hv : evalAlu64 undoProg.version op true (R d.toNat) (sext32To64 imm) = some v) : Go sys u₀ (n + 1) (pc + 1) (put R d.toNat v) m :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u.setReg d v with cu := u.cu - 1, pc := pc + 1 }, ?_, rfl, rfl, by simp [VmState.setReg, k3], k4, k5, put_ok k3 k6 d hd v⟩
    unfold stepInsn
    rw [ite_eq_right (not_le_zero k1), ite_eq_right (slots_ok k2 hp), k2, hi]
    rw [← k6 _ hd] at hv
    dsimp only [VmState.getReg]
    rw [hv]; rfl

theorem Go.ja (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {off : Int16} (hi : undoProg.insns[pc]! = some (.ja off)) : Go sys u₀ (n + 1) (jumpTargetPc pc off) R m :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u with cu := u.cu - 1, pc := jumpTargetPc pc off }, ?_, rfl, rfl, k3, k4, k5, k6⟩
    unfold stepInsn
    rw [ite_eq_right (not_le_zero k1), ite_eq_right (slots_ok k2 hp), k2, hi]

theorem Go.ldx (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {d r : Reg} {off : Int16} (hd : d.toNat < 11 ∧ r.toNat < 11)
    (hi : undoProg.insns[pc]! = some (.ldx .b8 d r off)) {v : UInt64} (hv : m.load .b8 (R r.toNat + offV off) = some v) : Go sys u₀ (n + 1) (pc + 1) (put R d.toNat v) m :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u.setReg d v with cu := u.cu - 1, pc := pc + 1 }, ?_, rfl, rfl, by simp [VmState.setReg, k3], k4, k5, put_ok k3 k6 d hd.1 v⟩
    rw [← k2]
    exact (ldx_step undo_code.2.1 k1 (slots_ok k2 hp) (by rw [k2]; exact hi)).1 v (by rw [k5, VmState.getReg, k6 _ hd.2]; exact hv)

theorem Go.stx (h : Go sys u₀ n pc R m) (hc : (n : Int) < u₀.cu.toInt) (hp : pc < 11) {d r : Reg} {off : Int16} (hd : d.toNat < 11 ∧ r.toNat < 11)
    (hi : undoProg.insns[pc]! = some (.stx .b8 d r off)) {m' : GuestMem} (hv : m.store .b8 (R d.toNat + offV off) (R r.toNat) = some m') : Go sys u₀ (n + 1) (pc + 1) R m' :=
  h.step hc fun u k1 k2 k3 k4 k5 k6 => by
    refine ⟨{ u with mem := m', cu := u.cu - 1, pc := pc + 1 }, ?_, rfl, rfl, k3, k4, rfl, k6⟩
    rw [← k2]
    exact stx_step undo_code.2.1 k1 (slots_ok k2 hp) (by rw [k2]; exact hi) (by rw [k5, VmState.getReg, VmState.getReg, k6 _ hd.1, k6 _ hd.2]; exact hv)

end

/-- **One pair.** -/
theorem undo_one (hY : Y.wf L = true) {k n : Nat} {u₀ : VmState} {R : Nat → UInt64} {m : GuestMem} {es : List (UInt64 × UInt64)} (h : Go sys u₀ n 0 R m) (h1 : (R 1).toNat = Y.jnl.toNat + 16 * (k + 1))
    (h2 : R 2 = Y.jnl) (H : Rest L Y m₀ (k + 1) es m) (hc : (n + 9 : Int) ≤ u₀.cu.toInt) :
    ∃ n' R' m' es', n' ≤ n + 9 ∧ Go sys u₀ n' 0 R' m' ∧ (R' 1).toNat = Y.jnl.toNat + 16 * k ∧ R' 2 = Y.jnl ∧ Rest L Y m₀ k es' m' := by
  obtain ⟨-, -, cv, -, i0, i1, i2, i3, i4, i5, i6, i7, i8, -, -⟩ := undo_code
  have hroom := H.room
  have hend := Lay.wf_end hY
  unfold Lay.jEnd at hend
  obtain ⟨p0, -⟩ := Lay.at_spec hY (i := 2 * k) (by omega)
  obtain ⟨p1, -⟩ := Lay.at_spec hY (i := 2 * k + 1) (by omega)
  have s16 : sext32To64 (-16) = 0 - 16 := by decide
  have o0 : offV 0 = 0 := by decide
  have o8 : offV 8 = 8 := by decide
  have at0 : R 1 + sext32To64 (-16) = Y.at (2 * k) := by
    apply UInt64.toNat_inj.mp
    rw [s16, UInt64.toNat_add, h1, p0, show (0 - 16 : UInt64).toNat = 2 ^ 64 - 16 from rfl]
    omega
  have at1 : Y.at (2 * k) + 8 = Y.at (2 * k + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, p0, p1, show (8 : UInt64).toNat = 8 from rfl]
    omega
  have hA := H.world.apart
  have ne : evalJcc64 .eq (R 1) (R 2) = false := by
    simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq]
    intro e; rw [h2] at e; rw [e] at h1; omega
  have t := h.jccr (by omega) (by decide) (by decide) i0
  rw [show evalJcc64 .eq (R (1 : Reg).toNat) (R (2 : Reg).toNat) = false from ne] at t
  have t := t.alu (by omega) (by decide) (by decide) i1 (v := Y.at (2 * k)) (by rw [← at0]; rfl)
  -- the first word
  have hw : ∃ a, m.load .b8 (Y.at (2 * k)) = some a ∧ ((a = 0 ∧ ∃ es', Rest L Y m₀ k es' m) ∨ (a ≠ 0 ∧ ∃ es' v, es = es' ++ [(a, v)] ∧ es'.length = k)) := by
    by_cases hlen : es.length ≤ k
    · exact ⟨0, H.free k hlen (by omega), .inl ⟨rfl, es, hlen, by omega, H.held, fun j a b => H.free j a (by omega), H.away, H.takes, H.world⟩⟩
    · have hle := H.le
      have hne : es ≠ [] := by intro e; subst e; simp at hlen
      have hsplit := List.dropLast_concat_getLast hne
      generalize es.getLast hne = e at hsplit
      have hdl : es.dropLast.length = k := by simp; omega
      generalize es.dropLast = es' at hsplit hdl
      subst hsplit
      have hget : (es' ++ [e])[k]? = some e := by rw [List.getElem?_append_right (by omega)]; simp [hdl]
      refine ⟨e.1, (H.held k e hget).1, ?_⟩
      by_cases h0 : e.1 = 0
      · refine .inl ⟨h0, es', by omega, by omega, fun j x hx => H.held j x ?_, fun j a b => by omega, fun x hx => H.away x (List.mem_append_left _ hx), ?_, H.world⟩
        · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
        · have := H.takes
          rwa [List.filter_append, show [e].filter (fun e => e.1 != 0) = [] by simp [h0], List.append_nil] at this
      · exact .inr ⟨h0, es', e.2, rfl, hdl⟩
  obtain ⟨a, ha, hcase⟩ := hw
  have t := t.ldx (by omega) (by decide) (by decide) i2 (v := a) (by
    show m.load .b8 (Y.at (2 * k) + offV 0) = _
    rw [o0, UInt64.add_zero]; exact ha)
  have t := t.jcci (by omega) (by decide) (by decide) i3
  rw [show evalJcc64 .eq (put (put R (1 : Reg).toNat (Y.at (2 * k))) (3 : Reg).toNat a (3 : Reg).toNat) (sext32To64 0) = evalJcc64 .eq a 0 from rfl] at t
  rcases hcase with ⟨rfl, es', H'⟩ | ⟨h0, es', v, rfl, hlen⟩
  · exact ⟨_, _, _, es', by omega, t, by show (Y.at (2 * k)).toNat = _; rw [p0]; omega, h2, H'⟩
  -- a pair that counts
  rw [show evalJcc64 .eq a 0 = false by simpa [evalJcc64] using h0] at t
  have hget : (es' ++ [(a, v)])[k]? = some (a, v) := by rw [List.getElem?_append_right (by omega)]; simp [hlen]
  have hv := (H.held k _ hget).2
  have haw := H.away (a, v) (by simp) h0
  have hT := H.takes
  rw [List.filter_append, show [(a, v)].filter (fun e => e.1 != 0) = [(a, v)] by simp [h0]] at hT
  have t := t.ldx (by omega) (by decide) (by decide) i4 (v := v) (by
    show m.load .b8 (Y.at (2 * k) + offV 8) = _
    rw [o8, at1]; exact hv)
  obtain ⟨ix, o, hp, -⟩ := hT.spot (a, v) (by simp)
  have hcur : ∃ w, m.load .b8 a = some w := ⟨_, by rw [load_place, show (MemWidth.b8.bytes) = 8 from rfl, hp]; rfl⟩
  obtain ⟨w, hw⟩ := hcur
  have t := t.ldx (by omega) (by decide) (by decide) i5 (v := w) (by
    show m.load .b8 (a + offV 0) = _
    rw [o0, UInt64.add_zero]; exact hw)
  have t := t.jccr (by omega) (by decide) (by decide) i6
  have held' : ∀ m', (∀ i, i < 2 * Y.pairs → m'.load .b8 (Y.at i) = m.load .b8 (Y.at i)) → Takes L m₀ (es'.filter (·.1 != 0)) m' → World L m' → Rest L Y m₀ k es' m' := by
    intro m' hl ht hW
    refine ⟨by omega, by omega, fun j x hx => ?_, fun j a b => by omega, fun x hx => H.away x (List.mem_append_left _ hx), ht, hW⟩
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    rw [hl _ (by omega), hl _ (by omega)]
    exact H.held j x (by rw [List.getElem?_append_left hlt]; exact hx)
  generalize hR : (put (put (put (put R (1 : Reg).toNat (Y.at (2 * k))) (3 : Reg).toNat a) (4 : Reg).toNat v) (5 : Reg).toNat w) = R' at t
  have e1 : R' 1 = Y.at (2 * k) := by subst hR; rfl
  have e2 : R' 2 = Y.jnl := by subst hR; exact h2
  have e3 : R' 3 = a := by subst hR; rfl
  have e4 : R' 4 = v := by subst hR; rfl
  have e5 : R' 5 = w := by subst hR; rfl
  rw [show R' (4 : Reg).toNat = v from e4, show R' (5 : Reg).toNat = w from e5] at t
  by_cases hvw : v = w
  · rw [show evalJcc64 .eq v w = true by simp [evalJcc64, hvw]] at t
    exact ⟨_, _, _, es', by omega, t, by rw [e1, p0]; omega, e2, held' m (fun _ _ => rfl) (hT.skip hA (by rw [hvw]; exact hw)) H.world⟩
  · rw [show evalJcc64 .eq v w = false by simpa [evalJcc64] using hvw] at t
    obtain ⟨m', hm⟩ := (hT.stuck H.world.image).resolve_right fun e => hvw (by rw [hw] at e; exact (Option.some.inj e).symm)
    have t := t.stx (by omega) (by decide) (by decide) i7 (m' := m') (by
      show m.store .b8 (R' 3 + offV 0) (R' 4) = _
      rw [e3, e4, o0, UInt64.add_zero]; exact hm)
    have t := t.ja (by omega) (by decide) i8
    refine ⟨_, _, _, es', by omega, t, by rw [e1, p0]; omega, e2, held' m' (fun i hi => ?_) (hT.pop hA hm) (H.world.same (store_lay hm))⟩
    have := (Lay.at_spec hY hi).1
    have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
    dsimp only at haw
    unfold Lay.jEnd at haw
    exact load_after_apart hm (by omega)

theorem undo_all (hY : Y.wf L = true) {u₀ : VmState} : ∀ (k n : Nat) (R : Nat → UInt64) (m : GuestMem) (es : List (UInt64 × UInt64)), Go sys u₀ n 0 R m → (R 1).toNat = Y.jnl.toNat + 16 * k →
    R 2 = Y.jnl → Rest L Y m₀ k es m → (n + 9 * k : Int) ≤ u₀.cu.toInt → ∃ n' R' m', n' ≤ n + 9 * k ∧ Go sys u₀ n' 0 R' m' ∧ R' 1 = Y.jnl ∧ R' 2 = Y.jnl ∧ MemRel (OwnAddr L) m' m₀
  | 0, n, R, m, es, h, h1, h2, H, _ => by
    have he : es = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp H.le)
    subst he
    exact ⟨n, R, m, by omega, h, UInt64.toNat_inj.mp (by omega), h2, H.takes.done⟩
  | k + 1, n, R, m, es, h, h1, h2, H, hc => by
    obtain ⟨n₁, R₁, m₁, es₁, a1, a2, a3, a4, a5⟩ := undo_one hY h h1 h2 H (by omega)
    obtain ⟨n₂, R₂, m₂, b1, b2⟩ := undo_all hY k n₁ R₁ m₁ es₁ a2 a3 a4 a5 (by omega)
    exact ⟨n₂, R₂, m₂, by omega, b2⟩

/-- How the host starts the undo: on the memory the code left. -/
structure UndoStarts (Y : Lay) (m : GuestMem) (u : VmState) : Prop where
  pc : u.pc = 0
  size : u.regs.size = 11
  regs : (u.regs[1]!).toNat = Y.jEnd ∧ u.regs[2]! = Y.jnl
  frames : u.frames = #[]
  mem : u.mem = m
  units : (9 * Y.pairs + 3 : Int) ≤ u.cu.toInt

/-- **The accounts are as they were.** `m₀`: the memory the code started on. -/
theorem undo_sound (hY : Y.wf L = true) {m : GuestMem} (hW : World L m) (hf : Y.free = false) (h : Undoable L Y m₀ m) {u : VmState} (hu : UndoStarts Y m u) :
    ∃ k z, (∀ e, runFuel undoProg sys (k + e) u = .halt .ok z) ∧ SameAccounts z.mem m₀ := by
  obtain ⟨-, -, -, -, i0, -, -, -, -, -, -, -, -, i9, i10⟩ := undo_code
  obtain ⟨es, hJ⟩ := h.2.resolve_left (by rw [hf]; decide)
  have hc := hu.units
  have g0 : Go sys u 0 0 (fun r => u.regs[r]!) m := ⟨u, .nil u, by simp, hu.pc, hu.size, hu.frames, hu.mem, fun _ _ => rfl⟩
  obtain ⟨n, R, m', h1, h2, h3, h4, h5⟩ := undo_all hY Y.pairs 0 _ m es g0 hu.regs.1 hu.regs.2
    ⟨hJ.room, Nat.le_refl _, hJ.held, hJ.free, hJ.away, hJ.takes, hW⟩ (by omega)
  have t := h2.jccr (by omega) (by decide) (by decide) i0
  rw [show evalJcc64 .eq (R (1 : Reg).toNat) (R (2 : Reg).toNat) = true by rw [show R (1 : Reg).toNat = Y.jnl from h3, show R (2 : Reg).toNat = Y.jnl from h4]; simp [evalJcc64]] at t
  obtain ⟨w, s1, s2, s3, s4, s5, s6, -⟩ := t.alu (by omega) (by decide) (by decide) i9 (v := 1) rfl
  have hpos : 0 < w.cu := by rw [Int64.lt_iff_toInt_lt, s2]; show (0 : Int) < _; omega
  have e : stepInsn undoProg sys w = .halt .ok { w with cu := w.cu - 1 } := by
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hpos), ite_eq_right (slots_ok s3 (by decide)), s3]
    show (match undoProg.insns[10]! with | none => _ | some i => _) = _
    rw [i10]
    dsimp only
    rw [ite_eq_right (by simp [s5])]
  refine ⟨n + 1 + 1 + 1, { w with cu := w.cu - 1 }, fun k => ?_, ?_⟩
  · rw [Nat.add_assoc, s1.run, Nat.add_comm 1 k, runFuel, e]
  · refine accounts_same ?_ (by show MemRel _ w.mem _; rw [s6]; exact h5)
    show World L w.mem
    rw [s6]
    exact hW.same (h5.lay.trans hJ.takes.lay.symm)

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.undo_sound
