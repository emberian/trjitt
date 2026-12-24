-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCalleeStep
import Trjitt.AxiomGate

/-!
# A callee and its copy, step by step

`astep_sound`: from related states the machine errs, or both go on to states that one of the abstract successors describes, or both
return.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

section
variable {X : Site} {iv : Array UInt64} {s0 s : VmState} {a : ASt} {k : Nat} {r : RSt}

/-- The re-run reads the program's data. -/
theorem rload_data {va v : UInt64} {w : MemWidth} (g1 : ownPlace X.P X.c va w = some false) (g2 : roWord X.P va w = some v) : rload X.P X.c iv r va w = some v := by
  unfold roWord at g2
  unfold rload
  rw [g1]
  dsimp only at g2 ⊢
  generalize (if X.P.p.version = .v3 then (0 : UInt64) else X.P.roVaddr) = B at g2 ⊢
  split at g2
  · rename_i hc'
    rw [ite_eq_right (UInt64.not_le.mpr hc'.1), ite_eq_left hc'.2]; exact g2
  · cases g2

/-- **One instruction of both.** -/
theorem astep_sound {sys : SyscallHandler} (hX : Placed X) (h0 : 0 < s0.frames.size) (hs0 : s0.mem.stack.vaddr = 0x200000000) (hD : X.mapped = true → DataAt X.P X.Q.cfg s0.mem) (h : Runs X iv s0 a k r s) {i q : Insn} (hi : X.P.p.insns[a.pc]! = some i) (hq : X.Q.insns[a.cpc]! = some q)
    (hn : a.pc < X.P.p.numSlots) {l : List ASt} (hs : astep X a i q = some l) : Goes X.Q sys s fun s' => Next X iv s0 k r s l s' ∨ Lost X s' := by
  have hq' : X.Q.insns[s.pc]! = some q := by rw [h.cpc]; exact hq
  have hR := r_step h hi hn
  have v0 := fun op b x y => alu64_ver hX.ver op b x y
  have v1 := fun op b x y => alu32_ver hX.ver op b x y
  refine Goes.of_step fun hc _ => ?_
  -- a register set in both
  have put : ∀ {d : Reg} {o : Option AV} {n m : Nat} {x y : UInt64}, a.put d o n m = some l → (∀ v, o = some v → rexec X.P X.c iv r i = some (.inl ((r.set d x).go (r.pc + n))) ∧ v.Is x y) →
      Next X iv s0 k r s l (wrote s d y (s.pc + m)) ∨ Lost X (wrote s d y (s.pc + m)) := fun {d o n m x y} hp hx => by
    unfold ASt.put at hp
    split at hp
    · rename_i hd
      rw [Option.map_eq_some_iff] at hp
      obtain ⟨v, rfl, rfl⟩ := hp
      obtain ⟨g1, g2⟩ := hx v rfl
      exact .inl (.inl ⟨_, List.mem_singleton.mpr rfl, _, hR.trans g1, h.put hc hd g2⟩)
    · cases hp
  unfold astep at hs
  split at hs
  · -- alu64Imm
    rename_i op d m op' d' m'
    split at hs
    · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e
      refine goes_alu64Imm hX.qver hq' fun y hy => put (x := y) hs fun v hv => ?_
      split at hv
      · rename_i e; subst e; cases hv; cases hy
        exact ⟨by simp only [rexec, v0]; rfl, rfl, rfl⟩
      · have hd : d.toNat < 10 := by unfold ASt.put at hs; split at hs <;> first | assumption | cases hs
        obtain ⟨g1, g2⟩ := op_sound (h.regs d hd) (show (AV.k (sext32To64 m)).Is _ _ from ⟨rfl, rfl⟩) hv hy
        exact ⟨by simp only [rexec, v0, g1]; rfl, g2⟩
    · cases hs
  · -- alu32Imm
    rename_i op d m op' d' m'
    split at hs
    · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e
      refine goes_alu32Imm hX.qver hq' fun y hy => put (x := y) hs fun v hv => ?_
      split at hv
      · rename_i e; subst e
        have : evalAlu32 .v0 .mov true (r.reg d) (sext32To64 m) = some y := hy
        have e2 : evalAlu32 .v0 .mov true 0 (sext32To64 m) = some y := hy
        rw [e2] at hv; cases hv
        exact ⟨by simp only [rexec, v1, this]; rfl, rfl, rfl⟩
      · have hd : d.toNat < 10 := by unfold ASt.put at hs; split at hs <;> first | assumption | cases hs
        obtain ⟨g1, g2⟩ := op_sound (h.regs d hd) (show (AV.k (sext32To64 m)).Is _ _ from ⟨rfl, rfl⟩) hv hy
        exact ⟨by simp only [rexec, v1, g1]; rfl, g2⟩
    · cases hs
  · -- alu64Reg
    rename_i op d q op' d' q'
    split at hs
    · rename_i e; obtain ⟨rfl, rfl, rfl, hr⟩ := e
      have hd : d.toNat < 10 := by unfold ASt.put at hs; split at hs <;> first | assumption | cases hs
      refine goes_alu64Reg hX.qver hq' fun y hy => ?_
      by_cases e : op = .mov
      · subst e
        cases hy
        refine put (x := r.reg q) hs fun v hv => ?_
        rw [ite_eq_left rfl] at hv
        split at hv
        · cases hv
        · cases hv
          exact ⟨by simp only [rexec, v0]; rfl, h.regs q hr⟩
      · refine put (x := y) hs fun v hv => ?_
        rw [ite_eq_right e] at hv
        obtain ⟨g1, g2⟩ := op_sound (h.regs d hd) (h.regs q hr) hv hy
        exact ⟨by simp only [rexec, v0, g1]; rfl, g2⟩
    · cases hs
  · -- alu32Reg
    rename_i op d q op' d' q'
    split at hs
    · rename_i e; obtain ⟨rfl, rfl, rfl, hr⟩ := e
      have hd : d.toNat < 10 := by unfold ASt.put at hs; split at hs <;> first | assumption | cases hs
      refine goes_alu32Reg hX.qver hq' fun y hy => put (x := y) hs fun v hv => ?_
      split at hv
      · rename_i e; subst e
        obtain ⟨g1, g2⟩ := op_sound (show (AV.k 0).Is 0 0 from ⟨rfl, rfl⟩) (h.regs q hr) hv (z := y) hy
        have : evalAlu32 .v0 .mov false (r.reg d) (r.reg q) = some y := g1
        exact ⟨by simp only [rexec, v1, this]; rfl, g2⟩
      · obtain ⟨g1, g2⟩ := op_sound (h.regs d hd) (h.regs q hr) hv hy
        exact ⟨by simp only [rexec, v1, g1]; rfl, g2⟩
    · cases hs
  · -- mov64 d, r10
    rename_i op d q d' v
    split at hs
    · rename_i e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact goes_lddw hq' (put hs fun v hv => by cases hv; exact ⟨by simp only [rexec, v0, ← h.fp]; rfl, rfl, rfl⟩)
    · cases hs
  · -- endian
    rename_i e d e' d'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl⟩ := g
      have hd : d.toNat < 10 := by unfold ASt.put at hs; split at hs <;> first | assumption | cases hs
      refine goes_endian hq' (put (x := evalEndian e (s.getReg d)) hs fun v hv => ?_)
      obtain ⟨g1, g2⟩ := op_sound (h.regs d hd) (show (AV.k 0).Is 0 0 from ⟨rfl, rfl⟩) hv (z := evalEndian e (s.getReg d)) rfl
      simp only [Option.some.injEq] at g1
      exact ⟨by simp only [rexec, g1], g2⟩
    · cases hs
  · -- lddw
    rename_i d v d' v'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl⟩ := g
      exact goes_lddw hq' (put hs fun w hw => by cases hw; exact ⟨rfl, rfl, rfl⟩)
    · cases hs
  · -- ldx
    rename_i w d q off w' d' q' off'
    split at hs
    · rename_i va hva
      split at hs
      · rename_i g; obtain ⟨rfl, rfl, g⟩ := g
        cases hv : aload X a va w with
        | some v =>
          obtain ⟨o, g1, g2, x, g3, g4⟩ := aload_sound hX h.mems rfl rfl hv
          refine goes_ldx_stack hX.gap hq' h.sane (o := o) (by rw [caddr_sound h g]; exact g1) g2 (put (x := x) hs fun v' hv' => ?_)
          rw [aloadAny, hv] at hv'; cases hv'
          exact ⟨by simp only [rexec, addr_sound h hva, g3]; rfl, g4⟩
        | none =>
          refine goes_ldx hq' fun y hy => put (x := y) hs fun v' hv' => ?_
          rw [aloadAny, hv] at hv'
          dsimp only at hv'
          split at hv'
          · rename_i hm
            rw [Option.map_eq_some_iff] at hv'
            obtain ⟨u, hu, rfl⟩ := hv'
            rw [caddr_sound h g] at hy
            have e := h.data hs0 hX.gap (hD hm.1) hu hy
            subst e
            refine ⟨?_, rfl, rfl⟩
            have : rload X.P X.c iv r va w = some y := rload_data hm.2 hu
            simp only [rexec, addr_sound h hva, this]; rfl
          · cases hv'
      · cases hs
    · cases hs
  · -- ldx of a constant
    rename_i w d q off d' v
    split at hs
    · rename_i va hva
      split at hs
      · rename_i g; obtain ⟨rfl, g1, g2⟩ := g
        refine goes_lddw hq' (put (x := v) hs fun w' hw => ?_)
        cases hw
        refine ⟨?_, rfl, rfl⟩
        have : rload X.P X.c iv r va w = some v := rload_data g1 g2
        simp only [rexec, addr_sound h hva, this]; rfl
      · cases hs
    · cases hs
  · -- stx
    rename_i w d q off w' d' q' off'
    split at hs
    · rename_i va hva
      split at hs
      · rename_i g; obtain ⟨rfl, rfl, hr, g⟩ := g
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        obtain ⟨o, r', g1, g2, g3, g4, g5, g6⟩ := astore_sound hX h.mems (h.regs q hr) hb
        refine goes_stx hX.gap hq' h.sane (o := o) (by rw [caddr_sound h g]; exact g1) g2 (.inl (.inl ⟨_, List.mem_singleton.mpr rfl, r'.go (r.pc + 1), ?_, ?_⟩))
        · rw [hR]; simp only [rexec, addr_sound h hva, g3]; rw [g6]; rfl
        · exact h.store hX hc (stored_low hX hb g1) g2 g4 g5 g6
      · cases hs
    · cases hs
  · -- stImm
    rename_i w d off m w' d' off' m'
    split at hs
    · rename_i va hva
      split at hs
      · rename_i g; obtain ⟨rfl, rfl, g⟩ := g
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        obtain ⟨o, r', g1, g2, g3, g4, g5, g6⟩ := astore_sound hX h.mems (show (AV.k (sext32To64 m)).Is _ _ from ⟨rfl, rfl⟩) hb
        refine goes_stImm hX.gap hq' h.sane (o := o) (by rw [caddr_sound h g]; exact g1) g2 (.inl (.inl ⟨_, List.mem_singleton.mpr rfl, r'.go (r.pc + 1), ?_, ?_⟩))
        · rw [hR]; simp only [rexec, addr_sound h hva, g3]; rw [g6]; rfl
        · exact h.store hX hc (stored_low hX hb g1) g2 g4 g5 g6
      · cases hs
    · cases hs
  · -- ja
    rename_i off off'
    cases hs
    refine goes_ja hq' (.inl (.inl ⟨_, List.mem_singleton.mpr rfl, _, hR.trans rfl, ?_⟩))
    have := h.jump hc (jumpTargetPc a.pc off) (jumpTargetPc a.cpc off')
    rw [h.pc, h.cpc]; exact this
  · -- jcc64Imm
    rename_i c d off m c' d' off' m'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl, rfl, hd⟩ := g
      rw [Option.bind_eq_some_iff] at hs
      obtain ⟨b, hb, hs⟩ := hs
      obtain ⟨g1, g2⟩ := known_sound (h.regs d hd) (show (AV.k (sext32To64 m)).Is _ _ from ⟨rfl, rfl⟩) hb
      refine goes_jcc64Imm hq' (branch_sound h hc hs g2 ?_)
      by_cases hcut : evalJcc64 c (s.getReg d) (sext32To64 m) = true ∧ skipsDivision X.P.p a.pc c d off m = true
      · exact .inl ⟨hcut.2, hcut.1⟩
      · refine .inr (hR.trans ?_)
        simp only [rexec, g1, h.pc]
        rw [ite_eq_right hcut]
    · cases hs
  · -- jcc64Reg
    rename_i c d q off c' d' q' off'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl, rfl, hd, hr⟩ := g
      rw [Option.bind_eq_some_iff] at hs
      obtain ⟨b, hb, hs⟩ := hs
      obtain ⟨g1, g2⟩ := known_sound (h.regs d hd) (h.regs q hr) hb
      exact goes_jcc64Reg hq' (branch_sound h hc hs g2 (.inr (hR.trans (by simp only [rexec, g1]))))
    · cases hs
  · -- jcc32Imm
    rename_i c d off m c' d' off' m'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl, rfl, hd⟩ := g
      rw [Option.bind_eq_some_iff] at hs
      obtain ⟨b, hb, hs⟩ := hs
      obtain ⟨g1, g2⟩ := known_sound (h.regs d hd) (show (AV.k (sext32To64 m)).Is _ _ from ⟨rfl, rfl⟩) hb
      exact goes_jcc32Imm hq' (branch_sound h hc hs g2 (.inr (hR.trans (by simp only [rexec, g1]))))
    · cases hs
  · -- jcc32Reg
    rename_i c d q off c' d' q' off'
    split at hs
    · rename_i g; obtain ⟨rfl, rfl, rfl, hd, hr⟩ := g
      rw [Option.bind_eq_some_iff] at hs
      obtain ⟨b, hb, hs⟩ := hs
      obtain ⟨g1, g2⟩ := known_sound (h.regs d hd) (h.regs q hr) hb
      exact goes_jcc32Reg hq' (branch_sound h hc hs g2 (.inr (hR.trans (by simp only [rexec, g1]))))
    · cases hs
  · -- a call
    rename_i t t'
    split at hs
    · rename_i g
      cases hs
      refine goes_call hq' (.inl (.inl ⟨_, List.mem_singleton.mpr rfl, _, ?_, h.call hX hc t t'⟩))
      rw [hR]; simp only [rexec]
      rw [ite_eq_right (by
        obtain ⟨g1, g2, g3⟩ := g
        rw [h.depth]
        intro e
        rcases e with e | e | e
        · omega
        · rw [Option.isNone_iff_eq_none] at e; rw [e] at g2; cases g2
        · omega)]
    · cases hs
  · -- a return
    split at hs
    · rename_i f fs hf
      cases hs
      obtain ⟨g1, g2, g3⟩ := h.ret hc hf
      exact goes_return hq' g1 (.inl (.inl ⟨_, List.mem_singleton.mpr rfl, _, hR.trans g2, g3⟩))
    · rename_i hf
      split at hs
      · rename_i g
        have hF := h.frames
        have hd := h.depth
        rw [hf] at hF hd
        have hr0 : r.frames.toList.reverse = [] := by simp only [List.length_nil] at hd; rw [Array.eq_empty_of_size_eq_zero hd]; rfl
        have es : s.frames = s0.frames := by
          rw [hr0] at hF
          have : s.frames.toList.reverse = s0.frames.toList.reverse := by
            cases hy : s.frames.toList.reverse <;> rw [hy] at hF <;> exact hF
          exact Array.toList_inj.mp (List.reverse_inj.mp this)
        refine goes_return hq' (by rw [es]; exact h0) (.inl (.inr ⟨?_, rfl, es, ?_, fun i hi => h.mems.outs i ?_⟩))
        · rw [hR]; simp only [rexec]
          rw [ite_eq_right (by simp only [List.length_nil] at hd; omega), ite_eq_left]
          rw [Array.all_eq_true]
          intro i hi
          have := h.mems.outs i (by
            have := g.2; rw [List.all_eq_true] at this
            simpa using this i (by rw [List.mem_range, ← h.mems.size]; exact hi))
          simpa [Array.getD_eq_getD_getElem?, hi] using this
        · have := h.cnt.2; rw [g.1] at this; exact this
        · have := g.2; rw [List.all_eq_true] at this; simpa using this i (by simpa using hi)
      · cases hs
  · cases hs

end

#trjitt_verify_axioms astep_sound

end Trjitt.Decompile.TapeCode
