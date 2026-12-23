-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeWalk

/-!
# A system call of the code

`qcall_sound`: the call the code makes, through `metered`, is the call that ends the tree. The handler sees the same arguments, the same units and a
memory that differs only where it does not read. If it stops the program, or if the units are gone, the accounts can still be taken back.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {Y : Lay} {m₀ : GuestMem} {C : CallSpec}

theorem MemRel.symm {S : Nat → Prop} {p g : GuestMem} (h : MemRel S p g) : MemRel S g p :=
  ⟨h.lay.symm, fun ix i hi hn => by
    have e := h.lay.reg ix
    rw [← e.2.1] at hi; rw [← e.1] at hn
    exact (h.byte ix i hi hn).symm⟩

/-- What a call reads is the same in two memories that differ elsewhere. -/
theorem parts_back {S : Nat → Prop} {a b : GuestMem} {r r' : Array UInt64} {n : Nat} (hm : MemRel S a b) (hr : ∀ i, 1 ≤ i → i ≤ 5 → i ≤ n → r[i]! = r'[i]!) {ps : List Part} (hp : ps.all (Part.args n) = true)
    (hN : ∀ i l, Part.slices i l ∈ ps → r[i.toNat]!.toNat + 16 * r[l.toNat]!.toNat ≤ 2 ^ 64)
    (hS : ∀ x, S x → ¬ InParts r a (WithTables (some ps)) x) : ∀ x, S x → ¬ InParts r' b (some ps) x := by
  intro x hx ⟨q, hq, hh⟩
  rw [List.all_eq_true] at hp
  have ha := hp q hq
  refine hS x hx ⟨q, List.mem_flatMap.mpr ⟨q, hq, q.mem_all⟩, ?_⟩
  cases q with
  | fixed i n =>
    simp only [Part.args, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [Part.has] at hh ⊢
    rw [hr _ ha.1.1 ha.1.2 ha.2]; exact hh
  | upTo i l =>
    simp only [Part.args, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [Part.has] at hh ⊢
    rw [hr _ ha.1.1.1.1.1 ha.1.1.1.1.2 ha.1.1.1.2, hr _ ha.1.1.2 ha.1.2 ha.2]; exact hh
  | table i l =>
    simp only [Part.args, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [Part.has] at hh ⊢
    rw [hr _ ha.1.1.1.1.1 ha.1.1.1.1.2 ha.1.1.1.2, hr _ ha.1.1.2 ha.1.2 ha.2]; exact hh
  | slices i l =>
    simp only [Part.args, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [Part.has] at hh ⊢
    rw [hr _ ha.1.1.1.1.1 ha.1.1.1.1.2 ha.1.1.1.2, hr _ ha.1.1.2 ha.1.2 ha.2]
    obtain ⟨j, p, n, hj, e1, e2, e3⟩ := hh
    have hn := hN i l hq
    rw [hr _ ha.1.1.1.1.1 ha.1.1.1.1.2 ha.1.1.1.2, hr _ ha.1.1.2 ha.1.2 ha.2] at hn
    have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
    -- the table is read, so it is the same
    have look : ∀ d, d + 8 ≤ 16 * (r'[l.toNat]!).toNat → ∀ v, b.load .b8 (r'[i.toNat]! + d.toUInt64) = some v → a.load .b8 (r'[i.toNat]! + d.toUInt64) = some v := by
      intro d hd v hv
      rw [← hv]
      refine hm.load .b8 _ fun k hk hs => ?_
      refine hS _ hs ⟨.table i l, List.mem_flatMap.mpr ⟨_, hq, by simp [Part.all]⟩, ?_⟩
      simp only [Part.has]
      rw [hr _ ha.1.1.1.1.1 ha.1.1.1.1.2 ha.1.1.1.2, hr _ ha.1.1.2 ha.1.2 ha.2]
      have hdd : (d.toUInt64).toNat = d := by
        show (UInt64.ofNat _).toNat = _
        exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
      rw [UInt64.toNat_add, hdd, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨j, p, n, hj, look _ (by omega) _ e1, look _ (by omega) _ e2, e3⟩

theorem short_sound {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {i l : Reg} (h : σ.short (.slices i l) = true) :
    p.regs[i.toNat]!.toNat + 16 * p.regs[l.toNat]!.toNat ≤ 2 ^ 64 := by
  unfold KSt.short KSt.part at h
  dsimp only at h
  split at h
  · rename_i ps hp
    rw [Option.map_eq_some_iff] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := range_sound hr.bnds (hr.reg' i) (hr.reg' l) hs
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    split at h
    · rename_i u hu
      rw [decide_eq_true_eq] at h
      have := (span_sound hr.bnds hu).2
      simp only [VmState.getReg] at h1 h2
      rw [h1]; omega
    · cases h
  · cases h

/-- What is still known behind a call is what the call can not have changed. -/
theorem spoil_parts {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) (ps : Option (List Part)) :
    SameBut σ (σ.spoil ps) ∧ (∀ c ∈ (σ.spoil ps).cells, c ∈ σ.cells ∧ ∀ i, i < c.w.bytes.toNat → ¬ InParts p.regs p.mem ps ((c.a.ev ρ).toNat + i)) ∧
      ∀ a, InStale (σ.spoil ps).zero a → InStale σ.zero a ∧ ¬ InParts p.regs p.mem ps a := by
  cases ps with
  | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => (nomatch hc), fun a ⟨s, hs, _⟩ => (nomatch hs)⟩
  | some ps =>
    obtain ⟨g1, g2, g3⟩ := spoil_list hr ps σ
    exact ⟨g1, fun c hc => ⟨(g2 c hc).1, fun i hi ⟨q, hq, hx⟩ => (g2 c hc).2 q hq i hi hx⟩, fun a ha => ⟨(g3 a ha).1, fun ⟨q, hq, hx⟩ => (g3 a ha).2 q hq hx⟩⟩

/-- The state goes on behind a call: a value and a unit count more, another memory, and the units in their word. -/
theorem qafter_rel {s : QSt} {ρ : Vals} {m gm : GuestMem} {q q' : VmState} {h : UInt32} {v u : UInt64} (hr : KRel L s.st ρ m q) (hsz : q'.regs.size = 11) (hv : q'.regs[0]! = v)
    (h0 : ∀ i, 0 < i → i < 11 → q'.regs[i]! = q.regs[i]!) (hpc : q'.pc = s.st.pc + 1) (hf : q'.frames = q.frames) (hM : MemRel (InStale s.st.stale) q'.mem gm)
    (hW : MemRel (fun x => InParts q.regs q.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) q'.mem q.mem) (hu : q'.mem.load .b8 Y.units = some u) :
    KRel L (s.after Y C h).st ((ρ.push v).push u) gm q' := by
  obtain ⟨sb, sc, sz⟩ := spoil_parts hr (C.writes h)
  obtain ⟨tb, tc, tz⟩ := spoil0_sound (τ := s.st.spoil (C.writes h)) hr.bnds (.k Y.units, 8)
  have sb := sb.trans tb
  have up : ∀ {x : Option Vl} {y : UInt64}, Is ρ x y → Is ((ρ.push v).push u) x y := fun hx => (hx.push _).push _
  have e : (Vl.k Y.units).ev ρ = Y.units := rfl
  dsimp only at tc tz
  rw [e] at tc tz
  refine ⟨hpc, by simp [QSt.after, hr.vars], hsz, by simp [QSt.after, KSt.set, sb.regs, hr.ssz], ?_, ?_, ?_, ?_, ?_, ?_, hr.world.same hW.lay, ?_, ?_⟩
  · intro r hr'
    show Is _ (((s.st.spoil0 (s.st.spoil (C.writes h)) (.k Y.units, 8)).set 0 (some (.v s.st.n 0))).regs.getD r none) _
    simp only [KSt.set]
    rw [set_getD _ _ _ _ (by rw [sb.regs, hr.ssz]; decide), sb.regs]
    split
    · rename_i e; subst e
      rw [show ((0 : Reg).toNat) = 0 from rfl, hv]
      exact (Is.new _ hr.vars).push _
    · rename_i e
      rw [h0 r (by have : (0 : Reg).toNat = 0 := rfl; omega) hr']
      exact up (hr.regs r hr')
  · show FramesAre _ (s.st.spoil0 (s.st.spoil (C.writes h)) (.k Y.units, 8)).frames _
    rw [sb.frames, hf]
    exact (hr.frames.push _).push _
  · exact fun _ h => nomatch h
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨rfl, by simp [Vl.ok, hr.vars], ?_⟩
      have e : s.st.n + 1 = (ρ.push v).size := by simp [hr.vars]
      dsimp only
      rw [e, Vl.ev_new]; exact hu
    · obtain ⟨c1, c2⟩ := tc c hc
      obtain ⟨c3, c4⟩ := sc c c1
      have K := hr.cells c c3
      have K' : CellIs ρ q'.mem c := ⟨K.a, K.x, by rw [hW.load c.w _ fun i hi hx => hx.elim (c4 i hi) (c2 i hi)]; exact K.eq⟩
      exact (K'.push _).push _
  · show MemRel (InStale (s.st.spoil0 (s.st.spoil (C.writes h)) (.k Y.units, 8)).stale) _ _
    rw [sb.stale]; exact hM
  · intro b hb
    have hb : b ∈ (s.st.spoil0 (s.st.spoil (C.writes h)) (.k Y.units, 8)).bnds := hb
    rw [sb.bnds] at hb
    exact ((hr.bnds b hb).push _).push _
  · intro a ha
    have ha : InStale (s.st.spoil0 (s.st.spoil (C.writes h)) (.k Y.units, 8)).stale a := ha
    rw [sb.stale] at ha
    exact hr.own a ha
  · intro a ha
    obtain ⟨c1, c2⟩ := tz a ha
    obtain ⟨c3, c4⟩ := sz a c1
    intro ix i hi he
    rw [hW.byte ix i hi (by rw [he]; exact fun hx => hx.elim c4 c2)]
    have e := hW.lay.reg ix
    exact hr.zero a c3 ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)

theorem qentails_sound {s r : QSt} {args : Array Vl} {ρ : Vals} {m : GuestMem} {q : VmState} (hY : Y.wf L = true) (hw : r.wf L = true) (h : qentails Y s r args = true) (hr : QRel L Y m₀ s ρ m q) :
    QRel L Y m₀ r (args.map (·.ev ρ)) m q := by
  unfold qentails at h
  unfold QSt.wf at hw
  simp only [Bool.and_eq_true] at h hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  have hn : args.size = r.st.n := by
    unfold entails at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1.1.1.1.1.1.1.1.2
  have K := entails_sound w1 h1 hr.rel
  obtain ⟨es, hJ, ht, hl⟩ := hr.jnl
  have hs : (args.map (·.ev ρ)).size = r.st.n := by simp [hn]
  -- the pairs, padded to where the target expects the next one
  have pad : ∃ es', Jnl L Y m₀ es' q.mem ∧ (r.top.ev (args.map (·.ev ρ))).toNat = Y.jnl.toNat + 16 * es'.length ∧ ∀ e ∈ es, e ∈ es' := by
    split at h3
    · rename_i a b ha hb
      rw [decide_eq_true_eq] at h3
      rw [ha] at ht
      rw [hb]
      simp only [Vl.ev] at ht ⊢
      obtain ⟨h4, h5, h6⟩ := h3
      rw [UInt64.le_iff_toNat_le] at h4
      have h5 := congrArg UInt64.toNat h5
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4), show (16 : UInt64).toNat = 16 from rfl, show (0 : UInt64).toNat = 0 from rfl] at h5
      unfold Lay.jEnd at h6
      obtain ⟨es', g1, g2, g3⟩ := hJ.pad hY hr.rel.world ((b.toNat - a.toNat) / 16) (by omega)
      exact ⟨es', g2, by rw [g1]; omega, g3⟩
    · rw [beq_iff_eq] at h3
      refine ⟨es, hJ, ?_, fun _ h => h⟩
      rw [← ht, h3, Vl.ev_sub _ (by rw [hn]; exact w2)]
  obtain ⟨es', hJ', ht', hsub⟩ := pad
  refine ⟨K, by rw [hs]; exact w2, es', hJ', ht', fun b hb => ?_⟩
  rw [List.all_eq_true] at h2 w3
  have h4 := h2 b hb
  rw [List.any_eq_true] at h4
  obtain ⟨x, hx, he⟩ := h4
  rw [beq_iff_eq] at he
  subst he
  obtain ⟨-, e, he, e1, e2⟩ := hl _ hx
  exact ⟨by rw [hs]; exact w3 b hb, e, hsub e he, by rw [e1, Vl.ev_sub _ (by rw [hn]; exact w3 b hb)], e2⟩

/-! ## The call -/

/-- What came of a call: the machine stops and the accounts can be taken back, or the program's call goes on and the notes hold at the node behind it. -/
theorem qcall_sound (hC : Obeys sys C) (hY : Y.wf L = true) {A : Array QSt} (hA : ∀ (j : Nat) (r : QSt), A[j]? = some r → r.wf L = true) {s : QSt} {ρ : Vals} {m : GuestMem} {q : VmState}
    {h : UInt32} {regs : Array Vl} {u : Vl} {j : Nat} {args : Array Vl} (hk : qcall Q L C Y A s (.call h regs u j args) = true) (hr : QRel L Y m₀ s ρ m q) (hc : 0 < q.cu) :
    (∃ c z, stepInsn Q (metered sys Y.units) q = .halt c z ∧ c ≠ .ok ∧ Undoable L Y m₀ z.mem) ∨
    ∃ q' g r, stepInsn Q (metered sys Y.units) q = .cont q' ∧ (u.ev ρ).toNat < 2 ^ 63 ∧ sys h (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId) = .cont g ∧
      A[j]? = some r ∧ q'.returnData = g.returnData ∧ q'.returnProgramId = g.returnProgramId ∧
      QRel L Y m₀ r (args.map (·.ev ((ρ.push g.regs[0]!).push g.cu.toUInt64))) g.mem q' := by
  have K := hr.rel
  unfold qcall at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hk
  have lu := (find_sound K.cells h5).2
  have eY : (Vl.k Y.units).ev ρ = Y.units := rfl
  rw [eY] at lu
  have e8 : (MemWidth.b8.bytes).toNat = 8 := rfl
  -- the call as the machine makes it
  have hstep : stepInsn Q (metered sys Y.units) q = match metered sys Y.units h { q with cu := q.cu - 1, pc := s.st.pc + 1 } with
      | .cont q' => .cont q' | .halt c z => .halt c { z with pc := s.st.pc } := by
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hc), ite_eq_right (by rw [K.pc]; omega), K.pc, h2]; rfl
  rw [hstep]
  obtain ⟨es, hJ, ht, hl⟩ := hr.jnl
  unfold metered
  dsimp only
  rw [lu]
  dsimp only
  by_cases hu : 2 ^ 63 ≤ (u.ev ρ).toNat
  · rw [ite_eq_left hu]
    exact .inl ⟨_, _, rfl, by decide, es, hJ⟩
  rw [ite_eq_right hu]
  -- the bytes that a call may write
  have hW : ∀ x, InParts q.regs q.mem (C.writes h) x → (x < Y.jnl.toNat ∨ Y.jEnd ≤ x) ∧ (OwnAddr L x ∨ ∃ e ∈ es, e.1 ≠ 0 ∧ On e x) := by
    intro x hx
    split at h10
    · rename_i ps hps
      rw [hps] at hx
      obtain ⟨p, hp, hx⟩ := hx
      rw [List.all_eq_true] at h10
      have := h10 p hp
      split at this
      · rename_i l hl'
        obtain ⟨t, ht, hx⟩ := part_sound K hl' x hx
        rw [List.all_eq_true] at this
        exact may_sound hr hJ hl (this t ht) x hx.1 hx.2
      · cases this
    · cases h10
  cases hs : sys h { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } with
  | halt c z =>
    refine .inl ⟨_, _, rfl, by decide, es, ?_⟩
    exact hJ.change hY (hC.halts h { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } z c K.psz hs).2 hW (hC.fixed h { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } z K.psz (.inr ⟨c, hs⟩))
  | cont g =>
    dsimp only
    have hcu : 0 ≤ (u.ev ρ).toInt64.toInt := toInt64_nonneg (by omega)
    -- what the handler did to the code's memory
    obtain ⟨g', k1, k2, -, k4, -, k6, k7, -, -, -, k11⟩ := hC.same h { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } g (fun _ => False) K.psz K.psz (fun _ _ _ _ => rfl) rfl hcu rfl rfl K.world.apart K.world.fits (.refl _ _) (fun _ h => h.elim) hs
    rw [hs] at k1; cases k1
    -- what it does on the graph's
    have hreg : ∀ i, 1 ≤ i → i ≤ 5 → i ≤ C.args h → (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).regs[i]! = q.regs[i]! := by
      have key : ∀ i, i < 5 → i + 1 ≤ C.args h → q.regs[i + 1]! = (regs.map (·.ev ρ)).getD i 0 := by
        intro i hi ha
        rw [List.all_eq_true] at h4
        have g := h4 i (List.mem_range.mpr hi)
        rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at g
        have g := g.resolve_left (by omega)
        rw [(K.regs (i + 1) (by omega) _ g).2]
        simp [Array.getD_eq_getD_getElem?, h3, hi]
      intro i g1 g2 g3
      match i, g1, g2, g3 with
      | 1, _, _, g => exact (key 0 (by omega) g).symm
      | 2, _, _, g => exact (key 1 (by omega) g).symm
      | 3, _, _, g => exact (key 2 (by omega) g).symm
      | 4, _, _, g => exact (key 3 (by omega) g).symm
      | 5, _, _, g => exact (key 4 (by omega) g).symm
      | n + 6, _, g, _ => omega
    have hread : ∀ a, InStale s.st.stale a → ¬ InParts (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).regs m (C.reads h) a := by
      cases hp : C.reads h with
      | none => rw [hp] at h9; cases h9
      | some ps =>
        rw [hp] at h9 h8
        rw [List.all_eq_true] at h9
        refine parts_back K.mem (fun i a b c => (hreg i a b c).symm) (List.all_eq_true.mpr fun x hx => (Bool.and_eq_true _ _ ▸ h9 x hx).1) (fun i l hx => ?_) (readable_tables K h8)
        exact short_sound K (Bool.and_eq_true _ _ ▸ h9 _ hx).2
    have facts : (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).regs.size = 11 ∧ (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).cu = (u.ev ρ).toInt64 ∧
        (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).mem = m ∧ (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).returnData = q.returnData ∧
        (seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId).returnProgramId = q.returnProgramId := ⟨by simp [seen], rfl, rfl, rfl, rfl⟩
    generalize seen (regs.map (·.ev ρ)) (u.ev ρ) m q.returnData q.returnProgramId = G at facts hreg hread ⊢
    obtain ⟨f1, f2, f3, f4, f5⟩ := facts
    obtain ⟨gg, n1, n2, n3, -, n5, -, -, n8, n9, n10, -⟩ := hC.same h G { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } g (InStale s.st.stale) f1 K.psz hreg f2
      (by rw [f2]; exact hcu) f4 f5 (by rw [f3]; exact K.world.apart.same K.mem.lay) (by rw [f3]; exact K.world.fits.same K.mem.lay) (by rw [f3]; exact K.mem.symm) (by rw [f3]; exact hread) hs
    -- the units go back to their word
    have hWg : World L g.mem := K.world.same k11.lay
    have hown : L.own Y.units.toNat 8 = true := by
      unfold Lay.wf at hY; simp only [Bool.and_eq_true] at hY; exact hY.1.1
    obtain ⟨mm, hmm⟩ := writable_own (v := g.cu.toUInt64) (w := .b8) hWg hown
    have hJ1 : Jnl L Y m₀ es g.mem := hJ.change hY k11 hW (hC.fixed h { q with cu := (u.ev ρ).toInt64, pc := s.st.pc + 1 } g K.psz (.inl hs))
    have hJ2 : Jnl L Y m₀ es mm := by
      refine hJ1.change hY (store_rel hmm) (fun x hx => ⟨?_, .inl (Lims.own_addr hown hx.1 (by omega))⟩) fun ix hx => store_fixed hmm hx
      have := (clear_sound (ρ := ρ) K.bnds h7).2
      rw [eY] at this
      omega
    rw [hmm]
    dsimp only
    split at h11
    · rename_i r hr'
      refine .inr ⟨{ g with mem := mm, cu := q.cu - 1 }, gg, r, rfl, by omega, n1, hr', n8.symm, n9.symm, ?_⟩
      have ucell : mm.load .b8 Y.units = some g.cu.toUInt64 := by
        have := load_after_self hmm
        rwa [and_top_of_le (by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (UInt64.toNat_lt _))] at this
      rw [List.any_eq_true] at h6
      obtain ⟨t, ht', hin⟩ := h6
      rw [decide_eq_true_eq] at hin
      have R := qafter_rel (Y := Y) (C := C) (h := h) (v := gg.regs[0]!) (u := gg.cu.toUInt64) (gm := gg.mem) (q' := { g with mem := mm, cu := q.cu - 1 }) K k2 n3.symm k4 k6 k7
        (n10.symm.store_left hmm fun i hi => ⟨t, ht', by omega, by omega⟩)
        (by
          have a1 : MemRel (fun x => InParts q.regs q.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) g.mem q.mem := k11.mono fun x hx => .inl hx
          exact a1.store_left hmm fun i hi => .inr ⟨by omega, by omega⟩)
        (by rw [n5]; exact ucell)
      have hg2 : Grows ρ ((ρ.push gg.regs[0]!).push gg.cu.toUInt64) := grows_push2
      refine qentails_sound hY (hA j r hr') h11 ⟨R, (hg2 _ hr.top).1, es, hJ2, by rw [show (s.after Y C h).top = s.top from rfl, (hg2 _ hr.top).2]; exact ht, fun b hb => ?_⟩
      obtain ⟨b1, b2⟩ := hl b hb
      exact ⟨(hg2 _ b1).1, by rw [(hg2 _ b1).2]; exact b2⟩
    · cases h11

end
end Trjitt.Decompile.Kind
