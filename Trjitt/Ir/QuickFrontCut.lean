import Trjitt.Ir.QuickFrontModel
import Trjitt.Ir.OpHeadsPasses
import Trjitt.Backend.X64LazySound

/-! # `cut` starts the blocks that `splitBlocks` starts -/
namespace Trjitt.Ir.QuickFront.Calls
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

open_private Trjitt.Ir.FastFrontend.liftSlotsLoop_leader_test from Trjitt.Ir.FastFrontend

/-! ## What the second pass of the verifier marks -/

/-- Where control goes from the instruction `i` at `q`, as far as it lies in the text. -/
def goes (q : Nat) : Insn → List Nat
  | .ja off => [jumpTargetPc q off, q + 1]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => [jumpTargetPc q off, q + 1]
  | .callImm t => [t, q + 1]
  | .callSyscall _ | .callReg _ | .exit => [q + 1]
  | _ => []

private theorem set_mono {l : Array Bool} {t j : Nat} (h : l[j]! = true) : (l.set! t true)[j]! = true := by
  by_cases e : t = j
  · subst e
    by_cases hs : t < l.size
    · exact getElem_bang_set_bang_self _ _ _ hs
    · rw [getElem!_neg l t hs] at h; cases h
  · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact h

private theorem set_if {l : Array Bool} {n i j : Nat} (h : l[j]! = true) : (if i < n then l.set! i true else l : Array Bool)[j]! = true := by
  split
  · exact set_mono h
  · exact h

private theorem step_marks {n : Nat} {insns : _} {q : Nat} {l l' : Array Bool} {perm : Bool} (hs : l.size = n)
    (h : verifyMarkLeadersStepWithMode n insns q l perm = .ok l') :
    l'.size = n ∧ (∀ j : Nat, l[j]! = true → l'[j]! = true) ∧ ∀ insn, insns[q]! = some insn → ∀ t ∈ goes q insn, t < n → l'[t]! = true := by
  have size : ∀ (a : Array Bool) i, a.size = n → (if i < n then a.set! i true else a).size = n := fun a i ha => by
    split
    · rw [array_set_bang_size, ha]
    · exact ha
  have next : ∀ (a : Array Bool), a.size = n → ∀ t, t = q + 1 → t < n → (if q + 1 < n then a.set! (q + 1) true else a : Array Bool)[t]! = true := fun a ha t e ht => by
    subst e; rw [ite_eq_left ht]; exact getElem_bang_set_bang_self _ _ _ (by omega)
  unfold verifyMarkLeadersStepWithMode at h
  cases hi : insns[q]! with
  | none => rw [hi] at h; injection h with h; subst h; exact ⟨hs, fun _ h => h, fun _ h => by cases h⟩
  | some insn =>
    rw [hi] at h
    dsimp only at h
    have two : ∀ {tgt : Nat} {e : VerifyError → VerifyError} {x : Except VerifyError Unit},
        (match x with | .error e => .error e | .ok () => .ok (if q + 1 < n then (l.set! tgt true).set! (q + 1) true else l.set! tgt true)) = Except.ok l' →
        l'.size = n ∧ (∀ j : Nat, l[j]! = true → l'[j]! = true) ∧ ∀ t ∈ [tgt, q + 1], t < n → l'[t]! = true := fun {tgt e x} h => by
      cases x with
      | error => cases h
      | ok =>
        injection h with h; subst h
        have hs' : (l.set! tgt true).size = n := by rw [array_set_bang_size, hs]
        refine ⟨size _ _ hs', fun j hj => set_if (set_mono hj), fun t ht hn => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact set_if (getElem_bang_set_bang_self _ _ _ (by omega))
        · exact next _ hs' t (List.mem_singleton.mp ht) hn
    have one : Except.ok (ε := VerifyError) (if q + 1 < n then l.set! (q + 1) true else l) = .ok l' →
        l'.size = n ∧ (∀ j : Nat, l[j]! = true → l'[j]! = true) ∧ ∀ t ∈ [q + 1], t < n → l'[t]! = true := fun h => by
      injection h with h; subst h
      exact ⟨size _ _ hs, fun j hj => set_if hj, fun t ht hn => next _ hs t (List.mem_singleton.mp ht) hn⟩
    cases insn with
    | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
      obtain ⟨a, b, c⟩ := two (e := id) h
      exact ⟨a, b, fun _ e => by cases e; exact c⟩
    | callImm t =>
      dsimp only at h
      split at h
      · rename_i hp
        have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
        obtain ⟨a, b, c⟩ := one h
        refine ⟨a, b, fun _ e => ?_⟩
        cases e
        intro t' ht hn
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact c t' ht hn
      · obtain ⟨a, b, c⟩ := two (e := id) h
        exact ⟨a, b, fun _ e => by cases e; exact c⟩
    | callSyscall | callReg | exit =>
      obtain ⟨a, b, c⟩ := one h
      exact ⟨a, b, fun _ e => by cases e; exact c⟩
    | _ =>
      injection h with h; subst h
      exact ⟨hs, fun _ h => h, fun _ e => by cases e; intro t ht; cases ht⟩

private theorem loop_marks {n : Nat} {insns : _} {perm : Bool} : ∀ {rem i : Nat} {l l' : Array Bool}, l.size = n →
    verifyMarkLeadersLoopWithMode n insns perm rem i l = .ok l' →
    (∀ j : Nat, l[j]! = true → l'[j]! = true) ∧ ∀ q, i ≤ q → q < i + rem → ∀ insn, insns[q]! = some insn → ∀ t ∈ goes q insn, t < n → l'[t]! = true
  | 0, i, l, l', _, h => by injection h with h; subst h; exact ⟨fun _ h => h, fun _ _ _ => by omega⟩
  | rem + 1, i, l, l', hs, h => by
    unfold verifyMarkLeadersLoopWithMode at h
    split at h
    · cases h
    · rename_i m hm
      obtain ⟨a, b, c⟩ := step_marks hs hm
      obtain ⟨d, e⟩ := loop_marks a h
      refine ⟨fun j hj => d j (b j hj), fun q h1 h2 insn hi t ht hn => ?_⟩
      by_cases hq : q = i
      · subst hq; exact d t (c insn hi t ht hn)
      · exact e q (by omega) (by omega) insn hi t ht hn

/-- A slot that the first pass passes over holds the second word of an `lddw`. -/
private theorem decode_none {ver : Version} {text : ByteArray} {n : Nat} {perm : Bool} (hn : n = text.size / 8) :
    ∀ k pc (a r : _), n - pc ≤ k → a.size = n → verifyDecodeLoopWithMode ver text n pc a perm = .ok r →
      (∀ q : Nat, q < pc → a[q]! ≠ none → r[q]! ≠ none) ∧ ∀ q : Nat, pc ≤ q → q < n → r[q]! = none → text.get! (8 * q) = 0
  | k, pc, a, r, hk, ha, h => by
    rw [verifyDecodeLoopWithMode] at h
    split at h
    · rename_i hpc
      split at h
      · cases h
      rename_i insn hdec
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      cases k with
      | zero => omega
      | succ k =>
        have pos := insn.slots_pos
        obtain ⟨h1, h2⟩ := decode_none hn k (pc + insn.slots) _ r (by omega) (by rw [array_set_bang_size, ha]) h
        have self : (a.set! pc (some insn))[pc]! = some insn := getElem_bang_set_bang_self _ _ _ (by omega)
        refine ⟨fun q hq hne => h1 q (by omega) ?_, fun q hq hlt hr => ?_⟩
        · rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]; exact hne
        · by_cases e : q = pc
          · subst e; exact absurd hr (h1 q (by omega) (by rw [self]; exact fun h => by cases h))
          · by_cases hlt' : pc + insn.slots ≤ q
            · exact h2 q hlt' hlt hr
            · cases insn with
              | lddw d v =>
                have hs : (Insn.lddw d v).slots = 2 := rfl
                obtain rfl : q = pc + 1 := by omega
                obtain ⟨w, hw, h0⟩ := decode_lddw_parts hdec
                obtain ⟨w', hw', ho⟩ := Backend.X64Lazy.readRawWord_opc text (pc + 1) (by omega)
                rw [hw] at hw'; cases hw'
                rw [← ho, h0]
              | _ => exact absurd hlt' (by simp only [Insn.slots]; omega)
    · injection h with h; subst h
      exact ⟨fun _ _ h => h, fun q h1 h2 => by omega⟩

/-! ## A lifted program -/

/-- The three facts about a lifted program that the split needs. -/
theorem lifted_facts {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {entry : Nat} {p : PackedIrProg}
    (h : FastFrontend.verifyAndLiftPacked ver cfg T entry = .ok p) (hs : T.size / 8 + 1 < 2 ^ 32) :
    p.numSlots = T.size / 8 ∧ (∀ q, q < T.size / 8 → DirectEntries.agrees p q = true) ∧
    (∀ q, q < T.size / 8 → (p.getSlot q == .empty) = (opcT T q == 0)) ∧
    ∀ i, i < T.size / 8 → (Backend.Reach.directView p).isLeader i = p.isLeader i := by
  unfold FastFrontend.verifyAndLiftPacked at h
  cases hv : verifyProgramWithConfig ver T entry cfg with
  | error e => rw [hv] at h; cases h
  | ok prog =>
    rw [hv] at h
    have hP : liftVerifiedProgramWithRaw prog T = p := by injection h
    clear h
    have fits := verifyProgramWithConfig_liftExactRaw ver T entry cfg prog hv hs
    dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    rename_i hent
    cases hdec : verifyDecodeLoopWithMode ver T (T.size / 8) 0 (Array.replicate (T.size / 8) none) ver.staticSyscalls with
    | error e => rw [hdec] at hv; cases hv
    | ok insns =>
      rw [hdec] at hv; dsimp only at hv
      cases hmk : verifyMarkLeadersLoopWithMode (T.size / 8) insns ver.staticSyscalls (T.size / 8) 0
          (((Array.replicate (T.size / 8) false).set! 0 true).set! entry true) with
      | error e => rw [hmk] at hv; cases hv
      | ok leaders =>
        rw [hmk] at hv; injection hv with hp
        have e1 : prog.numSlots = T.size / 8 := by rw [← hp]
        have e2 : prog.insns = insns := by rw [← hp]
        have e3 : prog.isLeader = leaders := by rw [← hp]
        have e4 : prog.entryPc = entry := by rw [← hp]
        clear hp
        generalize p = P at hP ⊢
        have hslot : ∀ q, q < T.size / 8 → P.getSlot q = match insns[q]! with | none => .empty | some i => IrOpView.ofInsn i := fun q hq => by
          rw [← hP, liftVerifiedProgramWithRaw_getSlot prog T q (by omega), e2]
          cases insns[q]! <;> rfl
        have hlead : ∀ i, i < T.size / 8 → P.isLeader i = leaders[i]! := fun i hi => by
          rw [← hP]
          show (liftSlotsLoop prog prog.numSlots 0 _ _).2.test i = _
          rw [liftSlotsLoop_leader_test prog _ _ _ _ _ (by omega) (by show (zeroByteArray _).size = _; rw [zeroByteArray_size]), e3,
            ite_eq_left (by omega), FastFrontend.bitSet_test_empty]
          cases leaders[i]! <;> rfl
        have hsize : (((Array.replicate (T.size / 8) false).set! 0 true).set! entry true).size = T.size / 8 := by simp
        obtain ⟨m1, m2⟩ := loop_marks hsize hmk
        refine ⟨by rw [← hP]; exact e1, fun q hq => ?_, fun q hq => ?_, fun i hi => ?_⟩
        · unfold DirectEntries.agrees
          rw [hslot q hq]
          cases h : insns[q]! with
          | none => rfl
          | some insn =>
            dsimp only
            split
            · rfl
            · have : DirectEntries.decoded P q = .ok insn := by
                rw [← hP]; exact fits.rawMatches q insn (by omega) (by rw [e2]; exact h)
              rw [this]
              exact decide_eq_true rfl
        · rw [hslot q hq]
          cases h : insns[q]! with
          | none =>
            have : opcT T q = 0 := (decode_none rfl _ 0 _ _ (Nat.le_refl _) (by simp) hdec).2 q (Nat.zero_le _) hq h
            rw [this]; rfl
          | some insn =>
            have hd := fits.rawMatches q insn (by omega) (by rw [e2]; exact h)
            obtain ⟨w, hw, ho⟩ := Backend.X64Lazy.readRawWord_opc T q (by omega)
            have h1 : (IrOpView.ofInsn insn == .empty) = false := by
              cases he : (IrOpView.ofInsn insn == .empty)
              · rfl
              · exact absurd (eq_empty he) (ofInsn_ne_empty insn)
            have h2 : (opcT T q == 0) = false := by
              cases he : (opcT T q == 0)
              · rfl
              · obtain ⟨e, he⟩ := decode_opc_zero (ver := prog.version) (perm := prog.version.staticSyscalls) hw (ho.trans (eq_of_beq he))
                rw [he] at hd; cases hd
            rw [h2]; exact h1
        · have keep := Backend.Reach.directView_keeps P i
          have back : ∀ rem pc (bs : BitSet), (∀ j, j < T.size / 8 → bs.test j = true → leaders[j]! = true) →
              ∀ j, j < T.size / 8 → (Backend.Reach.markDirect P rem pc bs).test j = true → leaders[j]! = true := by
            intro rem
            induction rem with
            | zero => exact fun _ _ h => h
            | succ rem ih =>
              intro pc bs hb
              rw [Backend.Reach.markDirect]
              have hnum : P.numSlots = T.size / 8 := by rw [← hP]; exact e1
              split
              · exact hb
              · rename_i hpc
                have hpc : pc < T.size / 8 := by omega
                apply ih
                split
                · rename_i ht
                  rw [hslot pc hpc] at ht ⊢
                  cases hi : insns[pc]! with
                  | none => rw [hi] at ht; cases ht
                  | some insn =>
                    rw [hi] at ht
                    dsimp only at ht ⊢
                    have m := m2 pc (Nat.zero_le _) (by omega) insn hi
                    have add : ∀ (l : List Nat) (b : BitSet), (∀ t ∈ l, t < T.size / 8 → leaders[t]! = true) →
                        (∀ j, j < T.size / 8 → b.test j = true → leaders[j]! = true) →
                        ∀ j, j < T.size / 8 → (l.foldl BitSet.set b).test j = true → leaders[j]! = true := by
                      intro l
                      induction l with
                      | nil => exact fun _ _ h => h
                      | cons a l ihl =>
                        intro b hl hb
                        refine ihl _ (fun t ht => hl t (List.mem_cons_of_mem _ ht)) fun j hj h => ?_
                        rcases Backend.Reach.test_set_cases h with rfl | h
                        · exact hl j List.mem_cons_self hj
                        · exact hb j hj h
                    have both : ∀ j, j < T.size / 8 → (bs.set (pc + 1)).test j = true → (pc + 1 < T.size / 8 → leaders[pc + 1]! = true) → leaders[j]! = true :=
                      fun j hj h hx => by
                        rcases Backend.Reach.test_set_cases h with rfl | h
                        · exact hx hj
                        · exact hb j hj h
                    have hlast : pc + 1 < T.size / 8 → leaders[pc + 1]! = true := fun hx => m (pc + 1) (by
                      cases insn <;> first | (cases ht; done) | (simp [goes]; done)) hx
                    have stride : pc + (IrOpView.ofInsn insn).slotStride = pc + 1 := by cases insn <;> first | (cases ht; done) | rfl
                    rw [stride]
                    refine add _ _ (fun t hmem hlt => ?_) (fun j hj h => both j hj h hlast)
                    cases insn with
                    | ja off => exact m t (List.mem_cons.mpr (.inl (List.mem_singleton.mp hmem))) hlt
                    | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact m t hmem hlt
                    | callImm t' =>
                      have hfit := fits.callImmFits pc t' (by omega) (by rw [e2]; exact hi)
                      have ht' : t'.toUInt32.toNat = t' := Nat.mod_eq_of_lt hfit
                      have hmem : t ∈ (if P.getSlot t'.toUInt32.toNat == .empty then [pc + 1] else [t'.toUInt32.toNat, pc + 1]) := hmem
                      rw [ht'] at hmem
                      split at hmem
                      · exact m t (List.mem_cons_of_mem _ hmem) hlt
                      · exact m t hmem hlt
                    | callSyscall => exact m t hmem hlt
                    | callReg | exit => cases hmem
                    | _ => cases ht
                · exact hb
          have hset : ∀ j, j < T.size / 8 → (P.leaders.set P.entryPc).test j = true → leaders[j]! = true := fun j hj h => by
            rcases Backend.Reach.test_set_cases h with rfl | h
            · have : P.entryPc = entry := by rw [← hP]; exact e4
              rw [this]
              exact m1 entry (getElem_bang_set_bang_self _ _ _ (by simp; omega))
            · rw [← hlead j hj]; exact h
          have imp : (Backend.Reach.directView P).isLeader i = true → P.isLeader i = true := fun h => by
            rw [hlead i hi]; exact back _ _ _ hset i hi h
          cases h1 : (Backend.Reach.directView P).isLeader i <;> cases h2 : P.isLeader i
          · rfl
          · rw [keep h2] at h1; cases h1
          · rw [imp h1] at h2; cases h2
          · rfl

/-! ## The walk -/

theorem scan_all (p : PackedIrProg) : ∀ k pc bs, (∀ i, pc ≤ i → i < pc + k → DirectEntries.agrees p i = true) → (DirectEntries.scan p k pc bs).isSome = true
  | 0, _, _, _ => rfl
  | k + 1, pc, bs, h => by
    unfold DirectEntries.scan
    rw [ite_eq_left (h pc (Nat.le_refl _) (by omega))]
    exact scan_all p k (pc + 1) _ fun i h1 h2 => h i (by omega) (by omega)

theorem splitLong_same (p q : PackedIrProg) : ∀ k pc len bs any, (DirectEntries.splitLong p q k pc len bs any).2 = false →
    (DirectEntries.splitLong p q k pc len bs any).1 = bs ∧ any = false
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | k + 1, pc, len, bs, any, h => by
    unfold DirectEntries.splitLong at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact splitLong_same p q k _ _ _ _ h
    · rename_i hc; rw [ite_eq_right hc]
      split at h
      · exact absurd (splitLong_same p q k _ _ _ _ h).2 (by decide)
      · rename_i hc; rw [ite_eq_right hc]; exact splitLong_same p q k _ _ _ _ h

/-- `byteAt` and `bitAt` by number. -/
theorem byteAt_get {b : ByteArray} {i : UInt32} (h : i.toNat < b.size) : byteAt b i = b.get! i.toNat := by
  unfold byteAt; rw [dite_eq_left h, uget_eq_get!, u32_toUSize_toNat]

theorem bitAt_test (nb : Nat) (b : ByteArray) (i : UInt32) : bitAt b i = (⟨nb, b⟩ : BitSet).test i.toNat := by
  rw [← testU32_eq]
  unfold bitAt testU32 byteAt
  have flip : ∀ x : UInt8, (x &&& 1 != 0) = (x &&& 1 == 1) := u8_all (by decide +kernel)
  show ((if h : (i >>> 3).toNat < b.size then _ else (0 : UInt8)) >>> (i &&& 7).toUInt8 &&& 1 != 0) = (if h : (i >>> 3).toNat < b.size then _ else false)
  split
  · exact flip _
  · rw [flip]
    exact u8_all (P := fun s => ((0 : UInt8) >>> s &&& 1 == 1) = false) (by decide +kernel) _

theorem opcOr_eq {T : ByteArray} {pc : UInt32} {n : Nat} (h : pc.toNat < n) (hn : n < 2 ^ 27) (ht : T.size = 8 * n) : opcOr T pc = opcT T pc.toNat := by
  have e : (pc <<< 3).toNat = 8 * pc.toNat := shl3 (by omega)
  show byteAt T (pc <<< 3) = _
  rw [byteAt_get (by omega), e]; rfl

private theorem cut_eq (p q : PackedIrProg) (T : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 25) (ht : T.size = 8 * n.toNat) (base : BitSet)
    (hq : ∀ i, i < n.toNat → q.isLeader i = base.test i) (he : ∀ i, i < n.toNat → Backend.Reach.emptySlotFast p i = (opcT T i == 0)) (nb : Nat) :
    ∀ rem (pc len : UInt32) (b : ByteArray) (any : Bool), n.toNat - pc.toNat = rem → len.toNat ≤ pc.toNat + 1 →
      (∀ i, pc.toNat ≤ i → (⟨nb, b⟩ : BitSet).test i = base.test i) →
      (DirectEntries.splitLong p q rem pc.toNat len.toNat ⟨nb, b⟩ any).1 = ⟨nb, cut T n pc len b⟩
  | 0, pc, len, b, any, hr, _, _ => by
    rw [cut, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, pc, len, b, any, hr, hl, hb => by
    have hlt : pc.toNat < n.toNat := by omega
    have h1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
    have ih := fun len b any => cut_eq p q T n hn ht base hq he nb rem (pc + 1) len b any (by omega)
    rw [h1] at ih
    rw [cut, dite_eq_left (UInt32.lt_iff_toNat_lt.mpr hlt)]
    unfold DirectEntries.splitLong
    rw [hq _ hlt, he _ hlt, ← hb _ (Nat.le_refl _), ← bitAt_test, opcOr_eq hlt (by omega) ht]
    have hc : (decide (len.toNat ≥ DirectEntries.maxBlock - 1) && !(opcT T pc.toNat == 0)) = (decide (len ≥ 1023) && opcT T pc.toNat != 0) := by
      have : decide (len.toNat ≥ DirectEntries.maxBlock - 1) = decide (len ≥ 1023) := by
        rw [decide_eq_decide]; exact (UInt32.le_iff_toNat_le (a := 1023) (b := len)).symm
      rw [this]; rfl
    rw [hc]
    split
    · exact ih 1 b any (by show 1 ≤ _; omega) fun i hi => hb i (by omega)
    · split
      · have : (⟨nb, b⟩ : BitSet).set pc.toNat = ⟨nb, orBit b pc⟩ := (setU32_eq nb b pc).symm
        rw [this]
        refine ih 1 _ true (by show 1 ≤ _; omega) fun i hi => ?_
        rw [← this, BitSet.test_set_ne _ _ _ (by omega)]
        exact hb i (by omega)
      · have hl1 : (len + 1).toNat = len.toNat + 1 := u32_add_toNat (by show len.toNat + 1 < 2 ^ 32; omega)
        rw [← hl1]
        exact ih (len + 1) b any (by omega) fun i hi => hb i (by omega)

/-- The entry of a lifted program is a leader. -/
theorem verifyAndLift_entry {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {n entry : Nat} {lead barr : ByteArray} {fl : UInt32} {p : PackedIrProg}
    (h : Lifted ver cfg T n entry lead barr fl p) : p.leaders.test p.entryPc = true := by
  have hv := h.lifted
  unfold FastFrontend.verifyAndLiftPacked at hv
  cases hx : verifyProgramWithConfig ver T entry cfg with
  | error e => rw [hx] at hv; cases hv
  | ok prog =>
    rw [hx] at hv
    injection hv with hv
    rw [← hv]
    exact (verifyProgramWithConfig_liftWithRaw_wf ver T entry cfg prog hx).entryLead

theorem cut_split {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {n entry : Nat} {lead barr : ByteArray} {fl : UInt32} {p : PackedIrProg}
    (h : Lifted ver cfg T n entry lead barr fl p) :
    let L := if DirectEntries.allShortFast ⟨n, lead⟩ n then lead else cut T n.toUInt32 0 0 lead
    DirectEntries.splitSet p p.leaders = ⟨n, L⟩ ∧ L.size = lead.size ∧
      (∀ q, (⟨n, lead⟩ : BitSet).test q = true → (⟨n, L⟩ : BitSet).test q = true) ∧
      ∀ q < n, (⟨n, L⟩ : BitSet).test q = true → opcT T q ≠ 0 := by
  intro L
  have hn := h.small
  have ht := h.text
  have hsz : T.size / 8 = n := by omega
  obtain ⟨f1, f2, f3, f4⟩ := lifted_facts h.lifted (by omega)
  rw [hsz] at f1 f2 f3 f4
  obtain ⟨slots, hp, -, -⟩ := h.slab
  have hl : p.leaders = ⟨n, lead⟩ := by rw [hp]
  have he : p.entryPc = entry := by rw [hp]
  have hnn : n.toUInt32.toNat = n := toUInt32_toNat (by omega)
  let q := Backend.Reach.directView { p with leaders := p.leaders }
  have hq : ∀ i, i < n → q.isLeader i = p.leaders.test i := f4
  have hempty : ∀ i, i < n → Backend.Reach.emptySlotFast p i = (opcT T i == 0) := fun i hi => by rw [Backend.Reach.emptySlotFast_eq]; exact f3 i hi
  have hwalk : (DirectEntries.splitLong p q p.numSlots 0 0 p.leaders false).1 = ⟨n, L⟩ := by
    by_cases hs : DirectEntries.allShortFast ⟨n, lead⟩ n = true
    · have hL : L = lead := ite_eq_left hs
      rw [DirectEntries.allShortFast_eq] at hs
      rw [f1, DirectEntries.splitLong_short p q p.leaders (fun i hi => Backend.Reach.directView_keeps { p with leaders := p.leaders } i hi) n 0 0 0 _ _
        (Nat.le_refl _) (by rw [hl]; exact hs), hL, hl]
    · have hL : L = cut T n.toUInt32 0 0 lead := ite_eq_right hs
      have := cut_eq p q T n.toUInt32 (by omega) (by omega) p.leaders (by rw [hnn]; exact hq) (by rw [hnn]; exact hempty) n n 0 0 lead false
        (by rw [hnn]; rfl) (Nat.zero_le _) (fun i _ => by rw [hl])
      rw [hL, f1]
      rw [← hl] at this
      exact this
  have hset : DirectEntries.splitSet p p.leaders = ⟨n, L⟩ := by
    unfold DirectEntries.splitSet
    dsimp only
    have hs : (DirectEntries.scan p p.numSlots 0 (BitSet.empty p.numSlots)).isSome = true := scan_all p _ _ _ fun i _ hi => f2 i (by omega)
    have hw : (DirectEntries.splitLong p (Backend.Reach.directView { p with leaders := p.leaders }) p.numSlots 0 0 p.leaders false).1 = ⟨n, L⟩ := hwalk
    have hsame := (splitLong_same p (Backend.Reach.directView { p with leaders := p.leaders }) p.numSlots 0 0 p.leaders false)
    have hmono := (DirectEntries.splitLong_spec p (Backend.Reach.directView { p with leaders := p.leaders }) p.numSlots 0 0 p.leaders false).2.1
    rw [hs, Bool.and_true]
    split
    · exact hw
    · rename_i hc
      rw [← hw]
      cases ha : (DirectEntries.splitLong p (Backend.Reach.directView { p with leaders := p.leaders }) p.numSlots 0 0 p.leaders false).2 with
      | false => exact (hsame ha).1.symm
      | true =>
        rw [ha, Bool.true_and, hmono _ (verifyAndLift_entry h)] at hc
        exact absurd rfl hc
  have size := DirectEntries.splitSet_size p p.leaders
  rw [hset, hl] at size
  refine ⟨hset, size, fun q hq => ?_, fun q hq ht => ?_⟩
  · rw [← hset]; exact DirectEntries.splitSet_mono p _ (by rw [hl]; exact hq)
  · rcases DirectEntries.splitSet_new p p.leaders (by rw [hset]; exact ht) with h1 | ⟨-, h1⟩
    · exact h.leadOp q hq (by rw [← hl]; exact h1)
    · rw [f3 q hq] at h1
      exact fun e => by rw [e] at h1; cases h1

#trjitt_verify_axioms cut_split

end Trjitt.Ir.QuickFront.Calls
