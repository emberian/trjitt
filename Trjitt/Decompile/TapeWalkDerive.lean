-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeWalkCall

/-!
# Derivations in the code of paths

`deriveStep_sound`: a call of the system for an address gives the values of its nodes, or the run ends with 0.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert SvmSyscalls

theorem goes_syscall {Q : VerifiedProgram} {sys : SyscallHandler} {s : VmState} {P : VmState → Prop} {x : UInt32} (hi : Q.insns[s.pc]! = some (.callSyscall x))
    (h1 : ∀ t, sys x (jumped s (s.pc + 1)) = .cont t → P t) (h2 : ∀ c t, sys x (jumped s (s.pc + 1)) = .halt c t → c ≠ .ok) : Goes Q sys s P :=
  Goes.of_step fun a b => by
    cases e : sys x (jumped s (s.pc + 1)) with
    | cont t => 
      refine .inr ⟨t, ?_, h1 t e⟩
      unfold stepInsn; rw [ite_eq_right a, ite_eq_right b, hi]
      show (match sys x (jumped s (s.pc + 1)) with | .cont st' => StepOutcome.cont st' | .halt c st' => .halt c { st' with pc := s.pc }) = _
      rw [e]
    | halt c t => 
      refine .inl ⟨c, { t with pc := s.pc }, ?_, h2 c t e⟩
      unfold stepInsn; rw [ite_eq_right a, ite_eq_right b, hi]
      show (match sys x (jumped s (s.pc + 1)) with | .cont st' => StepOutcome.cont st' | .halt c st' => .halt c { st' with pc := s.pc }) = _
      rw [e]

/-- Whatever a derivation answers, the machine is as sane as before and stands where it stood. -/
theorem derive_any {sys : SyscallHandler} (hD : Derives sys) {s t : VmState} (h : Sane s) {x : UInt32} (hx : x = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ x = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS)
    (he : sys x s = .cont t) : Sane t ∧ t.pc = s.pc ∧ t.frames = s.frames := by
  obtain ⟨c, rfl, -, -⟩ := hD.is
  have he : handlePdaSyscall c x s = .cont t := by rcases hx with rfl | rfl <;> exact he
  have wr : ∀ {u : VmState} {a : UInt64} {b : ByteArray} {r : UInt64}, Sane u → sysvarWrite c u a b r = .cont t → Sane t ∧ t.pc = u.pc ∧ t.frames = u.frames := fun {u a b r} hu hw => by
    unfold sysvarWrite at hw
    split at hw
    · cases hw
    · rename_i m hm
      cases hw
      obtain ⟨⟨l1, l2, l3, -⟩, -⟩ := memLayoutEq_writeGuestSlice hm
      exact ⟨⟨setReg_size _ _ (show 11 ≤ u.regs.size from hu.regs), l1.symm.trans hu.base, l2.symm.trans hu.size, l3.symm.trans hu.wr⟩, rfl, rfl⟩
  unfold handlePdaSyscall at he
  split at he
  · split at he
    · cases he
    · split at he
      · cases he
      · rename_i u hu
        obtain ⟨k, rfl⟩ := consume_same hu
        dsimp only at he
        split at he <;> exact wr (u := { s with cu := k }) ⟨h.regs, h.base, h.size, h.wr⟩ he
  · split at he
    · split at he
      · cases he
      · split at he
        · split at he
          · cases he
          · rename_i u hu
            obtain ⟨k, rfl⟩ := consume_same hu
            exact wr (u := { s with cu := k }) ⟨h.regs, h.base, h.size, h.wr⟩ he
        · split at he
          · cases he
          · rename_i u hu
            obtain ⟨k, rfl⟩ := consume_same hu
            split at he
            · cases he
            split at he
            · cases he
            · rename_i m hm
              obtain ⟨⟨l1, l2, l3, -⟩, -⟩ := memLayoutEq_writeGuestSlice hm
              exact wr (u := { s with cu := k, mem := m }) ⟨h.regs, l1.symm.trans h.base, l2.symm.trans h.size, l3.symm.trans h.wr⟩ he
    · cases he

section
variable {G : Ground} {Ps : Array Prog} {Q : VerifiedProgram} {D : Dag} {C : PathCode} {M : Mem} {T : Nat → UInt64} {sys : SyscallHandler} {σ σ' : SSt} {s : VmState}

/-- What the places hold behind a derivation. -/
def afterDerive (D : Dag) (σ : SSt) (i ow bw : Nat) (rs : List Nat) (find : Bool) : SSt :=
  let σ := (List.range 4).foldl (fun (σ : SSt) k => σ.setWord (ow + k) (some (.v (D.nc + rs.getD k 0)))) (σ.set 0 (some (.lit 0)))
  if find then σ.setWord bw (some (.v (D.nc + i))) else σ

/-- What `deriveStep` has looked at. -/
structure DeriveNotes (Q : VerifiedProgram) (D : Dag) (C : PathCode) (pc : Nat) (σ : SSt) (i sw tw ow bw : Nat) (rs : List Nat) (c : CallSpec) (find : Bool) (n : Nat) : Prop where
  node : i < D.nds.size ∧ D.nds[i]! = .call c
  derive : c.derive = some (find, n)
  code : Q.insns[pc]! = some (.callSyscall (if find then SYS_SOL_TRY_FIND_PROGRAM_ADDRESS else SYS_SOL_CREATE_PROGRAM_ADDRESS)) ∧ ∃ off, Q.insns[pc + 1]! = some (.jcc64Imm .ne 0 off 0) ∧ jumpTargetPc (pc + 1) off = C.fail
  outs : c.outs.size = 4
  fits : n + 32 ≤ 8 * c.ins.size ∧ (n + 31) / 32 ≤ 15 ∧ 0 < n ∧ sw + c.ins.size ≤ 512 ∧ tw + 2 * ((n + 31) / 32) ≤ 512 ∧ ow + 4 ≤ 512 ∧ bw < 512 ∧ (bw < ow ∨ ow + 4 ≤ bw)
  seeds : ∀ k, k < c.ins.size → ∃ x, σ.word (sw + k) = some x ∧ isRef D c.ins[k]!.2.2 x = true
  table : ∀ k, k < (n + 31) / 32 → σ.word (tw + 2 * k) = some (.lit (0x200000000 + (C.base + (8 * sw + 32 * k)).toUInt64)) ∧ σ.word (tw + 2 * k + 1) = some (.lit (min 32 (n - 32 * k)).toUInt64)
  regs : σ.reg 1 = some (.lit (0x200000000 + (C.base + 8 * tw).toUInt64)) ∧ σ.reg 2 = some (.lit ((n + 31) / 32).toUInt64) ∧ σ.reg 3 = some (.lit (0x200000000 + (C.base + (8 * sw + n)).toUInt64)) ∧
    σ.reg 4 = some (.lit (0x200000000 + (C.base + 8 * ow).toUInt64))
  bump : find = true → σ.reg 5 = some (.lit (0x200000000 + (C.base + 8 * bw).toUInt64)) ∧ σ.word bw = some (.lit 0)
  res : resultsAre D i rs 4 = true

theorem slicesOf_get {n k : Nat} (h : k < (n + 31) / 32) : (slicesOf n)[k]! = (32 * k, min 32 (n - 32 * k)) := by
  unfold slicesOf
  rw [getElem!_pos _ _ (by simpa using h)]
  simp

theorem deriveStep_notes {pc i sw tw ow bw : Nat} {rs : List Nat} (hc : deriveStep Q D C pc σ i sw tw ow bw rs = some σ') :
    ∃ c find n, DeriveNotes Q D C pc σ i sw tw ow bw rs c find n ∧ σ' = afterDerive D σ i ow bw rs find := by
  unfold deriveStep at hc
  dsimp only at hc
  split at hc
  · rename_i c x off hn hi1 hi2
    split at hc
    · nomatch hc
    · rename_i find n hd
      generalize hX : (if find then SYS_SOL_TRY_FIND_PROGRAM_ADDRESS else SYS_SOL_CREATE_PROGRAM_ADDRESS) = X at hc
      split at hc
      · rename_i hh
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20⟩ := hh
        have hl : (slicesOf n).length = (n + 31) / 32 := by simp [slicesOf]
        rw [hl] at c6 c9 c14 c16
        rw [c2, ← hX] at hi1
        refine ⟨c, find, n, ⟨⟨c1, hn⟩, hd, ⟨hi1, off, hi2, c3⟩, c4, ⟨c5, c6, c7, c8, c9, c10, c11, c12⟩, fun k hk => ?_, fun k hk => ?_, ⟨c15, c16, c17, c18⟩, c19, c20⟩, (Option.some.inj hc).symm⟩
        · rw [List.all_eq_true] at c13
          have := c13 k (by simpa using hk)
          split at this
          · rename_i x hx; exact ⟨x, hx, this⟩
          · cases this
        · rw [List.all_eq_true] at c14
          have := c14 k (by simpa using hk)
          rw [slicesOf_get hk] at this
          simpa using this
      · nomatch hc
  · nomatch hc


theorem lit_at {base o : Nat} (h : base + o < 0x100000000) : ((0x200000000 : UInt64) + (base + o).toUInt64).toNat = stackAt + (base + o) := by
  rw [UInt64.toNat_add, nat_word (by omega), show (0x200000000 : UInt64).toNat = 0x200000000 from rfl, stackAt_eq]; omega

/-- The four words of an address. -/
theorem hash_word {S : Mem} {o : Nat} {a : ByteArray} (h : ∀ j, j < 32 → S (o + j) = a.get! j) {k : Nat} (hk : k < 4) : readM S (o + 8 * k) .b8 = (hashWords a).getD k 0 := by
  have e : (hashWords a).getD k 0 = readM (fun j => a.get! j) (8 * k) .b8 := by unfold hashWords; simp [Array.getD_eq_getD_getElem?, hk]
  rw [e]
  exact WordIs.eq (WordIs.trans_bytes (readM_is S _ .b8) fun i hi => by rw [bytes_b8] at hi; rw [Nat.add_assoc]; exact h _ (by omega)) (readM_is _ _ .b8)

theorem after_derive_regs {i ow bw : Nat} {rs : List Nat} {find : Bool} : (afterDerive D σ i ow bw rs find).regs = (σ.set 0 (some (.lit 0))).regs := by
  unfold afterDerive; cases find <;> rfl

theorem after_derive_word {i ow bw : Nat} {rs : List Nat} {find : Bool} {j : Nat} {y : Sx} (h : (afterDerive D σ i ow bw rs find).word j = some y) :
    (find = true ∧ j = bw ∧ y = .v (D.nc + i)) ∨ (∃ k, k < 4 ∧ j = ow + k ∧ y = .v (D.nc + rs.getD k 0)) ∨ ((find = true → j ≠ bw) ∧ (∀ k, k < 4 → j ≠ ow + k) ∧ σ.word j = some y) := by
  have four : ∀ {y}, ((List.range 4).foldl (fun (σ : SSt) k => σ.setWord (ow + k) (some (.v (D.nc + rs.getD k 0)))) (σ.set 0 (some (.lit 0)))).word j = some y →
      (∃ k, k < 4 ∧ j = ow + k ∧ y = .v (D.nc + rs.getD k 0)) ∨ ((∀ k, k < 4 → j ≠ ow + k) ∧ σ.word j = some y) := fun {y} h => by
    have e : List.range 4 = [0, 1, 2, 3] := rfl
    rw [e] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    rcases word_set h with ⟨e, q⟩ | ⟨n3, h⟩
    · exact .inl ⟨3, by omega, e, (Option.some.inj q).symm⟩
    rcases word_set h with ⟨e, q⟩ | ⟨n2, h⟩
    · exact .inl ⟨2, by omega, e, (Option.some.inj q).symm⟩
    rcases word_set h with ⟨e, q⟩ | ⟨n1, h⟩
    · exact .inl ⟨1, by omega, e, (Option.some.inj q).symm⟩
    rcases word_set h with ⟨e, q⟩ | ⟨n0, h⟩
    · exact .inl ⟨0, by omega, e, (Option.some.inj q).symm⟩
    exact .inr ⟨fun k hk => by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption, h⟩
  unfold afterDerive at h
  dsimp only at h
  cases find with
  | false => rw [ite_eq_right (by decide)] at h; exact (four h).elim (fun h => .inr (.inl h)) fun h => .inr (.inr ⟨fun e => (by cases e), h.1, h.2⟩)
  | true =>
    rw [ite_eq_left rfl] at h
    rcases word_set h with ⟨e, q⟩ | ⟨n, h⟩
    · exact .inl ⟨rfl, e, (Option.some.inj q).symm⟩
    · exact (four h).elim (fun h => .inr (.inl h)) fun h => .inr (.inr ⟨fun _ => n, h.1, h.2⟩)

/-- What the call gave, and what the graph says of it. -/
theorem deriveStep_sound (hS : Sound Ps Q C G) (hD : Derives sys) (hV : Values Ps D M T) (h : Holds G M T σ s) {i sw tw ow bw : Nat} {rs : List Nat} (hc : deriveStep Q D C s.pc σ i sw tw ow bw rs = some σ')
    {m : Nat} {sF : VmState} (he : Ends Q sys m s sF) :
    sF.getReg 0 = 0 ∨ ∃ m' t, m' < m ∧ Ends Q sys m' t sF ∧ t.pc = s.pc + 2 ∧ Holds G M T σ' t ∧ (Fact.called i).Holds Ps D T := by
  obtain ⟨c, find, n, N, rfl⟩ := deriveStep_notes hc
  obtain ⟨hb, hb2⟩ := hS.base
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := N.fits
  obtain ⟨hi1, off, hi2, hj⟩ := N.code
  have hroom := h.room
  generalize hx : (if find then SYS_SOL_TRY_FIND_PROGRAM_ADDRESS else SYS_SOL_CREATE_PROGRAM_ADDRESS) = x at hi1
  have hx' : x = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ x = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS := by cases find <;> simp at hx <;> simp [hx]
  obtain ⟨m1, t1, rfl, hsys, e1⟩ := he.goes (goes_syscall (P := fun t => sys x (jumped s (s.pc + 1)) = .cont t) hi1 (fun t ht => ht) fun c t ht => derive_notOk hD hx' ht)
  have js := jumped_sane (pc := s.pc + 1) h.sane
  obtain ⟨z1, z2, z3⟩ := derive_any hD js hx' hsys
  obtain ⟨m2, t2, rfl, rfl, e2⟩ := e1.goes (goes_jcc64Imm (P := fun t => t = _) (by rw [z2]; exact hi2) rfl)
  have fr : t1.frames = G.fr := z3.trans h.frames
  have hev : evalJcc64 .ne (t1.getReg 0) (sext32To64 0) = (t1.getReg 0 != 0) := rfl
  rw [hev] at e2
  by_cases h0 : t1.getReg 0 = 0
  · right
    rw [h0, ite_eq_right (by decide)] at e2
    -- where things lie
    have w : ∀ j x, σ.word j = some x → readM (stk (jumped s (s.pc + 1))) (G.base + 8 * j) .b8 = x.eval M T := fun j x hj => (h.frame j x hj).2
    have rg : ∀ q x, σ.reg q = some x → (jumped s (s.pc + 1)).getReg q = x.eval M T := fun q x hq => h.regs q x hq
    obtain ⟨r1, r2, r3, r4⟩ := N.regs
    rw [hb] at r1 r3 r4
    have small : ∀ o, o ≤ 4096 → G.base + o < 0x100000000 := fun o ho => by omega
    have hs : stackLen = 262144 := by unfold stackLen; rfl
    have q1 : ((jumped s (s.pc + 1)).getReg 1).toNat = stackAt + (G.base + 8 * tw) := by rw [rg _ _ r1]; exact lit_at (small _ (by omega))
    have q2 : ((jumped s (s.pc + 1)).getReg 2).toNat = (n + 31) / 32 := by rw [rg _ _ r2]; exact small_word (by omega)
    have q3 : ((jumped s (s.pc + 1)).getReg 3).toNat = stackAt + (G.base + 8 * sw + n) := by rw [rg _ _ r3]; exact (lit_at (small _ (by omega))).trans (by omega)
    have q4 : ((jumped s (s.pc + 1)).getReg 4).toNat = stackAt + (G.base + 8 * ow) := by rw [rg _ _ r4]; exact lit_at (small _ (by omega))
    have ht : ∀ j, j < (n + 31) / 32 → (readM (stk (jumped s (s.pc + 1))) (G.base + 8 * tw + 16 * j) .b8).toNat = stackAt + (G.base + 8 * sw + 32 * j) ∧
        (readM (stk (jumped s (s.pc + 1))) (G.base + 8 * tw + 16 * j + 8) .b8).toNat = min 32 (n - 32 * j) := fun j hj => by
      obtain ⟨g1, g2⟩ := N.table j hj
      rw [hb] at g1
      rw [show G.base + 8 * tw + 16 * j = G.base + 8 * (tw + 2 * j) by omega, show G.base + 8 * (tw + 2 * j) + 8 = G.base + 8 * (tw + 2 * j + 1) by omega, w _ _ g1, w _ _ g2]
      exact ⟨(lit_at (small _ (by omega))).trans (by omega), small_word (by omega)⟩
    -- the words of the seeds
    have hw : bytesAt (stk (jumped s (s.pc + 1))) (G.base + 8 * sw) (8 * (c.ins.map fun q => T q.2.2).size) = wordsBytes (c.ins.map fun q => T q.2.2) := bytesAt_words fun k hk => by
      have hk' : k < c.ins.size := by simpa using hk
      obtain ⟨x, hx1, hx2⟩ := N.seeds k hk'
      rw [show G.base + 8 * sw + 8 * k = G.base + 8 * (sw + k) by omega, w _ _ hx1, isRef_sound hV hx2, getElem!_pos c.ins k hk']
      simp [Array.getD_eq_getD_getElem?, hk']
    have hsz : (c.ins.map fun q => T q.2.2).size = c.ins.size := by simp
    rw [hsz] at hw
    have p1 : (wordsBytes (c.ins.map fun q => T q.2.2)).extract 0 n = bytesAt (stk (jumped s (s.pc + 1))) (G.base + 8 * sw) n := by rw [← hw, bytesAt_extract _ _ _ _ _ (by omega) (by omega)]; rfl
    have p2 : (wordsBytes (c.ins.map fun q => T q.2.2)).extract n (n + 32) = bytesAt (stk (jumped s (s.pc + 1))) (G.base + 8 * sw + n) 32 := by
      rw [← hw, bytesAt_extract _ _ _ _ _ (by omega) (by omega), Nat.add_sub_cancel_left]
    -- the machine and the graph agree on what was derived
    have key : ∃ a bmp u, Derived (jumped s (s.pc + 1)) t1 (G.base + 8 * ow) (if find then G.base + 8 * bw else 0) find a bmp ∧ callVal Ps T c = some (u, bmp.toUInt64, hashWords a) := by
      have hv : callVal Ps T c = deriveWords find n (c.ins.map fun q => T q.2.2) := by unfold callVal CallSpec.eval; rw [N.derive]
      cases find with
      | false =>
        have hx : x = SYS_SOL_CREATE_PROGRAM_ADDRESS := hx.symm
        subst hx
        obtain ⟨g1, g2⟩ := create_cont hD js f3 (by omega) rfl (by omega) f2 q1 q2 q3 q4 (by omega) ht hsys h0
        refine ⟨_, 0, pdaUnits.toNat, g2, ?_⟩
        rw [hv]
        unfold deriveWords
        dsimp only
        rw [ite_eq_right (by decide), p1, p2, ite_eq_left ⟨by unfold addressHash; exact sha256_32 _, g1⟩]; rfl
      | true =>
        have hx : x = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS := hx.symm
        subst hx
        have r5 := (N.bump rfl).1
        rw [hb] at r5
        have q5 : ((jumped s (s.pc + 1)).getReg 5).toNat = stackAt + (G.base + 8 * bw) := by rw [rg _ _ r5]; exact lit_at (small _ (by omega))
        obtain ⟨k, a, g1, g2, g3, g4⟩ := find_cont hD js f3 (by omega) rfl (by omega) f2 q1 q2 q3 q4 (by omega) q5 (by omega) (by omega) ht hsys h0
        refine ⟨a, _, pdaUnits.toNat * (k + 1), g4, ?_⟩
        rw [hv]
        unfold deriveWords
        dsimp only
        rw [ite_eq_left rfl, p1, p2, g1]
        dsimp only
        rw [ite_eq_left ⟨g2, g3⟩]
        have e : (255 - k).toUInt64 = ((255 - k).toUInt8).toUInt64 := by
          apply UInt64.toNat.inj
          have : ((255 - k).toUInt8).toNat = (255 - k) % 256 := rfl
          rw [small_word (by omega), UInt8.toNat_toUInt64, this, Nat.mod_eq_of_lt (by omega)]
        rw [e]
    obtain ⟨a, bmp, u, g, hval⟩ := key
    obtain ⟨n1, n2⟩ := N.node
    refine ⟨m2, _, by omega, e2, by show t1.pc + 1 = _; rw [z2]; rfl, ?_, c, _, n2, hval⟩
    have mem : ∀ j, (j < G.base + 8 * ow ∨ G.base + 8 * ow + 32 ≤ j) → (find = true → j ≠ G.base + 8 * bw) → stk t1 j = stk s j := fun j h1 h2 => by
      rw [g.mem, ite_eq_right (by omega), ite_eq_right]
      · rfl
      · rintro ⟨h3, h4⟩; rw [h3, ite_eq_left rfl] at h4; exact h2 h3 h4
    have same : ∀ o w', (o + w'.bytes.toNat ≤ G.base + 8 * ow ∨ G.base + 8 * ow + 32 ≤ o) → (find = true → o + w'.bytes.toNat ≤ G.base + 8 * bw ∨ G.base + 8 * bw < o) → readM (stk t1) o w' = readM (stk s) o w' := fun o w' h1 h2 =>
      WordIs.eq (WordIs.trans_bytes (readM_is _ o w') fun j hj => mem _ (by omega) fun hf => by have := h2 hf; omega) (readM_is _ o w')
    refine ⟨jumped_sane z1, h.room, by rw [after_derive_regs]; simp [SSt.set, h.sregs], fun q y hy => ?_, ?_, fr, fun j y hy => ?_, fun e he => ?_, ?_⟩
    · rw [reg_regs after_derive_regs, sreg_set h.sregs (by decide)] at hy
      show t1.getReg q = _
      split at hy
      · rename_i e; subst e; cases hy; exact h0
      · rename_i e; rw [g.regs q e]; exact h.regs q y hy
    · show t1.getReg 10 = _; rw [g.regs 10 (by decide)]; exact h.r10
    · show j < 512 ∧ readM (stk t1) (G.base + 8 * j) .b8 = _
      rcases after_derive_word hy with ⟨hf, ej, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨j1, j2, hy⟩
      · -- the bump, in a word that was 0
        subst hf
        rw [ej]
        refine ⟨f7, ?_⟩
        show _ = T (D.nc + i)
        rw [call_val hV n1 n2 hval]
        have z := (h.frame _ _ (N.bump rfl).2).2
        refine WordIs.eq (n := 1) (b := fun _ => bmp) (fun j hj => ?_) (fun j hj => ?_)
        · rw [readM_is _ _ .b8 j hj, ite_eq_left (show j < MemWidth.b8.bytes.toNat from hj)]
          dsimp only
          by_cases hj0 : j = 0
          · subst hj0; rw [g.mem, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]; rfl
          · rw [ite_eq_right (by omega), mem _ (by omega) (fun _ => by omega)]
            have := readM_is (stk s) (G.base + 8 * bw) .b8 j hj
            rw [z, ite_eq_left (show j < MemWidth.b8.bytes.toNat from hj)] at this
            exact this.symm.trans (byteOf_zero j)
        · rw [byteOf_byte _ hj]
          by_cases hj0 : j = 0
          · subst hj0; rfl
          · rw [ite_eq_right hj0, ite_eq_right (by omega)]
      · refine ⟨by omega, ?_⟩
        show _ = T (D.nc + rs.getD k 0)
        obtain ⟨v1, v2⟩ := resultsAre_get N.res hk
        rw [res_val hV v1 v2 n2 hval, ite_eq_left (by rw [N.outs]; exact hk), show G.base + 8 * (ow + k) = G.base + 8 * ow + 8 * k by omega]
        exact hash_word (fun j hj => by rw [g.mem, ite_eq_left (by omega), Nat.add_sub_cancel_left]) hk
      · obtain ⟨g1, g2⟩ := h.frame j y hy
        refine ⟨g1, (same _ .b8 ?_ fun hf => ?_).trans g2⟩ <;> rw [bytes_b8]
        · have a0 := j2 0 (by omega); have a1 := j2 1 (by omega); have a2 := j2 2 (by omega); have a3 := j2 3 (by omega); omega
        · have := j1 hf; omega
    · have he : e ∈ σ.cells := by
        have : (afterDerive D σ i ow bw rs find).cells = σ.cells := by unfold afterDerive; cases find <;> rfl
        rwa [this] at he
      obtain ⟨g1, g2, g3⟩ := h.cells e he
      have := width_pos e.2.1
      exact ⟨g1, g2, (same _ _ (by omega) fun _ => by omega).trans g3⟩
    · exact (g.rest G.m0.stack).trans h.rest
  · left
    rw [bne_iff_ne.mpr h0, ite_eq_left rfl] at e2
    refine gave_up hS (jumped_sane z1) ?_ fr e2
    show jumpTargetPc t1.pc off = _
    rw [z2]; exact hj

#trjitt_verify_axioms deriveStep_sound

end
end Trjitt.Decompile.TapeCode
