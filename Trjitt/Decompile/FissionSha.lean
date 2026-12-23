-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTapeSys
import Lean.Elab.Term

/-!
# `sol_sha256` of the built-in handler

The handler feeds the slices to the hash where they lie in the guest's memory. `sha_builtin`: what comes
out is `shaDigest` of the slices' bytes, for the units `shaUnits`.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-! Private definitions of `SvmSyscalls.lean`. -/
local elab "pushBytes%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushSliceBytes)
local elab "feedBlocks%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.sha256FeedBlocks)
local elab "wordAt32%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.readU32BE)

theorem pushBytes_congr {a b : ByteArray} : ∀ (n : Nat) (dst : ByteArray) (i j : Nat), (∀ k, k < n → a.get! (i + k) = b.get! (j + k)) →
    pushBytes% dst a i n = pushBytes% dst b j n
  | 0, _, _, _, _ => rfl
  | n + 1, dst, i, j, h => by
    show pushBytes% (dst.push (a.get! i)) a (i + 1) n = pushBytes% (dst.push (b.get! j)) b (j + 1) n
    rw [show a.get! i = b.get! j from h 0 (by omega)]
    exact pushBytes_congr n _ _ _ fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega, show j + (k + 1) = j + 1 + k by omega] at this

theorem loadW_congr {a b : ByteArray} {i j : Nat} (h : ∀ k, k < 64 → a.get! (i + k) = b.get! (j + k)) : ∀ (n m : Nat) (acc : Array UInt32), n + m = 16 →
    sha256Compress.loadW a i n m acc = sha256Compress.loadW b j n m acc
  | 0, _, _, _ => rfl
  | n + 1, m, acc, hm => by
    unfold sha256Compress.loadW
    have : wordAt32% a (i + m * 4) = wordAt32% b (j + m * 4) := by
      show ((a.get! _).toUInt32 <<< 24) ||| ((a.get! _).toUInt32 <<< 16) ||| ((a.get! _).toUInt32 <<< 8) ||| (a.get! _).toUInt32 =
        ((b.get! _).toUInt32 <<< 24) ||| ((b.get! _).toUInt32 <<< 16) ||| ((b.get! _).toUInt32 <<< 8) ||| (b.get! _).toUInt32
      have h0 := h (m * 4) (by omega); have h1 := h (m * 4 + 1) (by omega); have h2 := h (m * 4 + 2) (by omega); have h3 := h (m * 4 + 3) (by omega)
      simp only [Nat.add_assoc, h0, h1, h2, h3]
    rw [this]
    exact loadW_congr h n (m + 1) _ (by omega)

theorem compress_congr {a b : ByteArray} {i j : Nat} (h : ∀ k, k < 64 → a.get! (i + k) = b.get! (j + k)) (st : Sha256Words) :
    sha256Compress st a i = sha256Compress st b j := by
  unfold sha256Compress
  rw [loadW_congr h 16 0 _ rfl]

theorem feedBlocks_congr {a b : ByteArray} : ∀ (n : Nat) (st : Sha256Words) (i j : Nat), (∀ k, k < 64 * n → a.get! (i + k) = b.get! (j + k)) →
    feedBlocks% st a i n = feedBlocks% st b j n
  | 0, _, _, _, _ => rfl
  | n + 1, st, i, j, h => by
    show feedBlocks% (sha256Compress st a i) a (i + 64) n = feedBlocks% (sha256Compress st b j) b (j + 64) n
    rw [compress_congr fun k hk => h k (by omega)]
    exact feedBlocks_congr n _ _ _ fun k hk => by
      have := h (64 + k) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

theorem update_congr {a b : ByteArray} {i j n : Nat} (h : ∀ k, k < n → a.get! (i + k) = b.get! (j + k)) (st : Sha256State) :
    sha256UpdateSlice st a i n = sha256UpdateSlice st b j n := by
  have at' : ∀ o k, o + k < n → a.get! (i + o + k) = b.get! (j + o + k) := fun o k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ hk
  unfold sha256UpdateSlice
  dsimp only
  split
  · rw [pushBytes_congr n _ i j h]
  · rename_i h64
    split
    · rw [pushBytes_congr (64 - st.buf.size) _ i j fun k hk => h k (by omega),
        feedBlocks_congr _ _ (i + (64 - st.buf.size)) (j + (64 - st.buf.size)) fun k hk => at' _ _ (by omega),
        pushBytes_congr ((n - (64 - st.buf.size)) % 64) _ (i + (64 - st.buf.size) + (n - (64 - st.buf.size)) / 64 * 64) (j + (64 - st.buf.size) + (n - (64 - st.buf.size)) / 64 * 64)
          fun k hk => by rw [Nat.add_assoc i, Nat.add_assoc j]; exact at' _ _ (by omega)]
    · rw [feedBlocks_congr _ _ i j fun k hk => h k (by omega),
        pushBytes_congr (n % 64) _ (i + n / 64 * 64) (j + n / 64 * 64) fun k hk => at' _ _ (by omega)]

attribute [local irreducible] sha256UpdateSlice sha256Final sha256Init

theorem feed_builtin {cfg : AgaveConfig} {D : ByteArray} {dOff : Nat} : ∀ (bs : List ByteArray) (idx : Nat) (t : VmState) (sha : Sha256State),
    PartsAre cfg t.mem D dOff idx bs → Contract.Clean t → (shaUnits bs : Int) ≤ t.cu.toInt →
    ∃ t', sha256FeedSlices cfg D dOff bs.length idx t sha = .ok (t', shaFeed bs sha) ∧ t' = { t with cu := t'.cu } ∧ t'.cu.toInt = t.cu.toInt - shaUnits bs ∧ Contract.Clean t'
  | [], idx, t, sha, _, hc, _ => ⟨t, rfl, rfl, by simp [shaUnits], hc⟩
  | b :: bs, idx, t, sha, h, hc, hu => by
    obtain ⟨h1, h2, h3⟩ := h
    simp only [shaUnits] at hu
    have hunit : (if Sbpf.readU64LE D (dOff + idx * 16 + 8) / 2 ≥ 10 then Sbpf.readU64LE D (dOff + idx * 16 + 8) / 2 else 10).toNat = max 10 (b.size / 2) := by
      rw [← h2]
      split
      · rename_i g
        have := UInt64.le_iff_toNat_le.mp g
        rw [UInt64.toNat_div] at this ⊢
        simp at this ⊢
        omega
      · rename_i g
        have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp g)
        rw [UInt64.toNat_div] at this
        simp at this ⊢
        omega
    obtain ⟨s1, hs1⟩ := Sym.consume_isSome (s := t) hc (by rw [hunit]; push_cast at hu ⊢; omega)
    obtain ⟨e1, e2, e3⟩ := Contract.consume_some hs1
    rw [hunit] at e3
    have hm : s1.mem = t.mem := by rw [e1]
    have hc1 : Contract.Clean s1 := Int64.le_iff_toInt_le.mpr e2
    obtain ⟨t', g1, g2, g3, g4⟩ := feed_builtin bs (idx + 1) s1 (if b.size = 0 then sha else sha256UpdateSlice sha b 0 b.size) (by rw [hm]; exact h3) hc1 (by push_cast at hu e3 ⊢; omega)
    refine ⟨t', ?_, by rw [g2, e1], by simp only [shaUnits]; push_cast at e3 ⊢; omega, g4⟩
    rw [List.length_cons, sha256FeedSlices]
    dsimp only
    rw [hs1]
    dsimp only
    unfold shaFeed
    by_cases hz : Sbpf.readU64LE D (dOff + idx * 16 + 8) = 0
    · have h0 : b.size = 0 := by rw [← h2, hz]; rfl
      rw [if_pos h0] at g1
      simp only [hz, beq_self_eq_true, if_true, if_pos h0]
      exact g1
    · have h0 : b.size ≠ 0 := fun e => hz (UInt64.toNat.inj (by rw [h2, e]; rfl))
      rw [if_neg h0] at g1
      unfold readGuestSlice at h1
      simp only [beq_iff_eq, hz, if_false] at h1 ⊢
      rw [hm]
      split at h1
      · cases h1
      · rename_i sb so hr
        cases h1
        rw [if_neg h0]
        have hfit : so + (Sbpf.readU64LE D (dOff + idx * 16 + 8)).toNat ≤ sb.size := by
          rw [ByteArray.size_extract] at h2
          have := ne_zero_pos hz
          omega
        rw [update_congr (b := sb.extract so (so + (Sbpf.readU64LE D (dOff + idx * 16 + 8)).toNat)) (j := 0) fun k hk => ?_]
        · rw [← h2] at g1 ⊢; exact g1
        · rw [Nat.zero_add, Sym.svExtract_get! hfit hk]

theorem sha_builtin (c : SyscallCfg) : ShaOk c.vm (solanaBuiltinSyscallHandler c) := by
  intro t hc hn hdesc D dOff hres bs hlen hparts hcost hsz hdst
  obtain ⟨d, off, hl, hw⟩ := hdst
  have hn' : (t.getReg 2).toNat ≤ 64 := UInt64.le_iff_toNat_le.mp hn
  obtain ⟨s1, hs1⟩ := Sym.consume_isSome (s := t) (c := 85) hc (by show (85 : Int) ≤ _; omega)
  obtain ⟨e1, e2, e3⟩ := Contract.consume_some hs1
  replace e3 : s1.cu.toInt = t.cu.toInt - 85 := e3
  have hm : s1.mem = t.mem := by rw [e1]
  have hcw : canWriteGuestSlice c.vm t.mem (t.getReg 3) 32 = true := by
    unfold canWriteGuestSlice
    simp [hl, hw]
  have halign : hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true := by
    by_cases hz : t.getReg 2 = 0
    · simp [hostAligned, hz]
    · obtain ⟨o, hf, h8⟩ := hdesc hz
      simp [hostAligned, hostOffset_of_fixed hf, h8]
  obtain ⟨s2, g1, g2, g3, g4⟩ := feed_builtin bs 0 s1 sha256Init (by rw [hm]; exact hparts) (Int64.le_iff_toInt_le.mpr e2) (by omega)
  rw [hlen] at g1
  have g5 : s2 = { t with cu := s2.cu } := by rw [g2, e1]
  have hm2 : s2.mem = t.mem := by rw [g5]
  obtain ⟨m', hb⟩ := Sym.blit_some hl hw (shaDigest bs) 0
  have hwg : writeGuestSlice c.vm t.mem (t.getReg 3) (shaDigest bs) = some m' := by
    unfold writeGuestSlice
    rw [hsz]
    exact hb
  obtain ⟨rw1, by1⟩ := Contract.blit_rewrites (fun _ => by rw [hsz]; decide) hb
  obtain ⟨d', o', l', q⟩ := by1 (by decide)
  have e : solanaBuiltinSyscallHandler c SYS_SOL_SHA256 t =
      if t.getReg 2 > MAX_SHA256_SLICES then .halt .syscallAbort t
      else match consumeCu t 85 with
        | none => .halt .outOfCompute { t with cu := -1 }
        | some st1 =>
          if !canWriteGuestSlice c.vm st1.mem (t.getReg 3) 32 then .halt .accessViolation st1
          else match resolveReadSlice c.vm st1.mem (t.getReg 1) (t.getReg 2 * 16) with
            | none => .halt .accessViolation st1
            | some (descs, dOff) =>
              if !hostAligned c st1.mem (t.getReg 1) (t.getReg 2 * 16) 8 then .halt .syscallAbort st1 else
              match sha256FeedSlices c.vm descs dOff (t.getReg 2).toNat 0 st1 sha256Init with
              | .error (reason, stErr) => .halt reason stErr
              | .ok (stEnd, shaEnd) =>
                match writeGuestSlice c.vm stEnd.mem (t.getReg 3) (sha256Final shaEnd) with
                | none => .halt .accessViolation stEnd
                | some mem' => .cont ({ stEnd with mem := mem' }.setReg 0 0) := rfl
  refine ⟨{ s2 with mem := m' }.setReg 0 0, ?_, ⟨by rw [g5]; rfl, by show s2.cu.toInt = _; push_cast; omega, fun _ => ⟨d', o', by rw [hsz]; exact l', fun j hj => ?_⟩⟩, ?_⟩
  · rw [e, if_neg (UInt64.not_lt.mpr (UInt64.le_trans hn (by decide))), hs1]
    dsimp only
    rw [hm, hcw, hres]
    dsimp only
    rw [halign, g1]
    dsimp only
    rw [hm2]
    change (match writeGuestSlice c.vm t.mem (t.getReg 3) (shaDigest bs) with | none => _ | some mem' => _) = _
    rw [hwg]
  · have := q j (by rw [hsz] at hj; exact hj)
    rwa [Nat.zero_add] at this
  · have := Contract.within_mk (s := t) (regs := t.regs.set! 0 0) (cu := s2.cu) (mem := m')
      (e := Contract.writes c.vm t (t.getReg 3) 32) (Contract.set0_size _ _) (Contract.set0_other _ _) (fun n => absurd trivial n) (Contract.cu_le (by omega)) rw1
    rw [g5]
    exact this

end Trjitt.Decompile.FissionCert
