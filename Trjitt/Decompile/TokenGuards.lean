import Trjitt.Decompile.TokenAnswer

/-!
# The input of an accepted transfer satisfies the guards of its path

`Input3` and `Input4` list the fields of the serialized input of Transfer and TransferChecked at
the addresses where the program reads them; `fields3` and `fields4` prove the lists for the input
of accepted accounts, and `guards3` and `guards4` the conditions of the twelve decompiled paths.
-/

namespace Trjitt.Decompile.TokenFastPath
open Sbpf SvmSyscalls Analysis FastLane Layout SplToken RoundTrip MainnetBench

set_option maxRecDepth 48000

/-- The token program id as the words the program compares owners with. -/
theorem program_words : readU64LE splTokenProgramId 0 = 10637895772709248262 ∧
    readU64LE splTokenProgramId 8 = 12428223917890587609 ∧
    readU64LE splTokenProgramId 16 = 10463932726783620124 ∧
    readU64LE splTokenProgramId 24 = 12178014311288245306 := by decide +kernel

theorem byte_ne {x n : UInt8} (h : x ≠ n) : (x.toUInt64 != n.toUInt64) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro e
  exact h (by simpa using congrArg UInt64.toUInt8 e)

theorem inputs_at (tx : Tx) (accs : List (Pubkey × AccountState)) {i : Nat} (h : i < accs.length) :
    (accs.toArray.map (toInput tx))[i]! = toInput tx accs[i] := by
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_map, List.getElem_toArray]

/-- The address the program computes for what follows the authority's data. -/
theorem tail_address {n : Nat} (h : n ≤ 10485760) (i : Nat) :
    offset (base + ((n.toUInt64 + 7) &&& 18446744073709551608)) i = aligned n + i := by
  rw [pointer _ _ (by rw [size_eq (by omega)]; omega), size_eq (by omega)]

theorem cost_zero (checked delegate native : Bool) :
    (TokenKernel.cost checked delegate native 0).toNat =
      (if checked then 122 else 94) + (if delegate then 2 else 0) := by
  cases checked <;> cases delegate <;> cases native <;> rfl

theorem cost_pos (checked delegate native : Bool) {a : UInt64} (h : a ≠ 0) :
    (TokenKernel.cost checked delegate native a).toNat =
      (if checked then 105 else 76) + (if native then 7 else 0) + (if delegate then 2 else 0) := by
  unfold TokenKernel.cost
  rw [beq_eq_false_iff_ne.mpr h]
  cases checked <;> cases delegate <;> cases native <;> rfl

/-- `moved` as the paths write it: the two amounts, then the lamports of native accounts. -/
theorem moved_plain (b : ByteArray) (s d : Nat) (a : UInt64) : moved b s d false a =
    writeBytesLE (writeBytesLE b (s + 152) .b8 (readU64LE b (s + 152) - a)) (d + 152) .b8
      (readU64LE b (d + 152) + a) := rfl

theorem moved_native (b : ByteArray) (s d : Nat) (a : UInt64) : moved b s d true a =
    writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE b (s + 152) .b8 (readU64LE b (s + 152) - a)) (d + 152) .b8
      (readU64LE b (d + 152) + a)) (s + 72) .b8 (readU64LE b (s + 72) - a)) (d + 72) .b8
      (readU64LE b (d + 72) + a) := rfl

theorem checked_address {n : Nat} (h : n ≤ 10485760) (i : UInt64) (hi : i.toNat ≤ 41793) :
    offset (base + ((n.toUInt64 + 7) &&& 18446744073709551608) + i) 0 = aligned n + i.toNat := by
  have m := mask_align n.toUInt64 (by rw [size_eq (by omega)]; omega)
  rw [size_eq (by omega)] at m
  have al : aligned n ≤ 10485768 := by unfold aligned; omega
  rw [offset, UInt64.add_assoc, UInt64.add_comm base, UInt64.add_sub_cancel, UInt64.toNat_add, m,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-! ## Transfer -/

/-- The serialized input of a Transfer, field by field, where the program reads it. -/
structure Input3 (b : ByteArray) (S D A : Pubkey × AccountState) (ix : ByteArray) : Prop where
  size : b.size = aligned A.2.data.size + 31352 + 8 + ix.size + 32
  count : b.get! 0 = 3
  srcLen : readU64LE b 88 = 165
  fresh1 : b.get! 10512 = 255
  dstLen : readU64LE b 10592 = 165
  fresh2 : b.get! 21016 = 255
  signer : b.get! 21017 = 1
  authLen : readU64LE b 21096 = A.2.data.size.toUInt64
  srcState : b.get! 204 = 1
  dstState : b.get! 10708 = 1
  have_ : readU64LE b 160 = readU64LE S.2.data 64
  sm : readU64LE b 96 = readU64LE S.2.data 0 ∧ readU64LE b 104 = readU64LE S.2.data 8 ∧
    readU64LE b 112 = readU64LE S.2.data 16 ∧ readU64LE b 120 = readU64LE S.2.data 24
  dm : readU64LE b 10600 = readU64LE S.2.data 0 ∧ readU64LE b 10608 = readU64LE S.2.data 8 ∧
    readU64LE b 10616 = readU64LE S.2.data 16 ∧ readU64LE b 10624 = readU64LE S.2.data 24
  so : readU64LE b 128 = readU64LE A.1 0 ∧ readU64LE b 136 = readU64LE A.1 8 ∧
    readU64LE b 144 = readU64LE A.1 16 ∧ readU64LE b 152 = readU64LE A.1 24
  ak : readU64LE b 21024 = readU64LE A.1 0 ∧ readU64LE b 21032 = readU64LE A.1 8 ∧
    readU64LE b 21040 = readU64LE A.1 16 ∧ readU64LE b 21048 = readU64LE A.1 24
  delTag : b.get! 168 = S.2.data.get! 72
  del : readU64LE b 172 = readU64LE S.2.data 76
  native : b.get! 205 = S.2.data.get! 109
  sp : readU64LE b 48 = 10637895772709248262 ∧ readU64LE b 56 = 12428223917890587609 ∧
    readU64LE b 64 = 10463932726783620124 ∧ readU64LE b 72 = 12178014311288245306
  dp : readU64LE b 10552 = 10637895772709248262 ∧ readU64LE b 10560 = 12428223917890587609 ∧
    readU64LE b 10568 = 10463932726783620124 ∧ readU64LE b 10576 = 12178014311288245306
  ixLen : readU64LE b (aligned A.2.data.size + 31352) = ix.size.toUInt64
  tag : b.get! (aligned A.2.data.size + 31360) = ix.get! 0
  amount : readU64LE b (aligned A.2.data.size + 31361) = readU64LE ix 1

section Transfer
variable {tx : Tx} {S D A : Pubkey × AccountState} {ix : ByteArray}

abbrev input3 (tx : Tx) (S D A : Pubkey × AccountState) (ix : ByteArray) : ByteArray × UInt64 :=
  serializeSolanaInput splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix

theorem offsets3 (R : Real [S, D, A]) (hs : S.2.data.size = 165) (hd : D.2.data.size = 165) :
    let accs := [S, D, A].toArray.map (toInput tx)
    acctOff 10240 accs 0 = 8 ∧ acctOff 10240 accs 1 = 10512 ∧ acctOff 10240 accs 2 = 21016 ∧
      ixLenOff 10240 accs = aligned A.2.data.size + 31352 := by
  intro accs
  have nd := R.noDups tx
  have n : accs.size = 3 := by simp [accs]
  have e0 : accs[0]!.data.size = 165 := by rw [inputs_at tx _ (by simp)]; exact hs
  have e1 : accs[1]!.data.size = 165 := by rw [inputs_at tx _ (by simp)]; exact hd
  have e2 : accs[2]!.data.size = A.2.data.size := by rw [inputs_at tx _ (by simp)]; rfl
  have a1 : acctOff 10240 accs 1 = 10512 := by
    rw [acctOff_succ, recSize_of_none (nd 0 (by rw [n]; decide)), rentOffset_def, e0]; rfl
  have a2 : acctOff 10240 accs 2 = 21016 := by
    rw [acctOff_succ, recSize_of_none (nd 1 (by rw [n]; decide)), rentOffset_def, e1, a1]
  refine ⟨rfl, a1, a2, ?_⟩
  unfold ixLenOff
  rw [n, acctOff_succ, recSize_of_none (nd 2 (by rw [n]; decide)), rentOffset_def, e2, a2, aligned_pad]
  omega

theorem records3 (R : Real [S, D, A]) (hs : S.2.data.size = 165) (hd : D.2.data.size = 165) :
    Rec (input3 tx S D A ix).1 8 (toInput tx S) ∧ Rec (input3 tx S D A ix).1 10512 (toInput tx D) ∧
      Rec (input3 tx S D A ix).1 21016 (toInput tx A) := by
  obtain ⟨o0, o1, o2, _⟩ := offsets3 (tx := tx) R hs hd
  have r := fun i h => record splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix (R.noDups tx) (i := i) h
  have r0 := r 0 (by simp)
  have r1 := r 1 (by simp)
  have r2 := r 2 (by simp)
  rw [o0, inputs_at tx _ (by simp)] at r0
  rw [o1, inputs_at tx _ (by simp)] at r1
  rw [o2, inputs_at tx _ (by simp)] at r2
  exact ⟨r0, r1, r2⟩

theorem fields3 (R : Real [S, D, A]) (hS : S.2.owner = splTokenProgramId) (hD : D.2.owner = splTokenProgramId)
    {a : UInt64} (M : Movable tx S D A a) (hi : 9 ≤ ix.size) :
    Input3 (input3 tx S D A ix).1 S D A ix := by
  obtain ⟨_, _, _, o3⟩ := offsets3 (tx := tx) R M.srcLen M.dstLen
  obtain ⟨r0, r1, r2⟩ := records3 (ix := ix) (tx := tx) R M.srcLen M.dstLen
  have zS : (toInput tx S).data.size = 165 := M.srcLen
  have zD : (toInput tx D).data.size = 165 := M.dstLen
  have w0 : ∀ i, i + 8 ≤ 165 → readU64LE (input3 tx S D A ix).1 (8 + 88 + i) = readU64LE S.2.data i :=
    fun i h => r0.word i (by omega)
  have w1 : ∀ i, i + 8 ≤ 165 → readU64LE (input3 tx S D A ix).1 (10512 + 88 + i) = readU64LE D.2.data i :=
    fun i h => r1.word i (by omega)
  have p0 : ∀ i, i + 8 ≤ 32 → readU64LE (input3 tx S D A ix).1 (8 + 40 + i) = readU64LE splTokenProgramId i :=
    fun i h => by rw [← hS]; exact r0.ownerWord i h
  have p1 : ∀ i, i + 8 ≤ 32 → readU64LE (input3 tx S D A ix).1 (10512 + 40 + i) = readU64LE splTokenProgramId i :=
    fun i h => by rw [← hD]; exact r1.ownerWord i h
  obtain ⟨q0, q1, q2, q3⟩ := program_words
  have ti : ∀ k, k < ix.size → (input3 tx S D A ix).1.get! (aligned A.2.data.size + 31352 + 8 + k) = ix.get! k := by
    intro k hk
    have := serialize_ix_get! 10240 splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix hk
    unfold ixOff at this
    rw [o3] at this
    exact this
  exact {
    size := by
      have := serialize_size 10240 splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix
      unfold specSize pidOff ixOff at this
      rw [o3] at this
      exact this
    count := by
      have := serialize_count_get! 10240 splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix (k := 0) (by decide)
      rw [Array.size_map, List.size_toArray] at this
      exact this
    srcLen := r0.len.trans (by rw [zS]; rfl)
    fresh1 := r1.marker
    dstLen := r1.len.trans (by rw [zD]; rfl)
    fresh2 := r2.marker
    signer := r2.signer.trans (by
      show flagByte (decide (A.1 ∈ tx.signers)) = 1
      rw [decide_eq_true M.signer]; rfl)
    authLen := r2.len
    srcState := (r0.data 108 (by omega)).trans M.srcState
    dstState := (r1.data 108 (by omega)).trans M.dstState
    have_ := w0 64 (by omega)
    sm := ⟨w0 0 (by omega), w0 8 (by omega), w0 16 (by omega), w0 24 (by omega)⟩
    dm := ⟨(w1 0 (by omega)).trans M.m0.symm, (w1 8 (by omega)).trans M.m1.symm,
      (w1 16 (by omega)).trans M.m2.symm, (w1 24 (by omega)).trans M.m3.symm⟩
    so := ⟨(w0 32 (by omega)).trans M.o0, (w0 40 (by omega)).trans M.o1, (w0 48 (by omega)).trans M.o2,
      (w0 56 (by omega)).trans M.o3⟩
    ak := ⟨r2.key 0 (by omega), r2.key 8 (by omega), r2.key 16 (by omega), r2.key 24 (by omega)⟩
    delTag := r0.data 72 (by omega)
    del := w0 76 (by omega)
    native := r0.data 109 (by omega)
    sp := ⟨(p0 0 (by omega)).trans q0, (p0 8 (by omega)).trans q1, (p0 16 (by omega)).trans q2,
      (p0 24 (by omega)).trans q3⟩
    dp := ⟨(p1 0 (by omega)).trans q0, (p1 8 (by omega)).trans q1, (p1 16 (by omega)).trans q2,
      (p1 24 (by omega)).trans q3⟩
    ixLen := by
      have := serialize_ixLen 10240 splTokenProgramId ([S, D, A].toArray.map (toInput tx)) ix
      rw [o3] at this
      exact this
    tag := ti 0 (by omega)
    amount := read64_congr fun k hk => by
      have := ti (1 + k) (by omega)
      rw [← this]; congr 1; omega }

/-- The six guards ask for these fields, then for a delegate that did not sign or none, for an
amount or none, and for native accounts or others. -/
theorem guards3 {b : ByteArray} {a : UInt64} (F : Input3 b S D A ix) (M : Movable tx S D A a)
    (ha : a = readU64LE ix 1) (ht : ix.get! 0 = 3) (hi : 9 ≤ ix.size) (hj : ix.size ≤ 10485760) :
    (a ≠ 0 → S.2.data.get! 72 ≠ 1 → S.2.data.get! 109 ≠ 1 → transferGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 = 1 → S.2.data.get! 109 ≠ 1 → transferDelegateGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 ≠ 1 → S.2.data.get! 109 = 1 → transferNativeGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 = 1 → S.2.data.get! 109 = 1 → transferNativeDelegateGuard b) ∧
    (a = 0 → S.2.data.get! 72 ≠ 1 → transferZeroGuard b) ∧
    (a = 0 → S.2.data.get! 72 = 1 → transferZeroDelegateGuard b) := by
  obtain ⟨size, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, ⟨g1, g2, g3, g4⟩, ⟨g5, g6, g7, g8⟩, ⟨g9, g10, g11, g12⟩,
    ⟨g13, g14, g15, g16⟩, f11, f12, f13, ⟨s1, s2, s3, s4⟩, ⟨d1, d2, d3, d4⟩, t1, t2, t3⟩ := F
  have al : aligned A.2.data.size ≤ 10485768 := by have := M.authSmall; unfold aligned; omega
  have p : ∀ i, offset (base + ((A.2.data.size.toUInt64 + 7) &&& 18446744073709551608)) i =
      aligned A.2.data.size + i := tail_address M.authSmall
  have hb : base.toNat = 17179869184 := by decide +kernel
  have hs : UInt64.size = 18446744073709551616 := by decide +kernel
  have b0 : 21104 ≤ b.size := by omega
  have bd : ∀ i m, i + m ≤ 31401 → base.toNat + (aligned A.2.data.size + i) < UInt64.size ∧
      aligned A.2.data.size + i + m ≤ b.size := by
    intro i m h
    rw [hb, hs]
    omega
  have b1 := bd 31352 8 (by decide)
  have b2 := bd 31360 1 (by decide)
  have b3 := bd 31361 8 (by decide)
  have len : decide (ix.size.toUInt64 < 9) = false := by
    rw [decide_eq_false_iff_not, UInt64.not_lt, UInt64.le_iff_toNat_le, size_eq (by omega)]; exact hi
  have fund : decide (readU64LE S.2.data 64 < a) = false := by
    rw [decide_eq_false_iff_not, UInt64.not_lt]; exact M.funds
  have au : (A.2.data.size.toUInt64 != 355) = true := by
    rw [bne_iff_ne]; intro e
    exact M.authLen (by rw [← size_eq (n := A.2.data.size) (by have := M.authSmall; omega), e]; rfl)
  rw [← ha] at t3
  have na : a ≠ 0 → (a == 0) = false := fun h => beq_eq_false_iff_ne.mpr h
  have tag : ∀ x : UInt8, x ≠ 1 → (x.toUInt64 != 1) = true := fun x h => byte_ne h
  have dl : S.2.data.get! 72 = 1 → (readU64LE S.2.data 76 != readU64LE A.1 0) = true := fun h =>
    bne_iff_ne.mpr (M.delegate h)
  refine ⟨fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 => ?_,
    fun h0 h1 => ?_⟩
  · have u := tag _ h1; have v := tag _ h2; have w := na h0
    unfold transferGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, f13, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, v, w]
    decide
  · have u := dl h1; have v := tag _ h2; have w := na h0
    unfold transferDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, f13, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, v, w, h1]
    decide
  · have u := tag _ h1; have w := na h0
    unfold transferNativeGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, f13, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, w, h2]
    decide
  · have u := dl h1; have w := na h0
    unfold transferNativeDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, f13, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, w, h1, h2]
    decide
  · have u := tag _ h1; subst h0
    unfold transferZeroGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, s1, s2, s3, s4, d1, d2, d3, d4]
    decide
  · have u := dl h1; subst h0
    unfold transferZeroDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
      g15, g16, f11, f12, t1, t2, t3, ht, p, bne_self_eq_false, b0, b1, b2, b3, len, fund, au, u, h1, s1, s2, s3, s4, d1, d2, d3, d4]
    decide

end Transfer

/-! ## TransferChecked -/

/-- The serialized input of a TransferChecked, field by field, where the program reads it. -/
structure Input4 (b : ByteArray) (S M A : Pubkey × AccountState) (ix : ByteArray) : Prop where
  size : b.size = aligned A.2.data.size + 41776 + 8 + ix.size + 32
  count : b.get! 0 = 4
  srcLen : readU64LE b 88 = 165
  fresh1 : b.get! 10512 = 255
  mintLen : readU64LE b 10592 = 82
  fresh2 : b.get! 20936 = 255
  dstLen : readU64LE b 21016 = 165
  fresh3 : b.get! 31440 = 255
  signer : b.get! 31441 = 1
  authLen : readU64LE b 31520 = A.2.data.size.toUInt64
  srcState : b.get! 204 = 1
  dstState : b.get! 21132 = 1
  mintInit : b.get! 10645 = 1
  decimals : b.get! 10644 = M.2.data.get! 44
  have_ : readU64LE b 160 = readU64LE S.2.data 64
  sm : readU64LE b 96 = readU64LE S.2.data 0 ∧ readU64LE b 104 = readU64LE S.2.data 8 ∧
    readU64LE b 112 = readU64LE S.2.data 16 ∧ readU64LE b 120 = readU64LE S.2.data 24
  dm : readU64LE b 21024 = readU64LE S.2.data 0 ∧ readU64LE b 21032 = readU64LE S.2.data 8 ∧
    readU64LE b 21040 = readU64LE S.2.data 16 ∧ readU64LE b 21048 = readU64LE S.2.data 24
  mints : readU64LE b 10520 = readU64LE S.2.data 0 ∧ readU64LE b 10528 = readU64LE S.2.data 8 ∧
    readU64LE b 10536 = readU64LE S.2.data 16 ∧ readU64LE b 10544 = readU64LE S.2.data 24
  so : readU64LE b 128 = readU64LE A.1 0 ∧ readU64LE b 136 = readU64LE A.1 8 ∧
    readU64LE b 144 = readU64LE A.1 16 ∧ readU64LE b 152 = readU64LE A.1 24
  ak : readU64LE b 31448 = readU64LE A.1 0 ∧ readU64LE b 31456 = readU64LE A.1 8 ∧
    readU64LE b 31464 = readU64LE A.1 16 ∧ readU64LE b 31472 = readU64LE A.1 24
  delTag : b.get! 168 = S.2.data.get! 72
  del : readU64LE b 172 = readU64LE S.2.data 76
  native : b.get! 205 = S.2.data.get! 109
  sp : readU64LE b 48 = 10637895772709248262 ∧ readU64LE b 56 = 12428223917890587609 ∧
    readU64LE b 64 = 10463932726783620124 ∧ readU64LE b 72 = 12178014311288245306
  dp : readU64LE b 20976 = 10637895772709248262 ∧ readU64LE b 20984 = 12428223917890587609 ∧
    readU64LE b 20992 = 10463932726783620124 ∧ readU64LE b 21000 = 12178014311288245306
  ixLen : readU64LE b (aligned A.2.data.size + 41776) = ix.size.toUInt64
  tag : b.get! (aligned A.2.data.size + 41784) = ix.get! 0
  amount : readU64LE b (aligned A.2.data.size + 41785) = readU64LE ix 1
  told : b.get! (aligned A.2.data.size + 41793) = ix.get! 9

section Checked
variable {tx : Tx} {S M D A : Pubkey × AccountState} {ix : ByteArray}

abbrev input4 (tx : Tx) (S M D A : Pubkey × AccountState) (ix : ByteArray) : ByteArray × UInt64 :=
  serializeSolanaInput splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix

theorem offsets4 (R : Real [S, M, D, A]) (hs : S.2.data.size = 165) (hm : M.2.data.size = 82)
    (hd : D.2.data.size = 165) :
    let accs := [S, M, D, A].toArray.map (toInput tx)
    acctOff 10240 accs 0 = 8 ∧ acctOff 10240 accs 1 = 10512 ∧ acctOff 10240 accs 2 = 20936 ∧
      acctOff 10240 accs 3 = 31440 ∧ ixLenOff 10240 accs = aligned A.2.data.size + 41776 := by
  intro accs
  have nd := R.noDups tx
  have n : accs.size = 4 := by simp [accs]
  have e0 : accs[0]!.data.size = 165 := by rw [inputs_at tx _ (by simp)]; exact hs
  have e1 : accs[1]!.data.size = 82 := by rw [inputs_at tx _ (by simp)]; exact hm
  have e2 : accs[2]!.data.size = 165 := by rw [inputs_at tx _ (by simp)]; exact hd
  have e3 : accs[3]!.data.size = A.2.data.size := by rw [inputs_at tx _ (by simp)]; rfl
  have a1 : acctOff 10240 accs 1 = 10512 := by
    rw [acctOff_succ, recSize_of_none (nd 0 (by rw [n]; decide)), rentOffset_def, e0]; rfl
  have a2 : acctOff 10240 accs 2 = 20936 := by
    rw [acctOff_succ, recSize_of_none (nd 1 (by rw [n]; decide)), rentOffset_def, e1, a1]
  have a3 : acctOff 10240 accs 3 = 31440 := by
    rw [acctOff_succ, recSize_of_none (nd 2 (by rw [n]; decide)), rentOffset_def, e2, a2]
  refine ⟨rfl, a1, a2, a3, ?_⟩
  unfold ixLenOff
  rw [n, acctOff_succ, recSize_of_none (nd 3 (by rw [n]; decide)), rentOffset_def, e3, a3, aligned_pad]
  omega

theorem records4 (R : Real [S, M, D, A]) (hs : S.2.data.size = 165) (hm : M.2.data.size = 82)
    (hd : D.2.data.size = 165) :
    Rec (input4 tx S M D A ix).1 8 (toInput tx S) ∧ Rec (input4 tx S M D A ix).1 10512 (toInput tx M) ∧
      Rec (input4 tx S M D A ix).1 20936 (toInput tx D) ∧ Rec (input4 tx S M D A ix).1 31440 (toInput tx A) := by
  obtain ⟨o0, o1, o2, o3, _⟩ := offsets4 (tx := tx) R hs hm hd
  have r := fun i h => record splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix (R.noDups tx) (i := i) h
  have r0 := r 0 (by simp)
  have r1 := r 1 (by simp)
  have r2 := r 2 (by simp)
  have r3 := r 3 (by simp)
  rw [o0, inputs_at tx _ (by simp)] at r0
  rw [o1, inputs_at tx _ (by simp)] at r1
  rw [o2, inputs_at tx _ (by simp)] at r2
  rw [o3, inputs_at tx _ (by simp)] at r3
  exact ⟨r0, r1, r2, r3⟩

/-- What TransferChecked asks of the mint and of the instruction. -/
structure Minted (S M : Pubkey × AccountState) (ix : ByteArray) : Prop where
  len : M.2.data.size = 82
  k0 : readU64LE M.1 0 = readU64LE S.2.data 0
  k1 : readU64LE M.1 8 = readU64LE S.2.data 8
  k2 : readU64LE M.1 16 = readU64LE S.2.data 16
  k3 : readU64LE M.1 24 = readU64LE S.2.data 24
  init : M.2.data.get! 45 = 1
  decimals : ix.get! 9 = M.2.data.get! 44

theorem fields4 (R : Real [S, M, D, A]) (hS : S.2.owner = splTokenProgramId) (hD : D.2.owner = splTokenProgramId)
    {a : UInt64} (V : Movable tx S D A a) (T : Minted S M ix) (hi : 10 ≤ ix.size) :
    Input4 (input4 tx S M D A ix).1 S M A ix := by
  obtain ⟨_, _, _, _, o3⟩ := offsets4 (tx := tx) R V.srcLen T.len V.dstLen
  obtain ⟨r0, rm, r1, r2⟩ := records4 (ix := ix) (tx := tx) R V.srcLen T.len V.dstLen
  have zS : (toInput tx S).data.size = 165 := V.srcLen
  have zM : (toInput tx M).data.size = 82 := T.len
  have zD : (toInput tx D).data.size = 165 := V.dstLen
  have w0 : ∀ i, i + 8 ≤ 165 → readU64LE (input4 tx S M D A ix).1 (8 + 88 + i) = readU64LE S.2.data i :=
    fun i h => r0.word i (by omega)
  have w1 : ∀ i, i + 8 ≤ 165 → readU64LE (input4 tx S M D A ix).1 (20936 + 88 + i) = readU64LE D.2.data i :=
    fun i h => r1.word i (by omega)
  have p0 : ∀ i, i + 8 ≤ 32 → readU64LE (input4 tx S M D A ix).1 (8 + 40 + i) = readU64LE splTokenProgramId i :=
    fun i h => by rw [← hS]; exact r0.ownerWord i h
  have p1 : ∀ i, i + 8 ≤ 32 → readU64LE (input4 tx S M D A ix).1 (20936 + 40 + i) = readU64LE splTokenProgramId i :=
    fun i h => by rw [← hD]; exact r1.ownerWord i h
  obtain ⟨q0, q1, q2, q3⟩ := program_words
  have ti : ∀ k, k < ix.size → (input4 tx S M D A ix).1.get! (aligned A.2.data.size + 41776 + 8 + k) = ix.get! k := by
    intro k hk
    have := serialize_ix_get! 10240 splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix hk
    unfold ixOff at this
    rw [o3] at this
    exact this
  exact {
    size := by
      have := serialize_size 10240 splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix
      unfold specSize pidOff ixOff at this
      rw [o3] at this
      exact this
    count := by
      have := serialize_count_get! 10240 splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix (k := 0) (by decide)
      rw [Array.size_map, List.size_toArray] at this
      exact this
    srcLen := r0.len.trans (by rw [zS]; rfl)
    fresh1 := rm.marker
    mintLen := rm.len.trans (by rw [zM]; rfl)
    fresh2 := r1.marker
    dstLen := r1.len.trans (by rw [zD]; rfl)
    fresh3 := r2.marker
    signer := r2.signer.trans (by
      show flagByte (decide (A.1 ∈ tx.signers)) = 1
      rw [decide_eq_true V.signer]; rfl)
    authLen := r2.len
    srcState := (r0.data 108 (by omega)).trans V.srcState
    dstState := (r1.data 108 (by omega)).trans V.dstState
    mintInit := (rm.data 45 (by omega)).trans T.init
    decimals := rm.data 44 (by omega)
    have_ := w0 64 (by omega)
    sm := ⟨w0 0 (by omega), w0 8 (by omega), w0 16 (by omega), w0 24 (by omega)⟩
    dm := ⟨(w1 0 (by omega)).trans V.m0.symm, (w1 8 (by omega)).trans V.m1.symm,
      (w1 16 (by omega)).trans V.m2.symm, (w1 24 (by omega)).trans V.m3.symm⟩
    mints := ⟨(rm.key 0 (by omega)).trans T.k0, (rm.key 8 (by omega)).trans T.k1, (rm.key 16 (by omega)).trans T.k2,
      (rm.key 24 (by omega)).trans T.k3⟩
    so := ⟨(w0 32 (by omega)).trans V.o0, (w0 40 (by omega)).trans V.o1, (w0 48 (by omega)).trans V.o2,
      (w0 56 (by omega)).trans V.o3⟩
    ak := ⟨r2.key 0 (by omega), r2.key 8 (by omega), r2.key 16 (by omega), r2.key 24 (by omega)⟩
    delTag := r0.data 72 (by omega)
    del := w0 76 (by omega)
    native := r0.data 109 (by omega)
    sp := ⟨(p0 0 (by omega)).trans q0, (p0 8 (by omega)).trans q1, (p0 16 (by omega)).trans q2,
      (p0 24 (by omega)).trans q3⟩
    dp := ⟨(p1 0 (by omega)).trans q0, (p1 8 (by omega)).trans q1, (p1 16 (by omega)).trans q2,
      (p1 24 (by omega)).trans q3⟩
    ixLen := by
      have := serialize_ixLen 10240 splTokenProgramId ([S, M, D, A].toArray.map (toInput tx)) ix
      rw [o3] at this
      exact this
    tag := ti 0 (by omega)
    amount := read64_congr fun k hk => by
      have := ti (1 + k) (by omega)
      rw [← this]; congr 1; omega
    told := ti 9 (by omega) }

/-- The guards of TransferChecked, as `guards3`. -/
theorem guards4 {b : ByteArray} {a : UInt64} (F : Input4 b S M A ix) (V : Movable tx S D A a) (T : Minted S M ix)
    (ha : a = readU64LE ix 1) (ht : ix.get! 0 = 12) (hi : 10 ≤ ix.size) (hj : ix.size ≤ 10485760) :
    (a ≠ 0 → S.2.data.get! 72 ≠ 1 → S.2.data.get! 109 ≠ 1 → transferCheckedGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 = 1 → S.2.data.get! 109 ≠ 1 → checkedDelegateGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 ≠ 1 → S.2.data.get! 109 = 1 → checkedNativeGuard b) ∧
    (a ≠ 0 → S.2.data.get! 72 = 1 → S.2.data.get! 109 = 1 → checkedNativeDelegateGuard b) ∧
    (a = 0 → S.2.data.get! 72 ≠ 1 → checkedZeroGuard b) ∧
    (a = 0 → S.2.data.get! 72 = 1 → checkedZeroDelegateGuard b) := by
  obtain ⟨size, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, ⟨g1, g2, g3, g4⟩, ⟨g5, g6, g7, g8⟩,
    ⟨m1, m2, m3, m4⟩, ⟨g9, g10, g11, g12⟩, ⟨g13, g14, g15, g16⟩, f15, f16, f17, ⟨s1, s2, s3, s4⟩, ⟨d1, d2, d3, d4⟩,
    t1, t2, t3, t4⟩ := F
  have al : aligned A.2.data.size ≤ 10485768 := by have := V.authSmall; unfold aligned; omega
  have q := fun i h => checked_address V.authSmall i h
  have p1 := q 41776 (by decide)
  have p2 := q 41784 (by decide)
  have p3 := q 41785 (by decide)
  have p4 := q 41793 (by decide)
  change _ = aligned A.2.data.size + 41776 at p1
  change _ = aligned A.2.data.size + 41784 at p2
  change _ = aligned A.2.data.size + 41785 at p3
  change _ = aligned A.2.data.size + 41793 at p4
  have hb : base.toNat = 17179869184 := by decide +kernel
  have hs : UInt64.size = 18446744073709551616 := by decide +kernel
  have b0 : 31528 ≤ b.size := by omega
  have bd : ∀ i m, i + m ≤ 41826 → base.toNat + (aligned A.2.data.size + i) < UInt64.size ∧
      aligned A.2.data.size + i + m ≤ b.size := by
    intro i m h
    rw [hb, hs]
    omega
  have b1 := bd 41776 8 (by decide)
  have b2 := bd 41784 1 (by decide)
  have b3 := bd 41785 8 (by decide)
  have b4 := bd 41793 1 (by decide)
  have len : decide (ix.size.toUInt64 < 10) = false := by
    rw [decide_eq_false_iff_not, UInt64.not_lt, UInt64.le_iff_toNat_le, size_eq (by omega)]; exact hi
  have fund : decide (readU64LE S.2.data 64 < a) = false := by
    rw [decide_eq_false_iff_not, UInt64.not_lt]; exact V.funds
  have au : (A.2.data.size.toUInt64 != 355) = true := by
    rw [bne_iff_ne]; intro e
    exact V.authLen (by rw [← size_eq (n := A.2.data.size) (by have := V.authSmall; omega), e]; rfl)
  rw [← ha] at t3
  have na : a ≠ 0 → (a == 0) = false := fun h => beq_eq_false_iff_ne.mpr h
  have tag : ∀ x : UInt8, x ≠ 1 → (x.toUInt64 != 1) = true := fun x h => byte_ne h
  have dl : S.2.data.get! 72 = 1 → (readU64LE S.2.data 76 != readU64LE A.1 0) = true := fun h =>
    bne_iff_ne.mpr (V.delegate h)
  refine ⟨fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 => ?_,
    fun h0 h1 => ?_⟩
  · have u := tag _ h1; have v := tag _ h2; have w := na h0
    unfold transferCheckedGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, v, w]
    decide
  · have u := dl h1; have v := tag _ h2; have w := na h0
    unfold checkedDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, v, w, h1]
    decide
  · have u := tag _ h1; have w := na h0
    unfold checkedNativeGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, w, h2]
    decide
  · have u := dl h1; have w := na h0
    unfold checkedNativeDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, w, h1, h2]
    decide
  · have u := tag _ h1; subst h0
    unfold checkedZeroGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, s1, s2, s3, s4, d1, d2, d3, d4]
    decide
  · have u := dl h1; subst h0
    unfold checkedZeroDelegateGuard
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, m1, m2, m3, m4, g1, g2, g3, g4, g5, g6, g7, g8,
      g9, g10, g11, g12, g13, g14, g15, g16, f16, f17, t1, t2, t3, t4, ht, T.decimals, p1, p2, p3, p4, bne_self_eq_false,
      b0, b1, b2, b3, b4, len, fund, au, u, h1, s1, s2, s3, s4, d1, d2, d3, d4]
    decide

end Checked

#trjitt_verify_axioms guards3
#trjitt_verify_axioms guards4

end Trjitt.Decompile.TokenFastPath
