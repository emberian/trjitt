import Trjitt.Decompile.TokenGuards

/-!
# Token transfers without the VM

`TokenKernel.transfer` and `TokenKernel.transferChecked` decide from a few words of the accounts
whether an SPL Token transfer may skip the VM. `transfer_instr` and `checked_instr` say what their
answer means. If it is not 0, then serializing the accounts, running the deployed program on the
buffer with the reference interpreter and reading the accounts back gives exactly the accounts
`debited` and `credited` describe, and spends exactly the compute units of the answer.

The twelve paths of the program behind this are decompiled in `Transfer`, `TransferOwner`,
`Checked` and `CheckedOwner`. `certify` compares their code with an ELF file.
-/

namespace Trjitt.Decompile.TokenFastPath
open Sbpf SvmSyscalls Analysis FastLane Layout SplToken RoundTrip MainnetBench

set_option maxRecDepth 48000

section Paths

/-- The paths of Transfer, on any input that satisfies the guard of the right one. -/
theorem paths3 {elf : ByteArray} (c : Certificate elf) (b : ByteArray) (r2 a : UInt64) (delegate native : Bool)
    (amount : readU64LE b (offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) 31361) = a)
    (g1 : a ≠ 0 → delegate = false → native = false → transferGuard b)
    (g2 : a ≠ 0 → delegate = true → native = false → transferDelegateGuard b)
    (g3 : a ≠ 0 → delegate = false → native = true → transferNativeGuard b)
    (g4 : a ≠ 0 → delegate = true → native = true → transferNativeDelegateGuard b)
    (g5 : a = 0 → delegate = false → transferZeroGuard b)
    (g6 : a = 0 → delegate = true → transferZeroDelegateGuard b) :
    Ran c.image c.prog b r2 (TokenKernel.cost false delegate native a).toNat (moved b 8 10512 native a) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c.codes.1
  have hd := c.decoded.1
  by_cases h0 : a = 0
  · rw [h0, moved_zero, cost_zero]
    cases delegate
    · have r := c.ran (r2 := r2) (transferZero_returns 0x200001000 hd c5 (g5 h0 rfl)) rfl; exact r
    · have r := c.ran (r2 := r2) (transferZeroDelegate_returns 0x200001000 hd c6 (g6 h0 rfl)) rfl; exact r
  · rw [cost_pos _ _ _ h0]
    cases delegate <;> cases native
    · rw [moved_plain, ← amount]; have r := c.ran (r2 := r2) (transfer_returns 0x200001000 hd c1 (g1 h0 rfl rfl)) rfl; exact r
    · rw [moved_native, ← amount]; have r := c.ran (r2 := r2) (transferNative_returns 0x200001000 hd c3 (g3 h0 rfl rfl)) rfl; exact r
    · rw [moved_plain, ← amount]; have r := c.ran (r2 := r2) (transferDelegate_returns 0x200001000 hd c2 (g2 h0 rfl rfl)) rfl; exact r
    · rw [moved_native, ← amount]; have r := c.ran (r2 := r2) (transferNativeDelegate_returns 0x200001000 hd c4 (g4 h0 rfl rfl)) rfl; exact r

/-- The paths of TransferChecked, on any input that satisfies the guard of the right one. -/
theorem paths4 {elf : ByteArray} (c : Certificate elf) (b : ByteArray) (r2 a : UInt64) (delegate native : Bool)
    (amount : readU64LE b (offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41785) 0) = a)
    (g1 : a ≠ 0 → delegate = false → native = false → transferCheckedGuard b)
    (g2 : a ≠ 0 → delegate = true → native = false → checkedDelegateGuard b)
    (g3 : a ≠ 0 → delegate = false → native = true → checkedNativeGuard b)
    (g4 : a ≠ 0 → delegate = true → native = true → checkedNativeDelegateGuard b)
    (g5 : a = 0 → delegate = false → checkedZeroGuard b)
    (g6 : a = 0 → delegate = true → checkedZeroDelegateGuard b) :
    Ran c.image c.prog b r2 (TokenKernel.cost true delegate native a).toNat (moved b 8 20936 native a) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c.codes.2
  have hd := c.decoded.1
  by_cases h0 : a = 0
  · rw [h0, moved_zero, cost_zero]
    cases delegate
    · have r := c.ranStack (r2 := r2) (checkedZero_returns 0x200001000 hd c5 (g5 h0 rfl)) rfl; exact r
    · have r := c.ranStack (r2 := r2) (checkedZeroDelegate_returns 0x200001000 hd c6 (g6 h0 rfl)) rfl; exact r
  · rw [cost_pos _ _ _ h0]
    cases delegate <;> cases native
    · rw [moved_plain, ← amount]; have r := c.ranStack (r2 := r2) (transferChecked_returns 0x200001000 hd c1 (g1 h0 rfl rfl)) rfl; exact r
    · rw [moved_native, ← amount]; have r := c.ranStack (r2 := r2) (checkedNative_returns 0x200001000 hd c3 (g3 h0 rfl rfl)) rfl; exact r
    · rw [moved_plain, ← amount]; have r := c.ranStack (r2 := r2) (checkedDelegate_returns 0x200001000 hd c2 (g2 h0 rfl rfl)) rfl; exact r
    · rw [moved_native, ← amount]; have r := c.ranStack (r2 := r2) (checkedNativeDelegate_returns 0x200001000 hd c4 (g4 h0 rfl rfl)) rfl; exact r

end Paths

section Transfer
variable {tx : Tx} {S M D A : Pubkey × AccountState} {ix : ByteArray}

/-- The program on the input of an accepted Transfer. -/
theorem ran3 {elf : ByteArray} (c : Certificate elf) (R : Real [S, D, A]) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) (h : transferAnswer tx S D A ix ≠ 0) (r2 : UInt64) :
    Ran c.image c.prog (input3 tx S D A ix).1 r2 (transferAnswer tx S D A ix).toNat
      (moved (input3 tx S D A ix).1 8 10512 (S.2.data.get! 109 == 1) (readU64LE ix 1)) := by
  obtain ⟨M, ht, i1, i2, e⟩ := transfer_accepts (R.sizes S (by simp)) (R.sizes D (by simp)) (R.sizes A (by simp)) hi h
  have F := fields3 (ix := ix) R hS hD M i1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := guards3 F M rfl ht i1 i2
  rw [e]
  refine paths3 c _ r2 _ _ _ (by rw [F.authLen, tail_address M.authSmall]; exact F.amount)
    (fun h d n => k1 h (beq_eq_false_iff_ne.mp d) (beq_eq_false_iff_ne.mp n))
    (fun h d n => k2 h (beq_iff_eq.mp d) (beq_eq_false_iff_ne.mp n))
    (fun h d n => k3 h (beq_eq_false_iff_ne.mp d) (beq_iff_eq.mp n))
    (fun h d n => k4 h (beq_iff_eq.mp d) (beq_iff_eq.mp n))
    (fun h d => k5 h (beq_eq_false_iff_ne.mp d)) (fun h d => k6 h (beq_iff_eq.mp d))

/-- The program on the input of an accepted TransferChecked. -/
theorem ran4 {elf : ByteArray} (c : Certificate elf) (R : Real [S, M, D, A]) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) (h : checkedAnswer tx S M D A ix ≠ 0) (r2 : UInt64) :
    Ran c.image c.prog (input4 tx S M D A ix).1 r2 (checkedAnswer tx S M D A ix).toNat
      (moved (input4 tx S M D A ix).1 8 20936 (S.2.data.get! 109 == 1) (readU64LE ix 1)) := by
  obtain ⟨V, ht, i1, i2, m1, m2, m3, m4, m5, m6, m7, e⟩ := checked_accepts (R.sizes S (by simp)) (R.sizes D (by simp))
    (R.sizes A (by simp)) (R.sizes M (by simp)) hi h
  have T : Minted S M ix := ⟨m1, m2, m3, m4, m5, m6, m7⟩
  have F := fields4 (ix := ix) R hS hD V T i1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := guards4 F V T rfl ht i1 i2
  rw [e]
  refine paths4 c _ r2 _ _ _ (by rw [F.authLen, checked_address V.authSmall 41785 (by decide)]; exact F.amount)
    (fun h d n => k1 h (beq_eq_false_iff_ne.mp d) (beq_eq_false_iff_ne.mp n))
    (fun h d n => k2 h (beq_iff_eq.mp d) (beq_eq_false_iff_ne.mp n))
    (fun h d n => k3 h (beq_eq_false_iff_ne.mp d) (beq_iff_eq.mp n))
    (fun h d n => k4 h (beq_iff_eq.mp d) (beq_iff_eq.mp n))
    (fun h d => k5 h (beq_eq_false_iff_ne.mp d)) (fun h d => k6 h (beq_iff_eq.mp d))

theorem lamports_balance {x y a : UInt64} (h : a ≤ x) (f : y.toNat + a.toNat < 2 ^ 64) :
    (x - a).toNat + (y + a).toNat = x.toNat + y.toNat := by
  have := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_sub_of_le _ _ h, UInt64.toNat_add, Nat.mod_eq_of_lt f]
  omega

/-- The accounts of an accepted transfer keep their lamports. -/
theorem Movable.balanced {a : UInt64} (M : Movable tx S D A a) :
    (debited S.2 a).lamports.toNat + (credited D.2 (S.2.data.get! 109 == 1) a).lamports.toNat =
      S.2.lamports.toNat + D.2.lamports.toNat := by
  unfold debited credited
  dsimp only
  by_cases n : S.2.data.get! 109 = 1
  · rw [n]; exact lamports_balance (M.lamports n).1 (M.lamports n).2
  · rw [ite_eq_right n, ite_eq_right (by simpa using n)]

/-- What the runtime allows the owning program to do to an account it may write. -/
theorem checkAccount_owned {pid : Pubkey} {pre post : AccountState} (h : pre.owner = pid) :
    checkAccount pid true pre post = none := by
  unfold checkAccount
  rw [ite_eq_right (by simp), ite_eq_right (by simp [h])]

theorem checkAccount_same {pid : Pubkey} {w : Bool} {pre : AccountState} :
    checkAccount pid w pre pre = none := by
  unfold checkAccount
  rw [ite_eq_right (by simp), ite_eq_right (by simp [UInt64.lt_irrefl])]

/-- The program `P` runs is the one of the certificate. -/
structure Deployed {elf : ByteArray} (c : Certificate elf) (env : Env) (P : Program) : Prop where
  known : env.programs splTokenProgramId = some P
  image : P.loaded = c.image
  prog : P.prog = c.prog

/-- **SPL Token Transfer without the VM.** If the answer is not 0, the instruction succeeds, the
source and the destination are `debited` and `credited` by the amount, the authority is as it was,
and the program has spent the compute units of the answer. -/
theorem transfer_instr {elf : ByteArray} (c : Certificate elf) {env : Env} {P : Program}
    (dep : Deployed c env P) (R : Real [S, D, A]) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) {cu : Int64} {keys : List Pubkey}
    (h : transferAnswer tx S D A ix ≠ 0) (fuel : (transferAnswer tx S D A ix).toNat ≤ env.fuel)
    (budget : ((transferAnswer tx S D A ix).toNat : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [S, D, A] =
      .ok ([(S.1, debited S.2 (readU64LE ix 1)),
            (D.1, credited D.2 (S.2.data.get! 109 == 1) (readU64LE ix 1)), A],
          cu - Int64.ofInt (transferAnswer tx S D A ix).toNat) := by
  obtain ⟨M, -, -, -, -⟩ := transfer_accepts (R.sizes S (by simp)) (R.sizes D (by simp)) (R.sizes A (by simp)) hi h
  obtain ⟨r0, r1, r2⟩ := records3 (ix := ix) (tx := tx) R M.srcLen M.dstLen
  obtain ⟨st, run, z, out, spent⟩ := ran3 c R hS hD hi h (input3 tx S D A ix).2 P.sys env.fuel cu fuel budget
  have f1 : 10512 + 88 + D.2.data.size + 10240 ≤ (input3 tx S D A ix).1.size := r1.fits
  have b0 := moved_src (a := readU64LE ix 1) r0 M.srcLen (R.owners S (by simp)) (d := 10512) (by omega) (by omega)
  have b1 := moved_dst (s := 8) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) r1 M.dstLen
    (R.owners D (by simp)) (by omega)
  have b2 := moved_other (s := 8) (d := 10512) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) r2
    (R.sizes A (by simp)) (R.owners A (by simp)) (by omega) (by omega) (by omega) (by omega)
  have ds := R.distinct
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at ds
  obtain ⟨⟨n1, n2⟩, n3⟩ := ds
  have fs : firsts [S, D, A] [] 8 = [(S.1, S.2, 8), (D.1, D.2, 10512), (A.1, A.2, 21016)] := by
    simp [firsts, rentOffset, M.srcLen, M.dstLen, Ne.symm n1, Ne.symm n2, Ne.symm n3]
  unfold runInstr
  dsimp only
  rw [dep.known]
  dsimp only
  rw [dep.image, dep.prog, run]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left z, out, fs]
  simp only [collect, b0, b1, b2, M.srcWritable, M.dstWritable, checkAccount_owned hS, checkAccount_owned hD,
    checkAccount_same]
  rw [ite_eq_left, spent]
  have bal := M.balanced
  simp only [lamportSum, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  omega

/-- **SPL Token TransferChecked without the VM.** As `transfer_instr`; the mint is as it was. -/
theorem checked_instr {elf : ByteArray} (c : Certificate elf) {env : Env} {P : Program}
    (dep : Deployed c env P) (R : Real [S, M, D, A]) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) {cu : Int64} {keys : List Pubkey}
    (h : checkedAnswer tx S M D A ix ≠ 0) (fuel : (checkedAnswer tx S M D A ix).toNat ≤ env.fuel)
    (budget : ((checkedAnswer tx S M D A ix).toNat : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [S, M, D, A] =
      .ok ([(S.1, debited S.2 (readU64LE ix 1)), M,
            (D.1, credited D.2 (S.2.data.get! 109 == 1) (readU64LE ix 1)), A],
          cu - Int64.ofInt (checkedAnswer tx S M D A ix).toNat) := by
  obtain ⟨V, -, -, -, m1, -⟩ := checked_accepts (R.sizes S (by simp)) (R.sizes D (by simp))
    (R.sizes A (by simp)) (R.sizes M (by simp)) hi h
  obtain ⟨r0, rm, r1, r2⟩ := records4 (ix := ix) (tx := tx) R V.srcLen m1 V.dstLen
  obtain ⟨st, run, z, out, spent⟩ := ran4 c R hS hD hi h (input4 tx S M D A ix).2 P.sys env.fuel cu fuel budget
  have f1 : 20936 + 88 + D.2.data.size + 10240 ≤ (input4 tx S M D A ix).1.size := r1.fits
  have b0 := moved_src (a := readU64LE ix 1) r0 V.srcLen (R.owners S (by simp)) (d := 20936) (by omega) (by omega)
  have b1 := moved_dst (s := 8) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) r1 V.dstLen
    (R.owners D (by simp)) (by omega)
  have bm := moved_other (s := 8) (d := 20936) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) rm
    (R.sizes M (by simp)) (R.owners M (by simp)) (by omega) (by omega) (by omega) (by omega)
  have b2 := moved_other (s := 8) (d := 20936) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) r2
    (R.sizes A (by simp)) (R.owners A (by simp)) (by omega) (by omega) (by omega) (by omega)
  have ds := R.distinct
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at ds
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := ds
  have fs : firsts [S, M, D, A] [] 8 =
      [(S.1, S.2, 8), (M.1, M.2, 10512), (D.1, D.2, 20936), (A.1, A.2, 31440)] := by
    simp [firsts, rentOffset, V.srcLen, m1, V.dstLen, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5,
      Ne.symm n6]
  unfold runInstr
  dsimp only
  rw [dep.known]
  dsimp only
  rw [dep.image, dep.prog, run]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left z, out, fs]
  simp only [collect, b0, b1, bm, b2, V.srcWritable, V.dstWritable, checkAccount_owned hS, checkAccount_owned hD,
    checkAccount_same]
  rw [ite_eq_left, spent]
  have bal := V.balanced
  simp only [lamportSum, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  omega

/-! ## In the bank -/

theorem put_same (b : BankState) (k : Pubkey) : b.put k (b k) = b := by
  funext k'
  unfold BankState.put
  split
  · rename_i e; rw [e]
  · rfl

theorem writeBack_same (tx : Tx) (b : BankState) (k : Pubkey) (rest : List (Pubkey × AccountState)) :
    writeBack tx b ((k, b k) :: rest) = writeBack tx b rest := by
  simp only [writeBack, put_same, ite_self]

/-- An accepted Transfer as a step of `FastLane.execTx`: two accounts of the bank change. -/
theorem transfer_exec {elf : ByteArray} (c : Certificate elf) {env : Env} {P : Program}
    (dep : Deployed c env P) (bank : BankState) {s d a : Pubkey}
    (R : Real [(s, bank s), (d, bank d), (a, bank a)]) (hS : (bank s).owner = splTokenProgramId)
    (hD : (bank d).owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) {cu : Int64}
    (h : transferAnswer tx (s, bank s) (d, bank d) (a, bank a) ix ≠ 0)
    (fuel : (transferAnswer tx (s, bank s) (d, bank d) (a, bank a) ix).toNat ≤ env.fuel)
    (budget : ((transferAnswer tx (s, bank s) (d, bank d) (a, bank a) ix).toNat : Int) ≤ cu.toInt) :
    execInstr env tx bank cu ⟨splTokenProgramId, [s, d, a], ix⟩ =
      .ok ((bank.put s (debited (bank s) (readU64LE ix 1))).put d
            (credited (bank d) ((bank s).data.get! 109 == 1) (readU64LE ix 1)),
          cu - Int64.ofInt (transferAnswer tx (s, bank s) (d, bank d) (a, bank a) ix).toNat) := by
  have M := (transfer_accepts (R.sizes _ (by simp)) (R.sizes _ (by simp)) (R.sizes _ (by simp)) hi h).1
  have ds := R.distinct
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at ds
  obtain ⟨⟨_, n2⟩, n3⟩ := ds
  unfold execInstr
  simp only [List.map_cons, List.map_nil]
  rw [transfer_instr c dep R hS hD hi h fuel budget]
  have wS : tx.isWritable s = true := M.srcWritable
  have wD : tx.isWritable d = true := M.dstWritable
  have e : ∀ x y : AccountState, ((bank.put s x).put d y) a = bank a := fun x y => by
    rw [BankState.put_other _ _ (Ne.symm n3), BankState.put_other _ _ (Ne.symm n2)]
  simp only [writeBack, wS, wD, ↓reduceIte]
  rw [← e (debited (bank s) (readU64LE ix 1)) (credited (bank d) ((bank s).data.get! 109 == 1) (readU64LE ix 1)),
    put_same, ite_self]

/-- As `transfer_exec`, for TransferChecked. -/
theorem checked_exec {elf : ByteArray} (c : Certificate elf) {env : Env} {P : Program}
    (dep : Deployed c env P) (bank : BankState) {s m d a : Pubkey}
    (R : Real [(s, bank s), (m, bank m), (d, bank d), (a, bank a)]) (hS : (bank s).owner = splTokenProgramId)
    (hD : (bank d).owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) {cu : Int64}
    (h : checkedAnswer tx (s, bank s) (m, bank m) (d, bank d) (a, bank a) ix ≠ 0)
    (fuel : (checkedAnswer tx (s, bank s) (m, bank m) (d, bank d) (a, bank a) ix).toNat ≤ env.fuel)
    (budget : ((checkedAnswer tx (s, bank s) (m, bank m) (d, bank d) (a, bank a) ix).toNat : Int) ≤ cu.toInt) :
    execInstr env tx bank cu ⟨splTokenProgramId, [s, m, d, a], ix⟩ =
      .ok ((bank.put s (debited (bank s) (readU64LE ix 1))).put d
            (credited (bank d) ((bank s).data.get! 109 == 1) (readU64LE ix 1)),
          cu - Int64.ofInt (checkedAnswer tx (s, bank s) (m, bank m) (d, bank d) (a, bank a) ix).toNat) := by
  have V := (checked_accepts (R.sizes (s, bank s) (by simp)) (R.sizes (d, bank d) (by simp))
    (R.sizes (a, bank a) (by simp)) (R.sizes (m, bank m) (by simp)) hi h).1
  have ds := R.distinct
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true] at ds
  obtain ⟨⟨n1, _, n3⟩, _, n6⟩ := ds
  unfold execInstr
  simp only [List.map_cons, List.map_nil]
  rw [checked_instr c dep R hS hD hi h fuel budget]
  have wS : tx.isWritable s = true := V.srcWritable
  have wD : tx.isWritable d = true := V.dstWritable
  have em : ∀ x : AccountState, (bank.put s x) m = bank m := fun x => BankState.put_other _ _ (Ne.symm n1)
  have e : ∀ x y : AccountState, ((bank.put s x).put d y) a = bank a := fun x y => by
    rw [BankState.put_other _ _ (Ne.symm n6), BankState.put_other _ _ (Ne.symm n3)]
  simp only [writeBack, wS, wD, ↓reduceIte]
  rw [← em (debited (bank s) (readU64LE ix 1)), put_same, ite_self,
    ← e (debited (bank s) (readU64LE ix 1)) (credited (bank d) ((bank s).data.get! 109 == 1) (readU64LE ix 1)),
    put_same, ite_self]

end Transfer

#trjitt_verify_axioms transfer_instr
#trjitt_verify_axioms checked_instr
#trjitt_verify_axioms transfer_exec
#trjitt_verify_axioms checked_exec

/-! ## Accounts that are accepted

One set of accounts for each of the twelve paths, with the compute units of the answer. -/
namespace Witness

def bytes (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩

def word (v : UInt64) : ByteArray :=
  ⟨#[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8, (v >>> 32).toUInt8,
    (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]⟩

def token (owner : UInt8) (amount : UInt64) (delegate native : Bool) : ByteArray :=
  bytes 32 0x11 ++ bytes 32 owner ++ word amount ++ (if delegate then ⟨#[1, 0, 0, 0]⟩ ++ bytes 32 0x99 else bytes 36 0) ++
    ⟨#[1]⟩ ++ (if native then ⟨#[1, 0, 0, 0]⟩ ++ word 2039280 else bytes 12 0) ++ bytes 44 0

def held (key owner : UInt8) (amount lamports : UInt64) (delegate native : Bool) : Pubkey × AccountState :=
  (bytes 32 key, ⟨lamports, token owner amount delegate native, splTokenProgramId, false⟩)

def src (delegate native : Bool) := held 0x55 0x22 1000 5000000 delegate native
def dst (native : Bool) := held 0x66 0x77 5 5000000 false native
def mint : Pubkey × AccountState :=
  (bytes 32 0x11, ⟨1, bytes 36 0 ++ word 1000000 ++ ⟨#[6, 1]⟩ ++ bytes 36 0, splTokenProgramId, false⟩)
def auth : Pubkey × AccountState := (bytes 32 0x22, ⟨1, bytes 3 7, bytes 32 0, false⟩)
def tx : Tx := ⟨auth.1, 5000, 200000, [auth.1], [(src false false).1, (dst false).1], []⟩
def ix3 (a : UInt64) : ByteArray := ⟨#[3]⟩ ++ word a
def ix4 (a : UInt64) : ByteArray := ⟨#[12]⟩ ++ word a ++ ⟨#[6]⟩

theorem answers :
    ([(false, false, 7), (true, false, 7), (false, true, 7), (true, true, 7), (false, false, 0), (true, false, 0)].map
      fun (d, n, a) => (transferAnswer tx (src d n) (dst n) auth (ix3 a),
        checkedAnswer tx (src d n) mint (dst n) auth (ix4 a))) =
    [(76, 105), (78, 107), (83, 112), (85, 114), (94, 122), (96, 124)] := by decide +kernel

theorem real3 (d n : Bool) : Real [src d n, dst n, auth] := by
  cases d <;> cases n <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem real4 (d n : Bool) : Real [src d n, mint, dst n, auth] := by
  cases d <;> cases n <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Witness

#trjitt_verify_axioms Witness.answers
#trjitt_verify_axioms Witness.real3
#trjitt_verify_axioms Witness.real4

end Trjitt.Decompile.TokenFastPath
