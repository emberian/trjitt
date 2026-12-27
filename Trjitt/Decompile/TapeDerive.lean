-- SPDX-License-Identifier: Apache-2.0
import Lean.Elab.Term
import Trjitt.Decompile.TapeCalleeCount
import Trjitt.Decompile.Contract

/-!
# Addresses, by the system calls

The code of a path derives an address as a program does, with `sol_try_find_program_address` or `sol_create_program_address`: seeds
and program address lie in its frame, one behind the other, with a table of slices of at most 32 bytes. `find_cont`, `create_cont`:
what the machine holds when the call has come back.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert SvmSyscalls

local elab "be%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushU32BE)

theorem word_32 (d : ByteArray) (w : UInt32) : (be% d w).size = d.size + 4 := by
  show ((((d.push _).push _).push _).push _).size = _
  simp only [ByteArray.size_push]

/-- A digest has 32 bytes. -/
theorem sha256_32 (m : ByteArray) : (sha256 m).size = 32 := by
  have key : ∀ s : Sha256State, (sha256Final s).size = 32 := fun s => by
    unfold sha256Final
    dsimp only
    simp only [word_32]
    rfl
  exact key _

/-- The handler is the built-in one, with its own hash and curve, for a stack without gaps. -/
structure Derives (sys : SyscallHandler) : Prop where
  is : ∃ c : SyscallCfg, sys = solanaBuiltinSyscallHandler c ∧ c.crypto = {} ∧ c.vm.enableStackFrameGaps = false

def bytesAt (S : Mem) (o n : Nat) : ByteArray := ⟨Array.ofFn (n := n) fun i => S (o + i.val)⟩

theorem bytesAt_size (S : Mem) (o n : Nat) : (bytesAt S o n).size = n := by simp [bytesAt, ByteArray.size]

theorem bytesAt_get {S : Mem} {o n i : Nat} (h : i < n) : (bytesAt S o n).get! i = S (o + i) := by
  show (Array.ofFn (n := n) fun i => S (o + i.val))[i]! = _
  simp [h]

theorem same_bytes {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with | mk a => cases b with | mk b =>
  congr 1
  apply Array.ext hs
  intro i h1 h2
  have : a[i]! = b[i]! := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem extract_get {a : ByteArray} {i j k : Nat} (h : i + k < j) (hj : j ≤ a.size) : (a.extract i j).get! k = a.get! (i + k) := by
  have h1 : k < (a.extract i j).size := by rw [ByteArray.size_extract]; omega
  show (a.extract i j).data[k]! = a.data[i + k]!
  have h2 : (a.extract i j).data = a.data.extract i j := ByteArray.data_extract
  rw [h2]
  have h3 : k < (a.data.extract i j).size := by rw [← h2]; exact h1
  rw [getElem!_pos (a.data.extract i j) k h3, Array.getElem_extract, getElem!_pos a.data (i + k) (by show i + k < a.size; omega)]

theorem extract_at {s : VmState} (h : Sane s) {o n : Nat} (hf : o + n ≤ stackLen) : s.mem.stack.data.extract o (o + n) = bytesAt (stk s) o n := by
  have hz := h.size
  have e : (s.mem.stack.data.extract o (o + n)).size = n := by rw [ByteArray.size_extract, hz]; omega
  refine same_bytes (by rw [e, bytesAt_size]) fun i hi => ?_
  rw [e] at hi
  rw [extract_get (by omega) (by rw [hz]; exact hf), bytesAt_get hi]; rfl

theorem bytesAt_extract (S : Mem) (o n i j : Nat) (h : i ≤ j) (hj : j ≤ n) : (bytesAt S o n).extract i j = bytesAt S (o + i) (j - i) := by
  have e : ((bytesAt S o n).extract i j).size = j - i := by rw [ByteArray.size_extract, bytesAt_size]; omega
  refine same_bytes (by rw [e, bytesAt_size]) fun k hk => ?_
  rw [e] at hk
  rw [extract_get (by omega) (by rw [bytesAt_size]; exact hj), bytesAt_get (by omega), bytesAt_get hk, Nat.add_assoc]

theorem bytesAt_append (S : Mem) (o n m : Nat) : bytesAt S o n ++ bytesAt S (o + n) m = bytesAt S o (n + m) := by
  have h1 : bytesAt S o n = (bytesAt S o (n + m)).extract 0 n := by rw [bytesAt_extract _ _ _ _ _ (by omega) (by omega)]; rfl
  have h2 : bytesAt S (o + n) m = (bytesAt S o (n + m)).extract n (n + m) := by rw [bytesAt_extract _ _ _ _ _ (by omega) (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  have := bytesAt_size S o (n + m)
  refine same_bytes (by rw [ByteArray.size_extract]; omega) fun k hk => ?_
  rw [ByteArray.size_extract] at hk
  rw [extract_get (by omega) (by omega), Nat.zero_add]

/-- Words of the stack as bytes. -/
theorem bytesAt_words {S : Mem} {o : Nat} {ws : Array UInt64} (h : ∀ k, k < ws.size → readM S (o + 8 * k) .b8 = ws.getD k 0) : bytesAt S o (8 * ws.size) = wordsBytes ws := by
  refine same_bytes (by rw [bytesAt_size]; simp [wordsBytes, ByteArray.size]) fun i hi => ?_
  rw [bytesAt_size] at hi
  rw [bytesAt_get hi]
  have e : (wordsBytes ws).get! i = byteOf (ws.getD (i / 8) 0) (i % 8) := by
    show (Array.ofFn (n := 8 * ws.size) fun i => byteOf (ws.getD (i.val / 8) 0) (i.val % 8))[i]! = _
    simp [hi]
  rw [e, ← h (i / 8) (by omega), readM_is S _ .b8 (i % 8) (by omega), ite_eq_left (show i % 8 < MemWidth.b8.bytes.toNat by show i % 8 < 8; omega)]
  congr 1; omega

section
variable {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false) {s : VmState} (h : Sane s)
include hg h

theorem slice_at {a len : UInt64} {o : Nat} (ha : a.toNat = stackAt + o) (hf : o + len.toNat ≤ stackLen) : s.mem.stack.sliceOffset c.vm a len = some o := by
  unfold MemRegion.sliceOffset
  rw [hg]
  exact get_fits h.base ha (by rw [h.size]; exact hf)

theorem resolve_at {a len : UInt64} {o : Nat} (ha : a.toNat = stackAt + o) (hf : o + len.toNat ≤ stackLen) (h0 : len ≠ 0) :
    resolveReadSlice c.vm s.mem a len = some (s.mem.stack.data, o) := by
  unfold resolveReadSlice
  rw [ite_eq_right (by simpa using h0), slice_at hg h ha hf]

theorem slice_read {a len : UInt64} {o : Nat} (ha : a.toNat = stackAt + o) (hf : o + len.toNat ≤ stackLen) (h0 : len ≠ 0) :
    readGuestSlice c.vm s.mem a len = some (bytesAt (stk s) o len.toNat) := by
  unfold readGuestSlice
  rw [resolve_at hg h ha hf h0]
  dsimp only
  rw [ite_eq_right (by simpa using h0), extract_at h hf]

theorem locate_at {a len : UInt64} {o : Nat} (ha : a.toNat = stackAt + o) (hf : o + len.toNat ≤ stackLen) : locateWrite c.vm s.mem a len = some (.stack, o) := by
  unfold locateWrite
  rw [slice_at hg h ha hf]

/-- A write of a syscall to the stack. -/
theorem write_at {a : UInt64} {b : ByteArray} {o : Nat} (ha : a.toNat = stackAt + o) (hf : o + b.size ≤ stackLen) (h0 : 0 < b.size) (hs : b.size < 2 ^ 32) {m : GuestMem}
    (hw : writeGuestSlice c.vm s.mem a b = some m) :
    m = { s.mem with stack := { s.mem.stack with data := m.stack.data } } ∧ m.stack.data.size = stackLen ∧ ∀ j, m.stack.data.get! j = if o ≤ j ∧ j < o + b.size then b.get! (j - o) else s.mem.stack.data.get! j := by
  have e : (UInt64.ofNat b.size).toNat = b.size := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  unfold writeGuestSlice at hw
  rw [ite_eq_right (by rw [beq_iff_eq]; omega), ite_eq_right (by unfold UInt64.size; omega)] at hw
  unfold blitGuestSliceFrom at hw
  rw [ite_eq_right (by intro q; have q := eq_of_beq q; rw [q] at e; have : (0 : UInt64).toNat = 0 := rfl; omega), locate_at hg h ha (by rw [e]; exact hf)] at hw
  dsimp only at hw
  rw [ite_eq_left (show ((SliceDst.stack.region s.mem).writable = true) from h.wr), e] at hw
  cases hw
  have hz := h.size
  refine ⟨rfl, ?_, fun j => ?_⟩
  · show (blitBytesSlice s.mem.stack.data o b 0 b.size).size = _
    rw [blitBytesSlice_size]; exact hz
  · show (blitBytesSlice s.mem.stack.data o b 0 b.size).get! j = _
    rw [Contract.blit_get! _ _ _ _ _ (by omega) (by rw [hz]; exact hf)]
    unfold Contract.span
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add]

/-- The seeds, slice by slice. -/
theorem seeds_at {A n cnt : Nat} (hA : A + n ≤ stackLen) (hc : cnt = (n + 31) / 32) {d : Nat} (hd : d + 16 * cnt ≤ stackLen)
    (ht : ∀ j, j < cnt → (readM (stk s) (d + 16 * j) .b8).toNat = stackAt + (A + 32 * j) ∧ (readM (stk s) (d + 16 * j + 8) .b8).toNat = min 32 (n - 32 * j)) :
    ∀ k idx, idx + k = cnt → pdaSeedBytes c.vm s.mem s.mem.stack.data d k idx (bytesAt (stk s) A (min n (32 * idx))) = some (bytesAt (stk s) A n) := by
  intro k
  induction k with
  | zero => intro idx hi; rw [pdaSeedBytes, Nat.min_eq_left (by omega)]
  | succ k ih =>
    intro idx hi
    obtain ⟨t1, t2⟩ := ht idx (by omega)
    have r1 : readU64LE s.mem.stack.data (d + idx * 16) = readM (stk s) (d + 16 * idx) .b8 := by
      rw [Nat.mul_comm idx]; exact region_read s.mem.stack .b8 _
    have r2 : readU64LE s.mem.stack.data (d + idx * 16 + 8) = readM (stk s) (d + 16 * idx + 8) .b8 := by
      rw [Nat.mul_comm idx]; exact region_read s.mem.stack .b8 _
    rw [pdaSeedBytes]
    dsimp only
    rw [r1, r2]
    generalize readM (stk s) (d + 16 * idx) .b8 = p at t1
    generalize readM (stk s) (d + 16 * idx + 8) .b8 = l at t2
    have e32 : (32 : UInt64).toNat = 32 := rfl
    have ez : (0 : UInt64).toNat = 0 := rfl
    rw [ite_eq_right (by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, e32]; omega), slice_read hg h t1 (by omega) (fun e => by rw [e, ez] at t2; omega)]
    dsimp only
    have : bytesAt (stk s) A (min n (32 * idx)) ++ bytesAt (stk s) (A + 32 * idx) l.toNat = bytesAt (stk s) A (min n (32 * (idx + 1))) := by
      rw [Nat.min_eq_right (by omega), bytesAt_append]
      congr 1; omega
    rw [this]
    exact ih (idx + 1) (by omega)

/-- What the call reads: the seeds and the program's address. -/
theorem inputs_at {A n cnt : Nat} (hn : 0 < n) (hA : A + n + 32 ≤ stackLen) (hc : cnt = (n + 31) / 32) {d : Nat} (hd : d + 16 * cnt ≤ stackLen) {mx : UInt64} (hm : cnt ≤ 15) (hmx : 15 ≤ mx)
    (h1 : (s.getReg 1).toNat = stackAt + d) (h2 : (s.getReg 2).toNat = cnt) (h3 : (s.getReg 3).toNat = stackAt + (A + n))
    (ht : ∀ j, j < cnt → (readM (stk s) (d + 16 * j) .b8).toNat = stackAt + (A + 32 * j) ∧ (readM (stk s) (d + 16 * j + 8) .b8).toNat = min 32 (n - 32 * j)) {p : ByteArray × ByteArray}
    (hp : pdaInputs c s mx = some p) : p = (bytesAt (stk s) A n, bytesAt (stk s) (A + n) 32) := by
  unfold pdaInputs at hp
  split at hp
  · cases hp
  have e16 : (s.getReg 2 * 16).toNat = 16 * cnt := by
    rw [UInt64.toNat_mul, h2, show (16 : UInt64).toNat = 16 from rfl]; omega
  have ez : (0 : UInt64).toNat = 0 := rfl
  have hle := UInt64.le_iff_toNat_le.mp hmx
  rw [show (15 : UInt64).toNat = 15 from rfl] at hle
  unfold pdaRead at hp
  rw [ite_eq_right (by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; omega), resolve_at hg h h1 (by rw [e16]; omega) (fun e => by rw [e, ez] at e16; omega)] at hp
  dsimp only at hp
  have e0 : ByteArray.empty = bytesAt (stk s) A (min n (32 * 0)) := by rw [Nat.mul_zero, Nat.min_zero]; rfl
  rw [h2, e0, seeds_at hg h (by omega) hc hd ht cnt 0 (by omega)] at hp
  dsimp only at hp
  rw [slice_read hg h h3 (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega) (by decide)] at hp
  cases hp; rfl

end

/-! ## The calls -/

/-- After derivation the PC, frames, non-stack memory and registers other
than `r0` agree. `r0` is zero. Stack bytes change only for the address
and the optional bump. This record gives no CU charge or equality of
return data, return program ID or fault fields. -/
structure Derived (s t : VmState) (o b : Nat) (find : Bool) (h : ByteArray) (bump : UInt8) : Prop where
  sane : Sane t
  pc : t.pc = s.pc
  frames : t.frames = s.frames
  r0 : t.getReg 0 = 0
  regs : ∀ d : Reg, d ≠ 0 → t.getReg d = s.getReg d
  mem : ∀ j, stk t j = if o ≤ j ∧ j < o + 32 then h.get! (j - o) else if find = true ∧ j = b then bump else stk s j
  rest : ∀ g : MemRegion, { t.mem with stack := g } = { s.mem with stack := g }

theorem consume_same {s u : VmState} {x : UInt64} (h : consumeCu s x = some u) : ∃ k, u = { s with cu := k } := by
  unfold consumeCu at h
  split at h
  · cases h
  · cases h; exact ⟨_, rfl⟩

theorem set_sane {s : VmState} (h : Sane s) {m : GuestMem} (e : m = { s.mem with stack := { s.mem.stack with data := m.stack.data } }) (hz : m.stack.data.size = stackLen) (k : Int64) (d : Reg) (v : UInt64) :
    Sane ({ s with cu := k, mem := m }.setReg d v) := by
  refine ⟨setReg_size _ _ (show 11 ≤ s.regs.size from h.regs), ?_, hz, ?_⟩
  · show m.stack.vaddr = _; rw [e]; exact h.base
  · show m.stack.writable = _; rw [e]; exact h.wr

theorem one_ne {t : VmState} (h : 11 ≤ t.regs.size) (e : (t.setReg 0 1).getReg 0 = 0) : False := by
  rw [setReg_get h (by decide), ite_eq_left rfl] at e; cases e

theorem crypto_sha (x : ByteArray) : ({} : Crypto).sha256 x = sha256 x := by with_reducible rfl
theorem crypto_curve (x : ByteArray) : ({} : Crypto).onCurve x = ed25519OnCurve x := by with_reducible rfl
theorem hash_fold (a b : ByteArray) : sha256 (a ++ b ++ pdaMarker) = addressHash a b := by unfold addressHash; with_reducible rfl

theorem found {sd p : ByteArray} : ∀ (n i k : Nat) (d : ByteArray), pdaFind {} sd p i n = some (k, d) → k < i + n ∧ ∃ m, d = sha256 m
  | 0, _, _, _, h => by cases h
  | n + 1, i, k, d, h => by
    unfold pdaFind at h
    dsimp only at h
    split at h
    · have := found n (i + 1) k d h; exact ⟨by omega, this.2⟩
    · cases h; exact ⟨by omega, _, rfl⟩

theorem create_cont {sys : SyscallHandler} (hD : Derives sys) {s t : VmState} (h : Sane s) {A n cnt d o : Nat} (hn : 0 < n) (hA : A + n + 32 ≤ stackLen) (hc : cnt = (n + 31) / 32) (hd : d + 16 * cnt ≤ stackLen)
    (hm : cnt ≤ 15) (h1 : (s.getReg 1).toNat = stackAt + d) (h2 : (s.getReg 2).toNat = cnt) (h3 : (s.getReg 3).toNat = stackAt + (A + n)) (h4 : (s.getReg 4).toNat = stackAt + o) (ho : o + 32 ≤ stackLen)
    (ht : ∀ j, j < cnt → (readM (stk s) (d + 16 * j) .b8).toNat = stackAt + (A + 32 * j) ∧ (readM (stk s) (d + 16 * j + 8) .b8).toNat = min 32 (n - 32 * j))
    (he : sys SYS_SOL_CREATE_PROGRAM_ADDRESS s = .cont t) (h0 : t.getReg 0 = 0) :
    ed25519OnCurve (addressHash (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32)) = false ∧
      Derived s t o 0 false (addressHash (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32)) 0 := by
  obtain ⟨c, rfl, hcr, hg⟩ := hD.is
  have e : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS s = handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS s := rfl
  rw [e] at he
  unfold handlePdaSyscall at he
  rw [ite_eq_left (by decide)] at he
  cases hp : pdaInputs c s 16 with
  | none => rw [hp] at he; cases he
  | some p =>
  rw [hp, inputs_at hg h hn hA hc hd hm (by decide) h1 h2 h3 ht hp] at he
  dsimp only at he
  cases hu : consumeCu s pdaUnits with
  | none => rw [hu] at he; cases he
  | some u =>
  rw [hu] at he
  obtain ⟨k, rfl⟩ := consume_same hu
  dsimp only at he
  rw [hcr, crypto_sha, crypto_curve, hash_fold] at he
  have z32 : (addressHash (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32)).size = 32 := by unfold addressHash; exact sha256_32 _
  generalize addressHash (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32) = H at he z32 ⊢
  split at he
  · -- a point of the curve
    unfold sysvarWrite at he
    split at he
    · cases he
    · cases he
      exact (one_ne (show 11 ≤ s.regs.size from h.regs) h0).elim
  · rename_i hcv
    refine ⟨Bool.eq_false_iff.mpr hcv, ?_⟩
    unfold sysvarWrite at he
    split at he
    · cases he
    · rename_i m hw
      cases he
      have hu' : Sane { s with cu := k } := ⟨h.regs, h.base, h.size, h.wr⟩
      obtain ⟨w1, w2, w3⟩ := write_at hg hu' h4 (by rw [z32]; exact ho) (by rw [z32]; decide) (by rw [z32]; decide) hw
      refine ⟨set_sane h w1 w2 _ _ _, rfl, rfl, h0, fun d hd => vmState_getReg_setReg_ne _ _ _ _ hd, fun j => ?_, fun g => ?_⟩
      · show m.stack.data.get! j = _
        rw [w3, z32]
        simp only [Bool.false_eq_true, false_and, ite_false]
        rfl
      · show { m with stack := g } = _; rw [w1]

theorem find_cont {sys : SyscallHandler} (hD : Derives sys) {s t : VmState} (h : Sane s) {A n cnt d o b : Nat} (hn : 0 < n) (hA : A + n + 32 ≤ stackLen) (hc : cnt = (n + 31) / 32) (hd : d + 16 * cnt ≤ stackLen)
    (hm : cnt ≤ 15) (h1 : (s.getReg 1).toNat = stackAt + d) (h2 : (s.getReg 2).toNat = cnt) (h3 : (s.getReg 3).toNat = stackAt + (A + n)) (h4 : (s.getReg 4).toNat = stackAt + o) (ho : o + 32 ≤ stackLen)
    (h5 : (s.getReg 5).toNat = stackAt + b) (hb : b + 1 ≤ stackLen) (hap : b < o ∨ o + 32 ≤ b)
    (ht : ∀ j, j < cnt → (readM (stk s) (d + 16 * j) .b8).toNat = stackAt + (A + 32 * j) ∧ (readM (stk s) (d + 16 * j + 8) .b8).toNat = min 32 (n - 32 * j))
    (he : sys SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = .cont t) (h0 : t.getReg 0 = 0) :
    ∃ k a, findAddress (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32) = some (k, a) ∧ a.size = 32 ∧ k < 255 ∧ Derived s t o b true a (255 - k).toUInt8 := by
  obtain ⟨c, rfl, hcr, hg⟩ := hD.is
  have e : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s := rfl
  rw [e] at he
  unfold handlePdaSyscall at he
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at he
  cases hp : pdaInputs c s 15 with
  | none => rw [hp] at he; cases he
  | some p =>
  rw [hp, inputs_at hg h hn hA hc hd hm (by decide) h1 h2 h3 ht hp] at he
  dsimp only at he
  rw [hcr] at he
  cases hf : pdaFind {} (bytesAt (stk s) A n) (bytesAt (stk s) (A + n) 32) 0 255 with
  | none =>
    rw [hf] at he
    dsimp only at he
    split at he
    · cases he
    · rename_i u hu
      obtain ⟨k, rfl⟩ := consume_same hu
      unfold sysvarWrite at he
      split at he
      · cases he
      · cases he
        exact (one_ne (show 11 ≤ s.regs.size from h.regs) h0).elim
  | some r =>
    obtain ⟨k, a⟩ := r
    rw [hf] at he
    dsimp only at he
    obtain ⟨hk, x, hx⟩ := found _ _ _ _ hf
    have z32 : a.size = 32 := by rw [hx]; exact sha256_32 x
    split at he
    · cases he
    · rename_i u hu
      obtain ⟨cu, rfl⟩ := consume_same hu
      split at he
      · cases he
      split at he
      · cases he
      · rename_i m1 hw1
        have hu' : Sane { s with cu := cu } := ⟨h.regs, h.base, h.size, h.wr⟩
        obtain ⟨w1, w2, w3⟩ := write_at hg hu' h4 (by rw [z32]; exact ho) (by rw [z32]; decide) (by rw [z32]; decide) hw1
        have hs1 : Sane { s with cu := cu, mem := m1 } := ⟨h.regs, by show m1.stack.vaddr = _; rw [w1]; exact h.base, w2, by show m1.stack.writable = _; rw [w1]; exact h.wr⟩
        unfold sysvarWrite at he
        split at he
        · cases he
        · rename_i m2 hw2
          cases he
          obtain ⟨v1, v2, v3⟩ := write_at hg hs1 h5 (b := ⟨#[(255 - k).toUInt8]⟩) hb (Nat.lt_succ_self 0) (show 1 < 2 ^ 32 by decide) hw2
          refine ⟨k, a, hf, z32, by omega, ⟨setReg_size _ _ (show 11 ≤ s.regs.size from h.regs), ?_, v2, ?_⟩, rfl, rfl, h0, fun d hd => vmState_getReg_setReg_ne _ _ _ _ hd, fun j => ?_, fun g => ?_⟩
          · show m2.stack.vaddr = _; rw [v1]; exact hs1.base
          · show m2.stack.writable = _; rw [v1]; exact hs1.wr
          · show m2.stack.data.get! j = _
            have e1 : (ByteArray.mk #[(255 - k).toUInt8]).size = 1 := rfl
            rw [v3, e1]
            show (if _ then _ else m1.stack.data.get! j) = _
            rw [w3, z32]
            by_cases hj : j = b
            · subst hj
              rw [ite_eq_left ⟨Nat.le_refl _, by omega⟩, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self]; rfl
            · rw [ite_eq_right (by omega), ite_eq_right (c := true = true ∧ j = b) (fun h => hj h.2)]; rfl
          · show { m2 with stack := g } = _; rw [v1]; show { m1 with stack := g } = _; rw [w1]

theorem derive_notOk {sys : SyscallHandler} (hD : Derives sys) {s t : VmState} {x : UInt32} (hx : x = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ x = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS) {q : ExitCode} (he : sys x s = .halt q t) : q ≠ .ok := by
  obtain ⟨c, rfl, -, -⟩ := hD.is
  intro e
  subst e
  have : handlePdaSyscall c x s = .halt .ok t := by rcases hx with rfl | rfl <;> exact he
  unfold handlePdaSyscall sysvarWrite at this
  repeat' split at this
  all_goals first | cases this | (dsimp only at this; repeat' split at this) <;> cases this

#trjitt_verify_axioms find_cont
#trjitt_verify_axioms create_cont

end Trjitt.Decompile.TapeCode
