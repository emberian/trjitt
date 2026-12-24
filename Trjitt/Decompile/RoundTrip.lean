import Trjitt.Analysis.SerializeLayout
import Trjitt.Decompile.AlgebraicFastLane
import Trjitt.Decompile.Layout
import Trjitt.Decompile.Memory
import Trjitt.Decompile.SymBits

/-!
# Accounts through the input buffer and back

A theorem about a program speaks of the bytes of the input buffer. A theorem about a
transaction (`FastLane.runInstr`, `FastLane.execTx`) speaks of accounts. This file connects them.

* `Rec b h x`: the buffer `b` holds account `x` in the record at `h`. `record` shows that the
  serializer puts every account there that is not a repetition of an earlier one.
* `readAccount_eq`: what the runtime reads back from a record after the run.
* `Rec.unchanged`: a record no store touched reads back as the account that went in.
-/

namespace Trjitt.Decompile.RoundTrip
open Sbpf SvmSyscalls Analysis FastLane Layout
open Sym (byteBit readU64_bit u64_shr_bit)

/-! ## Words and bytes -/

theorem write64_get! (b : ByteArray) (i : Nat) (v : UInt64) (j : Nat) :
    (write64 b i v).get! j =
      if i ≤ j ∧ j < i + 8 ∧ j < b.size then leByte v (j - i) else b.get! j := by
  rw [write64, DiscreteExtRegions.writeBytesLE_b8_eq_writeU64LE, writeU64LE_get!]

theorem read64_congr {b c : ByteArray} {i j : Nat}
    (h : ∀ k, k < 8 → b.get! (i + k) = c.get! (j + k)) : readU64LE b i = readU64LE c j := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readU64_bit, readU64_bit]
  unfold byteBit
  rw [h (k / 8) (by omega)]

theorem leByte_read (b : ByteArray) (i k : Nat) (hk : k < 8) :
    leByte (readU64LE b i) k = b.get! (i + k) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have e : (8 * k).toUInt64.toNat = 8 * k := by
    show (UInt64.ofNat (8 * k)).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold leByte
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, u64_shr_bit _ _ (by omega), e, readU64_bit]
  unfold byteBit
  have a : (8 * k + n) / 8 = k := by omega
  have c : (8 * k + n) % 8 = n := by omega
  simp [hn, a, c, show 8 * k + n < 64 by omega]

/-- Storing what is there changes nothing. -/
theorem write64_same {b : ByteArray} {i : Nat} {v : UInt64} (h : readU64LE b i = v) :
    write64 b i v = b := by
  refine byteArray_ext_get! (write64_size ..) fun j _ => ?_
  rw [write64_get!]
  split
  · rename_i c
    rw [← h, leByte_read _ _ _ (by omega), show i + (j - i) = j by omega]
  · rfl

theorem read64_write64_ne (b : ByteArray) (v : UInt64) {i j : Nat} (h : i + 8 ≤ j ∨ j + 8 ≤ i) :
    readU64LE (write64 b i v) j = readU64LE b j :=
  read64_congr fun k hk => by rw [write64_get!, ite_eq_right (by omega)]

/-! ## Records -/

/-- `b` holds account `x` in the record at `h`. -/
structure Rec (b : ByteArray) (h : Nat) (x : SolanaAccountInput) : Prop where
  marker : b.get! h = 255
  signer : b.get! (h + 1) = flagByte x.isSigner
  key : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 8 + i) = readU64LE x.key i
  owner : ∀ k, k < 32 → b.get! (h + 40 + k) = x.owner.get! k
  lamports : readU64LE b (h + 72) = x.lamports
  len : readU64LE b (h + 80) = x.data.size.toUInt64
  data : ∀ k, k < x.data.size → b.get! (h + 88 + k) = x.data.get! k
  fits : h + 88 + x.data.size + 10240 ≤ b.size

variable {b out : ByteArray} {h : Nat} {x : SolanaAccountInput}

theorem Rec.word (R : Rec b h x) (i : Nat) (hi : i + 8 ≤ x.data.size) :
    readU64LE b (h + 88 + i) = readU64LE x.data i :=
  read64_congr fun k hk => by rw [Nat.add_assoc, R.data _ (by omega)]

theorem Rec.ownerWord (R : Rec b h x) (i : Nat) (hi : i + 8 ≤ 32) :
    readU64LE b (h + 40 + i) = readU64LE x.owner i :=
  read64_congr fun k hk => by rw [Nat.add_assoc, R.owner _ (by omega)]

/-- The serializer writes a record for every account that does not repeat an earlier one. -/
theorem record (pid : ByteArray) (accts : Array SolanaAccountInput) (ix : ByteArray)
    (nd : NoDups accts) {i : Nat} (hi : i < accts.size) :
    Rec (serializeSolanaInput pid accts ix).1 (acctOff 10240 accts i) accts[i]! where
  marker := serialize_marker 10240 pid accts ix hi (nd i hi)
  signer := serialize_isSigner 10240 pid accts ix hi (nd i hi)
  key j hj := read64_congr fun k hk => by
    rw [Nat.add_assoc (acctOff 10240 accts i + 8)]
    exact serialize_key_get! 10240 pid accts ix hi (nd i hi) (by omega)
  owner k hk := serialize_owner_get! 10240 pid accts ix hi (nd i hi) hk
  lamports := serialize_lamports 10240 pid accts ix hi (nd i hi)
  len := serialize_dataLen 10240 pid accts ix hi (nd i hi)
  data k hk := serialize_data_get! 10240 pid accts ix hi (nd i hi) hk
  fits := by
    have e : (serializeSolanaInput pid accts ix).1.size = specSize 10240 accts ix :=
      serialize_size 10240 pid accts ix
    have s := acctOff_succ_le 10240 accts hi
    rw [recSize_of_none (nd i hi), rentOffset_def] at s
    rw [e]
    unfold specSize pidOff ixOff ixLenOff
    omega

/-! ## Reading back -/

/-- What the runtime reads from the record at `h`, given its bytes. -/
theorem readAccount_eq {pre : AccountState} {lam : UInt64} {data : ByteArray}
    (small : pre.data.size < 2 ^ 64) (own : pre.owner.size = 32) (size : data.size = pre.data.size)
    (fits : h + 88 + pre.data.size ≤ out.size)
    (hl : readU64LE out (h + 72) = lam)
    (hn : readU64LE out (h + 80) = pre.data.size.toUInt64)
    (ho : ∀ k, k < 32 → out.get! (h + 40 + k) = pre.owner.get! k)
    (hd : ∀ k, k < pre.data.size → out.get! (h + 88 + k) = data.get! k) :
    readAccount out h pre = some { pre with lamports := lam, data } := by
  have n : (readU64LE out (h + 80)).toNat = pre.data.size := by
    rw [hn]
    show (UInt64.ofNat pre.data.size).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have ext : ∀ i m : Nat, i + m ≤ out.size → ∀ c : ByteArray, c.size = m →
      (∀ k, k < m → out.get! (i + k) = c.get! k) → out.extract i (i + m) = c := by
    intro i m hm c hc e
    have hs : (out.extract i (i + m)).size = m := by rw [ByteArray.size_extract]; omega
    refine byteArray_ext_get! (hs.trans hc.symm) fun k hk => ?_
    rw [hs] at hk
    rw [← e k hk]
    change (out.extract i (i + m)).data[k]! = out.data[i + k]!
    rw [ByteArray.data_extract]
    have hod : out.data.size = out.size := rfl
    rw [getElem!_pos _ _ (by rw [Array.size_extract]; omega), getElem!_pos _ _ (by omega),
      Array.getElem_extract]
  unfold readAccount
  rw [n, ite_eq_left (by omega), hl, ext (h + 88) _ fits data size hd,
    show h + 72 = h + 40 + 32 from rfl, ext (h + 40) 32 (by omega) _ own ho]

/-- A record with the lamports, length, owner and data that went in reads back as the account. -/
theorem Rec.unchanged {tx : Tx} {ka : Pubkey × AccountState} (R : Rec b h (toInput tx ka))
    (small : ka.2.data.size < 2 ^ 64) (own : ka.2.owner.size = 32) (size : out.size = b.size)
    (same : ∀ k, 40 ≤ k → k < 88 + ka.2.data.size → out.get! (h + k) = b.get! (h + k)) :
    readAccount out h ka.2 = some ka.2 := by
  have w : ∀ i, 40 ≤ i → i + 8 ≤ 88 → readU64LE out (h + i) = readU64LE b (h + i) := fun i h1 h2 =>
    read64_congr fun k hk => by rw [Nat.add_assoc]; exact same _ (by omega) (by omega)
  have f : h + 88 + ka.2.data.size + 10240 ≤ b.size := R.fits
  exact readAccount_eq small own rfl (by omega) ((w 72 (by omega) (by omega)).trans R.lamports)
    ((w 80 (by omega) (by omega)).trans R.len)
    (fun k hk => by rw [Nat.add_assoc, same _ (by omega) (by omega), ← Nat.add_assoc]; exact R.owner k hk)
    (fun k hk => by rw [Nat.add_assoc, same _ (by omega) (by omega), ← Nat.add_assoc]; exact R.data k hk)

/-- **The round trip.** Serialize any accounts, none of them twice, and read each one back from
the buffer: it is the account that went in. -/
theorem serialize_readAccount (tx : Tx) (pid : Pubkey) (accs : List (Pubkey × AccountState))
    (ix : ByteArray) (nd : NoDups (accs.toArray.map (toInput tx))) {i : Nat} (hi : i < accs.length)
    (small : accs[i].2.data.size < 2 ^ 64) (own : accs[i].2.owner.size = 32) :
    readAccount (serializeSolanaInput pid (accs.toArray.map (toInput tx)) ix).1
      (acctOff 10240 (accs.toArray.map (toInput tx)) i) accs[i].2 = some accs[i].2 := by
  have R := record pid (accs.toArray.map (toInput tx)) ix nd (i := i) (by simpa using hi)
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_map, List.getElem_toArray] at R
  exact R.unchanged small own rfl fun _ _ _ => rfl

#trjitt_verify_axioms record
#trjitt_verify_axioms Rec.unchanged
#trjitt_verify_axioms serialize_readAccount
#trjitt_verify_axioms write64_same
end Trjitt.Decompile.RoundTrip
