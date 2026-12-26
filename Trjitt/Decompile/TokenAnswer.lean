import Trjitt.Decompile.RoundTrip
import Trjitt.Decompile.TokenKernel
import Trjitt.Decompile.Transfer
import Trjitt.Decompile.TransferOwner
import Trjitt.Decompile.Checked
import Trjitt.Decompile.CheckedOwner

/-!
# What the token fast path rests on

* `Certificate`: an ELF file whose code has the twelve transfer paths of SPL Token.
* `moved`: the input buffer after a transfer; `moved_src`, `moved_dst` and `moved_other` read the
  accounts back from it.
* `transferAnswer` and `checkedAnswer`: `TokenKernel` on the fields of accounts, and what follows
  from an answer other than 0.

`VerifiedTokenFastPath` puts them together.
-/

namespace Trjitt.Decompile.TokenFastPath
open Sbpf SvmSyscalls Analysis FastLane Layout SplToken RoundTrip MainnetBench

set_option maxRecDepth 48000

/-! ## The program -/

/-- The twelve paths, instruction by instruction. -/
def Codes (t : ByteArray) : Prop :=
  (transferCode t ∧ transferDelegateCode t ∧ transferNativeCode t ∧ transferNativeDelegateCode t ∧
    transferZeroCode t ∧ transferZeroDelegateCode t) ∧
  transferCheckedCode t ∧ checkedDelegateCode t ∧ checkedNativeCode t ∧ checkedNativeDelegateCode t ∧
    checkedZeroCode t ∧ checkedZeroDelegateCode t

instance (t : ByteArray) : Decidable (Codes t) := by unfold Codes; infer_instance

/-- An ELF file whose relocated text has the twelve paths, verified with the configuration the
runtime runs it with. That depends on the feature `virtual_address_space_adjustments`: with it, as on
mainnet, frames lie side by side, without it there is a gap behind each. What is proved of a
certificate holds for the setting it was made with. -/
structure Certificate (elf : ByteArray) where
  vasAdjust : Bool
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  start : image.entryPc = 225
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image vasAdjust) = .ok prog
  codes : Codes image.text

def certify (elf : ByteArray) (vasAdjust : Bool := true) : Except String (Certificate elf) :=
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if he : image.entryPc = 225 then
        if hc : Codes image.text then
          match hp : verifyProgramWithConfig image.version image.text image.entryPc
              (AgaveConfig.forElf image vasAdjust) with
          | .ok p => return ⟨vasAdjust, image, p, hl, hv, he, hp, hc⟩
          | .error _ => throw "sBPF verification failed"
        else throw "relocated text does not have the certified transfer paths"
      else throw "unexpected entry PC"
    else throw "unexpected sBPF version"

/-- From the runtime's first machine on input `b`, the program ends well after `n` steps, at one
compute unit each, and leaves `data` in the input region. -/
def Ran (image : LoadedElf) (prog : VerifiedProgram) (b : ByteArray) (r2 : UInt64) (n : Nat)
    (data : ByteArray) : Prop :=
  ∀ (sys : SyscallHandler) (fuel : Nat) (cu : Int64), n ≤ fuel → (n : Int) ≤ cu.toInt →
    ∃ st, runFuel prog sys fuel (scenarioVm image prog b cu r2) = .halt .ok st ∧
      st.getReg 0 = 0 ∧ st.mem.input.data = data ∧ st.cu = cu - Int64.ofInt n

variable {elf : ByteArray} (c : Certificate elf) {b : ByteArray} {r2 : UInt64} {n : Nat} {t : Snap}
include c

theorem Certificate.decoded : Decoded c.prog .v0 c.image.text false ∧ c.prog.entryPc = 225 ∧
    c.prog.cfg = AgaveConfig.forElf c.image c.vasAdjust := by
  have hv := c.verified
  rw [c.version] at hv
  obtain ⟨hd, he, hc⟩ := decoded_config _ hv
  exact ⟨hd, he.trans c.start, hc⟩

theorem Certificate.first (cu : Int64) : (entry 225 b 0x200001000 r2).vm
    (scenarioVm c.image c.prog b cu r2) cu = scenarioVm c.image c.prog b cu r2 := by
  rw [← c.decoded.2.1]
  dsimp only [scenarioVm]
  rw [c.version]
  rfl

theorem Certificate.below (cu : Int64) : StackBelow (scenarioVm c.image c.prog b cu r2) := by
  simp only [StackBelow, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version]
  split <;> decide

theorem Certificate.ran (h : Returns c.prog (entry 225 b 0x200001000 r2) n t) (z : t.get 0 = 0) :
    Ran c.image c.prog b r2 n t.data := by
  intro sys fuel cu hf hc
  have r := h sys _ cu (fuel - n) (c.below (b := b) (r2 := r2) cu) hc
  rw [Nat.sub_add_cancel hf, c.first] at r
  exact ⟨_, r, z, rfl, rfl⟩

theorem Certificate.ranStack {ws : List (UInt64 × UInt64)}
    (h : StackReturns c.prog 0x200001000 [18446744073709549536] (entry 225 b 0x200001000 r2) n t ws)
    (z : t.get 0 = 0) : Ran c.image c.prog b r2 n t.data := by
  intro sys fuel cu hf hc
  have slot : ∀ k ∈ [(18446744073709549536 : UInt64)],
      Slot c.prog.cfg (scenarioVm c.image c.prog b cu r2) (0x200001000 + k) := by
    intro k hk
    rw [List.mem_singleton] at hk
    subst hk
    rw [c.decoded.2.2]
    simp only [Slot, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version,
      AgaveConfig.forElf]
    cases c.vasAdjust <;> split <;> decide
  have r := h sys _ cu (fuel - n) (c.below (b := b) (r2 := r2) cu) slot hc
  rw [Nat.sub_add_cancel hf, c.first] at r
  exact ⟨_, r, z, rfl, rfl⟩

omit c

/-! ## The stores -/

/-- The input after a transfer of `a` between the token accounts at records `s` and `d`. -/
def moved (b : ByteArray) (s d : Nat) (native : Bool) (a : UInt64) : ByteArray :=
  let b' := write64 (write64 b (s + 152) (readU64LE b (s + 152) - a)) (d + 152)
    (readU64LE b (d + 152) + a)
  if native then write64 (write64 b' (s + 72) (readU64LE b (s + 72) - a)) (d + 72)
    (readU64LE b (d + 72) + a) else b'

theorem moved_size (b : ByteArray) (s d : Nat) (native : Bool) (a : UInt64) :
    (moved b s d native a).size = b.size := by
  unfold moved; split <;> simp

theorem moved_zero (b : ByteArray) (s d : Nat) (native : Bool) : moved b s d native 0 = b := by
  have e : ∀ i, write64 b i (readU64LE b i - 0) = b := fun i => write64_same (UInt64.sub_zero _).symm
  have f : ∀ i, write64 b i (readU64LE b i + 0) = b := fun i => write64_same (UInt64.add_zero _).symm
  unfold moved
  simp only [e, f, ite_self]

/-- Every byte of the input after a transfer. -/
theorem moved_get! {b : ByteArray} {s d : Nat} (native : Bool) (a : UInt64) (apart : s + 160 ≤ d)
    (fits : d + 160 ≤ b.size) (j : Nat) :
    (moved b s d native a).get! j =
      if s + 152 ≤ j ∧ j < s + 160 then leByte (readU64LE b (s + 152) - a) (j - (s + 152))
      else if d + 152 ≤ j ∧ j < d + 160 then leByte (readU64LE b (d + 152) + a) (j - (d + 152))
      else if native = true ∧ s + 72 ≤ j ∧ j < s + 80 then leByte (readU64LE b (s + 72) - a) (j - (s + 72))
      else if native = true ∧ d + 72 ≤ j ∧ j < d + 80 then leByte (readU64LE b (d + 72) + a) (j - (d + 72))
      else b.get! j := by
  have two : (write64 (write64 b (s + 152) (readU64LE b (s + 152) - a)) (d + 152)
      (readU64LE b (d + 152) + a)).get! j =
      if s + 152 ≤ j ∧ j < s + 160 then leByte (readU64LE b (s + 152) - a) (j - (s + 152))
      else if d + 152 ≤ j ∧ j < d + 160 then leByte (readU64LE b (d + 152) + a) (j - (d + 152))
      else b.get! j := by
    rw [write64_get!, write64_get!, write64_size]
    by_cases h1 : s + 152 ≤ j ∧ j < s + 160
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : d + 152 ≤ j ∧ j < d + 160
      · rw [ite_eq_left (by omega), ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
  unfold moved
  cases native
  · rw [ite_eq_right (by decide), two, ite_eq_right (c := false = true ∧ _) (by simp),
      ite_eq_right (c := false = true ∧ _) (by simp)]
  · rw [ite_eq_left rfl, write64_get!, write64_get!, two]
    simp only [write64_size, true_and]
    by_cases h1 : s + 152 ≤ j ∧ j < s + 160
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : d + 152 ≤ j ∧ j < d + 160
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : s + 72 ≤ j ∧ j < s + 80
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h3]
        · rw [ite_eq_right h3]
          by_cases h4 : d + 72 ≤ j ∧ j < d + 80
          · rw [ite_eq_left (by omega), ite_eq_left h4]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4]

/-- `x` after `a` left it. -/
def debited (x : AccountState) (a : UInt64) : AccountState :=
  { x with lamports := if x.data.get! 109 = 1 then x.lamports - a else x.lamports
           data := write64 x.data 64 (readU64LE x.data 64 - a) }

/-- `x` after `a` arrived, with its lamports if the transfer is one of wrapped SOL. The program adds
modulo 2^64. -/
def credited (x : AccountState) (native : Bool) (a : UInt64) : AccountState :=
  { x with lamports := if native then x.lamports + a else x.lamports
           data := write64 x.data 64 (readU64LE x.data 64 + a) }

section Read
variable {tx : Tx} {S D : Pubkey × AccountState} {s d : Nat} {a : UInt64}

theorem moved_src (R : Rec b s (toInput tx S)) (hs : S.2.data.size = 165) (own : S.2.owner.size = 32)
    (apart : s + 10493 ≤ d) (fits : d + 160 ≤ b.size) :
    readAccount (moved b s d (S.2.data.get! 109 == 1) a) s S.2 = some (debited S.2 a) := by
  have w : readU64LE b (s + 152) = readU64LE S.2.data 64 := R.word 64 (by show 64 + 8 ≤ S.2.data.size; omega)
  have l : readU64LE b (s + 72) = S.2.lamports := R.lamports
  have g := moved_get! (S.2.data.get! 109 == 1) a (show s + 160 ≤ d by omega) fits
  rw [w, l] at g
  have k : ∀ j, ¬(152 ≤ j ∧ j < 160) → ¬(72 ≤ j ∧ j < 80) → j < 10493 →
      (moved b s d (S.2.data.get! 109 == 1) a).get! (s + j) = b.get! (s + j) := by
    intro j h1 h2 h3
    rw [g, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine readAccount_eq (by omega) own (by rw [write64_size]) (by rw [moved_size]; omega) ?_ ?_ ?_ ?_
  · refine readU64LE_of_leBytes _ _ _ fun i hi => ?_
    rw [g, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases nat : S.2.data.get! 109 = 1
    · rw [ite_eq_left ⟨beq_iff_eq.mpr nat, by omega, by omega⟩, ite_eq_left nat, Nat.add_sub_cancel_left]
    · rw [ite_eq_right (fun e => nat (beq_iff_eq.mp e.1)), ite_eq_right (by omega), ite_eq_right nat, ← l,
        leByte_read _ _ _ hi]
  · rw [← show _ = S.2.data.size.toUInt64 from R.len]
    exact read64_congr fun i hi => by rw [Nat.add_assoc]; exact k _ (by omega) (by omega) (by omega)
  · intro i hi
    rw [Nat.add_assoc, k _ (by omega) (by omega) (by omega), ← Nat.add_assoc]
    exact R.owner i hi
  · intro i hi
    rw [write64_get!]
    split
    · rw [g, ite_eq_left (by omega)]; congr 1; omega
    · rw [Nat.add_assoc, k _ (by omega) (by omega) (by omega), ← Nat.add_assoc]
      exact R.data i hi

theorem moved_dst {native : Bool} (R : Rec b d (toInput tx D)) (hs : D.2.data.size = 165)
    (own : D.2.owner.size = 32) (apart : s + 10493 ≤ d) :
    readAccount (moved b s d native a) d D.2 = some (credited D.2 native a) := by
  have w : readU64LE b (d + 152) = readU64LE D.2.data 64 := R.word 64 (by show 64 + 8 ≤ D.2.data.size; omega)
  have l : readU64LE b (d + 72) = D.2.lamports := R.lamports
  have fits : d + 88 + D.2.data.size + 10240 ≤ b.size := R.fits
  have g := moved_get! native a (show s + 160 ≤ d by omega) (show d + 160 ≤ b.size by omega)
  rw [w, l] at g
  have k : ∀ j, ¬(152 ≤ j ∧ j < 160) → ¬(72 ≤ j ∧ j < 80) →
      (moved b s d native a).get! (d + j) = b.get! (d + j) := by
    intro j h1 h2
    rw [g, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine readAccount_eq (by omega) own (by rw [write64_size]) (by rw [moved_size]; omega) ?_ ?_ ?_ ?_
  · refine readU64LE_of_leBytes _ _ _ fun i hi => ?_
    rw [g, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases native
    · rw [ite_eq_right (by simp), ite_eq_right (by decide), ← l, leByte_read _ _ _ hi]
    · rw [ite_eq_left ⟨rfl, by omega, by omega⟩, Nat.add_sub_cancel_left]; rfl
  · rw [← show _ = D.2.data.size.toUInt64 from R.len]
    exact read64_congr fun i hi => by rw [Nat.add_assoc]; exact k _ (by omega) (by omega)
  · intro i hi
    rw [Nat.add_assoc, k _ (by omega) (by omega), ← Nat.add_assoc]
    exact R.owner i hi
  · intro i hi
    rw [write64_get!]
    split
    · rw [g, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [Nat.add_assoc, k _ (by omega) (by omega), ← Nat.add_assoc]
      exact R.data i hi

/-- Any other record. -/
theorem moved_other {native : Bool} {X : Pubkey × AccountState} {h : Nat} (R : Rec b h (toInput tx X))
    (small : X.2.data.size < 2 ^ 64) (own : X.2.owner.size = 32)
    (apart : s + 160 ≤ d) (fits : d + 160 ≤ b.size)
    (hs : h + 88 + X.2.data.size ≤ s ∨ s + 160 ≤ h) (hd : h + 88 + X.2.data.size ≤ d ∨ d + 160 ≤ h) :
    readAccount (moved b s d native a) h X.2 = some X.2 := by
  refine R.unchanged small own (moved_size ..) fun j h1 h2 => ?_
  rw [moved_get! native a apart fits, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

end Read

/-! ## The answer -/

/-- What the runtime guarantees of the accounts of an instruction: no two are the same, keys and
owners have 32 bytes, and sizes are those of real memory. -/
structure Real (accs : List (Pubkey × AccountState)) : Prop where
  distinct : (accs.map (·.1)).Nodup
  keys : ∀ x ∈ accs, x.1.size = 32
  owners : ∀ x ∈ accs, x.2.owner.size = 32
  sizes : ∀ x ∈ accs, x.2.data.size < 2 ^ 64

/-- `TokenKernel.transfer` on the fields of three accounts. -/
def transferAnswer (tx : Tx) (S D A : Pubkey × AccountState) (ix : ByteArray) : UInt64 :=
  let s := S.2.data
  let d := D.2.data
  TokenKernel.transfer (decide (A.1 ∈ tx.signers)) (tx.isWritable S.1) (tx.isWritable D.1)
    s.size.toUInt64 d.size.toUInt64 A.2.data.size.toUInt64
    (readU64LE s 0) (readU64LE s 8) (readU64LE s 16) (readU64LE s 24)
    (readU64LE s 32) (readU64LE s 40) (readU64LE s 48) (readU64LE s 56)
    (readU64LE s 64) (readU64LE s 76) (s.get! 72) (s.get! 108) (s.get! 109)
    (readU64LE d 0) (readU64LE d 8) (readU64LE d 16) (readU64LE d 24) (d.get! 108)
    (readU64LE A.1 0) (readU64LE A.1 8) (readU64LE A.1 16) (readU64LE A.1 24)
    S.2.lamports D.2.lamports (ix.get! 0) ix.size.toUInt64 (readU64LE ix 1)

/-- `TokenKernel.transferChecked` on the fields of four accounts. -/
def checkedAnswer (tx : Tx) (S M D A : Pubkey × AccountState) (ix : ByteArray) : UInt64 :=
  let s := S.2.data
  let d := D.2.data
  TokenKernel.transferChecked (decide (A.1 ∈ tx.signers)) (tx.isWritable S.1) (tx.isWritable D.1)
    s.size.toUInt64 d.size.toUInt64 A.2.data.size.toUInt64
    (readU64LE s 0) (readU64LE s 8) (readU64LE s 16) (readU64LE s 24)
    (readU64LE s 32) (readU64LE s 40) (readU64LE s 48) (readU64LE s 56)
    (readU64LE s 64) (readU64LE s 76) (s.get! 72) (s.get! 108) (s.get! 109)
    (readU64LE d 0) (readU64LE d 8) (readU64LE d 16) (readU64LE d 24) (d.get! 108)
    (readU64LE A.1 0) (readU64LE A.1 8) (readU64LE A.1 16) (readU64LE A.1 24)
    S.2.lamports D.2.lamports (ix.get! 0) ix.size.toUInt64 (readU64LE ix 1)
    M.2.data.size.toUInt64 (readU64LE M.1 0) (readU64LE M.1 8) (readU64LE M.1 16) (readU64LE M.1 24)
    (M.2.data.get! 45) (M.2.data.get! 44) (ix.get! 9)

/-- `movable` as a proposition. -/
structure Movable (tx : Tx) (S D A : Pubkey × AccountState) (a : UInt64) : Prop where
  signer : A.1 ∈ tx.signers
  srcWritable : tx.isWritable S.1 = true
  dstWritable : tx.isWritable D.1 = true
  srcLen : S.2.data.size = 165
  dstLen : D.2.data.size = 165
  authLen : A.2.data.size ≠ 355
  authSmall : A.2.data.size ≤ 10485760
  srcState : S.2.data.get! 108 = 1
  dstState : D.2.data.get! 108 = 1
  funds : a ≤ readU64LE S.2.data 64
  m0 : readU64LE S.2.data 0 = readU64LE D.2.data 0
  m1 : readU64LE S.2.data 8 = readU64LE D.2.data 8
  m2 : readU64LE S.2.data 16 = readU64LE D.2.data 16
  m3 : readU64LE S.2.data 24 = readU64LE D.2.data 24
  o0 : readU64LE S.2.data 32 = readU64LE A.1 0
  o1 : readU64LE S.2.data 40 = readU64LE A.1 8
  o2 : readU64LE S.2.data 48 = readU64LE A.1 16
  o3 : readU64LE S.2.data 56 = readU64LE A.1 24
  delegate : S.2.data.get! 72 = 1 → readU64LE S.2.data 76 ≠ readU64LE A.1 0
  lamports : S.2.data.get! 109 = 1 → a ≤ S.2.lamports ∧ D.2.lamports.toNat + a.toNat < 2 ^ 64

theorem size_eq {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  show (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The answer is that of `cost`, and the accounts are as the program wants them. -/
theorem transfer_accepts {tx : Tx} {S D A : Pubkey × AccountState} {ix : ByteArray}
    (zS : S.2.data.size < 2 ^ 64) (zD : D.2.data.size < 2 ^ 64) (zA : A.2.data.size < 2 ^ 64)
    (zI : ix.size < 2 ^ 64) (h : transferAnswer tx S D A ix ≠ 0) :
    Movable tx S D A (readU64LE ix 1) ∧ ix.get! 0 = 3 ∧ 9 ≤ ix.size ∧ ix.size ≤ 10485760 ∧
      transferAnswer tx S D A ix = TokenKernel.cost false (S.2.data.get! 72 == 1)
        (S.2.data.get! 109 == 1) (readU64LE ix 1) := by
  unfold transferAnswer TokenKernel.transfer at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i c
    rw [ite_eq_left c]
    simp only [TokenKernel.movable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub, size_eq zI, size_eq zA] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
      h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩ := c
    have ln : ∀ n : Nat, n < 2 ^ 64 → n.toUInt64 = 165 → n = 165 := fun n hn e => by
      rw [← size_eq hn, e]; rfl
    refine ⟨⟨h1, h2, h3, ln _ zS h4, ln _ zD h5, fun e => h6 (by rw [e]; rfl), h7, h8, h9,
      UInt64.le_iff_toNat_le.mpr h10, h11, h12, h13, h14, h15, h16, h17, h18,
      fun e => h19.resolve_left (fun n => n e), fun e => ?_⟩, h21, h22, h23, rfl⟩
    obtain ⟨l1, l2⟩ := h20.resolve_left (fun n => n e)
    have := (readU64LE ix 1).toNat_lt
    refine ⟨UInt64.le_iff_toNat_le.mpr l1, ?_⟩
    have m : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
    rw [m] at l2
    omega
  · exact absurd rfl h

theorem checked_accepts {tx : Tx} {S M D A : Pubkey × AccountState} {ix : ByteArray}
    (zS : S.2.data.size < 2 ^ 64) (zD : D.2.data.size < 2 ^ 64) (zA : A.2.data.size < 2 ^ 64)
    (zM : M.2.data.size < 2 ^ 64) (zI : ix.size < 2 ^ 64) (h : checkedAnswer tx S M D A ix ≠ 0) :
    Movable tx S D A (readU64LE ix 1) ∧ ix.get! 0 = 12 ∧ 10 ≤ ix.size ∧ ix.size ≤ 10485760 ∧
      M.2.data.size = 82 ∧ readU64LE M.1 0 = readU64LE S.2.data 0 ∧ readU64LE M.1 8 = readU64LE S.2.data 8 ∧
      readU64LE M.1 16 = readU64LE S.2.data 16 ∧ readU64LE M.1 24 = readU64LE S.2.data 24 ∧
      M.2.data.get! 45 = 1 ∧ ix.get! 9 = M.2.data.get! 44 ∧
      checkedAnswer tx S M D A ix = TokenKernel.cost true (S.2.data.get! 72 == 1)
        (S.2.data.get! 109 == 1) (readU64LE ix 1) := by
  unfold checkedAnswer TokenKernel.transferChecked at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i c
    rw [ite_eq_left c]
    simp only [TokenKernel.movable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub, size_eq zI, size_eq zA] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
      h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩ := c
    have ln : ∀ n : Nat, n < 2 ^ 64 → n.toUInt64 = 165 → n = 165 := fun n hn e => by
      rw [← size_eq hn, e]; rfl
    refine ⟨⟨h1, h2, h3, ln _ zS h4, ln _ zD h5, fun e => h6 (by rw [e]; rfl), h7, h8, h9,
      UInt64.le_iff_toNat_le.mpr h10, h11, h12, h13, h14, h15, h16, h17, h18,
      fun e => h19.resolve_left (fun n => n e), fun e => ?_⟩, h21, h22, h23,
      by rw [← size_eq zM, h24]; rfl, h25, h26, h27, h28, h29, h30, rfl⟩
    obtain ⟨l1, l2⟩ := h20.resolve_left (fun n => n e)
    have := (readU64LE ix 1).toNat_lt
    refine ⟨UInt64.le_iff_toNat_le.mpr l1, ?_⟩
    have m : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
    rw [m] at l2
    omega
  · exact absurd rfl h

/-- Distinct keys are what the serializer calls no duplicates. -/
theorem Real.noDups {accs : List (Pubkey × AccountState)} (R : Real accs) (tx : Tx) :
    NoDups (accs.toArray.map (toInput tx)) := by
  apply noDups_of_keys_distinct
  intro i j hi hj
  have li : i < accs.length := by simpa using hi
  have e : ∀ k (hk : k < accs.length), (accs.toArray.map (toInput tx))[k]!.key = accs[k].1 := by
    intro k hk
    rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_map, List.getElem_toArray]
    rfl
  rw [e i li, e j (by omega), Bool.eq_false_iff]
  intro same
  have k32 := (keyEq32_iff _ _).mp same
  have a := R.keys _ (List.getElem_mem (show j < accs.length by omega))
  have b := R.keys _ (List.getElem_mem li)
  have eq : accs[j].1 = accs[i].1 := byteArray_ext_get! (a.trans b.symm) fun n hn => k32 n (by omega)
  have nd := List.pairwise_iff_getElem.mp R.distinct j i (by simp; omega) (by simpa using li) hj
  simp only [List.getElem_map] at nd
  exact nd eq

#trjitt_verify_axioms certify
#trjitt_verify_axioms Certificate.ranStack
#trjitt_verify_axioms moved_src
#trjitt_verify_axioms moved_dst
#trjitt_verify_axioms moved_other
#trjitt_verify_axioms transfer_accepts
#trjitt_verify_axioms checked_accepts
#trjitt_verify_axioms Real.noDups

end Trjitt.Decompile.TokenFastPath
