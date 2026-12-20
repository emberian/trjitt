import Trjitt.Decompile.TransferTree
import Trjitt.Decompile.TransferSpec
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.Contract
import Trjitt.MainnetInputs

/-!
# Every path of the three-account Transfer refines `processTransfer`

For every input satisfying `Input`, the generated region `transferTree`
either exits with r0 = 0 and the input region `processTransfer` returns, or
stops at the shared error epilogue (PC 5078) with the `ProgramError` that
`processTransfer` returns in r6 and r7 and the input region as it was left.
It never stops at the general dispatcher and no memory bound fails.

The proof follows the join functions of the region bottom-up. Each join
function is matched against the part of the specification that remains
when it is reached.
-/

namespace Trjitt.Decompile.Token
open Sbpf Layout SplToken

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The outcome of the region agrees with a specification result. -/
def Matches (r : Result) : Outcome → Prop
  | .exit _ t => t.regs.size = 11 ∧ t.regs[0]! = 0 ∧ r = .ok t.data
  | .stop _ t => t.regs.size = 11 ∧ t.pc = 5078 ∧ r = .err (Error.ofRegs t.regs[6]! t.regs[7]!) t.data
  | .unchecked => False

namespace Matches
variable {r r' : Result} {o x y : Outcome}

theorem after (k : Nat) (h : Matches r o) : Matches r (o.after k) := by
  cases o <;> exact h

theorem ite {c : Prop} [Decidable c] (h₁ : c → Matches r x) (h₂ : ¬c → Matches r y) :
    Matches r (if c then x else y) := by
  split
  · exact h₁ ‹_›
  · exact h₂ ‹_›

theorem of_eq (m : Matches r' o) (h : r = r') : Matches r o := h ▸ m

end Matches

/-! ## Facts the leaves use -/

@[simp] theorem aligned_165 : aligned 165 = 168 := rfl

theorem u8_eq (x n : UInt8) : x.toUInt64 = n.toUInt64 ↔ x = n := by
  constructor <;> intro h
  · have := congrArg UInt64.toUInt8 h; simpa using this
  · subst h; rfl
@[simp] theorem u8_eq0 (x : UInt8) : x.toUInt64 = 0 ↔ x = 0 := u8_eq x 0
@[simp] theorem u8_eq1 (x : UInt8) : x.toUInt64 = 1 ↔ x = 1 := u8_eq x 1
@[simp] theorem u8_eq2 (x : UInt8) : x.toUInt64 = 2 ↔ x = 2 := u8_eq x 2
@[simp] theorem u8_eq3 (x : UInt8) : x.toUInt64 = 3 ↔ x = 3 := u8_eq x 3
@[simp] theorem u8_eq255 (x : UInt8) : x.toUInt64 = 255 ↔ x = 255 := u8_eq x 255
@[simp] theorem u8_gt2 (x : UInt8) : (2 : UInt64) < x.toUInt64 ↔ (2 : UInt8) < x := by
  simp [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]

theorem u64_not_lt_of_le {x y : UInt64} (h : y ≤ x) : ¬(x < y) := UInt64.not_lt.mpr h
theorem u8_not_lt_of_le {x y : UInt8} (h : y ≤ x) : ¬(x < y) := UInt8.not_lt.mpr h

theorem le_true {d : ByteArray} (hs : 31369 ≤ d.size) (n : Nat) (hn : n ≤ 31369) :
    (n ≤ d.size) = True := eq_true (by omega)

/-- `d` differs from `b` at most in the source's delegate tag byte and delegated amount. -/
structure Agree (b d : ByteArray) : Prop where
  size : d.size = b.size
  get : ∀ j, (j < 168 ∨ (169 ≤ j ∧ j < 217) ∨ 225 ≤ j) → d.get! j = b.get! j

namespace Agree
variable {b d : ByteArray}

theorem refl : Agree b b := ⟨rfl, fun _ _ => rfl⟩

theorem read64 (h : Agree b d) (k : Nat)
    (hk : k + 8 ≤ 168 ∨ (169 ≤ k ∧ k + 8 ≤ 217) ∨ 225 ≤ k) : readU64LE d k = readU64LE b k := by
  unfold readU64LE readU32LE
  repeat rw [h.get _ (by omega)]

theorem w217 (v : UInt64) : Agree b (writeBytesLE b 217 .b8 v) :=
  ⟨writeBytesLE_size .., fun j hj => get_w8 _ _ _ _ (by omega)⟩

theorem w168 (h : Agree b d) (v : UInt64) : Agree b (writeBytesLE d 168 .b1 v) :=
  ⟨(writeBytesLE_size ..).trans h.size, fun j hj => (get_w1 _ _ _ _ (by omega)).trans (h.get j hj)⟩

end Agree

/-- The two shapes of authority validation. -/
def sigStep (b : ByteArray) (k : Result) : Result :=
  if (readMeta b authHeader).signer = 0 then .err .missingRequiredSignature b else k

def multisigStep (b : ByteArray) (k : Result) : Result :=
  let ms := readMultisig b (data authHeader)
  if ms.initialized ≠ 1 then
    .err (if ms.initialized = 0 then .uninitializedAccount else .invalidAccountData) b
  else if ms.m = 0 then k
  else .err .missingRequiredSignature b

theorem withAuthority_sig {b : ByteArray} {k : Result} (h : ¬(readMeta b authHeader).multisigShaped) :
    withAuthority b k = sigStep b k := by
  unfold withAuthority checkAuthority sigStep
  simp only [h, ite_false]
  by_cases hs : (readMeta b authHeader).signer = 0 <;> simp [hs]

theorem withAuthority_multisig {b : ByteArray} {k : Result} (h : (readMeta b authHeader).multisigShaped) :
    withAuthority b k = multisigStep b k := by
  unfold withAuthority checkAuthority multisigStep
  simp only [h, ite_true]
  by_cases h₁ : (readMultisig b (data authHeader)).initialized = 1 <;>
    by_cases h₂ : (readMultisig b (data authHeader)).m = 0 <;> simp [h₁, h₂]

theorem withAuthority_eq (b : ByteArray) (k : Result) :
    withAuthority b k =
      if (readMeta b authHeader).multisigShaped then multisigStep b k else sigStep b k := by
  by_cases h : (readMeta b authHeader).multisigShaped
  · simp [h, withAuthority_multisig h]
  · simp [h, withAuthority_sig h]

/-- What remains of the owner path once the mints agree. -/
def ownerStep (b : ByteArray) : Result :=
  if (readAccount b (data srcHeader)).owner ≠ (readMeta b authHeader).key then .err .ownerMismatch b
  else withAuthority b (settle b b)

/-- What remains once both token accounts are owned by this program, for a zero amount. -/
def ownerCheck (b d : ByteArray) : Result :=
  if (readMeta b srcHeader).programOwner = tokenProgram ∧
      (readMeta b dstHeader).programOwner = tokenProgram then .ok d
  else .err .incorrectProgramId d

syntax "walk" : tactic
macro_rules
  | `(tactic| walk) =>
    `(tactic| repeat' (first | apply Matches.after | (apply Matches.ite <;> intro)))

syntax "leaf" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| leaf) => `(tactic| leaf [])
  | `(tactic| leaf [$xs,*]) =>
    `(tactic| (
      simp_all (config := {maxSteps := 500000}) [Matches, Error.ofRegs, Error.invalidAccountData,
        Error.incorrectProgramId, Error.missingRequiredSignature, Error.uninitializedAccount,
        Error.insufficientFunds, Error.mintMismatch, Error.ownerMismatch, Error.accountFrozen, readAccount,
        readMeta, readKey, readMultisig, Account.hasDelegate, Account.isNative, Meta.multisigShaped,
        tokenProgram, token2022Program, data, lengthField, srcHeader, dstHeader, authHeader, after, first,
        Account.amountAt, Account.delegateTagAt, Account.delegatedAmountAt, withAuthority_eq,
        sigStep, multisigStep, u64_not_lt_of_le, u8_not_lt_of_le, $xs,*]
      try (split <;> simp_all)))

syntax "guards" term : tactic
macro_rules
  | `(tactic| guards $hs) =>
    `(tactic| simp (config := {maxSteps := 500000}) only [offset_base, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceLeDiff, show base.toNat = 17179869184 from rfl, show UInt64.size = 18446744073709551616 from rfl,
      le_true $hs, writeBytesLE_size, and_true, true_and, and_self, ite_true])

/-! ## The join functions, callees first -/

section Joins
attribute [local irreducible] writeBytesLE readU64LE readU32LE
  transferTree_225 transferTree_3798 transferTree_4784 transferTree_5077
  transferTree_5180 transferTree_5182 transferTree_5183 transferTree_5471 transferTree_5628 transferTree_5630
  transferTree_5637 transferTree_5638 transferTree_6155 transferTree_6159 transferTree_6160 transferTree_6698
  transferTree_6703
variable {b d : ByteArray} {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64}

theorem m6160 : Matches (.err (Error.ofRegs r6 r7) d)
    (transferTree_6160 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp [transferTree_6160, Matches]

theorem m6159 : Matches (.err .missingRequiredSignature d)
    (transferTree_6159 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_6159, ite_true]
  exact Matches.after _ (Matches.of_eq m6160 (by simp [Error.ofRegs, Error.missingRequiredSignature]))

theorem m5471 : Matches (.err .uninitializedAccount d)
    (transferTree_5471 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp [transferTree_5471, Matches, Error.ofRegs, Error.uninitializedAccount]

theorem m6703 {x : UInt8} (h4 : r4 = x.toUInt64) :
    Matches (.err (if x = 0 then .uninitializedAccount else .invalidAccountData) d)
      (transferTree_6703 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_6703, ite_true]
  walk
  · leaf
  · exact Matches.of_eq m5471 (by leaf)

theorem m3798 : Matches (.ok d) (transferTree_3798 d 0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp [transferTree_3798, Matches]

theorem m5077 : Matches (.err .mintMismatch d) (transferTree_5077 d r0 r1 r2 r3 r4 r5 0 r7 r8 r9 r10) := by
  simp [transferTree_5077, Matches, Error.ofRegs, Error.mintMismatch]

theorem m5183 (hs : 31369 ≤ b.size) (ha : Agree b d) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160) :
    Matches (.ok (moveTokens b d)) (transferTree_5183 d r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  have hsd : 31369 ≤ d.size := ha.size ▸ hs
  have e205 := ha.get 205 (by omega)
  have e10664 := ha.read64 10664 (by omega)
  have e80 := ha.read64 80 (by omega)
  have e10584 := ha.read64 10584 (by omega)
  simp only [transferTree_5183]
  guards hsd
  walk
  all_goals exact Matches.of_eq m3798 (by leaf [moveTokens])

theorem m5638 (hs : 31369 ≤ b.size) (ha : Agree b d) :
    Matches (ownerCheck b d) (transferTree_5638 d r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  have hsd : 31369 ≤ d.size := ha.size ▸ hs
  have e48 := ha.read64 48 (by omega)
  have e56 := ha.read64 56 (by omega)
  have e64 := ha.read64 64 (by omega)
  have e72 := ha.read64 72 (by omega)
  have e10552 := ha.read64 10552 (by omega)
  have e10560 := ha.read64 10560 (by omega)
  have e10568 := ha.read64 10568 (by omega)
  have e10576 := ha.read64 10576 (by omega)
  simp only [transferTree_5638]
  guards hsd
  walk
  all_goals first
    | exact Matches.of_eq m6160 (by leaf [ownerCheck])
    | exact Matches.of_eq m3798 (by leaf [ownerCheck])

theorem m5182 (hs : 31369 ≤ b.size) (ha : Agree b d) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160) :
    Matches (settle b d) (transferTree_5182 d r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_5182, ite_true]
  walk
  all_goals first
    | exact Matches.of_eq (m5638 hs ha) (by leaf [settle, ownerCheck])
    | exact Matches.of_eq (m5183 hs ha h2 h3) (by leaf [settle])

theorem m5637 (hs : 31369 ≤ b.size) (ha : Agree b d) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160) :
    Matches (settle b d) (transferTree_5637 d r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_5637, ite_true]
  walk
  all_goals first
    | exact Matches.of_eq (m5638 hs ha) (by leaf [settle, ownerCheck])
    | exact Matches.of_eq (m5183 hs ha h2 h3) (by leaf [settle])

theorem m5630 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160)
    (h6 : r6 = 0) (h7 : r7 = 1) :
    Matches (delegateStep b) (transferTree_5630 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_5630]
  guards hs
  walk
  all_goals first
    | (exact Matches.of_eq (m5637 hs (Agree.w217 _) h2 h3)
        (by leaf [delegateStep, delegateDebit]))
    | (exact Matches.of_eq (m5637 hs (Agree.w168 (Agree.w217 _) _) h2 h3)
        (by leaf [delegateStep, delegateDebit]))
    | leaf [delegateStep]

theorem m5628 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160)
    (h6 : r6 = 0) (h7 : r7 = 1) :
    Matches (sigStep b (delegateStep b)) (transferTree_5628 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_5628]
  guards hs
  walk
  all_goals first
    | exact Matches.of_eq m6159 (by leaf)
    | exact Matches.of_eq (m5630 hs h2 h3 h6 h7) (by leaf)

theorem m6698 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160)
    (h6 : r6 = 0) (h7 : r7 = 1) :
    Matches (multisigStep b (delegateStep b)) (transferTree_6698 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_6698]
  guards hs
  walk
  all_goals first
    | exact Matches.of_eq (m6703 rfl) (by leaf)
    | exact Matches.of_eq m6159 (by leaf)
    | exact Matches.of_eq (m5630 hs h2 h3 h6 h7) (by leaf)

theorem m5180 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160) :
    Matches (sigStep b (settle b b)) (transferTree_5180 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_5180]
  guards hs
  walk
  all_goals first
    | exact Matches.of_eq m6159 (by leaf)
    | exact Matches.of_eq (m5182 hs Agree.refl h2 h3) (by leaf)

theorem m6155 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160) :
    Matches (multisigStep b (settle b b)) (transferTree_6155 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_6155]
  guards hs
  walk
  all_goals first
    | exact Matches.of_eq (m6703 rfl) (by leaf)
    | exact Matches.of_eq m6159 (by leaf)
    | exact Matches.of_eq (m5182 hs Agree.refl h2 h3) (by leaf)

attribute [local irreducible] settle delegateStep moveTokens delegateDebit sigStep multisigStep

theorem m4784 (hs : 31369 ≤ b.size) (h2 : r2 = amountArg b) (h3 : r3 = readU64LE b 160)
    (h4 : r4 = readU64LE b 21096) (h5 : r5 = readU64LE b 21024) (h6 : r6 = 0) :
    Matches (ownerStep b) (transferTree_4784 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  simp only [transferTree_4784]
  guards hs
  walk
  all_goals first
    | exact Matches.of_eq (m5180 hs h2 h3) (by leaf [ownerStep])
    | exact Matches.of_eq (m6155 hs h2 h3) (by leaf [ownerStep])
    | leaf [ownerStep]

theorem m225 (h : Input b) :
    Matches (processTransfer b) (transferTree_225 b r0 base r2 r3 r4 r5 r6 r7 r8 r9 r10) := by
  have hs : 31369 ≤ b.size ∧
      offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) 31352 = ixData b - 8 ∧
      offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) 31360 = ixData b ∧
      offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) 31361 = ixData b + 1 ∧
      (base.toNat + (ixData b - 8) < UInt64.size ∧ (ixData b - 8) + 8 ≤ b.size) ∧
      (base.toNat + ixData b < UInt64.size ∧ ixData b + 1 ≤ b.size) ∧
      (base.toNat + (ixData b + 1) < UInt64.size ∧ (ixData b + 1) + 8 ≤ b.size) := by
    have hix := ixData_eq b
    have hdl : (readMeta b authHeader).dataLen = readU64LE b 21096 := rfl
    rw [hdl] at hix
    have hpad := aligned_pad (readU64LE b 21096).toNat
    have hsz := h.size
    have hbnd := h.bounded
    have hbConst : base.toNat = 17179869184 := rfl
    have huConst : UInt64.size = 18446744073709551616 := rfl
    have hlt : (readU64LE b 21096).toNat + 7 < 2 ^ 64 := by omega
    refine ⟨by omega, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · rw [Layout.pointer _ _ hlt]; omega
    · rw [Layout.pointer _ _ hlt]; omega
    · rw [Layout.pointer _ _ hlt]; omega
  obtain ⟨hs, p31352, p31360, p31361, g1, g2, g3⟩ := hs
  have hcount : b.get! 0 = 3 := h.count
  have hsrcLen : readU64LE b 88 = 165 := h.srcLen
  have hdstFresh : b.get! 10512 = 255 := h.dstFresh
  have hdstLen : readU64LE b 10592 = 165 := h.dstLen
  have hauthFresh : b.get! 21016 = 255 := h.authFresh
  have hixLen : 9 ≤ readU64LE b (ixData b - 8) := h.ixLen
  have htag : b.get! (ixData b) = 3 := h.tag
  have hamt : readU64LE b (offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) 31361) =
      amountArg b := by rw [p31361]; rfl
  clear h
  delta transferTree_225
  rw [ite_eq_left (by
    simp only [offset_base, p31352, p31360, p31361, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceLeDiff, show base.toNat = 17179869184 from rfl,
      show UInt64.size = 18446744073709551616 from rfl, le_true hs, g1.2, g2.2, g3.2,
      and_true, true_and]
    exact ⟨g1.1, g2.1, g3.1⟩)]
  clear g1 g2 g3
  -- Walk the 7 dispatch branches first without traversing the body!
  repeat' apply Matches.after
  refine Matches.ite ?_ (fun hc => False.elim (by simp [offset_base, hcount] at hc)); intro d1; clear d1
  repeat' apply Matches.after
  refine Matches.ite (fun hc => False.elim (by simp [offset_base, hsrcLen] at hc)) ?_; intro d2; clear d2
  repeat' apply Matches.after
  refine Matches.ite (fun hc => False.elim (by simp [offset_base, hdstFresh] at hc)) ?_; intro d3; clear d3
  repeat' apply Matches.after
  refine Matches.ite (fun hc => False.elim (by simp [offset_base, hdstLen] at hc)) ?_; intro d4; clear d4
  repeat' apply Matches.after
  refine Matches.ite ?_ (fun hc => False.elim (by simp [offset_base, hauthFresh] at hc)); intro d5; clear d5
  repeat' apply Matches.after
  refine Matches.ite (fun hc => False.elim (by simp [p31352, u64_not_lt_of_le hixLen] at hc)) ?_; intro d6; clear d6
  repeat' apply Matches.after
  refine Matches.ite (fun hc => False.elim (by simp [p31360, htag] at hc)) ?_; intro d7; clear d7
  clear p31352 p31360 p31361 hcount hsrcLen hdstFresh hdstLen hauthFresh hixLen htag
  walk
  all_goals first
    | exact Matches.of_eq m5471 (by leaf [offset_base, processTransfer])
    | exact Matches.of_eq m5077 (by leaf [offset_base, processTransfer])
    | exact Matches.of_eq (m4784 hs hamt rfl rfl rfl rfl) (by leaf [offset_base, processTransfer, ownerStep])
    | exact Matches.of_eq (m5628 hs hamt rfl rfl rfl) (by leaf [offset_base, processTransfer])
    | exact Matches.of_eq (m6698 hs hamt rfl rfl rfl) (by leaf [offset_base, processTransfer])
    | leaf [offset_base, processTransfer]

theorem transferTree_matches (h : Input b) (sp : UInt64) (r2 : UInt64 := 0) :
    Matches (processTransfer b) (transferTree b sp r2) :=
  m225 h

end Joins

/-! ## Worst-case step bound of `transferTree` -/

def _root_.Trjitt.Decompile.Outcome.steps : Outcome → Nat
  | .exit n _ | .stop n _ => n
  | .unchecked => 0

private theorem steps_after_le (k : Nat) (o : Outcome) : (o.after k).steps ≤ k + o.steps := by
  cases o <;> simp only [Outcome.after, Outcome.steps] <;> omega

private theorem steps_after {k n : Nat} {o : Outcome} (hk : k ≤ n) (h : o.steps ≤ n - k) :
    (o.after k).steps ≤ n := by
  have := steps_after_le k o; omega

private theorem steps_ite_le {c : Prop} [Decidable c] {n : Nat} {x y : Outcome}
    (hx : x.steps ≤ n) (hy : y.steps ≤ n) : (if c then x else y).steps ≤ n := by
  split <;> assumption

private theorem steps_stop_le {k n : Nat} {t : Snap} (h : k ≤ n) : (Outcome.stop k t).steps ≤ n := h
private theorem steps_exit_le {k n : Nat} {t : Snap} (h : k ≤ n) : (Outcome.exit k t).steps ≤ n := h

section StepBounds
attribute [local irreducible] writeBytesLE readU64LE readU32LE
  transferTree_225 transferTree_3798 transferTree_4784 transferTree_5077
  transferTree_5180 transferTree_5182 transferTree_5183 transferTree_5471 transferTree_5628 transferTree_5630
  transferTree_5637 transferTree_5638 transferTree_6155 transferTree_6159 transferTree_6160 transferTree_6698
  transferTree_6703

variable {d : ByteArray} {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64}

local macro "peel_steps" fn:ident : tactic => `(tactic| (
  delta $fn
  refine steps_ite_le ?_ (Nat.zero_le _)
  repeat' (first
    | refine steps_after (by decide) ?_
    | refine steps_ite_le ?_ ?_)))

private theorem s6160 : (transferTree_6160 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 1 := by
  peel_steps transferTree_6160; exact steps_stop_le (by decide)
private theorem s6159 : (transferTree_6159 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 2 := by
  peel_steps transferTree_6159; exact Nat.le_trans s6160 (by decide)
private theorem s5471 : (transferTree_5471 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 2 := by
  peel_steps transferTree_5471; exact steps_stop_le (by decide)
private theorem s6703 : (transferTree_6703 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 6 := by
  peel_steps transferTree_6703
  all_goals first | exact steps_stop_le (by decide) | exact Nat.le_trans s5471 (by decide)
private theorem s3798 : (transferTree_3798 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 1 := by
  peel_steps transferTree_3798; exact steps_exit_le (by decide)
private theorem s5077 : (transferTree_5077 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 1 := by
  peel_steps transferTree_5077; exact steps_stop_le (by decide)

private theorem s5183 : (transferTree_5183 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 16 := by
  peel_steps transferTree_5183
  all_goals exact Nat.le_trans s3798 (by decide)

private theorem s5638 : (transferTree_5638 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 28 := by
  peel_steps transferTree_5638
  all_goals first | exact Nat.le_trans s6160 (by decide) | exact Nat.le_trans s3798 (by decide)

private theorem s5182 : (transferTree_5182 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 29 := by
  peel_steps transferTree_5182
  all_goals first | exact Nat.le_trans s5638 (by decide) | exact Nat.le_trans s5183 (by decide)

private theorem s5637 : (transferTree_5637 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 29 := by
  peel_steps transferTree_5637
  all_goals first | exact Nat.le_trans s5183 (by decide) | exact Nat.le_trans s5638 (by decide)

private theorem s5630 : (transferTree_5630 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 36 := by
  peel_steps transferTree_5630
  all_goals first | exact steps_stop_le (by decide) | exact Nat.le_trans s5637 (by decide)

private theorem s5628 : (transferTree_5628 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 38 := by
  peel_steps transferTree_5628
  all_goals first | exact Nat.le_trans s6159 (by decide) | exact Nat.le_trans s5630 (by decide)

private theorem s6698 : (transferTree_6698 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 40 := by
  peel_steps transferTree_6698
  all_goals first | exact Nat.le_trans s6703 (by decide) | exact Nat.le_trans s5630 (by decide) | exact Nat.le_trans s6159 (by decide)

private theorem s5180 : (transferTree_5180 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 31 := by
  peel_steps transferTree_5180
  all_goals first | exact Nat.le_trans s6159 (by decide) | exact Nat.le_trans s5182 (by decide)

private theorem s6155 : (transferTree_6155 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 33 := by
  peel_steps transferTree_6155
  all_goals first | exact Nat.le_trans s6703 (by decide) | exact Nat.le_trans s5182 (by decide) | exact Nat.le_trans s6159 (by decide)

private theorem s4784 : (transferTree_4784 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 61 := by
  peel_steps transferTree_4784
  all_goals first | exact steps_stop_le (by decide) | exact Nat.le_trans s5180 (by decide) | exact Nat.le_trans s6155 (by decide)

set_option synthInstance.maxSize 4096 in
private theorem s225 : (transferTree_225 d r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10).steps ≤ 123 := by
  peel_steps transferTree_225
  all_goals first
    | exact steps_stop_le (by decide)
    | exact Nat.le_trans s5471 (by decide)
    | exact Nat.le_trans s5077 (by decide)
    | exact Nat.le_trans s4784 (by decide)
    | exact Nat.le_trans s5628 (by decide)
    | exact Nat.le_trans s6698 (by decide)

theorem transferTree_steps_le (b : ByteArray) (sp : UInt64) (r2 : UInt64 := 0) :
    (transferTree b sp r2).steps ≤ 123 :=
  s225

end StepBounds

/-! ## Error return-code encoding and error-path characterization -/

/-- The 64-bit `ProgramError` return value placed in `r0` by `<u64 as From<ProgramError>>::from`
(PC 117..224 of `spl_token.so`, matching Solana's `ProgramError` ABI: `(variant + 1) << 32` for
built-in variants, `1 << 32` for `Custom(0)`, and `u64::from(code as u32)` for non-zero `Custom`). -/
def Error.toCode : Error → UInt64
  | .custom c => if c.toUInt32 = 0 then 0x100000000 else c.toUInt32.toUInt64
  | .builtin v => (v.toUInt32.toUInt64 + 1) <<< 32

/-- The eight `ProgramError` values reachable from `processTransfer`. -/
def Error.Valid (e : Error) : Prop :=
  e = .invalidAccountData ∨ e = .incorrectProgramId ∨
  e = .missingRequiredSignature ∨ e = .uninitializedAccount ∨
  e = .insufficientFunds ∨ e = .mintMismatch ∨
  e = .ownerMismatch ∨ e = .accountFrozen

theorem Error.Valid.toCode_ne_zero {e : Error} (h : e.Valid) : e.toCode ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Error.ofRegs_valid {r6 r7 : UInt64} {e : Error}
    (he : Error.ofRegs r6 r7 = e) (hv : e.Valid) :
    (e = .invalidAccountData ∧ r6 = 3) ∨
    (e = .incorrectProgramId ∧ r6 = 6) ∨
    (e = .missingRequiredSignature ∧ r6 = 7) ∨
    (e = .uninitializedAccount ∧ r6 = 9) ∨
    (e = .insufficientFunds ∧ r6 = 0 ∧ r7 = 1) ∨
    (e = .mintMismatch ∧ r6 = 0 ∧ r7 = 3) ∨
    (e = .ownerMismatch ∧ r6 = 0 ∧ r7 = 4) ∨
    (e = .accountFrozen ∧ r6 = 0 ∧ r7 = 17) := by
  unfold Error.ofRegs at he
  split at he <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Error.invalidAccountData, Error.incorrectProgramId, Error.missingRequiredSignature,
      Error.uninitializedAccount, Error.insufficientFunds, Error.mintMismatch, Error.ownerMismatch,
      Error.accountFrozen]

private theorem checkAuthority_valid {b : ByteArray} {e : Error}
    (h : checkAuthority b = some e) : e.Valid := by
  unfold checkAuthority at h
  dsimp only at h
  split at h
  · split at h
    · cases h; split <;> simp [Error.Valid]
    · split at h <;> cases h; simp [Error.Valid]
  · split at h <;> cases h; simp [Error.Valid]

/-- Every error returned by `processTransfer` is one of the eight valid errors (with non-zero
`toCode`), preserves input buffer length and all bytes outside `touched`, and leaves `out = b`
on every path except the zero-amount delegate transfer that fails the program-owner check after
`delegateDebit b`. -/
theorem processTransfer_err {b out : ByteArray} {e : Error}
    (h : processTransfer b = .err e out) :
    e.Valid ∧ e.toCode ≠ 0 ∧ out.size = b.size ∧
    (∀ j, ¬touched j → out.get! j = b.get! j) ∧
    (out = b ∨
      (e = .incorrectProgramId ∧ amountArg b = 0 ∧
        (readAccount b (data srcHeader)).hasDelegate ∧
        (readAccount b (data srcHeader)).delegate = (readMeta b authHeader).key ∧
        checkAuthority b = none ∧
        amountArg b ≤ (readAccount b (data srcHeader)).delegatedAmount ∧
        out = delegateDebit b)) := by
  have core : e.Valid ∧ (out = b ∨
      (e = .incorrectProgramId ∧ amountArg b = 0 ∧
        (readAccount b (data srcHeader)).hasDelegate ∧
        (readAccount b (data srcHeader)).delegate = (readMeta b authHeader).key ∧
        checkAuthority b = none ∧
        amountArg b ≤ (readAccount b (data srcHeader)).delegatedAmount ∧
        out = delegateDebit b)) := by
    unfold processTransfer at h
    dsimp only at h
    split at h; · cases h; exact ⟨.inl rfl, .inl rfl⟩
    split at h; · cases h; exact ⟨.inr (.inr (.inr (.inl rfl))), .inl rfl⟩
    split at h; · cases h; exact ⟨.inl rfl, .inl rfl⟩
    split at h; · cases h; exact ⟨.inr (.inr (.inr (.inl rfl))), .inl rfl⟩
    split at h; · cases h; exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), .inl rfl⟩
    split at h; · cases h; exact ⟨.inr (.inr (.inr (.inr (.inl rfl)))), .inl rfl⟩
    split at h; · cases h; exact ⟨.inr (.inr (.inr (.inr (.inr (.inl rfl))))), .inl rfl⟩
    split at h
    · rename_i hdlg
      unfold withAuthority at h
      split at h
      · rename_i e' he'; cases h; exact ⟨checkAuthority_valid he', .inl rfl⟩
      · rename_i hc
        unfold delegateStep at h
        split at h
        · cases h; exact ⟨.inr (.inr (.inr (.inr (.inl rfl)))), .inl rfl⟩
        · rename_i hallow
          unfold settle at h
          split at h
          · rename_i hz
            split at h
            · cases h
            · cases h
              exact ⟨.inr (.inl rfl), .inr ⟨rfl, hz, hdlg.1, hdlg.2, hc,
                UInt64.not_lt.mp hallow, rfl⟩⟩
          · cases h
    · split at h
      · cases h; exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), .inl rfl⟩
      · unfold withAuthority at h
        split at h
        · rename_i e' he'; cases h; exact ⟨checkAuthority_valid he', .inl rfl⟩
        · unfold settle at h
          split at h
          · split at h
            · cases h
            · cases h; exact ⟨.inr (.inl rfl), .inl rfl⟩
          · cases h
  obtain ⟨hv, hout⟩ := core
  refine ⟨hv, hv.toCode_ne_zero, ?_, ?_, hout⟩
  · rcases hout with rfl | ⟨_, _, _, _, _, _, rfl⟩
    · rfl
    · exact delegateDebit_size
  · intro j hj
    rcases hout with rfl | ⟨_, _, _, _, _, _, rfl⟩
    · rfl
    · exact delegateDebit_frame j hj

/-! ## Shared error epilogue (`PC 5078 → 7357 → sol_log_ → 5081 → 3797 → 117 → 3798`) -/

/-- The relocated instructions of the error epilogue, `PrintProgramError::print::<TokenError>`
(PC 7357..7510) and `<u64 as From<ProgramError>>::from` (PC 117..224) on all eight reachable
error paths. -/
def epilogueTable : List (Nat × Insn) := [
  (117, .alu64Reg .mov 0 2),
  (118, .alu64Imm .lsh 1 32),
  (119, .alu64Imm .rsh 1 32),
  (120, .jcc64Imm .sgt 1 7 12),
  (121, .jcc64Imm .sle 1 13 5),
  (122, .jcc64Imm .sle 1 26 8),
  (123, .jcc64Imm .sgt 1 45 10),
  (124, .jcc64Imm .ne 1 79 9),
  (125, .lddw 0 0xa00000000),
  (127, .ja 96),
  (135, .jcc64Imm .sgt 1 23 2),
  (136, .jcc64Imm .eq 1 46 0),
  (149, .jcc64Imm .eq 1 27 6),
  (150, .jcc64Imm .ne 1 47 7),
  (151, .lddw 0 0x800000000),
  (153, .ja 70),
  (159, .jcc64Imm .eq 1 32 3),
  (177, .lddw 0 0x700000000),
  (179, .ja 44),
  (183, .alu64Imm .lsh 0 32),
  (184, .alu64Imm .rsh 0 32),
  (185, .jcc64Imm .ne 0 38 0),
  (192, .lddw 0 0x400000000),
  (194, .ja 29),
  (224, .exit),
  (3797, .callImm 117),
  (3798, .exit),
  (5078, .alu64Reg .mov 1 6),
  (5079, .alu64Reg .mov 2 7),
  (5080, .callImm 7357),
  (5081, .alu64Reg .mov 1 6),
  (5082, .alu64Reg .mov 2 7),
  (5083, .ja (-1287)),
  (7357, .alu64Imm .lsh 1 32),
  (7358, .alu64Imm .rsh 1 32),
  (7359, .jcc64Imm .sgt 1 8 12),
  (7360, .jcc64Imm .sle 1 15 5),
  (7361, .jcc64Imm .sle 1 28 8),
  (7362, .jcc64Imm .sgt 1 51 10),
  (7363, .jcc64Imm .ne 1 94 9),
  (7364, .lddw 1 0x1000193f8),
  (7366, .alu64Imm .mov 2 27),
  (7367, .ja 141),
  (7376, .jcc64Imm .sgt 1 25 2),
  (7377, .jcc64Imm .eq 1 54 0),
  (7390, .jcc64Imm .eq 1 33 6),
  (7391, .jcc64Imm .ne 1 58 7),
  (7392, .lddw 1 0x100019353),
  (7394, .alu64Imm .mov 2 31),
  (7395, .ja 113),
  (7402, .jcc64Imm .eq 1 39 3),
  (7424, .lddw 1 0x10001933a),
  (7426, .alu64Imm .mov 2 25),
  (7427, .ja 81),
  (7432, .alu64Imm .lsh 2 32),
  (7433, .alu64Reg .mov 1 2),
  (7434, .alu64Imm .rsh 1 32),
  (7435, .jcc64Imm .lt 1 54 20),
  (7442, .lddw 1 0x1000192ef),
  (7444, .alu64Imm .mov 2 25),
  (7445, .ja 63),
  (7490, .alu64Imm .or 2 26),
  (7491, .alu64Reg .mov 1 2),
  (7492, .alu64Imm .and 1 27),
  (7493, .jcc64Imm .ne 1 12 26),
  (7494, .alu64Imm .lsh 2 24),
  (7495, .alu64Imm .arsh 2 56),
  (7496, .alu64Imm .lsh 2 3),
  (7497, .lddw 3 0x1000198f0),
  (7499, .alu64Reg .add 3 2),
  (7500, .lddw 1 0x100019c30),
  (7502, .alu64Reg .add 1 2),
  (7503, .ldx .b8 1 1 0),
  (7504, .ldx .b8 2 3 0),
  (7505, .ja 3),
  (7509, .callSyscall SvmSyscalls.SYS_SOL_LOG),
  (7510, .exit)]

def EpilogueProg (p : VerifiedProgram) : Prop :=
  ∀ pc i, List.lookup pc epilogueTable = some i → Fetch p pc i

def epilogueCode (text : ByteArray) : Prop :=
  epilogueTable.all (Multi3.check text) = true

instance (text : ByteArray) : Decidable (epilogueCode text) := by
  unfold epilogueCode; infer_instance

theorem epilogue_prog {p : VerifiedProgram} {text : ByteArray}
    (hd : Decoded p .v0 text false) (hc : epilogueCode text) : EpilogueProg p :=
  fun _ _ h => Multi3.fetches hd hc _ (Multi3.lookup_mem h)

/-- The read-only table entries and UTF-8 message slices logged by `PC 7357` for the eight
reachable errors. -/
def epilogueRodata (roVaddr : UInt64) (ro : ByteArray) : Prop :=
  roVaddr = 0x100000120 ∧
  105456 ≤ ro.size ∧
  readU64LE ro (0x19c38 - 0x120) = 0x100019603 ∧ readU64LE ro (0x198f8 - 0x120) = 25 ∧
  readU64LE ro (0x19c48 - 0x120) = 0x10001962f ∧ readU64LE ro (0x19908 - 0x120) = 44 ∧
  readU64LE ro (0x19c50 - 0x120) = 0x10001965b ∧ readU64LE ro (0x19910 - 0x120) = 27 ∧
  readU64LE ro (0x19cb8 - 0x120) = 0x100019871 ∧ readU64LE ro (0x19978 - 0x120) = 24 ∧
  SvmSyscalls.isValidUtf8Slice ro (0x192ef - 0x120) 25 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x1933a - 0x120) 25 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x19353 - 0x120) 31 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x193f8 - 0x120) 27 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x19603 - 0x120) 25 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x1962f - 0x120) 44 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x1965b - 0x120) 27 = true ∧
  SvmSyscalls.isValidUtf8Slice ro (0x19871 - 0x120) 24 = true

instance (roVaddr : UInt64) (ro : ByteArray) : Decidable (epilogueRodata roVaddr ro) := by
  unfold epilogueRodata; infer_instance

/-- The frame maps the image's read-only data below stack and heap (`0x200000000`). -/
structure FrameRodata (roVaddr : UInt64) (ro : ByteArray) (f : VmState) : Prop where
  rodata : f.mem.rodata = ⟨roVaddr, ro, false⟩
  stackAbove : 0x200000000 ≤ f.mem.stack.vaddr
  heapAbove : 0x200000000 ≤ f.mem.heap.vaddr

/-- `sys` continues on `sol_log_` whenever the slice is valid UTF-8 and the meter covers
`Contract.logCost`, satisfying `Contract.LogOk`. -/
def LogsOk (cfg : AgaveConfig) (sys : SyscallHandler) : Prop :=
  ∀ s, Contract.Clean s → ((Contract.logCost s).toNat : Int) ≤ s.cu.toInt →
    (∃ buf off, SvmSyscalls.resolveReadSlice cfg s.mem (s.getReg 1) (s.getReg 2) = some (buf, off) ∧
      SvmSyscalls.isValidUtf8Slice buf off (s.getReg 2).toNat = true) →
    ∃ t, sys SvmSyscalls.SYS_SOL_LOG s = .cont t ∧ Contract.LogOk cfg s t

theorem logsOk_builtin (sc : SvmSyscalls.SyscallCfg) :
    LogsOk sc.vm (SvmSyscalls.solanaBuiltinSyscallHandler sc) := by
  intro s hc hcost ⟨buf, off, hres, hutf⟩
  have hge0 : 0 ≤ s.cu.toInt := Int64.le_iff_toInt_le.mp hc
  have hnotlt0 : ¬(s.cu < 0) := Int64.not_lt.mpr hc
  have hbv : s.cu.toBitVec.toNat = s.cu.toUInt64.toNat := rfl
  have hcond := BitVec.toInt_eq_toNat_cond s.cu.toBitVec
  have hltHalf : 2 * s.cu.toBitVec.toNat < 2 ^ 64 := by
    by_cases hlt : 2 * s.cu.toBitVec.toNat < 2 ^ 64
    · exact hlt
    · simp only [hlt, ↓reduceIte] at hcond
      have := s.cu.toBitVec.isLt
      have : s.cu.toInt = s.cu.toBitVec.toInt := rfl
      omega
  have hstEq : s.cu.toInt = (s.cu.toUInt64.toNat : Int) := by
    change s.cu.toBitVec.toInt = _
    rw [hcond]; simp only [hltHalf, ↓reduceIte]; rw [hbv]
  have hnotgt : ¬(Contract.logCost s > s.cu.toUInt64) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; omega
  have hcons : SvmSyscalls.consumeCu s (Contract.logCost s) =
      some { s with cu := Int64.ofUInt64 (s.cu.toUInt64 - Contract.logCost s) } := by
    unfold SvmSyscalls.consumeCu
    simp [hnotlt0, hnotgt]
  have hrun : SvmSyscalls.solanaBuiltinSyscallHandler sc SvmSyscalls.SYS_SOL_LOG s =
      StepOutcome.cont ({ s with cu := Int64.ofUInt64 (s.cu.toUInt64 - Contract.logCost s) }.setReg 0 0) := by
    change (match SvmSyscalls.consumeCu s (Contract.logCost s) with
      | none => StepOutcome.halt .outOfCompute { s with cu := -1 }
      | some s1 =>
        match SvmSyscalls.resolveReadSlice sc.vm s1.mem (s.getReg 1) (s.getReg 2) with
        | none => StepOutcome.halt .accessViolation s1
        | some (buf, off) =>
          if !SvmSyscalls.isValidUtf8Slice buf off (s.getReg 2).toNat then StepOutcome.halt .syscallAbort s1
          else StepOutcome.cont (s1.setReg 0 0)) = _
    rw [hcons]; dsimp only; rw [hres]; simp [hutf]
  exact ⟨_, hrun, (Contract.log_meets sc).result s _ hc hrun⟩

section EpilogueProof
open Summary

private theorem ro_loadWithCfg (cfg : AgaveConfig) {roVaddr : UInt64} {ro : ByteArray}
    {f : VmState} {d : ByteArray} (hm : FrameRodata roVaddr ro f)
    {vaddr : UInt64} (hlo : roVaddr ≤ vaddr) (hhi : vaddr < 0x200000000)
    (hfit : (vaddr - roVaddr).toNat + 8 ≤ ro.size) :
    ({ f.mem with input := ⟨base, d, true⟩ } : GuestMem).loadWithCfg cfg .b8
      (Summary.ea vaddr 0) = some (readU64LE ro (vaddr - roVaddr).toNat) := by
  have hea : Summary.ea vaddr 0 = vaddr := by show vaddr + 0 = vaddr; simp
  rw [hea]
  have hvhi : vaddr.toNat < 8589934592 := UInt64.lt_iff_toNat_lt.mp hhi
  have hns : ¬(vaddr ≥ f.mem.stack.vaddr) := by
    have hs : 8589934592 ≤ f.mem.stack.vaddr.toNat := UInt64.le_iff_toNat_le.mp hm.stackAbove
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
  have hni : ¬(vaddr ≥ base) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; change ¬(17179869184 ≤ vaddr.toNat); omega
  have hnh : ¬(vaddr ≥ f.mem.heap.vaddr) := by
    have hh : 8589934592 ≤ f.mem.heap.vaddr.toNat := UInt64.le_iff_toNat_le.mp hm.heapAbove
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
  have hst : f.mem.stack.offsetOf vaddr 8 = none := by
    unfold MemRegion.offsetOf; exact ite_eq_right hns
  have hstg : f.mem.stack.offsetOfGapped cfg.stackFrameSize vaddr 8 = none := by
    unfold MemRegion.offsetOfGapped
    by_cases hz : cfg.stackFrameSize == 0
    · rw [ite_eq_left hz]; exact hst
    · rw [ite_eq_right hz, ite_eq_right hns]
  have hgap : f.mem.stack.isStackGapFault cfg vaddr 8 = false := by
    unfold MemRegion.isStackGapFault
    by_cases hz : !cfg.enableStackFrameGaps || cfg.stackFrameSize == 0
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hns]
  have hin : (MemRegion.mk base d true).offsetOf vaddr 8 = none := by
    unfold MemRegion.offsetOf; exact ite_eq_right hni
  have hhp : f.mem.heap.offsetOf vaddr 8 = none := by
    unfold MemRegion.offsetOf; exact ite_eq_right hnh
  have hro : f.mem.rodata.offsetOf vaddr 8 = some (vaddr - roVaddr).toNat := by
    rw [hm.rodata]; unfold MemRegion.offsetOf
    rw [ite_eq_left hlo]; dsimp only
    exact ite_eq_left hfit
  cases g : cfg.enableStackFrameGaps <;>
    simp only [GuestMem.loadWithCfg, GuestMem.load, g, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hst, hstg, hgap, hin, hhp, hro] <;>
    rw [hm.rodata]

private theorem ro_resolveReadSlice (cfg : AgaveConfig) {roVaddr : UInt64} {ro : ByteArray}
    {f : VmState} {d : ByteArray} (hm : FrameRodata roVaddr ro f)
    {vaddr len : UInt64} (hlen : len ≠ 0) (hlo : roVaddr ≤ vaddr) (hhi : vaddr < 0x200000000)
    (hfit : (vaddr - roVaddr).toNat + len.toNat ≤ ro.size) :
    SvmSyscalls.resolveReadSlice cfg { f.mem with input := ⟨base, d, true⟩ } vaddr len =
      some (ro, (vaddr - roVaddr).toNat) := by
  have hvhi : vaddr.toNat < 8589934592 := UInt64.lt_iff_toNat_lt.mp hhi
  have hns : ¬(vaddr ≥ f.mem.stack.vaddr) := by
    have hs : 8589934592 ≤ f.mem.stack.vaddr.toNat := UInt64.le_iff_toNat_le.mp hm.stackAbove
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
  have hni : ¬(vaddr ≥ base) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; change ¬(17179869184 ≤ vaddr.toNat); omega
  have hnh : ¬(vaddr ≥ f.mem.heap.vaddr) := by
    have hh : 8589934592 ≤ f.mem.heap.vaddr.toNat := UInt64.le_iff_toNat_le.mp hm.heapAbove
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
  have hsl : f.mem.stack.sliceOffset cfg vaddr len = none := by
    unfold MemRegion.sliceOffset
    by_cases hg : cfg.enableStackFrameGaps && cfg.stackFrameSize != 0
    · rw [ite_eq_left hg, ite_eq_right hns]
    · rw [ite_eq_right hg]; unfold MemRegion.offsetOf; exact ite_eq_right hns
  have hin : (MemRegion.mk base d true).offsetOf vaddr len = none := by
    unfold MemRegion.offsetOf; exact ite_eq_right hni
  have hhp : f.mem.heap.offsetOf vaddr len = none := by
    unfold MemRegion.offsetOf; exact ite_eq_right hnh
  have hro : f.mem.rodata.offsetOf vaddr len = some (vaddr - roVaddr).toNat := by
    rw [hm.rodata]; unfold MemRegion.offsetOf
    rw [ite_eq_left hlo]; dsimp only
    exact ite_eq_left hfit
  unfold SvmSyscalls.resolveReadSlice
  rw [ite_eq_right (by simpa using hlen)]
  simp only [hsl, hin, hhp, hro]
  rw [hm.rodata]

private theorem step_lddw {p : VerifiedProgram} {sys : SyscallHandler}
    {s : VmState} {pc k : Nat} {R : Summary.Regs} {m : GuestMem} {d : Reg} {v : UInt64}
    (hf : Fetch p pc (.lddw d v)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (Summary.St s pc k R m) =
      .cont (Summary.St s (pc + 2) (k + 1) (R.set d.toNat v) m) := by
  unfold Summary.St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  dsimp only [VmState.setReg, Insn.slots]
  simp only [Summary.tick, Summary.Regs.arr_set]

private theorem step_ja {p : VerifiedProgram} {sys : SyscallHandler}
    {s : VmState} {pc pc' k : Nat} {R : Summary.Regs} {m : GuestMem} {off : Int16}
    (hf : Fetch p pc (.ja off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (ht : jumpTargetPc pc off = pc') :
    stepInsn p sys (Summary.St s pc k R m) = .cont (Summary.St s pc' (k + 1) R m) := by
  unfold Summary.St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  dsimp only
  simp only [Summary.tick, ht]

private theorem step_jccI {p : VerifiedProgram} {sys : SyscallHandler}
    {s : VmState} {pc pc' k : Nat} {R : Summary.Regs} {m : GuestMem}
    {c : JmpCond} {d : Reg} {off : Int16} {imm : Int32} {taken : Bool}
    (hf : Fetch p pc (.jcc64Imm c d off imm)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (hb : evalJcc64 c (R.get d.toNat) (sext32To64 imm) = taken)
    (ht : (if taken then jumpTargetPc pc off else pc + 1) = pc') :
    stepInsn p sys (Summary.St s pc k R m) = .cont (Summary.St s pc' (k + 1) R m) := by
  unfold Summary.St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  dsimp only [VmState.getReg, Insn.slots]
  simp only [Summary.Regs.arr_get, hb, ht, Summary.tick]

private theorem log_and_exit {p : VerifiedProgram} {sys : SyscallHandler}
    {roVaddr : UInt64} {ro d : ByteArray} {f : VmState}
    (hp : EpilogueProg p) (hlog : LogsOk p.cfg sys) (hm : FrameRodata roVaddr ro f)
    {s : VmState} {k : Nat} {R : Summary.Regs}
    (hmem_eq : s.mem = { f.mem with input := ⟨base, d, true⟩ })
    (hfr : 0 < s.frames.size) (hb : Summary.Budget s 126) (hk : k ≤ 24)
    (hlen0 : R.r2 ≠ 0) (hlen100 : R.r2 < 100)
    (hlo : roVaddr ≤ R.r1) (hhi : R.r1 < 0x200000000)
    (hfit : (R.r1 - roVaddr).toNat + R.r2.toNat ≤ ro.size)
    (hutf : SvmSyscalls.isValidUtf8Slice ro (R.r1 - roVaddr).toNat R.r2.toNat = true) :
    Summary.Reaches p sys (Summary.St s 7509 k R s.mem) 2
      (Summary.leave s (k + 102) (R.set 0 0) s.mem) := by
  intro fuel
  have hcu1 : ¬(Summary.St s 7509 k R s.mem).cu ≤ 0 := Summary.live hb (by omega)
  have hf_log : Fetch p (Summary.St s 7509 k R s.mem).pc (.callSyscall SvmSyscalls.SYS_SOL_LOG) :=
    hp 7509 _ rfl
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, Contract.run_syscall hf_log hcu1 (fuel + 1)]
  let s_arg := Contract.args (Summary.St s 7509 k R s.mem)
  have hclean : Contract.Clean s_arg := Contract.args_cu hcu1
  have hr1 : s_arg.getReg 1 = R.r1 := rfl
  have hr2 : s_arg.getReg 2 = R.r2 := rfl
  have hcost_eq : Contract.logCost s_arg = 100 := by
    unfold Contract.logCost; rw [hr2]
    have : ¬(R.r2 ≥ 100) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hlen100
      change ¬(100 ≤ R.r2.toNat); change R.r2.toNat < 100 at hlen100; omega
    simp [this]
  have harg_cu : s_arg.cu = s.cu - Int64.ofInt ((k + 1 : Nat) : Int) := by
    show s.cu - Int64.ofInt k - 1 = _; exact Summary.tick s.cu k
  have hcost_le : ((Contract.logCost s_arg).toNat : Int) ≤ s_arg.cu.toInt := by
    rw [hcost_eq, harg_cu, Summary.spent (k := k + 1) hb (by omega)]
    unfold Summary.Budget at hb
    change (100 : Int) ≤ _; omega
  have hres : SvmSyscalls.resolveReadSlice p.cfg s_arg.mem (s_arg.getReg 1) (s_arg.getReg 2) =
      some (ro, (R.r1 - roVaddr).toNat) := by
    show SvmSyscalls.resolveReadSlice p.cfg s.mem R.r1 R.r2 = _
    rw [hmem_eq]; exact ro_resolveReadSlice p.cfg hm hlen0 hlo hhi hfit
  obtain ⟨t_log, hcont, hshape, hcu_t, _⟩ := hlog s_arg hclean hcost_le ⟨ro, _, hres, by rw [hr2]; exact hutf⟩
  change (match sys SvmSyscalls.SYS_SOL_LOG s_arg with
    | StepOutcome.cont t => runFuel p sys (fuel + 1) t
    | StepOutcome.halt c t => StepOutcome.halt c _) = _
  rw [hcont]
  have ht_cu : t_log.cu = s.cu - Int64.ofInt ((k + 101 : Nat) : Int) := by
    rw [hcost_eq, harg_cu, Summary.spent (k := k + 1) hb (by omega)] at hcu_t
    have hsp := Summary.spent (k := k + 101) hb (by omega)
    change t_log.cu.toInt = s.cu.toInt - ↑(k + 1) - 100 at hcu_t
    have heq : t_log.cu.toInt = (s.cu - Int64.ofInt ((k + 101 : Nat) : Int)).toInt := by omega
    exact Int64.le_antisymm (Int64.le_iff_toInt_le.mpr (by omega)) (Int64.le_iff_toInt_le.mpr (by omega))
  have ht_st : t_log = Summary.St s 7510 (k + 101) (R.set 0 0) s.mem := by
    rw [hshape]
    dsimp only [s_arg, Contract.args, Summary.St]
    rw [ht_cu, Summary.Regs.arr_set]
  rw [ht_st]
  dsimp only [runFuel]
  rw [Summary.exit (hp 7510 _ rfl) (Summary.live hb (by omega)) hfr]

private structure Regs4 where
  o0 : Option UInt64
  o1 : Option UInt64
  o2 : Option UInt64
  o3 : Option UInt64
  deriving DecidableEq

private def Regs4.get (w : Regs4) : Nat → Option UInt64
  | 0 => w.o0 | 1 => w.o1 | 2 => w.o2 | 3 => w.o3 | _ => none

private def Regs4.set (w : Regs4) : Nat → UInt64 → Option Regs4
  | 0, v => some { w with o0 := some v }
  | 1, v => some { w with o1 := some v }
  | 2, v => some { w with o2 := some v }
  | 3, v => some { w with o3 := some v }
  | _, _ => none

private def Regs4.apply (w : Regs4) (R : Summary.Regs) : Summary.Regs :=
  { R with
    r0 := w.o0.getD R.r0
    r1 := w.o1.getD R.r1
    r2 := w.o2.getD R.r2
    r3 := w.o3.getD R.r3 }

private theorem Regs4.apply_get {w : Regs4} {R : Summary.Regs} {i : Nat} {v : UInt64}
    (h : w.get i = some v) : (w.apply R).get i = v := by
  match i with
  | 0 | 1 | 2 | 3 => simp only [get] at h; simp [apply, Summary.Regs.get, h]
  | n + 4 => simp [get] at h

private theorem Regs4.apply_set {w w' : Regs4} {R : Summary.Regs} {i : Nat} {v : UInt64}
    (h : w.set i v = some w') : (w.apply R).set i v = w'.apply R := by
  match i with
  | 0 | 1 | 2 | 3 =>
    cases w
    simp only [set, Option.some.injEq] at h
    subst h; rfl
  | n + 4 => simp [set] at h

private def pureStep4 (pc : Nat) (w : Regs4) : Option (Nat × Regs4) :=
  match List.lookup pc epilogueTable with
  | some (.alu64Imm .mov d imm) => (w.set d.toNat (sext32To64 imm)).map (pc + 1, ·)
  | some (.alu64Imm op d imm) =>
    match w.get d.toNat with
    | some dv =>
      match evalAlu64 .v0 op true dv (sext32To64 imm) with
      | some v => (w.set d.toNat v).map (pc + 1, ·)
      | none => none
    | none => none
  | some (.alu64Reg .mov d a) =>
    match w.get a.toNat with
    | some av => (w.set d.toNat av).map (pc + 1, ·)
    | none => none
  | some (.alu64Reg op d a) =>
    match w.get d.toNat, w.get a.toNat with
    | some dv, some av =>
      match evalAlu64 .v0 op false dv av with
      | some v => (w.set d.toNat v).map (pc + 1, ·)
      | none => none
    | _, _ => none
  | some (.lddw d v) => (w.set d.toNat v).map (pc + 2, ·)
  | some (.ja off) => some (jumpTargetPc pc off, w)
  | some (.jcc64Imm c d off imm) =>
    (w.get d.toNat).map fun dv =>
      (if evalJcc64 c dv (sext32To64 imm) then jumpTargetPc pc off else pc + 1, w)
  | _ => none

private theorem pureStep4_sound {p : VerifiedProgram} {sys : SyscallHandler}
    (hv0 : p.version = .v0) (hp : EpilogueProg p)
    {s : VmState} {pc pc' k : Nat} {w w' : Regs4} {R : Summary.Regs} {m : GuestMem}
    (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (hs : pureStep4 pc w = some (pc', w')) :
    stepInsn p sys (Summary.St s pc k (w.apply R) m) =
      .cont (Summary.St s pc' (k + 1) (w'.apply R) m) := by
  unfold pureStep4 at hs
  cases hi : List.lookup pc epilogueTable with
  | none => simp [hi] at hs
  | some insn =>
    rw [hi] at hs
    have hf : Fetch p pc insn := hp pc insn hi
    cases insn
    case alu64Imm op d imm =>
      cases op <;> dsimp only at hs
      case mov =>
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨w1, hw1, hpair⟩ := hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [← Regs4.apply_set hw1]
        exact Summary.aluI hf hl (by rw [hv0]; rfl)
      all_goals
        cases hgd : w.get d.toNat with
        | none => simp [hgd] at hs
        | some dv =>
          rw [hgd] at hs; dsimp only at hs
          cases hev : evalAlu64 _ _ true dv (sext32To64 imm) with
          | none => rw [hev] at hs; simp at hs
          | some v =>
            rw [hev, Option.map_eq_some_iff] at hs
            obtain ⟨w1, hw1, hpair⟩ := hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            rw [← Regs4.apply_set hw1]
            exact Summary.aluI hf hl (by rw [hv0, Regs4.apply_get hgd]; exact hev)
    case alu64Reg op d a =>
      cases op <;> dsimp only at hs
      case mov =>
        cases hga : w.get a.toNat with
        | none => simp [hga] at hs
        | some av =>
          rw [hga] at hs; simp only [Option.map_eq_some_iff] at hs
          obtain ⟨w1, hw1, hpair⟩ := hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          rw [← Regs4.apply_set hw1]
          exact Summary.aluR hf hl (by rw [hv0, Regs4.apply_get hga]; rfl)
      all_goals
        cases hgd : w.get d.toNat with
        | none => simp [hgd] at hs
        | some dv =>
          cases hga : w.get a.toNat with
          | none => simp [hgd, hga] at hs
          | some av =>
            rw [hgd, hga] at hs; dsimp only at hs
            cases hev : evalAlu64 _ _ false dv av with
            | none => rw [hev] at hs; simp at hs
            | some v =>
              rw [hev, Option.map_eq_some_iff] at hs
              obtain ⟨w1, hw1, hpair⟩ := hs
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              rw [← Regs4.apply_set hw1]
              exact Summary.aluR hf hl
                (by rw [hv0, Regs4.apply_get hgd, Regs4.apply_get hga]; exact hev)
    case lddw d v =>
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨w1, hw1, hpair⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rw [← Regs4.apply_set hw1]
      exact step_lddw hf hl
    case ja off =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact step_ja hf hl rfl
    case jcc64Imm c d off imm =>
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨dv, hgd, hpair⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact step_jccI hf hl (by rw [Regs4.apply_get hgd]) rfl
    all_goals cases hs

private def pureRun4 (stopPc : Nat) : Nat → Nat → Nat → Regs4 → Option (Nat × Regs4)
  | 0, _, _, _ => none
  | fuel + 1, pc, k, w =>
    if pc == stopPc then some (k, w)
    else match pureStep4 pc w with
      | some (pc', w') => pureRun4 stopPc fuel pc' (k + 1) w'
      | none => none

private theorem pureRun4_ge {stopPc : Nat} :
    ∀ {fuel pc k k' : Nat} {w w' : Regs4},
      pureRun4 stopPc fuel pc k w = some (k', w') → k ≤ k'
  | 0, _, _, _, _, _, h => by simp [pureRun4] at h
  | fuel + 1, pc, k, k', w, w', h => by
    unfold pureRun4 at h
    split at h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact Nat.le_refl _
    · split at h
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (pureRun4_ge h))
      · cases h

private theorem pureRun4_sound {p : VerifiedProgram} {sys : SyscallHandler}
    (hv0 : p.version = .v0) (hp : EpilogueProg p)
    {s : VmState} {R : Summary.Regs} {m : GuestMem} {N stopPc : Nat} (hb : Summary.Budget s N) :
    ∀ {fuel pc k k' : Nat} {w w' : Regs4},
      pureRun4 stopPc fuel pc k w = some (k', w') → k' ≤ N →
      ∃ d, k' = k + d ∧
        Summary.Reaches p sys (Summary.St s pc k (w.apply R) m) d
          (Summary.St s stopPc k' (w'.apply R) m)
  | 0, _, _, _, _, _, h, _ => by simp [pureRun4] at h
  | fuel + 1, pc, k, k', w, w', h, hle => by
    unfold pureRun4 at h
    by_cases hstop : pc == stopPc
    · simp only [hstop, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [beq_iff_eq.mp hstop]
      exact ⟨0, by omega, Summary.Reaches.refl _⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : pureStep4 pc w with
      | none => simp [hs] at h
      | some pr =>
        rcases pr with ⟨pc₁, w₁⟩
        rw [hs] at h
        have hlt : k < N := by have := pureRun4_ge h; omega
        have hstep := pureStep4_sound (sys := sys) (s := s) (R := R) (m := m) hv0 hp
          (Summary.live hb hlt) hs
        obtain ⟨d, hd, hr⟩ := pureRun4_sound hv0 hp hb h hle
        exact ⟨d + 1, by omega, Summary.Reaches.cons hstep hr⟩

private theorem pureRun4_at {p : VerifiedProgram} {sys : SyscallHandler}
    (hv0 : p.version = .v0) (hp : EpilogueProg p)
    {s : VmState} {R : Summary.Regs} {m : GuestMem} {N : Nat}
    (stopPc fuel pc k k' : Nat) (w w' : Regs4)
    (hb : Summary.Budget s N)
    (h : pureRun4 stopPc fuel pc k w = some (k', w')) (hle : k' ≤ N) :
    Summary.Reaches p sys (Summary.St s pc k (w.apply R) m) (k' - k)
      (Summary.St s stopPc k' (w'.apply R) m) := by
  obtain ⟨d, hd, hr⟩ := pureRun4_sound (sys := sys) (R := R) (m := m) hv0 hp hb h hle
  have : d = k' - k := by omega
  subst this; exact hr

private theorem custom_tail {p : VerifiedProgram} {sys : SyscallHandler}
    (hp : EpilogueProg p) {s : VmState} {R : Summary.Regs} {ptrVal lenVal : UInt64}
    (hb : Summary.Budget s 126)
    (hl1 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea R.r1 0) = some ptrVal)
    (hl2 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea R.r3 0) = some lenVal) :
    Summary.Reaches p sys (Summary.St s 7503 21 R s.mem) 3
      (Summary.St s 7509 24 ((R.set 1 ptrVal).set 2 lenVal) s.mem) := by
  have s1 := Summary.load (sys := sys) (s := s) (k := 21) (R := R) (hp 7503 _ rfl)
    (Summary.live hb (by decide)) hl1
  have hl2' : s.mem.loadWithCfg p.cfg .b8 (Summary.ea ((R.set 1 ptrVal).get 3) 0) = some lenVal := hl2
  have s2 := Summary.load (sys := sys) (s := s) (k := 22) (R := R.set 1 ptrVal) (hp 7504 _ rfl)
    (Summary.live hb (by decide)) hl2'
  have s3 := step_ja (sys := sys) (s := s) (k := 23) (R := (R.set 1 ptrVal).set 2 lenVal) (m := s.mem)
    (hp 7505 _ rfl) (Summary.live hb (by decide)) rfl
  exact Summary.Reaches.cons s1 (Summary.Reaches.cons s2 (Summary.Reaches.cons s3 (Summary.Reaches.refl _)))

private theorem print_error_run {p : VerifiedProgram} {sys : SyscallHandler}
    {roVaddr : UInt64} {ro d : ByteArray} {f : VmState}
    (hv0 : p.version = .v0) (hp : EpilogueProg p) (hro : epilogueRodata roVaddr ro)
    (hm : FrameRodata roVaddr ro f) (hlog : LogsOk p.cfg sys)
    {s : VmState} {e : Error}
    (hpc : s.pc = 7357) (hsz : s.regs.size = 11) (hfr : 0 < s.frames.size)
    (hmem_eq : s.mem = { f.mem with input := ⟨base, d, true⟩ })
    (herr : Error.ofRegs (s.getReg 1) (s.getReg 2) = e) (hv : e.Valid)
    (hb : Summary.Budget s 126) :
    ∃ n t, n ≤ 26 ∧ Summary.Reaches p sys s n t ∧ Summary.Returned s t ∧
      t.cu = s.cu - Int64.ofInt (n + 100) ∧
      t = { s with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames } ∧
      t.regs.size = 11 := by
  let R0 := Summary.Regs.ofArray s.regs
  have he : Summary.St s 7357 0 R0 s.mem = s := by
    unfold Summary.St; rw [Summary.Regs.ofArray_arr hsz, ← hpc]; simp
  obtain ⟨hrov, hrosz, t1p, t1l, t3p, t3l, t4p, t4l, t17p, t17l, u3, u6, u7, u9, u1c, u3c, u4c, u17c⟩ := hro
  subst hrov
  have hpre : ∃ (k : Nat) (R : Summary.Regs),
      k ≤ 24 ∧ Summary.Reaches p sys s k (Summary.St s 7509 k R s.mem) ∧
      R.r2 ≠ 0 ∧ R.r2 < 100 ∧ 0x100000120 ≤ R.r1 ∧ R.r1 < 0x200000000 ∧
      (R.r1 - 0x100000120).toNat + R.r2.toNat ≤ ro.size ∧
      SvmSyscalls.isValidUtf8Slice ro (R.r1 - 0x100000120).toNat R.r2.toNat = true := by
    rw (occs := .pos [1]) [← he]
    have herr' : Error.ofRegs s.regs[1]! s.regs[2]! = e := herr
    have hcases := Error.ofRegs_valid herr' hv
    rcases hcases with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ |
        ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩
    · have hw : R0 = Regs4.apply ⟨none, some 3, none, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]
      rw [hw]
      exact ⟨9, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 7509 12 7357 0 9 ⟨none, some 3, none, none⟩
          ⟨none, some 0x1000192ef, some 25, none⟩ hb (by decide +kernel) (by decide),
        by
          change (25 : UInt64) ≠ 0 ∧ (25 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x1000192ef; decide,
            by change (0x1000192ef : UInt64) < 0x200000000; decide,
            by
              change ((0x1000192ef : UInt64) - 0x100000120).toNat + (25 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x1000192ef : UInt64) - 0x100000120).toNat 25 = true
              rw [show ((0x1000192ef : UInt64) - 0x100000120).toNat = 0x192ef - 0x120 by decide +kernel]
              exact u3⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 6, none, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]
      rw [hw]
      exact ⟨9, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 7509 12 7357 0 9 ⟨none, some 6, none, none⟩
          ⟨none, some 0x10001933a, some 25, none⟩ hb (by decide +kernel) (by decide),
        by
          change (25 : UInt64) ≠ 0 ∧ (25 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x10001933a; decide,
            by change (0x10001933a : UInt64) < 0x200000000; decide,
            by
              change ((0x10001933a : UInt64) - 0x100000120).toNat + (25 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x10001933a : UInt64) - 0x100000120).toNat 25 = true
              rw [show ((0x10001933a : UInt64) - 0x100000120).toNat = 0x1933a - 0x120 by decide +kernel]
              exact u6⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 7, none, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 7509 12 7357 0 10 ⟨none, some 7, none, none⟩
          ⟨none, some 0x100019353, some 31, none⟩ hb (by decide +kernel) (by decide),
        by
          change (31 : UInt64) ≠ 0 ∧ (31 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x100019353; decide,
            by change (0x100019353 : UInt64) < 0x200000000; decide,
            by
              change ((0x100019353 : UInt64) - 0x100000120).toNat + (31 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x100019353 : UInt64) - 0x100000120).toNat 31 = true
              rw [show ((0x100019353 : UInt64) - 0x100000120).toNat = 0x19353 - 0x120 by decide +kernel]
              exact u7⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 9, none, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 7509 12 7357 0 10 ⟨none, some 9, none, none⟩
          ⟨none, some 0x1000193f8, some 27, none⟩ hb (by decide +kernel) (by decide),
        by
          change (27 : UInt64) ≠ 0 ∧ (27 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x1000193f8; decide,
            by change (0x1000193f8 : UInt64) < 0x200000000; decide,
            by
              change ((0x1000193f8 : UInt64) - 0x100000120).toNat + (27 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x1000193f8 : UInt64) - 0x100000120).toNat 27 = true
              rw [show ((0x1000193f8 : UInt64) - 0x100000120).toNat = 0x193f8 - 0x120 by decide +kernel]
              exact u9⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 1, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      have h1 := pureRun4_at (sys := sys) (R := R0) (m := s.mem) hv0 hp
        7503 25 7357 0 21 ⟨none, some 0, some 1, none⟩
        ⟨none, some 0x100019c38, some 8, some 0x1000198f8⟩ hb (by decide +kernel) (by decide)
      have hl1 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019c38 0) = some 0x100019603 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t1p
      have hl2 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x1000198f8 0) = some 25 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t1l
      exact ⟨24, _, by decide, h1.trans (custom_tail hp hb hl1 hl2),
        by
          change (25 : UInt64) ≠ 0 ∧ (25 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x100019603; decide,
            by change (0x100019603 : UInt64) < 0x200000000; decide,
            by
              change ((0x100019603 : UInt64) - 0x100000120).toNat + (25 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x100019603 : UInt64) - 0x100000120).toNat 25 = true
              rw [show ((0x100019603 : UInt64) - 0x100000120).toNat = 0x19603 - 0x120 by decide +kernel]
              exact u1c⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 3, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      have h1 := pureRun4_at (sys := sys) (R := R0) (m := s.mem) hv0 hp
        7503 25 7357 0 21 ⟨none, some 0, some 3, none⟩
        ⟨none, some 0x100019c48, some 24, some 0x100019908⟩ hb (by decide +kernel) (by decide)
      have hl1 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019c48 0) = some 0x10001962f := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t3p
      have hl2 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019908 0) = some 44 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t3l
      exact ⟨24, _, by decide, h1.trans (custom_tail hp hb hl1 hl2),
        by
          change (44 : UInt64) ≠ 0 ∧ (44 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x10001962f; decide,
            by change (0x10001962f : UInt64) < 0x200000000; decide,
            by
              change ((0x10001962f : UInt64) - 0x100000120).toNat + (44 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x10001962f : UInt64) - 0x100000120).toNat 44 = true
              rw [show ((0x10001962f : UInt64) - 0x100000120).toNat = 0x1962f - 0x120 by decide +kernel]
              exact u3c⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 4, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      have h1 := pureRun4_at (sys := sys) (R := R0) (m := s.mem) hv0 hp
        7503 25 7357 0 21 ⟨none, some 0, some 4, none⟩
        ⟨none, some 0x100019c50, some 32, some 0x100019910⟩ hb (by decide +kernel) (by decide)
      have hl1 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019c50 0) = some 0x10001965b := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t4p
      have hl2 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019910 0) = some 27 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t4l
      exact ⟨24, _, by decide, h1.trans (custom_tail hp hb hl1 hl2),
        by
          change (27 : UInt64) ≠ 0 ∧ (27 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x10001965b; decide,
            by change (0x10001965b : UInt64) < 0x200000000; decide,
            by
              change ((0x10001965b : UInt64) - 0x100000120).toNat + (27 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x10001965b : UInt64) - 0x100000120).toNat 27 = true
              rw [show ((0x10001965b : UInt64) - 0x100000120).toNat = 0x1965b - 0x120 by decide +kernel]
              exact u4c⟩⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 17, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      have h1 := pureRun4_at (sys := sys) (R := R0) (m := s.mem) hv0 hp
        7503 25 7357 0 21 ⟨none, some 0, some 17, none⟩
        ⟨none, some 0x100019cb8, some 136, some 0x100019978⟩ hb (by decide +kernel) (by decide)
      have hl1 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019cb8 0) = some 0x100019871 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t17p
      have hl2 : s.mem.loadWithCfg p.cfg .b8 (Summary.ea 0x100019978 0) = some 24 := by
        rw [hmem_eq, ro_loadWithCfg p.cfg hm (by decide) (by decide) (Nat.le_trans (by decide) hrosz)]
        exact congrArg some t17l
      exact ⟨24, _, by decide, h1.trans (custom_tail hp hb hl1 hl2),
        by
          change (24 : UInt64) ≠ 0 ∧ (24 : UInt64) < 100 ∧ _
          exact ⟨by decide, by decide, by change (0x100000120 : UInt64) ≤ 0x100019871; decide,
            by change (0x100019871 : UInt64) < 0x200000000; decide,
            by
              change ((0x100019871 : UInt64) - 0x100000120).toNat + (24 : UInt64).toNat ≤ _
              exact Nat.le_trans (by decide +kernel) hrosz,
            by
              change SvmSyscalls.isValidUtf8Slice ro ((0x100019871 : UInt64) - 0x100000120).toNat 24 = true
              rw [show ((0x100019871 : UInt64) - 0x100000120).toNat = 0x19871 - 0x120 by decide +kernel]
              exact u17c⟩⟩
  obtain ⟨k, R, hk, hr1, hlen0, hlen100, hlo, hhi, hfit, hutf⟩ := hpre
  have hr2 := log_and_exit hp hlog hm hmem_eq hfr hb hk hlen0 hlen100 hlo hhi hfit hutf
  refine ⟨k + 2, _, by omega, hr1.trans hr2, ?_, ?_, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show s.cu - Int64.ofInt ((k + 102 : Nat) : Int) = s.cu - Int64.ofInt ((k + 2 + 100 : Nat) : Int)
    rfl

private theorem from_error_run {p : VerifiedProgram} {sys : SyscallHandler}
    (hv0 : p.version = .v0) (hp : EpilogueProg p)
    {s : VmState} {e : Error}
    (hpc : s.pc = 117) (hsz : s.regs.size = 11) (hfr : 0 < s.frames.size)
    (herr : Error.ofRegs (s.getReg 1) (s.getReg 2) = e) (hv : e.Valid)
    (hb : Summary.Budget s 12) :
    ∃ n t, n ≤ 11 ∧ Summary.Reaches p sys s n t ∧ Summary.Returned s t ∧
      t.cu = s.cu - Int64.ofInt n ∧ t.getReg 0 = e.toCode ∧
      t = { s with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames } ∧
      t.regs.size = 11 := by
  let R0 := Summary.Regs.ofArray s.regs
  have he : Summary.St s 117 0 R0 s.mem = s := by
    unfold Summary.St; rw [Summary.Regs.ofArray_arr hsz, ← hpc]; simp
  have h117 : stepInsn p sys (Summary.St s 117 0 R0 s.mem) =
      .cont (Summary.St s 118 1 (R0.set 0 R0.r2) s.mem) :=
    Summary.aluR (hp 117 _ rfl) (Summary.live hb (by decide)) (by rw [hv0]; rfl)
  let R1 := R0.set 0 R0.r2
  have hpre : ∃ (k : Nat) (R : Summary.Regs),
      k ≤ 10 ∧ Summary.Reaches p sys s k (Summary.St s 224 k R s.mem) ∧ R.r0 = e.toCode := by
    rw (occs := .pos [1]) [← he]
    have herr' : Error.ofRegs s.regs[1]! s.regs[2]! = e := herr
    have hcases := Error.ofRegs_valid herr' hv
    rcases hcases with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ |
        ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩ | ⟨rfl, hr1, hr2⟩
    · have hw : R1 = Regs4.apply ⟨none, some 3, none, none⟩ R1 := by
        dsimp only [R1, R0, Summary.Regs.set, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]; rfl
      have hrest := pureRun4_at (sys := sys) (R := R1) (m := s.mem) hv0 hp
        224 15 118 1 9 ⟨none, some 3, none, none⟩ ⟨some 0x400000000, some 3, none, none⟩ hb
        (by decide +kernel) (by decide)
      rw [← hw] at hrest
      exact ⟨9, _, by decide, Summary.Reaches.cons h117 hrest, rfl⟩
    · have hw : R1 = Regs4.apply ⟨none, some 6, none, none⟩ R1 := by
        dsimp only [R1, R0, Summary.Regs.set, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]; rfl
      have hrest := pureRun4_at (sys := sys) (R := R1) (m := s.mem) hv0 hp
        224 15 118 1 9 ⟨none, some 6, none, none⟩ ⟨some 0x700000000, some 6, none, none⟩ hb
        (by decide +kernel) (by decide)
      rw [← hw] at hrest
      exact ⟨9, _, by decide, Summary.Reaches.cons h117 hrest, rfl⟩
    · have hw : R1 = Regs4.apply ⟨none, some 7, none, none⟩ R1 := by
        dsimp only [R1, R0, Summary.Regs.set, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]; rfl
      have hrest := pureRun4_at (sys := sys) (R := R1) (m := s.mem) hv0 hp
        224 15 118 1 10 ⟨none, some 7, none, none⟩ ⟨some 0x800000000, some 7, none, none⟩ hb
        (by decide +kernel) (by decide)
      rw [← hw] at hrest
      exact ⟨10, _, by decide, Summary.Reaches.cons h117 hrest, rfl⟩
    · have hw : R1 = Regs4.apply ⟨none, some 9, none, none⟩ R1 := by
        dsimp only [R1, R0, Summary.Regs.set, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1]; rfl
      have hrest := pureRun4_at (sys := sys) (R := R1) (m := s.mem) hv0 hp
        224 15 118 1 10 ⟨none, some 9, none, none⟩ ⟨some 0xa00000000, some 9, none, none⟩ hb
        (by decide +kernel) (by decide)
      rw [← hw] at hrest
      exact ⟨10, _, by decide, Summary.Reaches.cons h117 hrest, rfl⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 1, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 224 15 117 0 10 ⟨none, some 0, some 1, none⟩
          ⟨some 1, some 0, some 1, none⟩ hb (by decide +kernel) (by decide), rfl⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 3, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 224 15 117 0 10 ⟨none, some 0, some 3, none⟩
          ⟨some 3, some 0, some 3, none⟩ hb (by decide +kernel) (by decide), rfl⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 4, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 224 15 117 0 10 ⟨none, some 0, some 4, none⟩
          ⟨some 4, some 0, some 4, none⟩ hb (by decide +kernel) (by decide), rfl⟩
    · have hw : R0 = Regs4.apply ⟨none, some 0, some 17, none⟩ R0 := by
        dsimp only [R0, Summary.Regs.ofArray, Regs4.apply, Option.getD]; rw [hr1, hr2]
      rw [hw]
      exact ⟨10, _, by decide,
        pureRun4_at (R := R0) (m := s.mem) hv0 hp 224 15 117 0 10 ⟨none, some 0, some 17, none⟩
          ⟨some 17, some 0, some 17, none⟩ hb (by decide +kernel) (by decide), rfl⟩
  obtain ⟨k, R, hk, hr, hr0⟩ := hpre
  have hex := Summary.exit (sys := sys) (R := R) (m := s.mem) (hp 224 _ rfl)
    (Summary.live (k := k) hb (by omega)) hfr
  exact ⟨k + 1, Summary.leave s (k + 1) R s.mem, by omega,
    hr.trans (Summary.Reaches.cons hex (Summary.Reaches.refl _)),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hr0, rfl, rfl⟩

private theorem vmState_eq_snap (a b : VmState) (pc : Nat) (regs : Array UInt64) (d : ByteArray)
    (cu : Int64)
    (hregs : a.regs = regs) (hpc : a.pc = pc) (hcu : a.cu = cu) (hfr : a.frames = #[])
    (hmem : a.mem = { b.mem with input := ⟨base, d, true⟩ })
    (hfv : a.faultVaddr = b.faultVaddr) (hfl : a.faultLen = b.faultLen)
    (hfk : a.faultKind = b.faultKind) (hrd : a.returnData = b.returnData)
    (hrp : a.returnProgramId = b.returnProgramId) :
    a = (Snap.mk pc regs d).vm b cu := by
  cases a; cases b; dsimp only at *; subst_vars; rfl

theorem epilogue_returns {p : VerifiedProgram} {text ro : ByteArray} {roVaddr : UInt64}
    {sys : SyscallHandler} {f : VmState} {t : Snap} {e : Error}
    (hd : Decoded p .v0 text false) (hc : epilogueCode text) (hro : epilogueRodata roVaddr ro)
    (hdepth : 1 < p.cfg.maxCallDepth) (hm : FrameRodata roVaddr ro f)
    (hlog : LogsOk p.cfg sys)
    (hsz : t.regs.size = 11) (hpc : t.pc = 5078)
    (herr : Error.ofRegs t.regs[6]! t.regs[7]! = e) (hv : e.Valid)
    (cu : Int64) (hcu : 145 ≤ cu.toInt) :
    ∃ (steps : Nat) (finalRegs : Array UInt64),
      steps ≤ 45 ∧ finalRegs.size = 11 ∧ finalRegs[0]! = e.toCode ∧
      ∀ (rem : Nat), runFuel p sys (rem + steps) (t.vm f cu) =
        .halt .ok ((Snap.mk 3798 finalRegs t.data).vm f (cu - Int64.ofInt ((steps + 100 : Nat) : Int))) := by
  have hp := epilogue_prog hd hc
  have hv0 := hd.version
  have ht7357 : 7357 < p.numSlots ∧ p.insns[7357]!.isSome := by
    have h := hp 7357 _ rfl; exact ⟨h.1, by rw [h.2]; rfl⟩
  have ht117 : 117 < p.numSlots ∧ p.insns[117]!.isSome := by
    have h := hp 117 _ rfl; exact ⟨h.1, by rw [h.2]; rfl⟩
  let c0 := t.vm f cu
  have hc0_cu : c0.cu = cu := rfl
  have hb0 : Summary.Budget c0 145 := hcu
  have he0 : Summary.St c0 5078 0 (Summary.Regs.ofArray t.regs) c0.mem = c0 := by
    unfold Summary.St; rw [Summary.Regs.ofArray_arr hsz]; dsimp only [c0, Snap.vm]; rw [hpc]; simp
  have h5078 : stepInsn p sys (Summary.St c0 5078 0 (Summary.Regs.ofArray t.regs) c0.mem) =
      .cont (Summary.St c0 5079 1 ((Summary.Regs.ofArray t.regs).set 1 (Summary.Regs.ofArray t.regs).r6) c0.mem) :=
    Summary.aluR (hp 5078 _ rfl) (Summary.live hb0 (by omega)) (by rw [hv0]; rfl)
  have h5079 : stepInsn p sys (Summary.St c0 5079 1 ((Summary.Regs.ofArray t.regs).set 1 (Summary.Regs.ofArray t.regs).r6) c0.mem) =
      .cont (Summary.St c0 5080 2 (((Summary.Regs.ofArray t.regs).set 1 (Summary.Regs.ofArray t.regs).r6).set 2 (Summary.Regs.ofArray t.regs).r7) c0.mem) :=
    Summary.aluR (hp 5079 _ rfl) (Summary.live hb0 (by omega)) (by rw [hv0]; rfl)
  let c_call1 := Summary.St c0 5080 2 (((Summary.Regs.ofArray t.regs).set 1 (Summary.Regs.ofArray t.regs).r6).set 2 (Summary.Regs.ofArray t.regs).r7) c0.mem
  have h5080 : stepInsn p sys c_call1 = .cont (Summary.enterCall p c_call1 7357) :=
    Summary.step_call (c := c_call1) (f := 7357) (hp 5080 _ rfl) (Summary.live hb0 (by omega))
      ⟨ht7357, by dsimp only [c_call1, Summary.St, c0, Snap.vm]; simpa using hdepth⟩
  let s1 := Summary.enterCall p c_call1 7357
  have hs1_sz : s1.regs.size = 11 := by
    dsimp only [s1, Summary.enterCall, c_call1, Summary.St]; rw [array_set_bang_size]; rfl
  have hs1_fr : 0 < s1.frames.size := by
    dsimp only [s1, Summary.enterCall, c_call1, Summary.St, c0, Snap.vm]; simp
  have hs1_r1 : s1.getReg 1 = t.regs[6]! := by
    dsimp only [s1, Summary.enterCall, VmState.getReg, c_call1, Summary.St]
    rw [getElem_bang_set_bang_ne _ _ _ _ (by decide)]; rfl
  have hs1_r2 : s1.getReg 2 = t.regs[7]! := by
    dsimp only [s1, Summary.enterCall, VmState.getReg, c_call1, Summary.St]
    rw [getElem_bang_set_bang_ne _ _ _ _ (by decide)]; rfl
  have hs1_cu : s1.cu = c0.cu - Int64.ofInt ((3 : Nat) : Int) := by
    show c0.cu - Int64.ofInt 2 - 1 = _; exact Summary.tick c0.cu 2
  have hb1 : Summary.Budget s1 126 := by
    unfold Summary.Budget; rw [hs1_cu, Summary.spent (s := c0) (k := 3) hb0 (by omega)]
    unfold Summary.Budget at hb0; omega
  obtain ⟨n1, u1, hn1, hr1, ret1, hu1_cu, hu1_shape, hu1_sz⟩ :=
    print_error_run (sys := sys) hv0 hp hro hm hlog (s := s1) rfl hs1_sz hs1_fr rfl
      (by rw [hs1_r1, hs1_r2]; exact herr) hv hb1
  have hs1_back : s1.frames.back! = ⟨t.regs[6]!, t.regs[7]!, t.regs[8]!, t.regs[9]!, t.regs[10]!, 5081⟩ := rfl
  have hu1_pc : u1.pc = 5081 := by rw [ret1.pc, hs1_back]
  have hu1_fr : u1.frames = #[] := by rw [ret1.frames]; rfl
  have hu1_r6 : u1.regs[6]! = t.regs[6]! := by
    change u1.getReg 6 = _; rw [ret1.r6, hs1_back]
  have hu1_r7 : u1.regs[7]! = t.regs[7]! := by
    change u1.getReg 7 = _; rw [ret1.r7, hs1_back]
  have hu1_cu' : u1.cu = c0.cu - Int64.ofInt ((n1 + 103 : Nat) : Int) := by
    have h1 : s1.cu - Int64.ofInt ((n1 + 100 : Nat) : Int) = u1.cu := hu1_cu.symm
    rw [← h1, hs1_cu, Summary.sub_ofInt]; congr 2; omega
  have hbu1 : Summary.Budget u1 16 := by
    unfold Summary.Budget; rw [hu1_cu', Summary.spent (s := c0) (k := n1 + 103) hb0 (by omega)]
    unfold Summary.Budget at hb0; omega
  have he1 : Summary.St u1 5081 0 (Summary.Regs.ofArray u1.regs) u1.mem = u1 := by
    unfold Summary.St; rw [Summary.Regs.ofArray_arr hu1_sz, ← hu1_pc]; simp
  have h5081 : stepInsn p sys (Summary.St u1 5081 0 (Summary.Regs.ofArray u1.regs) u1.mem) =
      .cont (Summary.St u1 5082 1 ((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6) u1.mem) :=
    Summary.aluR (hp 5081 _ rfl) (Summary.live hbu1 (by omega)) (by rw [hv0]; rfl)
  have h5082 : stepInsn p sys (Summary.St u1 5082 1 ((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6) u1.mem) =
      .cont (Summary.St u1 5083 2 (((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6).set 2 (Summary.Regs.ofArray u1.regs).r7) u1.mem) :=
    Summary.aluR (hp 5082 _ rfl) (Summary.live hbu1 (by omega)) (by rw [hv0]; rfl)
  have h5083 : stepInsn p sys (Summary.St u1 5083 2 (((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6).set 2 (Summary.Regs.ofArray u1.regs).r7) u1.mem) =
      .cont (Summary.St u1 3797 3 (((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6).set 2 (Summary.Regs.ofArray u1.regs).r7) u1.mem) :=
    step_ja (hp 5083 _ rfl) (Summary.live hbu1 (by omega)) rfl
  let c_call2 := Summary.St u1 3797 3 (((Summary.Regs.ofArray u1.regs).set 1 (Summary.Regs.ofArray u1.regs).r6).set 2 (Summary.Regs.ofArray u1.regs).r7) u1.mem
  have h3797 : stepInsn p sys c_call2 = .cont (Summary.enterCall p c_call2 117) :=
    Summary.step_call (c := c_call2) (f := 117) (hp 3797 _ rfl) (Summary.live hbu1 (by omega))
      ⟨ht117, by dsimp only [c_call2, Summary.St]; rw [hu1_fr]; simpa using hdepth⟩
  let s2 := Summary.enterCall p c_call2 117
  have hs2_sz : s2.regs.size = 11 := by
    dsimp only [s2, Summary.enterCall, c_call2, Summary.St]; rw [array_set_bang_size]; rfl
  have hs2_fr : 0 < s2.frames.size := by
    dsimp only [s2, Summary.enterCall, c_call2, Summary.St]; rw [hu1_fr]; simp
  have hs2_r1 : s2.getReg 1 = t.regs[6]! := by
    dsimp only [s2, Summary.enterCall, VmState.getReg, c_call2, Summary.St]
    rw [getElem_bang_set_bang_ne _ _ _ _ (by decide)]; exact hu1_r6
  have hs2_r2 : s2.getReg 2 = t.regs[7]! := by
    dsimp only [s2, Summary.enterCall, VmState.getReg, c_call2, Summary.St]
    rw [getElem_bang_set_bang_ne _ _ _ _ (by decide)]; exact hu1_r7
  have hs2_cu : s2.cu = c0.cu - Int64.ofInt ((n1 + 107 : Nat) : Int) := by
    have htick : s2.cu = u1.cu - Int64.ofInt ((4 : Nat) : Int) := by
      show u1.cu - Int64.ofInt ((3 : Nat) : Int) - 1 = _; exact Summary.tick u1.cu 3
    rw [htick, hu1_cu', Summary.sub_ofInt]
  have hb2 : Summary.Budget s2 12 := by
    unfold Summary.Budget; rw [hs2_cu, Summary.spent (s := c0) (k := n1 + 107) hb0 (by omega)]
    unfold Summary.Budget at hb0; omega
  obtain ⟨n2, u2, hn2, hr2, ret2, hu2_cu, hu2_r0, hu2_shape, hu2_sz⟩ :=
    from_error_run (sys := sys) hv0 hp (s := s2) rfl hs2_sz hs2_fr
      (by rw [hs2_r1, hs2_r2]; exact herr) hv hb2
  have hu2_pc : u2.pc = 3798 := by
    rw [ret2.pc]; dsimp only [s2, Summary.enterCall, c_call2, Summary.St]; rw [hu1_fr]; rfl
  have hu2_fr : u2.frames = #[] := by
    rw [ret2.frames]; dsimp only [s2, Summary.enterCall, c_call2, Summary.St]; rw [hu1_fr]; rfl
  have hu2_cu' : u2.cu = c0.cu - Int64.ofInt ((n1 + n2 + 107 : Nat) : Int) := by
    have h2 : s2.cu - Int64.ofInt ((n2 : Nat) : Int) = u2.cu := hu2_cu.symm
    rw [← h2, hs2_cu, Summary.sub_ofInt]; congr 2; omega
  have hu2_pos : ¬u2.cu ≤ 0 := by
    rw [hu2_cu']; exact Summary.live (s := c0) (k := n1 + n2 + 107) hb0 (by omega)
  have hexit : stepInsn p sys u2 = .halt .ok { u2 with cu := u2.cu - 1 } := by
    have hf3798 : Fetch p u2.pc .exit := by rw [hu2_pc]; exact hp 3798 _ rfl
    rw [stepInsn, ite_eq_right hu2_pos, ite_eq_right (Nat.not_le.mpr hf3798.1), hf3798.2]
    simp [hu2_fr]
  have hpre_reach : Summary.Reaches p sys c0 (3 + n1 + (4 + n2)) u2 := by
    have r_a : Summary.Reaches p sys c0 3 s1 := by
      rw [← he0]
      exact Summary.Reaches.cons h5078 (Summary.Reaches.cons h5079 (Summary.Reaches.cons h5080 (Summary.Reaches.refl _)))
    have r_b : Summary.Reaches p sys u1 4 s2 := by
      rw [← he1]
      exact Summary.Reaches.cons h5081 (Summary.Reaches.cons h5082 (Summary.Reaches.cons h5083
        (Summary.Reaches.cons h3797 (Summary.Reaches.refl _))))
    exact (r_a.trans hr1).trans (r_b.trans hr2)
  have hu2_mem : u2.mem = { f.mem with input := ⟨base, t.data, true⟩ } := by
    have hm2 : u2.mem = s2.mem := by rw [hu2_shape]
    have hm1 : u1.mem = s1.mem := by rw [hu1_shape]
    rw [hm2]; change u1.mem = _; rw [hm1]; rfl
  have hfinal_cu : u2.cu - 1 = cu - Int64.ofInt (((n1 + n2 + 8) + 100 : Nat) : Int) := by
    rw [hu2_cu', hc0_cu, show (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) from rfl, Summary.sub_ofInt]

  have hfinal_vm : { u2 with cu := u2.cu - 1 } =
      (Snap.mk 3798 u2.regs t.data).vm f (cu - Int64.ofInt (((n1 + n2 + 8) + 100 : Nat) : Int)) :=
    vmState_eq_snap _ f 3798 u2.regs t.data (cu - Int64.ofInt (((n1 + n2 + 8) + 100 : Nat) : Int))
      rfl hu2_pc hfinal_cu hu2_fr hu2_mem
      (by show u2.faultVaddr = _; rw [hu2_shape]; change u1.faultVaddr = _; rw [hu1_shape]; rfl)
      (by show u2.faultLen = _; rw [hu2_shape]; change u1.faultLen = _; rw [hu1_shape]; rfl)
      (by show u2.faultKind = _; rw [hu2_shape]; change u1.faultKind = _; rw [hu1_shape]; rfl)
      (by show u2.returnData = _; rw [hu2_shape]; change u1.returnData = _; rw [hu1_shape]; rfl)
      (by show u2.returnProgramId = _; rw [hu2_shape]; change u1.returnProgramId = _; rw [hu1_shape]; rfl)
  refine ⟨n1 + n2 + 8, u2.regs, by omega, hu2_sz, hu2_r0, fun rem => ?_⟩
  rw [show rem + (n1 + n2 + 8) = (rem + 1) + (3 + n1 + (4 + n2)) by omega,
    hpre_reach (rem + 1)]
  dsimp only [runFuel]
  rw [hexit, hfinal_vm]

end EpilogueProof

/-! ## All-paths SPL Token Transfer certificate and `Sbpf.runFuel` theorem -/

/-- Checked evidence about `spl_token.so` covering every path of three-account `Transfer`:
both the `transferTree` region from entry PC 225 and the shared error epilogue at PC 5078. -/
structure TransferCertificate (elf : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  start : image.entryPc = 225
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  code : transferTreeCode image.text
  epilogue : epilogueCode image.text
  rodata : epilogueRodata image.rodataVaddr image.rodata

def certifyTransfer (elf : ByteArray) : Except String (TransferCertificate elf) := do
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if he : image.entryPc = 225 then
        if hc : transferTreeCode image.text then
          if hep : epilogueCode image.text then
            if hro : epilogueRodata image.rodataVaddr image.rodata then
              match hp : verifyProgramWithConfig image.version image.text image.entryPc
                  (AgaveConfig.forElf image) with
              | .ok p => return ⟨image, p, hl, hv, he, hp, hc, hep, hro⟩
              | .error _ => throw "sBPF verification failed"
            else throw "relocated rodata does not match the certified error table"
          else throw "relocated text does not match the certified error epilogue"
        else throw "relocated text does not match the certified Transfer region"
      else throw "unexpected entry PC"
    else throw "unexpected sBPF version"

section EndToEnd
open MainnetBench

/-- What `runFuel` establishes at machine halt for a given specification `Result`. -/
def TransferHalts (b : ByteArray) (r : Result) (f final : VmState) : Prop :=
  final.frames = #[] ∧
  final.mem.stack = f.mem.stack ∧
  final.mem.heap = f.mem.heap ∧
  final.mem.rodata = f.mem.rodata ∧
  match r with
  | .ok out =>
    final.getReg 0 = 0 ∧
    final.mem.input = ⟨base, out, true⟩ ∧
    out.size = b.size ∧
    (∀ j, ¬touched j → out.get! j = b.get! j) ∧
    (Fits b →
      let src := readAccount b (data srcHeader)
      let dst := readAccount b (data dstHeader)
      let src' := readAccount out (data srcHeader)
      let dst' := readAccount out (data dstHeader)
      AcctRule (authorizedBy b) src src' ∧
      AcctRule (authorizedBy b) dst dst' ∧
      src'.amount.toNat + dst'.amount.toNat = src.amount.toNat + dst.amount.toNat)
  | .err e out =>
    final.getReg 0 = e.toCode ∧
    final.getReg 0 ≠ 0 ∧
    e.Valid ∧
    final.mem.input = ⟨base, out, true⟩ ∧
    out.size = b.size ∧
    (∀ j, ¬touched j → out.get! j = b.get! j) ∧
    (out = b ∨
      (e = .incorrectProgramId ∧ amountArg b = 0 ∧
        (readAccount b (data srcHeader)).hasDelegate ∧
        (readAccount b (data srcHeader)).delegate = (readMeta b authHeader).key ∧
        checkAuthority b = none ∧
        amountArg b ≤ (readAccount b (data srcHeader)).delegatedAmount ∧
        out = delegateDebit b))

private theorem input_authHeader_le {b : ByteArray} (h : Input b) : authHeader ≤ b.size := by
  have := h.size
  have := ixData_eq b
  simp only [authHeader, dstHeader, srcHeader, after, data, first, aligned_165] at *
  omega

/-- **All-Paths Universal `Sbpf.runFuel` Theorem (`TransferCertificate.run`):**
For every serialized input `b` satisfying `Input b`, every `SyscallHandler` `sys` (unconstrained on
success paths; meeting `LogsOk` on error paths), every `fuel ≥ 168`, and every `cu` with
`268 ≤ cu.toInt`, `Sbpf.runFuel` halts `.ok` and satisfies `TransferHalts b (processTransfer b)`:
- On `processTransfer b = .ok out`: `r0 = 0`, input memory equals `out`, `AcctRule (authorizedBy b)`
  holds on both `src` and `dst`, total token balance is conserved (under `Fits b`), and all bytes
  outside `touched` are unchanged.
- On `processTransfer b = .err e out`: `r0 = e.toCode ≠ 0`, input memory equals `out`, all bytes
  outside `touched` are unchanged, and `out = b` except on the zero-amount delegate path failing
  the program-owner check after `delegateDebit b`. -/
theorem TransferCertificate.run {elf b : ByteArray} (c : TransferCertificate elf)
    (h : Input b) (sp : UInt64) (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat)
    (stack : StackBelow f) (ro : FrameRodata c.image.rodataVaddr c.image.rodata f)
    (hlog : (∃ e out, processTransfer b = .err e out) → LogsOk c.prog.cfg sys)
    (hfuel : 168 ≤ fuel) (hcu : 268 ≤ cu.toInt) (r2 : UInt64 := 0) :
    ∃ final, runFuel c.prog sys fuel ((entry c.prog.entryPc b sp r2).vm f cu) = .halt .ok final ∧
      TransferHalts b (processTransfer b) f final := by
  have hv := c.verified
  rw [c.version] at hv
  obtain ⟨hd, he, hcfg⟩ := decoded_config _ hv
  rw [he, c.start]
  have hm := transferTree_matches h sp r2
  have hsnd := transferTree_sound hd c.code b sp r2
  have hsteps := transferTree_steps_le b sp r2
  have hauth_le := input_authHeader_le h
  cases ho : transferTree b sp r2 with
  | unchecked =>
    rw [ho] at hm; exact False.elim hm
  | exit n t =>
    rw [ho] at hm hsnd hsteps
    dsimp only [Outcome.steps, Outcome.Sound] at hsteps hsnd
    obtain ⟨hsz, hr0, hres⟩ := hm
    have hrun := hsnd sys f cu (fuel - n) stack (by omega)
    rw [show fuel - n + n = fuel by omega] at hrun
    refine ⟨t.vm f (cu - Int64.ofInt n), hrun, rfl, rfl, rfl, rfl, ?_⟩
    rw [hres]
    dsimp only [TransferHalts]
    obtain ⟨_, _, _, _, _, _, hpath⟩ := processTransfer_ok hres
    have hout_sz : t.data.size = b.size := by
      rcases hpath with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> split <;>
        simp [moveTokens_size, delegateDebit_size]
    have hout_fr : ∀ j, ¬touched j → t.data.get! j = b.get! j := by
      intro j hj
      rcases hpath with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> split <;>
        simp [moveTokens_frame _ _ hj, delegateDebit_frame _ hj]
    refine ⟨hr0, rfl, hout_sz, hout_fr, fun hfit => ?_⟩
    have hrule := processTransfer_rule hauth_le hres hfit
    exact ⟨hrule.1, hrule.2.1, hrule.2.2.1⟩
  | «stop» n1 t =>
    rw [ho] at hm hsnd hsteps
    dsimp only [Outcome.steps, Outcome.Sound] at hsteps hsnd
    obtain ⟨hsz, hpc, hres⟩ := hm
    let e := Error.ofRegs t.regs[6]! t.regs[7]!
    have herr_info := processTransfer_err hres
    have hlog' := hlog ⟨e, t.data, hres⟩
    have hdepth : 1 < c.prog.cfg.maxCallDepth := by
      rw [hcfg]; show 1 < 64; decide
    have hb_cu : Summary.Budget ((entry 225 b sp r2).vm f cu) 268 := hcu
    have hcu1 : 145 ≤ (cu - Int64.ofInt n1).toInt := by
      have := Summary.spent (s := (entry 225 b sp r2).vm f cu) (N := 268) (k := n1) hb_cu (by omega)
      dsimp only [Snap.vm] at this; omega
    obtain ⟨n2, finalRegs, hn2, hfsz, hfr0, hep⟩ :=
      epilogue_returns hd c.epilogue c.rodata hdepth ro hlog' hsz hpc rfl herr_info.1
        (cu - Int64.ofInt n1) hcu1
    have hpath := hsnd sys f cu ((fuel - n1 - n2) + n2) stack (by omega)
    rw [show (fuel - n1 - n2) + n2 + n1 = fuel by omega] at hpath
    rw [hep (fuel - n1 - n2)] at hpath
    refine ⟨_, hpath, rfl, rfl, rfl, rfl, ?_⟩
    rw [hres]
    dsimp only [TransferHalts]
    have hgr0 : ((Snap.mk 3798 finalRegs t.data).vm f (cu - Int64.ofInt n1 - Int64.ofInt (n2 + 100))).getReg 0 =
        e.toCode := hfr0
    exact ⟨hgr0, hgr0 ▸ herr_info.2.1, herr_info.1, rfl, herr_info.2.2.1,
      herr_info.2.2.2.1, herr_info.2.2.2.2⟩

/-- On every successful `processTransfer b = .ok out`, `Sbpf.runFuel` halts `.ok` for **every**
`SyscallHandler` `sys` (with zero assumptions on `sys` or `.rodata`) within `123` steps/CU. -/
theorem TransferCertificate.run_ok {elf b out : ByteArray} (c : TransferCertificate elf)
    (h : Input b) (hok : processTransfer b = .ok out)
    (sp : UInt64) (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat)
    (stack : StackBelow f) (hfuel : 123 ≤ fuel) (hcu : 123 ≤ cu.toInt) (r2 : UInt64 := 0) :
    ∃ final, runFuel c.prog sys fuel ((entry c.prog.entryPc b sp r2).vm f cu) = .halt .ok final ∧
      TransferHalts b (.ok out) f final := by
  have hv := c.verified
  rw [c.version] at hv
  obtain ⟨hd, he, _⟩ := decoded_config _ hv
  rw [he, c.start]
  have hm := transferTree_matches h sp r2
  have hsnd := transferTree_sound hd c.code b sp r2
  have hsteps := transferTree_steps_le b sp r2
  have hauth_le := input_authHeader_le h
  rw [hok] at hm
  cases ho : transferTree b sp r2 with
  | unchecked => rw [ho] at hm; exact False.elim hm
  | «stop» _ _ => rw [ho] at hm; obtain ⟨_, _, hres⟩ := hm; cases hres
  | exit n t =>
    rw [ho] at hm hsnd hsteps
    dsimp only [Outcome.steps, Outcome.Sound] at hsteps hsnd
    obtain ⟨_, hr0, hres⟩ := hm
    injection hres with hout
    subst hout
    have hrun := hsnd sys f cu (fuel - n) stack (by omega)
    rw [show fuel - n + n = fuel by omega] at hrun
    obtain ⟨_, _, _, _, _, _, hpath⟩ := processTransfer_ok hok
    have hout_sz : t.data.size = b.size := by
      rcases hpath with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> split <;>
        simp [moveTokens_size, delegateDebit_size]
    have hout_fr : ∀ j, ¬touched j → t.data.get! j = b.get! j := by
      intro j hj
      rcases hpath with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;> split <;>
        simp [moveTokens_frame _ _ hj, delegateDebit_frame _ hj]
    refine ⟨t.vm f (cu - Int64.ofInt n), hrun, rfl, rfl, rfl, rfl, hr0, rfl, hout_sz, hout_fr,
      fun hfit => ?_⟩
    have hrule := processTransfer_rule hauth_le hok hfit
    exact ⟨hrule.1, hrule.2.1, hrule.2.2.1⟩

/-- **Mainnet Runtime Initializer Theorem (`TransferCertificate.scenario`):**
From the runtime's initial VM state `scenarioVm c.image c.prog b cu r2` with
`solanaBuiltinSyscallHandler (.ofProgram c.prog)`, for every `b` satisfying `Input b`, every
`fuel ≥ 168`, and every `cu` with `268 ≤ cu.toInt`, `Sbpf.runFuel` halts `.ok` and satisfies
`TransferHalts b (processTransfer b)`. -/
theorem TransferCertificate.scenario {elf b : ByteArray} (c : TransferCertificate elf)
    (h : Input b) (cu : Int64) (fuel : Nat) (hfuel : 168 ≤ fuel) (hcu : 268 ≤ cu.toInt)
    (r2 : UInt64 := 0)
    (sc : SvmSyscalls.SyscallCfg := .ofProgram c.prog) (hsc : sc.vm = c.prog.cfg := by rfl) :
    let vm := scenarioVm c.image c.prog b cu r2
    ∃ final, runFuel c.prog (SvmSyscalls.solanaBuiltinSyscallHandler sc) fuel vm = .halt .ok final ∧
      TransferHalts b (processTransfer b) vm final := by
  intro vm
  have hstack : StackBelow vm := by
    simp only [StackBelow, vm, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version]
    split <;> decide
  have hro : FrameRodata c.image.rodataVaddr c.image.rodata vm := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [vm, scenarioVm]; rw [c.version]; rfl
    · dsimp only [vm, scenarioVm]; decide
    · dsimp only [vm, scenarioVm]; decide
  have he : (entry c.prog.entryPc b 0x200001000 r2).vm vm cu = vm := by
    dsimp only [vm, scenarioVm]; rw [c.version]; rfl
  have hlog : LogsOk c.prog.cfg (SvmSyscalls.solanaBuiltinSyscallHandler sc) := by
    rw [← hsc]; exact logsOk_builtin sc
  have hrun := c.run h 0x200001000 (SvmSyscalls.solanaBuiltinSyscallHandler sc) vm cu fuel
    hstack hro (fun _ => hlog) hfuel hcu r2
  rwa [he] at hrun

end EndToEnd

#trjitt_verify_axioms transferTree_steps_le
#trjitt_verify_axioms processTransfer_err
#trjitt_verify_axioms epilogue_returns
#trjitt_verify_axioms certifyTransfer
#trjitt_verify_axioms TransferCertificate.run
#trjitt_verify_axioms TransferCertificate.run_ok
#trjitt_verify_axioms TransferCertificate.scenario

#trjitt_verify_axioms transferTree_matches

end Trjitt.Decompile.Token
