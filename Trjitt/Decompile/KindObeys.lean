-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindHost
import Trjitt.Decompile.KindSlices
import Trjitt.Decompile.KindCall

/-!
# The runtime's system calls keep to what is said of them

`builtin_obeys`: `solanaBuiltinSyscallHandler` reads and writes what `builtinSpec` says, for every configuration without frame gaps whose digests
have at most 32 bytes; `solana_obeys` is that for trjitt's own SHA-256. The proof runs the handler on two states that differ where nothing is read (`Two`), and checks both at once.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-! ## Two states in step -/

/-- `a` came from `o` by writes in `W`, and `b` is as `a`, but for the memory in `S` and registers. -/
structure Two (S W : Nat → Prop) (o a b : VmState) : Prop where
  rel : MemRel S a.mem b.mem
  wrote : Wrote W a.mem o.mem
  cu : a.cu = b.cu
  data : a.returnData = b.returnData
  prog : a.returnProgramId = b.returnProgramId
  sizeA : a.regs.size = 11
  sizeB : b.regs.size = 11
  regs : ∀ i, 0 < i → i < 11 → a.regs[i]! = o.regs[i]!
  pc : a.pc = o.pc
  frames : a.frames = o.frames

/-- Both answers go on in step, with the same `r0`, or both stop. -/
def Step2 (S W : Nat → Prop) (o : VmState) : StepOutcome → StepOutcome → Prop
  | .cont a, .cont b => Two S W o a b ∧ a.regs[0]! = b.regs[0]!
  | .halt c a, .halt _ _ => c ≠ .ok ∧ Wrote W a.mem o.mem
  | _, _ => False

section
variable {S W : Nat → Prop} {o a b : VmState}

theorem Two.stop (h : Two S W o a b) {c d : ExitCode} (hc : c ≠ .ok) : Step2 S W o (.halt c a) (.halt d b) := ⟨hc, h.wrote⟩

theorem Two.units (h : Two S W o a b) (u : Int64) : Two S W o { a with cu := u } { b with cu := u } := { h with cu := rfl }

theorem Two.ret (h : Two S W o a b) (v : UInt64) : Step2 S W o (.cont (a.setReg 0 v)) (.cont (b.setReg 0 v)) := by
  refine ⟨{ h with sizeA := (array_set_bang_size _ _ _).trans h.sizeA, sizeB := (array_set_bang_size _ _ _).trans h.sizeB, regs := fun i h0 hi => ?_ }, ?_⟩
  · exact (getElem_bang_set_bang_ne _ _ _ _ (by show 0 ≠ i; omega)).trans (h.regs i h0 hi)
  · exact (getElem_bang_set_bang_self _ _ _ (by rw [h.sizeA]; decide)).trans (getElem_bang_set_bang_self _ _ _ (by rw [h.sizeB]; decide)).symm

theorem Two.setMem (h : Two S W o a b) {I : Nat → Prop} {m n : GuestMem} (hs : MemRel S m n) (hw : Wrote I m a.mem) (hI : ∀ x, I x → W x) :
    Two S W o { a with mem := m } { b with mem := n } := { h with rel := hs, wrote := hw.trans hI h.wrote }

theorem Two.setReturn (h : Two S W o a b) (d : ByteArray) {p q : ByteArray} (e : p = q) :
    Two S W o { a with returnData := d, returnProgramId := p } { b with returnData := d, returnProgramId := q } := { h with data := rfl, prog := e }

theorem Step2.ite {p : Prop} [Decidable p] {x y u v : StepOutcome} (h : p → Step2 S W o x y) (k : ¬ p → Step2 S W o u v) :
    Step2 S W o (if p then x else u) (if p then y else v) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]; exact h hp
  · rw [ite_eq_right hp, ite_eq_right hp]; exact k hp

theorem Step2.skip {p : Prop} [Decidable p] {x y u v : StepOutcome} (h : ¬ p) (k : Step2 S W o u v) : Step2 S W o (if p then x else u) (if p then y else v) :=
  .ite (fun g => absurd g h) fun _ => k

theorem Step2.take {p : Prop} [Decidable p] {x y u v : StepOutcome} (h : p) (k : Step2 S W o x y) : Step2 S W o (if p then x else u) (if p then y else v) :=
  .ite (fun _ => k) fun g => absurd h g

theorem Two.consume (h : Two S W o a b) (cost : UInt64) :
    (consumeCu a cost = none ∧ consumeCu b cost = none) ∨ ∃ u, consumeCu a cost = some { a with cu := u } ∧ consumeCu b cost = some { b with cu := u } := by
  unfold consumeCu
  rw [← h.cu]
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

/-- Charging: both run out, or both go on. -/
theorem Two.charge (h : Two S W o a b) (cost : UInt64) {f g : VmState → StepOutcome}
    (k : ∀ u, Two S W o { a with cu := u } { b with cu := u } → Step2 S W o (f { a with cu := u }) (g { b with cu := u })) :
    Step2 S W o (match consumeCu a cost with | none => .halt .outOfCompute { a with cu := -1 } | some s => f s)
      (match consumeCu b cost with | none => .halt .outOfCompute { b with cu := -1 } | some s => g s) := by
  rcases h.consume cost with ⟨e1, e2⟩ | ⟨u, e1, e2⟩
  · rw [e1, e2]; exact (h.units _).stop (by decide)
  · rw [e1, e2]; exact k u (h.units u)

theorem Two.store (h : Two S W o a b) {I : Nat → Prop} {x y : Option GuestMem} (hw : BothWrite S I a.mem x y) {f g : GuestMem → StepOutcome}
    (k : ∀ m n, MemRel S m n → Wrote I m a.mem → Step2 S W o (f m) (g n)) :
    Step2 S W o (match (generalizing := false) x with | none => .halt .accessViolation a | some m => f m)
      (match (generalizing := false) y with | none => .halt .accessViolation b | some m => g m) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨m, n, rfl, rfl, hs, hw⟩
  · exact h.stop (by decide)
  · exact k m n hs hw

/-- A write with which a call ends. -/
theorem Two.finish (h : Two S W o a b) {I : Nat → Prop} {x y : Option GuestMem} (hw : BothWrite S I a.mem x y) (hI : ∀ x, I x → W x) (v : UInt64) :
    Step2 S W o (match (generalizing := false) x with | none => .halt .accessViolation a | some m => .cont ({ a with mem := m }.setReg 0 v))
      (match (generalizing := false) y with | none => .halt .accessViolation b | some m => .cont ({ b with mem := m }.setReg 0 v)) :=
  h.store hw fun _ _ hs hw => (h.setMem hs hw hI).ret v

/-- Resolves the slice of `l` bytes at `v` in both: both fault, or both go on. `h` is the start, `k` the state at the call. -/
local syntax "slice " ident ident ident term:max term:max " with " ident ident ident ident ident : tactic
local macro_rules
  | `(tactic| slice $hg $h $k $v $l with $d $e $i $hd $hs) => `(tactic|
      (rcases resolve_two $hg (Two.rel $h) $v $l with ⟨e1, e2⟩ | ⟨$d, $e, $i, $hd, e2, $hs⟩
       · (simp only [e1, e2]; exact Two.stop $k (by decide))
       simp only [$hd:ident, e2]))

theorem Two.sysvarWrite (h : Two S W o a b) {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false) (v : UInt64) (d : ByteArray) (r0 : UInt64)
    (hW : ∀ x, Within v d.size x → W x) : Step2 S W o (sysvarWrite c a v d r0) (sysvarWrite c b v d r0) :=
  h.finish (write_two hg h.rel v d) hW r0

theorem none_within {v : UInt64} {x : Nat} (h : Within v ByteArray.empty.size x) : W x := by
  have : ByteArray.empty.size = 0 := rfl
  unfold Within at h; omega

/-! ## The calls -/

variable {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false) (hA : (∀ x, ¬ S x) ∨ Apart a.mem ∧ Fits a.mem)
  (h : Two S W o a b)

/-- The argument registers that the call `x` looks at are the same. -/
def ArgsAre (x : UInt32) (a b : VmState) : Prop := ∀ r : Reg, 1 ≤ r.toNat → r.toNat ≤ builtinArgs x → b.getReg r = a.getReg r

/-- What a call of a table with `r2` entries at `r1` reads avoids `S`. -/
def TableOut (S : Nat → Prop) (a : VmState) : Prop :=
  (∀ x, (a.getReg 1).toNat ≤ x ∧ x < (a.getReg 1).toNat + 16 * (a.getReg 2).toNat → ¬ S x) ∧
  ∀ x, (∃ i p n, i < (a.getReg 2).toNat ∧ a.mem.load .b8 (a.getReg 1 + (16 * i).toUInt64) = some p ∧ a.mem.load .b8 (a.getReg 1 + (16 * i + 8).toUInt64) = some n ∧
    p.toNat ≤ x ∧ x < p.toNat + n.toNat) → ¬ S x

theorem small {n k : UInt64} (h : ¬ n > k) (hk : k.toNat * 16 < 2 ^ 64) : n.toNat * 16 < 2 ^ 64 := by
  have : ¬ k.toNat < n.toNat := fun e => h (UInt64.lt_iff_toNat_lt.mpr e)
  omega

include h in
theorem Two.typedSysvar (hr1 : b.getReg 1 = a.getReg 1) (hg : c.vm.enableStackFrameGaps = false) (id : ByteArray) (size n : Nat) (cost : UInt64) (hn : size ≤ n)
    (hW : ∀ x, Within (a.getReg 1) n x → W x) : Step2 S W o (typedSysvar c id size n cost a) (typedSysvar c id size n cost b) := by
  unfold SvmSyscalls.typedSysvar
  rw [hr1]
  refine h.charge cost fun u h' => ?_
  simp only [aligned_same h.rel.lay]
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  rename_i d _
  split
  · exact h'.stop (by decide)
  · rename_i hd
    refine h'.sysvarWrite hg _ _ _ fun x hx => hW x ?_
    have hd : d.size = size := by simpa using hd
    have : (d ++ zeroBytes (n - size)).size = n := by
      rw [ByteArray.size_append, hd]
      have : (zeroBytes (n - size)).size = n - size := Array.size_replicate
      omega
    rwa [this] at hx

include hg h in
theorem Two.getSysvar (hr : ArgsAre SYS_SOL_GET_SYSVAR a b) (hS : ∀ x, Within (a.getReg 1) 32 x → ¬ S x) (hW : ∀ x, Within (a.getReg 2) (a.getReg 4).toNat x → W x) :
    Step2 S W o (getSysvar c a) (getSysvar c b) := by
  unfold SvmSyscalls.getSysvar
  simp only [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide), hr 4 (by decide) (by decide)]
  refine h.charge _ fun u h' => ?_
  simp only [← canWrite_same h.rel.lay, ← read_two hg h.rel (a.getReg 1) 32 hS]
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  rename_i hov
  split
  · exact h'.sysvarWrite hg _ _ _ fun _ => none_within
  split
  · exact h'.sysvarWrite hg _ _ _ fun _ => none_within
  · refine h'.sysvarWrite hg _ _ _ fun x hx => hW x ?_
    have h1 : ¬ (a.getReg 3 + a.getReg 4).toNat < (a.getReg 3).toNat := fun e => hov (UInt64.lt_iff_toNat_lt.mpr e)
    have h2 : (a.getReg 3 + a.getReg 4).toNat ≤ (a.getReg 3).toNat + (a.getReg 4).toNat := by rw [UInt64.toNat_add]; exact Nat.mod_le _ _
    unfold Within at hx ⊢
    rw [ByteArray.size_extract] at hx
    omega

include hg hA h in
theorem Two.pdaInputs (h1 : b.getReg 1 = a.getReg 1) (h2 : b.getReg 2 = a.getReg 2) (h3 : b.getReg 3 = a.getReg 3) {k : UInt64} (hk : k.toNat * 16 < 2 ^ 64) (hT : TableOut S a)
    (hS : ∀ x, Within (a.getReg 3) 32 x → ¬ S x) : pdaInputs c b k = pdaInputs c a k := by
  unfold SvmSyscalls.pdaInputs pdaRead
  simp only [h1, h2, h3, ← aligned_same h.rel.lay, ← read_two hg h.rel (a.getReg 3) 32 hS]
  split
  · rfl
  split
  · rfl
  rename_i hn
  rcases resolve_two hg h.rel (a.getReg 1) (a.getReg 2 * 16) with ⟨e1, e2⟩ | ⟨d, e, i, e1, e2, hs⟩
  · rw [e1, e2]
  · have ht := table_two hg hA (small hn hk) e1 hs hT.1 hT.2
    simp only [e1, e2, seeds_two hg h.rel ht _ 0 _ (Nat.le_of_eq (Nat.zero_add _))]

include hg hA h in
theorem Two.create (hr : ArgsAre SYS_SOL_CREATE_PROGRAM_ADDRESS a b)
    (hT : TableOut S a) (hS : ∀ x, Within (a.getReg 3) 32 x → ¬ S x) (hW : ∀ m x, Within (a.getReg 4) (c.crypto.sha256 m).size x → W x) :
    Step2 S W o (handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS a) (handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS b) := by
  unfold handlePdaSyscall
  rw [h.pdaInputs hg hA (hr 1 (by decide) (by decide)) (hr 2 (by decide) (by decide)) (hr 3 (by decide) (by decide)) (by decide) hT hS, hr 4 (by decide) (by decide)]
  refine .take (by decide) ?_
  split
  · exact h.stop (by decide)
  · refine h.charge _ fun u h' => ?_
    dsimp only
    split
    · exact h'.sysvarWrite hg _ _ _ fun _ => none_within
    · exact h'.sysvarWrite hg _ _ _ (hW _)

theorem found_digest {cr : Crypto} {s p : ByteArray} : ∀ (n i k : Nat) (d : ByteArray), pdaFind cr s p i n = some (k, d) → ∃ m, d = cr.sha256 m
  | 0, _, _, _, h => by cases h
  | n + 1, i, k, d, h => by
    unfold pdaFind at h
    dsimp only at h
    split at h
    · exact found_digest n _ _ _ h
    · cases h; exact ⟨_, rfl⟩

include hg hA h in
theorem Two.tryFind (hr : ArgsAre SYS_SOL_TRY_FIND_PROGRAM_ADDRESS a b)
    (hT : TableOut S a) (hS : ∀ x, Within (a.getReg 3) 32 x → ¬ S x) (hW : ∀ m x, Within (a.getReg 4) (c.crypto.sha256 m).size x → W x)
    (hB : ∀ x, Within (a.getReg 5) 1 x → W x) :
    Step2 S W o (handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS a) (handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS b) := by
  unfold handlePdaSyscall
  rw [h.pdaInputs hg hA (hr 1 (by decide) (by decide)) (hr 2 (by decide) (by decide)) (hr 3 (by decide) (by decide)) (k := 15) (by decide) hT hS, hr 4 (by decide) (by decide), hr 5 (by decide) (by decide)]
  refine .skip (by decide) <| .take (by decide) ?_
  split
  · exact h.stop (by decide)
  split
  · exact h.charge _ fun u h' => h'.sysvarWrite hg _ _ _ fun _ => none_within
  · rename_i k d hf
    obtain ⟨m, rfl⟩ := found_digest _ _ _ _ hf
    refine h.charge _ fun u h' => ?_
    simp only [← outsApart_same h.rel.lay]
    split
    · exact h'.stop (by decide)
    · exact h'.store (write_two hg h'.rel _ _) fun m n hs hw => (h'.setMem hs hw (hW _)).sysvarWrite hg _ _ _ hB

include hg hA h in
theorem Two.logData (hr : ArgsAre SYS_SOL_LOG_DATA a b) (hT : TableOut S a) : Step2 S W o (handleMainnetSyscall c SYS_SOL_LOG_DATA a) (handleMainnetSyscall c SYS_SOL_LOG_DATA b) := by
  unfold handleMainnetSyscall
  dsimp only
  rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide)]
  refine .skip (by decide) <| .take (by decide) <| h.charge _ fun u h' => Step2.ite (fun _ => h'.stop (by decide)) fun hn => ?_
  slice hg h h' (a.getReg 1) (a.getReg 2 * 16) with d e i hd hs
  have ht := table_two hg hA (small hn (by decide)) hd hs hT.1 hT.2
  simp only [← aligned_same h.rel.lay, sum_two ht _ 0 _ (Nat.le_of_eq (Nat.zero_add _))]
  split
  · exact h'.stop (by decide)
  split
  · exact (h'.units _).stop (by decide)
  split
  · exact (h'.units _).stop (by decide)
  refine h'.charge _ fun u h2 => ?_
  simp only [logs_two hg h.rel ht _ 0 (Nat.le_of_eq (Nat.zero_add _))]
  split
  · exact h2.stop (by decide)
  · exact h2.ret 0

/-- Hashing slices: both fail, or both reach the same hash state. -/
theorem Two.feed (hg : c.vm.enableStackFrameGaps = false) {d e : ByteArray} {i n : Nat} (ht : Table S d e i n) : ∀ k j {a b : VmState}, Two S W o a b → j + k ≤ n → ∀ sha,
    (∃ x y u, sha256FeedSlices c.vm d i k j a sha = .error (x, { a with cu := u }) ∧ sha256FeedSlices c.vm e i k j b sha = .error (y, { b with cu := u }) ∧ x ≠ .ok) ∨
    ∃ u s, sha256FeedSlices c.vm d i k j a sha = .ok ({ a with cu := u }, s) ∧ sha256FeedSlices c.vm e i k j b sha = .ok ({ b with cu := u }, s)
  | 0, _, a, b, h, _, sha => .inr ⟨a.cu, sha, rfl, by rw [h.cu]; rfl⟩
  | k + 1, j, a, b, h, hj, sha => by
    simp only [sha256FeedSlices, ht.ptr j (by omega), ht.len j (by omega)]
    rcases h.consume (if readU64LE e (i + j * 16 + 8) / 2 ≥ 10 then readU64LE e (i + j * 16 + 8) / 2 else 10) with ⟨e1, e2⟩ | ⟨u, e1, e2⟩
    · simp only [e1, e2]
      exact .inl ⟨_, .outOfCompute, -1, rfl, rfl, by decide⟩
    · simp only [e1, e2]
      split
      · exact Two.feed hg ht k (j + 1) (h.units u) (by omega) sha
      · rcases resolve_two hg h.rel (readU64LE e (i + j * 16)) (readU64LE e (i + j * 16 + 8)) with ⟨g1, g2⟩ | ⟨x, y, z, g1, g2, hs⟩
        · simp only [g1, g2]
          exact .inl ⟨_, .accessViolation, u, rfl, rfl, by decide⟩
        · simp only [g1, g2, update_two (hs.same (ht.out j (by omega)))]
          exact Two.feed hg ht k (j + 1) (h.units u) (by omega) _

include hg hA h in
theorem Two.sha (hr : ArgsAre SYS_SOL_SHA256 a b) (hT : TableOut S a) (hW : ∀ x, Within (a.getReg 3) 32 x → W x) :
    Step2 S W o (handleMainnetSyscall c SYS_SOL_SHA256 a) (handleMainnetSyscall c SYS_SOL_SHA256 b) := by
  unfold handleMainnetSyscall
  dsimp only
  rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide)]
  refine .skip (by decide) <| .skip (by decide) <| .skip (by decide) <| .skip (by decide) <| .skip (by decide) <| .take (by decide) ?_
  refine Step2.ite (fun _ => h.stop (by decide)) fun hn => h.charge _ fun u h' => ?_
  simp only [← canWrite_same h.rel.lay]
  refine Step2.ite (fun _ => h'.stop (by decide)) fun _ => ?_
  slice hg h h' (a.getReg 1) (a.getReg 2 * 16) with d e i hd hs
  have ht := table_two hg hA (small hn (by decide)) hd hs hT.1 hT.2
  simp only [← aligned_same h.rel.lay]
  refine Step2.ite (fun _ => h'.stop (by decide)) fun _ => ?_
  rcases Two.feed hg ht (a.getReg 2).toNat 0 h' (by omega) sha256Init with ⟨x, y, v, e1, e2, hx⟩ | ⟨v, s, e1, e2⟩
  · simp only [e1, e2]; exact (h.units v).stop hx
  · simp only [e1, e2]
    have hz := digest_size s
    generalize sha256Final s = d at hz ⊢
    exact (h.units v).finish (write_two hg h.rel (a.getReg 3) d) (fun x hx => hW x (by rwa [hz] at hx)) 0

include hg h in
theorem Two.getReturn (hr : ArgsAre SYS_SOL_GET_RETURN_DATA a b) (hW : ∀ x, Within (a.getReg 1) (a.getReg 2).toNat x ∨ Within (a.getReg 3) 32 x → W x) :
    Step2 S W o (handleMainnetSyscall c SYS_SOL_GET_RETURN_DATA a) (handleMainnetSyscall c SYS_SOL_GET_RETURN_DATA b) := by
  unfold handleMainnetSyscall
  dsimp only
  rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide)]
  refine .skip (by decide) <| .skip (by decide) <| .skip (by decide) <| .skip (by decide) <| .take (by decide) ?_
  refine h.charge _ fun u h' => ?_
  dsimp only
  rw [show b.returnData.size = a.returnData.size by rw [h.data]]
  generalize hl : (if a.returnData.size.toUInt64 < a.getReg 2 then a.returnData.size.toUInt64 else a.getReg 2) = len
  have h1 : a.returnData.size.toUInt64.toNat ≤ a.returnData.size := Nat.mod_le _ _
  have h2 : len.toNat ≤ a.returnData.size ∧ len.toNat ≤ (a.getReg 2).toNat := by
    subst hl
    split
    · rename_i hc; rw [UInt64.lt_iff_toNat_lt] at hc; omega
    · rename_i hc; rw [UInt64.lt_iff_toNat_lt] at hc; omega
  refine Step2.ite (fun _ => h'.ret _) fun _ => h'.charge _ fun u h2' => ?_
  have hb : BothWrite S (Within (a.getReg 1) len.toNat) a.mem (blitGuestSliceFrom c.vm a.mem (a.getReg 1) a.returnData 0 len)
      (blitGuestSliceFrom c.vm b.mem (a.getReg 1) b.returnData 0 len) := by
    rw [← h.data]; exact blit_two hg h.rel (a.getReg 1) len (by omega) (by omega) fun _ _ => rfl
  refine h2'.store hb fun m n hs hw => ?_
  have h3 := h2'.setMem hs hw fun x hx => hW x (.inl ⟨hx.1, by have := hx.2; omega⟩)
  have hp := write_two hg hs (a.getReg 3) (if a.returnProgramId.size == 32 then a.returnProgramId else zeroPubkey32)
  conv at hp => arg 5; rw [h.prog]
  rcases hp with ⟨e1, e2⟩ | ⟨m', n', e1, e2, hs', hw'⟩
  · simp only [e1, e2]; exact h2'.stop (by decide)
  · simp only [e1, e2]
    refine (h3.setMem hs' hw' fun x hx => hW x (.inr ?_)).ret _
    split at hx
    · rename_i hz
      rwa [show a.returnProgramId.size = 32 by simpa using hz] at hx
    · exact hx

include hg hA h in
theorem Two.mainnet (hash : UInt32) (hr : ArgsAre hash a b) (hS : ∀ x, S x → ¬ InParts a.regs a.mem (builtinReads hash) x)
    (hW : ∀ x, InParts a.regs a.mem (builtinWrites hash) x → W x)
    (hD : hash = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ hash = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → ∀ m x, Within (a.getReg 4) (c.crypto.sha256 m).size x → W x) :
    Step2 S W o (handleMainnetSyscall c hash a) (handleMainnetSyscall c hash b) := by
  by_cases e : hash = SYS_SOL_LOG_DATA
  · subst e
    exact h.logData hg hA hr ⟨fun x hx hs => hS x hs ⟨.table 1 2, by decide, hx⟩, fun x hx hs => hS x hs ⟨.slices 1 2, by decide, hx⟩⟩
  by_cases e : hash = SYS_SOL_SHA256
  · subst e
    exact h.sha hg hA hr ⟨fun x hx hs => hS x hs ⟨.table 1 2, by decide, hx⟩, fun x hx hs => hS x hs ⟨.slices 1 2, by decide, hx⟩⟩
      fun x hx => hW x ⟨.fixed 3 32, by decide, hx⟩
  by_cases e : hash = SYS_SOL_GET_RETURN_DATA
  · subst e
    exact h.getReturn hg hr fun x hx => hx.elim (fun hx => hW x ⟨.upTo 1 2, by decide, hx⟩) fun hx => hW x ⟨.fixed 3 32, by decide, hx⟩
  unfold handleMainnetSyscall
  dsimp only
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_LOG_PUBKEY := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide)]
    refine h.charge _ fun u h' => ?_
    slice hg h h' (a.getReg 1) 32 with d e i hd hs
    exact h'.ret 0
  refine Step2.ite (fun g => absurd (by simpa using g) ‹¬ hash = SYS_SOL_LOG_DATA›) fun _ => ?_
  refine Step2.ite (fun _ => h.charge _ fun u h' => h'.ret _) fun _ => ?_
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_SET_RETURN_DATA := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide)]
    refine h.charge _ fun u h' => Step2.ite (fun _ => h'.stop (by decide)) fun _ => ?_
    simp only [← read_two hg h.rel (a.getReg 1) (a.getReg 2) fun x hx hs => hS x hs ⟨.upTo 1 2, by decide, hx⟩]
    cases readGuestSlice c.vm a.mem (a.getReg 1) (a.getReg 2) with
    | none => exact h'.stop (d := .accessViolation) (by decide)
    | some d => exact (h'.setReturn d (by rw [h.prog])).ret 0
  refine Step2.ite (fun g => absurd (by simpa using g) ‹¬ hash = SYS_SOL_GET_RETURN_DATA›) fun _ => ?_
  refine Step2.ite (fun g => absurd (by simpa using g) ‹¬ hash = SYS_SOL_SHA256›) fun _ => ?_
  unfold handleSysvarSyscall
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_GET_RENT_SYSVAR := by simpa using g
    subst g
    exact h.typedSysvar (hr 1 (by decide) (by decide)) hg _ _ _ _ (by decide) fun x hx => hW x ⟨.fixed 1 24, by decide, hx⟩
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_GET_CLOCK_SYSVAR := by simpa using g
    subst g
    exact h.typedSysvar (hr 1 (by decide) (by decide)) hg _ _ _ _ (by decide) fun x hx => hW x ⟨.fixed 1 40, by decide, hx⟩
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_GET_SYSVAR := by simpa using g
    subst g
    exact h.getSysvar hg hr (fun x hx hs => hS x hs ⟨.fixed 1 32, by decide, hx⟩) fun x hx => hW x ⟨.upTo 2 4, by decide, hx⟩
  by_cases e : hash = SYS_SOL_CREATE_PROGRAM_ADDRESS
  · subst e
    exact h.create hg hA hr ⟨fun x hx hs => hS x hs ⟨.table 1 2, by decide, hx⟩, fun x hx hs => hS x hs ⟨.slices 1 2, by decide, hx⟩⟩
      (fun x hx hs => hS x hs ⟨.fixed 3 32, by decide, hx⟩) (hD (.inl rfl))
  by_cases e : hash = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS
  · subst e
    exact h.tryFind hg hA hr ⟨fun x hx hs => hS x hs ⟨.table 1 2, by decide, hx⟩, fun x hx hs => hS x hs ⟨.slices 1 2, by decide, hx⟩⟩
      (fun x hx hs => hS x hs ⟨.fixed 3 32, by decide, hx⟩) (hD (.inr rfl)) fun x hx => hW x ⟨.fixed 5 1, by decide, hx⟩
  · unfold handlePdaSyscall
    simp only [beq_iff_eq, *, ite_false]
    exact h.stop (by decide)

include hg hA h in
/-- **Every built-in system call keeps two such states in step.** -/
theorem Two.builtin (hash : UInt32) (hr : ArgsAre hash a b) (hS : ∀ x, S x → ¬ InParts a.regs a.mem (builtinReads hash) x)
    (hW : ∀ x, InParts a.regs a.mem (builtinWrites hash) x → W x)
    (hD : hash = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ hash = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS → ∀ m x, Within (a.getReg 4) (c.crypto.sha256 m).size x → W x) :
    Step2 S W o (solanaBuiltinSyscallHandler c hash a) (solanaBuiltinSyscallHandler c hash b) := by
  unfold solanaBuiltinSyscallHandler
  dsimp only
  refine Step2.ite (fun _ => h.stop (by decide)) fun _ => ?_
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_PANIC := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide)]
    refine h.charge _ fun u h' => ?_
    slice hg h h' (a.getReg 1) (a.getReg 2) with d e i hd hs
    exact h'.stop (by decide)
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_LOG := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide)]
    refine h.charge _ fun u h' => ?_
    slice hg h h' (a.getReg 1) (a.getReg 2) with d e i hd hs
    rw [Sym.utf8_congr (hs.same fun x hx hs => hS x hs ⟨.upTo 1 2, by decide, hx⟩)]
    exact Step2.ite (fun _ => h'.stop (by decide)) fun _ => h'.ret 0
  refine Step2.ite (fun _ => h.charge _ fun u h' => h'.ret 0) fun _ => ?_
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_MEMCPY := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide)]
    refine h.charge _ fun u h' => Step2.ite (fun _ => h'.stop (by decide)) fun _ => ?_
    slice hg h h' (a.getReg 2) (a.getReg 3) with d e i hd hs
    exact h'.finish (blit_two hg h.rel _ _ hs.fitB hs.fitC (hs.same fun x hx hs => hS x hs ⟨.upTo 2 3, by decide, hx⟩))
      (fun x hx => hW x ⟨.upTo 1 3, by decide, hx⟩) 0
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_MEMMOVE := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide)]
    refine h.charge _ fun u h' => ?_
    slice hg h h' (a.getReg 2) (a.getReg 3) with d e i hd hs
    exact h'.finish (blit_two hg h.rel _ _ hs.fitB hs.fitC (hs.same fun x hx hs => hS x hs ⟨.upTo 2 3, by decide, hx⟩))
      (fun x hx => hW x ⟨.upTo 1 3, by decide, hx⟩) 0
  refine Step2.ite (fun g => ?_) fun _ => ?_
  · have g : hash = SYS_SOL_MEMSET := by simpa using g
    subst g
    rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide)]
    exact h.charge _ fun u h' => h'.finish (fill_two hg h.rel _ _ _) (fun x hx => hW x ⟨.upTo 1 3, by decide, hx⟩) 0
  refine Step2.ite (fun g => ?_) fun _ => h.mainnet hg hA hash hr hS hW hD
  have g : hash = SYS_SOL_MEMCMP := by simpa using g
  subst g
  rw [hr 1 (by decide) (by decide), hr 2 (by decide) (by decide), hr 3 (by decide) (by decide), hr 4 (by decide) (by decide)]
  refine h.charge _ fun u h' => ?_
  slice hg h h' (a.getReg 1) (a.getReg 3) with d e i hd hs
  slice hg h h' (a.getReg 2) (a.getReg 3) with d' e' i' hd' hs'
  have hc : compareBytesDiffAt d i d' i' (a.getReg 3).toNat = compareBytesDiffAt e i e' i' (a.getReg 3).toNat :=
    compare_go_two _ _ _ (hs.same fun x hx hs => hS x hs ⟨.upTo 1 3, by decide, hx⟩) (hs'.same fun x hx hs => hS x hs ⟨.upTo 2 3, by decide, hx⟩)
  rw [hc, ← aligned_same h.rel.lay]
  refine h'.store (write_two hg h.rel _ _) fun m n hs hw => ?_
  exact Step2.ite (fun _ => h'.stop (by decide)) fun _ => (h'.setMem hs hw fun x hx => hW x ⟨.fixed 4 4, by decide, hx⟩).ret 0

end

/-! ## Calls that move or compare bytes -/

section
variable {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false)

theorem toUInt64_pos {c : Int64} (h : 0 ≤ c.toInt) : (c.toUInt64.toNat : Int) = c.toInt := by
  have h1 : c.toUInt64.toNat = c.toBitVec.toNat := rfl
  have h2 : c.toInt = c.toBitVec.toInt := rfl
  have h3 := c.toBitVec.isLt
  have h4 := BitVec.toInt_eq_toNat_cond c.toBitVec
  rw [h1, h2]
  rw [h2] at h
  split at h4 <;> omega

theorem cost_ten {n : UInt64} (h : n.toNat ≤ 2048) : memOpCuCost n = 10 := by
  have e : (n / 250).toNat = n.toNat / 250 := UInt64.toNat_div n 250
  have hlt : ¬ n / 250 ≥ 10 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, e]
    have : (10 : UInt64).toNat = 10 := rfl
    omega
  unfold memOpCuCost
  exact ite_eq_right hlt

theorem consume_ten {p : VmState} (h : 10 ≤ p.cu.toInt) : consumeCu p 10 = some { p with cu := p.cu - 10 } := by
  have h1 := toUInt64_pos (c := p.cu) (by omega)
  have a : ¬ p.cu < 0 := by rw [Int64.lt_iff_toInt_lt]; have : (0 : Int64).toInt = 0 := rfl; omega
  have b : ¬ (10 : UInt64) > p.cu.toUInt64 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; have : (10 : UInt64).toNat = 10 := rfl; omega
  unfold consumeCu
  rw [ite_eq_right (by simp [a, b])]
  rfl

include hg in
theorem locate_of_place {m : GuestMem} {v l : UInt64} {ix : RIx} {o : Nat} (h : place m v l = some (ix, o)) (hr : ix ≠ .flat .rodata) : ∃ d, dix d = ix ∧ locateWrite c.vm m v l = some (d, o) := by
  unfold locateWrite
  unfold place at h
  rw [sliceOffset_flat hg]
  cases h1 : m.stack.offsetOf v l with
  | some o => rw [h1] at h; cases h; exact ⟨.stack, rfl, rfl⟩
  | none => rw [h1] at h; cases h2 : m.input.offsetOf v l with
    | some o => rw [h2] at h; cases h; exact ⟨.input, rfl, rfl⟩
    | none => rw [h2] at h; cases h3 : m.heap.offsetOf v l with
      | some o => rw [h3] at h; cases h; exact ⟨.heap, rfl, rfl⟩
      | none => rw [h3] at h; cases h4 : m.rodata.offsetOf v l with
        | some o => rw [h4] at h; cases h; exact absurd rfl hr
        | none => rw [h4] at h; cases h5 : findExtRegionIdx m.extRegions v l with
          | none => rw [h5] at h; cases h
          | some q => rw [h5] at h; cases h; exact ⟨.ext q.1, rfl, rfl⟩

theorem not_zero {n : UInt64} (h : 0 < n.toNat) : ¬ (n == 0) = true := by
  intro e; have : n = 0 := by simpa using e
  subst this; simp at h

include hg in
theorem blit_put {m g : GuestMem} {v l : UInt64} {ix : RIx} {o so : Nat} {b : ByteArray} (hl : 0 < l.toNat) (hp : place m v l = some (ix, o)) (hr : ix ≠ .flat .rodata)
    (hw : (regionAt m ix).writable = true) (hb : so + l.toNat ≤ b.size) (h : Put m ix o l.toNat (fun i => b.get! (so + i)) g) : blitGuestSliceFrom c.vm m v b so l = some g := by
  obtain ⟨d, rfl, hd⟩ := locate_of_place hg hp hr
  obtain ⟨-, p2, -⟩ := place_spec hp
  unfold blitGuestSliceFrom
  rw [ite_eq_right (not_zero hl), hd]
  simp only [region_dix, setSlice_dix, hw, ↓reduceIte]
  congr 1
  refine Put.one ⟨_, rfl, blitBytesSlice_size .., fun j _ => ?_⟩ h fun _ _ => rfl
  rw [blit_get _ _ _ _ _ _ hb p2]

include hg in
theorem fill_put {m g : GuestMem} {v l : UInt64} {x : UInt8} {ix : RIx} {o : Nat} (hl : 0 < l.toNat) (hp : place m v l = some (ix, o)) (hr : ix ≠ .flat .rodata)
    (hw : (regionAt m ix).writable = true) (h : Put m ix o l.toNat (fun _ => x) g) : fillGuestSlice c.vm m v l x = some g := by
  obtain ⟨d, rfl, hd⟩ := locate_of_place hg hp hr
  obtain ⟨-, p2, -⟩ := place_spec hp
  unfold fillGuestSlice
  rw [ite_eq_right (not_zero hl), hd]
  simp only [region_dix, setSlice_dix, hw, ↓reduceIte]
  congr 1
  refine Put.one ⟨_, rfl, fillBytes_size .., fun j _ => ?_⟩ h fun _ _ => rfl
  exact (fill_go_get o x l.toNat _ p2 j : (fillBytesSpec.go o x l.toNat _).get! j = if o ≤ j ∧ j < o + l.toNat then (fun _ : Nat => x) (j - o) else _)

theorem compare_same {b b' : ByteArray} : ∀ (n o o' : Nat), (∀ i, i < n → b.get! (o + i) = b'.get! (o' + i)) → compareBytesDiffAt.go b b' o o' n = 0
  | 0, _, _, _ => rfl
  | n + 1, o, o', h => by
    unfold compareBytesDiffAt.go
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    dsimp only
    rw [h0, ite_eq_right (by simp)]
    exact compare_same n (o + 1) (o' + 1) fun i hi => by have := h (i + 1) (by omega); rwa [show o + (i + 1) = o + 1 + i by omega, show o' + (i + 1) = o' + 1 + i by omega] at this

include hg in
/-- **The runtime's handler does what a direct call does.** -/
theorem builtin_direct {h : UInt32} {f : MemFn} (hf : builtinDirect h = some f) {p : VmState} {m : GuestMem} (h0 : 0 < p.regs[3]!.toNat) (h1 : p.regs[3]!.toNat ≤ 2048) (hcu : 10 ≤ p.cu.toInt)
    (hm : Moved f p m) : solanaBuiltinSyscallHandler c h p = .cont { p.setReg 0 0 with mem := m, cu := p.cu - 10 } := by
  have hcost : memOpCuCost (p.getReg 3) = 10 := cost_ten h1
  have read : ∀ {v : UInt64} {ix : RIx} {o : Nat}, place p.mem v p.regs[3]! = some (ix, o) → resolveReadSlice c.vm p.mem v p.regs[3]! = some ((regionAt p.mem ix).data, o) := fun hp => by
    rw [resolve_place hg _ _ _ (not_zero h0), hp]; rfl
  have copy : ∀ g, g = MemFn.copy ∨ g = .move → Moved g p m → (g = .copy → ¬ (p.regs[3]! > 0 && absDiffU64 p.regs[1]! p.regs[2]! < p.regs[3]!) = true) ∧
      ∃ b o, resolveReadSlice c.vm p.mem p.regs[2]! p.regs[3]! = some (b, o) ∧ blitGuestSliceFrom c.vm p.mem p.regs[1]! b o p.regs[3]! = some m := by
    intro g hgc hm
    have key : ∃ ix o jx o', place p.mem p.regs[1]! p.regs[3]! = some (ix, o) ∧ ix ≠ .flat .rodata ∧ (regionAt p.mem ix).writable = true ∧ place p.mem p.regs[2]! p.regs[3]! = some (jx, o') ∧
          (g = .copy → p.regs[1]!.toNat + p.regs[3]!.toNat ≤ p.regs[2]!.toNat ∨ p.regs[2]!.toNat + p.regs[3]!.toNat ≤ p.regs[1]!.toNat) ∧
          Put p.mem ix o p.regs[3]!.toNat (fun i => (regionAt p.mem jx).data.get! (o' + i)) m := by
      rcases hgc with rfl | rfl <;> exact hm
    obtain ⟨ix, o, jx, o', p1, p2, p3, p4, p5, p6⟩ := key
    refine ⟨fun e hc => ?_, _, _, read p4, blit_put hg h0 p1 p2 p3 (place_spec p4).2.1 p6⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    have hc := UInt64.lt_iff_toNat_lt.mp hc.2
    have p5 := p5 e
    unfold absDiffU64 at hc
    split at hc
    · rename_i hle; rw [UInt64.toNat_sub_of_le _ _ hle] at hc; have := UInt64.le_iff_toNat_le.mp hle; omega
    · rename_i hle
      have hle : p.regs[1]! ≤ p.regs[2]! := by rw [UInt64.le_iff_toNat_le]; rw [ge_iff_le, UInt64.le_iff_toNat_le] at hle; omega
      rw [UInt64.toNat_sub_of_le _ _ hle] at hc; have := UInt64.le_iff_toNat_le.mp hle; omega
  unfold builtinDirect at hf
  unfold solanaBuiltinSyscallHandler
  dsimp only
  split at hf
  · rename_i e; have e : h = SYS_SOL_MEMCPY := by simpa using e
    subst e; cases hf
    obtain ⟨g1, b, o, g2, g3⟩ := copy _ (.inl rfl) hm
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hcost, consume_ten hcu]
    dsimp only
    erw [ite_eq_right (g1 rfl)]
    erw [g2]; dsimp only; erw [g3]; rfl
  split at hf
  · rename_i e; have e : h = SYS_SOL_MEMMOVE := by simpa using e
    subst e; cases hf
    obtain ⟨-, b, o, g2, g3⟩ := copy _ (.inr rfl) hm
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hcost, consume_ten hcu]
    dsimp only
    erw [g2]; dsimp only; erw [g3]; rfl
  split at hf
  · rename_i e; have e : h = SYS_SOL_MEMSET := by simpa using e
    subst e; cases hf
    obtain ⟨ix, o, p1, p2, p3, p4⟩ := hm
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hcost, consume_ten hcu]
    dsimp only
    erw [fill_put hg h0 p1 p2 p3 p4]; rfl
  split at hf
  · rename_i e; have e : h = SYS_SOL_MEMCMP := by simpa using e
    subst e; cases hf
    obtain ⟨ix, o, jx, o', p1, p2, p3, p4, ⟨r, o4, hr, p5, p6⟩, p7⟩ := hm
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      hcost, consume_ten hcu]
    dsimp only
    erw [read p1]; dsimp only; erw [read p2]; dsimp only
    have hz : compareBytesDiffAt (regionAt p.mem ix).data o (regionAt p.mem jx).data o' p.regs[3]!.toNat = 0 := compare_same _ _ _ p3
    erw [hz]
    have hro : RIx.flat r ≠ .flat .rodata := by rcases hr with rfl | rfl <;> intro e <;> cases e
    have hwr : writeGuestSlice c.vm p.mem p.regs[4]! (le32Bytes (0 : Int32).toUInt32) = some m := by
      unfold writeGuestSlice
      have hs : (le32Bytes (0 : Int32).toUInt32).size = 4 := rfl
      rw [ite_eq_right (by rw [hs]; decide), ite_eq_right (by rw [hs]; decide), hs]
      have p5' : place p.mem p.regs[4]! MemWidth.b4.bytes = some (.flat r, o4) := p5
      refine blit_put hg (by decide) p5 hro (store_writable p7 p5') (by rw [hs]; decide) ?_
      obtain ⟨kx, k, q1, rfl⟩ := store_place p7
      rw [p5'] at q1; cases q1
      obtain ⟨-, q2, -⟩ := place_spec p5'
      refine ⟨_, rfl, writeBytesLE_size .., fun j _ => ?_⟩
      rw [Sym.writeBytesLE_get! _ _ _ _ _ q2]
      by_cases hj : o4 ≤ j ∧ j < o4 + MemWidth.b4.bytes.toNat
      · rw [ite_eq_left hj, ite_eq_left (by exact hj), Nat.zero_add]
        exact (Sym.le32_zero _ (by have : MemWidth.b4.bytes.toNat = 4 := rfl; omega)).symm
      · rw [ite_eq_right hj, ite_eq_right (by exact hj)]
    erw [hwr]
    dsimp only
    have hal : hostAligned c p.mem p.regs[4]! 4 4 = true := by
      obtain ⟨a1, -, -⟩ := place_spec p5
      have a2 : o4 % 4 = 0 := by omega
      have a3 : hostOffset c p.mem p.regs[4]! 4 = o4 := by
        unfold hostOffset
        rw [sliceOffset_flat hg]
        unfold place at p5
        cases b1 : p.mem.stack.offsetOf p.regs[4]! 4 with
        | some o => rw [b1] at p5; cases p5; rfl
        | none => rw [b1] at p5; cases b2 : p.mem.input.offsetOf p.regs[4]! 4 with
          | some o => rw [b2] at p5; cases p5; rcases hr with e | e <;> cases e
          | none => rw [b2] at p5; cases b3 : p.mem.heap.offsetOf p.regs[4]! 4 with
            | some o => rw [b3] at p5; cases p5; rfl
            | none => rw [b3] at p5; cases b4 : p.mem.rodata.offsetOf p.regs[4]! 4 with
              | some o => rw [b4] at p5; cases p5; rcases hr with e | e <;> cases e
              | none => rw [b4] at p5; cases b5 : findExtRegionIdx p.mem.extRegions p.regs[4]! 4 with
                | none => rw [b5] at p5; cases p5
                | some q => rw [b5] at p5; cases p5
      unfold hostAligned
      rw [a3, a2]; simp
    erw [hal]; rfl
  · cases hf

end

/-! ## The promise -/

theorem le5 (h : UInt32) : builtinArgs h ≤ 5 := by
  unfold builtinArgs; repeat' split
  all_goals decide

theorem obeys_of {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false) {C : CallSpec} (hR : C.reads = builtinReads) (hN : C.args = builtinArgs) (hM : C.direct = builtinDirect)
    (hW : ∀ h regs m x, InParts regs m (builtinWrites h) x → InParts regs m (C.writes h) x)
    (hD : ∀ h, h = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS →
      ∀ regs m d x, Within regs[4]! (c.crypto.sha256 d).size x → InParts regs m (C.writes h) x) :
    Obeys (solanaBuiltinSyscallHandler c) C := by
  have alone : ∀ h (p : VmState), p.regs.size = 11 → Step2 (fun _ => False) (InParts p.regs p.mem (C.writes h)) p (solanaBuiltinSyscallHandler c h p)
    (solanaBuiltinSyscallHandler c h p) :=
    fun h p hp => Two.builtin hg (.inl fun _ => id) ⟨.refl _ _, .refl _ _, rfl, rfl, rfl, hp, hp,
      fun _ _ _ => rfl, rfl, rfl⟩ h (fun _ _ _ => rfl) (fun _ => False.elim) (hW h _ _)
      fun g => hD h g _ _
  constructor
  case same =>
    intro h p q q' S hp hq hr hc _ hd hi hA hF hM hS e
    rw [hR] at hS
    rw [hN] at hr
    have k := Two.builtin (S := S) (W := InParts p.regs p.mem (C.writes h)) (o := p) (a := p) (b := q) hg (.inr ⟨hA, hF⟩)
      ⟨hM, .refl _ _, hc, hd, hi, hp, hq, fun _ _ _ => rfl, rfl, rfl⟩ h (fun r h1 h2 => (hr _ h1 (Nat.le_trans h2 (le5 h)) h2).symm) hS (hW h _ _) fun g => hD h g _ _
    rw [e] at k
    cases e' : solanaBuiltinSyscallHandler c h p with
    | halt _ _ => rw [e'] at k; exact k.elim
    | cont p' =>
      rw [e'] at k
      obtain ⟨k, k0⟩ := k
      exact ⟨p', rfl, k.sizeA, k0, k.regs, k.cu, k.pc, k.frames, k.data, k.prog, k.rel, k.wrote.rel⟩
  case units => exact fun h q q' _ e => (solanaBuiltin_invariants c h q q' e).2.2.1
  case halts =>
    intro h p q x hp e
    have k := alone h p hp
    rw [e] at k
    exact ⟨k.1, k.2.rel⟩
  case fixed =>
    intro h _ _ p q hp e
    have k := alone h p hp
    rcases e with e | ⟨x, e⟩ <;> rw [e] at k
    · exact k.1.wrote.fixed
    · exact k.2.fixed
  case direct => exact fun h f hf p m _ h0 h1 hcu hm => builtin_direct hg (by rw [← hM]; exact hf) h0 h1 hcu hm

/-- **The runtime's system calls read and write no more than `builtinSpec` says**, where digests have at most 32 bytes. -/
theorem builtin_obeys (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) :
    Obeys (solanaBuiltinSyscallHandler c) builtinSpec := by
  refine obeys_of hg rfl rfl rfl (fun _ _ _ _ => id) fun h g regs m d x hx => ?_
  have hx : (Part.fixed 4 32).has regs m x := ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (hd d) _)⟩
  rcases g with rfl | rfl <;> exact ⟨.fixed 4 32, by decide, hx⟩

theorem solana_obeys (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) (hc : c.crypto = {}) : Obeys (solanaBuiltinSyscallHandler c) builtinSpec :=
  builtin_obeys c hg fun m => by rw [hc]; exact Nat.le_of_eq (sha256_size m)


end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.builtin_obeys
#trjitt_verify_axioms Trjitt.Decompile.Kind.solana_obeys
