-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiSolanaReads
import Trjitt.Tactics.OpenPrivate

/-!
# A call between two Solana programs, early and at the turn

`two_programs`: the premises of `cpiSolana_chunk_commit_sound` hold together for two verified programs in the runtime of `CpiSolana.lean`, with a call by `sol_invoke_signed_c`. The caller makes the record of
an account of 4,096 bytes on its stack and hands the account to the callee, which copies byte 0 of the data to byte 72. Before the turn another transaction changes byte 3072. What the run reads of the data is
byte 0 (`call_reads`), though all of it went to the callee, so the account passes in tier 3 and the chunks are merged. Marks for all that is handed on would refuse it.

The kernel goes through the caller's 17 steps before the call and through `parseCall`. The inputs, 14,488 and 24,832 bytes, and the callee's stack are never looked at as a whole: their sizes and single bytes are lemmas.
-/

namespace Trjitt.CpiSolanaReads.Witness
open Sbpf Analysis Ir.SlotSpec SvmSyscalls RunReads CpiSolana ExportsProved
open Cpi (Runtime Left Ask cpi enough)
open Decompile.FissionCert hiding Look Ended Result byteOf
open Decompile.ChunkReads Decompile.EarlyKernel Decompile.PathWindow

set_option autoImplicit false

/-! ## 1. The programs -/

/-- It makes the record of account 0 at the bottom of its stack, from the address of its input in `r1`, and calls the program of account 1 with that account. -/
def callerText : ByteArray := ⟨#[
  0xbf, 0x16, 0, 0, 0, 0, 0, 0,           -- mov64 r6, r1
  0x07, 0x06, 0, 0, 16, 0, 0, 0,          -- add64 r6, 16
  0xbf, 0xa7, 0, 0, 0, 0, 0, 0,           -- mov64 r7, r10
  0x07, 0x07, 0, 0, 0, 0xf0, 0xff, 0xff,  -- add64 r7, -4096
  0x7b, 0x67, 0, 0, 0, 0, 0, 0,           -- stxdw [r7], r6: the address
  0x07, 0x06, 0, 0, 64, 0, 0, 0,          -- add64 r6, 64
  0x7b, 0x67, 8, 0, 0, 0, 0, 0,           -- stxdw [r7 + 8], r6: the lamports
  0x7a, 0x07, 16, 0, 0, 0x10, 0, 0,       -- stdw [r7 + 16], 4096: the length
  0x07, 0x06, 0, 0, 16, 0, 0, 0,          -- add64 r6, 16
  0x7b, 0x67, 24, 0, 0, 0, 0, 0,          -- stxdw [r7 + 24], r6: the data
  0x07, 0x06, 0, 0, 0xd0, 0xff, 0xff, 0xff, -- add64 r6, -48
  0x7b, 0x67, 32, 0, 0, 0, 0, 0,          -- stxdw [r7 + 32], r6: the owner
  0x18, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -- lddw r1, 0x100000000: the instruction
  0xbf, 0x72, 0, 0, 0, 0, 0, 0,           -- mov64 r2, r7
  0xb7, 0x03, 0, 0, 1, 0, 0, 0,           -- mov64 r3, 1
  0xb7, 0x04, 0, 0, 0, 0, 0, 0,           -- mov64 r4, 0
  0xb7, 0x05, 0, 0, 0, 0, 0, 0,           -- mov64 r5, 0
  0x85, 0, 0, 0, 0x85, 0x9c, 0x2b, 0xa2,  -- call sol_invoke_signed_c
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩             -- exit

/-- It copies byte 0 of the account's data to byte 72. -/
def calleeText : ByteArray := ⟨#[
  0x71, 0x12, 96, 0, 0, 0, 0, 0,          -- ldxb r2, [r1 + 96]
  0x73, 0x21, 168, 0, 0, 0, 0, 0,         -- stxb [r1 + 168], r2
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩             -- exit

theorem ok_get (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true) : x = .ok (x.toOption.get h) := by
  cases x with
  | ok p => rfl
  | error e => cases h

def caller : Text := ⟨.v0, {}, callerText, 0, _, ok_get _ (by decide +kernel : (verifyProgramWithConfig .v0 callerText 0 {}).toOption.isSome = true), ⟨rfl, by decide, by decide, by decide⟩, by decide +kernel⟩
def callee : Text := ⟨.v0, {}, calleeText, 0, _, ok_get _ (by decide +kernel : (verifyProgramWithConfig .v0 calleeText 0 {}).toOption.isSome = true), ⟨rfl, by decide, by decide, by decide⟩, by decide +kernel⟩

/-! ## 2. The transaction -/

def key (b : UInt8) : ByteArray := ⟨⟨List.replicate 32 b⟩⟩

/-- The caller's read-only data: the instruction, its one account, which it may write to, and the two addresses. -/
def callerRo : ByteArray := ⟨⟨[56, 0, 0, 0, 1, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++
  List.replicate 32 0xb1 ++ List.replicate 32 0xb0⟩⟩

def shape : Shape where
  accts := #[⟨some (key 0xb0), key 0xb1, 4096, false, false, true, 0, none⟩, ⟨some (key 0xb1), key 0, 0, true, false, false, 0, some 1⟩, ⟨some (key 0xb2), key 0, 0, true, false, false, 0, some 0⟩]
  ixs := #[]
  heap := 0
  rentVar := .empty

def tx : Transaction where
  shape := shape
  keys := fun _ => 0
  programs := #[⟨⟨caller, .full, #[]⟩, callerRo, 0x100000000⟩, ⟨⟨callee, .full, #[]⟩, .empty, 0x100000000⟩]
  sys := { vm := {} }

/-- The accounts: 500 lamports, 4,096 bytes of data and the callee as owner for account 0, whose data is a 5 and zeros. -/
def early : Mem := fun a =>
  if a = 0 then 244 else if a = 1 then 1 else if a = 8 then 5 else if metaAt 0 ≤ a ∧ a < metaAt 0 + 32 then 0xb1 else if a = metaAt 0 + 33 then 16 else 0

/-- And at the turn: another transaction has stored a 7 to byte 3072 of the data. -/
def late : Mem := fun a => if a = 3080 then 7 else early a

def uses : List Use := [⟨0, false, true⟩, ⟨1, false, false⟩]
def lay : Lay := layOut shape (lenOf early) (fun _ => 2 ^ 24 - 8) uses 2 0 .v0 0

/-- The caller's invocation, with one page of stack. -/
def first (A : Mem) : Invocation tx := ⟨⟨0, by decide⟩, lay, { lay.withData .empty with stack := 4096 }, A, [], []⟩

/-- Where the caller starts: `Frame.entry`, with its page of zeros as a list, which the kernel can go through (`start_entry`). -/
def start (A : Mem) : VmState :=
  { regs := #[0, 0x400000000, 0x4000060d0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := 5000, frames := #[]
    mem := {
      rodata := ⟨0x100000000, callerRo, false⟩
      stack := ⟨0x200000000, ⟨⟨List.replicate 4096 0⟩⟩, true⟩
      heap := ⟨0x300000000, ⟨#[]⟩, true⟩
      input := ⟨0x400000000, (first A).frame.image A, true⟩ } }

theorem zeros (n : Nat) : zeroByteArray n = ⟨⟨List.replicate n 0⟩⟩ := by
  refine RunReads.bytes_ext (by rw [zeroByteArray_size]; exact List.length_replicate.symm) fun i => ?_
  rw [ArenaSlabs.zeroByteArray_get!]
  show (0 : UInt8) = (Array.mk (List.replicate n 0))[i]!
  by_cases h : i < n
  · rw [getElem!_pos _ i (by simpa using h)]; simp
  · rw [getElem!_neg _ i (by simpa using h)]; rfl

theorem start_entry (A : Mem) : start A = (first A).frame.entry (first A).program.code A 5000 := by
  have g1 : lay.frame.regs = #[0, 0x400000000, 0x4000060d0, 0, 0, 0, 0, 0, 0, 0, 0x200001000] := by decide +kernel
  have g2 : caller.prog.version = .v0 := by decide +kernel
  have g3 : caller.prog.entryPc = 0 := by decide +kernel
  show _ = ({ regs := lay.frame.regs, pc := caller.prog.entryPc, cu := 5000, frames := #[]
              mem := { rodata := ⟨if caller.prog.version = .v3 then 0 else 0x100000000, callerRo, false⟩, stack := ⟨0x200000000, zeroByteArray 4096, true⟩, heap := ⟨0x300000000, zeroByteArray 0, true⟩, input := ⟨0x400000000, (first A).frame.image A, true⟩ } } : VmState)
  rw [g1, g2, g3, zeros, zeros]
  rfl

abbrev progs : Invocation tx → VerifiedProgram := CpiNative.progs fun c : Invocation tx => c.program.program
abbrev sys (d : Nat) (c : Invocation tx) : SyscallHandler := cpi progs (runtime tx) d c
abbrev view (d : Nat) (c : Invocation tx) : SysView := viewOf progs (runtime tx) (solanaCallView tx) d c

def spansA : List Span := [⟨48, 32, metaAt 0⟩, ⟨80, 8, 0⟩, ⟨88, 8, metaAt 0 + 32⟩, ⟨96, 14336, 8⟩, ⟨14480, 32, metaAt 1⟩, ⟨14512, 8, 2 ^ 24⟩, ⟨14520, 8, metaAt 1 + 32⟩, ⟨14528, 10240, 2 ^ 24 + 8⟩]
theorem lay_spans : lay.frame.spans.toList = spansA := by decide +kernel

/-! ## 3. Steps that do not call -/

def last : StepOutcome → VmState
  | .cont s | .halt _ s => s
def goesOn : StepOutcome → Bool
  | .cont _ => true
  | _ => false
theorem goesOn_eq {o : StepOutcome} (h : goesOn o = true) : o = .cont (last o) := by cases o <;> first | rfl | cases h

def onStack : Option Spot → Bool
  | some (.flat .stack _) => true
  | _ => false

/-- The next instruction goes on, loads nothing, is no call, and stores to nothing but the stack. -/
def quiet (P : VerifiedProgram) (y : SyscallHandler) (s : VmState) : Bool :=
  goesOn (stepInsn P y s) && match P.insns[s.pc]! with
    | some (.ldx _ _ _ _) | some (.callSyscall _) => false
    | some (.stx w dst _ off) => onStack (spotOf P.cfg s.mem w.bytes (s.getReg dst + sextOff off))
    | some (.stImm w dst off _) => onStack (spotOf P.cfg s.mem w.bytes (s.getReg dst + sextOff off))
    | _ => true

def after (P : VerifiedProgram) (y : SyscallHandler) : Nat → VmState → VmState
  | 0, s => s
  | n + 1, s => after P y n (last (stepInsn P y s))
def quietly (P : VerifiedProgram) (y : SyscallHandler) : Nat → VmState → Bool
  | 0, _ => true
  | n + 1, s => quiet P y s && quietly P y n (last (stepInsn P y s))

theorem steps_quiet : quietly caller.prog (sys 1 (first early)) 17 (start early) = true := by decide +kernel

/-- The caller at its call. -/
def called : VmState := atCall (after caller.prog (sys 1 (first early)) 17 (start early))

theorem called_regs : called.pc = 19 ∧ called.cu = 4982 ∧ called.regs = #[0, 0x100000000, 0x200000000, 1, 0, 0, 0x400000030, 0x200000000, 0, 0, 0x200001000] := by decide +kernel

def record : ByteArray := ⟨#[16, 0, 0, 0, 4, 0, 0, 0, 80, 0, 0, 0, 4, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 4, 0, 0, 0, 48, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

abbrev call := asked (first early) INVOKE_C called
abbrev rdC := readGuestSlice {} called.mem

theorem call_is : (call.run rdC fun _ => 4096).map (fun k => (k.pid, k.uses, k.data, k.dataLen, k.back, k.cost)) = some (1, [⟨0, false, true⟩], 0x100000000, 0, [(0, 0x200000010)], 962) := by kernel_rfl
theorem call_lens : call.lens rdC (fun _ => 4096) = [0] := by decide +kernel
/-- No slice that is asked for is in the caller's input. -/
theorem call_slices : ((call.slices rdC fun _ => 4096).all fun q => q.2 == 0 || match sliceSpot {} called.mem q.1 q.2 with | some (.flat .input _) | none => false | _ => true) = true := by decide +kernel

/-! ### Quiet steps, one and many -/

theorem quiet_step {P : VerifiedProgram} {y : SyscallHandler} {s : VmState} (h : quiet P y s = true) : ∃ s' D, stepInsn P y s = .cont s' ∧ D.size = s.mem.stack.data.size ∧
    s'.mem = { s.mem with stack := { s.mem.stack with data := D } } ∧ (∀ V p, ¬ stepReads P V s p) ∧ ∀ V p, stepWrites P V s p → ∃ o, p = .flat .stack o := by
  unfold quiet at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hg, h⟩ := h
  have hcu : ¬ s.cu ≤ 0 := fun g => by simp only [stepInsn, g, ↓reduceIte, goesOn] at hg; cases hg
  have hpc : ¬ s.pc ≥ P.numSlots := fun g => by simp only [stepInsn, hcu, g, ↓reduceIte, goesOn] at hg; cases hg
  have hs := goesOn_eq hg
  have store : ∀ {w : MemWidth} {a v : UInt64}, stepInsn P y s = storeOutcome P s w a v → onStack (spotOf P.cfg s.mem w.bytes a) = true →
      (∃ D : ByteArray, D.size = s.mem.stack.data.size ∧ (last (stepInsn P y s)).mem = { s.mem with stack := { s.mem.stack with data := D } }) ∧ ∀ p, storeSpots P.cfg s.mem w a v p → ∃ o, p = .flat .stack o := by
    intro w a v e ho
    have hq : ∃ o, spotOf P.cfg s.mem w.bytes a = some (.flat .stack o) := by
      unfold onStack at ho
      split at ho
      · rename_i o e; exact ⟨o, e⟩
      · cases ho
    obtain ⟨o, hq⟩ := hq
    constructor
    · rw [e] at hg ⊢
      unfold storeOutcome at hg ⊢
      rw [store_eq, hq, Option.bind_some] at hg ⊢
      unfold RunReads.putAt storeAt at hg ⊢
      dsimp only at hg ⊢
      by_cases hw : s.mem.stack.writable = true
      · rw [ite_eq_left hw] at hg ⊢
        exact ⟨_, writeBytesLE_size _ _ _ _, rfl⟩
      · rw [ite_eq_right hw] at hg; cases hg
    · rintro p ⟨q, h1, -, k, -, rfl⟩
      rw [hq] at h1; cases h1
      exact ⟨_, rfl⟩
  have free : ∀ {i : Insn}, P.insns[s.pc]! = some i → memFree i = true → ∃ D : ByteArray, D.size = s.mem.stack.data.size ∧ (last (stepInsn P y s)).mem = { s.mem with stack := { s.mem.stack with data := D } } := by
    intro i hi hm
    have e := step_memFree P y y s s.mem i hcu hpc hi hm
    rw [show withMem s s.mem = s from rfl, hs] at e
    refine ⟨s.mem.stack.data, rfl, ?_⟩
    have e : last (stepInsn P y s) = withMem (last (stepInsn P y s)) s.mem := by injection e
    rw [e]; rfl
  cases hi : P.insns[s.pc]! with
  | none => simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, goesOn] at hg; cases hg
  | some i =>
    rw [hi] at h
    have rd : ∀ V p, stepReads P V s p → (match some i with
        | some (.ldx w _ src off) => ∃ q, spotOf P.cfg s.mem w.bytes (s.getReg src + sextOff off) = some q ∧ Covers q w.bytes.toNat p
        | some (.callSyscall h) => V.rd h (atCall s) p
        | _ => False) := fun V p g => by have := g.2.2; rw [hi] at this; exact this
    have wr : ∀ V p, stepWrites P V s p → (match some i with
        | some (.stx w dst src off) => storeSpots P.cfg s.mem w (s.getReg dst + sextOff off) (s.getReg src) p
        | some (.stImm w dst off imm) => storeSpots P.cfg s.mem w (s.getReg dst + sextOff off) (sext32To64 imm) p
        | some (.callSyscall h) => V.wr h (atCall s) p
        | _ => False) := fun V p g => by have := g.2.2; rw [hi] at this; exact this
    cases i with
    | ldx => cases h
    | callSyscall => cases h
    | stx w dst src off =>
      obtain ⟨⟨D, h1, h2⟩, h3⟩ := store (stepInsn_stx P y s w dst src off hcu hpc hi) h
      exact ⟨_, D, hs, h1, h2, fun V p g => (rd V p g).elim, fun V p g => h3 p (wr V p g)⟩
    | stImm w dst off imm =>
      obtain ⟨⟨D, h1, h2⟩, h3⟩ := store (stepInsn_stImm P y s w dst off imm hcu hpc hi) h
      exact ⟨_, D, hs, h1, h2, fun V p g => (rd V p g).elim, fun V p g => h3 p (wr V p g)⟩
    | _ =>
      obtain ⟨D, h1, h2⟩ := free hi rfl
      exact ⟨_, D, hs, h1, h2, fun V p g => (rd V p g).elim, fun V p g => (wr V p g).elim⟩

theorem quiet_run {P : VerifiedProgram} {y : SyscallHandler} : ∀ (n k : Nat) {s : VmState}, quietly P y n s = true →
    runFuel P y (n + k) s = runFuel P y k (after P y n s) ∧ (∃ D : ByteArray, D.size = s.mem.stack.data.size ∧ (after P y n s).mem = { s.mem with stack := { s.mem.stack with data := D } }) ∧
      (∀ V p, runReads P V y (n + k) s p → runReads P V y k (after P y n s) p) ∧ ∀ V p, runWrites P V y (n + k) s p → (∃ o, p = .flat .stack o) ∨ runWrites P V y k (after P y n s) p
  | 0, k, s, _ => by rw [Nat.zero_add]; exact ⟨rfl, ⟨_, rfl, rfl⟩, fun _ _ h => h, fun _ _ h => .inr h⟩
  | n + 1, k, s, h => by
    unfold quietly at h
    rw [Bool.and_eq_true] at h
    obtain ⟨s', D, h1, h2, h3, h4, h5⟩ := quiet_step h.1
    have hl : last (stepInsn P y s) = s' := by rw [h1]; rfl
    have h' := h.2
    rw [hl] at h'
    obtain ⟨g1, ⟨D', g2, g3⟩, g4, g5⟩ := quiet_run n k h'
    rw [Nat.add_right_comm n 1 k]
    unfold after
    rw [hl]
    refine ⟨?_, ⟨D', ?_, ?_⟩, fun V p hp => ?_, fun V p hp => ?_⟩
    · rw [← g1]; simp only [runFuel, h1]
    · rw [g2, h3]; exact h2
    · rw [g3, h3]
    · simp only [runReads, h1] at hp
      exact g4 V p (hp.resolve_left (h4 V p))
    · simp only [runWrites, h1] at hp
      rcases hp with hp | hp
      · exact .inl (h5 V p hp)
      · exact g5 V p hp

/-! ## 4. The frames -/

theorem fold_size {α : Type} {f : ByteArray → α → ByteArray} (h : ∀ b a, (f b a).size = b.size) : ∀ (l : List α) (b : ByteArray), (l.foldl f b).size = b.size
  | [], _ => rfl
  | a :: l, b => (fold_size h l (f b a)).trans (h b a)

theorem putSlot_size (T : Shape) (l : Array Slot) (b : ByteArray) (s : Slot) : (putSlot T l b s).size = b.size := by
  unfold putSlot put64
  split
  · exact writeBytesLE_size _ _ _ _
  · dsimp only
    rw [writeBytesLE_size]
    split
    · rw [blitBytes_size, writeBytesLE_size]
    · rw [writeBytesLE_size]

theorem layOut_size (T : Shape) (ln lim : Nat → Nat) (us : List Use) (pid prog : Nat) (v : Version) (n : Nat) :
    (layOut T ln lim us pid prog v n).frame.base.size = (layOut T ln lim us pid prog v n).dataOff + align8 (n + 32) + 8 * (layOut T ln lim us pid prog v n).slots.size := by
  unfold layOut
  dsimp only
  rw [fold_size (fun b i => by unfold put64; exact writeBytesLE_size _ _ _ _), blitBytes_size]
  unfold put64
  rw [writeBytesLE_size, ← Array.foldl_toList, fold_size (fun b s => putSlot_size _ _ b s), writeBytesLE_size, zeroByteArray_size]

theorem withData_size (L : Lay) (d : ByteArray) : (L.withData d).base.size = L.frame.base.size := blitBytes_size ..

theorem lay_size : lay.frame.base.size = 24832 := by
  have e : lay.dataOff + align8 (0 + 32) + 8 * lay.slots.size = 24832 := by decide +kernel
  rw [← e]
  unfold lay
  exact layOut_size ..

theorem first_size (A : Mem) : (first A).frame.base.size = 24832 := by
  have hb : (first A).frame.base = (lay.withData .empty).base := by kernel_rfl
  exact (congrArg ByteArray.size hb).trans ((withData_size lay .empty).trans lay_size)

theorem first_ok (A : Mem) : (first A).frame.Ok := by
  unfold Frame.Ok
  rw [first_size]
  show (∀ s ∈ lay.frame.spans.toList, _) ∧ lay.frame.spans.toList.Pairwise _ ∧ lay.frame.regs.size = 11 ∧ _
  rw [lay_spans]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, (by decide : 4096 < 2 ^ 32), (by decide : 0 < 2 ^ 32)⟩

theorem first_whole (A : Mem) : Whole (first A) := whole_layOut (ln := lenOf early) (lim := fun _ => 2 ^ 24 - 8) (uses := uses) (pid := 2) (prog := 0) (v := .v0) (z := 0) rfl (first_ok A) fun _ h => h
theorem first_same (A B : Mem) : Same (first A) (first B) := ⟨first_whole A, B, rfl⟩

/-- What an invocation finds in an input that was made of the accounts `A` are the accounts `A`. -/
theorem left_image {c : Invocation tx} (h : c.frame.Ok) : c.left (c.frame.image c.accounts) = c.accounts := by
  funext a
  show (match c.frame.pos a with | some j => (c.frame.image c.accounts).get! j | none => c.accounts a) = _
  split
  · rename_i j hj
    have l := pos_lay h hj
    rw [image_get (lay_bound h l), l]
  · rfl

/-- The input of the program that is called. -/
def layB : Lay := layOut shape (fun _ => 4096) lay.roomOf [⟨0, false, true⟩] 1 1 .v0 0
def spansB : List Span := [⟨48, 32, metaAt 0⟩, ⟨80, 8, 0⟩, ⟨88, 8, metaAt 0 + 32⟩, ⟨96, 14336, 8⟩]
theorem layB_spans : layB.frame.spans.toList = spansB := by decide +kernel

def second (A : Mem) : Invocation tx := ⟨⟨1, by decide⟩, layB, layB.withData .empty, A, [2], [(0, 0x200000010)]⟩

theorem layB_size : layB.frame.base.size = 14488 := by
  have e : layB.dataOff + align8 (0 + 32) + 8 * layB.slots.size = 14488 := by decide +kernel
  rw [← e]
  unfold layB
  exact layOut_size ..

theorem second_size (A : Mem) : (second A).frame.base.size = 14488 := by
  have hb : (second A).frame.base = (layB.withData .empty).base := by kernel_rfl
  exact (congrArg ByteArray.size hb).trans ((withData_size layB .empty).trans layB_size)

theorem second_ok (A : Mem) : (second A).frame.Ok := by
  unfold Frame.Ok
  rw [second_size]
  show (∀ s ∈ layB.frame.spans.toList, _) ∧ layB.frame.spans.toList.Pairwise _ ∧ layB.frame.regs.size = 11 ∧ _
  rw [layB_spans]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, (by decide : 262144 < 2 ^ 32), (by decide : 0 < 2 ^ 32)⟩

/-! ## 5. The call -/

theorem zeros_size (n : Nat) : (⟨⟨List.replicate n 0⟩⟩ : ByteArray).size = n := List.length_replicate

theorem start_size (A : Mem) : (start A).mem.stack.data.size = 4096 := by
  unfold start
  dsimp only
  generalize 4096 = n
  exact zeros_size n

theorem called_mem : ∃ D : ByteArray, D.size = 4096 ∧ called.mem = { (start early).mem with stack := { (start early).mem.stack with data := D } } := by
  obtain ⟨-, ⟨D, h1, h2⟩, -, -⟩ := quiet_run 17 0 steps_quiet
  rw [start_size] at h1
  refine ⟨D, h1, ?_⟩
  have g : ∀ s : VmState, (atCall s).mem = s.mem := fun _ => rfl
  unfold called
  rw [g, h2]

theorem called_input : called.mem.input.data = (first early).frame.image early := by
  obtain ⟨D, -, h⟩ := called_mem
  rw [h]; rfl

theorem called_left : (first early).left called.mem.input.data = early := by rw [called_input]; exact left_image (first_ok early)

theorem len_early : lenOf early 0 = 4096 := by decide +kernel

def entryB : VmState := (second early).frame.entry (second early).program.code early 4020

theorem caller_cfg (A : Mem) : (first A).cfg = {} := by show caller.prog.cfg = {}; decide +kernel

theorem call_eq : callOf (first early) INVOKE_C called = some ⟨1, [⟨0, false, true⟩], 0x100000000, 0, [(0, 0x200000010)], 962⟩ := by
  have hr := (callOf_is (first early) INVOKE_C called).run
  rw [called_left, caller_cfg] at hr
  have hs := Quest.run_same (rd := rdC) (ln := fun _ => 4096) (rd' := rdC) (ln' := lenOf early) call (fun _ _ => rfl) (fun u hu => by rw [call_lens] at hu; rw [List.mem_singleton.mp hu]; exact len_early)
  have hc := call_is
  rw [← hs, hr, Option.map_eq_some_iff] at hc
  obtain ⟨⟨pid, us, dt, dl, bk, cost⟩, h1, h2⟩ := hc
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2
  exact h1

theorem asks : CpiSolana.ask (first early) INVOKE_C called = .run (second early) entryB := by
  rw [ask_eq, call_eq]
  have hd : readGuestSlice (first early).cfg called.mem 0x100000000 0 = some .empty := rfl
  dsimp only
  rw [hd]
  dsimp only
  unfold answer
  rw [called_left, called_regs.2.1]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  have hp : (tx.shape.acct 1).prog = some 1 := by decide +kernel
  rw [hp]
  dsimp only
  rw [dite_eq_left (by decide : 1 < tx.programs.size)]
  have hv : (tx.programs[1]'(by decide)).code.p.version = .v0 := by show callee.prog.version = _; decide +kernel
  rw [hv, layOut_congr (g := fun _ => 4096) (fun u hu => by rw [List.mem_singleton.mp hu]; exact len_early)]
  exact ite_eq_left (second_ok early)

/-! ## 6. The program that is called -/

theorem callee_insns : callee.prog.insns[0]! = some (.ldx .b1 2 1 96) ∧ callee.prog.insns[1]! = some (.stx .b1 1 2 168) ∧ callee.prog.insns[2]! = some .exit ∧ callee.prog.numSlots = 3 ∧ callee.prog.cfg = {} := by decide +kernel

theorem entryB_regs : entryB.pc = 0 ∧ entryB.cu = 4020 ∧ entryB.regs = #[0, 0x400000000, 0x400003870, 0, 0, 0, 0, 0, 0, 0, 0x200001000] := by
  have h1 : callee.prog.entryPc = 0 := by decide +kernel
  have h2 : layB.frame.regs = #[0, 0x400000000, 0x400003870, 0, 0, 0, 0, 0, 0, 0, 0x200001000] := by decide +kernel
  exact ⟨h1, rfl, h2⟩

theorem image_size (f : Frame) (M : Mem) : (f.image M).size = f.base.size := Array.size_ofFn

theorem entryB_mem : entryB.mem.input = ⟨0x400000000, (second early).frame.image early, true⟩ ∧ entryB.mem.stack = ⟨0x200000000, zeroByteArray STACK, true⟩ := ⟨rfl, rfl⟩

theorem entryB_size : entryB.mem.input.data.size = 14488 := by rw [entryB_mem.1]; exact (image_size _ _).trans (second_size early)
theorem entryB_stack : entryB.mem.stack.data.size = 262144 := by
  rw [entryB_mem.2]
  unfold STACK
  dsimp only
  generalize 262144 = n
  exact zeroByteArray_size n

theorem spot_in {m : GuestMem} (h1 : m.stack.vaddr = 0x200000000) (h2 : m.stack.data.size = 262144) (h3 : m.input.vaddr = 0x400000000) (h4 : m.input.data.size = 14488) :
    spotOf {} m 1 0x400000060 = some (.flat .input 96) ∧ spotOf {} m 1 0x4000000a8 = some (.flat .input 168) := by
  have a1 : m.stack.offsetOf 0x400000060 1 = none := by unfold MemRegion.offsetOf; rw [h1, h2]; decide +kernel
  have a2 : m.input.offsetOf 0x400000060 1 = some 96 := by unfold MemRegion.offsetOf; rw [h3, h4]; decide +kernel
  have b1 : m.stack.offsetOf 0x4000000a8 1 = none := by unfold MemRegion.offsetOf; rw [h1, h2]; decide +kernel
  have b2 : m.input.offsetOf 0x4000000a8 1 = some 168 := by unfold MemRegion.offsetOf; rw [h3, h4]; decide +kernel
  constructor
  · simp only [spotOf, restOf, a1, a2, Bool.not_false, ↓reduceIte]
  · simp only [spotOf, restOf, b1, b2, Bool.not_false, ↓reduceIte]

theorem frame_spans (L : Lay) (d : ByteArray) (n : Nat) : ({ L.withData d with stack := n } : Frame).spans = L.frame.spans := rfl
theorem withData_spans (L : Lay) (d : ByteArray) : (L.withData d).spans = L.frame.spans := rfl

theorem first_spans (A : Mem) : (first A).frame.spans.toList = spansA := (congrArg Array.toList (frame_spans lay .empty 4096)).trans lay_spans
theorem second_spans (A : Mem) : (second A).frame.spans.toList = spansB := (congrArg Array.toList (withData_spans layB .empty)).trans layB_spans

theorem first_lay {A : Mem} {j : Nat} (h1 : 96 ≤ j) (h2 : j < 96 + 14336) : (first A).frame.lay j = some (8 + (j - 96)) :=
  lay_of (first_ok A) (s := ⟨96, 14336, 8⟩) (by rw [first_spans]; exact .tail _ (.tail _ (.tail _ (.head _)))) ⟨h1, h2⟩

theorem second_lay {A : Mem} {j : Nat} (h1 : 96 ≤ j) (h2 : j < 96 + 14336) : (second A).frame.lay j = some (8 + (j - 96)) :=
  lay_of (second_ok A) (s := ⟨96, 14336, 8⟩) (by rw [second_spans]; exact .tail _ (.tail _ (.tail _ (.head _)))) ⟨h1, h2⟩

theorem entryB_five : entryB.mem.input.data.get! 96 = 5 := by
  rw [entryB_mem.1]
  show ((second early).frame.image early).get! 96 = 5
  rw [image_get (by rw [second_size]; decide), second_lay (by decide) (by decide)]
  decide +kernel

/-- It ends well, with byte 96 of its input in byte 168, and that is all that it reads and stores. -/
theorem callee_run_of {v : VmState} (r1 : v.pc = 0) (r2 : v.cu = 4020) (r3 : v.getReg 0 = 0 ∧ v.getReg 1 = 0x400000000 ∧ v.regs.size = 11) (r4 : v.frames = #[]) (hs : v.mem.stack.vaddr = 0x200000000 ∧ v.mem.stack.data.size = 262144)
    (hi : v.mem.input.vaddr = 0x400000000 ∧ v.mem.input.data.size = 14488 ∧ v.mem.input.writable = true) (h5 : v.mem.input.data.get! 96 = 5) (y : SyscallHandler) (V : SysView) : ∃ z, runFuel callee.prog y 4021 v = .halt .ok z ∧ z.getReg 0 = 0 ∧ z.cu = 4017 ∧ z.mem.input.data = writeBytesLE v.mem.input.data 168 .b1 5 ∧
    (∀ p, runReads callee.prog V y 4021 v p → p = .flat .input 96) ∧ ∀ p, runWrites callee.prog V y 4021 v p → p = .flat .input 168 := by
  obtain ⟨i0, i1, i2, i3, i4⟩ := callee_insns
  obtain ⟨s1, s2⟩ := spot_in (m := v.mem) hs.1 hs.2 hi.1 hi.2.1
  have one : ∀ {q p : Spot}, Covers q MemWidth.b1.bytes.toNat p → p = q := fun h => Decompile.ChunkReads.Witness.covers_one h
  -- the load
  have a1 : v.getReg 1 + sextOff 96 = 0x400000060 := by rw [r3.2.1]; decide
  have v1 : readAt v.mem .b1 (.flat .input 96) = 5 := by
    show (v.mem.input.data.get! 96).toUInt64 = 5
    rw [h5]; rfl
  have c1 : stepInsn callee.prog y v = .cont { v with regs := v.regs.set! 2 5, cu := 4019, pc := 1 } := by
    rw [stepInsn_ldx callee.prog y v .b1 2 1 96 (by rw [r2]; decide) (by rw [r1, i3]; decide) (by rw [r1]; exact i0), load_eq, i4, a1]
    rw [show MemWidth.b1.bytes = 1 from rfl, s1]
    simp only [Option.map_some, v1]
    unfold VmState.setReg
    simp only [r1, r2]
    rfl
  generalize ht : ({ v with regs := v.regs.set! 2 5, cu := 4019, pc := 1 } : VmState) = t at c1
  have t1 : t.pc = 1 ∧ t.cu = 4019 ∧ t.mem = v.mem ∧ t.frames = #[] := by subst ht; exact ⟨rfl, rfl, rfl, r4⟩
  have t2 : t.getReg 1 + sextOff 168 = 0x4000000a8 ∧ t.getReg 2 = 5 ∧ t.getReg 0 = 0 := by
    subst ht
    refine ⟨?_, getElem_bang_set_bang_self _ 2 5 (by rw [r3.2.2]; decide), (getElem_bang_set_bang_ne _ 2 0 5 (by decide)).trans r3.1⟩
    have e : (v.regs.set! 2 5)[1]! = 0x400000000 := (getElem_bang_set_bang_ne _ 2 1 5 (by decide)).trans r3.2.1
    show (v.regs.set! 2 5)[1]! + sextOff 168 = _
    rw [e]; decide
  -- the store
  have c2 : stepInsn callee.prog y t = .cont { t with cu := 4018, pc := 2, mem := { v.mem with input := { v.mem.input with data := writeBytesLE v.mem.input.data 168 .b1 5 } } } := by
    rw [stepInsn_stx callee.prog y t .b1 1 2 168 (by rw [t1.2.1]; decide) (by rw [t1.1, i3]; decide) (by rw [t1.1]; exact i1)]
    unfold storeOutcome
    rw [store_eq, i4, t2.1, t2.2.1, t1.2.2.1, show MemWidth.b1.bytes = 1 from rfl, s2]
    simp only [Option.bind_some, RunReads.putAt, storeAt, hi.2.2, ↓reduceIte, t1.1, t1.2.1]
    rfl
  generalize hu : ({ t with cu := 4018, pc := 2, mem := { v.mem with input := { v.mem.input with data := writeBytesLE v.mem.input.data 168 .b1 5 } } } : VmState) = u at c2
  have u1 : u.pc = 2 ∧ u.cu = 4018 ∧ u.frames = #[] ∧ u.getReg 0 = 0 ∧ u.mem.input.data = writeBytesLE v.mem.input.data 168 .b1 5 := by subst hu; exact ⟨rfl, rfl, t1.2.2.2, t2.2.2, rfl⟩
  have c3 : ∃ z, stepInsn callee.prog y u = .halt .ok z ∧ z.getReg 0 = 0 ∧ z.cu = 4017 ∧ z.mem.input.data = writeBytesLE v.mem.input.data 168 .b1 5 := by
    have e : ¬ u.cu ≤ 0 := by rw [u1.2.1]; decide
    have f : ¬ u.pc ≥ callee.prog.numSlots := by rw [u1.1, i3]; decide
    have g : callee.prog.insns[u.pc]! = some .exit := by rw [u1.1]; exact i2
    have k : ¬ u.frames.size > 0 := by rw [u1.2.2.1]; decide
    simp only [stepInsn, e, f, g, k, ↓reduceIte]
    exact ⟨_, rfl, u1.2.2.2.1, by show u.cu - 1 = _; rw [u1.2.1]; rfl, u1.2.2.2.2⟩
  obtain ⟨z, c3, z1, z0, z2⟩ := c3
  refine ⟨z, ?_, z1, z0, z2, fun p hp => ?_, fun p hp => ?_⟩
  · show runFuel callee.prog y (4018 + 1 + 1 + 1) v = _
    simp only [runFuel, c1, c2, c3]
  · change runReads callee.prog V y (4018 + 1 + 1 + 1) v p at hp
    simp only [runReads, c1, c2, c3, or_false] at hp
    rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · rw [r1, i0] at h
      obtain ⟨q, h1, h2⟩ := h
      rw [i4, a1, show MemWidth.b1.bytes = 1 from rfl, s1] at h1
      cases h1
      exact one h2
    · rw [t1.1, i1] at h; exact h.elim
    · rw [u1.1, i2] at h; exact h.elim
  · change runWrites callee.prog V y (4018 + 1 + 1 + 1) v p at hp
    simp only [runWrites, c1, c2, c3, or_false] at hp
    rcases hp with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · rw [r1, i0] at h; exact h.elim
    · rw [t1.1, i1] at h
      obtain ⟨q, h1, -, h2⟩ := h
      rw [i4, t2.1, t1.2.2.1, show MemWidth.b1.bytes = 1 from rfl, s2] at h1
      cases h1
      exact one h2
    · rw [u1.1, i2] at h; exact h.elim

theorem callee_run (y : SyscallHandler) (V : SysView) : ∃ z, runFuel callee.prog y 4021 entryB = .halt .ok z ∧ z.getReg 0 = 0 ∧ z.cu = 4017 ∧ z.mem.input.data = writeBytesLE entryB.mem.input.data 168 .b1 5 ∧
    (∀ p, runReads callee.prog V y 4021 entryB p → p = .flat .input 96) ∧ ∀ p, runWrites callee.prog V y 4021 entryB p → p = .flat .input 168 := by
  obtain ⟨r1, r2, r3⟩ := entryB_regs
  refine callee_run_of r1 r2 (by unfold VmState.getReg; rw [r3]; decide) rfl ⟨by rw [entryB_mem.2], entryB_stack⟩ ⟨by rw [entryB_mem.1], entryB_size, by rw [entryB_mem.1]⟩ entryB_five y V

/-! ## 7. Back in the caller -/

/-- The accounts as the callee leaves them. -/
def stored : Mem := fun a => if a = 80 then 5 else early a

theorem second_left {b : ByteArray} (h : b = writeBytesLE entryB.mem.input.data 168 .b1 5) : (second early).left b = stored := by
  have h80 : (second early).frame.lay 168 = some 80 := second_lay (by decide) (by decide)
  have p80 := lay_pos (second_ok early) h80
  funext a
  show (match (second early).frame.pos a with | some j => b.get! j | none => early a) = if a = 80 then 5 else early a
  cases hp : (second early).frame.pos a with
  | none =>
    have : a ≠ 80 := fun e => by rw [e, p80] at hp; cases hp
    rw [ite_eq_right this]
  | some j =>
    have l := pos_lay (second_ok early) hp
    have hb := lay_bound (second_ok early) l
    dsimp only
    rw [h]
    have hz := entryB_size
    show ((entryB.mem.input.data.set! 168 5).get! j) = _
    by_cases hj : j = 168
    · subst hj
      rw [h80] at l; cases l
      rw [ite_eq_left rfl]
      rw [Decompile.Contract.set!_get!]
      exact ite_eq_left ⟨rfl, by rw [hz]; decide⟩
    · have : a ≠ 80 := fun e => by rw [e, p80] at hp; cases hp; exact hj rfl
      rw [ite_eq_right this, Decompile.Contract.set!_get!, ite_eq_right fun g => hj g.1.symm]
      rw [entryB_mem.1]
      show ((second early).frame.image early).get! j = _
      rw [image_get hb, l]

theorem ofFn_at {n : Nat} (f : Nat → UInt8) {i : Nat} (h : i < n) : (⟨Array.ofFn (n := n) fun j => f j.val⟩ : ByteArray).get! i = f i := by
  show (Array.ofFn (n := n) fun j => f j.val)[i]! = f i
  rw [getElem!_pos _ i (by simpa using h)]; simp

theorem len_stored : lenOf stored 0 = 4096 := by decide +kernel
theorem fits_stored : fits layB stored = true := by decide +kernel

/-- Of the data that both programs see, nothing is cleared. -/
theorem cleared_data {a : Nat} (h : cleared layB stored a = true) : 4104 ≤ a := by
  unfold cleared at h
  rw [← Array.any_toList, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  have hs : ∀ r ∈ layB.slots.toList, r.use.t = 0 := by decide +kernel
  simp only [Bool.and_eq_true, decide_eq_true_eq, hs r hr, len_stored] at h
  omega

/-- What a store of the length to the caller's record leaves. -/
theorem write_len {m : GuestMem} (hs : sliceSpot {} m 0x200000010 8 = some (.flat .stack 16)) (hw : m.stack.writable = true) {b : ByteArray} (hb : b.size = 8) :
    writeGuestSlice {} m 0x200000010 b = some { m with stack := { m.stack with data := blitBytesSlice m.stack.data 16 b 0 8 } } := by
  unfold writeGuestSlice
  rw [hb]
  show blitGuestSliceFrom {} m 0x200000010 b 0 8 = _
  rw [blit_eq m 0x200000010 8 b 0 rfl, hs]
  dsimp only
  rw [ite_eq_right (by unfold Spot.shut; show ¬ (false || !m.stack.writable) = true; rw [hw]; decide)]
  rfl

theorem called_slice : sliceSpot {} called.mem 0x200000010 8 = some (.flat .stack 16) := by decide +kernel

theorem giveBack_one (F : Frame) (cfg : AgaveConfig) (M : Mem) (u : Nat) (p : UInt64) (g : GuestMem) : giveBack F cfg M [(u, p)] g =
    writeGuestSlice cfg { g with input := { g.input with data := ⟨Array.ofFn (n := g.input.data.size) fun j => match F.lay j.val with | some a => M a | none => g.input.data.get! j.val⟩ } } p
      (put64 (zeroByteArray 8) 0 (lenOf M u).toUInt64) := by
  unfold giveBack
  rw [List.foldlM_cons]
  dsimp only
  generalize writeGuestSlice cfg _ p _ = o
  cases o <;> rfl

theorem set_input {m : GuestMem} {I : ByteArray} (h : I.size = m.input.data.size) : SameLayout m { m with input := { m.input with data := I } } := by
  refine ⟨fun r => ?_, extRegionsLayoutEq_refl _⟩
  cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, h.symm, rfl⟩

theorem set_both {m : GuestMem} {I D : ByteArray} (h : I.size = m.input.data.size) (g : D.size = m.stack.data.size) : SameLayout m { m with input := { m.input with data := I }, stack := { m.stack with data := D } } := by
  refine ⟨fun r => ?_, extRegionsLayoutEq_refl _⟩
  cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, h.symm, rfl⟩ | exact ⟨rfl, g.symm, rfl⟩

theorem give_one {F : Frame} {N : Mem} {m : GuestMem} (h1 : m.input.writable = true) (h2 : m.stack.writable = true) (hs : sliceSpot {} m 0x200000010 8 = some (.flat .stack 16)) :
    ∃ g, give F {} N [(0, 0x200000010)] m = some g ∧ SameLayout m g ∧ ∀ j a, j < m.input.data.size → F.lay j = some a → g.input.data.get! j = N a := by
  unfold give
  rw [ite_eq_left (.inr h1), giveBack_one]
  generalize hI : (⟨Array.ofFn (n := m.input.data.size) fun j => match F.lay j.val with | some a => N a | none => m.input.data.get! j.val⟩ : ByteArray) = I
  have hIs : I.size = m.input.data.size := by subst hI; exact Array.size_ofFn
  rw [(set_input hIs).slice] at hs
  rw [write_len hs h2 (by unfold put64; rw [writeBytesLE_size, zeroByteArray_size])]
  refine ⟨_, rfl, set_both hIs (blitBytesSlice_size _ _ _ _ _), fun j a hj ha => ?_⟩
  subst hI
  refine (ofFn_at (fun j => match F.lay j with | some a => N a | none => m.input.data.get! j) hj).trans ?_
  rw [ha]

theorem called_facts : called.mem.input.writable = true ∧ called.mem.stack.writable = true ∧ called.mem.input.data.size = 24832 := by
  obtain ⟨D, -, hm⟩ := called_mem
  refine ⟨by rw [hm]; rfl, by rw [hm]; rfl, ?_⟩
  rw [called_input]; exact (image_size _ _).trans (first_size early)

theorem called_frames : called.frames = #[] := by decide +kernel

theorem settle_stored : settle layB stored = some fun a => if cleared layB stored a = true then 0 else stored a := by rw [settle_eq, ite_eq_left fits_stored]

/-- What `back` makes of accounts that were settled and given to the caller. -/
theorem back_of {c c' : Invocation tx} {vm : VmState} {l : Left} {N : Mem} {g : GuestMem} (h1 : settle c'.lay (c'.left l.input) = some N) (h2 : give c.frame c.cfg N c'.back vm.mem = some g) (h : UInt32) :
    ∃ x, CpiSolana.back c h vm c' l = some x ∧ x.pc = vm.pc ∧ x.cu = l.cu ∧ x.frames = vm.frames ∧ x.mem = g := by
  unfold CpiSolana.back
  rw [h1, Option.bind_some, h2]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- **The call returns**, and the caller finds the 5 in byte 72 of the data. -/
theorem returns {l : Left} (h : l.input = writeBytesLE entryB.mem.input.data 168 .b1 5) : ∃ x, CpiSolana.back (first early) INVOKE_C called (second early) l = some x ∧ x.pc = 19 ∧ x.cu = l.cu ∧ x.frames = #[] ∧
    SameLayout called.mem x.mem ∧ x.mem.input.data.get! 168 = 5 := by
  obtain ⟨g, g1, g2, g3⟩ := give_one (F := (first early).frame) (N := fun a => if cleared layB stored a = true then 0 else stored a) called_facts.1 called_facts.2.1 called_slice
  have e : settle (second early).lay ((second early).left l.input) = _ := (congrArg (settle layB) (second_left h)).trans settle_stored
  obtain ⟨x, k1, k2, k3, k4, k5⟩ := back_of (c := first early) (vm := called) e (by rw [caller_cfg]; exact g1) INVOKE_C
  refine ⟨x, k1, k2.trans called_regs.1, k3, k4.trans called_frames, by rw [k5]; exact g2, ?_⟩
  rw [k5]
  have v := g3 168 80 (by rw [called_facts.2.2]; decide) (first_lay (by decide) (by decide))
  have hc : ¬ cleared layB stored 80 = true := fun g => absurd (cleared_data g) (by decide)
  rw [ite_eq_right hc] at v
  exact v

/-! ## 8. What the caller's run reads and stores -/

theorem atCall_mem (s : VmState) : (atCall s).mem = s.mem := rfl

theorem set_stack {m : GuestMem} {D : ByteArray} (h : D.size = m.stack.data.size) : SameLayout m { m with stack := { m.stack with data := D } } := by
  refine ⟨fun r => ?_, extRegionsLayoutEq_refl _⟩
  cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, h.symm, rfl⟩

theorem caller_insns : caller.prog.insns[18]! = some (.callSyscall INVOKE_C) ∧ caller.prog.insns[19]! = some .exit ∧ caller.prog.numSlots = 20 := by decide +kernel

/-- A call that goes on, and then `exit`. -/
theorem call_exit {P : VerifiedProgram} {y : SyscallHandler} {V : SysView} {s x : VmState} {h : UInt32} (h1 : ¬ s.cu ≤ 0) (h2 : ¬ s.pc ≥ P.numSlots) (h3 : P.insns[s.pc]! = some (.callSyscall h)) (hx : y h (atCall s) = .cont x)
    (g1 : ¬ x.cu ≤ 0) (g2 : ¬ x.pc ≥ P.numSlots) (g3 : P.insns[x.pc]! = some .exit) (g4 : x.frames = #[]) :
    ∃ e, runFuel P y 3 s = .halt .ok e ∧ e.mem = x.mem ∧ (∀ p, runReads P V y 3 s p → V.rd h (atCall s) p) ∧ ∀ p, runWrites P V y 3 s p → V.wr h (atCall s) p := by
  have c1 : stepInsn P y s = .cont x := by
    have e : stepInsn P y s = (match y h (atCall s) with | .cont x => .cont x | .halt c x => .halt c { x with pc := s.pc }) := by
      simp only [stepInsn, h1, h2, h3, ↓reduceIte, Insn.slots] <;> rfl
    rw [e, hx]
  have c2 : ∃ e, stepInsn P y x = .halt .ok e ∧ e.mem = x.mem := by
    have k : ¬ x.frames.size > 0 := by rw [g4]; decide
    simp only [stepInsn, g1, g2, g3, k, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨e, c2, c3⟩ := c2
  refine ⟨e, by simp only [runFuel, c1, c2], c3, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [runReads, c1, c2, or_false] at hp
    rcases hp with ⟨-, -, k⟩ | ⟨-, -, k⟩
    · rw [h3] at k; exact k
    · rw [g3] at k; exact k.elim
  · simp only [runWrites, c1, c2, or_false] at hp
    rcases hp with ⟨-, -, k⟩ | ⟨-, -, k⟩
    · rw [h3] at k; exact k
    · rw [g3] at k; exact k.elim

theorem enough_entryB : enough entryB = 4021 := by unfold enough; rw [entryB_regs.2.1]; decide

theorem calls_it : (runtime tx).calls INVOKE_C = true := by decide

/-- The whole call. -/
theorem call_goes : ∃ x, sys 1 (first early) INVOKE_C called = .cont x ∧ x.pc = 19 ∧ x.cu = 4017 ∧ x.frames = #[] ∧ SameLayout called.mem x.mem ∧ x.mem.input.data.get! 168 = 5 := by
  obtain ⟨z, z1, z2, z3, z4, -, -⟩ := callee_run (cpi progs (runtime tx) 0 (second early)) SysView.all
  obtain ⟨x, x1, x2, x3, x4⟩ := returns (l := .of z) z4
  refine ⟨x, ?_, x2, x3.trans z3, x4⟩
  show cpi progs (runtime tx) (0 + 1) (first early) INVOKE_C called = _
  unfold cpi
  rw [ite_eq_left calls_it, show (runtime tx).ask = CpiSolana.ask from rfl, asks]
  dsimp only
  rw [enough_entryB, show progs (second early) = callee.prog from rfl, z1]
  show Runtime.settle _ _ _ _ _ (.ok (.of z)) = _
  unfold Runtime.settle
  dsimp only
  rw [ite_eq_left (show (Left.of z).r0 = 0 from z2), show (runtime tx).back = CpiSolana.back from rfl, x1]

/-- A place in the caller's input that shows account bytes from `a` on is not among the data, if `a` is not. -/
theorem held_data {A : Mem} {a k o : Nat} (h : Held (first A) a k (.flat .input (96 + o))) (ho : o < 4096) : a ≤ 8 + o := by
  obtain ⟨i, j, -, h1, h2⟩ := h
  cases h2
  have l := pos_lay (first_ok A) h1
  rw [first_lay (by omega) (by omega)] at l
  injection l with l
  omega

section
variable {γ : Type} {P : γ → VerifiedProgram} {K : Runtime γ} {R : CallView γ} {d : Nat} {c : γ} {h : UInt32} {s : VmState} {p : Spot}

/-- What a call reads, part by part. -/
theorem rd_of (hc : K.calls h = true) (g : (viewOf P K R (d + 1) c).rd h s p) :
    R.ask c h s p ∨ R.back c h s p ∨ ∃ c' v, K.ask c h s = .run c' v ∧ ∃ p', runReads (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v p' ∧ R.src c h s p' p := by
  simpa only [viewOf, hc, ↓reduceIte] using g

/-- And what it stores to. -/
theorem wr_of (hc : K.calls h = true) (g : (viewOf P K R (d + 1) c).wr h s p) : ((∃ x, K.ask c h s = .answer x) ∧ R.put c h s p) ∨
    ∃ c' v x, K.ask c h s = .run c' v ∧ runFuel (P c') (cpi P K d c') (enough v) v = .halt .ok x ∧ R.wr c h s c' (.of x) (runWrites (P c') (viewOf P K R d c') (cpi P K d c') (enough v) v) p := by
  simp only [viewOf, hc, ↓reduceIte] at g
  exact g.2
end

theorem asks' : (runtime tx).ask (first early) INVOKE_C called = .run (second early) entryB := by
  rw [show (runtime tx).ask = CpiSolana.ask from rfl]; exact asks

theorem meta_far (u o : Nat) (ho : o < 4096) : ¬ metaAt u + 32 ≤ 8 + o := by unfold metaAt; omega

/-- **Of the account's data the call reads byte 0**, which the callee reads. -/
theorem call_reads {o : Nat} (ho : o < 4096) (h : (view 1 (first early)).rd INVOKE_C called (.flat .input (96 + o))) : o = 0 := by
  replace h := rd_of calls_it h
  rcases h with h | ⟨c', v, u, -, -, h⟩ | ⟨c', v, h1, p', h2, h3⟩
  · replace h : askReads (first early) INVOKE_C called _ := h
    unfold askReads at h
    rw [called_left, caller_cfg] at h
    have ht := Quest.trace_same (rd := rdC) (ln := fun _ => 4096) (ln' := lenOf early) call fun u hu => by rw [call_lens] at hu; rw [List.mem_singleton.mp hu]; exact len_early
    rcases h with ⟨q, hq, h⟩ | ⟨u, -, h⟩ | ⟨k, hk, h⟩
    · have hq : q ∈ call.slices rdC (lenOf early) := hq
      rw [ht.1] at hq
      have g := List.all_eq_true.mp call_slices q hq
      obtain ⟨g1, r, g2, g3⟩ := h
      rw [g1, g2] at g
      cases r with
      | ext i o => obtain ⟨_, _, e⟩ := g3; cases e
      | flat r o =>
        obtain ⟨_, _, e⟩ := g3
        simp only [Spot.plus, Spot.flat.injEq] at e
        obtain ⟨rfl, -⟩ := e
        cases g
    · exact absurd (held_data h ho) (meta_far u o ho)
    · rw [call_eq] at hk
      cases hk
      rcases h with ⟨u, -, h⟩ | h | ⟨d, -, r, hr, -⟩
      · exact absurd (held_data h ho) (meta_far u.t o ho)
      · cases h.1
      · have : nativeReads tx.shape 1 [⟨0, false, true⟩] d = [] := by
          unfold nativeReads
          exact ite_eq_right fun g => absurd g.1 (by decide +kernel)
        rw [this] at hr; cases hr
  · exact absurd (held_data h ho) (meta_far u o ho)
  · rw [asks'] at h1
    cases h1
    obtain ⟨-, -, -, -, -, k, -⟩ := callee_run (cpi progs (runtime tx) 0 (second early)) (view 0 (second early))
    rw [enough_entryB] at h2
    have := k _ h2
    subst this
    obtain ⟨c', v, j', j, a, g1, g2, g3, g4, g5⟩ := h3
    rw [asks] at g1
    cases g1; cases g2; cases g5
    rw [second_lay (by decide) (by decide)] at g3
    injection g3 with g3
    have l := pos_lay (first_ok early) g4
    rw [first_lay (by omega) (by omega)] at l
    injection l with l
    omega

/-- **And it stores to byte 72.** -/
theorem call_writes {o : Nat} (ho : o < 4096) (h : (view 1 (first early)).wr INVOKE_C called (.flat .input (96 + o))) : o = 72 := by
  rcases wr_of calls_it h with ⟨⟨x, h1⟩, -⟩ | ⟨c', v, x, h1, h2, h3⟩
  · rw [asks'] at h1; cases h1
  rw [asks'] at h1
  cases h1
  obtain ⟨z, k1, -, -, k2, -, k3⟩ := callee_run (cpi progs (runtime tx) 0 (second early)) (view 0 (second early))
  rw [enough_entryB] at h2 h3
  cases (k1.symm.trans h2)
  rcases h3 with ⟨j, a, g1, -, g2, g3⟩ | ⟨q, hq, g⟩
  · cases g1
    rw [first_lay (by omega) (by omega)] at g2
    injection g2 with g2
    rcases g3 with g3 | ⟨j', g4, g5⟩
    · rw [second_left (b := (Left.of x).input) k2] at g3
      have := cleared_data g3
      omega
    · cases k3 _ g5
      have l := pos_lay (second_ok early) g4
      rw [second_lay (by decide) (by decide)] at l
      injection l with l
      omega
  · rw [List.mem_singleton.mp hq, caller_cfg] at g
    obtain ⟨-, r, g1, _, _, g2⟩ := g
    rw [called_slice] at g1
    cases g1; cases g2

/-- The caller's run from its first instruction to its last. -/
theorem caller_run : ∃ e, runFuel caller.prog (sys 1 (first early)) 20 (start early) = .halt .ok e ∧ SameLayout (start early).mem e.mem ∧ e.mem.input.data.get! 168 = 5 ∧
    (∀ o, o < 4096 → runReads caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early) (.flat .input (96 + o)) → o = 0) ∧
    ∀ o, o < 4096 → runWrites caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early) (.flat .input (96 + o)) → o = 72 := by
  obtain ⟨i1, i2, i3⟩ := caller_insns
  obtain ⟨x, x1, x2, x3, x4, x5, x6⟩ := call_goes
  obtain ⟨q1, ⟨D, q2, q3⟩, q4, q5⟩ := quiet_run 17 3 steps_quiet
  have hs : (after caller.prog (sys 1 (first early)) 17 (start early)).pc = 18 ∧ (after caller.prog (sys 1 (first early)) 17 (start early)).cu = 4983 := by decide +kernel
  have hc : called = atCall (after caller.prog (sys 1 (first early)) 17 (start early)) := by unfold called; rfl
  obtain ⟨-, hm⟩ : True ∧ called.mem = (after caller.prog (sys 1 (first early)) 17 (start early)).mem := ⟨trivial, by rw [hc]; exact atCall_mem _⟩
  generalize after caller.prog (sys 1 (first early)) 17 (start early) = s at q1 q3 q4 q5 hs hc hm
  obtain ⟨e, e1, e2, e3, e4⟩ := call_exit (P := caller.prog) (y := sys 1 (first early)) (V := view 1 (first early)) (s := s) (x := x) (h := INVOKE_C) (by rw [hs.2]; decide) (by rw [hs.1, i3]; decide) (by rw [hs.1]; exact i1)
    (by rw [← hc]; exact x1) (by rw [x3]; decide) (by rw [x2, i3]; decide) (by rw [x2]; exact i2) x4
  rw [← hc] at e3 e4
  refine ⟨e, q1.trans e1, ?_, by rw [e2]; exact x6, fun o ho h => call_reads ho (e3 _ (q4 _ _ h)), fun o ho h => ?_⟩
  · rw [e2]
    have l : SameLayout (start early).mem called.mem := by
      rw [hm, q3]
      exact set_stack q2
    exact ⟨fun r => ⟨(l.flat r).vaddr.trans (x5.flat r).vaddr, (l.flat r).size.trans (x5.flat r).size, (l.flat r).writable.trans (x5.flat r).writable⟩, extRegionsLayoutEq_trans l.ext x5.ext⟩
  · rcases q5 _ _ h with ⟨_, g⟩ | g
    · cases g
    · exact call_writes ho (e4 _ g)

/-! ## 9. The accounts, the marks and the turn -/

/-- The aligned input of the caller. The executable flags are not among the fields: `Same` says that they are the same, for they are in the frame. -/
def map : SpotAccountMap where
  numAccts := 2
  input := (serialized 8 [some (0, 4096), some (1, 0)]).filter fun s => match s.field with | .exec => false | _ => true

theorem map_input : map.input = [⟨48, 32, 0, .owner⟩, ⟨80, 8, 0, .lam⟩, ⟨88, 8, 0, .len⟩, ⟨96, 4096, 0, .data 0⟩, ⟨14480, 32, 1, .owner⟩, ⟨14512, 8, 1, .lam⟩, ⟨14520, 8, 1, .len⟩, ⟨14528, 0, 1, .data 0⟩] := rfl

/-- The accounts in the memory `M`. -/
def bankOf (M : Mem) : Bank := fun a => ⟨lamOf M a, fun j => M (metaAt a + j), lenOf M a, fun o => M (a * 2 ^ 24 + 8 + o)⟩

theorem word_byte (M : Mem) (a : Nat) {k : Nat} (hk : k < 8) : byteOf (readM M a .b8).toNat k = M (a + k) := by
  have h := readM_is M a .b8 k hk
  rw [ite_eq_left (show k < MemWidth.b8.bytes.toNat from hk)] at h
  refine Eq.trans ?_ h
  unfold byteOf Decompile.FissionCert.byteOf
  apply UInt8.toNat_inj.mp
  have e : (8 * k).toUInt64.toNat = 8 * k := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by show 8 * k < 2 ^ 64; omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  exact UInt8.toNat_ofNat'

theorem start_byte {A : Mem} {j a : Nat} (h : (first A).frame.lay j = some a) : byteAt (start A).mem (.flat .input j) = A a := by
  have e : ∀ m : GuestMem, byteAt m (.flat .input j) = m.input.data.get! j := fun _ => rfl
  have g : (start A).mem.input.data = (first A).frame.image A := by unfold start; rfl
  rw [e, g, image_get (lay_bound (first_ok A) h), h]

theorem origin_input (j : Nat) : map.origin (.flat .input j) = originIn [⟨48, 32, 0, .owner⟩, ⟨80, 8, 0, .lam⟩, ⟨88, 8, 0, .len⟩, ⟨96, 4096, 0, .data 0⟩, ⟨14480, 32, 1, .owner⟩, ⟨14512, 8, 1, .lam⟩, ⟨14520, 8, 1, .len⟩, ⟨14528, 0, 1, .data 0⟩] j := rfl

theorem shows (A : Mem) : Shows map (start A).mem (bankOf A) fun _ => false := by
  intro p _
  cases p with
  | ext i o => exact True.intro
  | flat r j =>
    cases r <;> first | exact True.intro | skip
    have at' : ∀ {s : Span}, s ∈ spansA → s.off ≤ j → j < s.off + s.len → byteAt (start A).mem (.flat .input j) = A (s.at' + (j - s.off)) := fun hs h1 h2 =>
      start_byte (lay_of (first_ok A) (by rw [first_spans]; exact hs) ⟨h1, h2⟩)
    rw [origin_input]
    simp only [originIn]
    by_cases h : 48 ≤ j ∧ j < 48 + 32
    · rw [ite_eq_left h]; exact at' (s := ⟨48, 32, metaAt 0⟩) (.head _) h.1 h.2
    rw [ite_eq_right h]
    clear h
    by_cases h : 80 ≤ j ∧ j < 80 + 8
    · rw [ite_eq_left h]; exact (at' (s := ⟨80, 8, 0⟩) (.tail _ (.head _)) h.1 h.2).trans (word_byte A _ (by show j - 80 < 8; omega)).symm
    rw [ite_eq_right h]
    clear h
    by_cases h : 88 ≤ j ∧ j < 88 + 8
    · rw [ite_eq_left h]; exact (at' (s := ⟨88, 8, metaAt 0 + 32⟩) (.tail _ (.tail _ (.head _))) h.1 h.2).trans (word_byte A _ (by show j - 88 < 8; omega)).symm
    rw [ite_eq_right h]
    clear h
    by_cases h : 96 ≤ j ∧ j < 96 + 4096
    · rw [ite_eq_left h]; exact (at' (s := ⟨96, 14336, 8⟩) (.tail _ (.tail _ (.tail _ (.head _)))) h.1 (by show j < 96 + 14336; omega)).trans (congrArg A (by show 8 + (j - 96) = 0 * 2 ^ 24 + 8 + (0 + (j - 96)); omega))
    rw [ite_eq_right h]
    clear h
    by_cases h : 14480 ≤ j ∧ j < 14480 + 32
    · rw [ite_eq_left h]; exact at' (s := ⟨14480, 32, metaAt 1⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) h.1 h.2
    rw [ite_eq_right h]
    clear h
    by_cases h : 14512 ≤ j ∧ j < 14512 + 8
    · rw [ite_eq_left h]; exact (at' (s := ⟨14512, 8, 2 ^ 24⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) h.1 h.2).trans ((congrArg A (by show 2 ^ 24 + (j - 14512) = 1 * 2 ^ 24 + (j - 14512); omega)).trans (word_byte A _ (by show j - 14512 < 8; omega)).symm)
    rw [ite_eq_right h]
    clear h
    by_cases h : 14520 ≤ j ∧ j < 14520 + 8
    · rw [ite_eq_left h]; exact (at' (s := ⟨14520, 8, metaAt 1 + 32⟩) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) h.1 h.2).trans (word_byte A _ (by show j - 14520 < 8; omega)).symm
    rw [ite_eq_right h]
    clear h
    rw [ite_eq_right (by omega)]
    exact True.intro

/-- Data that the caller's input shows is of account 0. -/
theorem origin_data {p : Spot} {a o : Nat} (h : map.origin p = .data a o) : a = 0 ∧ o < 4096 ∧ p = .flat .input (96 + o) := by
  cases p with
  | ext i o => cases h
  | flat r j =>
    cases r <;> first | (cases h; done) | skip
    have h : originIn map.input j = .data a o := h
    rw [map_input] at h
    simp only [originIn] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i g
      cases h
      dsimp only at g ⊢
      exact ⟨rfl, by omega, by congr 1; omega⟩
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · omega
    · cases h

theorem origin_acct {p : Spot} {a : Nat} (h : (map.origin p).acct = some a) : a < 2 := by
  cases p with
  | ext i o => cases h
  | flat r j =>
    cases r <;> first | (cases h; done) | skip
    have h : (originIn map.input j).acct = some a := h
    rw [map_input] at h
    simp only [originIn] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; decide)

/-- The early run read chunk 0 of account 0 and stored to chunk 1. The other transaction stored to chunk 48. -/
def words : Nat → Words
  | 0 => ⟨7, 8, false, true, true, 500, 500, chunkBit 0 6, chunkBit 3072 6, chunkBit 72 6, 6⟩
  | _ => ⟨7, 7, false, true, false, 0, 0, 0, 0, 0, 6⟩

/-- The accounts as a run that ended in `s` leaves them. -/
def seen (s : VmState) (M : Mem) : Bank := fun a => { bankOf M a with data := fun o => if a = 0 ∧ o < 4096 then s.mem.input.data.get! (96 + o) else (bankOf M a).data o }

theorem seen_leaves (s : VmState) (M : Mem) (hz : s.mem.input.data.size = 24832) : Leaves map s.mem (bankOf M) (seen s M) where
  shown p a o _ h := by
    obtain ⟨rfl, ho, rfl⟩ := origin_data h
    show (if 0 = 0 ∧ o < 4096 then _ else _) = _
    rw [ite_eq_left ⟨rfl, ho⟩]; rfl
  rest a o h := by
    show (if a = 0 ∧ o < 4096 then _ else _) = _
    by_cases g : a = 0 ∧ o < 4096
    · obtain ⟨rfl, ho⟩ := g
      have hd : map.origin (.flat .input (96 + o)) = .data 0 o := by
        show originIn map.input (96 + o) = _
        rw [map_input]
        simp only [originIn]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        show Origin.data 0 (0 + (96 + o - 96)) = _
        congr 1; omega
      exact absurd hd (h _ (by show 96 + o < s.mem.input.data.size; omega))
    · rw [ite_eq_right g]

theorem start_input (A : Mem) : (start A).mem.input.data.size = 24832 := by
  have g : (start A).mem.input.data = (first A).frame.image A := by unfold start; rfl
  rw [g]; exact (image_size _ _).trans (first_size A)

/-- A state with another input. -/
def withData (s : VmState) (I : ByteArray) : VmState := { s with mem := { s.mem with input := { s.mem.input with data := I } } }

theorem withData_alike (s : VmState) {I : ByteArray} (h : I.size = s.mem.input.data.size) : RunReads.Alike s (withData s I) := ⟨rfl, set_input h⟩
theorem withData_byte (s : VmState) (I : ByteArray) {p : Spot} (h : ∀ j, p ≠ .flat .input j) : byteAt s.mem p = byteAt (withData s I).mem p := by
  cases p with
  | ext i o => rfl
  | flat r j => cases r <;> first | rfl | exact absurd rfl (h j)

theorem start_with (A B : Mem) : start B = withData (start A) ((first B).frame.image B) := by kernel_rfl

theorem start_alike (A B : Mem) : RunReads.Alike (start A) (start B) := by
  rw [start_with A B]
  exact withData_alike _ (((image_size _ _).trans (first_size B)).trans (start_input A).symm)

/-- Another transaction changed byte 3072 of the data and nothing else. -/
theorem late_else {a : Nat} (h : a ≠ 3080) : late a = early a := ite_eq_right h

theorem header_same (a : Nat) : HdrSame (bankOf late a) (bankOf early a) := by
  have m : ∀ i, late (metaAt a + i) = early (metaAt a + i) := fun i => late_else (by unfold metaAt; omega)
  exact ⟨m, len_same fun i _ => by rw [Nat.add_assoc]; exact m _⟩

theorem lam_same (a : Nat) : lamOf late a = lamOf early a := readM_same fun i hi => late_else (by omega)

theorem data_same {a o : Nat} (h : ¬ (a = 0 ∧ o = 3072)) : (bankOf late a).data o = (bankOf early a).data o := late_else (by omega)

theorem two {a : Nat} (h : a < 2) : a = 0 ∨ a = 1 := by omega

theorem owed {R : Spot → Prop} (hR : ∀ o, o < 4096 → R (.flat .input (96 + o)) → o = 0) :
    HostOwes map words R (start early).mem (start late).mem (bankOf early) (bankOf late) (fun _ => false) fun _ => false where
  early := shows early
  turn := shows late
  named p a _ h := origin_acct h
  own p _ h := by
    by_cases hp : ∃ j, p = .flat .input j
    case neg => rw [start_with early late]; exact withData_byte _ _ fun j e => hp ⟨j, e⟩
    · obtain ⟨j, rfl⟩ := hp
      by_cases hj : j = 3168
      · subst hj; rw [origin_input] at h; simp only [originIn] at h
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h
        cases h
      · have e : ∀ m : GuestMem, byteAt m (.flat .input j) = m.input.data.get! j := fun _ => rfl
        have g : ∀ A, (start A).mem.input.data = (first A).frame.image A := fun A => by unfold start; rfl
        rw [e, e, g, g]
        by_cases hb : j < 24832
        · rw [image_get (by rw [first_size]; exact hb), image_get (by rw [first_size]; exact hb), show (first late).frame = (first early).frame from rfl]
          cases ha : (first early).frame.lay j with
          | none => rfl
          | some a =>
            refine (late_else fun ea => hj ?_).symm
            subst ea
            have k := (lay_pos (first_ok early) ha).symm.trans (lay_pos (first_ok early) (first_lay (A := early) (j := 3168) (by decide) (by decide)))
            exact Option.some.inj k
        · have z : ∀ A, ((first A).frame.image A).get! j = 0 := fun A => getElem!_neg _ j (by
            show ¬ j < ((first A).frame.image A).size
            rw [image_size, first_size]; exact hb)
          rw [z, z]
  verEq a _ h := by
    cases a with
    | zero => exact absurd h (by decide)
    | succ a =>
      refine ⟨?_, rfl⟩
      have e1 := header_same (a + 1)
      have e2 := lam_same (a + 1)
      have e3 : (bankOf late (a + 1)).data = (bankOf early (a + 1)).data := funext fun o => data_same (by omega)
      have e0 : (bankOf late (a + 1)).owner = (bankOf early (a + 1)).owner := funext e1.1
      show AcctSt.mk _ _ _ _ = AcctSt.mk _ _ _ _
      exact congr (congr (congr (congrArg AcctSt.mk e2) e0) e1.2) e3
  ovMatch a h := by
    have e : (words a).seenVer = 7 := by cases a <;> rfl
    rw [e] at h
    exact absurd h (by decide +kernel)
  hdr a _ := ⟨header_same a, rfl⟩
  lam p a k _ h := by
    have : a < 2 := origin_acct (p := p) (by rw [h]; rfl)
    rcases two this with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩
  reads p a o hp h := by
    obtain ⟨rfl, ho, rfl⟩ := origin_data h
    cases hR o ho hp
    exact ⟨rfl, by show (_ &&& _) ≠ (0 : UInt64); decide +kernel⟩
  dirty a o h := by
    by_cases g : a = 0 ∧ o = 3072
    · obtain ⟨rfl, rfl⟩ := g
      show (_ &&& _) ≠ (0 : UInt64); decide +kernel
    · exact absurd (data_same g) h

/-- **Two programs, one account of 4,096 bytes.** The caller hands it to the callee with `sol_invoke_signed_c`. The callee copies byte 0 to byte 72, and before the turn another transaction stores a 7 to byte 3072.
The run read chunk 0 and nothing else of the data, though the whole account went to the callee. So the account passes in tier 3, the run at the turn ends as the early one did, and the merged chunks are what it
leaves: the 5 of this transaction and the 7 of the other. -/
theorem two_programs :
    (words 0).tier (bankOf late 0).lam = 3 ∧ (words 1).tier (bankOf late 1).lam = 1 ∧ chunkMergeOk (words 0).writtenChunks 0 (words 0).dirtyChunks = true ∧
      (bankOf early 0).data 3072 = 0 ∧ (bankOf late 0).data 3072 = 7 ∧
      ∃ s t, runFuel caller.prog (sys 1 (first early)) 20 (start early) = .halt .ok s ∧ runFuel caller.prog (sys 1 (first late)) 20 (start late) = .halt .ok t ∧ t.regs = s.regs ∧ t.cu = s.cu ∧
        (∀ a, a < 2 → ∀ l, (mergeAccountChunks (words a).writtenChunks (words a).shift (seen s early a) (bankOf late a) l).data = (seen t late a).data) ∧
        flatAccount (commitImage map words (runWrites caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early))
          s.mem (start late).mem (seen s early) (bankOf late)) 8 = flatAccount (byteAt t.mem) 8 ∧
        (seen t late 0).data 72 = 5 ∧ (seen t late 0).data 3072 = 7 := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := caller_run
  have hz : s.mem.input.data.size = 24832 := (h2.flat .input).size.symm.trans (start_input early)
  have hW : MarksWrites map words (runWrites caller.prog (view 1 (first early)) (sys 1 (first early)) 20 (start early)) := fun p a o hp ho => by
    obtain ⟨rfl, g, rfl⟩ := origin_data ho
    cases h5 o g hp
    show (_ &&& _) ≠ (0 : UInt64); decide +kernel
  have t0 : (words 0).tier (bankOf late 0).lam = 3 := by decide +kernel
  have t1 : (words 1).tier (bankOf late 1).lam = 1 := by decide +kernel
  have ok : ∀ a, a < map.numAccts → (words a).tier (bankOf late a).lam ≠ 0 ∧ ((words a).sameVer = true ∨ chunkMergeOk (words a).writtenChunks 0 (words a).dirtyChunks = true) := fun a h => by
    rcases two h with rfl | rfl
    · exact ⟨by rw [t0]; decide, .inr (by decide +kernel)⟩
    · exact ⟨by rw [t1]; decide, .inl (by decide +kernel)⟩
  obtain ⟨t, g1, g2⟩ := cpiSolana_chunk_commit_sound tx crypto_default_sized 1 (first_same early late) 20 (start_alike early late) h2 (owed h4) hW ok h1 (seen_leaves s early hz)
  have hz' : t.mem.input.data.size = 24832 := (g1.mem.layout.flat .input).size.symm.trans hz
  have g3 := g2.data _ (seen_leaves t late hz')
  have m := g3 0 (by decide) 0
  refine ⟨t0, t1, by decide +kernel, by decide +kernel, by decide +kernel, s, t, h1, g1.ends, g1.regs, g1.cu, g3, congrArg (fun image => flatAccount image 8) g2.bytes, ?_, ?_⟩
  · rw [← m]
    show (if ((words 0).writtenChunks &&& chunkBit (72 : Nat).toUInt64 (words 0).shift) != 0 then (seen s early 0).data 72 else (bankOf late 0).data 72) = 5
    rw [ite_eq_left (by decide +kernel)]
    exact h3
  · rw [← m]
    show (if ((words 0).writtenChunks &&& chunkBit (3072 : Nat).toUInt64 (words 0).shift) != 0 then (seen s early 0).data 3072 else (bankOf late 0).data 3072) = 7
    rw [ite_eq_right (by decide +kernel)]
    decide +kernel

#trjitt_verify_axioms two_programs

end Trjitt.CpiSolanaReads.Witness
