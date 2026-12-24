-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindSound

/-!
# A merged graph that is accepted, and some that are not

A program that adds up the words of an account, as many as the first word says, keeping each on its stack for a moment, and writes the
sum over the count. Its graph has a loop, and leaves the stack alone. `loop_accepted`, `sum_run`: the check accepts it, and so the
program does what the graph gives. A graph with the wrong units, one whose sides are exchanged, one that adds a word twice, and one
that leaves the account's store out are refused.
-/

namespace Trjitt.Decompile.Kind.Witness
open Sbpf

/-- ```
0  ldxdw r2, [r1]     4  add64 r3, 8           8  add64 r2, -1
1  mov64 r0, 0        5  ldxdw r4, [r3]        9  ja 3
2  mov64 r3, r1       6  stxdw [r10-8], r4    10  stxdw [r1], r0
3  jeq r2, 0, 10      7  add64 r0, r4         11  exit
``` -/
def text : ByteArray := ⟨#[
  0x79, 0x12, 0, 0, 0, 0, 0, 0,  0xb7, 0, 0, 0, 0, 0, 0, 0,  0xbf, 0x13, 0, 0, 0, 0, 0, 0,  0x15, 0x02, 6, 0, 0, 0, 0, 0,
  0x07, 0x03, 0, 0, 8, 0, 0, 0,  0x79, 0x34, 0, 0, 0, 0, 0, 0,  0x7b, 0x4a, 0xf8, 0xff, 0, 0, 0, 0,  0x0f, 0x40, 0, 0, 0, 0, 0, 0,
  0x07, 0x02, 0, 0, 0xff, 0xff, 0xff, 0xff,  0x05, 0, 0xf9, 0xff, 0, 0, 0, 0,  0x7b, 0x01, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

def lims : Lims := { stack := 4096, heap := 0 }
/-- One call, 7: it writes a word at `r1`, for ten units, and reads nothing. -/
def spec : CallSpec := { reads := fun _ => some [], writes := fun _ => some [.fixed 1 8], args := fun _ => 1 }
def input : UInt64 := 0x400000000

/-- Where the loop meets itself: the words left, the sum, the last address and the units are the parameters. -/
def meet : KSt :=
  { pc := 3, regs := #[some (.v 1 0), some (.k input), some (.v 0 0), some (.v 2 0), none, none, none, none, none, none, some (.k 0x200001000)],
    frames := [], units := some (.v 3 0), cells := [], stale := [(0x200000ff8, 0x200001000)], bnds := [], zero := [], n := 4 }

def entry : GTree := .op (.load .b8 (.k input)) (.jump 1 #[.v 2 0, .k 0, .k input, .v 1 (0 - 3)])
def finish (units : UInt64) : GTree := .op (.store .b8 (.k input) (.v 1 0)) (.done (.v 1 0) (.v 3 units))
def again (addend : Vl) : GTree :=
  .br false .gt (.v 2 (8 - input)) (.k 0x7fffffff) .miss (.op (.load .b8 (.v 2 8)) (.op (.alu false false .add (.v 1 0) addend) (.jump 1 #[.v 0 (0 - 1), .v 5 0, .v 2 8, .v 3 (0 - 7)])))
def loop (yes no : GTree) : Graph := ⟨#[entry, .br false .eq (.v 0 0) (.k 0) yes no]⟩

def cert (G : Graph) : KCert := { graph := G, states := #[startSt prog lims, meet], fuel := 16 }
def good : Graph := loop (finish (0 - 3)) (again (.v 4 0))

theorem loop_accepted : certifyKind prog lims spec (cert good) = true := by decide +kernel

theorem units_refused : certifyKind prog lims spec (cert (loop (finish (0 - 2)) (again (.v 4 0)))) = false := by decide +kernel
theorem sides_refused : certifyKind prog lims spec (cert (loop (again (.v 4 0)) (finish (0 - 3)))) = false := by decide +kernel
theorem twice_refused : certifyKind prog lims spec (cert (loop (finish (0 - 3)) (again (.v 1 0)))) = false := by decide +kernel
theorem store_refused : certifyKind prog lims spec (cert (loop (.done (.v 1 0) (.v 3 (0 - 3))) (again (.v 4 0)))) = false := by decide +kernel
/-- Without the check of the address, the word loaded could be the one on the stack that the graph did not store. -/
theorem unchecked_refused :
    certifyKind prog lims spec (cert (loop (finish (0 - 3)) (.op (.load .b8 (.v 2 8)) (.op (.alu false false .add (.v 1 0) (.v 4 0)) (.jump 1 #[.v 0 (0 - 1), .v 5 0, .v 2 8, .v 3 (0 - 7)]))))) = false := by
  decide +kernel

/-- What a word of the stack nobody wrote is worth: `ldxdw r0, [r10-8]; exit` needs no load. -/
def blankText : ByteArray := ⟨#[0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩
theorem blankOk : (verifyProgramWithConfig .v0 blankText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def blankProg : VerifiedProgram := (verifyProgramWithConfig .v0 blankText 0 (.forVersion .v0)).toOption.get blankOk
def blankCert (r : UInt64) : KCert := { graph := ⟨#[.done (.k r) (.v 1 (0 - 2))]⟩, states := #[startSt blankProg lims], fuel := 4 }
theorem blank_accepted : certifyKind blankProg lims spec (blankCert 0) = true ∧ certifyKind blankProg lims spec (blankCert 1) = false := by decide +kernel

/-- What a fact is worth: `ldxdw r0, [r1+8]; exit`, where every run finds 42 in the word at `r1 + 8`. The answer needs no load; another answer is refused, and so is this one where
nobody promised the fact. -/
def factText : ByteArray := ⟨#[0x79, 0x10, 0x08, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩
theorem factOk : (verifyProgramWithConfig .v0 factText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def factProg : VerifiedProgram := (verifyProgramWithConfig .v0 factText 0 (.forVersion .v0)).toOption.get factOk
def told : Lims := { lims with facts := [(0x400000008, ⟨#[42, 0, 0, 0, 0, 0, 0, 0]⟩)] }
def factCert (L : Lims) (r : UInt64) : KCert := { graph := ⟨#[.done (.k r) (.v 1 (0 - 2))]⟩, states := #[startSt factProg L], fuel := 4 }
theorem fact_accepted : certifyKind factProg told spec (factCert told 42) = true ∧ certifyKind factProg told spec (factCert told 41) = false ∧
    certifyKind factProg lims spec (factCert lims 42) = false := by decide +kernel

/-! ## A run -/

def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Three words: 5, 7, 30. -/
def account : ByteArray := ⟨#[3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0]⟩

def mem : GuestMem :=
  { rodata := ⟨0x100000000, text, false⟩, stack := ⟨0x200000000, bytes 4096, true⟩, heap := ⟨0x300000000, bytes 0, true⟩, input := ⟨input, account, true⟩ }

def vm : VmState := { regs := #[0, input, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := 1000, frames := #[], mem := mem }

/-- The host of these programs: call 7 stores 99. -/
def host : SyscallHandler := fun h st =>
  if h = 7 ∧ 10 ≤ st.cu.toInt then
    match st.mem.store .b8 st.regs[1]! 99 with
    | some m => .cont { st with regs := st.regs.set! 0 0, mem := m, cu := st.cu - 10 }
    | none => .halt .accessViolation st
  else .halt .syscallAbort st

theorem host_obeys : Obeys host spec where
  direct := fun _ _ h => nomatch h
  same := by
    intro h p q q' S hsz _ hr hc h0 hd hp _ _ hM _ hq
    unfold host at hq ⊢
    rw [hc]
    split at hq
    · rename_i hh
      rw [ite_eq_left hh]
      split at hq
      · rename_i m hm
        cases hq
        rw [← hr 1 (by omega) (by omega) (Nat.le_refl 1)] at hm
        obtain ⟨m', h1, h2⟩ := hM.store_keep hm
        rw [h1]
        have g0 : ∀ (x : VmState), (x.regs.set! 0 0)[0]! = 0 := by
          intro x
          by_cases hx : 0 < x.regs.size
          · simp [hx]
          · have : x.regs = #[] := by simpa using hx
            simp [this]; rfl
        refine ⟨_, rfl, by simp [hsz], by rw [g0, g0], fun i h3 h4 => ?_, rfl, rfl, rfl, hd, hp, h2, ?_⟩
        · simp only [Array.set!_eq_setIfInBounds]
          rw [getElem!_pos _ i (by simp [hsz, h4]), getElem!_pos _ i (by omega), Array.getElem_setIfInBounds_ne (h := by omega)]
        · refine (MemRel.refl _ p.mem).store_left h1 fun i hi => ⟨.fixed 1 8, by simp, ?_⟩
          have : (MemWidth.b8.bytes).toNat = 8 := rfl
          exact ⟨Nat.le_add_right _ _, by show _ < p.regs[1]!.toNat + 8; omega⟩
      · cases hq
    · cases hq
  units := by
    intro h q q' h0 hq
    unfold host at hq
    split at hq
    · rename_i hh
      split at hq
      · cases hq
        have h1 : (10 : Int64).toInt = 10 := rfl
        have h2 := Int64.toInt_lt q.cu
        show 0 ≤ (q.cu - 10).toInt
        rw [Int64.toInt_sub, h1, Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      · cases hq
    · cases hq
  halts := by
    intro h p q c _ hq
    unfold host at hq
    split at hq
    · split at hq <;> cases hq
      exact ⟨by decide, .refl _ _⟩
    · cases hq; exact ⟨by decide, .refl _ _⟩
  fixed := by
    intro h _ _ p q _ hq ix hx
    unfold host at hq
    split at hq
    · split at hq
      · rename_i m hm
        rcases hq with hq | ⟨c, hq⟩ <;> cases hq
        exact store_fixed hm hx
      · rcases hq with hq | ⟨c, hq⟩ <;> cases hq
        rfl
    · rcases hq with hq | ⟨c, hq⟩ <;> cases hq
      rfl

theorem graph_sums : (grun .v0 host good 5 1 0 #[0, 1000] mem .empty .empty).map (fun r => (r.r0, r.units, r.mem.load .b8 input)) = some (42, 973, some 42) := by decide +kernel

theorem sizes : text.size = 96 ∧ (bytes 4096).size = 4096 ∧ (bytes 0).size = 0 ∧ account.size = 32 ∧
    (0x100000000 : UInt64).toNat = 0x100000000 ∧ (0x200000000 : UInt64).toNat = 0x200000000 ∧ (0x300000000 : UInt64).toNat = 0x300000000 ∧ input.toNat = 0x400000000 :=
  ⟨rfl, by simp [bytes, ByteArray.size], rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem none_ext (i : Nat) : (regionAt mem (.ext i)).data.size = 0 := by simp [regionAt, mem]; rfl

theorem starts : Starts prog lims vm where
  pc := by decide +kernel
  size := rfl
  regs := ⟨rfl, rfl, fun r h1 h2 => by
    match r, h1, h2 with
    | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => rfl
    | n + 10, _, h => omega, rfl⟩
  frames := rfl
  world := by
    refine ⟨?_, ?_, ⟨rfl, by simp [lims, vm, mem, bytes, ByteArray.size], rfl⟩, ⟨rfl, Nat.zero_le _, rfl⟩, rfl, fun _ _ h => (nomatch h), fun h => absurd h (by decide)⟩
    all_goals obtain ⟨s1, s2, s3, s4, a1, a2, a3, a4⟩ := sizes
    rotate_left
    · intro ix
      cases ix with
      | ext n => rw [show (regionAt vm.mem (.ext n)).data.size = 0 from none_ext n]; exact Nat.le_of_lt (UInt64.toNat_lt _)
      | flat r => cases r <;> simp only [regionAt, getRegion, vm, mem, s1, s2, s3, s4, a1, a2, a3, a4] <;> omega
    clear a3
    intro ix jx i j e hi hj
    change i < (regionAt mem ix).data.size at hi
    change j < (regionAt mem jx).data.size at hj
    change (regionAt mem ix).vaddr.toNat + i ≠ (regionAt mem jx).vaddr.toNat + j
    cases ix with
    | ext n => rw [none_ext] at hi; omega
    | flat r => cases jx with
      | ext n => rw [none_ext] at hj; omega
      | flat s => cases r <;> cases s <;> first | exact absurd rfl e | (simp only [regionAt, getRegion, mem, s1, s2, s3, s4, a1, a2, a4] at *; omega)
  facts := fun _ h => nomatch h
  zero := by
    obtain ⟨s1, s2, s3, s4, a1, a2, a3, a4⟩ := sizes
    intro a ha ix i hi he
    change i < (regionAt mem ix).data.size at hi
    change (regionAt mem ix).vaddr.toNat + i = a at he
    change (regionAt mem ix).data.get! i = 0
    simp only [OwnAddr, lims] at ha
    cases ix with
    | ext n => rw [none_ext] at hi; omega
    | flat r =>
      cases r with
      | stack =>
        simp only [regionAt, getRegion, mem] at hi ⊢
        rw [s2] at hi
        show (bytes 4096).data[i]! = 0
        rw [getElem!_pos _ i (by simpa [bytes] using hi)]
        simp [bytes]
      | rodata => simp only [regionAt, getRegion, mem, s1, a1] at *; omega
      | heap => simp only [regionAt, getRegion, mem, s3] at *; omega
      | input => simp only [regionAt, getRegion, mem, s4, a4] at *; omega

/-- **The program does it too**: with 1,000 units it ends with 42 and 973 units left. -/
theorem sum_run : ∃ k z, (∀ e, runFuel prog host (k + e) vm = .halt .ok z) ∧ z.getReg 0 = 42 ∧ z.cu.toUInt64 = 973 := by
  have h := graph_sums
  rw [Option.map_eq_some_iff] at h
  obtain ⟨out, h, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, -⟩ := e
  have hv : prog.version = .v0 := by decide +kernel
  obtain ⟨k, z, h1, h2, h3, -⟩ := certifyKind_sound host_obeys loop_accepted starts (f := 5) (n := 1) (by decide) (by decide) (by rw [hv]; exact h) (by rw [e2]; decide)
  exact ⟨k, z, h1, h2.trans e1, h3.trans e2⟩

/-! ## A call -/

/-- ```
0  mov64 r1, r10       3  stxdw [r10-16], r6    6  ldxdw r3, [r10-16]
1  add64 r1, -8        4  call 7                7  add64 r0, r3
2  mov64 r6, 5         5  ldxdw r0, [r10-8]     8  exit
``` -/
def callText : ByteArray := ⟨#[
  0xbf, 0xa1, 0, 0, 0, 0, 0, 0,  0x07, 0x01, 0, 0, 0xf8, 0xff, 0xff, 0xff,  0xb7, 0x06, 0, 0, 5, 0, 0, 0,  0x7b, 0x6a, 0xf0, 0xff, 0, 0, 0, 0,
  0x85, 0, 0, 0, 7, 0, 0, 0,  0x79, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,  0x79, 0xa3, 0xf0, 0xff, 0, 0, 0, 0,  0x0f, 0x30, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩
theorem callAccepted : (verifyProgramWithConfig .v0 callText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def callProg : VerifiedProgram := (verifyProgramWithConfig .v0 callText 0 (.forVersion .v0)).toOption.get callAccepted

/-- After the call: the 5 beside the word that it wrote is still known, though the graph never stored it. -/
def back : KSt :=
  { pc := 5, regs := #[some (.v 0 0), some (.k 0x200000ff8), none, none, none, none, some (.k 5), none, none, none, some (.k 0x200001000)],
    frames := [], units := some (.v 1 0), cells := [⟨.k 0x200000ff0, .b8, .k 5⟩], stale := [(0x200000ff0, 0x200000ff8)], bnds := [], zero := [], n := 2 }

def callGraph (kept : UInt64) : Graph :=
  ⟨#[.call 7 #[.k 0x200000ff8, .v 0 0, .k 0, .k 0, .k 0] (.v 1 (0 - 5)) 1 #[.v 2 0, .v 3 0], .op (.load .b8 (.k 0x200000ff8)) (.done (.v 2 kept) (.v 1 (0 - 4)))]⟩
def callCert (kept : UInt64) : KCert := { graph := callGraph kept, states := #[startSt callProg lims, back], fuel := 16 }

theorem call_accepted : certifyKind callProg lims spec (callCert 5) = true := by decide +kernel
theorem kept_refused : certifyKind callProg lims spec (callCert 6) = false := by decide +kernel
/-- If the call may read the stack, the word that the graph left out has to be there. -/
theorem reads_refused : certifyKind callProg lims { spec with reads := fun _ => none } (callCert 5) = false := by decide +kernel
/-- If it may write anywhere, the 5 is not known afterwards. -/
theorem writes_refused : certifyKind callProg lims { spec with writes := fun _ => none } (callCert 5) = false := by decide +kernel
theorem call_runs : (grun .v0 host (callGraph 5) 5 2 0 #[0, 1000] mem .empty .empty).map (fun r => (r.r0, r.units)) = some (104, 981) := by decide +kernel

/-! ## One body for two callers -/

/-- ```
0  mov64 r1, r2     3  callx r6 (5)     5  add64 r1, r1     8  exit
1  call 5           4  exit             6  stxdw [r10-8], r1
2  mov64 r1, r0                         7  ldxw r0, [r10-8]
```
after `lddw r6` for the target. -/
def twiceText : ByteArray := ⟨#[
  0x18, 0x06, 0, 0, 0x38, 0, 0, 0,  0, 0, 0, 0, 1, 0, 0, 0,  0xbf, 0x21, 0, 0, 0, 0, 0, 0,  0x85, 0x10, 0, 0, 3, 0, 0, 0,  0xbf, 0x01, 0, 0, 0, 0, 0, 0,
  0x8d, 0, 0, 0, 6, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0,  0x0f, 0x11, 0, 0, 0, 0, 0, 0,  0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,  0x61, 0xa0, 0xf8, 0xff, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩
theorem twiceAccepted : (verifyProgramWithConfig .v0 twiceText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def twiceProg : VerifiedProgram := (verifyProgramWithConfig .v0 twiceText 0 (.forVersion .v0)).toOption.get twiceAccepted

def deep : Lims := { stack := 8192, heap := 0 }

/-- The function: its argument, the units and where it returns to are the parameters. -/
def body : KSt :=
  { pc := 7, regs := #[none, some (.v 0 0), none, none, none, none, some (.k 0x100000038), none, none, none, some (.k 0x200002000)],
    frames := [⟨.v 2 0, some (.k 0x100000038), none, none, none, 0x200001000⟩], units := some (.v 1 0), cells := [], stale := [(0x200001ff8, 0x200002000)], bnds := [], zero := [], n := 3 }

/-- Doubled, and the low half of it; then the question who called. -/
def bodyTree (second : UInt64) : GTree :=
  .op (.alu false false .add (.v 0 0) (.v 0 0)) (.op (.alu true true .mov (.k 0) (.v 3 0))
    (.br false .eq (.v 2 0) (.k 4) (.jump 1 #[.v 4 0, .v 1 (0 - 6), .k 6]) (.br false .eq (.v 2 0) (.k second) (.done (.v 4 0) (.v 1 (0 - 5))) .miss)))
def twiceCert (second : UInt64) : KCert := { graph := ⟨#[.jump 1 #[.v 0 0, .v 1 (0 - 3), .k 4], bodyTree second]⟩, states := #[startSt twiceProg deep, body], fuel := 16 }

/-- A call and a `callx` of one function: one node for both. -/
theorem twice_accepted : certifyKind twiceProg deep spec (twiceCert 6) = true := by decide +kernel
theorem return_refused : certifyKind twiceProg deep spec (twiceCert 5) = false := by decide +kernel
theorem twice_runs : (grun .v0 host (twiceCert 6).graph 5 1 0 #[0x80000005, 1000] mem .empty .empty).map (fun r => (r.r0, r.units)) = some (20, 986) := by decide +kernel

end Trjitt.Decompile.Kind.Witness

#trjitt_verify_axioms Trjitt.Decompile.Kind.Witness.sum_run
#trjitt_verify_axioms Trjitt.Decompile.Kind.Witness.call_accepted
#trjitt_verify_axioms Trjitt.Decompile.Kind.Witness.twice_accepted
