-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiNative

/-!
# Two programs and a runtime

The programs and the runtime of `Trjitt.CpiWitness`, and what the reference interpreter computes for them. The callee has the runtime write 35 into an account and
returns the same byte. The caller calls it, adds the byte it returned to the one it now finds in the account, takes 70 away and ends with that as its result, so it
succeeds only if both came back. `runtime_wf`, `starts`: the runtime keeps to what native code needs of one.
-/

namespace Trjitt.CpiWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved Trjitt.Cpi Trjitt.CpiNative

set_option autoImplicit false

/-! ## The programs -/

/-- `call 0xa22b9c85; call 0x3333; mov64 r6, r0; call 0x4444; add64 r0, r6; add64 r0, -70; exit` -/
def callerText : ByteArray := ⟨#[
  0x85, 0, 0, 0, 0x85, 0x9c, 0x2b, 0xa2,
  0x85, 0, 0, 0, 0x33, 0x33, 0, 0,
  0xbf, 0x06, 0, 0, 0, 0, 0, 0,
  0x85, 0, 0, 0, 0x44, 0x44, 0, 0,
  0x0f, 0x60, 0, 0, 0, 0, 0, 0,
  0x07, 0x00, 0, 0, 0xba, 0xff, 0xff, 0xff,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

/-- `mov64 r1, 35; call 0x1111; call 0x2222; mov64 r0, 0; exit` -/
def calleeText : ByteArray := ⟨#[
  0xb7, 0x01, 0, 0, 35, 0, 0, 0,
  0x85, 0, 0, 0, 0x11, 0x11, 0, 0,
  0x85, 0, 0, 0, 0x22, 0x22, 0, 0,
  0xb7, 0x00, 0, 0, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

/-- One frame of 16 bytes, so that the kernel has no large stack to look at. -/
def config : AgaveConfig := { maxCallDepth := 1, stackFrameSize := 16 }

theorem ok_get (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true) : x = .ok (x.toOption.get h) := by
  cases x with
  | ok p => rfl
  | error e => cases h

theorem caller_accepted : (verifyProgramWithConfig .v0 callerText 0 config).toOption.isSome = true := by decide +kernel
theorem callee_accepted : (verifyProgramWithConfig .v0 calleeText 0 config).toOption.isSome = true := by decide +kernel

def caller : Text := ⟨.v0, config, callerText, 0, _, ok_get _ caller_accepted, ⟨rfl, by decide, by decide, by decide⟩, by decide +kernel⟩
def callee : Text := ⟨.v0, config, calleeText, 0, _, ok_get _ callee_accepted, ⟨rfl, by decide, by decide, by decide⟩, by decide +kernel⟩

/-- Invocation `true` is the callee's. -/
def programs : Bool → CpiNative.Program
  | false => ⟨caller, .full, #[]⟩
  | true => ⟨callee, .full, #[]⟩

/-! ## The runtime -/

/-- The first byte of the first account, if that may be written. -/
def poke (m : GuestMem) (v : UInt8) : GuestMem :=
  if m.extRegions.size = 1 ∧ (m.extRegions[0]!).writable = true then
    { m with extRegions := m.extRegions.set! 0 { m.extRegions[0]! with data := (m.extRegions[0]!).data.set! 0 v } }
  else m

/-- The runtime's own syscalls: write the low byte of `r1` to the account, return it, read the account's first byte, read the first byte that was returned. -/
def own : SyscallHandler := fun h vm =>
  if h = 0x1111 then .cont { vm with mem := poke vm.mem (vm.getReg 1).toUInt8 }
  else if h = 0x2222 then .cont { vm with returnData := ⟨#[(vm.getReg 1).toUInt8]⟩, returnProgramId := ⟨#[9]⟩ }
  else if h = 0x3333 then .cont { vm with regs := vm.regs.set! 0 ((vm.mem.extRegions[0]!).data.get! 0).toUInt64 }
  else if h = 0x4444 then .cont { vm with regs := vm.regs.set! 0 (vm.returnData.get! 0).toUInt64 }
  else .halt .syscallAbort vm

/-- An account of eight bytes at `0x500000000`, and nothing else that is not zero. -/
def memory (account : ByteArray) : GuestMem :=
  { canonicalStackGuestMem .v0 16 with extRegions := #[{ vaddr := 0x500000000, data := account, writable := true }] }

def start (cu : Int64) (account : ByteArray) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000010], pc := 0, cu := cu, frames := #[], mem := memory account }

/-- A call costs 1,000 units and hands the caller's account on. The callee's bytes of it, its return data and its units come back. -/
def runtime : Runtime Bool where
  calls h := h == 0xa22b9c85
  ask _ _ vm :=
    if 1000 ≤ vm.cu.toInt ∧ vm.mem.extRegions.size = 1 ∧ (vm.mem.extRegions[0]!).data.size = 8 ∧ (vm.mem.extRegions[0]!).writable = true then
      .run true (start (vm.cu - 1000) (vm.mem.extRegions[0]!).data)
    else .refuse vm.cu
  back _ _ vm _ l :=
    if l.accounts.size = 1 ∧ (l.accounts[0]!).size = 8 ∧ l.cu.toInt ≤ vm.cu.toInt then
      some { vm with
        regs := vm.regs.set! 0 0, cu := l.cu, returnData := l.ret.1, returnProgramId := l.ret.2
        mem := { vm.mem with extRegions := vm.mem.extRegions.set! 0 { vm.mem.extRegions[0]! with data := l.accounts[0]! } } }
    else none
  base _ _ := own

/-! ### It keeps to what native code needs -/

theorem set_same {a b : Array UInt64} (ha : 11 ≤ a.size) (hb : 11 ≤ b.size) (h : ∀ i, i < 11 → a[i]! = b[i]!) (v : UInt64) :
    ∀ i, i < 11 → (a.set! 0 v)[i]! = (b.set! 0 v)[i]! := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [getElem_bang_set_bang_self a 0 v (by omega), getElem_bang_set_bang_self b 0 v (by omega)]
  · rw [getElem_bang_set_bang_ne a 0 i v (by omega), getElem_bang_set_bang_ne b 0 i v (by omega)]; exact h i hi

theorem regions_one {rs : Array MemRegion} (h : rs.size = 1) (r : MemRegion) : (rs.set! 0 r).size = 1 ∧ (rs.set! 0 r)[0]! = r := by
  constructor
  · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h
  · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ 0 (by rw [Array.size_setIfInBounds]; omega), Array.getElem_setIfInBounds_self]

theorem poke_writes (m : GuestMem) (v : UInt8) : MemWrites m (poke m v) := by
  unfold poke
  split
  · rename_i a
    obtain ⟨r1, r2⟩ := regions_one a.1 { m.extRegions[0]! with data := (m.extRegions[0]!).data.set! 0 v }
    refine ⟨fun rid => by cases rid <;> exact .refl _, rfl, r1.trans a.1.symm, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    show RegionWrites _ (m.extRegions.set! 0 _)[0]!
    rw [r2]
    exact ⟨rfl, rfl, Trjitt.Tactics.FrameSpec.CodeBuf.byteArray_size_set! _ _ _, fun hw => by rw [a.2] at hw; cases hw⟩
  · exact .refl _

theorem poke_same {m n : GuestMem} (h : SameMem m n) (v : UInt8) : SameMem (poke m v) (poke n v) := by
  unfold poke
  rw [h.ext]
  split
  · exact ⟨h.rodata, h.stack, h.heap, h.input, rfl⟩
  · exact h

/-- What each syscall does. -/
theorem own_kept (h : UInt32) (vm : VmState) :
    match own h vm with
    | .cont vm' => Kept vm vm' ∧ vm'.cu = vm.cu
    | .halt code vm' => code = .syscallAbort ∧ vm' = vm := by
  unfold own
  by_cases h1 : h = 0x1111
  · rw [ite_eq_left h1]; exact ⟨⟨rfl, rfl, rfl, rfl, poke_writes _ _⟩, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : h = 0x2222
  · rw [ite_eq_left h2]; exact ⟨⟨rfl, rfl, rfl, rfl, .refl _⟩, rfl⟩
  rw [ite_eq_right h2]
  by_cases h3 : h = 0x3333
  · rw [ite_eq_left h3]; exact ⟨⟨array_set_bang_size .., getElem_bang_set_bang_ne _ 0 10 _ (by decide), rfl, rfl, .refl _⟩, rfl⟩
  rw [ite_eq_right h3]
  by_cases h4 : h = 0x4444
  · rw [ite_eq_left h4]; exact ⟨⟨array_set_bang_size .., getElem_bang_set_bang_ne _ 0 10 _ (by decide), rfl, rfl, .refl _⟩, rfl⟩
  rw [ite_eq_right h4]; exact ⟨rfl, rfl⟩

theorem own_target : TargetSyscallWf own := by
  refine ⟨fun h vm vm' hr e => ?_, fun {h vm vm'} e => ?_, fun {h vm code vm'} _ e => ?_, fun {h vm vm'} _ e => ?_, fun {h vm vm'} e => ?_, fun {h vm vm'} e hu => ?_⟩ <;>
    have k := own_kept h vm <;> rw [e] at k
  · exact ⟨by unfold RegsWf; rw [k.1.size]; exact hr, k.1.pc, k.1.frames⟩
  · exact k.1.fp
  · rw [k.2]
  · show vm'.mem.rodata.vaddr = _; rw [k.1.mem.rodata]
  · exact ⟨(k.1.mem.flat .stack).vaddr, (k.1.mem.flat .stack).size, (k.1.mem.flat .stack).writable⟩
  · unfold UnitsOk; rw [k.2]; exact hu

theorem own_memory : MemorySyscalls own where
  writes h vm _ := by
    have k := own_kept h vm
    revert k
    cases own h vm with
    | cont vm' => exact fun k => k.1.mem
    | halt code vm' => rintro ⟨rfl, rfl⟩; exact ⟨by decide, .refl _⟩
  visible h a b ha hb s h1 h2 := by
    have r1 : a.getReg 1 = b.getReg 1 := s.regs 1 (by decide)
    unfold own
    rw [r1, h1, s.mem.ext]
    split
    · exact ⟨⟨s.regs, s.cu, poke_same s.mem _⟩, rfl, h2⟩
    split
    · exact ⟨⟨s.regs, s.cu, s.mem⟩, rfl, rfl⟩
    split
    · exact ⟨⟨set_same ha hb s.regs _, s.cu, s.mem⟩, rfl, h2⟩
    split
    · exact ⟨⟨set_same ha hb s.regs _, s.cu, s.mem⟩, rfl, h2⟩
    · exact ⟨rfl, s⟩

theorem own_units : SyscallsMetered own ∧ SyscallsBroke own := by
  constructor <;> intro h vm vm' e <;> have k := own_kept h vm <;> rw [e] at k
  · rw [k.2]; exact Int.le_refl _
  · cases k.1

theorem runtime_wf : runtime.Wf where
  base _ _ := own_target
  baseMem _ _ := own_memory
  baseUnits _ _ := own_units.1
  baseBroke _ _ := own_units.2
  answer e := by
    unfold runtime at e; dsimp only at e
    split at e <;> cases e
  run e := by
    unfold runtime at e; dsimp only at e
    split at e
    · rename_i h
      cases e
      refine ⟨by show 11 ≤ 11; omega, ?_⟩
      show (_ - 1000 : Int64).toInt ≤ _ ∧ (_ → 0 ≤ (_ - 1000 : Int64).toInt)
      have h1 := h.1
      rw [show (1000 : Int64) = Int64.ofInt ((1000 : Nat) : Int) from rfl, ReturnData.sub_le h.1]
      show _ - (1000 : Int) ≤ _ ∧ (_ → 0 ≤ _ - (1000 : Int))
      exact ⟨by omega, fun _ => by omega⟩
    · cases e
  back {c h vm c' v l vm'} e k := by
    unfold runtime at e k; dsimp only at e k
    split at e
    · rename_i a
      split at k
      · rename_i b
        cases k
        obtain ⟨r1, r2⟩ := regions_one a.2.1 { vm.mem.extRegions[0]! with data := l.accounts[0]! }
        refine ⟨⟨array_set_bang_size .., getElem_bang_set_bang_ne _ 0 10 _ (by decide), rfl, rfl,
          ⟨fun rid => by cases rid <;> exact .refl _, rfl, r1.trans a.2.1.symm, fun i hi => ?_⟩⟩, Int.le_refl _, id⟩
        obtain rfl : i = 0 := by omega
        show RegionWrites _ (vm.mem.extRegions.set! 0 _)[0]!
        rw [r2]
        exact ⟨rfl, rfl, b.2.1.trans a.2.2.1.symm, fun hw => by rw [a.2.2.2] at hw; cases hw⟩
      · cases k
    · cases e
  askAlike {c h a b} _ _ s := by
    unfold runtime; dsimp only
    rw [s.guest.cu, s.guest.mem.ext]
    split
    · exact ⟨rfl, rfl⟩
    · exact rfl
  backAlike {c h a b c' v l} ha hb s _ := by
    unfold runtime; dsimp only
    rw [s.guest.cu, s.guest.mem.ext]
    by_cases k : l.accounts.size = 1 ∧ (l.accounts[0]!).size = 8 ∧ l.cu.toInt ≤ b.cu.toInt
    · rw [ite_eq_left k, ite_eq_left k]
      exact ⟨⟨set_same ha hb s.guest.regs 0, rfl, ⟨s.guest.mem.rodata, s.guest.mem.stack, s.guest.mem.heap, s.guest.mem.input, rfl⟩⟩, rfl, rfl⟩
    · rw [ite_eq_right k, ite_eq_right k]; trivial

/-! ### What it starts a program on -/

theorem stack_ok {cu : Int64} {d : ByteArray} : Trjitt.Backend.X64ProgramSim.StackOk .v0 config (start cu d) :=
  ⟨rfl, by show (start cu d).mem.stack.data.size < 2 ^ 32; rw [show (start cu d).mem.stack.data.size = 16 from canonicalStackGuestMem_stack_size .v0 16]; decide,
    by rw [show (start cu d).mem.stack.data.size = 16 from canonicalStackGuestMem_stack_size .v0 16]; rw [show (start cu d).getReg 10 = 0x200000010 from rfl]; constructor <;> decide⟩

theorem tx_memory {d : ByteArray} (hd : d.size = 8) : Trjitt.Backend.TxMem .v0 (memory d) := by
  have hz : (memory d).stack.data.size = 16 := canonicalStackGuestMem_stack_size .v0 16
  have he : (memory d).extRegions.size = 1 := rfl
  have one : ∀ {i}, i < (memory d).extRegions.size → i = 0 := fun h => by omega
  have h0 : ((memory d).extRegions[0]!).data.size = 8 := hd
  refine { rodata := fun h => absurd h (by decide), low := ?_, ro := rfl, stack := rfl, heap := rfl, input := rfl, size := fun rid => ?_, count := by omega
           extLen := fun i hi => ?_, sorted := fun i j h1 h2 => ?_, nowrap := fun i hi => ?_, apart := fun i hi rid => ?_ }
  · show (0x100000000 : UInt64).toNat + 0 ≤ _; decide
  · cases rid with
    | stack => show (memory d).stack.data.size ≤ _; omega
    | _ => exact Nat.zero_le _
  · obtain rfl := one hi; omega
  · have := one h2; omega
  · obtain rfl := one hi; rw [h0]; show (0x500000000 : UInt64).toNat + 8 ≤ _; decide
  · obtain rfl := one hi
    unfold Trjitt.Backend.X64HostOracle.guestDisjoint
    right
    cases rid with
    | stack => show (0x200000000 : UInt64).toNat + (memory d).stack.data.size ≤ (0x500000000 : UInt64).toNat; rw [hz]; decide
    | rodata => show (0x100000000 : UInt64).toNat + 0 ≤ (0x500000000 : UInt64).toNat; decide
    | heap => show (0x300000000 : UInt64).toNat + 0 ≤ (0x500000000 : UInt64).toNat; decide
    | input => show (0x400000000 : UInt64).toNat + 0 ≤ (0x500000000 : UInt64).toNat; decide

theorem entries : caller.prog.entryPc = 0 ∧ callee.prog.entryPc = 0 := by decide +kernel

theorem begins (c : Bool) {cu : Int64} {d : ByteArray} (hd : d.size = 8) : Begins (programs c).text (start cu d) := by
  cases c
  · exact ⟨⟨by show 11 ≤ 11; omega, entries.1.symm, rfl⟩, tx_memory hd, stack_ok⟩
  · exact ⟨⟨by show 11 ≤ 11; omega, entries.2.symm, rfl⟩, tx_memory hd, stack_ok⟩

theorem starts : Starts programs runtime := fun {c h vm c' v} e => by
  unfold runtime at e; dsimp only at e
  split at e
  · rename_i a; cases e; exact begins true a.2.2.1
  · cases e

/-! ## The run -/

/-- The account the caller finds. -/
def before : ByteArray := ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩

/-- `u` units are left, the result is 0, 35 is in the account's first byte and was returned. -/
def Done (u : Int64) (l : Left) : Prop := l.r0 = 0 ∧ l.cu = u ∧ l.accounts = #[⟨#[35, 2, 3, 4, 5, 6, 7, 8]⟩] ∧ l.ret.1 = ⟨#[35]⟩

instance (u : Int64) (l : Left) : Decidable (Done u l) := by unfold Done; infer_instance

def doneB (u : Int64) : StepOutcome → Bool
  | .halt .ok vm => decide (Done u (.of vm))
  | _ => false

def abortedB : StepOutcome → Bool
  | .halt .syscallAbort _ => true
  | _ => false

theorem guest_done : doneB 988 (runFuel caller.prog (cpi (progs programs) runtime 1 false) 2001 (start 2000 before)) = true := by decide +kernel

/-- **What the interpreter computes** where calls may go one level deep. -/
theorem guest_run : ∃ vm, runFuel caller.prog (cpi (progs programs) runtime 1 false) 2001 (start 2000 before) = .halt .ok vm ∧ Done 988 (.of vm) := by
  have h := guest_done
  cases e : runFuel caller.prog (cpi (progs programs) runtime 1 false) 2001 (start 2000 before) with
  | cont => rw [e] at h; cases h
  | halt code vm => rw [e] at h; cases code <;> first | (cases h; done) | exact ⟨vm, rfl, of_decide_eq_true h⟩

/-- Where they may go no level deeper, the caller ends at the call. -/
theorem no_deeper : abortedB (runFuel caller.prog (cpi (progs programs) runtime 0 false) 2001 (start 2000 before)) = true := by decide +kernel

theorem units : (start 2000 before).cu.toInt < (2001 : Nat) := by decide

#trjitt_verify_axioms runtime_wf
#trjitt_verify_axioms starts
#trjitt_verify_axioms guest_run
#trjitt_verify_axioms no_deeper

end Trjitt.CpiWitness
