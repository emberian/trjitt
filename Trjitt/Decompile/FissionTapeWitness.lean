import Trjitt.Decompile.FissionTapeSound

/-!
# Tapes that are refused, and why they have to be

A program that adds one to an account's word if the word is at least 5, and returns 1 if it is
not. `tape` is what a recording at 10 gives. The three others differ from it in one operation
each, and for each of them there is a state of the account where it does something else than the
program does. `certifyFissionTape_sound` then says the check refuses them, whatever hints come
with them.

* `honest_builtin`: the built-in handler is one the theorem speaks of.
* `no_guard_refused`: without the guard, the tape adds one to 3.
* `bad_store_refused`: the store is of another value.
* `bad_window_refused`: the store is at a computed place, and the range that bounds it lets it
  leave the word.
-/

namespace Trjitt.Decompile.FissionCert.Witness
open Sbpf SvmSyscalls Trjitt.Decompile.FissionCert

/-- The built-in handler is honest on every accounts' memory whose clock its table serves. -/
theorem honest_builtin (P : Prog) (M : Mem) (b : ByteArray) (hb : b.size = 40) (hM : ∀ j, j < 40 → b.get! j = M (clockAt + j)) :
    Honest P M (solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b)] }) :=
  ⟨_, _, Sym.sys_ok_builtin_on sysKeys { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b)] } rfl, b, by
    simp [SysvarTable.find], hb, hM⟩

def insns : Array (Option Insn) := #[
  some (.ldx .b8 2 1 0),          -- 0: r2 = the word
  some (.jcc64Imm .lt 2 4 5),     -- 1: below 5: go to 6
  some (.alu64Imm .add 2 1),      -- 2
  some (.stx .b8 1 2 0),          -- 3: the word := r2
  some (.alu64Imm .mov 0 0),      -- 4: r0 = 0
  some .exit,                     -- 5
  some (.alu64Imm .mov 0 1),      -- 6: r0 = 1
  some .exit ]                    -- 7

def prog : Prog :=
  { p := { version := .v0, entryPc := 0, numSlots := 8, insns := insns, isLeader := #[], blocks := #[], pcToBlock := #[] }
    ro := ByteArray.empty, roVaddr := 0x100000000 }

/-- The input image is the word: bytes 8 to 15 of account 0. -/
def frame : Frame :=
  { prog := 0, regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], stack := 0, heap := 0
    base := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, spans := #[⟨0, 8, 8⟩], gap := 0 }

/-- The memory in which the word is `v`. -/
def mem (v : UInt8) : Mem := fun a => if a = 8 then v else 0

/-- The recording's constants: 5, 1, the units. The operations' values are numbered from 3 on. -/
def tapeOf (ops : Array FissionOp) : FissionTape := { consts := #[5, 1, 6], ops := ops, calls := #[], ros := #[] }

def certOf (ops : Array FissionOp) (wins : Array WinHint) (limit : Nat) (code : UInt64) : Cert :=
  { tape := tapeOf ops, frames := #[frame], wins := wins, limit := limit, start := 1000, code := code }

def tape : Array FissionOp := #[.load .b8 8, .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .store .b8 6 8, .out 2 0]
def noGuard : Array FissionOp := #[.load .b8 8, .bin .ltu 3 0, .nop, .bin .add 3 1, .store .b8 6 8, .out 2 0]
def badStore : Array FissionOp := #[.load .b8 8, .bin .ltu 3 0, .guard 4 false, .bin .add 3 0, .store .b8 6 8, .out 2 0]
/-- The store is `v - 5` past the word, for a `v` from 6 to 11. -/
def badWindow : Array FissionOp :=
  #[.load .b8 8, .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .bin .sub 3 0, .range 7 1 0, .storex .b8 6 8 8, .out 2 0]

/-- How the program ends on the word `v`: its result, and the word it leaves. -/
def ending (v : UInt8) : Option (UInt64 × UInt8) :=
  match runFrames (fun P => solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, zeroByteArray 40)] }) #[prog] 1000 0 [frame]
      (mem v) (Int64.ofInt (1000 : Nat)) with
  | some (.done M _) => some (0, M 8)
  | some (.failed _ r _) => some (r, v)
  | none => none

/-- The word the tape leaves of `v`. -/
def leaves (ops : Array FissionOp) (v : UInt8) : Option UInt8 := (evalTape #[prog] (tapeOf ops) (mem v)).map fun q => q.1 8

/-- A tape that leaves another word than the program is refused. -/
theorem refused {ops : Array FissionOp} {v x y : UInt8} {r : UInt64} (ht : leaves ops v = some x) (hp : ending v = some (r, y)) (hxy : x ≠ y)
    (wins : Array WinHint) (limit : Nat) (code : UInt64) : certifyFissionTape #[prog] (certOf ops wins limit code) = false := by
  cases hc : certifyFissionTape #[prog] (certOf ops wins limit code) with
  | false => rfl
  | true =>
    exfalso
    unfold leaves at ht
    rw [Option.map_eq_some_iff] at ht
    obtain ⟨⟨M', u⟩, he, hx⟩ := ht
    dsimp only at hx
    obtain ⟨-, h⟩ := certifyFissionTape_sound hc (sys := fun P => solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, zeroByteArray 40)] })
      (M := mem v) (fun P _ => honest_builtin P _ _ (zeroByteArray_size _) fun j hj => by
        rw [ArenaSlabs.zeroByteArray_get!]
        have : clockAt + j ≠ 8 := by unfold clockAt; omega
        simp [mem, this]) he (fuel := 1000) (Nat.le_refl _)
    unfold ending at hp
    rcases h with h | ⟨h, rfl, -⟩
    · change runFrames _ #[prog] 1000 0 [frame] (mem v) (Int64.ofInt (1000 : Nat)) = _ at h
      rw [h] at hp
      cases hp
      exact hxy hx.symm
    · change runFrames _ #[prog] 1000 0 [frame] (mem v) (Int64.ofInt (1000 : Nat)) = _ at h
      rw [h] at hp
      cases hp
      exact hxy (by rw [← hx]; rfl)

/-- The recording's own tape does what the program does at 10, and at 200; at 3 its guard fails. -/
theorem tape_follows : leaves tape 10 = some 11 ∧ ending 10 = some (0, 11) ∧ leaves tape 200 = some 201 ∧ ending 200 = some (0, 201) ∧
    leaves tape 3 = none ∧ ending 3 = some (1, 3) := by decide +kernel

/-- Without its guard the tape adds one to 3, which the program leaves alone. -/
theorem no_guard_refused : ∀ wins limit code, certifyFissionTape #[prog] (certOf noGuard wins limit code) = false :=
  refused (v := 3) (x := 4) (y := 3) (r := 1) (by decide +kernel) (by decide +kernel) (by decide)

/-- A store of the word plus 5, where the program adds 1. -/
theorem bad_store_refused : ∀ wins limit code, certifyFissionTape #[prog] (certOf badStore wins limit code) = false :=
  refused (v := 10) (x := 15) (y := 11) (r := 0) (by decide +kernel) (by decide +kernel) (by decide)

/-- A range that lets the store leave the word the program writes. -/
theorem bad_window_refused : ∀ wins limit code, certifyFissionTape #[prog] (certOf badWindow wins limit code) = false :=
  refused (v := 6) (x := 6) (y := 7) (r := 0) (by decide +kernel) (by decide +kernel) (by decide)

-- The recording's own tape is accepted.
#guard certifyFissionTape #[prog] (certOf tape #[] 1000 0)
#guard certifyFissionTape #[prog] (certOf badWindow #[] 1000 0) = false

#trjitt_verify_axioms certifyFissionTape_sound
#trjitt_verify_axioms certifyWords_sound
#trjitt_verify_axioms honest_builtin
#trjitt_verify_axioms no_guard_refused
#trjitt_verify_axioms bad_store_refused
#trjitt_verify_axioms bad_window_refused

end Trjitt.Decompile.FissionCert.Witness
