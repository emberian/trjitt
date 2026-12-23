import Trjitt.Decompile.FissionSha
import Trjitt.Decompile.FissionTapeSound

/-!
# The theorem's hypotheses can be met, and tapes that are refused

`tests/FissionWitness.lean` runs the check on the recordings that the last three theorems start from.

* `honest_builtin`: the built-in system calls are ones the theorem speaks of.
* A program that adds one to an account's word if the word is at least 5, and returns 1 if it is not. `tape`
  is what a recording at 10 gives, `low` a recording at 3. The three others differ from `tape` in one
  operation each. For each of them there is a state on which it says something else than one of the two; so it
  is not certified when they are, whatever windows come with it (`no_guard_refused`, `bad_store_refused`,
  `bad_window_refused`).
-/

namespace Trjitt.Decompile.FissionCert.Witness
open Sbpf SvmSyscalls Trjitt.Decompile.FissionCert
set_option linter.unusedSimpArgs false

theorem set_builtin (c : SyscallCfg) : SetOk c.vm (solanaBuiltinSyscallHandler c) := by
  intro t hc hcost hmax b hb
  obtain ⟨s1, hs1⟩ := Sym.consume_isSome hc hcost
  obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
  have e : solanaBuiltinSyscallHandler c SYS_SOL_SET_RETURN_DATA t =
      match consumeCu t (t.getReg 2 / 250 + 100) with
      | none => .halt .outOfCompute { t with cu := -1 }
      | some st1 =>
        if t.getReg 2 > MAX_RETURN_DATA then .halt .syscallAbort st1
        else match readGuestSlice c.vm st1.mem (t.getReg 1) (t.getReg 2) with
          | none => .halt .accessViolation st1
          | some payload => .cont ({ st1 with returnData := payload, returnProgramId := if st1.returnProgramId.size == 32 then st1.returnProgramId else zeroPubkey32 }.setReg 0 0) := rfl
  have hm : s1.mem = t.mem := by rw [e1]
  refine ⟨{ s1 with returnData := b, returnProgramId := if s1.returnProgramId.size == 32 then s1.returnProgramId else zeroPubkey32 }.setReg 0 0,
    by rw [e, hs1]; dsimp only; rw [if_neg (UInt64.not_lt.mpr hmax), hm, hb], ?_, e3⟩
  rw [e1]
  rfl

theorem get_builtin (c : SyscallCfg) : GetOk c.vm (solanaBuiltinSyscallHandler c) := by
  intro t hc hsz
  have e : solanaBuiltinSyscallHandler c SYS_SOL_GET_RETURN_DATA t =
      match consumeCu t 100 with
      | none => .halt .outOfCompute { t with cu := -1 }
      | some st1 =>
        let avail : UInt64 := st1.returnData.size.toUInt64
        let copyLen : UInt64 := if avail < t.getReg 2 then avail else t.getReg 2
        if copyLen == 0 then .cont (st1.setReg 0 avail)
        else match consumeCu st1 ((copyLen + 32) / 250) with
          | none => .halt .outOfCompute { st1 with cu := -1 }
          | some st2 =>
            match blitGuestSliceFrom c.vm st2.mem (t.getReg 1) st2.returnData 0 copyLen with
            | none => .halt .accessViolation st2
            | some mem1 =>
              let pid := if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32
              match writeGuestSlice c.vm mem1 (t.getReg 3) pid with
              | none => .halt .accessViolation st2
              | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 avail) := rfl
  dsimp only
  generalize hn : min t.returnData.size (t.getReg 2).toNat = n
  have hav : t.returnData.size.toUInt64.toNat = t.returnData.size := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hlen : (if t.returnData.size.toUInt64 < t.getReg 2 then t.returnData.size.toUInt64 else t.getReg 2) = n.toUInt64 := by
    apply UInt64.toNat.inj
    have : n.toUInt64.toNat = n := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [this]
    split
    · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · rename_i h; have := UInt64.not_lt.mp h; have := UInt64.le_iff_toNat_le.mp this; omega
  have hn64 : n.toUInt64.toNat = n := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  refine ⟨fun h0 hcost => ?_, fun h0 hcost hpid hw1 hw2 => ?_⟩
  · obtain ⟨s1, hs1⟩ := Sym.consume_isSome (c := 100) hc hcost
    obtain ⟨e1, -, e3⟩ := Contract.consume_some hs1
    have hr : s1.returnData = t.returnData := by rw [e1]
    refine ⟨s1.setReg 0 t.returnData.size.toUInt64, ?_, by rw [e1]; rfl, e3⟩
    rw [e, hs1]
    dsimp only
    rw [hr, hlen, h0]
    rfl
  · obtain ⟨s1, hs1⟩ := Sym.consume_isSome (c := 100) hc (by show (100 : Int) ≤ _; omega)
    obtain ⟨e1, e2, e3⟩ := Contract.consume_some hs1
    have e3 : s1.cu.toInt = t.cu.toInt - 100 := e3
    have hc2 : ((n.toUInt64 + 32) / 250).toNat = (n + 32) / 250 := by
      rw [UInt64.toNat_div, UInt64.toNat_add, hn64]
      show (n + 32) % 2 ^ 64 / 250 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s2, hs2⟩ := Sym.consume_isSome (s := s1) (c := (n.toUInt64 + 32) / 250) (Int64.le_iff_toInt_le.mpr e2) (by rw [hc2]; omega)
    obtain ⟨f1, -, f3⟩ := Contract.consume_some hs2
    rw [hc2] at f3
    have g1 : s2 = { t with cu := s2.cu } := by rw [f1, e1]
    have hr : s1.returnData = t.returnData := by rw [e1]
    obtain ⟨d1, o1, l1, w1⟩ := hw1
    obtain ⟨d2, o2, l2, w2⟩ := hw2
    obtain ⟨m1, b1⟩ := Sym.blit_some l1 w1 t.returnData 0
    obtain ⟨rw1, by1⟩ := Contract.blit_rewrites (fun _ => by rw [hn64]; omega) b1
    obtain ⟨d1', o1', l1', q1⟩ := by1 (fun h => h0 (by rw [← hn64, h]; rfl))
    have hwm : Contract.Within (Contract.writes c.vm t (t.getReg 1) n.toUInt64) t { t with cu := s2.cu, mem := m1 } := by
      obtain ⟨sx, hsx⟩ := Sym.consume_isSome (s := t) (c := (100 + (n + 32) / 250 : Nat).toUInt64) hc (by
        have : (100 + (n + 32) / 250 : Nat).toUInt64.toNat = 100 + (n + 32) / 250 := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
        rw [this]; exact hcost)
      obtain ⟨x1, -, x3⟩ := Contract.consume_some hsx
      have : (100 + (n + 32) / 250 : Nat).toUInt64.toNat = 100 + (n + 32) / 250 := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [this] at x3
      have hcu : sx.cu = s2.cu := Int64.toInt.inj (by omega)
      have := Contract.within_mem (e := Contract.writes c.vm t (t.getReg 1) n.toUInt64) hsx rw1
      rwa [x1, hcu] at this
    have hl2 := Sym.within_locate hwm c.vm (t.getReg 3) 32
    dsimp only at hl2
    rw [l2] at hl2
    have hw2' : (d2.region m1).writable = true := by
      obtain ⟨-, -, a3, -, -, a6, -, -, a9, -, -, -⟩ := hwm.layout
      cases d2 with
      | stack => exact a3.symm.trans w2
      | input => exact a6.symm.trans w2
      | heap => exact a9.symm.trans w2
      | ext i => exact (hwm.ext.writable i).trans w2
    obtain ⟨m2, b2⟩ := Sym.blit_some hl2 hw2' t.returnProgramId 0
    have hwg : writeGuestSlice c.vm m1 (t.getReg 3) t.returnProgramId = some m2 := by
      unfold writeGuestSlice
      rw [hpid]
      exact b2
    obtain ⟨rw2, by2⟩ := Contract.blit_rewrites (fun _ => by rw [hpid]; decide) b2
    obtain ⟨d2', o2', l2', q2⟩ := by2 (by decide)
    refine ⟨{ s2 with mem := m2 }.setReg 0 t.returnData.size.toUInt64, ?_, by rw [g1]; rfl, ?_, { t with cu := s2.cu, mem := m1 }, rfl, hwm, ⟨d1', o1', l1', fun j hj => ?_⟩, ?_, d2', o2', l2', fun j hj => ?_⟩
    · rw [e, hs1]
      dsimp only
      rw [hr, hlen]
      have : (n.toUInt64 == 0) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => h0 (by rw [← hn64, h]; rfl)
      rw [this, hs2]
      dsimp only
      rw [show s2.mem = t.mem by rw [g1], show s2.returnData = t.returnData by rw [g1], b1, show s2.returnProgramId = t.returnProgramId by rw [g1]]
      dsimp only
      rw [show (t.returnProgramId.size == 32) = true by rw [hpid]; rfl]
      simp only [if_true, hwg, Bool.false_eq_true, if_false]
    · show s2.cu.toInt = _
      omega
    · have := q1 j (by rw [hn64]; exact hj)
      rwa [Nat.zero_add] at this
    · have := Contract.within_mk (s := { t with cu := s2.cu, mem := m1 }) (regs := t.regs.set! 0 t.returnData.size.toUInt64) (cu := s2.cu) (mem := m2)
        (e := Contract.writes c.vm { t with cu := s2.cu, mem := m1 } (t.getReg 3) 32) (Contract.set0_size _ _) (Contract.set0_other _ _) (fun n => absurd trivial n) (Contract.cu_le (Int.le_refl _)) rw2
      rw [g1]
      exact this
    · have := q2 j hj
      rwa [Nat.zero_add] at this

/-- The built-in system calls, at any depth, meet what the theorem asks: with a clock that the accounts'
memory has and the shape's rent. -/
theorem honest_builtin (T : FissionCert.Shape) (P : Prog) (M : Mem) (n : Nat) (b : ByteArray) (hb : b.size = 40) (hM : ∀ j, j < 40 → b.get! j = M (clockAt + j)) :
    BaseOk T M P (solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b), (SYSVAR_RENT_ID, T.rentVar)], stackHeight := n }) where
  ok := by
    have h := Sym.sys_ok_builtin_on sysKeys { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b), (SYSVAR_RENT_ID, T.rentVar)], stackHeight := n } rfl
    refine ⟨_, { h with stackHeight := fun hk => absurd hk (by decide) }, ?_, b, ?_, hb, hM⟩
    · have : (SYSVAR_CLOCK_ID == SYSVAR_RENT_ID) = false := by decide +kernel
      simp [SysvarTable.find, this]
    · simp [SysvarTable.find]
  set := set_builtin { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b), (SYSVAR_RENT_ID, T.rentVar)], stackHeight := n }
  get := get_builtin { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b), (SYSVAR_RENT_ID, T.rentVar)], stackHeight := n }
  sha := sha_builtin { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, b), (SYSVAR_RENT_ID, T.rentVar)], stackHeight := n }

def insns : Array (Option Insn) := #[
  some (.ldx .b8 2 1 10432),     -- 0: r2 = the word: account 1's data
  some (.jcc64Imm .lt 2 4 5),     -- 1: below 5: go to 6
  some (.alu64Imm .add 2 1),      -- 2
  some (.stx .b8 1 2 10432),     -- 3: the word := r2
  some (.alu64Imm .mov 0 0),      -- 4: r0 = 0
  some .exit,                     -- 5
  some (.alu64Imm .mov 0 1),      -- 6: r0 = 1
  some .exit ]                    -- 7

def prog : Prog :=
  { p := { version := .v0, entryPc := 0, numSlots := 8, insns := insns, isLeader := #[], blocks := #[], pcToBlock := #[] }
    ro := ByteArray.empty, roVaddr := 0x100000000 }

/-- The program, and an account of it with eight bytes of data. -/
def shape : FissionCert.Shape :=
  { accts := #[{ key := some (zeroBytes 32), owner := zeroBytes 32, dlen := 0, exec := true, signer := false, writable := false, rent := 0, prog := some 0 },
      { key := some ⟨Array.replicate 32 1⟩, owner := zeroBytes 32, dlen := 8, exec := false, signer := true, writable := true, rent := 0, prog := none }]
    ixs := #[{ pid := 0, accts := #[0, 1], data := .empty, vary := #[] }], heap := 0, rentVar := zeroBytes 17 }

/-- Where the word is. -/
def at' : Nat := 2 ^ 24 + 8

/-- The memory in which the word is `v`; the account has a lamport. -/
def mem (v : UInt8) : Mem := fun a => if a = at' then v else if a = 2 ^ 24 then 1 else 0

/-- The recordings' constants: 5, 1, the units. The operations' values are numbered from 3 on. -/
def certOf (ops : Array FissionOp) (units : UInt64) (wins : Array WinHint) (code : UInt64) : Cert :=
  { tape := { consts := #[5, 1, units], ops := ops, calls := #[], ros := #[] }, shape := shape, wins := wins, limit := 1000, code := code }

def tape : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .store .b8 6 at', .out 2 0]
def low : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .guard 4 true, .out 2 0]
def noGuard : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .nop, .bin .add 3 1, .store .b8 6 at', .out 2 0]
def badStore : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .guard 4 false, .bin .add 3 0, .store .b8 6 at', .out 2 0]
/-- The store is `v - 5` past the word, for a `v` from 6 to 11. -/
def badWindow : Array FissionOp :=
  #[.load .b8 at', .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .bin .sub 3 0, .range 7 1 0, .storex .b8 6 8 at', .out 2 0]

/-- The word a tape leaves of `v`, and the account's lamports. `k`: the units it gives. -/
def leaves (ops : Array FissionOp) (k : UInt64) (v : UInt8) : Option (UInt8 × UInt64) := (evalTape #[prog] (certOf ops k #[] 0).tape (mem v)).map fun q => (q.1 at', lamOf q.1 1)

theorem distinct (v : UInt8) : Distinct shape (mem v) := fun t u ht hu h => by
  have ht : t < 2 := ht
  have hu : u < 2 := hu
  have h0 := h 0 (by decide)
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · rfl
  · exact absurd (show (0 : UInt8) = 1 from h0) (by decide)
  · exact absurd (show (1 : UInt8) = 0 from h0) (by decide)
  · rfl

/-- The built-in system calls, with a clock of zeros. -/
def builtins : Handlers := fun P n => solanaBuiltinSyscallHandler { vm := P.p.cfg, sysvars := [(SYSVAR_CLOCK_ID, zeroByteArray 40), (SYSVAR_RENT_ID, shape.rentVar)], stackHeight := n }

theorem builtins_ok (v : UInt8) : ∀ P ∈ #[prog], ∀ n, BaseOk shape (mem v) P (builtins P n) := fun P _ n =>
  honest_builtin shape P (mem v) n (zeroByteArray 40) (zeroByteArray_size _) fun j hj => by
    rw [ArenaSlabs.zeroByteArray_get!]
    have h1 : clockAt + j ≠ at' := by unfold clockAt at'; omega
    have h2 : clockAt + j ≠ 2 ^ 24 := by unfold clockAt; omega
    unfold mem
    rw [if_neg h1, if_neg h2]

/-- A tape that leaves another word than a certified one is not certified. -/
theorem refused {good ops : Array FissionOp} {v x y : UInt8} {k l m : UInt64} {code : UInt64} (hg : certifyFissionTape #[prog] (certOf good k #[] code) = true)
    (h1 : leaves good k v = some (x, l)) (h2 : leaves ops 6 v = some (y, m)) (hxy : x ≠ y) (hl : l ≠ 0) (wins : Array WinHint) :
    certifyFissionTape #[prog] (certOf ops 6 wins 0) = false := by
  cases hc : certifyFissionTape #[prog] (certOf ops 6 wins 0) with
  | false => rfl
  | true =>
    exfalso
    unfold leaves at h1 h2
    rw [Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨A, u⟩, e1, g1⟩ := h1
    obtain ⟨⟨B, w⟩, e2, g2⟩ := h2
    injection g1 with g1 g3
    injection g2 with g2 g4
    obtain ⟨-, h⟩ := certified_agree hg hc rfl rfl (base := builtins) (builtins_ok v) (distinct v) e1 e2
    rcases h with ⟨rfl, rfl, -⟩ | ⟨Mf, s1, s2⟩
    · exact hxy (g1.symm.trans g2)
    · obtain ⟨a1, a2⟩ := s1 1 (show 1 < 2 by decide)
      obtain ⟨b1, b2⟩ := s2 1 (show 1 < 2 by decide)
      have hne : lamOf Mf 1 ≠ 0 := by rw [← a1, g3]; exact hl
      exact hxy (g1.symm.trans (((a2 hne).2 0 (show 0 < 8 by decide)).trans (((b2 hne).2 0 (show 0 < 8 by decide)).symm.trans g2)))

/-- `tape` on 10 and 200, and its guard on 3, where `low` holds; the three others where they are wrong. -/
theorem tapes : leaves tape 6 10 = some (11, 1) ∧ leaves tape 6 200 = some (201, 1) ∧ leaves tape 6 3 = none ∧ leaves low 4 3 = some (3, 1) ∧
    leaves noGuard 6 3 = some (4, 1) ∧ leaves badStore 6 10 = some (15, 1) ∧ leaves tape 6 6 = some (7, 1) ∧ leaves badWindow 6 6 = some (6, 1) := by decide +kernel

/-- Without its guard the tape adds one to 3, which the program leaves alone. -/
theorem no_guard_refused (h : certifyFissionTape #[prog] (certOf low 4 #[] 1) = true) : ∀ wins, certifyFissionTape #[prog] (certOf noGuard 6 wins 0) = false :=
  refused h tapes.2.2.2.1 tapes.2.2.2.2.1 (by decide) (by decide)

/-- A store of the word plus 5, where the program adds 1. -/
theorem bad_store_refused (h : certifyFissionTape #[prog] (certOf tape 6 #[] 0) = true) : ∀ wins, certifyFissionTape #[prog] (certOf badStore 6 wins 0) = false :=
  refused h tapes.1 tapes.2.2.2.2.2.1 (by decide) (by decide)

/-- A range that lets the store leave the word the program writes. -/
theorem bad_window_refused (h : certifyFissionTape #[prog] (certOf tape 6 #[] 0) = true) : ∀ wins, certifyFissionTape #[prog] (certOf badWindow 6 wins 0) = false :=
  refused h tapes.2.2.2.2.2.2.1 tapes.2.2.2.2.2.2.2 (by decide) (by decide)

#trjitt_verify_axioms certifyFissionTape_sound
#trjitt_verify_axioms certifyFissionTape_budget
#trjitt_verify_axioms certifyWords_sound
#trjitt_verify_axioms certified_agree
#trjitt_verify_axioms honest_builtin
#trjitt_verify_axioms no_guard_refused
#trjitt_verify_axioms bad_store_refused
#trjitt_verify_axioms bad_window_refused

end Trjitt.Decompile.FissionCert.Witness
