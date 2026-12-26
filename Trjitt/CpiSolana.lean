-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiNative
import Trjitt.SolanaUnits
import Trjitt.Decompile.FissionTapeExec

/-!
# Solana's calls between programs

`runtime`: what the runtime does for `sol_invoke_signed_rust` and `sol_invoke_signed_c`, as an instance of `Cpi.Runtime`. It reads the instruction, the accounts and the
signer seeds in the caller's memory (`parseCall`), charges for the call, and refuses rights the caller does not have, a program that is in the chain of callers already unless it
calls itself, and what does not parse. The System and the compute budget program it runs itself. Any other program gets an input of its own (`layOut`), a zeroed stack
and heap and the units that are left. After its success the accounts, their new lengths and the return data go back to the caller (`settle`, `giveBack`). These parts are the ones the
transactions of `Trjitt.Decompile.FissionTx` run on.

`runtime_wf`, `starts`: compiled code can live with it. `solana_x64` and `solana_arm64` are the theorems of `CpiNative` for it, with the built-in syscalls.
-/

namespace Trjitt.CpiSolana

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.SvmSyscalls Trjitt.ExportsProved Trjitt.Cpi Trjitt.CpiNative
open Trjitt.Decompile.FissionCert

set_option autoImplicit false

/-! ## 1. The runtime -/

/-- A deployed program: its code and its read-only data. -/
structure Loaded where
  program : CpiNative.Program
  ro      : ByteArray
  roVaddr : UInt64

abbrev Loaded.code (p : Loaded) : Prog := ⟨p.program.text.prog, p.ro, p.roVaddr⟩

/-- What all invocations of a transaction share: its accounts' fixed parts, their addresses, the programs, and what the built-in syscalls read. -/
structure Transaction where
  shape    : Shape
  keys     : Mem
  programs : Array Loaded
  sys      : SyscallCfg

/-- **What the runtime knows of an invocation**: which of the programs runs, its input and where that lies in the accounts, the accounts when it began, the accounts of the programs that
    wait for it, nearest first, and where its caller keeps the lengths of the accounts it handed on. -/
structure Invocation (t : Transaction) where
  index    : Fin t.programs.size
  lay      : Lay
  frame    : Frame
  accounts : Mem
  callers  : List Nat
  back     : List (Nat × UInt64)

variable {t : Transaction}

abbrev Invocation.program (c : Invocation t) : Loaded := t.programs[c.index]

abbrev Invocation.cfg (c : Invocation t) : AgaveConfig := c.program.code.p.cfg

/-- The accounts as a program with this input left them. -/
abbrev Invocation.left (c : Invocation t) (input : ByteArray) : Mem := c.frame.back c.accounts input

/-- `giveBack`, into an input that may be written. -/
def give (F : Frame) (cfg : AgaveConfig) (M : Mem) (back : List (Nat × UInt64)) (g : GuestMem) : Option GuestMem :=
  if g.input.data.size = 0 ∨ g.input.writable = true then giveBack F cfg M back g else none

/-- The programs the runtime runs itself, for 150 units each: the accounts afterwards. -/
def builtin (T : Shape) (pid : Nat) (uses : List Use) (d : ByteArray) (M : Mem) : Option Mem :=
  if (T.acct pid).key = some BUDGET then some M
  else if (T.acct pid).key = some SYSTEM then system uses d.get! d.size M
  else none

/-- Units that are left, as the meter has them. -/
abbrev units (n : Int) : Int64 := .ofInt n

def ask (c : Invocation t) (h : UInt32) (vm : VmState) : Ask (Invocation t) :=
  let M := c.left vm.mem.input.data
  match parseCall (machineLook t.shape t.keys c.lay c.cfg M vm.mem) t.shape c.lay (h = INVOKE_RUST) (vm.getReg 1) (vm.getReg 2) (vm.getReg 3) (vm.getReg 4) (vm.getReg 5) with
  | none => .refuse vm.cu
  | some k =>
    match readGuestSlice c.cfg vm.mem k.data k.dataLen with
    | none => .refuse vm.cu
    | some d =>
      if vm.cu.toInt < k.cost then .refuse 0
      else if c.callers.contains k.pid && k.pid != c.lay.pid then .refuse vm.cu
      else
        match (t.shape.acct k.pid).prog with
        | none =>
          if vm.cu.toInt < k.cost + 150 then .refuse 0 else
          match (builtin t.shape k.pid k.uses d M).bind fun M => give c.frame c.cfg M k.back vm.mem with
          | none => .refuse vm.cu
          | some g => .answer { vm with regs := vm.regs.set! 0 0, cu := units (vm.cu.toInt - k.cost - 150), mem := g, returnData := .empty, returnProgramId := .empty }
        | some i =>
          if hi : i < t.programs.size then
            let L := layOut t.shape (lenOf M) c.lay.roomOf k.uses k.pid i t.programs[i].code.p.version d.size
            if (L.withData d).Ok then
              .run ⟨⟨i, hi⟩, L, L.withData d, M, c.lay.pid :: c.callers, k.back⟩ ((L.withData d).entry t.programs[i].code M (units (vm.cu.toInt - k.cost)))
            else .refuse vm.cu
          else .refuse vm.cu

def back (c : Invocation t) (_ : UInt32) (vm : VmState) (c' : Invocation t) (l : Left) : Option VmState :=
  match (settle c'.lay (c'.left l.input)).bind fun M => give c.frame c.cfg M c'.back vm.mem with
  | none => none
  | some g => some { vm with regs := vm.regs.set! 0 0, cu := l.cu, mem := g, returnData := l.ret.1, returnProgramId := l.ret.2 }

/-- The built-in syscalls of an invocation. Return data is under the name of the program that sets it. -/
def own (c : Invocation t) : SyscallHandler := fun h vm =>
  match solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
  | .cont vm' => .cont (if h = SYS_SOL_SET_RETURN_DATA then { vm' with returnProgramId := (t.shape.acct c.lay.pid).key.getD .empty } else vm')
  | o => o

/-- **Solana's runtime**, as far as calls between programs go. -/
def runtime (t : Transaction) : Runtime (Invocation t) where
  calls h := h == INVOKE_RUST || h == INVOKE_C
  ask := ask
  back := back
  base _ := own

/-! ## 2. Its syscalls -/

theorem own_target (c : Invocation t) : TargetSyscallWf (own c) := by
  have W := solanaBuiltin_targetWf { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 }
  have key : ∀ {h vm vm'}, own c h vm = .cont vm' → ∃ v, solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm = .cont v ∧
      vm'.regs = v.regs ∧ vm'.pc = v.pc ∧ vm'.frames = v.frames ∧ vm'.mem = v.mem ∧ vm'.cu = v.cu := fun {h vm vm'} e => by
    unfold own at e
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
    | halt => rw [hv] at e; cases e
    | cont v =>
      rw [hv] at e; cases e
      refine ⟨v, rfl, ?_⟩
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have reg : ∀ {a b : VmState}, a.regs = b.regs → a.getReg 10 = b.getReg 10 := fun h => by unfold VmState.getReg; rw [h]
  refine ⟨fun h vm vm' hr e => ?_, fun {h vm vm'} e => ?_, fun {h vm code vm'} hr e => ?_, fun {h vm vm'} hr e => ?_, fun {h vm vm'} e => ?_, fun {h vm vm'} e hu => ?_⟩
  · obtain ⟨v, e1, e2, e3, e4, -⟩ := key e
    obtain ⟨k1, k2, k3⟩ := W.pcWf h vm v hr e1
    exact ⟨by unfold RegsWf; rw [e2]; exact k1, e3.trans k2, e4.trans k3⟩
  · obtain ⟨v, e1, e2, -⟩ := key e
    exact (reg e2).trans (W.fp e1)
  · unfold own at e
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
    | cont => rw [hv] at e; cases e
    | halt => rw [hv] at e; cases e; exact W.haltFp hr hv
  · obtain ⟨v, e1, -, -, -, e5, -⟩ := key e
    rw [e5]; exact W.rodata hr e1
  · obtain ⟨v, e1, -, -, -, e5, -⟩ := key e
    rw [e5]; exact W.stack e1
  · obtain ⟨v, e1, -, -, -, -, e6⟩ := key e
    unfold UnitsOk; rw [e6]; exact W.units e1 hu

theorem own_memory (c : Invocation t) : MemorySyscalls (own c) := by
  have W := solanaBuiltin_memorySyscalls { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 }
  constructor
  · intro h vm hr
    have w := W.writes h vm hr
    unfold own
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
    | halt => rw [hv] at w; exact w
    | cont v =>
      rw [hv] at w
      dsimp only
      split <;> exact w
  · intro h a b ha hb s h1 h2
    have w := W.visible h a b ha hb s h1 h2
    unfold own
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h a <;>
      cases hw : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h b <;> rw [hv, hw] at w
    · dsimp only
      split
      · exact ⟨⟨w.1.regs, w.1.cu, w.1.mem⟩, w.2.1, rfl⟩
      · exact w
    · exact w.elim
    · exact w.elim
    · exact w

/-- The built-in syscalls keep the meter honest. -/
theorem solanaBuiltin_units (c : SyscallCfg) : SyscallsMetered (solanaBuiltinSyscallHandler c) ∧ SyscallsBroke (solanaBuiltinSyscallHandler c) := by
  constructor <;> intro hash st st' e <;> have k := SvmSyscalls.solanaBuiltin_pays c hash st <;> rw [e] at k
  · exact k.1
  · exact k rfl

theorem own_units (c : Invocation t) : SyscallsMetered (own c) ∧ SyscallsBroke (own c) := by
  obtain ⟨W1, W2⟩ := solanaBuiltin_units { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 }
  constructor
  · intro h vm vm' e
    unfold own at e
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
    | halt => rw [hv] at e; cases e
    | cont v =>
      rw [hv] at e; cases e
      have := W1 _ _ _ hv
      split <;> exact this
  · intro h vm vm' e
    unfold own at e
    cases hv : solanaBuiltinSyscallHandler { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 } h vm with
    | cont => rw [hv] at e; cases e
    | halt => rw [hv] at e; cases e; exact W2 _ _ _ hv

/-! ## 3. What comes back -/

theorem both_refl {m n : GuestMem} (h : SameMem m n) : BothWrite m (some m) (some n) := .inr ⟨_, _, rfl, rfl, h, .refl _⟩

theorem both_fold (cfg : AgaveConfig) (v : Nat × UInt64 → ByteArray) : ∀ (l : List (Nat × UInt64)) {m n : GuestMem}, SameMem m n →
    BothWrite m (l.foldlM (fun g q => writeGuestSlice cfg g q.2 (v q)) m) (l.foldlM (fun g q => writeGuestSlice cfg g q.2 (v q)) n)
  | [], _, _, h => both_refl h
  | q :: l, m, n, h => by
    rw [List.foldlM_cons, List.foldlM_cons]
    rcases same_write h cfg q.2 (v q) with ⟨e1, e2⟩ | ⟨m', n', e1, e2, s, w⟩
    · rw [e1, e2]; exact .inl ⟨rfl, rfl⟩
    · rw [e1, e2]
      rcases both_fold cfg v l s with ⟨f1, f2⟩ | ⟨m2, n2, f1, f2, s2, w2⟩
      · exact .inl ⟨f1, f2⟩
      · exact .inr ⟨m2, n2, f1, f2, s2, w.trans w2⟩

/-- Two states the host takes for one get the same back, in what may be written. -/
theorem give_same {m n : GuestMem} (h : SameMem m n) (F : Frame) (cfg : AgaveConfig) (M : Mem) (back : List (Nat × UInt64)) :
    BothWrite m (give F cfg M back m) (give F cfg M back n) := by
  have hi : m.input.data = n.input.data := h.input.data
  have hw : (m.input.data.size = 0 ∨ m.input.writable = true) ↔ (n.input.data.size = 0 ∨ n.input.writable = true) := by
    rw [← hi]
    by_cases h0 : m.input.data.size = 0
    · exact ⟨fun _ => .inl h0, fun _ => .inl h0⟩
    · rw [h.input.writable h0]
  unfold give
  by_cases hc : m.input.data.size = 0 ∨ m.input.writable = true
  case neg => rw [ite_eq_right hc, ite_eq_right (fun x => hc (hw.mpr x))]; exact .inl ⟨rfl, rfl⟩
  rw [ite_eq_left hc, ite_eq_left (hw.mp hc)]
  unfold giveBack
  dsimp only
  rw [← hi]
  generalize hd : (⟨Array.ofFn (n := m.input.data.size) fun j => match F.lay j.val with | some a => M a | none => m.input.data.get! j.val⟩ : ByteArray) = d
  have hs : d.size = m.input.data.size := by rw [← hd]; exact Array.size_ofFn
  have s1 : SameMem { m with input := { m.input with data := d } } { n with input := { n.input with data := d } } :=
    ⟨h.rodata, h.stack, h.heap, ⟨h.input.vaddr, rfl, fun hz => h.input.writable (by rw [← hs]; exact hz)⟩, h.ext⟩
  have w1 : MemWrites m { m with input := { m.input with data := d } } := by
    refine ⟨fun rid => ?_, rfl, rfl, fun _ _ => .refl _⟩
    cases rid with
    | input =>
      refine ⟨rfl, rfl, hs, fun hr => ?_⟩
      rcases hc with h0 | h1
      · have e1 : m.input.data = ⟨#[]⟩ := ByteArray.ext (Array.eq_empty_of_size_eq_zero h0)
        have e2 : d = ⟨#[]⟩ := ByteArray.ext (Array.eq_empty_of_size_eq_zero (hs.trans h0))
        exact e2.trans e1.symm
      · exact absurd (h1.symm.trans hr) (by decide)
    | _ => exact .refl _
  rcases both_fold cfg (fun q => put64 (zeroByteArray 8) 0 (lenOf M q.1).toUInt64) back s1 with ⟨f1, f2⟩ | ⟨m2, n2, f1, f2, s2, w2⟩
  · exact .inl ⟨f1, f2⟩
  · exact .inr ⟨m2, n2, f1, f2, s2, w1.trans w2⟩

theorem units_le {n : Int} {cu : Int64} (h0 : 0 ≤ n) (h : n ≤ cu.toInt) : (units n).toInt = n := by
  have := cu.toInt_lt
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

theorem set_kept (vm : VmState) (v : UInt64) : (vm.regs.set! 0 v).size = vm.regs.size ∧ (vm.regs.set! 0 v)[10]! = vm.regs[10]! :=
  ⟨array_set_bang_size .., getElem_bang_set_bang_ne _ 0 10 _ (by decide)⟩

/-- What a resumed caller keeps. -/
theorem give_kept {F : Frame} {cfg : AgaveConfig} {M : Mem} {l : List (Nat × UInt64)} {vm : VmState} {g : GuestMem} (h : give F cfg M l vm.mem = some g)
    (cu : Int64) (d p : ByteArray) : Kept vm { vm with regs := vm.regs.set! 0 0, cu := cu, mem := g, returnData := d, returnProgramId := p } := by
  rcases give_same (SameMem.refl vm.mem) F cfg M l with ⟨e, -⟩ | ⟨m', n', e, -, -, w⟩ <;> rw [h] at e <;> cases e
  exact ⟨(set_kept vm 0).1, (set_kept vm 0).2, rfl, rfl, w⟩

/-! ## 4. It keeps to what native code needs -/

theorem set_same {a b : Array UInt64} (ha : 11 ≤ a.size) (hb : 11 ≤ b.size) (h : ∀ i, i < 11 → a[i]! = b[i]!) (v : UInt64) :
    ∀ i, i < 11 → (a.set! 0 v)[i]! = (b.set! 0 v)[i]! := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [getElem_bang_set_bang_self a 0 v (by omega), getElem_bang_set_bang_self b 0 v (by omega)]
  · rw [getElem_bang_set_bang_ne a 0 i v (by omega), getElem_bang_set_bang_ne b 0 i v (by omega)]; exact h i hi

/-- The registers a program is started with: its input in `r1`, its instruction data in `r2`, the frame pointer. -/
def startRegs (v : Version) (data : UInt64) : Array UInt64 := #[0, 0x400000000, data, 0, 0, 0, 0, 0, 0, 0, entryR10 v]

/-- What the runtime found on the way to its answer. -/
def Told (vm : VmState) : Ask (Invocation t) → Prop
  | .refuse _ => True
  | .answer vm' => Kept vm vm' ∧ vm'.cu.toInt ≤ vm.cu.toInt ∧ (0 ≤ vm.cu.toInt → 0 ≤ vm'.cu.toInt)
  | .run c' v => RegsWf v ∧ (v.cu.toInt ≤ vm.cu.toInt ∧ (0 ≤ vm.cu.toInt → 0 ≤ v.cu.toInt)) ∧ ∃ (M : Mem) (data : UInt64), c'.frame.Ok ∧
      c'.frame.regs = startRegs c'.program.code.p.version data ∧ c'.frame.stack = STACK ∧ v = c'.frame.entry c'.program.code M v.cu

theorem ask_told (c : Invocation t) (h : UInt32) (vm : VmState) : Told vm (ask c h vm) := by
  unfold ask
  dsimp only
  split
  · trivial
  split
  · trivial
  rename_i k _ _ d _
  by_cases h1 : vm.cu.toInt < k.cost
  · rw [ite_eq_left h1]; trivial
  rw [ite_eq_right h1]
  split
  · trivial
  split
  · by_cases h2 : vm.cu.toInt < k.cost + 150
    · rw [ite_eq_left h2]; trivial
    rw [ite_eq_right h2]
    cases hb : (builtin t.shape k.pid k.uses d (c.left vm.mem.input.data)).bind fun M => give c.frame c.cfg M k.back vm.mem with
    | none => trivial
    | some g =>
      obtain ⟨M, -, hg⟩ := Option.bind_eq_some_iff.mp hb
      refine ⟨give_kept hg _ _ _, ?_⟩
      show (units _).toInt ≤ _ ∧ (_ → 0 ≤ (units _).toInt)
      rw [units_le (cu := vm.cu) (by omega) (by omega)]; omega
  · rename_i i _
    by_cases hi : i < t.programs.size
    case neg => rw [dite_eq_right hi]; trivial
    rw [dite_eq_left hi]
    split
    · rename_i hF
      refine ⟨Nat.le_of_eq hF.2.2.1.symm, ?_, _, _, hF, rfl, rfl, rfl⟩
      show (units _).toInt ≤ _ ∧ (_ → 0 ≤ (units _).toInt)
      rw [units_le (cu := vm.cu) (by omega) (by omega)]; omega
    · trivial

theorem runtime_wf (t : Transaction) : (runtime t).Wf where
  base _ c := own_target c
  baseMem _ c := own_memory c
  baseUnits _ c := (own_units c).1
  baseBroke _ c := (own_units c).2
  answer {c h vm vm'} e := by have k := ask_told c h vm; rw [show ask c h vm = _ from e] at k; exact k
  run {c h vm c' v} e := by have k := ask_told c h vm; rw [show ask c h vm = _ from e] at k; exact ⟨k.1, k.2.1⟩
  back {c h vm c' v l vm'} _ e := by
    unfold runtime back at e; dsimp only at e
    split at e
    · cases e
    · rename_i g hb
      cases e
      obtain ⟨M, -, hg⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨give_kept hg _ _ _, Int.le_refl _, id⟩
  askAlike {c h a b} ha hb s := by
    have r : ∀ r : Reg, r.toNat < 11 → a.getReg r = b.getReg r := fun r hr => s.guest.regs _ hr
    have hl : ∀ M, machineLook t.shape t.keys c.lay c.cfg M b.mem = machineLook t.shape t.keys c.lay c.cfg M a.mem := fun M => by
      have : readGuestSlice c.cfg b.mem = readGuestSlice c.cfg a.mem := by funext v l; rw [same_read s.guest.mem]
      unfold machineLook; rw [this]
    show AskAlike (ask c h a) (ask c h b)
    unfold ask
    dsimp only
    rw [← s.guest.cu, ← s.guest.mem.input.data, hl, ← r 1 (by decide), ← r 2 (by decide), ← r 3 (by decide), ← r 4 (by decide), ← r 5 (by decide)]
    cases parseCall (machineLook t.shape t.keys c.lay c.cfg (c.left a.mem.input.data) a.mem) t.shape c.lay (h = INVOKE_RUST) (a.getReg 1) (a.getReg 2) (a.getReg 3) (a.getReg 4) (a.getReg 5) with
    | none => exact rfl
    | some k =>
      dsimp only
      rw [same_read s.guest.mem]
      cases readGuestSlice c.cfg a.mem k.data k.dataLen with
      | none => exact rfl
      | some d =>
        dsimp only
        by_cases h1 : a.cu.toInt < k.cost
        · rw [ite_eq_left h1, ite_eq_left h1]; exact rfl
        rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : (c.callers.contains k.pid && k.pid != c.lay.pid) = true
        · rw [ite_eq_left h2, ite_eq_left h2]; exact rfl
        rw [ite_eq_right h2, ite_eq_right h2]
        cases (t.shape.acct k.pid).prog with
        | none =>
          dsimp only
          by_cases h3 : a.cu.toInt < k.cost + 150
          · rw [ite_eq_left h3, ite_eq_left h3]; exact rfl
          rw [ite_eq_right h3, ite_eq_right h3]
          cases builtin t.shape k.pid k.uses d (c.left a.mem.input.data) with
          | none => exact rfl
          | some M =>
            dsimp only [Option.bind_some]
            rcases give_same s.guest.mem c.frame c.cfg M k.back with ⟨e1, e2⟩ | ⟨m', n', e1, e2, sm, -⟩
            · rw [e1, e2]; exact rfl
            · rw [e1, e2]; exact ⟨⟨set_same ha hb s.guest.regs 0, rfl, sm⟩, rfl, rfl⟩
        | some i =>
          dsimp only
          by_cases hi : i < t.programs.size
          case neg => rw [dite_eq_right hi]; exact rfl
          rw [dite_eq_left hi]
          split
          · exact ⟨rfl, rfl⟩
          · exact rfl
  backAlike {c h a b c' v l} ha hb s _ := by
    show match back c h a c' l, back c h b c' l with | some x, some y => Alike x y | none, none => True | _, _ => False
    unfold back
    cases settle c'.lay (c'.left l.input) with
    | none => trivial
    | some M =>
      dsimp only [Option.bind_some]
      rcases give_same s.guest.mem c.frame c.cfg M c'.back with ⟨e1, e2⟩ | ⟨m', n', e1, e2, sm, -⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]; exact ⟨⟨set_same ha hb s.guest.regs 0, rfl, sm⟩, rfl, rfl⟩

/-! ## 5. What it starts a program on -/

/-- A program as Solana deploys it: 64 frames of 4,096 bytes, and read-only data below the stack. -/
structure Loaded.Ok (p : Loaded) : Prop where
  depth : p.program.text.cfg.maxCallDepth = 64
  size  : p.program.text.cfg.stackFrameSize = 4096
  low   : (if p.program.text.ver = .v3 then 0 else p.roVaddr : UInt64).toNat + p.ro.size ≤ 2 * 2 ^ 32
  ro    : p.ro.size ≤ 2 ^ 32

theorem text_header (T : Text) : T.prog.version = T.ver ∧ T.prog.cfg = T.cfg := by
  obtain ⟨h1, h2, -, -⟩ := verifyProgramWithConfig_raw_operandOk T.ok
  exact ⟨h1, h2⟩

theorem entry_begins {p : Loaded} (K : p.Ok) {F : Frame} (hF : F.Ok) {data : UInt64} (hr : F.regs = startRegs p.code.p.version data) (hs : F.stack = STACK)
    (M : Mem) (cu : Int64) : Begins p.program.text (F.entry p.code M cu) := by
  obtain ⟨v1, v2⟩ := text_header p.program.text
  have hz : (F.entry p.code M cu).mem.stack.data.size = 262144 := by
    show (zeroByteArray F.stack).size = _; rw [zeroByteArray_size, hs]; rfl
  have hi : (F.entry p.code M cu).mem.input.data.size = F.base.size := by show (F.image M).size = _; exact Array.size_ofFn
  have hh : (F.entry p.code M cu).mem.heap.data.size = F.heap := by show (zeroByteArray F.heap).size = _; rw [zeroByteArray_size]
  have hv : (F.entry p.code M cu).mem.rodata.vaddr = (if p.program.text.ver = .v3 then 0 else p.roVaddr : UInt64) := by
    show (if p.program.text.prog.version = .v3 then 0 else p.roVaddr : UInt64) = _; rw [v1]
  have h10 : (F.entry p.code M cu).getReg 10 = entryR10 p.program.text.ver := by
    show F.regs[10]! = _; rw [hr, ← v1]; rfl
  refine ⟨⟨Nat.le_of_eq hF.2.2.1.symm, rfl, rfl⟩, ?_, ?_⟩
  · exact {
      rodata := fun h => by rw [hv]; cases hq : p.program.text.ver <;> rw [hq] at h <;> first | (cases h; done) | rfl
      low := by rw [hv]; exact K.low
      ro := rfl, stack := rfl, heap := rfl, input := rfl
      size := fun rid => by
        cases rid with
        | stack => show (F.entry p.code M cu).mem.stack.data.size ≤ _; omega
        | input => show (F.entry p.code M cu).mem.input.data.size ≤ _; have := hF.2.2.2.1; omega
        | heap => show (F.entry p.code M cu).mem.heap.data.size ≤ _; have := hF.2.2.2.2.2; omega
        | rodata => exact K.ro
      count := Nat.zero_le _
      extLen := fun i hi => absurd hi (Nat.not_lt_zero _)
      sorted := fun i j _ hj => absurd hj (Nat.not_lt_zero _)
      nowrap := fun i hi => absurd hi (Nat.not_lt_zero _)
      apart := fun i hi => absurd hi (Nat.not_lt_zero _) }
  · refine ⟨rfl, by omega, ?_⟩
    have hm : Trjitt.Ir.maxFrameIdx p.program.text.cfg = 63 := by unfold Trjitt.Ir.maxFrameIdx; rw [K.depth]
    have hb : (callFrameBump p.program.text.ver p.program.text.cfg).toNat = if p.program.text.ver.manualStackFrameBump then 0 else 4096 := by
      unfold callFrameBump; rw [p.program.text.hcfg.noGaps, K.size]; split <;> rfl
    rw [hz, h10]
    constructor
    · rw [K.size]; cases p.program.text.ver <;> decide
    · rw [hm, hb]; cases p.program.text.ver <;> decide
    · decide

/-- **Every program the runtime starts begins where its image may be called.** -/
theorem starts (h : ∀ i : Fin t.programs.size, t.programs[i].Ok) : Starts (fun c : Invocation t => c.program.program) (runtime t) := fun {c h' vm c' v} e => by
  have k := ask_told c h' vm
  rw [show ask c h' vm = _ from e] at k
  obtain ⟨-, -, M, data, hF, hr, hs, hv⟩ := k
  rw [hv]; exact entry_begins (h c'.index) hF hr hs M _

/-! ## 6. The theorems for it -/

/-- The runtime's own syscalls and store faults on x86-64, by a host that exists. -/
abbrev hosts_x64 (arch : X64Arch) (t : Transaction) : X64.Hosts arch (fun c : Invocation t => c.program.program) (runtime t) := fun _ c _ => X64HostOracle.memoryHost _ _ _ (own_memory c)
abbrev hosts_arm64 (t : Transaction) : Arm64.Hosts (fun c : Invocation t => c.program.program) (runtime t) := fun _ c _ hw hb => Arm64SlowMem.memoryHost _ _ hw (own_memory c) hb

/-- **A Solana program and the programs it calls, compiled for x86-64.** What is asked of the programs is that they are deployed as Solana does and that every image is below
    715 MB. An invocation that begins in state `vm` on `fuel - 1` units at most, with calls at most `d` deep, ends in native code as on the reference interpreter. Solana allows
    `d = 4`, and 1,400,000 units, far inside `UnitsOk`. -/
theorem solana_x64 (arch : X64Arch) (ok : ∀ i : Fin t.programs.size, t.programs[i].Ok) (small : ∀ i : Fin t.programs.size, 3 * (t.programs[i].program.image 2).code.size < 2 ^ 31) (d : Nat)
    (c : Invocation t) {vm vmF : VmState} (B : Begins c.program.program.text vm) (hu : UnitsOk vm) {fuel : Nat} (hf : vm.cu.toInt < fuel) {code : ExitCode}
    (hrun : runFuel c.program.program.text.prog (cpi (progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel vm = .halt code vmF) :
    ∃ (a : X64Adequacy.X64Abi) (m m' : X64AdequacyBundle.HostedState) (k : Nat), X64.Called arch a c.program.program vm m ∧
      StepN (X64.machine arch _ _ (hosts_x64 arch t) d c a) k m m' ∧ X64Adequacy.atCleanReturn a m'.1.1 ∧
      Reads (X64Adequacy.readExitCode a m'.1.1) (X64Adequacy.readRemCu a m'.1.1) (X64Adequacy.readHaltPc a m'.1.1) (X64Adequacy.readRetR0 a m'.1.1) code vmF ∧
      (code = .ok → X64ProgramMem.HostReads a vmF.mem m'.1.1 ∧ m'.2 = .of vmF) := by
  have Z : X64.Setting arch (fun c : Invocation t => c.program.program) (runtime t) (hosts_x64 arch t) :=
    ⟨runtime_wf t, starts ok, fun _ c _ => X64HostOracle.memoryHost_serves _ _ _ (own_memory c), fun c => small c.index⟩
  obtain ⟨a, m, wf, room, fits, quiet, C⟩ := X64.enter arch c.program.program (small c.index) B hu
  obtain ⟨k, m', -, h1, h2, h3, h4⟩ := cpi_image_x64 Z d c wf room fits (fun h => by rw [quiet] at h; cases h) B.start C hf hrun
  exact ⟨a, m, m', k, C, h1, h2, h3, h4⟩

/-- **The same for ARM64.** What is asked of an image is that the compiler gives one. -/
theorem solana_arm64 (ok : ∀ i : Fin t.programs.size, t.programs[i].Ok) (made : ∀ i : Fin t.programs.size, (t.programs[i].program.image 1).code.size ≠ 0) (d : Nat)
    (c : Invocation t) {vm vmF : VmState} (B : Begins c.program.program.text vm) {fuel : Nat} (hf : vm.cu.toInt < fuel) {code : ExitCode}
    (hrun : runFuel c.program.program.text.prog (cpi (progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel vm = .halt code vmF) :
    ∃ (p : Arm64AdequacyBundle.Arm64Site) (env : Arm64HostOracle.HostEnv) (m m' : Arm64AdequacyBundle.ArmHostedState) (k : Nat), Arm64.Called p env c.program.program vm m ∧
      StepN (Arm64.machine _ _ (hosts_arm64 t) d c env) k m m' ∧ Arm64AdequacyBundle.atCleanReturn p m' ∧
      Reads (Arm64AdequacyBundle.readExitCode p m') (Arm64AdequacyBundle.readRemCu p m') (Arm64AdequacyBundle.readHaltPc p m') (Arm64AdequacyBundle.readRetR0 p m') code vmF ∧
      (code = .ok → Arm64ProgramSim.HostReads env vmF.mem m'.1 ∧ m'.2 = .of vmF) := by
  have Z : Arm64.Setting (fun c : Invocation t => c.program.program) (runtime t) (hosts_arm64 t) :=
    ⟨runtime_wf t, starts ok, fun _ c _ _ hb => Arm64SlowMem.memoryHost_serves _ _ _ (own_memory c) hb, fun c => made c.index⟩
  obtain ⟨p, env, m, quiet, C⟩ := Arm64.enter c.program.program B
  obtain ⟨k, m', -, h1, h2, h3, h4⟩ := cpi_image_arm64 Z d c (fun h => by rw [quiet] at h; cases h) B.start C hf hrun
  exact ⟨p, env, m, m', k, C, h1, h2, h3, h4⟩

#trjitt_verify_axioms runtime_wf
#trjitt_verify_axioms starts
#trjitt_verify_axioms solana_x64
#trjitt_verify_axioms solana_arm64

end Trjitt.CpiSolana
