import Trjitt.ElfWrite
import Trjitt.MainnetInputs
import Trjitt.Decompile.Memory
import Trjitt.Decompile.TokenAccount
import Trjitt.Decompile.SymPlan
import Trjitt.Ir.PassBase

/-!
# Proof-Producing Bytecode Decompilation for Solana sBPF v3 (`e_flags = 3`)

Connects strict SIMD-0189 / SIMD-0178 / SIMD-0377 sBPF v3 ELF64 binaries
(`e_flags = 3`, `.rodata` mapped at lower virtual address `0x0`, executable
`.text` at `0x1_0000_0000`, contiguous 4096-byte call frames without stack gaps,
`BPF_JMP32` class `0x06` 32-bit branches, and static syscalls `src = 0` vs
PC-relative internal calls `src = 1`) directly from raw ELF bytes through
`parseElf` and `verifyProgramWithConfig` (`AgaveConfig.forElf`) to `Sbpf.runFuel`:

1. **Reusable sBPF v3 ELF Certificate & Symbolic Bridge (`V3Certificate`, `certifyV3`)**:
   - Discharges `parseElf`, `image.version = .v3`, `image.rodataVaddr = 0`,
     `verifyProgramWithConfig ... (AgaveConfig.forElf image) = .ok prog`,
     `Agrees` (`V3Certificate.agrees`), and initial VM relation `Rel` against
     `MainnetBench.scenarioVm` (`V3Certificate.entry_rel`, `V3Certificate.entry_rel_sym`).
   - Provides step-exact symbolic execution (`runExact`, `runExact_sound`),
     universal store-log memory reconstruction (`rel_input_eq_apply`), boolean kernel
     path checkers (`checkV3Exit`, `checkV3Stop`), and `Clock` sysvar discharge
     (`clockVars`, `svRel_clock`, `sys_ok_clock`) for static syscalls.
2. **Self-Contained Certified sBPF v3 Vault ELF (`v3VaultElf`)**:
   - Complete 664-byte strict sBPF v3 ELF64 `.so` (`e_flags = 3`, two `PT_LOAD`
     segments: `PF_R` `.rodata` at `0x0` holding the 32-byte owner pubkey and
     8-byte `"V3VAULT1"` magic discriminator, and `PF_X` `.text` at `0x1_0000_0000`
     exercising `JMP32` `0x56`/`0x16` branches, `.rodata` lower-VA loads,
     SIMD-0460 `owner` + `data_len` validation, checked 64-bit deposit/withdrawal,
     and distinct nonzero error returns).
-/

namespace Trjitt.Decompile.V3
open Sbpf MainnetBench SvmSyscalls Layout Sym Token

set_option maxRecDepth 48000

/-! ## 1. sBPF v3 Runtime Configuration & Verified ELF Certificate (`V3Certificate`) -/

/-- Canonical runtime `AgaveConfig` for loaded sBPF v3 ELFs (`textVaddr = 0x1_0000_0000`,
64 call depth, 4096-byte contiguous frames without v0 stack frame gaps). -/
def v3Cfg : AgaveConfig :=
  { textVaddr := 0x100000000, maxCallDepth := 64, stackFrameSize := 4096,
    enableStackFrameGaps := false }

/-- In sBPF v3 (`Version.v3.lowerRodataVaddr = true`, `Version.v3.stackFrameGaps = false`),
`AgaveConfig.forElf` equals `v3Cfg` under every `vasAdjust` feature setting. -/
theorem v3Cfg_forElf {img : LoadedElf} (hv : img.version = .v3) (vasAdjust : Bool := false) :
    AgaveConfig.forElf img vasAdjust = v3Cfg := by
  simp [AgaveConfig.forElf, hv, Version.lowerRodataVaddr, Version.stackFrameGaps, v3Cfg]

/-- Check one sBPF v3 instruction slot against `decodeAtWithMode .v3 text pc true`
(matching `verifyProgramWithConfig .v3`, where `Version.v3.staticSyscalls = true`). -/
def checkV3Slot (text : ByteArray) (pc : Nat) : Option Insn → Bool
  | none => true
  | some i =>
    match readRawWord text pc with
    | some w => w.opc != 0 && decide ((decodeAtWithMode .v3 text pc true).toOption = some i)
    | none => false

def checkV3RunSlots (text : ByteArray) (s : Nat) (a : Array (Option Insn)) : Bool :=
  (List.range a.size).all fun k => checkV3Slot text (s + k) a[k]!

def checkV3Code (text : ByteArray) (code : Code) : Bool :=
  code.all fun p => checkV3RunSlots text p.1 p.2

def checkV3Ro (rodata : ByteArray) (ro : List (Nat × UInt8)) : Bool :=
  ro.all fun p => decide (p.1 < rodata.size) && (rodata.get! p.1 == p.2)

def hasInternalCall (p : VerifiedProgram) : Bool :=
  p.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false

def v3StackSize (internalCalls : Bool) : Nat :=
  if !internalCalls then 4096 else 65536

theorem checkV3Slot_fetch {p : VerifiedProgram} {text : ByteArray}
    (hd : Decoded p .v3 text true) {pc : Nat} {i : Insn}
    (h : checkV3Slot text pc (some i) = true) : Fetch p pc i := by
  dsimp only [checkV3Slot] at h
  cases hw : readRawWord text pc with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    dsimp only at h
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    have hdec : decodeAtWithMode .v3 text pc true = .ok i := by
      cases e : decodeAtWithMode .v3 text pc true with
      | error _ => simp [e, Except.toOption] at h
      | ok j =>
        have : some j = some i := by simpa [e, Except.toOption] using h.2
        cases this
        rfl
    exact hd.fetch hw h.1 hdec

theorem checkV3Code_fetch {p : VerifiedProgram} {text : ByteArray}
    (hd : Decoded p .v3 text true) :
    ∀ (tbl : Code) {pc : Nat} {i : Insn},
      checkV3Code text tbl = true →
      tbl.fetch pc = some i → Fetch p pc i
  | [], _, _, _, hf => by simp [Code.fetch] at hf
  | (s, a) :: rest, pc, i, hall, hf => by
    unfold checkV3Code at hall
    rw [List.all_cons, Bool.and_eq_true] at hall
    rw [Code.fetch.eq_2] at hf
    split at hf
    · have hk : pc - s < a.size := by omega
      have hslot := List.all_eq_true.mp hall.1 (pc - s) (List.mem_range.mpr hk)
      rw [show s + (pc - s) = pc by omega] at hslot
      cases ha : a[pc - s]! with
      | none => simp [ha] at hf
      | some j =>
        simp only [ha, pure, Option.bind_eq_bind, Option.bind_some,
          Option.join_some, Option.some.injEq] at hf
        subst hf
        rw [ha] at hslot
        exact checkV3Slot_fetch hd hslot
    · exact checkV3Code_fetch hd rest hall.2 hf

/-- Verified sBPF v3 ELF certificate under `AgaveConfig.forElf`. -/
structure V3Certificate (elf : ByteArray) (code : Code) (ro : List (Nat × UInt8))
    (entryPc roSize : Nat) (internalCalls : Bool) where
  image    : LoadedElf
  prog     : VerifiedProgram
  loaded   : parseElf elf = .ok image
  version  : image.version = .v3
  start    : image.entryPc = entryPc
  textAddr : image.textVaddr = 0x100000000
  roAddr   : image.rodataVaddr = 0
  roLen    : image.rodata.size = roSize
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  calls    : hasInternalCall prog = internalCalls
  codeOk   : checkV3Code image.text code = true
  roOk     : checkV3Ro image.rodata ro = true

/-- Executable sBPF v3 ELF certification procedure. -/
def certifyV3 (elf : ByteArray) (code : Code) (ro : List (Nat × UInt8))
    (entryPc roSize : Nat) (internalCalls : Bool) :
    Except String (V3Certificate elf code ro entryPc roSize internalCalls) := do
  match hl : parseElf elf with
  | .error _ => throw "sBPF v3 ELF parse failed"
  | .ok image =>
    if hv : image.version = .v3 then
      if he : image.entryPc = entryPc then
        if ht : image.textVaddr = 0x100000000 then
          if hr : image.rodataVaddr = 0 then
            if hs : image.rodata.size = roSize then
              if hc : checkV3Code image.text code = true then
                if hro : checkV3Ro image.rodata ro = true then
                  match hp : verifyProgramWithConfig image.version image.text image.entryPc
                      (AgaveConfig.forElf image) with
                  | .error _ => throw "sBPF v3 bytecode verification failed"
                  | .ok p =>
                    if hcall : hasInternalCall p = internalCalls then
                      return ⟨image, p, hl, hv, he, ht, hr, hs, hp, hcall, hc, hro⟩
                    else throw "sBPF v3 internal-call flag mismatch"
                else throw "sBPF v3 rodata slice mismatch"
              else throw "sBPF v3 text slice mismatch"
            else throw "sBPF v3 unexpected rodata size"
          else throw "sBPF v3 expected lower rodata vaddr 0x0"
        else throw "sBPF v3 expected text vaddr 0x100000000"
      else throw "sBPF v3 unexpected entry PC"
    else throw "expected sBPF v3 ELF (e_flags = 3)"

def mkV3Ctx (code : Code) (ro : List (Nat × UInt8)) (roSize : Nat) (internalCalls : Bool)
    (known : List (Nat × UInt8)) (inputSize : Nat)
    (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (height : Nat := 1) (crypto : Crypto := {}) : Ctx :=
  { ver := .v3, cfg := v3Cfg, code,
    stack := ⟨0x200000000, v3StackSize internalCalls⟩,
    heap := ⟨0x300000000, 32768⟩,
    input := ⟨0x400000000, inputSize⟩,
    rodata := ⟨0, roSize⟩,
    known, ro, keys, sysvars, height, crypto }

def v3EntrySt (entryPc : Nat) (r2 : UInt64 := 0) : St :=
  { pc := entryPc,
    regs := #[.k 0, .k 0x400000000, .k r2, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000],
    frames := #[], stack := [], heap := [], input := [], used := 0, steps := 0 }

/-- Closed symbolic entry state holding `E.var r2Var` in `r2`, allowing one closed symbolic
evaluation to cover every `r2 : UInt64`. -/
def v3EntryStSym (entryPc : Nat) (r2Var : Nat := 0) : St :=
  { pc := entryPc,
    regs := #[.k 0, .k 0x400000000, .var r2Var, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000],
    frames := #[], stack := [], heap := [], input := [], used := 0, steps := 0 }

def v3Env (b : ByteArray) (vars : List UInt64 := []) (crypto : Crypto := {}) : Env :=
  { ver := .v3, input := b, vars, crypto }

theorem V3Certificate.decoded {elf : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {entryPc roSize : Nat} {internalCalls : Bool}
    (c : V3Certificate elf code ro entryPc roSize internalCalls) :
    Decoded c.prog .v3 c.image.text true ∧ c.prog.entryPc = entryPc ∧ c.prog.cfg = v3Cfg := by
  have hv := c.verified
  rw [c.version, c.start] at hv
  obtain ⟨hd, he, hcfg⟩ := decoded_config _ hv
  exact ⟨hd, he, hcfg.trans (v3Cfg_forElf c.version)⟩

theorem V3Certificate.agrees {elf : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {entryPc roSize : Nat} {internalCalls : Bool}
    (c : V3Certificate elf code ro entryPc roSize internalCalls)
    (known : List (Nat × UInt8)) (inputSize : Nat)
    (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (height : Nat := 1) (crypto : Crypto := {}) :
    Agrees (mkV3Ctx code ro roSize internalCalls known inputSize keys sysvars height crypto) c.prog where
  ver := c.decoded.1.version.symm
  cfg := c.decoded.2.2.symm
  code := fun _ _ hf => checkV3Code_fetch c.decoded.1 code c.codeOk hf

private theorem lookup_mem {l : List (Nat × UInt8)} {j : Nat} {v : UInt8}
    (h : lookup l j = some v) : (j, v) ∈ l := by
  induction l with
  | nil => simp [lookup] at h
  | cons p rest ih =>
    obtain ⟨i, w⟩ := p
    simp only [lookup] at h
    split at h
    · rename_i hij; cases h; subst hij; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem V3Certificate.entry_rel {elf : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {entryPc roSize : Nat} {internalCalls : Bool}
    (c : V3Certificate elf code ro entryPc roSize internalCalls)
    (b : ByteArray) (known : List (Nat × UInt8)) (inputSize : Nat)
    (cu : Int64) (r2 : UInt64 := 0) (vars : List UInt64 := [])
    (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (height : Nat := 1) (crypto : Crypto := {})
    (hsz : b.size = inputSize) (hkn : ∀ p ∈ known, b.get! p.1 = p.2) :
    Rel (mkV3Ctx code ro roSize internalCalls known inputSize keys sysvars height crypto)
      (v3Env b vars crypto) cu.toInt (v3EntrySt entryPc r2)
      (scenarioVm c.image c.prog b cu r2) := by
  obtain ⟨_, hentry, _⟩ := c.decoded
  have hcall : hasInternalCall c.prog = internalCalls := c.calls
  unfold hasInternalCall at hcall
  refine {
    pc := by simp [scenarioVm, v3EntrySt, hentry]
    nregs := by simp [scenarioVm]
    nsym := by simp [v3EntrySt]
    regs := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [scenarioVm, v3EntrySt, c.version, Version.manualStackFrameBump, E.eval]
    nframes := by simp [scenarioVm, v3EntrySt]
    frames := fun i hi => by simp [v3EntrySt] at hi
    cu := by simp [scenarioVm, v3EntrySt]
    stack := {
      vaddr := by simp [scenarioVm, mkV3Ctx]
      size := by
        change (zeroByteArray (if !hasInternalCall c.prog then 4096
          else if c.image.version.stackFrameGaps then 131072 else 65536)).size =
          v3StackSize internalCalls
        rw [c.calls, c.version]
        cases internalCalls <;> simp [v3StackSize, Version.stackFrameGaps]
      writable := by simp [scenarioVm]
      bytes := fun j _ => by
        simp [scenarioVm, v3EntrySt, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!]
    }
    heap := {
      vaddr := by simp [scenarioVm, mkV3Ctx]
      size := by simp [scenarioVm, mkV3Ctx]
      writable := by simp [scenarioVm]
      bytes := fun j _ => by
        simp [scenarioVm, v3EntrySt, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!]
    }
    input := {
      vaddr := by simp [scenarioVm, mkV3Ctx]
      size := by simp [scenarioVm, mkV3Ctx, hsz]
      writable := by simp [scenarioVm]
      bytes := fun j _ => by
        simp only [scenarioVm, v3EntrySt, St.cell, Log.byteAt, mkV3Ctx]
        cases hlk : lookup known j with
        | some v =>
          have hm := lookup_mem hlk
          have hb := hkn (j, v) hm
          simp [E.eval, hb]
        | none =>
          simp [E.eval, v3Env]
    }
    rodata := {
      vaddr := by simp [scenarioVm, mkV3Ctx, c.version, Version.lowerRodataVaddr]
      size := by simp [scenarioVm, mkV3Ctx, c.roLen]
      bytes := fun j v hlk _ => by
        have hm := lookup_mem hlk
        have hall := List.all_eq_true.mp c.roOk (j, v) hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        simpa [scenarioVm] using hall.2
    }
    next := by simp [scenarioVm, mkV3Ctx]
    ext := fun i hi => by simp [mkV3Ctx] at hi
  }

theorem V3Certificate.entry_rel_sym {elf : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {entryPc roSize : Nat} {internalCalls : Bool}
    (c : V3Certificate elf code ro entryPc roSize internalCalls)
    (b : ByteArray) (known : List (Nat × UInt8)) (inputSize : Nat)
    (cu : Int64) (r2 : UInt64) (r2Var : Nat) (vars : List UInt64)
    (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (height : Nat := 1) (crypto : Crypto := {})
    (hr2 : vars.getD r2Var 0 = r2)
    (hsz : b.size = inputSize) (hkn : ∀ p ∈ known, b.get! p.1 = p.2) :
    Rel (mkV3Ctx code ro roSize internalCalls known inputSize keys sysvars height crypto)
      (v3Env b vars crypto) cu.toInt (v3EntryStSym entryPc r2Var)
      (scenarioVm c.image c.prog b cu r2) := by
  have hbase := c.entry_rel b known inputSize cu r2 vars keys sysvars height crypto hsz hkn
  refine { hbase with
    nsym := by simp [v3EntryStSym]
    regs := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [scenarioVm, v3EntryStSym, E.eval]
      · simp [scenarioVm, v3EntryStSym, E.eval]
      · change r2 = vars.getD r2Var 0; exact hr2.symm
      all_goals simp [scenarioVm, v3EntryStSym, c.version, Version.manualStackFrameBump, E.eval]
  }

/-! ## 2. Step-Exact Symbolic Execution (`runExact`), Store-Log Reconstruction, & Monotonicity -/

/-- Step-exact symbolic execution of `k` instructions to either `stop` (when `k = 0`) or the
outermost `exit` (on the `k`-th step). -/
def runExact (cx : Ctx) (stop : Nat → Bool) (budget : Nat) :
    Nat → St → List Bool → List Cond → Except String (Out × List Bool × List Cond)
  | 0, σ, hints, conds =>
    if stop σ.pc then .ok (.next σ, hints, conds) else .error "expected stop PC"
  | k + 1, σ, hints, conds =>
    if stop σ.pc then .error "stopped before step count"
    else match Sym.step cx none σ hints with
      | .error e => .error e
      | .ok (.exit t, h, c) =>
        if k == 0 && t.used ≤ budget then .ok (.exit t, h, c ++ conds)
        else .error "exit step count or budget mismatch"
      | .ok (.next t, h, c) =>
        if t.used ≤ budget then runExact cx stop budget k t h (c ++ conds)
        else .error "compute budget exceeded"

private theorem runExact_acc (cx : Ctx) (stop : Nat → Bool) (budget : Nat) :
    ∀ (k : Nat) (σ : St) (hints : List Bool) (acc : List Cond)
      (o : Out) (h' : List Bool) (conds : List Cond),
      runExact cx stop budget k σ hints acc = .ok (o, h', conds) →
      ∀ x ∈ acc, x ∈ conds
  | 0, σ, hints, acc, o, h', conds, h => by
    unfold runExact at h
    split at h <;> cases h
    exact fun _ hx => hx
  | k + 1, σ, hints, acc, o, h', conds, h => by
    unfold runExact at h
    split at h; · cases h
    cases hst : Sym.step cx none σ hints with
    | error _ => rw [hst] at h; cases h
    | ok r =>
      obtain ⟨o1, h1, c1⟩ := r
      rw [hst] at h
      cases o1 with
      | exit t =>
        dsimp only at h
        split at h <;> cases h
        exact fun _ hx => List.mem_append_right _ hx
      | next t =>
        dsimp only at h
        split at h
        · exact fun x hx =>
            runExact_acc cx stop budget k t h1 (c1 ++ acc) o h' conds h x
              (List.mem_append_right _ hx)
        · cases h

/-- `runExact` executes in **exact** `k` reference sBPF steps (`runFuel p sys (k + fuel) s = o.after p sys fuel s'`). -/
theorem runExact_sound {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env}
    {c0 : Int} {stop : Nat → Bool} {budget : Nat} {sv : SysvarTable}
    (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0) :
    ∀ (k : Nat) (σ : St) (s : VmState) (hints : List Bool) (acc : List Cond)
      (o : Out) (h' : List Bool) (conds : List Cond),
      Rel cx ρ c0 σ s →
      runExact cx stop budget k σ hints acc = .ok (o, h', conds) →
      (∀ x ∈ conds, x.holds ρ) →
      ∃ s', Rel cx ρ c0 o.st s' ∧
        ∀ fuel, runFuel p sys (k + fuel) s = o.after p sys fuel s' := by
  intro k
  induction k with
  | zero =>
    intro σ s hints acc o h' conds hR h _
    unfold runExact at h
    split at h <;> cases h
    exact ⟨s, hR, fun _ => by simp [Out.after]⟩
  | succ k ih =>
    intro σ s hints acc o h' conds hR h hc
    unfold runExact at h
    split at h; · cases h
    cases hst : Sym.step cx none σ hints with
    | error _ => rw [hst] at h; cases h
    | ok r =>
      obtain ⟨o1, h1, c1⟩ := r
      rw [hst] at h
      cases o1 with
      | exit t =>
        dsimp only at h
        split at h
        · rename_i hkb
          cases h
          rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkb
          rcases hkb with ⟨rfl, hused⟩
          have hres := step_sound ha hv hsys hsv hR hst
            (fun x hx => hc x (List.mem_append_left _ hx)) hcr
            (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
          cases hstep : stepInsn p sys s with
          | cont s1 => rw [hstep] at hres; exact hres.elim
          | halt code s1 =>
            rw [hstep] at hres
            cases code <;> first
              | exact hres.elim
              | exact ⟨s1, hres, fun fuel => by
                  rw [Nat.add_comm, runFuel, hstep]; rfl⟩
        · cases h
      | next t =>
        dsimp only at h
        split at h
        · rename_i hused
          have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx =>
            hc x (runExact_acc cx stop budget k t h1 (c1 ++ acc) o h' conds h x
              (List.mem_append_left _ hx))
          have hres := step_sound ha hv hsys hsv hR hst hc1 hcr
            (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
          cases hstep : stepInsn p sys s with
          | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
          | cont s1 =>
            rw [hstep] at hres
            obtain ⟨s', hR', hk⟩ := ih t s1 h1 (c1 ++ acc) o h' conds hres h hc
            refine ⟨s', hR', fun fuel => ?_⟩
            rw [show (k + 1) + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
            dsimp only
            exact hk fuel
        · cases h

/-- A context with `keys = []` places zero obligations on `sys : SyscallHandler`. -/
theorem sys_ok_empty (cfg : AgaveConfig) (sv : SysvarTable) (h : Nat) (cr : Crypto)
    (sys : SyscallHandler) : SysOkOn [] cfg sv h cr sys where
  memcpy := by intro hk; cases hk
  memmove := by intro hk; cases hk
  memset := by intro hk; cases hk
  memcmp := by intro hk; cases hk
  log := by intro hk; cases hk
  typed := by intro _ _ _ _ _ _ hk; cases hk
  getSysvar := by intro hk; cases hk
  stackHeight := by intro hk; cases hk
  create := by intro hk; cases hk
  find := by intro hk; cases hk
  logPubkey := by intro hk; cases hk
  logData := by intro hk; cases hk

/-- Five 64-bit little-endian words of a 40-byte Solana `Clock` sysvar (`slot`,
`epoch_start_timestamp`, `epoch`, `leader_schedule_epoch`, `unix_timestamp`). -/
def clockVars (clockBytes : ByteArray) : List UInt64 :=
  [readU64LE clockBytes 0, readU64LE clockBytes 8, readU64LE clockBytes 16,
   readU64LE clockBytes 24, readU64LE clockBytes 32]

def clockSvShape : SvShape := ⟨SYSVAR_CLOCK_ID, 0, 40⟩

theorem svRel_clock {cx : Ctx} {b clockBytes : ByteArray} {extra : List UInt64}
    {cr : Crypto} {sv : SysvarTable}
    (hsysv : cx.sysvars = [clockSvShape])
    (hfind : sv.find SYSVAR_CLOCK_ID = some clockBytes)
    (hsz : clockBytes.size = 40) :
    SvRel cx (v3Env b (clockVars clockBytes ++ extra) cr) sv := by
  intro sh hmem
  rw [hsysv, List.mem_singleton] at hmem
  subst hmem
  refine ⟨clockBytes, hfind, hsz, fun j hj => ?_⟩
  change j < 40 at hj
  have hq : j / 8 < 5 := by omega
  have hr : j % 8 < 8 := by omega
  have hword : (clockVars clockBytes ++ extra).getD (0 + j / 8) 0 =
      readU64LE clockBytes (8 * (j / 8)) := by
    have : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [clockVars, h]
  have hb := congrArg UInt64.toUInt8
    (Sym.bsel_rd clockBytes .b8 (8 * (j / 8)) (j % 8) (by change j % 8 < 8; exact hr))
  dsimp only [readInput] at hb
  rw [show 8 * (j / 8) + j % 8 = j by omega, UInt8.toUInt8_toUInt64] at hb
  simp only [SvShape.byte, clockSvShape, E.eval, v3Env, hword]
  exact hb.symm

theorem sys_ok_clock (sc : SyscallCfg) (hal : sc.checkAligned = true) :
    SysOkOn [SYS_SOL_GET_CLOCK_SYSVAR] sc.vm sc.sysvars sc.stackHeight sc.crypto
      (solanaBuiltinSyscallHandler sc) :=
  sys_ok_builtin_on [SYS_SOL_GET_CLOCK_SYSVAR] sc hal

/-- Universal input-memory reconstruction: whenever `Rel cx ρ c0 t s'` holds, `ρ.input.size = cx.input.size`,
`cx.known` agrees with `ρ.input`, and every store in `t.input` fits within `cx.input.size`,
`s'.mem.input.data` equals `Sym.apply ρ t.input ρ.input`. -/
theorem apply_size (ρ : Env) : ∀ (l : Log) (d : ByteArray), (Sym.apply ρ l d).size = d.size
  | [], _ => rfl
  | (_, _, _) :: l, d => by simp [Sym.apply, writeBytesLE_size, apply_size ρ l d]

private theorem apply_get! (cx : Ctx) (ρ : Env)
    (hkn : ∀ p ∈ cx.known, ρ.input.get! p.1 = p.2) :
    ∀ (l : Log), (∀ e ∈ l, e.1 + e.2.1.bytes.toNat ≤ ρ.input.size) →
      ∀ j < ρ.input.size,
        (Sym.apply ρ l ρ.input).get! j =
          (((match Log.byteAt l j with
             | some e => e
             | none => match lookup cx.known j with
                       | some v => .k v.toUInt64
                       | none => .byte j)).eval ρ).toUInt8
  | [], _, j, _ => by
    simp only [Sym.apply, Log.byteAt]
    cases hlk : lookup cx.known j with
    | some v =>
      have hm := lookup_mem hlk
      have hb := hkn (j, v) hm
      simp [E.eval, hb]
    | none => simp [E.eval]
  | (o, w, v) :: rest, hfit, j, hj => by
    have hhead : o + w.bytes.toNat ≤ ρ.input.size := hfit (o, w, v) List.mem_cons_self
    have hrest : ∀ e ∈ rest, e.1 + e.2.1.bytes.toNat ≤ ρ.input.size :=
      fun e he => hfit e (List.mem_cons_of_mem _ he)
    simp only [Sym.apply, Log.byteAt]
    rw [writeBytesLE_get! _ o j w (v.eval ρ) (by rw [apply_size]; exact hhead)]
    split
    · rw [mkBsel_eval]; rfl
    · exact apply_get! cx ρ hkn rest hrest j hj

theorem rel_input_eq_apply {cx : Ctx} {ρ : Env} {c0 : Int} {t : St} {s' : VmState}
    (hR : Rel cx ρ c0 t s') (hin : ρ.input.size = cx.input.size)
    (hkn : ∀ p ∈ cx.known, ρ.input.get! p.1 = p.2)
    (hfit : ∀ e ∈ t.input, e.1 + e.2.1.bytes.toNat ≤ cx.input.size) :
    s'.mem.input.data = Sym.apply ρ t.input ρ.input := by
  apply svBytes_ext
  · rw [hR.input.size, apply_size, hin]
  · intro j hj1
    have hj : j < cx.input.size := by rw [← hR.input.size]; exact hj1
    rw [hR.input.bytes j hj, apply_get! cx ρ hkn t.input (by simpa [hin] using hfit) j (by omega)]
    rfl

/-! ### Boolean Kernel Path Checkers (`checkV3Exit`, `checkV3Stop`) -/

/-- Decidable kernel path checker for an exact `steps`-instruction symbolic run ending at `exit`. -/
def checkV3Exit (cx : Ctx) (budget steps : Nat) (σ0 : St) (hints : List Bool)
    (expR0 : E) (expUsed : Nat) (expIn : Log) (expConds : List Cond) : Bool :=
  match runExact cx (fun _ => false) budget steps σ0 hints [] with
  | .ok (.exit t, [], conds) =>
    decide (t.regs[0]! = expR0) && decide (t.used = expUsed) &&
    decide (t.input = expIn) && decide (conds = expConds)
  | _ => false

/-- Decidable kernel path checker for an exact `preSteps`-instruction prefix stopping at `stopPc`. -/
def checkV3Stop (cx : Ctx) (stopPc budget preSteps : Nat) (σ0 : St) (hints : List Bool)
    (expUsed : Nat) (expConds : List Cond) : Bool :=
  match runExact cx (· == stopPc) budget preSteps σ0 hints [] with
  | .ok (.next t, [], conds) =>
    decide (t.pc = stopPc) && decide (t.regs[1]! = .k 0x400000000) &&
    decide (t.used = expUsed) && decide (t.input = []) && decide (conds = expConds)
  | _ => false

/-! ## 3. Self-Contained Certified sBPF v3 Vault Program (`v3VaultElf`) -/

def v3VaultElf : ByteArray := ByteArray.mk ⟨[
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x03, 0x00, 0xf7, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x03, 0x00, 0x00, 0x00, 0x40, 0x00, 0x38, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xb0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0xd8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xc0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xc0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x54, 0x4c, 0x55, 0x41, 0x56, 0x5f, 0x33, 0x56, 0x4d, 0x41, 0x52, 0x47, 0x4f, 0x52, 0x50, 0x5f,
  0x33, 0x56, 0x5f, 0x46, 0x50, 0x42, 0x53, 0x5f, 0x54, 0x45, 0x4e, 0x4e, 0x49, 0x41, 0x4d, 0x5f,
  0x56, 0x33, 0x56, 0x41, 0x55, 0x4c, 0x54, 0x31, 0x79, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x55, 0x02, 0x27, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x71, 0x12, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
  0x56, 0x02, 0x24, 0x00, 0xff, 0x00, 0x00, 0x00, 0x71, 0x12, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x16, 0x02, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x71, 0x12, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00,
  0x16, 0x02, 0x1e, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x79, 0x12, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x53, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x5d, 0x32, 0x19, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x12, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x53, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x5d, 0x32, 0x16, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x12, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x53, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x5d, 0x32, 0x13, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x12, 0x48, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x53, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x5d, 0x32, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x12, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x55, 0x02, 0x0d, 0x00, 0x10, 0x00, 0x00, 0x00,
  0x79, 0x12, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x53, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x5d, 0x32, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x12, 0x78, 0x28, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
  0x55, 0x02, 0x06, 0x00, 0x10, 0x00, 0x00, 0x00, 0x61, 0x14, 0x80, 0x28, 0x00, 0x00, 0x00, 0x00,
  0x79, 0x16, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x17, 0x88, 0x28, 0x00, 0x00, 0x00, 0x00,
  0x16, 0x04, 0x03, 0x00, 0x01, 0x00, 0x00, 0x00, 0x16, 0x04, 0x09, 0x00, 0x02, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xbf, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xb7, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xad, 0x68, 0xfb, 0xff, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x81, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00,
  0xad, 0x76, 0xf6, 0xff, 0x00, 0x00, 0x00, 0x00, 0x1f, 0x76, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x61, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
]⟩

def v3VaultProgramKey : Key :=
  ⟨0x56335f5641554c54, 0x5f50524f4752414d, 0x5f534250465f5633, 0x5f4d41494e4e4554⟩

def v3VaultProgramIdBytes : ByteArray :=
  v3VaultElf.extract 176 208

abbrev v3VaultMagic : UInt64 := 0x31544c5541563356

def vaultRo : ByteArray := ⟨⟨[84, 76, 85, 65, 86, 95, 51, 86, 77, 65, 82, 71, 79, 82, 80, 95, 51, 86, 95, 70, 80, 66, 83, 95, 84, 69, 78, 78, 73, 65, 77, 95, 86, 51, 86, 65, 85, 76, 84, 49]⟩⟩

def v3VaultRoTable : List (Nat × UInt8) :=
  (List.range 40).map fun i => (i, vaultRo.get! i)

def v3VaultCode : Code := [
  (0, #[
    some (.ldx .b8 2 1 0),
    some (.alu64Imm .mov 0 1),
    some (.jcc64Imm .ne 2 39 1),
    some (.ldx .b1 2 1 8),
    some (.alu64Imm .mov 0 2),
    some (.jcc32Imm .ne 2 36 255),
    some (.ldx .b1 2 1 9),
    some (.alu64Imm .mov 0 3),
    some (.jcc32Imm .eq 2 33 0),
    some (.ldx .b1 2 1 10),
    some (.alu64Imm .mov 0 4),
    some (.jcc32Imm .eq 2 30 0),
    some (.alu64Imm .mov 5 0),
    some (.alu64Imm .mov 0 5),
    some (.ldx .b8 2 1 48),
    some (.ldx .b8 3 5 0),
    some (.jcc64Reg .ne 2 3 25),
    some (.ldx .b8 2 1 56),
    some (.ldx .b8 3 5 8),
    some (.jcc64Reg .ne 2 3 22),
    some (.ldx .b8 2 1 64),
    some (.ldx .b8 3 5 16),
    some (.jcc64Reg .ne 2 3 19),
    some (.ldx .b8 2 1 72),
    some (.ldx .b8 3 5 24),
    some (.jcc64Reg .ne 2 3 16),
    some (.ldx .b8 2 1 88),
    some (.alu64Imm .mov 0 6),
    some (.jcc64Imm .ne 2 13 16),
    some (.ldx .b8 2 1 96),
    some (.ldx .b8 3 5 32),
    some (.alu64Imm .mov 0 7),
    some (.jcc64Reg .ne 2 3 9),
    some (.ldx .b8 2 1 10360),
    some (.alu64Imm .mov 0 8),
    some (.jcc64Imm .ne 2 6 16),
    some (.ldx .b4 4 1 10368),
    some (.ldx .b8 6 1 104),
    some (.ldx .b8 7 1 10376),
    some (.jcc32Imm .eq 4 3 1),
    some (.jcc32Imm .eq 4 9 2),
    some (.alu64Imm .mov 0 9),
    some .exit,
    some (.alu64Reg .mov 8 6),
    some (.alu64Reg .add 8 7),
    some (.alu64Imm .mov 0 10),
    some (.jcc64Reg .lt 8 6 (-5)),
    some (.stx .b8 1 8 104),
    some (.alu64Imm .mov 0 0),
    some .exit,
    some (.alu64Imm .mov 0 11),
    some (.jcc64Reg .lt 6 7 (-10)),
    some (.alu64Reg .sub 6 7),
    some (.stx .b8 1 6 104),
    some (.alu64Imm .mov 0 0),
    some .exit
  ])
]


set_option maxHeartbeats 2000000
def vaultText : ByteArray := ⟨⟨[121, 18, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 85, 2, 39, 0, 1, 0, 0, 0, 113, 18, 8, 0, 0, 0, 0, 0, 183, 0, 0, 0, 2, 0, 0, 0, 86, 2, 36, 0, 255, 0, 0, 0, 113, 18, 9, 0, 0, 0, 0, 0, 183, 0, 0, 0, 3, 0, 0, 0, 22, 2, 33, 0, 0, 0, 0, 0, 113, 18, 10, 0, 0, 0, 0, 0, 183, 0, 0, 0, 4, 0, 0, 0, 22, 2, 30, 0, 0, 0, 0, 0, 183, 5, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 5, 0, 0, 0, 121, 18, 48, 0, 0, 0, 0, 0, 121, 83, 0, 0, 0, 0, 0, 0, 93, 50, 25, 0, 0, 0, 0, 0, 121, 18, 56, 0, 0, 0, 0, 0, 121, 83, 8, 0, 0, 0, 0, 0, 93, 50, 22, 0, 0, 0, 0, 0, 121, 18, 64, 0, 0, 0, 0, 0, 121, 83, 16, 0, 0, 0, 0, 0, 93, 50, 19, 0, 0, 0, 0, 0, 121, 18, 72, 0, 0, 0, 0, 0, 121, 83, 24, 0, 0, 0, 0, 0, 93, 50, 16, 0, 0, 0, 0, 0, 121, 18, 88, 0, 0, 0, 0, 0, 183, 0, 0, 0, 6, 0, 0, 0, 85, 2, 13, 0, 16, 0, 0, 0, 121, 18, 96, 0, 0, 0, 0, 0, 121, 83, 32, 0, 0, 0, 0, 0, 183, 0, 0, 0, 7, 0, 0, 0, 93, 50, 9, 0, 0, 0, 0, 0, 121, 18, 120, 40, 0, 0, 0, 0, 183, 0, 0, 0, 8, 0, 0, 0, 85, 2, 6, 0, 16, 0, 0, 0, 97, 20, 128, 40, 0, 0, 0, 0, 121, 22, 104, 0, 0, 0, 0, 0, 121, 23, 136, 40, 0, 0, 0, 0, 22, 4, 3, 0, 1, 0, 0, 0, 22, 4, 9, 0, 2, 0, 0, 0, 183, 0, 0, 0, 9, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 191, 104, 0, 0, 0, 0, 0, 0, 15, 120, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 10, 0, 0, 0, 173, 104, 251, 255, 0, 0, 0, 0, 123, 129, 104, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 11, 0, 0, 0, 173, 118, 246, 255, 0, 0, 0, 0, 31, 118, 0, 0, 0, 0, 0, 0, 123, 97, 104, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]⟩⟩



def vaultHeader (image : LoadedElf) : Bool :=
  decide (image.version = .v3) && decide (image.entryPc = 0) &&
  decide (image.textVaddr = 0x100000000) && decide (image.rodataVaddr = 0) &&
  decide (image.rodata.data.toList = vaultRo.data.toList) &&
  decide (image.text.data.toList = vaultText.data.toList)

theorem vault_loaded :
    (match parseElf v3VaultElf with
    | .ok image => vaultHeader image
    | .error _ => false) = true := by decide +kernel

#trjitt_verify_axioms vault_loaded
end Trjitt.Decompile.V3
