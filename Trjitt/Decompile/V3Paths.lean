import Trjitt.Decompile.V3Size
import Trjitt.Decompile.HigherOrderCF

namespace Trjitt.Decompile.V3
open Sbpf MainnetBench SvmSyscalls Sym HigherOrderCF
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

/-- Each leaf gives the exact result, cost and newest-first writes. -/
structure Exit where
  code : UInt64
  steps : Nat
  stores : Log := []

/-- A decision tree over initial bytes. Branch operands are independent of
the hint list consumed by the symbolic executor. -/
inductive Decision where
  | ret (e : Exit)
  | test (w32 : Bool) (cmp : JmpCond) (a b : E) (yes no : Decision)

def Decision.select (ρ : Env) : Decision → Exit
  | .ret e => e
  | .test w c a b yes no =>
    if evalJcc w c (a.eval ρ) (b.eval ρ) then yes.select ρ else no.select ρ

def Decision.check (cx : Ctx) (budget : Nat) :
    Decision → List Bool → List Cond → Bool
  | .ret e, hs, cs =>
    (e.stores.all fun w => decide (w.1 + w.2.1.bytes.toNat ≤ cx.input.size)) &&
    checkV3Exit cx budget e.steps (v3EntryStSym 0) hs (.k e.code) e.steps e.stores cs
  | .test w c a b yes no, hs, cs =>
    yes.check cx budget (hs ++ [true]) (.jcc w c a b true :: cs) &&
    no.check cx budget (hs ++ [false]) (.jcc w c a b false :: cs)

theorem Decision.path {cx : Ctx} {budget : Nat} {d : Decision}
    {hs : List Bool} {cs : List Cond} {ρ : Env}
    (hc : d.check cx budget hs cs) (hv : ∀ x ∈ cs, x.holds ρ) :
    ∃ hints conds, (∀ x ∈ conds, x.holds ρ) ∧
      (Decision.ret (d.select ρ)).check cx budget hints conds = true := by
  induction d generalizing hs cs with
  | ret => exact ⟨hs, cs, hv, hc⟩
  | test w c a b yes no iy ineg =>
    rw [check, Bool.and_eq_true] at hc
    rw [select]
    cases h : evalJcc w c (a.eval ρ) (b.eval ρ) with
    | true =>
      apply iy hc.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h
      · exact hv x hmem
    | false =>
      apply ineg hc.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h
      · exact hv x hmem

def Exit.result (e : Exit) (b : ByteArray) (cu : Int64) (r2 : UInt64) (t : VmState) :=
  t.getReg 0 = e.code ∧ t.cu.toInt = cu.toInt - e.steps ∧
  t.mem.input.data = Sym.apply (v3Env b [r2]) e.stores b

private theorem checked_exit {cx : Ctx} {budget : Nat} {e : Exit} {hs : List Bool} {cs : List Cond}
    (chk : checkV3Exit cx budget e.steps (v3EntryStSym 0) hs (.k e.code) e.steps e.stores cs) :
    ∃ t, runExact cx (fun _ => false) budget e.steps (v3EntryStSym 0) hs [] =
          .ok (.exit t, [], cs) ∧ t.regs[0]! = .k e.code ∧ t.used = e.steps ∧ t.input = e.stores := by
  unfold checkV3Exit at chk
  split at chk <;> try contradiction
  rename_i t conditions hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at chk
  obtain ⟨⟨⟨h0, hu⟩, hin⟩, rfl⟩ := chk
  exact ⟨t, hr, h0, hu, hin⟩

/-- A checked leaf remains valid with more input bytes. The executor
records the same path constraints and the same store log. -/
theorem Decision.check_mono {cx : Ctx} {budget size : Nat} {d : Decision}
    {hs : List Bool} {cs : List Cond} (hm : V3MonoCtx cx) (hk : cx.keys = [])
    (hle : cx.input.size ≤ size) (hc : d.check cx budget hs cs) :
    d.check (withInputSize cx size) budget hs cs = true := by
  induction d generalizing hs cs with
  | test w c a b yes no iy ino =>
    rw [Decision.check, Bool.and_eq_true] at hc ⊢
    exact ⟨iy hc.1, ino hc.2⟩
  | ret e =>
    rw [Decision.check, Bool.and_eq_true] at hc ⊢
    obtain ⟨t, ht, h0, hu, hi⟩ := checked_exit (e := e) hc.2
    have hr := runExact_mono_inputSize hm hk hle _ _ _ _ _ ht
    refine ⟨List.all_eq_true.mpr (fun w hw => ?_), ?_⟩
    · exact decide_eq_true (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp hc.1 w hw)) hle)
    · simp only [checkV3Exit, hr, h0, hu, hi, decide_true, Bool.and_self]

theorem exit_sound {elf b : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {rs size budget : Nat} {calls : Bool} {e : Exit} {hs : List Bool} {cs : List Cond}
    (c : V3Certificate elf code ro 0 rs calls)
    (hc : (Decision.ret e).check (mkV3Ctx code ro rs calls [] size) budget hs cs)
    (hsz : b.size = size) (sys : SyscallHandler) (cu : Int64) (r2 : UInt64)
    (hcu : (budget : Int) ≤ cu.toInt) (hv : ∀ x ∈ cs, x.holds (v3Env b [r2])) :
    ∃ out, (∀ fuel, runFuel c.prog sys (e.steps + fuel)
      (scenarioVm c.image c.prog b cu r2) = .halt .ok out) ∧ e.result b cu r2 out := by
  rw [Decision.check, Bool.and_eq_true] at hc
  obtain ⟨t, hr, h0, hu, hin⟩ := checked_exit (e := e) hc.2
  have hR := c.entry_rel_sym b [] size cu r2 0 [r2] [] [] 1 {} rfl hsz (by simp)
  obtain ⟨out, hout, hk⟩ := runExact_sound (ρ := v3Env b [r2]) (c0 := cu.toInt) (stop := fun _ => false) (c.agrees [] size) rfl
    (sys_ok_empty v3Cfg {} 1 {} sys) (SvRel.nil rfl _ {}) rfl hcu
    e.steps _ _ hs [] (.exit t) [] cs hR hr hv
  have hf : ∀ w ∈ t.input, w.1 + w.2.1.bytes.toNat ≤ size := by
    rw [hin]
    exact fun w hw => of_decide_eq_true (List.all_eq_true.mp hc.1 w hw)
  simp only [Out.st] at hout
  refine ⟨out, hk, ?_, ?_, ?_⟩
  · have hreg := hout.regs 0 (by decide)
    rw [h0] at hreg
    exact hreg
  · rw [hout.cu, hu]
  · rw [← hin]
    exact rel_input_eq_apply hout hsz (by simp [mkV3Ctx]) hf

theorem Decision.sound {elf b : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {rs size budget : Nat} {calls : Bool} {d : Decision}
    (c : V3Certificate elf code ro 0 rs calls)
    (hc : d.check (mkV3Ctx code ro rs calls [] size) budget [] [])
    (hsz : b.size = size) (sys : SyscallHandler) (cu : Int64) (r2 : UInt64)
    (hcu : (budget : Int) ≤ cu.toInt) :
    let e := d.select (v3Env b [r2])
    ∃ out, (∀ fuel, runFuel c.prog sys (e.steps + fuel)
      (scenarioVm c.image c.prog b cu r2) = .halt .ok out) ∧ e.result b cu r2 out := by
  intro e

  obtain ⟨hs, cs, hv, h⟩ := Decision.path (ρ := v3Env b [r2]) hc (by simp)
  exact exit_sound c h hsz sys cu r2 hcu hv

theorem Decision.wp {elf b : ByteArray} {code : Code} {ro : List (Nat × UInt8)}
    {rs size budget : Nat} {calls : Bool} {d : Decision}
    (c : V3Certificate elf code ro 0 rs calls)
    (hc : d.check (mkV3Ctx code ro rs calls [] size) budget [] [])
    (hsz : b.size = size) (sys : SyscallHandler) (cu : Int64) (r2 : UInt64)
    (hcu : (budget : Int) ≤ cu.toInt) {Φ : Post}
    (k : ∀ t, (d.select (v3Env b [r2])).result b cu r2 t → Φ .ok t) :
    WP c.prog sys Φ (scenarioVm c.image c.prog b cu r2) := by
  obtain ⟨t, ht, he⟩ := Decision.sound c hc hsz sys cu r2 hcu
  exact WP.of_runFuel_ok (ht 0) (k _ he)

private def reject (code steps : Nat) : Decision := .ret ⟨code.toUInt64, steps, []⟩

def vault : Decision :=
  let amount := E.rd .b8 104
  let delta := E.rd .b8 10376
  let sum := E.alu false false .add amount delta
  let diff := E.alu false false .sub amount delta
  .test false .ne (.rd .b8 0) (.k 1) (reject 1 4) <|
  .test true .ne (.rd .b1 8) (.k 255) (reject 2 7) <|
  .test true .eq (.rd .b1 9) (.k 0) (reject 3 10) <|
  .test true .eq (.rd .b1 10) (.k 0) (reject 4 13) <|
  .test false .ne (.rd .b8 48) (.k v3VaultProgramKey.w0) (reject 5 18) <|
  .test false .ne (.rd .b8 56) (.k v3VaultProgramKey.w1) (reject 5 21) <|
  .test false .ne (.rd .b8 64) (.k v3VaultProgramKey.w2) (reject 5 24) <|
  .test false .ne (.rd .b8 72) (.k v3VaultProgramKey.w3) (reject 5 27) <|
  .test false .ne (.rd .b8 88) (.k 16) (reject 6 30) <|
  .test false .ne (.rd .b8 96) (.k v3VaultMagic) (reject 7 34) <|
  .test false .ne (.rd .b8 10360) (.k 16) (reject 8 37) <|
  .test true .eq (.rd .b4 10368) (.k 1)
    (.test false .lt sum amount (reject 10 45) (.ret ⟨0, 47, [(104, .b8, sum)]⟩)) <|
  .test true .eq (.rd .b4 10368) (.k 2)
    (.test false .lt amount delta (reject 11 44) (.ret ⟨0, 47, [(104, .b8, diff)]⟩))
    (reject 9 43)

theorem vault_min :
    vault.check (mkV3Ctx v3VaultCode v3VaultRoTable 40 false [] 10384) 47 [] [] = true := by
  decide +kernel

theorem vault_checked {size : Nat} (hs : 10384 ≤ size) :
    vault.check (mkV3Ctx v3VaultCode v3VaultRoTable 40 false [] size) 47 [] [] = true :=
  by
    have h := Decision.check_mono (size := size) (d := vault) (budget := 47) (hs := []) (cs := [])
      (mkV3Ctx_mono v3VaultCode v3VaultRoTable 40 false [] 10384 [] [] 1 {} (by decide)) rfl hs vault_min
    rw [show withInputSize (mkV3Ctx v3VaultCode v3VaultRoTable 40 false [] 10384) size =
      mkV3Ctx v3VaultCode v3VaultRoTable 40 false [] size from rfl] at h
    exact h

#trjitt_verify_axioms vault_checked

#trjitt_verify_axioms Decision.sound
#trjitt_verify_axioms Decision.wp
end Trjitt.Decompile.V3
