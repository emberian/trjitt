import Trjitt.Decompile.V3Total

namespace Trjitt.Decompile.V3
open Sbpf MainnetBench SvmSyscalls Sym HigherOrderCF
set_option maxRecDepth 32768
set_option maxHeartbeats 800000

def v3VaultSpec (b : ByteArray) (r2 : UInt64 := 0) := vault.select (v3Env b [r2])

/-- All branches of the closed vault on any input reaching the end of the
instruction, with arbitrary trailing data. The selected leaf fixes the exact CU debit, return
register and input bytes for arbitrary instruction fuel beyond its cost. -/
theorem v3Vault_elf_runFuel {b : ByteArray} (hb : 10384 ≤ b.size)
    (sys : SyscallHandler) (cu : Int64) (r2 : UInt64) (hc : (47 : Int) ≤ cu.toInt) :
    let e := v3VaultSpec b r2
    ∃ out, (∀ fuel, runFuel v3VaultCert.prog sys (e.steps + fuel)
      (scenarioVm v3VaultCert.image v3VaultCert.prog b cu r2) = .halt .ok out) ∧
      e.result b cu r2 out :=
  Decision.sound v3VaultCert (vault_checked hb) rfl sys cu r2 hc

theorem v3Vault_wp {b : ByteArray} (hb : 10384 ≤ b.size)
    (sys : SyscallHandler) (cu : Int64) (r2 : UInt64) (hc : (47 : Int) ≤ cu.toInt)
    {Φ : Post} (k : ∀ t, (v3VaultSpec b r2).result b cu r2 t → Φ .ok t) :
    WP v3VaultCert.prog sys Φ (scenarioVm v3VaultCert.image v3VaultCert.prog b cu r2) :=
  Decision.wp v3VaultCert (vault_checked hb) rfl sys cu r2 hc k

def marketConds (body : Bool) : List Cond :=
  [.jcc false .ge (.rd .b8 8) (.k 1) body, .jcc false .eq (.rd .b8 0) (.k 0) true]

private theorem market_short :
    (Decision.ret ⟨12884901888, 15, []⟩).check
      (mkV3Ctx marketCode [] 0 true [] 16) 15 [true, false] (marketConds false) = true := by
  decide +kernel

/-- The zero-account, empty-instruction error returns InvalidInstructionData. -/
theorem market_short_runFuel {elf b : ByteArray} (c : MarketCert elf)
    (hb : 16 ≤ b.size) (h0 : readU64LE b 0 = 0) (h8 : readU64LE b 8 = 0)
    (sys : SyscallHandler) (cu : Int64) (r2 : UInt64) (hc : (15 : Int) ≤ cu.toInt) :
    ∃ out, (∀ fuel, runFuel c.prog sys (15 + fuel) (scenarioVm c.image c.prog b cu r2) =
      .halt .ok out) ∧ out.getReg 0 = 0x300000000 ∧ out.cu.toInt = cu.toInt - 15 ∧
      out.mem.input.data = b := by
  have hx := Decision.check_mono (size := b.size)
    (mkV3Ctx_mono marketCode [] 0 true [] 16 [] [] 1 {} (by decide)) rfl hb market_short
  apply exit_sound (size := b.size) c hx rfl sys cu r2 hc
  intro x hx
  simp only [marketConds, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · change evalJcc64 .ge (readU64LE b 8) 1 = false
    rw [h8]; rfl
  · change evalJcc64 .eq (readU64LE b 0) 0 = true
    rw [h0]; rfl

def clockCtx := mkV3Ctx marketCode [] 0 true [] 17 [SYS_SOL_GET_CLOCK_SYSVAR] [clockSvShape]
def clockRun := runExact clockCtx (· == 34) 165 25 (v3EntrySt 0) [true,true] []

private theorem clockCheck :
    (match clockRun with
    | .ok (.next t, [], cs) =>
      decide (t.pc = 34) && decide (t.used = 165) && decide (t.regs[7]! = .var 4) &&
      decide (cs = marketConds true)
    | _ => false) = true := by decide +kernel

private theorem clockPath :
    ∃ t, clockRun = .ok (.next t, [], marketConds true) ∧ t.pc = 34 ∧
      t.used = 165 ∧ t.regs[7]! = .var 4 := by
  have h := clockCheck
  split at h <;> try contradiction
  rename_i t cs hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hu⟩, hv⟩, rfl⟩ := h
  exact ⟨t, hr, hp, hu, hv⟩

/-- Across the actual static syscall at PC 30, recover the clock timestamp
from the stack in r7. The caller supplies the continuation at PC 34. -/
theorem market_clock_wp {elf b clock : ByteArray} (c : MarketCert elf)
    (hb : b.size = 17) (h0 : readU64LE b 0 = 0) (h8 : readU64LE b 8 = 1)
    (sv : SysvarTable)
    (hsv : sv.find SYSVAR_CLOCK_ID = some clock) (hlen : clock.size = 40)
    (cu : Int64) (hc : (165 : Int) ≤ cu.toInt)
    {Φ : Post} (k : ∀ t : VmState, t.pc = 34 → t.cu.toInt = cu.toInt - 165 →
      t.getReg 7 = readU64LE clock 32 → WP c.prog (solanaBuiltinSyscallHandler { vm := c.prog.cfg, sysvars := sv }) Φ t) :
    WP c.prog (solanaBuiltinSyscallHandler { vm := c.prog.cfg, sysvars := sv }) Φ (scenarioVm c.image c.prog b cu) := by
  obtain ⟨t, hr, hp, hu, hv⟩ := clockPath
  have hs := sys_ok_clock { vm := c.prog.cfg, sysvars := sv } rfl
  simp only [c.decoded.2.2] at hs
  have hrel := c.entry_rel b [] 17 cu 0 (clockVars clock ++ []) [SYS_SOL_GET_CLOCK_SYSVAR]
    [clockSvShape] 1 {} hb (by simp)
  have hcond : ∀ x ∈ marketConds true, x.holds (v3Env b (clockVars clock ++ []) {}) := by
    intro x hx
    simp only [marketConds, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · change evalJcc64 .ge (readU64LE b 8) 1 = true
      rw [h8]; rfl
    · change evalJcc64 .eq (readU64LE b 0) 0 = true
      rw [h0]; rfl
  obtain ⟨u, hru, hrun⟩ := runExact_sound (cx := clockCtx) (ρ := v3Env b (clockVars clock ++ [])) (stop := (· == 34)) (c0 := cu.toInt)
    (c.agrees [] 17 [SYS_SOL_GET_CLOCK_SYSVAR] [clockSvShape] 1 {})
    rfl hs (svRel_clock (b := b) (extra := []) rfl hsv hlen) rfl hc 25 _ _ [true,true] []
    (.next t) [] (marketConds true) hrel hr hcond
  rw [← c.decoded.2.2] at hrun
  apply WP.bind_reaches (n := 25) (t := u) (fun f => by rw [Nat.add_comm]; exact hrun f)
  simp only [Out.st] at hru
  apply k u (hru.pc.trans hp) (by rw [hru.cu, hu]; rfl)
  have hr7 := hru.regs 7 (by decide)
  rw [hv] at hr7
  exact hr7

#trjitt_verify_axioms v3Vault_elf_runFuel
#trjitt_verify_axioms v3Vault_wp
#trjitt_verify_axioms market_short_runFuel
#trjitt_verify_axioms market_clock_wp
end Trjitt.Decompile.V3
