import Trjitt.Emit.MemAndCallSim.Arm64CallFrame

/-!
# Certified ARMv8-A External `SyscallHandler` Spill/Reload Trampoline (`Trjitt.Emit.MemAndCallSim.Arm64Syscall`)

Section 6B of `Trjitt.Emit.MemAndCallSim`:
- External Solana `SyscallHandler` spill/reload trampoline soundness over unmodified `LNSym` `Arm.run`.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder hiding stepi_encodeLdr64 stepi_encodeStr64 stepi_encodeLdp64Signed stepi_encodeStp64Signed

section SyscallSim

/-! ### 6B. External Solana `SyscallHandler` Spill/Reload Trampoline Soundness -/

/-- Exact ABI status word at `TrjittNativeCtx.exit_code` (`ctx + 96`) distinguishing `.cont` (`0`)
from ANY `.halt code` (`≥ 1`, including `.halt .ok = 1`). -/
def exitCodeStatusTag : Sbpf.ExitCode → Nat
  | .ok                => 1
  | .outOfCompute      => 2
  | .divByZeroOrOverflow => 3
  | .accessViolation   => 4
  | .callDepthExceeded => 5
  | .invalidCallTarget => 6
  | .syscallAbort        => 7
  | .executionOverrun    => 8

theorem exitCodeStatusTag_pos (c : Sbpf.ExitCode) : 0 < exitCodeStatusTag c ∧ exitCodeStatusTag c < 256 := by
  cases c <;> decide

/-- `TrjittNativeCtx` register & compute-unit slots `[ctxBase + 0 .. ctxBase + 96)` match `vm`. -/
def CtxRegsAndCuSynced (arena : NativeArena) (vm : Sbpf.VmState) (s : ArmState) : Prop :=
  11 ≤ vm.regs.size ∧
  (∀ reg : Fin 11,
    read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (8 * reg.val)) s =
      (vm.getReg reg.val.toUInt8).toBitVec) ∧
  read_mem_bytes 8 (arena.ctxBase + 88#64) s = vm.cu.toBitVec

/-- Complete machine-level ARMv8-A forward-simulation invariant (`FullArm64SimRel`):
register-pinned `r0..r10` + `xCu` + 4-region `GuestMemMapped` + `CtxMetadataLoaded` +
64-frame `CallStackSynced` + `ProgramLoadedAt`. -/
def FullArm64SimRel (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (words : List (BitVec 32)) (vm : Sbpf.VmState) (s : ArmState) : Prop :=
  Arm64RegRel vm s ∧
  r (.GPR xCu) s = vm.cu.toBitVec ∧
  GuestMemMapped arena vm.mem s ∧
  CtxMetadataLoaded arena s ∧
  CallStackSynced arena pcToAddr rootLr vm.frames s ∧
  ProgramLoadedAt s arena.codeBase words

/-- 6-instruction syscall spill prologue flushing pinned `r0..r10` (`x1..x11`) and `cu` (`x12`)
into `TrjittNativeCtx` `[xCtx + 0 .. xCtx + 96)`. -/
def emitSyscallSpillWords : List (BitVec 32) :=
  [ encodeStp64Signed (sbpfGpr 0) (sbpfGpr 1) xCtx 0#7,
    encodeStp64Signed (sbpfGpr 2) (sbpfGpr 3) xCtx 2#7,
    encodeStp64Signed (sbpfGpr 4) (sbpfGpr 5) xCtx 4#7,
    encodeStp64Signed (sbpfGpr 6) (sbpfGpr 7) xCtx 6#7,
    encodeStp64Signed (sbpfGpr 8) (sbpfGpr 9) xCtx 8#7,
    encodeStp64Signed (sbpfGpr 10) xCu xCtx 10#7 ]

/-- 8-instruction syscall reload epilogue restoring pinned `r0..r10` + `cu` from `TrjittNativeCtx`,
reading 32-bit `ctx->exit_code` (`[xCtx + 96]`), and branching to `haltRel19` iff non-zero. -/
def emitSyscallReloadWords (haltRel19 : BitVec 19) : List (BitVec 32) :=
  [ encodeLdp64Signed (sbpfGpr 0) (sbpfGpr 1) xCtx 0#7,
    encodeLdp64Signed (sbpfGpr 2) (sbpfGpr 3) xCtx 2#7,
    encodeLdp64Signed (sbpfGpr 4) (sbpfGpr 5) xCtx 4#7,
    encodeLdp64Signed (sbpfGpr 6) (sbpfGpr 7) xCtx 6#7,
    encodeLdp64Signed (sbpfGpr 8) (sbpfGpr 9) xCtx 8#7,
    encodeLdp64Signed (sbpfGpr 10) xCu xCtx 10#7,
    encodeLdr32 xTmp1 xCtx 24#12,
    encodeCbnz64 xTmp1 haltRel19 ]

private theorem write_ctx_regs_preserves_arena
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (words : List (BitVec 32))
    (off : Nat) (val : BitVec 128)
    (hdisj : NativeArenaDisjoint arena)
    (hoff : off + 16 ≤ 96)
    (hmap : GuestMemMapped arena vm.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm.frames s)
    (hprog : ProgramLoadedAt s arena.codeBase words) :
    let s' := write_mem_bytes 16 (arena.ctxBase + BitVec.ofNat 64 off) val s
    GuestMemMapped arena vm.mem s' ∧
    CtxMetadataLoaded arena s' ∧
    CallStackSynced arena pcToAddr rootLr vm.frames s' ∧
    ProgramLoadedAt s' arena.codeBase words := by
  intro s'
  have hcanCtx := hdisj.ctx_canonical
  have hin168 : off + 16 ≤ 168 := by omega
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  have hmap' : GuestMemMapped arena vm.mem s' :=
    ⟨hroS, hroW, fun i hi => (write_mem_bytes_preserves_disjoint_span s arena.ctxSpan (arena.regionSpan .rodata) off 16 val
        hcanCtx (hdisj.region_canonical .rodata) (hdisj.ctx_disjoint_region .rodata) hin168 i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hroB i hi),
     hstS, hstW, fun i hi => (write_mem_bytes_preserves_disjoint_span s arena.ctxSpan (arena.regionSpan .stack) off 16 val
        hcanCtx (hdisj.region_canonical .stack) (hdisj.ctx_disjoint_region .stack) hin168 i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hstB i hi),
     hhpS, hhpW, fun i hi => (write_mem_bytes_preserves_disjoint_span s arena.ctxSpan (arena.regionSpan .heap) off 16 val
        hcanCtx (hdisj.region_canonical .heap) (hdisj.ctx_disjoint_region .heap) hin168 i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hhpB i hi),
     hinS, hinW, fun i hi => (write_mem_bytes_preserves_disjoint_span s arena.ctxSpan (arena.regionSpan .input) off 16 val
        hcanCtx (hdisj.region_canonical .input) (hdisj.ctx_disjoint_region .input) hin168 i (by simp [NativeArena.regionSpan, NativeArena.regionLen]; omega)).trans (hinB i hi)⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hctx
  have hmeta : ∀ rOff, 104 ≤ rOff → rOff + 8 ≤ 168 →
      read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 rOff) s' = read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 rOff) s :=
    fun rOff hge hle => read_mem_bytes_of_write_mem_bytes_disjoint_offsets s arena.ctxSpan off 16 rOff 8 val hcanCtx hin168 hle (Or.inl (by omega))
  have hctx' : CtxMetadataLoaded arena s' :=
    ⟨by rw [r_of_write_mem_bytes]; exact h0,
     (hmeta 104 (by omega) (by omega)).trans h1, (hmeta 112 (by omega) (by omega)).trans h2,
     (hmeta 120 (by omega) (by omega)).trans h3, (hmeta 128 (by omega) (by omega)).trans h4,
     (hmeta 136 (by omega) (by omega)).trans h5, (hmeta 144 (by omega) (by omega)).trans h6,
     (hmeta 152 (by omega) (by omega)).trans h7, (hmeta 160 (by omega) (by omega)).trans h8⟩
  have hcs' : CallStackSynced arena pcToAddr rootLr vm.frames s' :=
    hcs.of_write_disjoint_span arena.ctxSpan off 16 val hcanCtx hdisj.hostSp_canonical hdisj.ctx_disjoint_hostSp hin168
  exact ⟨hmap', hctx', hcs', programLoadedAt_write_mem_bytes hprog⟩

/-- **Syscall Spill Prologue Theorem (`emitSyscallSpill_lnsym_sound`):**
Executing `emitSyscallSpillWords` (6 steps of unmodified `LNSym` `Arm.run 6`) flushes all 11 pinned
sBPF registers `r0..r10` and `cu` into `TrjittNativeCtx` `[ctxBase..ctxBase+96)`, establishing
`CtxRegsAndCuSynced arena vm s'` while preserving `FullArm64SimRel`! -/
theorem emitSyscallSpill_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (hdisj : NativeArenaDisjoint arena)
    (hsim : FullArm64SimRel arena pcToAddr rootLr words vm s)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base emitSyscallSpillWords) :
    let s' := run 6 s
    CtxRegsAndCuSynced arena vm s' ∧
    FullArm64SimRel arena pcToAddr rootLr words vm s' ∧
    r .PC s' = base + 24#64 := by
  intro s'
  obtain ⟨hreg, hcu, hmap, hctx, hcs, hprogAll⟩ := hsim
  have hcanCtx := hdisj.ctx_canonical
  have hcanCtxNat : arena.ctxBase.toNat + 168 < la48UserLimit := hcanCtx
  have hctx0 := hctx.1
  -- Reusable step lemma for one `STP rt1, rt2, [xCtx, #(k*16)]`
  have stepStp : ∀ (st : ArmState) (pcAddr : BitVec 64) (rt1 rt2 : BitVec 5) (imm7 : BitVec 7) (off : Nat),
      rt1 ≠ 31#5 → rt2 ≠ 31#5 →
      ((BitVec.signExtend 64 imm7) <<< 3) = BitVec.ofNat 64 off →
      off + 16 ≤ 96 →
      FullArm64SimRel arena pcToAddr rootLr words vm st →
      r .PC st = pcAddr →
      fetch_inst pcAddr st = some (encodeStp64Signed rt1 rt2 xCtx imm7) →
      let st' := stepi st
      st' = w .PC (pcAddr + 4#64)
        (write_mem_bytes 16 (arena.ctxBase + BitVec.ofNat 64 off)
          ((r (.GPR rt2) st ++ r (.GPR rt1) st).cast (by decide)) st) ∧
      FullArm64SimRel arena pcToAddr rootLr words vm st' ∧
      read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 off) st' = r (.GPR rt1) st ∧
      read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (off + 8)) st' = r (.GPR rt2) st ∧
      (∀ rOff, rOff + 8 ≤ 96 → (off + 16 ≤ rOff ∨ rOff + 8 ≤ off) →
        read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 rOff) st' =
        read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 rOff) st) := by
    intro st pcAddr rt1 rt2 imm7 off h1 h2 himm hoff hst hstPc hstF
    obtain ⟨hr, hcu', hm, hc, hcs', hp⟩ := hst
    have hstep : stepi st = w .PC (pcAddr + 4#64)
        (write_mem_bytes 16 (arena.ctxBase + BitVec.ofNat 64 off)
          ((r (.GPR rt2) st ++ r (.GPR rt1) st).cast (by decide)) st) := by
      rw [stepi_encodeStp64Signed st pcAddr rt1 rt2 xCtx imm7 h1 h2 (fun h => absurd h (by decide)) hr.1 hstPc hstF,
          hc.1, himm]
    have ⟨hm', hc', hcs'', hp'⟩ := write_ctx_regs_preserves_arena arena pcToAddr rootLr vm st words off
      ((r (.GPR rt2) st ++ r (.GPR rt1) st).cast (by decide)) hdisj hoff hm hc hcs' hp
    have hnw : (arena.ctxBase + BitVec.ofNat 64 off).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold la48UserLimit at hcanCtxNat; omega),
          Nat.mod_eq_of_lt (by unfold la48UserLimit at hcanCtxNat; omega)]
      unfold la48UserLimit at hcanCtxNat; omega
    have hpair := read_mem_bytes_16_write_pair st (arena.ctxBase + BitVec.ofNat 64 off) (r (.GPR rt1) st) (r (.GPR rt2) st) hnw
    refine ⟨hstep, ?_, ?_, ?_, ?_⟩
    · rw [hstep]
      refine ⟨⟨by rw [r_of_w_different (by decide), r_of_write_mem_bytes]; exact hr.1, hr.2.1,
               fun reg => by rw [r_of_w_different (by simp), r_of_write_mem_bytes]; exact hr.2.2 reg⟩,
              by rw [r_of_w_different (by decide), r_of_write_mem_bytes]; exact hcu',
              hm'.of_w _ _, hc'.of_w (by decide), hcs''.of_w (by decide) (by decide) (by decide), programLoadedAt_w hp'⟩
    · rw [hstep, read_mem_bytes_of_w]; exact hpair.1
    · rw [hstep, read_mem_bytes_of_w,
          show arena.ctxBase + BitVec.ofNat 64 (off + 8) = arena.ctxBase + BitVec.ofNat 64 off + 8#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hpair.2
    · intro rOff hrOff hdisjOff
      rw [hstep, read_mem_bytes_of_w]
      exact read_mem_bytes_of_write_mem_bytes_disjoint_offsets st arena.ctxSpan off 16 rOff 8 _ hcanCtx
        (by dsimp only [NativeArena.ctxSpan]; omega) (by dsimp only [NativeArena.ctxSpan]; omega) hdisjOff
  -- Execute all 6 STP steps!
  have hprog_pres : ∀ st1 st2 : ArmState, st2.program = st1.program → ProgramLoadedAt st1 base emitSyscallSpillWords → ProgramLoadedAt st2 base emitSyscallSpillWords :=
    fun _ _ heq hp => hp.of_program_eq heq
  have hp0 := stepStp s base (sbpfGpr 0) (sbpfGpr 1) 0#7 0 (by decide) (by decide) (by decide) (by omega) ⟨hreg, hcu, hmap, hctx, hcs, hprogAll⟩ hpc (by simpa [emitSyscallSpillWords] using hprog.fetch_at 0 (by decide))
  let s1 := stepi s
  have h1p : s1.program = s.program := by change (stepi s).program = _; rw [hp0.1, w_program, write_mem_bytes_program]
  have hp1 := stepStp s1 (base + 4#64) (sbpfGpr 2) (sbpfGpr 3) 2#7 16 (by decide) (by decide) (by decide) (by omega) hp0.2.1
    (by change r .PC (stepi s) = _; rw [hp0.1, r_of_w_same]) (by simpa [emitSyscallSpillWords] using (hprog_pres s s1 h1p hprog).fetch_at 1 (by decide))
  let s2 := stepi s1
  have h2p : s2.program = s.program := by change (stepi s1).program = _; rw [hp1.1, w_program, write_mem_bytes_program]; exact h1p
  have hp2 := stepStp s2 (base + 8#64) (sbpfGpr 4) (sbpfGpr 5) 4#7 32 (by decide) (by decide) (by decide) (by omega) hp1.2.1
    (by change r .PC (stepi s1) = _; rw [hp1.1, r_of_w_same, bv64_add_assoc_const]; rfl) (by simpa [emitSyscallSpillWords] using (hprog_pres s s2 h2p hprog).fetch_at 2 (by decide))
  let s3 := stepi s2
  have h3p : s3.program = s.program := by change (stepi s2).program = _; rw [hp2.1, w_program, write_mem_bytes_program]; exact h2p
  have hp3 := stepStp s3 (base + 12#64) (sbpfGpr 6) (sbpfGpr 7) 6#7 48 (by decide) (by decide) (by decide) (by omega) hp2.2.1
    (by change r .PC (stepi s2) = _; rw [hp2.1, r_of_w_same, bv64_add_assoc_const]; rfl) (by simpa [emitSyscallSpillWords] using (hprog_pres s s3 h3p hprog).fetch_at 3 (by decide))
  let s4 := stepi s3
  have h4p : s4.program = s.program := by change (stepi s3).program = _; rw [hp3.1, w_program, write_mem_bytes_program]; exact h3p
  have hp4 := stepStp s4 (base + 16#64) (sbpfGpr 8) (sbpfGpr 9) 8#7 64 (by decide) (by decide) (by decide) (by omega) hp3.2.1
    (by change r .PC (stepi s3) = _; rw [hp3.1, r_of_w_same, bv64_add_assoc_const]; rfl) (by simpa [emitSyscallSpillWords] using (hprog_pres s s4 h4p hprog).fetch_at 4 (by decide))
  let s5 := stepi s4
  have h5p : s5.program = s.program := by change (stepi s4).program = _; rw [hp4.1, w_program, write_mem_bytes_program]; exact h4p
  have hp5 := stepStp s5 (base + 20#64) (sbpfGpr 10) xCu 10#7 80 (by decide) (by decide) (by decide) (by omega) hp4.2.1
    (by change r .PC (stepi s4) = _; rw [hp4.1, r_of_w_same, bv64_add_assoc_const]; rfl) (by simpa [emitSyscallSpillWords] using (hprog_pres s s5 h5p hprog).fetch_at 5 (by decide))
  have hs'_eq : s' = stepi s5 := rfl
  rw [hs'_eq]
  refine ⟨⟨hreg.2.1, ?_, ?_⟩, hp5.2.1, by change r .PC (stepi s5) = _; rw [hp5.1, r_of_w_same, bv64_add_assoc_const]; rfl⟩
  · intro reg
    rcases reg with ⟨rv, hrv⟩
    match rv with
    | 0 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 0) (stepi s5) = _
      rw [hp5.2.2.2.2 0 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 0 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 0 (by omega) (Or.inr (by omega)), hp2.2.2.2.2 0 (by omega) (Or.inr (by omega)),
          hp1.2.2.2.2 0 (by omega) (Or.inr (by omega)), hp0.2.2.1]
      exact hreg.2.2 ⟨0, by decide⟩
    | 1 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 8) (stepi s5) = _
      rw [hp5.2.2.2.2 8 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 8 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 8 (by omega) (Or.inr (by omega)), hp2.2.2.2.2 8 (by omega) (Or.inr (by omega)),
          hp1.2.2.2.2 8 (by omega) (Or.inr (by omega)), hp0.2.2.2.1]
      exact hreg.2.2 ⟨1, by decide⟩
    | 2 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 16) (stepi s5) = _
      rw [hp5.2.2.2.2 16 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 16 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 16 (by omega) (Or.inr (by omega)), hp2.2.2.2.2 16 (by omega) (Or.inr (by omega)),
          hp1.2.2.1]
      exact hp0.2.1.1.2.2 ⟨2, by decide⟩
    | 3 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 24) (stepi s5) = _
      rw [hp5.2.2.2.2 24 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 24 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 24 (by omega) (Or.inr (by omega)), hp2.2.2.2.2 24 (by omega) (Or.inr (by omega)),
          hp1.2.2.2.1]
      exact hp0.2.1.1.2.2 ⟨3, by decide⟩
    | 4 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 32) (stepi s5) = _
      rw [hp5.2.2.2.2 32 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 32 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 32 (by omega) (Or.inr (by omega)), hp2.2.2.1]
      exact hp1.2.1.1.2.2 ⟨4, by decide⟩
    | 5 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 40) (stepi s5) = _
      rw [hp5.2.2.2.2 40 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 40 (by omega) (Or.inr (by omega)),
          hp3.2.2.2.2 40 (by omega) (Or.inr (by omega)), hp2.2.2.2.1]
      exact hp1.2.1.1.2.2 ⟨5, by decide⟩
    | 6 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 48) (stepi s5) = _
      rw [hp5.2.2.2.2 48 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 48 (by omega) (Or.inr (by omega)), hp3.2.2.1]
      exact hp2.2.1.1.2.2 ⟨6, by decide⟩
    | 7 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 56) (stepi s5) = _
      rw [hp5.2.2.2.2 56 (by omega) (Or.inr (by omega)), hp4.2.2.2.2 56 (by omega) (Or.inr (by omega)), hp3.2.2.2.1]
      exact hp2.2.1.1.2.2 ⟨7, by decide⟩
    | 8 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 64) (stepi s5) = _
      rw [hp5.2.2.2.2 64 (by omega) (Or.inr (by omega)), hp4.2.2.1]
      exact hp3.2.1.1.2.2 ⟨8, by decide⟩
    | 9 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 72) (stepi s5) = _
      rw [hp5.2.2.2.2 72 (by omega) (Or.inr (by omega)), hp4.2.2.2.1]
      exact hp3.2.1.1.2.2 ⟨9, by decide⟩
    | 10 =>
      change read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 80) (stepi s5) = _
      rw [hp5.2.2.1]
      exact hp4.2.1.1.2.2 ⟨10, by decide⟩
    | n + 11 => omega
  · rw [show (88#64 : BitVec 64) = BitVec.ofNat 64 (80 + 8) from rfl, hp5.2.2.2.1]
    exact hp4.2.1.2.1

/-- **Syscall Reload Epilogue Theorem (`emitSyscallReload_lnsym_sound`):**
Executing `emitSyscallReloadWords haltRel19` (8 steps of unmodified `LNSym` `Arm.run 8`) reloads
`r0..r10` + `cu` from `TrjittNativeCtx`, restores `FullArm64SimRel`, and branches to `haltAddr` iff
`ctx->exit_code ≠ 0` (otherwise falling through to `base + 32#64`). -/
theorem emitSyscallReload_lnsym_sound
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (vm' : Sbpf.VmState) (s : ArmState) (base : BitVec 64) (words : List (BitVec 32))
    (haltRel19 : BitVec 19) (statusCode : BitVec 32)
    (herr : r .ERR s = .None)
    (hregsMem : CtxRegsAndCuSynced arena vm' s)
    (hstatus : read_mem_bytes 4 (arena.ctxBase + 96#64) s = statusCode)
    (hmap : GuestMemMapped arena vm'.mem s)
    (hctx : CtxMetadataLoaded arena s)
    (hcs : CallStackSynced arena pcToAddr rootLr vm'.frames s)
    (hprogAll : ProgramLoadedAt s arena.codeBase words)
    (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (emitSyscallReloadWords haltRel19)) :
    let haltAddr := (base + 28#64) + BitVec.signExtend 64 (haltRel19 ++ 0b00#2)
    let s' := run 8 s
    FullArm64SimRel arena pcToAddr rootLr words vm' s' ∧
    r (.GPR xTmp1) s' = BitVec.setWidth 64 statusCode ∧
    r .PC s' = (if statusCode ≠ 0#32 then haltAddr else base + 32#64) := by
  intro haltAddr s'
  -- Step 0..5: 6 LDPs restoring (x1,x2), (x3,x4), (x5,x6), (x7,x8), (x9,x10), (x11,x12)
  have stepLdp : ∀ (st : ArmState) (pcAddr : BitVec 64) (rt1 rt2 : BitVec 5) (imm7 : BitVec 7) (off : Nat),
      rt1 ≠ 31#5 → rt2 ≠ 31#5 → rt1 ≠ rt2 →
      ((BitVec.signExtend 64 imm7) <<< 3) = BitVec.ofNat 64 off →
      r .ERR st = .None → r .PC st = pcAddr → r (.GPR xCtx) st = arena.ctxBase →
      fetch_inst pcAddr st = some (encodeLdp64Signed rt1 rt2 xCtx imm7) →
      stepi st = w .PC (pcAddr + 4#64)
        (w (.GPR rt2) (read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (off + 8)) st)
          (w (.GPR rt1) (read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 off) st) st)) := by
    intro st pcAddr rt1 rt2 imm7 off h1 h2 hne himm hErr hPc hCtx0 hF
    rw [stepi_encodeLdp64Signed st pcAddr rt1 rt2 xCtx imm7 h1 h2 hne (fun h => absurd h (by decide)) hErr hPc hF,
        hCtx0, himm]
    have hp := read_mem_bytes_16_lo_hi st (arena.ctxBase + BitVec.ofNat 64 off)
    rw [hp.1, hp.2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1 := stepLdp s base (sbpfGpr 0) (sbpfGpr 1) 0#7 0 (by decide) (by decide) (by decide) (by decide) herr hpc hctx.1 (by simpa [emitSyscallReloadWords] using hprog.fetch_at 0 (by simp [emitSyscallReloadWords]))
  let s1 := stepi s
  have h1p : s1.program = s.program := by change (stepi s).program = _; rw [hs1, w_program, w_program, w_program]
  have h1m : s1.mem = s.mem := by change (stepi s).mem = _; rw [hs1, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]
  have h1_err : r .ERR s1 = .None := by change r .ERR (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact herr
  have h1_ctx : r (.GPR xCtx) s1 = arena.ctxBase := by change r _ (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact hctx.1
  have hs2 := stepLdp s1 (base + 4#64) (sbpfGpr 2) (sbpfGpr 3) 2#7 16 (by decide) (by decide) (by decide) (by decide) h1_err
    (by change r .PC (stepi s) = _; rw [hs1, r_of_w_same]) h1_ctx (by simpa [emitSyscallReloadWords] using (hprog.of_program_eq h1p).fetch_at 1 (by simp [emitSyscallReloadWords]))
  let s2 := stepi s1
  have h2p : s2.program = s.program := by change (stepi s1).program = _; rw [hs2, w_program, w_program, w_program]; exact h1p
  have h2m : s2.mem = s.mem := by change (stepi s1).mem = _; rw [hs2, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h1m
  have h2_err : r .ERR s2 = .None := by change r .ERR (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1_err
  have h2_ctx : r (.GPR xCtx) s2 = arena.ctxBase := by change r _ (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1_ctx
  have hs3 := stepLdp s2 (base + 8#64) (sbpfGpr 4) (sbpfGpr 5) 4#7 32 (by decide) (by decide) (by decide) (by decide) h2_err
    (by change r .PC (stepi s1) = _; rw [hs2, r_of_w_same, bv64_add_assoc_const]; rfl) h2_ctx (by simpa [emitSyscallReloadWords] using (hprog.of_program_eq h2p).fetch_at 2 (by simp [emitSyscallReloadWords]))
  let s3 := stepi s2
  have h3p : s3.program = s.program := by change (stepi s2).program = _; rw [hs3, w_program, w_program, w_program]; exact h2p
  have h3m : s3.mem = s.mem := by change (stepi s2).mem = _; rw [hs3, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h2m
  have h3_err : r .ERR s3 = .None := by change r .ERR (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h2_err
  have h3_ctx : r (.GPR xCtx) s3 = arena.ctxBase := by change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h2_ctx
  have hs4 := stepLdp s3 (base + 12#64) (sbpfGpr 6) (sbpfGpr 7) 6#7 48 (by decide) (by decide) (by decide) (by decide) h3_err
    (by change r .PC (stepi s2) = _; rw [hs3, r_of_w_same, bv64_add_assoc_const]; rfl) h3_ctx (by simpa [emitSyscallReloadWords] using (hprog.of_program_eq h3p).fetch_at 3 (by simp [emitSyscallReloadWords]))
  let s4 := stepi s3
  have h4p : s4.program = s.program := by change (stepi s3).program = _; rw [hs4, w_program, w_program, w_program]; exact h3p
  have h4m : s4.mem = s.mem := by change (stepi s3).mem = _; rw [hs4, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h3m
  have h4_err : r .ERR s4 = .None := by change r .ERR (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_err
  have h4_ctx : r (.GPR xCtx) s4 = arena.ctxBase := by change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h3_ctx
  have hs5 := stepLdp s4 (base + 16#64) (sbpfGpr 8) (sbpfGpr 9) 8#7 64 (by decide) (by decide) (by decide) (by decide) h4_err
    (by change r .PC (stepi s3) = _; rw [hs4, r_of_w_same, bv64_add_assoc_const]; rfl) h4_ctx (by simpa [emitSyscallReloadWords] using (hprog.of_program_eq h4p).fetch_at 4 (by simp [emitSyscallReloadWords]))
  let s5 := stepi s4
  have h5p : s5.program = s.program := by change (stepi s4).program = _; rw [hs5, w_program, w_program, w_program]; exact h4p
  have h5m : s5.mem = s.mem := by change (stepi s4).mem = _; rw [hs5, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h4m
  have h5_err : r .ERR s5 = .None := by change r .ERR (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h4_err
  have h5_ctx : r (.GPR xCtx) s5 = arena.ctxBase := by change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h4_ctx
  have hs6 := stepLdp s5 (base + 20#64) (sbpfGpr 10) xCu 10#7 80 (by decide) (by decide) (by decide) (by decide) h5_err
    (by change r .PC (stepi s4) = _; rw [hs5, r_of_w_same, bv64_add_assoc_const]; rfl) h5_ctx (by simpa [emitSyscallReloadWords] using (hprog.of_program_eq h5p).fetch_at 5 (by simp [emitSyscallReloadWords]))
  let s6 := stepi s5
  have h6p : s6.program = s.program := by change (stepi s5).program = _; rw [hs6, w_program, w_program, w_program]; exact h5p
  have h6m : s6.mem = s.mem := by change (stepi s5).mem = _; rw [hs6, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h5m
  have h6_err : r .ERR s6 = .None := by change r .ERR (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_err
  have h6_pc : r .PC s6 = base + 24#64 := by change r .PC (stepi s5) = _; rw [hs6, r_of_w_same, bv64_add_assoc_const]; rfl
  have h6_ctx : r (.GPR xCtx) s6 = arena.ctxBase := by change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]; exact h5_ctx
  -- Step 6: LDR wTmp1, [xCtx, #96]
  have hf6 : fetch_inst (base + 24#64) s6 = some (encodeLdr32 xTmp1 xCtx 24#12) := by
    simpa [emitSyscallReloadWords] using (hprog.of_program_eq h6p).fetch_at 6 (by simp [emitSyscallReloadWords])
  have h6_stat : read_mem_bytes 4 (arena.ctxBase + 96#64) s6 = statusCode := by
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, h6m, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]; exact hstatus
  have hs7 : stepi s6 = w .PC (base + 28#64) (w (.GPR xTmp1) (BitVec.setWidth 64 statusCode) s6) := by
    rw [stepi_encodeLdr32 s6 (base + 24#64) xTmp1 xCtx 24#12 (by decide) (by decide) h6_err h6_pc hf6,
        h6_ctx, show ((BitVec.zeroExtend 64 24#12) <<< 2) = 96#64 by decide, h6_stat, bv64_add_assoc_const]; rfl
  let s7 := stepi s6
  have h7p : s7.program = s.program := by change (stepi s6).program = _; rw [hs7, w_program, w_program]; exact h6p
  have h7m : s7.mem = s.mem := by change (stepi s6).mem = _; rw [hs7, ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]; exact h6m
  have h7_err : r .ERR s7 = .None := by change r .ERR (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h6_err
  have h7_pc : r .PC s7 = base + 28#64 := by change r .PC (stepi s6) = _; rw [hs7, r_of_w_same]
  have h7_t1 : r (.GPR xTmp1) s7 = BitVec.setWidth 64 statusCode := by
    change r (.GPR xTmp1) (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_same]
  -- Step 7: CBNZ xTmp1, haltRel19
  have hf7 : fetch_inst (base + 28#64) s7 = some (encodeCbnz64 xTmp1 haltRel19) := by
    simpa [emitSyscallReloadWords] using (hprog.of_program_eq h7p).fetch_at 7 (by simp [emitSyscallReloadWords])
  have hne_iff : (BitVec.setWidth 64 statusCode ≠ 0#64) ↔ (statusCode ≠ 0#32) := by
    constructor
    · intro h h0; apply h; rw [h0]; rfl
    · intro h h0; apply h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
      rw [Nat.mod_eq_of_lt (by have := statusCode.isLt; omega)] at this
      exact this
  have hs8 : stepi s7 = w .PC (if statusCode ≠ 0#32 then haltAddr else base + 32#64) s7 := by
    rw [stepi_encodeCbnz64_0 s7 (base + 28#64) xTmp1 haltRel19 (by decide) h7_err h7_pc hf7, h7_t1]
    congr 1; split <;> split
    · rfl
    · exact absurd (hne_iff.mp ‹_›) ‹_›
    · exact absurd (hne_iff.mpr ‹_›) ‹_›
    · rw [bv64_add_assoc_const]; rfl
  have hs'_eq : s' = w .PC (if statusCode ≠ 0#32 then haltAddr else base + 32#64) s7 := hs8
  have h8m : s'.mem = s.mem := by rw [hs'_eq, ArmState.mem_w_eq_mem]; exact h7m
  have h8p : s'.program = s.program := by rw [hs'_eq, w_program]; exact h7p
  have h8_err : r .ERR s' = .None := by rw [hs'_eq, r_of_w_different (by decide)]; exact h7_err
  have hrm : ∀ (n : Nat) (a : BitVec 64) (st : ArmState), st.mem = s.mem → read_mem_bytes n a st = read_mem_bytes n a s :=
    fun n a st hm => by rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, hm, ← Memory.State.read_mem_bytes_eq_mem_read_bytes]
  have hother : ∀ fld : StateField,
      fld ≠ .PC → fld ≠ .GPR xTmp1 → fld ≠ .GPR xCu →
      (∀ i : Fin 11, fld ≠ .GPR (sbpfGpr i.val)) → r fld s' = r fld s := by
    intro fld hpc' ht1' hcu' hregs'
    have h0 := hregs' ⟨0, by decide⟩; have h1 := hregs' ⟨1, by decide⟩; have h2 := hregs' ⟨2, by decide⟩
    have h3 := hregs' ⟨3, by decide⟩; have h4 := hregs' ⟨4, by decide⟩; have h5 := hregs' ⟨5, by decide⟩
    have h6 := hregs' ⟨6, by decide⟩; have h7 := hregs' ⟨7, by decide⟩; have h8 := hregs' ⟨8, by decide⟩
    have h9 := hregs' ⟨9, by decide⟩; have h10 := hregs' ⟨10, by decide⟩
    rw [hs'_eq, r_of_w_different hpc']
    change r fld (stepi s6) = _; rw [hs7, r_of_w_different hpc', r_of_w_different ht1']
    change r fld (stepi s5) = _; rw [hs6, r_of_w_different hpc', r_of_w_different hcu', r_of_w_different h10]
    change r fld (stepi s4) = _; rw [hs5, r_of_w_different hpc', r_of_w_different h9, r_of_w_different h8]
    change r fld (stepi s3) = _; rw [hs4, r_of_w_different hpc', r_of_w_different h7, r_of_w_different h6]
    change r fld (stepi s2) = _; rw [hs3, r_of_w_different hpc', r_of_w_different h5, r_of_w_different h4]
    change r fld (stepi s1) = _; rw [hs2, r_of_w_different hpc', r_of_w_different h3, r_of_w_different h2]
    change r fld (stepi s) = _; rw [hs1, r_of_w_different hpc', r_of_w_different h1, r_of_w_different h0]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Arm64RegRel vm' s'
    refine ⟨h8_err, hregsMem.1, fun reg => ?_⟩
    rcases reg with ⟨rv, hrv⟩
    dsimp only
    match rv with
    | 0 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
      exact hregsMem.2.1 ⟨0, by decide⟩
    | 1 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s) = _; rw [hs1, r_of_w_different (by decide), r_of_w_same]
      exact hregsMem.2.1 ⟨1, by decide⟩
    | 2 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same, hrm 8 _ s1 h1m]
      exact hregsMem.2.1 ⟨2, by decide⟩
    | 3 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s1) = _; rw [hs2, r_of_w_different (by decide), r_of_w_same, hrm 8 _ s1 h1m]
      exact hregsMem.2.1 ⟨3, by decide⟩
    | 4 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same, hrm 8 _ s2 h2m]
      exact hregsMem.2.1 ⟨4, by decide⟩
    | 5 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s2) = _; rw [hs3, r_of_w_different (by decide), r_of_w_same, hrm 8 _ s2 h2m]
      exact hregsMem.2.1 ⟨5, by decide⟩
    | 6 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same, hrm 8 _ s3 h3m]
      exact hregsMem.2.1 ⟨6, by decide⟩
    | 7 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s3) = _; rw [hs4, r_of_w_different (by decide), r_of_w_same, hrm 8 _ s3 h3m]
      exact hregsMem.2.1 ⟨7, by decide⟩
    | 8 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same, hrm 8 _ s4 h4m]
      exact hregsMem.2.1 ⟨8, by decide⟩
    | 9 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s4) = _; rw [hs5, r_of_w_different (by decide), r_of_w_same, hrm 8 _ s4 h4m]
      exact hregsMem.2.1 ⟨9, by decide⟩
    | 10 =>
      rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
      change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same, hrm 8 _ s5 h5m]
      exact hregsMem.2.1 ⟨10, by decide⟩
    | n + 11 => omega
  · -- xCu restored
    rw [hs'_eq, r_of_w_different (by decide)]; change r _ (stepi s6) = _; rw [hs7, r_of_w_different (by decide), r_of_w_different (by decide)]
    change r _ (stepi s5) = _; rw [hs6, r_of_w_different (by decide), r_of_w_same, hrm 8 _ s5 h5m]
    exact hregsMem.2.2
  · -- GuestMemMapped preserved
    obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
    exact ⟨hroS, hroW, fun i hi => by rw [h8m]; exact hroB i hi,
           hstS, hstW, fun i hi => by rw [h8m]; exact hstB i hi,
           hhpS, hhpW, fun i hi => by rw [h8m]; exact hhpB i hi,
           hinS, hinW, fun i hi => by rw [h8m]; exact hinB i hi⟩
  · -- CtxMetadataLoaded preserved
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hctx
    exact ⟨(hother (.GPR 0#5) (by decide) (by decide) (by decide) (fun i => fun h => (sbpfGpr_ne_xCtx i.isLt).symm (StateField.GPR.inj h))).trans h0,
           (hrm 8 _ s' h8m).trans h1, (hrm 8 _ s' h8m).trans h2, (hrm 8 _ s' h8m).trans h3, (hrm 8 _ s' h8m).trans h4,
           (hrm 8 _ s' h8m).trans h5, (hrm 8 _ s' h8m).trans h6, (hrm 8 _ s' h8m).trans h7, (hrm 8 _ s' h8m).trans h8⟩
  · -- CallStackSynced preserved
    obtain ⟨hsz, hspSz, halTop, hcdEq, hspEq, hchk, hlrEq, hfr⟩ := hcs
    have hcd' := hother (.GPR xCallDepth) (by decide) (by decide) (by decide) (fun i h => (sbpfGpr_ne_xCallDepth i.isLt).symm (StateField.GPR.inj h))
    have hsp' := hother (.GPR 31#5) (by decide) (by decide) (by decide) (fun i h => (sbpfGpr_ne_31 i.isLt).symm (StateField.GPR.inj h))
    have hlr' := hother (.GPR 30#5) (by decide) (by decide) (by decide) (fun i h => (sbpfGpr_ne_30 i.isLt).symm (StateField.GPR.inj h))
    refine ⟨hsz, hspSz, halTop, hcd'.trans hcdEq, hsp'.trans hspEq,
            by unfold CheckSPAlignment read_gpr at hchk ⊢; rw [hsp']; exact hchk,
            hlr'.trans hlrEq, fun k hk => ?_⟩
    obtain ⟨r6, r7, r8, r9, r10, lr⟩ := hfr k hk
    exact ⟨(hrm 8 _ s' h8m).trans r6, (hrm 8 _ s' h8m).trans r7, (hrm 8 _ s' h8m).trans r8,
           (hrm 8 _ s' h8m).trans r9, (hrm 8 _ s' h8m).trans r10, (hrm 8 _ s' h8m).trans lr⟩
  · -- ProgramLoadedAt preserved
    exact hprogAll.of_program_eq h8p
  · -- xTmp1 = zeroExtend 64 statusCode
    rw [hs'_eq, r_of_w_different (by decide)]; exact h7_t1
  · -- PC = haltAddr iff statusCode ≠ 0
    rw [hs'_eq, r_of_w_same]

/-- Host external syscall dispatch ABI contract connecting spilled `TrjittNativeCtx` memory
to an arbitrary Solana `Sbpf.SyscallHandler` (`sys : UInt32 → VmState → StepOutcome`). -/
def HostSyscallDispatchSpec
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (words : List (BitVec 32)) (sys : Sbpf.SyscallHandler) (hash : UInt32) (nextPc : Nat)
    (reloadBase : BitVec 64) (dispatch : ArmState → ArmState) : Prop :=
  ∀ (vm : Sbpf.VmState) (s_in : ArmState),
    r .ERR s_in = .None →
    CtxRegsAndCuSynced arena vm s_in →
    GuestMemMapped arena vm.mem s_in →
    CtxMetadataLoaded arena s_in →
    CallStackSynced arena pcToAddr rootLr vm.frames s_in →
    ProgramLoadedAt s_in arena.codeBase words →
    let s_out := dispatch s_in
    r .ERR s_out = .None ∧
    r .PC s_out = reloadBase ∧
    ProgramLoadedAt s_out arena.codeBase words ∧
    match sys hash { vm with pc := nextPc } with
    | .cont vm' =>
      CtxRegsAndCuSynced arena vm' s_out ∧
      read_mem_bytes 4 (arena.ctxBase + 96#64) s_out = 0#32 ∧
      GuestMemMapped arena vm'.mem s_out ∧
      CtxMetadataLoaded arena s_out ∧
      CallStackSynced arena pcToAddr rootLr vm'.frames s_out
    | .halt code vm' =>
      CtxRegsAndCuSynced arena vm' s_out ∧
      read_mem_bytes 4 (arena.ctxBase + 96#64) s_out = BitVec.ofNat 32 (exitCodeStatusTag code) ∧
      GuestMemMapped arena vm'.mem s_out ∧
      CtxMetadataLoaded arena s_out ∧
      CallStackSynced arena pcToAddr rootLr vm'.frames s_out

/-- **Universal External Solana `SyscallHandler` Trampoline Theorem (`syscallTrampoline_preserves_simRel`):**
For EVERY `vm : VmState`, EVERY `sys : SyscallHandler`, and EVERY `imm : UInt32`, executing the
spill prologue (`run 6`), invoking any ABI-conforming host syscall `dispatch`, and executing the
reload epilogue (`run 8`) over **unmodified `LNSym`** preserves `FullArm64SimRel` across BOTH
`.cont vm'` (falling through to `reloadBase + 32#64`) AND `.halt code vm'` (branching to `haltAddr`
with exact non-zero `exitCodeStatusTag code` in `xTmp1`)! -/
theorem syscallTrampoline_preserves_simRel
    (arena : NativeArena) (pcToAddr : Nat → BitVec 64) (rootLr : BitVec 64)
    (words : List (BitVec 32)) (vm : Sbpf.VmState) (sys : Sbpf.SyscallHandler) (imm : UInt32)
    (nextPc : Nat) (spillBase reloadBase : BitVec 64) (haltRel19 : BitVec 19)
    (dispatch : ArmState → ArmState) (s : ArmState)
    (hdisj : NativeArenaDisjoint arena)
    (hsim : FullArm64SimRel arena pcToAddr rootLr words vm s)
    (hpc : r .PC s = spillBase)
    (hprogSpill : ProgramLoadedAt s spillBase emitSyscallSpillWords)
    (hprogReload : ProgramLoadedAt (dispatch (run 6 s)) reloadBase (emitSyscallReloadWords haltRel19))
    (hspec : HostSyscallDispatchSpec arena pcToAddr rootLr words sys imm nextPc reloadBase dispatch) :
    let haltAddr := (reloadBase + 28#64) + BitVec.signExtend 64 (haltRel19 ++ 0b00#2)
    let s_final := run 8 (dispatch (run 6 s))
    match sys imm { vm with pc := nextPc } with
    | .cont vm' =>
      FullArm64SimRel arena pcToAddr rootLr words vm' s_final ∧
      r (.GPR xTmp1) s_final = 0#64 ∧
      r .PC s_final = reloadBase + 32#64
    | .halt code vm' =>
      FullArm64SimRel arena pcToAddr rootLr words vm' s_final ∧
      r (.GPR xTmp1) s_final = BitVec.ofNat 64 (exitCodeStatusTag code) ∧
      r .PC s_final = haltAddr := by
  intro haltAddr s_final
  obtain ⟨hctxRegs, hsimSpill, _⟩ :=
    emitSyscallSpill_lnsym_sound arena pcToAddr rootLr vm s spillBase words hdisj hsim hpc hprogSpill
  have hdisp := hspec vm (run 6 s) hsimSpill.1.1 hctxRegs hsimSpill.2.2.1 hsimSpill.2.2.2.1 hsimSpill.2.2.2.2.1 hsimSpill.2.2.2.2.2
  obtain ⟨hErrOut, hPcOut, hProgOut, hOutMatch⟩ := hdisp
  cases hsys : sys imm { vm with pc := nextPc } with
  | cont vm' =>
    simp only [hsys] at hOutMatch ⊢
    obtain ⟨hRegsOut, hStat0, hMapOut, hCtxOut, hCsOut⟩ := hOutMatch
    obtain ⟨hSimEnd, hT1End, hPcEnd⟩ :=
      emitSyscallReload_lnsym_sound arena pcToAddr rootLr vm' (dispatch (run 6 s)) reloadBase words haltRel19 0#32
        hErrOut hRegsOut hStat0 hMapOut hCtxOut hCsOut hProgOut hPcOut hprogReload
    have h0_64 : BitVec.setWidth 64 (0#32 : BitVec 32) = 0#64 := by decide
    refine ⟨hSimEnd, by rw [hT1End, h0_64], by simpa using hPcEnd⟩
  | halt code vm' =>
    simp only [hsys] at hOutMatch ⊢
    obtain ⟨hRegsOut, hStatC, hMapOut, hCtxOut, hCsOut⟩ := hOutMatch
    obtain ⟨hSimEnd, hT1End, hPcEnd⟩ :=
      emitSyscallReload_lnsym_sound arena pcToAddr rootLr vm' (dispatch (run 6 s)) reloadBase words haltRel19
        (BitVec.ofNat 32 (exitCodeStatusTag code))
        hErrOut hRegsOut hStatC hMapOut hCtxOut hCsOut hProgOut hPcOut hprogReload
    have ⟨hpos, hlt⟩ := exitCodeStatusTag_pos code
    have hne : BitVec.ofNat 32 (exitCodeStatusTag code) ≠ 0#32 := by
      intro h0; have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hwid : BitVec.setWidth 64 (BitVec.ofNat 32 (exitCodeStatusTag code)) = BitVec.ofNat 64 (exitCodeStatusTag code) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨hSimEnd, by rw [hT1End, hwid], by simpa [hne] using hPcEnd⟩

end SyscallSim

end Trjitt.Emit.MemAndCallSim
