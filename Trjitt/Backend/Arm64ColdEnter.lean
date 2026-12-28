import Trjitt.Backend.Arm64ColdCycle

/-!
# Into and out of the ARM64 cold stepper

`spill_run` puts the guest's registers into the context and the return address on the stack; that is the loop invariant. `reload_run`
puts them back, and `halt_run` takes the host from a halt label to the epilogue entry of its exit code.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

set_option maxHeartbeats 200000
set_option autoImplicit false

theorem half_lo (a : BitVec 64) (M : Memory) : extractLsb' 0 64 (Memory.read_bytes 16 a M) = Memory.read_bytes 8 a M := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide), Nat.zero_add]
  simp [hj, show j < 16 * 8 by omega]

theorem half_hi (a : BitVec 64) (M : Memory) : extractLsb' 64 64 (Memory.read_bytes 16 a M) = Memory.read_bytes 8 (a + 8#64) M := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide), BitVec.add_assoc,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + j / 8 = (64 + j) / 8 by omega, show j % 8 = (64 + j) % 8 by omega]
  simp [hj, show 64 + j < 16 * 8 by omega]

theorem two_lo (x y : BitVec 64) : extractLsb' 0 64 (two x y) = x := pair_lo y x
theorem two_hi (x y : BitVec 64) : extractLsb' 64 64 (two x y) = y := pair_hi y x

section
variable {ver : Version} {env : HostEnv} {sp fb lr : BitVec 64} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {G : Regs} {k : Nat}

/-- The guest's registers in the host's. -/
def RegsG (R : Nat → UInt64) (G : Regs) : Prop := ∀ i, i < 11 → G (sbpfGpr i) = (R i).toBitVec

abbrev guestRegs : List (BitVec 5) := [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5]

/-- **The reload**: guest registers back, the rest as it was. -/
theorem reload_val {F : BitVec 4 → Option Bool} {M : Memory} {ctx : BitVec 64} (h0 : G 0#5 = ctx) (hR : RegsAt ctx R M) :
    RegsG R (exec reload ⟨G, F, M⟩).G ∧ Same guestRegs G (exec reload ⟨G, F, M⟩).G ∧ (exec reload ⟨G, F, M⟩).M = M := by
  subst h0
  have lo : ∀ {imm : BitVec 7} (i : Nat), (signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 (8 * i) → i < 11 →
      extractLsb' 0 64 (Memory.read_bytes 16 (G 0#5 + signExtend 64 imm <<< 3) M) = (R i).toBitVec := fun i h hi => by rw [half_lo, h, hR i hi]
  have hi' : ∀ {imm : BitVec 7} (i : Nat), (signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 (8 * i) → i + 1 < 11 →
      extractLsb' 64 64 (Memory.read_bytes 16 (G 0#5 + signExtend 64 imm <<< 3) M) = (R (i + 1)).toBitVec := fun i h hi => by
    rw [half_hi, h, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega, hR _ hi]
  refine ⟨fun i hi => ?_, by unfold reload; same, rfl⟩
  match i, hi with
  | 0, _ => exact lo 0 (by decide) (by decide)
  | 1, _ => exact hi' 0 (by decide) (by decide)
  | 2, _ => exact lo 2 (by decide) (by decide)
  | 3, _ => exact hi' 2 (by decide) (by decide)
  | 4, _ => exact lo 4 (by decide) (by decide)
  | 5, _ => exact hi' 4 (by decide) (by decide)
  | 6, _ => exact lo 6 (by decide) (by decide)
  | 7, _ => exact hi' 6 (by decide) (by decide)
  | 8, _ => exact lo 8 (by decide) (by decide)
  | 9, _ => exact hi' 8 (by decide) (by decide)
  | 10, _ =>
    show setWidth 64 (Memory.read_bytes 8 (G 0#5 + zeroExtend 64 10#12 <<< 3) M) = _
    rw [show (zeroExtend 64 10#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 (8 * 10) by decide, hR 10 (by decide)]; exact BitVec.setWidth_eq _

/-- **The spill** makes the loop invariant's memory. -/
theorem spill_held (g : Ground env sp fb) {F : BitVec 4 → Option Bool} (h0 : G 0#5 = env.ctx) (hs : G 31#5 = sp) (hl : G 30#5 = lr) (hR : RegsG R G) (hm : HostMem ver env HL m fb.toNat s)
    (ht : t.mem = (exec spill ⟨G, F, s.mem⟩).M) : Held ver env sp fb lr HL m R s.mem t := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  -- the writes, one by one
  let M1 := Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 0) (two (R 0).toBitVec (R 1).toBitVec) s.mem
  let M2 := Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 16) (two (R 2).toBitVec (R 3).toBitVec) M1
  let M3 := Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 32) (two (R 4).toBitVec (R 5).toBitVec) M2
  let M4 := Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 48) (two (R 6).toBitVec (R 7).toBitVec) M3
  let M5 := Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 64) (two (R 8).toBitVec (R 9).toBitVec) M4
  let M6 := Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 80) (R 10).toBitVec M5
  have em : t.mem = Memory.write_bytes 16 (sp - 16#64) (two lr 0#64) M6 := by
    rw [ht]
    rw [show (exec spill ⟨G, F, s.mem⟩).M = Memory.write_bytes 16 (G 31#5 - 16#64) (two (G 30#5) 0#64) (Memory.write_bytes 8 (G 0#5 + zeroExtend 64 10#12 <<< 3) (G 11#5)
      (Memory.write_bytes 16 (G 0#5 + signExtend 64 8#7 <<< 3) (two (G 9#5) (G 10#5)) (Memory.write_bytes 16 (G 0#5 + signExtend 64 6#7 <<< 3) (two (G 7#5) (G 8#5))
        (Memory.write_bytes 16 (G 0#5 + signExtend 64 4#7 <<< 3) (two (G 5#5) (G 6#5)) (Memory.write_bytes 16 (G 0#5 + signExtend 64 2#7 <<< 3) (two (G 3#5) (G 4#5))
          (Memory.write_bytes 16 (G 0#5 + signExtend 64 0#7 <<< 3) (two (G 1#5) (G 2#5)) s.mem)))))) from by kernel_rfl]
    rw [h0, hs, hl, show G 1#5 = _ from hR 0 (by decide), show G 2#5 = _ from hR 1 (by decide), show G 3#5 = _ from hR 2 (by decide), show G 4#5 = _ from hR 3 (by decide),
      show G 5#5 = _ from hR 4 (by decide), show G 6#5 = _ from hR 5 (by decide), show G 7#5 = _ from hR 6 (by decide), show G 8#5 = _ from hR 7 (by decide),
      show G 9#5 = _ from hR 8 (by decide), show G 10#5 = _ from hR 9 (by decide), show G 11#5 = _ from hR 10 (by decide),
      show (signExtend 64 0#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 0 by decide, show (signExtend 64 2#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 16 by decide,
      show (signExtend 64 4#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 32 by decide, show (signExtend 64 6#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 48 by decide,
      show (signExtend 64 8#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 64 by decide, show (zeroExtend 64 10#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 80 by decide]
  have at' : ∀ d, d < 0x118 → (env.ctx + BitVec.ofNat 64 d).toNat = env.ctx.toNat + d := fun d hd => add_toNat (by omega)
  have w16 : ∀ {M : Memory} {d : Nat} {v : BitVec (16 * 8)} {x : BitVec 64}, d ≤ 72 → (x.toNat < env.ctx.toNat ∨ env.ctx.toNat + 0x58 ≤ x.toNat) →
      Memory.write_bytes 16 (env.ctx + BitVec.ofNat 64 d) v M x = M x := fun {M d v x} hd hx => by
    have := at' d (by omega)
    rcases hx with h | h
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  have out : ∀ x : BitVec 64, (x.toNat < env.ctx.toNat ∨ env.ctx.toNat + 0x58 ≤ x.toNat) → (x.toNat < sp.toNat - 16 ∨ sp.toNat ≤ x.toNat) → t.mem x = s.mem x := by
    intro x hx hy
    have e1 : t.mem x = M6 x := by
      rw [em]
      rcases hy with h | h
      · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
      · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
    have e2 : M6 x = M5 x := by
      have := at' 80 (by decide)
      rcases hx with h | h
      · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
      · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
    exact e1.trans (e2.trans ((w16 (by decide) hx).trans ((w16 (by decide) hx).trans ((w16 (by decide) hx).trans ((w16 (by decide) hx).trans (w16 (by decide) hx))))))
  have a0 := at' 0 (by decide)
  have a16 := at' 16 (by decide)
  have a32 := at' 32 (by decide)
  have a48 := at' 48 (by decide)
  have a64 := at' 64 (by decide)
  have a80 := at' 80 (by decide)
  have r0 : Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 0) t.mem = two (R 0).toBitVec (R 1).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have r2 : Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 16) t.mem = two (R 2).toBitVec (R 3).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have r4 : Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 32) t.mem = two (R 4).toBitVec (R 5).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have r6 : Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 48) t.mem = two (R 6).toBitVec (R 7).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have r8 : Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 64) t.mem = two (R 8).toBitVec (R 9).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have r10 : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 80) t.mem = (R 10).toBitVec := by
    rw [em, read_apart (by omega) (by omega) (by omega)]
    exact read_same (by omega) (by decide)
  have lo : ∀ {d : Nat} {x y : BitVec 64}, Memory.read_bytes 16 (env.ctx + BitVec.ofNat 64 d) t.mem = two x y →
      Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 d) t.mem = x ∧ Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 (d + 8)) t.mem = y := fun {d x y} h => by
    refine ⟨by rw [← half_lo, h, two_lo], ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact (half_hi _ _).symm.trans (by rw [h, two_hi])
  refine ⟨?_, fun i hi => ?_, ⟨?_, hm.tables.congr (fun x a b => out x (by omega) (by omega)), hm.ready.congr g.wf (fun x hx => out x (by have := (g.wf.ready_apart hx).2; omega)
      (by have := (g.wf.ready_apart hx).1; omega))⟩, fun x a b c => out x (by omega) (by omega)⟩
  · rw [em, read_same (by omega) (by decide), two_lo]
  · match i, hi with
    | 0, _ => exact (lo r0).1
    | 1, _ => exact (lo r0).2
    | 2, _ => exact (lo r2).1
    | 3, _ => exact (lo r2).2
    | 4, _ => exact (lo r4).1
    | 5, _ => exact (lo r4).2
    | 6, _ => exact (lo r6).1
    | 7, _ => exact (lo r6).2
    | 8, _ => exact (lo r8).1
    | 9, _ => exact (lo r8).2
    | 10, _ => exact r10
  · refine hm.mapped.frame (fun o ho a h1 h2 => out a ?_ ?_) (fun i hi => out _ ?_ ?_)
    · have hd' := (hm.mapped.owned_sep o ho).1
      unfold HostSpan.disjoint HostEnv.ctxSpan at hd'
      dsimp only at hd'
      omega
    · have hd' := (hm.mapped.owned_sep o ho).2
      unfold HostSpan.disjoint at hd'
      omega
    · rw [add_toNat (by omega)]; omega
    · rw [add_toNat (by omega)]; omega

end

#trjitt_verify_axioms reload_val
#trjitt_verify_axioms spill_held

end Trjitt.Backend.Arm64Cold
