import Trjitt.Backend.X64SymRun

/-!
# The code of the macros that compute one register for a fixed price

`Writes ScrA prof vm emit d v`: what `emit` appends leaves `v` in the host register of `d` and touches the scratch registers `T` besides. One theorem for
each macro, with every source in `r0..r10`.
-/

namespace Trjitt.Backend.X64SymRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.ConstDiv
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq

/-- The registers a macro may use besides its destinations. -/
def Scratch (q : X64Reg) : Prop := q = rax ∨ q = rcx ∨ q = rdx

theorem host_scratch : ∀ i : Fin 10, ¬ Scratch (hostReg i) := by unfold Scratch; decide
theorem cu_scratch : ¬ Scratch x64Cu := by unfold Scratch; decide

/-- `emit` computes `v` in the host register of `d`, and changes no other but those in `T`. -/
def Writes (T : X64Reg → Prop) (prof : Profile) (vm : VmState) (emit : CodeBuf → CodeBuf) (d : Fin 10) (v : UInt64) : Prop :=
  ∀ (b : CodeBuf) (G0 : Gprs), Holds vm G0 → ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emit b) G Φ ∧ G.get (hostReg d) = v.toBitVec ∧
    ∀ q, q ≠ hostReg d → ¬ T q → G.get q = G0.get q

/-- `rax`, and for a division `rdx`. -/
abbrev ScrA (q : X64Reg) : Prop := q = rax
abbrev ScrD (q : X64Reg) : Prop := q = rax ∨ q = rdx
/-- `rdx` only if the plan of the division multiplies. -/
abbrev ScrP (clob : Bool) (q : X64Reg) : Prop := q = rax ∨ (q = rdx ∧ clob = true)

theorem start_load {prof : Profile} {vm : VmState} {G0 : Gprs} (b : CodeBuf) (H : Holds vm G0) {r : Sbpf.Reg} (hr : r.toNat < 11) {D : X64Reg} (hD : Hot D) :
    ∃ G', Sym prof (vm.getReg 10) G0 b (emitLoadGuestReg b D r) G' (fun _ => True) ∧ ∀ q, G'.get q = if D = q then (vm.getReg r).toBitVec else G0.get q :=
  Sym.load .start true_stable (fun h => by rw [H ⟨r.toNat, h⟩, reg_fin h]) hr hD

theorem of_sym {prof : Profile} {v10 : UInt64} {G0 G : Gprs} {b b' b2 : CodeBuf} {Φ : Rflags → Prop} {P : Gprs → Prop} (S : Sym prof v10 G0 b b' G Φ)
    (e : b2 = b') (h : P G) : ∃ G Φ, Sym prof v10 G0 b b2 G Φ ∧ P G := ⟨G, Φ, e ▸ S, h⟩

section
variable (prof : Profile) (vm : VmState) (ct ca : UInt8) (d : Fin 10) {s : Sbpf.Reg} (hs : s.toNat < 11) (r2 r3 : UInt8) (a0 a1 : UInt32)
include hs

theorem writes_rot64 (h1 : 1 ≤ a0.toNat) (h2 : a0.toNat < 64) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .rot64Imm ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d (evalRotl64 (vm.getReg s) a0.toNat) := fun b G0 H => by
  obtain ⟨G1, S1, k1⟩ := start_load (prof := prof) b H hs (hot_host d)
  have ha : ((64 - a0.toNat % 64) % 64).toUInt8.toNat = 64 - a0.toNat := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have hz : (((64 - a0.toNat % 64) % 64).toUInt8 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by rw [h] at ha; simp at ha; omega
  have S2 := S1.ror64 (hot_host d) ((64 - a0.toNat % 64) % 64).toUInt8
  refine of_sym (S2) ?_ ⟨?_, fun q hq _ => ?_⟩
  · dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hz, Bool.false_eq_true]
  · rw [gprs_get_set_self, k1, ite_eq_left rfl, ha, Nat.mod_eq_of_lt (by omega)]
    exact (rotl64_eq_rotateRight _ _ h1 h2).symm
  · rw [gprs_get_set_ne _ (Ne.symm hq), k1, ite_eq_right (Ne.symm hq)]

theorem writes_rot32 (h1 : 1 ≤ a0.toNat) (h2 : a0.toNat < 32) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .rot32Imm ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d (evalRotl32 (vm.getReg s) a0.toNat) := fun b G0 H => by
  obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hs hot_rax
  have ha : ((32 - a0.toNat % 32) % 32).toUInt8.toNat = 32 - a0.toNat := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have hz : (((32 - a0.toNat % 32) % 32).toUInt8 == 0) = false := beq_eq_false_iff_ne.mpr fun h => by rw [h] at ha; simp at ha; omega
  have hz' : (((32 - a0.toNat % 32) % 32).toUInt8 != 0) = true := by simp [bne, hz]
  have step : ∃ G2 Φ, Sym prof (vm.getReg 10) G0 b (if hostReg d == (resolveGuestSrc b s rax).2 && ((32 - a0.toNat % 32) % 32).toUInt8 != 0 then (resolveGuestSrc b s rax).1
      else emitMov32rr (resolveGuestSrc b s rax).1 (hostReg d) (resolveGuestSrc b s rax).2) G2 Φ ∧
      (G2.get (hostReg d)).setWidth 32 = (vm.getReg s).toBitVec.setWidth 32 ∧ ∀ q, q ≠ hostReg d → G2.get q = G1.get q := by
    rw [hz', Bool.and_true]
    by_cases he : hostReg d = (resolveGuestSrc b s rax).2
    · exact ⟨G1, _, by rw [he, beq_self_eq_true]; exact S1, by rw [he, k1], fun _ _ => rfl⟩
    · refine ⟨_, _, by rw [beq_eq_false_iff_ne.mpr he]; exact S1.mov32 (hot_host d), ?_, fun q hq => gprs_get_set_ne _ (Ne.symm hq) _⟩
      rw [gprs_get_set_self, k1]; simp
  obtain ⟨G2, Φ, S2, k3, k4⟩ := step
  refine of_sym (S2.ror32 (hot_host d) ((32 - a0.toNat % 32) % 32).toUInt8) ?_ ⟨?_, fun q hq hn => ?_⟩
  · dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hz, Bool.false_eq_true]
  · rw [gprs_get_set_self, k3, ha, Nat.mod_eq_of_lt (by omega)]
    exact (rotl32_eq_rotateRight _ _ h1 h2).symm
  · rw [gprs_get_set_ne _ (Ne.symm hq), k4 q hq, k2 q (fun h => hn h)]

theorem writes_lea : Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .leaImm64 ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d
    (vm.getReg s + sext32To64 (Int32.ofUInt32 a0)) := fun b G0 H => by
  obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hs hot_rax
  refine of_sym (S1.lea (S := (resolveGuestSrc b s rax).2) true_stable (hot_host d) (Int32.ofUInt32 a0)) ?_ ⟨?_, fun q hq hn => ?_⟩
  · dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  · rw [gprs_get_set_self, k1, ← sext32To64_toBitVec]; rfl
  · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]

omit hs in
theorem and_ff (x : UInt64) : (x.toBitVec.setWidth 8).setWidth 64 = (x &&& 0xFF).toBitVec := by trjitt_bv_arith
omit hs in
theorem and_ffff (x : UInt64) : (x.toBitVec.setWidth 16).setWidth 64 = (x &&& 0xFFFF).toBitVec := by trjitt_bv_arith

theorem writes_zext (h : a0 = 8 ∨ a0 = 16 ∨ a0 = 32) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .zextShift64 ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d
      (match (generalizing := false) a0 with | 8 => vm.getReg s &&& 0xFF | 16 => vm.getReg s &&& 0xFFFF | _ => zext32 (vm.getReg s)) := fun b G0 H => by
  obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hs hot_rax
  rcases h with rfl | rfl | rfl
  · refine of_sym (S1.movzx8 (S := (resolveGuestSrc b s rax).2) true_stable (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact and_ff _
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]
  · refine of_sym (S1.movzx16 (S := (resolveGuestSrc b s rax).2) true_stable (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact and_ffff _
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]
  · refine of_sym (S1.mov32 (S := (resolveGuestSrc b s rax).2) (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact (zext32_toBitVec _).symm
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]

omit hs in
theorem shl_nat (x : UInt64) {n : Nat} (hn : n < 64) : (x <<< UInt64.ofNat n).toBitVec = x.toBitVec <<< n := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((UInt64.ofNat n).toBitVec % 64).toNat).toNat = _
  rw [(by decide : ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val) ⟨n, hn⟩]

omit hs in
theorem shr_nat (x : UInt64) {n : Nat} (hn : n < 64) : (x >>> UInt64.ofNat n).toBitVec = x.toBitVec >>> n := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> ((UInt64.ofNat n).toBitVec % 64).toNat).toNat = _
  rw [(by decide : ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val) ⟨n, hn⟩]

omit hs in
theorem sext_arsh (x : UInt64) (w : Nat) (h1 : 0 < w) (h2 : w < 64) :
    (x.toBitVec.setWidth w).signExtend 64 = (arsh64 (x <<< UInt64.ofNat (64 - w)) (UInt64.ofNat (64 - w))).toBitVec := by
  rw [arsh64_toBitVec_eq_sshiftRight _ _ (by omega) (by omega), shl_nat x (by omega), bv64_shl_ashr_eq_sext _ w h1 h2, bv_extractLsb'_zero_eq_setWidth]

theorem writes_sext (h : a0 = 8 ∨ a0 = 16 ∨ a0 = 32) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .sextShift64 ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d
      (arsh64 (vm.getReg s <<< UInt64.ofNat (64 - a0.toNat)) (UInt64.ofNat (64 - a0.toNat))) := fun b G0 H => by
  obtain ⟨G1, S1, k1, k2, -⟩ := Sym.src (prof := prof) (b := b) .start true_stable (fun h => H.at h) hs hot_rax
  rcases h with rfl | rfl | rfl
  · refine of_sym (S1.movsx8 (S := (resolveGuestSrc b s rax).2) (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact sext_arsh _ 8 (by decide) (by decide)
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]
  · refine of_sym (S1.movsx16 (S := (resolveGuestSrc b s rax).2) (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact sext_arsh _ 16 (by decide) (by decide)
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]
  · refine of_sym (S1.movsxd (S := (resolveGuestSrc b s rax).2) (hot_host d)) ?_ ⟨?_, fun q hq hn => ?_⟩
    · dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
      rfl
    · rw [gprs_get_set_self, k1]; exact sext_arsh _ 32 (by decide) (by decide)
    · rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]

omit hs in
theorem mask_small {w : Nat} (hw : w < 31) :
    (Int32.ofInt ((1 <<< w) - 1)).toBitVec.signExtend 64 = (((1 : UInt64) <<< UInt64.ofNat w) - 1).toBitVec :=
  (show ∀ n : Fin 31, (Int32.ofInt ((1 <<< n.val) - 1)).toBitVec.signExtend 64 =
      (((1 : UInt64) <<< UInt64.ofNat n.val) - 1).toBitVec by decide) ⟨w, hw⟩

theorem writes_ubfx (h0 : a0.toNat < 64) (h1 : 0 < a1.toNat) (h2 : a1.toNat < 64) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .ubfx64 ct ca d.val.toUInt8 s r2 r3 a0 a1).1) d (evalUbfx64 (vm.getReg s) a0.toNat a1.toNat) := fun b G0 H => by
  obtain ⟨G1, S1, k1⟩ := start_load (prof := prof) b H hs (hot_host d)
  have ev : evalUbfx64 (vm.getReg s) a0.toNat a1.toNat = (vm.getReg s >>> UInt64.ofNat a0.toNat) &&& ((1 <<< UInt64.ofNat a1.toNat) - 1) := rfl
  -- the field, shifted down
  have step : ∃ G2 Φ, Sym prof (vm.getReg 10) G0 b (if a0.toNat % 64 == 0 then emitLoadGuestReg b (hostReg d) s
        else emitShift64imm (emitLoadGuestReg b (hostReg d) s) .shr (hostReg d) (a0.toNat % 64).toUInt8) G2 Φ ∧
      G2.get (hostReg d) = (vm.getReg s >>> UInt64.ofNat a0.toNat).toBitVec ∧ ∀ q, q ≠ hostReg d → G2.get q = G0.get q := by
    rw [Nat.mod_eq_of_lt h0]
    by_cases hz : a0.toNat = 0
    · refine ⟨G1, _, by rw [hz]; exact S1, ?_, fun q hq => by rw [k1, ite_eq_right (Ne.symm hq)]⟩
      rw [k1, ite_eq_left rfl, hz, shr_nat _ (by decide)]; exact (BitVec.ushiftRight_zero _).symm
    · refine ⟨_, _, by rw [beq_eq_false_iff_ne.mpr hz]; exact S1.shift (hot_host d) .shr _, ?_, fun q hq => by
        rw [gprs_get_set_ne _ (Ne.symm hq), k1, ite_eq_right (Ne.symm hq)]⟩
      have e : a0.toNat.toUInt8.toNat % 64 = a0.toNat := by simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
      rw [gprs_get_set_self, e, k1, ite_eq_left rfl, shr_nat _ h0]; rfl
  obtain ⟨G2, Φ, S2, k2, k3⟩ := step
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  generalize (if a0.toNat % 64 == 0 then emitLoadGuestReg b (hostReg d) s
        else emitShift64imm (emitLoadGuestReg b (hostReg d) s) .shr (hostReg d) (a0.toNat % 64).toUInt8) = b2 at S2
  rw [ev]
  generalize vm.getReg s >>> UInt64.ofNat a0.toNat = x at k2
  have one : ∀ {b' : CodeBuf} {v : BitVec 64} {Ψ : Rflags → Prop}, Sym prof (vm.getReg 10) G0 b b' (G2.set (hostReg d) v) Ψ → v = (x &&& ((1 <<< UInt64.ofNat a1.toNat) - 1)).toBitVec →
      ∃ G Φ, Sym prof (vm.getReg 10) G0 b b' G Φ ∧ G.get (hostReg d) = (x &&& ((1 <<< UInt64.ofNat a1.toNat) - 1)).toBitVec ∧
        ∀ q, q ≠ hostReg d → ¬ ScrA q → G.get q = G0.get q := fun h hv =>
    ⟨_, _, h, by rw [gprs_get_set_self]; exact hv, fun q hq _ => by rw [gprs_get_set_ne _ (Ne.symm hq), k3 q hq]⟩
  split
  · rename_i h; rw [beq_iff_eq] at h
    exact one (Sym.movzx8 (S := hostReg d) (S2.mono (Ψ := fun _ => True) fun _ _ => trivial) true_stable (hot_host d)) (by rw [k2, h]; exact and_ff _)
  split
  · rename_i h; rw [beq_iff_eq] at h
    exact one (Sym.movzx16 (S := hostReg d) (S2.mono (Ψ := fun _ => True) fun _ _ => trivial) true_stable (hot_host d)) (by rw [k2, h]; exact and_ffff _)
  split
  · rename_i h; rw [beq_iff_eq] at h
    exact one (S2.mov32 (S := hostReg d) (hot_host d)) (by rw [k2, h]; exact (zext32_toBitVec _).symm)
  split
  · rename_i h; rw [beq_iff_eq] at h; omega
  split
  · rename_i h
    have S3 := S2.seq _ (emits_alu64ri prof _ .and (by decide) (hostReg d) (Int32.ofInt ((1 <<< a1.toNat) - 1))) ⟨trivial, trivial⟩ (m := stdMask d)
      ⟨std_dst d, trivial⟩ (std_hot d)
    refine one S3 ?_
    show evalX64Alu .and (G2.get (hostReg d)) _ = _
    rw [k2, mask_small h, UInt64.toBitVec_and]; rfl
  · have S3 := S2.seq _ (emits_imm64 prof b2 rax (((1 : UInt64) <<< a1.toNat.toUInt64) - 1)) (imm64_pre prof _ _ _) (m := stdMask d) (imm64_within prof _ _ (std_rax d)) (std_hot d)
    have S4 := S3.alu (S := rax) (hot_host d) .and (by decide)
    refine ⟨_, _, S4, ?_, fun q hq hn => ?_⟩
    · have e1 := RegInsn.run_frame _ (imm64_within prof (m := FrameSpec.regBit rax.val ||| flagsBit) rax (((1 : UInt64) <<< a1.toNat.toUInt64) - 1) (by decide)) G2 (hostReg d)
        ((by decide : ∀ d : Fin 10, (((FrameSpec.regBit rax.val ||| flagsBit) &&& FrameSpec.regBit (hostReg d).val) == 0) = true) d)
      rw [gprs_get_set_self, e1, imm64_run, gprs_get_set_self, k2, UInt64.toBitVec_and]; rfl
    · have e1 := RegInsn.run_frame _ (imm64_within prof (m := FrameSpec.regBit rax.val ||| flagsBit) rax (((1 : UInt64) <<< a1.toNat.toUInt64) - 1) (by decide)) G2 q
        ((by decide : ∀ q : X64Reg, q ≠ rax → (((FrameSpec.regBit rax.val ||| flagsBit) &&& FrameSpec.regBit q.val) == 0) = true) q (fun h => hn h))
      rw [gprs_get_set_ne _ (Ne.symm hq), e1, k3 q hq]

theorem writes_shiftAdd {i : Sbpf.Reg} (hi : i.toNat < 11) (h : a0.toNat < 64) :
    Writes ScrA prof vm (fun b => (emitX64MacroStraightLine b .shiftAdd64 ct ca d.val.toUInt8 s i r3 a0 a1).1) d (evalShiftAdd64 (vm.getReg s) (vm.getReg i) a0.toNat) := fun b G0 H => by
  have small : ∀ {x : BitVec 64} {n : Nat}, n < 4 → x * BitVec.ofNat 64 (2 ^ n) = x <<< n := fun {x n} hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ n < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega))]
  have ev : (evalShiftAdd64 (vm.getReg s) (vm.getReg i) a0.toNat).toBitVec = (vm.getReg s).toBitVec + (vm.getReg i).toBitVec <<< a0.toNat := by
    unfold evalShiftAdd64; rw [UInt64.toBitVec_add, shl_nat _ h]
  have r10 : ∀ {r : Sbpf.Reg}, r.toNat < 11 → ¬ r.toNat < 10 → r = 10 := fun h1 h2 => UInt8.toNat_inj.mp (by show _ = 10; omega)
  have lt : ∀ r : Fin 10, r.val.toUInt8.toNat < 11 := by decide
  dsimp only [emitX64MacroStraightLine]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10]
  by_cases h4 : a0.toNat < 4
  · simp only [h4, ↓reduceDIte]
    have fin : ∀ {b1 : CodeBuf} {G1 : Gprs} {A B : X64Reg}, Sym prof (vm.getReg 10) G0 b b1 G1 (fun _ => True) → B ≠ rsp → G1.get A = (vm.getReg s).toBitVec →
        G1.get B = (vm.getReg i).toBitVec → (∀ q, q ≠ rax → G1.get q = G0.get q) →
        ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emitLea64Sib b1 (hostReg d) A B ⟨a0.toNat, h4⟩ 0) G Φ ∧ G.get (hostReg d) = (evalShiftAdd64 (vm.getReg s) (vm.getReg i) a0.toNat).toBitVec ∧
          ∀ q, q ≠ hostReg d → ¬ ScrA q → G.get q = G0.get q := fun S1 hB eA eB k =>
      ⟨_, _, S1.leaSib true_stable (hot_host d) _ hB, by rw [gprs_get_set_self, eA, eB, small h4, ev], fun q hq hn => by
        rw [gprs_get_set_ne _ (Ne.symm hq), k q (fun h => hn h)]⟩
    have reg : ∀ {r : Sbpf.Reg} (h : r.toNat < 10), G0.get (hostRegOf r) = (vm.getReg r).toBitVec := fun {r} h => by
      rw [hostRegOf_lt h, H ⟨r.toNat, h⟩, reg_fin h]
    have ne : ∀ {r : Sbpf.Reg} (h : r.toNat < 10), hostRegOf r ≠ rax ∧ hostRegOf r ≠ rsp := fun h => by
      rw [hostRegOf_lt h]; exact ⟨hostReg_ne_rax _, X64Proofs.hostReg_ne_rsp _⟩
    have R := Sym.r10 (prof := prof) (v10 := vm.getReg 10) (G0 := G0) (b := b) .start true_stable hot_rax
    have kR : ∀ q, q ≠ rax → (G0.set rax (vm.getReg 10).toBitVec).get q = G0.get q := fun q hq => gprs_get_set_ne _ (Ne.symm hq) _
    by_cases a : s.toNat < 10 <;> by_cases c : i.toNat < 10
    · simp only [a, c, decide_true, Bool.and_true, ↓reduceIte]
      exact fin .start (ne c).2 (reg a) (reg c) fun _ _ => rfl
    · obtain rfl := r10 hi c
      simp only [a, show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, show ¬ s.toNat ≥ 10 by omega, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      exact fin R (by decide) (by rw [kR _ (ne a).1]; exact reg a) (gprs_get_set_self _ _ _) kR
    · obtain rfl := r10 hs a
      simp only [c, show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, show (10 : Sbpf.Reg).toNat ≥ 10 by decide, decide_true, decide_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      exact fin R (ne c).2 (gprs_get_set_self _ _ _) (by rw [kR _ (ne c).1]; exact reg c) kR
    · obtain rfl := r10 hs a; obtain rfl := r10 hi c
      simp only [show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact fin R (by decide) (gprs_get_set_self _ _ _) (gprs_get_set_self _ _ _) kR
  · simp only [h4, ↓reduceDIte]
    obtain ⟨G1, S1, k1⟩ := start_load (prof := prof) b H hi hot_rax
    have S2 := S1.shift hot_rax .shl (a0.toNat % 64).toUInt8
    have e : (a0.toNat % 64).toUInt8.toNat % 64 = a0.toNat := by simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
    rw [e, k1, ite_eq_left rfl] at S2
    have k2 : ∀ q, q ≠ rax → (G1.set rax (evalX64Shift .shl (vm.getReg i).toBitVec a0.toNat)).get q = G0.get q := fun q hq => by
      rw [gprs_get_set_ne _ (Ne.symm hq), k1, ite_eq_right (Ne.symm hq)]
    by_cases a : s.toNat < 10
    · simp only [a, ↓reduceIte]
      refine ⟨_, _, S2.leaSib true_stable (hot_host d) _ (by decide), ?_, fun q hq hn => by
        rw [gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]⟩
      rw [gprs_get_set_self, hostRegOf_lt a, k2 _ (hostReg_ne_rax _), H ⟨s.toNat, a⟩, reg_fin a, gprs_get_set_self, ev, small (by decide)]
      exact congrArg _ (BitVec.shiftLeft_zero _)
    · obtain rfl := r10 hs a
      simp only [show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, ↓reduceIte]
      refine ⟨_, _, (S2.r10 true_stable (hot_host d)).alu (hot_host d) .add (by decide), ?_, fun q hq hn => by
        rw [gprs_get_set_ne _ (Ne.symm hq), gprs_get_set_ne _ (Ne.symm hq), k2 q (fun h => hn h)]⟩
      rw [gprs_get_set_self, gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax d), gprs_get_set_self, ev]; rfl

omit hs in
/-- The divisor of `constUdiv64`. -/
def divisor64 (a0 a1 : UInt32) : UInt64 := if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64 else sext32To64 (Int32.ofUInt32 a1)

omit hs in
theorem divisor64_ne {a0 a1 : UInt32} (h : a1 ≠ 0) : divisor64 a0 a1 ≠ 0 := by
  unfold divisor64
  split
  · intro e; exact h (UInt32.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
  · intro e
    refine h ?_
    have := congrArg UInt64.toUInt32 e
    rwa [sext32_toUInt32] at this

variable (r1 : UInt8)

omit hs in
/-- Whether the division multiplies, and so uses `rdx`. -/
def clob64 (a0 a1 : UInt32) : Bool := match chooseUdiv64Magic (divisor64 a0 a1) with
  | some pl => plan64Clob pl
  | none => true

omit hs in
theorem writes_udiv64 (h : a1 ≠ 0) : Writes (ScrP (clob64 a0 a1)) prof vm (fun b => (emitX64MacroStraightLine b .constUdiv64 ct ca d.val.toUInt8 r1 r2 r3 a0 a1).1) d
    (if (a0 &&& 1) == 1 then vm.getReg d.val.toUInt8 % divisor64 a0 a1 else vm.getReg d.val.toUInt8 / divisor64 a0 a1) := fun b G0 H => by
  obtain ⟨pl, hp⟩ := chooseUdiv64Magic_isSome _ (divisor64_ne (a0 := a0) h)
  have hv := chooseUdiv64Magic_valid _ pl hp
  have S := Sym.seq (prof := prof) (v10 := vm.getReg 10) (G0 := G0) (b := b) .start _ (emits_constDiv64 prof (!((a0 &&& 1) == 1)) b (hostReg d) (divisor64 a0 a1) pl)
    (constDiv64_pre prof _ _ _ _ _) (constDiv64_within prof _ _ _ (std_dst d) (std_rax d) fun _ => ⟨std_rdx d, std_rax_rdx d⟩) (std_hot d)
  refine of_sym (S) ?_ ⟨?_, fun q hq hn => ?_⟩
  · dsimp only [emitX64MacroStraightLine]
    unfold divisor64 at S hp
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hp]
    rfl
  · rw [constDiv64_val prof _ (hostReg_ne_rax d) (hostReg_ne_rdx d) hv G0 (H d)]
    cases (a0 &&& 1) == 1 <;> rfl
  · have hcl : clob64 a0 a1 = plan64Clob pl := by unfold clob64; rw [hp]
    rw [hcl] at hn
    cases hc : plan64Clob pl with
    | true =>
      rw [hc] at hn
      refine RegInsn.run_frame _ (constDiv64_within prof _ _ _ (m := (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit)))
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit (hostReg d).val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit (hostReg d).val) = true) d)
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit rax.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit rax.val) = true) d)
        fun _ => (by decide : ∀ d : Fin 10, ((FrameSpec.regBit rdx.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit rdx.val) = true ∧
          (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true) d) _ q ?_
      exact (by decide : ∀ (d : Fin 10) (q : X64Reg), q ≠ hostReg d → ¬ (q = rax ∨ (q = rdx ∧ true = true)) → (((FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit)) &&& FrameSpec.regBit q.val) == 0) = true) d q hq hn
    | false =>
      refine RegInsn.run_frame _ (constDiv64_within prof _ _ _ (m := FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit (hostReg d).val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))) == FrameSpec.regBit (hostReg d).val) = true) d)
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit rax.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))) == FrameSpec.regBit rax.val) = true) d)
        fun h => by rw [hc] at h; cases h) _ q ?_
      exact (by decide : ∀ (d : Fin 10) (q : X64Reg), q ≠ hostReg d → q ≠ rax → (((FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit)) &&& FrameSpec.regBit q.val) == 0) = true) d q hq fun h => hn (.inl h)

omit hs in
/-- Whether the division multiplies, and so uses `rdx`. -/
def clob32 (a1 : UInt32) : Bool := match chooseUdiv32Magic a1 with
  | some pl => plan32Clob pl
  | none => true

omit hs in
theorem writes_udiv32 (h : a1 ≠ 0) : Writes (ScrP (clob32 a1)) prof vm (fun b => (emitX64MacroStraightLine b .constUdiv32 ct ca d.val.toUInt8 r1 r2 r3 a0 a1).1) d
    (if (a0 &&& 1) == 1 then (vm.getReg d.val.toUInt8).toUInt32 % a1 else (vm.getReg d.val.toUInt8).toUInt32 / a1).toUInt64 := fun b G0 H => by
  obtain ⟨pl, hp⟩ := chooseUdiv32Magic_isSome _ h
  have hv := chooseUdiv32Magic_valid _ pl hp
  have S := Sym.seq (prof := prof) (v10 := vm.getReg 10) (G0 := G0) (b := b) .start _ (emits_constDiv32 prof (!((a0 &&& 1) == 1)) b (hostReg d) a1 pl)
    (constDiv32_pre prof _ _ _ _ _) (constDiv32_within prof _ _ _ (std_dst d) (std_rax d) fun _ => ⟨std_rdx d, std_rax_rdx d⟩) (std_hot d)
  refine of_sym (S) ?_ ⟨?_, fun q hq hn => ?_⟩
  · dsimp only [emitX64MacroStraightLine]
    simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hp]
  · rw [constDiv32_val prof _ (hostReg_ne_rax d) (hostReg_ne_rdx d) hv G0 (H d)]
    cases (a0 &&& 1) == 1 <;> rfl
  · have hcl : clob32 a1 = plan32Clob pl := by unfold clob32; rw [hp]
    rw [hcl] at hn
    cases hc : plan32Clob pl with
    | true =>
      rw [hc] at hn
      refine RegInsn.run_frame _ (constDiv32_within prof _ _ _ (m := (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit)))
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit (hostReg d).val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit (hostReg d).val) = true) d)
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit rax.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit rax.val) = true) d)
        fun _ => (by decide : ∀ d : Fin 10, ((FrameSpec.regBit rdx.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == FrameSpec.regBit rdx.val) = true ∧
          (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit))) == (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true) d) _ q ?_
      exact (by decide : ∀ (d : Fin 10) (q : X64Reg), q ≠ hostReg d → ¬ (q = rax ∨ (q = rdx ∧ true = true)) → (((FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val ||| flagsBit)) &&& FrameSpec.regBit q.val) == 0) = true) d q hq hn
    | false =>
      refine RegInsn.run_frame _ (constDiv32_within prof _ _ _ (m := FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit (hostReg d).val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))) == FrameSpec.regBit (hostReg d).val) = true) d)
        ((by decide : ∀ d : Fin 10, ((FrameSpec.regBit rax.val &&& (FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit))) == FrameSpec.regBit rax.val) = true) d)
        fun h => by rw [hc] at h; cases h) _ q ?_
      exact (by decide : ∀ (d : Fin 10) (q : X64Reg), q ≠ hostReg d → q ≠ rax → (((FrameSpec.regBit (hostReg d).val ||| (FrameSpec.regBit rax.val ||| flagsBit)) &&& FrameSpec.regBit q.val) == 0) = true) d q hq fun h => hn (.inl h)

end

#trjitt_verify_axioms writes_rot64
#trjitt_verify_axioms writes_rot32
#trjitt_verify_axioms writes_lea
#trjitt_verify_axioms writes_zext
#trjitt_verify_axioms writes_sext
#trjitt_verify_axioms writes_ubfx
#trjitt_verify_axioms writes_shiftAdd
#trjitt_verify_axioms writes_udiv64
#trjitt_verify_axioms writes_udiv32

end Trjitt.Backend.X64SymRun
