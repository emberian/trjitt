import Trjitt.Backend.Arm64GuestTables
import Trjitt.Backend.Arm64FastEntry

/-!
# The ARM64 slow load

`emitSlowLoadToBuf` puts the guest address in `xTmp1`, saves the link register, calls the load
helper and either branches to the fault stub or loads through the host address. `slowLoad` models
the earlier four-register helper. For the current no-gap image, `Arm64LdxSlot` uses the lazy
helper results `slowLoadLazy_hit` and `slowLoadLazy_miss` in `Arm64LoadLazy`.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.X64StoreFaultGuest (Within)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-- A served access has a non-null host address: 0 means "no region" to the caller. -/
theorem host_ne_zero {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) {p : MemRegion × BitVec 64}
    (hp : p ∈ placed L m) {v : UInt64} {n : Nat} (hn : 1 ≤ n) (hin : Within p.1 v n) :
    p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) ≠ 0#64 := by
  haveI := hm.policy_ok
  -- the first byte lies in a span that the guest owns
  have own : ∃ sp o, L.Owns m sp ∧ p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) = sp.base + BitVec.ofNat 64 o ∧ o < sp.len := by
    obtain ⟨h1, h2⟩ := hin
    simp only [placed, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨_, _, .flat .stack, rfl, by show _ < m.stack.data.size; dsimp only at h2 ⊢; omega⟩
    · exact ⟨_, _, .flat .input, rfl, by show _ < m.input.data.size; dsimp only at h2 ⊢; omega⟩
    · exact ⟨_, _, .flat .heap, rfl, by show _ < m.heap.data.size; dsimp only at h2 ⊢; omega⟩
    · exact ⟨_, _, .flat .rodata, rfl, by show _ < m.rodata.data.size; dsimp only at h2 ⊢; omega⟩
    · have hz := piece_size hm hk
      dsimp only at h1 h2
      have h1 : (L.ext k).vmAddr.toNat ≤ v.toNat := h1
      have h2 : v.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat := by rw [← hz]; exact h2
      obtain ⟨a, b, c⟩ := (X64HostOracle.ReadableTable.owned hm.ext_ok) hk h1 h2
      exact ⟨_, _, a, b, by omega⟩
  obtain ⟨sp, o, ho, he, hl⟩ := own
  have hc := hm.owned_canon sp ho
  have h0 := hm.owned_nonnull sp ho (by omega)
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  rw [he]
  intro hz
  have hz := congrArg BitVec.toNat hz
  rw [add_toNat (by omega)] at hz
  apply h0
  apply BitVec.eq_of_toNat_eq
  show sp.base.toNat = 0
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hz
  omega

/-- Bytes at and above this offset below the stack pointer belong to the slow path: one pushed
    pair and the helper's two. -/
def Below48 (sp a : BitVec 64) : Prop := sp.toNat - 48 ≤ a.toNat ∧ a.toNat < sp.toNat

/-- The state after the slow path, whichever way it leaves: only scratch registers and `dst`, 48 bytes
    below the stack pointer and the remembered ext-region index changed. -/
structure Kept (s t : ArmState) (dst : Option (BitVec 5)) : Prop where
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → some rn ≠ dst → r (.GPR rn) t = r (.GPR rn) s
  mem     : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → ¬ Hint (r (.GPR xCtx) s) a → t.mem a = s.mem a

/-- A load of width `w` through a register, without an offset. -/
theorem stepSpec_loadWidth0 (zones : ZoneMap) (addr : BitVec 64) (w : MemWidth) (rt rn : BitVec 5)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLoadWidth w rt rn 0#12))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rt) s' = BitVec.setWidth 64 (read_mem_bytes w.bytes.toNat (r (.GPR rn) s) s)) :=
  ⟨fun s herr hpre => by
    obtain ⟨hf, hpc, hv⟩ := (stepSpec_loadWidth zones addr w rt rn 0#12 h_rt h_rn).sound s herr hpre
    refine ⟨hf, hpc, hv.trans ?_⟩
    cases w <;> simp⟩

/-- The invariant survives any write confined to the slow path's stack bytes and the remembered index. -/
theorem mapped_below48 {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) (hwf : EnvWf env) {sp : BitVec 64}
    (room : env.stack.base.toNat + 48 ≤ sp.toNat ∧ sp.toNat ≤ env.stack.base.toNat + env.stack.len)
    {t : ArmState} (hmem : ∀ a, ¬ Below48 sp a → ¬ Hint env.ctx a → t.mem a = s.mem a) : GuestMapped ver env L m t P := by
  refine hm.frame (fun sp' hsp' a h1 h2 => hmem a ?_ ?_) (fun j hj => hmem _ ?_ ?_)
  · have hdj := (hm.owned_sep sp' hsp').2
    unfold HostSpan.disjoint at hdj
    unfold Below48
    omega
  · have hdj := (hm.owned_sep sp' hsp').1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hdj
    dsimp only at hdj
    unfold Hint
    omega
  · have hdj := hwf.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hdj
    dsimp only at hdj
    unfold Below48
    rw [hwf.ctx_add (by omega)]
    omega
  · unfold Hint
    rw [hwf.ctx_add (by omega)]
    omega

/-- **The slow load with the four-register `loadHelperWords` body.** Word `i` moves the width into `xTmp2`; the helper is at word
    `H` and the fault stub at word `F`. If the guest load succeeds the host is at word `i + 6` with
    the loaded value in `dst`. If it faults the host is at the stub with the guest address in
    `xTmp3`. -/
theorem slowLoad (base : BitVec 64) (i H F : Nat) (w : MemWidth) (dst : BitVec 5) (hd : dst ≠ 31#5)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (w0 : fetch_inst (wordAddr base i) s =
      some (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2))
    (w1 : fetch_inst (wordAddr base (i + 1)) s =
      some (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))))
    (w2 : fetch_inst (wordAddr base (i + 2)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeBl 0#26)) fixupBl26 (4 * (i + 2)) (4 * H)).toBitVec)
    (w3 : fetch_inst (wordAddr base (i + 3)) s = some (encodeLdp64Post 30#5 xTmp3 31#5 2#7))
    (w4 : fetch_inst (wordAddr base (i + 4)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeCbz64 xTmp1 0#19)) fixupCbz64 (4 * (i + 4)) (4 * F)).toBitVec)
    (w5 : fetch_inst (wordAddr base (i + 5)) s = some (encodeLoadWidth w dst xTmp1 0#12))
    (hH : -(2 ^ 25 : Int) ≤ (H : Int) - (i + 2 : Nat) ∧ (H : Int) - (i + 2 : Nat) < 2 ^ 25)
    (hF : -(2 ^ 18 : Int) ≤ (F : Int) - (i + 4 : Nat) ∧ (F : Int) - (i + 4 : Nat) < 2 ^ 18)
    (hw : HelperAt false base H s (loadHelperWords ver))
    (hm : GuestMapped ver env L m s X64HostOracle.TableOk) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 48 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (hv : r (.GPR xTmp1) s = v.toBitVec) :
    match m.load w v with
    | some x => ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (i + 6) ∧
        Kept s t (some dst) ∧ r (.GPR dst) t = x.toBitVec
    | none => ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base F ∧
        Kept s t none ∧ r (.GPR xTmp3) t = v.toBitVec := by
  have fetch_of : ∀ {t : ArmState}, t.program = s.program → ∀ {j : Nat} {op : BitVec 32},
      fetch_inst (wordAddr base j) s = some op → fetch_inst (wordAddr base j) t = some op := by
    intro t hp j op hf
    unfold fetch_inst at hf ⊢
    rw [hp]; exact hf
  have hlt := (r (.GPR 31#5) s).isLt
  -- width, push, call
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xTmp2 _ 0#2 (by decide)) ⟨hpc, w0⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have n1 : r (.GPR xTmp2) t1 = BitVec.ofNat 64 w.bytes.toNat := e1.trans (by cases w <;> decide)
  have sp1 : r (.GPR 31#5) t1 = r (.GPR 31#5) s := g1.sp
  obtain ⟨t2, r2, p2, er2, g2, sp2, o2, m2⟩ := push base (i + 1) 30#5 xTmp1 (by decide) (by decide) t1
    c1.pc c1.frame.err (CheckSPAlignment_of_r_sp_eq sp1 hsp) (c1.fetch w1)
  have pr2 : t2.program = s.program := g2.trans c1.frame.prog
  rw [sp1, g1.gpr 30#5 (by decide), g1.gpr xTmp1 (by decide), hv] at m2
  rw [sp1] at sp2
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have mem2 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t2.mem a = s.mem a := fun a ha =>
    (congrFun m2 a).trans ((mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)).trans
      (congrFun c1.frame.mem_eq_of_pure a))
  obtain ⟨f3, p3, lr3⟩ := (stepSpec_bl_patched defaultZoneMap base _ (i + 2) H hH.1 hH.2).sound t2 er2
    ⟨p2, fetch_of pr2 w2⟩
  generalize ht3 : runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 lr3
  have r3 : StepN arm64HostMachine 1 t2 t3 := ht3 ▸ stepN_arm64HostMachine_of_runSteps 1 t2
  have pr3 : t3.program = s.program := f3.prog.trans pr2
  have m3 : t3.mem = t2.mem := f3.mem_eq_of_pure
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s - 16#64 := f3.sp.trans sp2
  have k3 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t3 = r (.GPR rn) t1 := fun rn h1 h2 =>
    (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm h2))).trans (o2 rn h1)
  -- the helper sees the same guest memory
  have hm3 : GuestMapped ver env L m t3 X64HostOracle.TableOk := by
    refine hm.frame (fun sp hsp' a h1 h2 => (congrFun m3 a).trans (mem2 a ?_))
      (fun j hj => (congrFun m3 _).trans (mem2 _ ?_))
    · have hdj := (hm.owned_sep sp hsp').2
      unfold HostSpan.disjoint at hdj
      omega
    · have hdj := hwf.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hdj
      dsimp only at hdj
      rw [hwf.ctx_add (by omega)]
      omega
  have x3 : r (.GPR xCtx) t3 = env.ctx :=
    (k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hx)
  have v3 : r (.GPR xTmp1) t3 = v.toBitVec :=
    (k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hv)
  have a3 : CheckSPAlignment t3 := aligned_sub s hsp t3 (-1) (sp3.trans (by
    rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide,
      ← BitVec.sub_eq_add_neg]))
  obtain ⟨kh, t4, r4, ret, ans⟩ := loadHelperAt ver base H t3 p3 f3.err a3 (by rw [sp3, n16]; omega)
    (hw.of_program pr3) hm3 hwf x3 v w v3 ((k3 xTmp2 (by decide) (by decide)).trans n1)
  have pr4 : t4.program = s.program := ret.program.trans pr3
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s - 16#64 :=
    (ret.gpr _ (by decide) (by decide) (by decide)).trans sp3
  have saved : read_mem_bytes 16 (r (.GPR 31#5) t4) t4 =
      (v.toBitVec ++ r (.GPR 30#5) s).cast (by decide) := by
    rw [sp4, read_congr (s := t2) (by decide) (fun k hk => (ret.mem _ (by
      unfold Below; rw [sp3, add_toNat (by rw [n16]; omega), n16]; omega) (by
      have hdj := hwf.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hdj
      dsimp only at hdj
      unfold Hint; rw [x3, add_toNat (by rw [n16]; omega), n16]; omega)).trans (congrFun m3 _)),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)
  obtain ⟨t5, r5, p5, er5, g5, sp5, a5, b5, o5, m5⟩ := pop base (i + 3) 30#5 xTmp3 (by decide) (by decide)
    (by decide) t4 (ret.pc.trans lr3) ret.err (aligned_sub s hsp t4 (-1) (sp4.trans (by
      rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide,
        ← BitVec.sub_eq_add_neg]))) (fetch_of pr4 w3) saved
  have pr5 : t5.program = s.program := g5.trans pr4
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by
    rw [sp5, sp4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have ans5 := (o5 xTmp1 (by decide) (by decide) (by decide)).trans ans
  have kept5 : Kept s t5 none := by
    refine ⟨er5, pr5, fun rn h1 h2 h3 _ => ?_, fun a ha hh => ?_⟩
    · by_cases q0 : rn = 31#5
      · subst q0; exact sp5'
      by_cases q1 : rn = 30#5
      · subst q1; exact a5
      exact (o5 rn q0 q1 h3).trans ((ret.gpr rn h1 h2 h3).trans ((k3 rn q0 q1).trans
        (g1.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm h2)))))
    · unfold Below48 at ha
      refine (congrFun m5 a).trans ((ret.mem a ?_ (by rw [x3, ← hx]; exact hh)).trans ((congrFun m3 a).trans (mem2 a (by omega))))
      unfold Below; rw [sp3, n16]; omega
  obtain ⟨k1, run1⟩ := c1.run
  have run5 := ((((run1.trans (.succ r2 (.zero _))).trans r3).trans r4).trans (.succ r5 (.zero _)))
  -- the branch on the answer
  obtain ⟨f6, p6⟩ := (stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + 4) F hF.1 hF.2).sound
    t5 er5 ⟨p5, fetch_of pr5 w4⟩
  generalize ht6 : runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6
  have r6 : StepN arm64HostMachine 1 t5 t6 := ht6 ▸ stepN_arm64HostMachine_of_runSteps 1 t5
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  have kept6 : Kept s t6 none := ⟨f6.err, f6.prog.trans pr5,
    fun rn h1 h2 h3 h4 => (all6 rn).trans (kept5.gpr rn h1 h2 h3 h4),
    fun a ha hh => (congrFun f6.mem_eq_of_pure a).trans (kept5.mem a ha hh)⟩
  have served := load_served hm w v
  revert served ans5
  cases (if 2 ^ 64 ≤ v.toBitVec.toNat + (BitVec.ofNat 64 w.bytes.toNat - 1#64).toNat then none
      else serve ((placed L m).map entryOf) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)) with
  | none =>
    intro ans5 served
    simp only at served
    rw [served]
    refine ⟨_, t6, run5.trans r6, ?_, kept6, (all6 _).trans b5⟩
    have a0 : r (.GPR xTmp1) t5 = 0#64 := ans5
    rw [p6, ite_eq_left a0]
  | some e =>
    intro ans5 served
    obtain ⟨p, hp, _, hin, hl, hhost⟩ := served
    rw [hl]
    have hne : r (.GPR xTmp1) t5 ≠ 0#64 := by
      rw [ans5]
      show e.host + (v.toBitVec - e.vm) ≠ 0#64
      rw [hhost]
      exact host_ne_zero hm hp (memWidth_bytes_pos w).1 hin
    rw [ite_eq_right hne] at p6
    obtain ⟨f7, p7, d7⟩ := (stepSpec_loadWidth0 defaultZoneMap (wordAddr base (i + 5)) w dst xTmp1 hd
      (by decide)).sound t6 f6.err ⟨p6, fetch_of (f6.prog.trans pr5) w5⟩
    generalize ht7 : runSteps stepi_arm64_ext 1 t6 = t7 at f7 p7 d7
    have r7 : StepN arm64HostMachine 1 t6 t7 := ht7 ▸ stepN_arm64HostMachine_of_runSteps 1 t6
    refine ⟨_, t7, (run5.trans r6).trans r7, p7.trans (wordAddr_succ _ _),
      ⟨f7.err, f7.prog.trans kept6.program, fun rn h1 h2 h3 h4 =>
        (f7.gpr rn (regBit_disj_of_ne (a := dst) (b := rn) (fun he => h4 (by rw [he])))).trans
          (kept6.gpr rn h1 h2 h3 (by simp)),
        fun a ha hh => (congrFun f7.mem_eq_of_pure a).trans (kept6.mem a ha hh)⟩, ?_⟩
    have hm6 := mapped_below48 hm hwf room (hx ▸ kept6.mem)
    have a6 : r (.GPR xTmp1) t6 = p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) :=
      (all6 _).trans (ans5.trans hhost)
    rw [d7, a6]
    refine lnsym_read_mem_bytes_eq_readRegionBytes t6 p.2 p.1 w _ (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placed_synced hm6 p hp _ (by have := hin.2; omega)

#trjitt_verify_axioms host_ne_zero
#trjitt_verify_axioms slowLoad

end Trjitt.Backend.Arm64SlowMem
