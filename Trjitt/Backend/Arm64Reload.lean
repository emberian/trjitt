import Trjitt.Backend.Arm64DivHost
import Trjitt.Backend.Arm64StoreHelper

/-!
# Loading the guest from the context, on ARM64

The prologue and the syscall helper end the same way: fill the region tables, load `r0..r10` and the
meter from the context, and derive the pinned frame pointer from `r10`. `reload` runs the loads and the
frame pointer; `refill` puts the table rebuild in front.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64OpSimAlu (WordSpec)
open Trjitt.Backend.Arm64BranchHost (FlagSpec)

/-! ## Threading words described by their value -/

/-- One more word that writes a register. -/
theorem Cur.word {base : BitVec 64} {mk : UInt32} {s t : ArmState} {i : Nat} {op : BitVec 32} {rd : BitVec 5}
    {f : ArmState → BitVec 64} (c : Cur base mk s i t) (spec : WordSpec op rd f)
    (hf : fetch_inst (wordAddr base i) s = some op) :
    ∃ u, Cur base (mk ||| regBit rd.toNat) s (i + 1) u ∧ Arm64Frame defaultZoneMap (regBit rd.toNat) 0 t u ∧
      r (.GPR rd) u = f t := by
  obtain ⟨u, c', g, _, v⟩ := c.step (j := i + 1) (m' := regBit rd.toNat)
    (Arm64StepSpec.of_single (Pre := fun s => r .PC s = wordAddr base i ∧ fetch_inst (wordAddr base i) s = some op)
      (Post := fun s s' => r .PC s' = wordAddr base i + 4#64 ∧ r (.GPR rd) s' = f s)
      fun s he ⟨hp, hf⟩ => spec _ s he hp hf)
    ⟨c.pc, c.fetch hf⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  exact ⟨u, c', g, v⟩

/-- One more word that sets the flags. -/
theorem Cur.flag {base : BitVec 64} {mk : UInt32} {s t : ArmState} {i : Nat} {op : BitVec 32} {cc : BitVec 4}
    {test : ArmState → Bool} (c : Cur base mk s i t) (spec : FlagSpec op cc test)
    (hf : fetch_inst (wordAddr base i) s = some op) :
    ∃ u, Cur base (mk ||| flagsBit) s (i + 1) u ∧ Arm64Frame defaultZoneMap flagsBit 0 t u ∧
      ConditionHolds cc u = test t := by
  obtain ⟨u, c', g, _, v⟩ := c.step (j := i + 1) (m' := flagsBit)
    (Arm64StepSpec.of_single (Pre := fun s => r .PC s = wordAddr base i ∧ fetch_inst (wordAddr base i) s = some op)
      (Post := fun s s' => r .PC s' = wordAddr base i + 4#64 ∧ ConditionHolds cc s' = test s)
      fun s he ⟨hp, hf⟩ => spec _ s he hp hf)
    ⟨c.pc, c.fetch hf⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  exact ⟨u, c', g, v⟩

/-- `SUB Xd, Xd, #imm, LSL #12`. -/
theorem word_subShift {rd : BitVec 5} (hrd : rd ≠ 31#5) (imm : BitVec 12) :
    WordSpec (encodeSubImm64 rd rd imm 1#1) rd (fun s => r (.GPR rd) s - (BitVec.zeroExtend 64 imm <<< 12)) := by
  refine .of_gprOuter hrd fun addr s he hp hf => ?_
  rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeSubImm64 rd rd imm 1#1) ⟨trivial, trivial⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
  exact Arm64IsaLemmas.stepi_encodeSubImm64_sh1 s addr rd rd imm hrd he hp hf

/-! ## The loads -/

def loadGuestWords : List (BitVec 32) :=
  [encodeLdp64Signed (gprOf 0) (gprOf 1) xCtx 0#7, encodeLdp64Signed (gprOf 2) (gprOf 3) xCtx 2#7,
   encodeLdp64Signed (gprOf 4) (gprOf 5) xCtx 4#7, encodeLdp64Signed (gprOf 6) (gprOf 7) xCtx 6#7,
   encodeLdp64Signed (gprOf 8) (gprOf 9) xCtx 8#7, encodeLdp64Signed (gprOf 10) xCu xCtx 10#7]

def loadTopWords (fixed : Bool) : List (BitVec 32) :=
  [encodeLdr64 xTmp1 xCtx 15#12, encodeMovz64 xTmp2 2#16 2#2, encodeSubReg64 xTmp2 (gprOf 10) xTmp2,
   encodeAddReg64 xFrameTop xTmp1 xTmp2] ++ (if fixed then [encodeSubImm64 xFrameTop xFrameTop 1#12 1#1] else [])

/-- The registers of the guest. -/
def guestMask : UInt32 :=
  regBit 1 ||| regBit 2 ||| regBit 3 ||| regBit 4 ||| regBit 5 ||| regBit 6 ||| regBit 7 ||| regBit 8 ||| regBit 9 |||
    regBit 10 ||| regBit 11 ||| regBit 12

/-- **The loads**: words 0 to 11 of the context land in `r0..r10` and the meter. -/
theorem loadGuest (base : BitVec 64) (i : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s loadGuestWords) (v : Nat → BitVec 64)
    (hv : ∀ k, k < 12 → read_mem_bytes 8 (r (.GPR xCtx) s + BitVec.ofNat 64 (8 * k)) s = v k) :
    ∃ t, Cur base guestMask s (i + 6) t ∧ (∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = v k.val) ∧ r (.GPR xCu) t = v 11 := by
  have one : ∀ {mk : UInt32} {t : ArmState} {j : Nat} (a b : BitVec 5) (imm : BitVec 7) (k : Nat), Cur base mk s j t →
      ((mk &&& guestMask) == mk) = true → a ≠ 31#5 → b ≠ 31#5 → a ≠ b → k + 1 < 12 →
      (BitVec.signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 (8 * k) →
      fetch_inst (wordAddr base j) s = some (encodeLdp64Signed a b xCtx imm) →
      ∃ u, Cur base (mk ||| (regBit a.toNat ||| regBit b.toNat)) s (j + 1) u ∧
        Arm64Frame defaultZoneMap (regBit a.toNat ||| regBit b.toNat) 0 t u ∧ r (.GPR a) u = v k ∧ r (.GPR b) u = v (k + 1) := by
    intro mk t j a b imm k c hmk ha hb hab hk he hf
    have xt : r (.GPR xCtx) t = r (.GPR xCtx) s := (c.widen hmk).frame.gpr _ (by decide)
    obtain ⟨u, c', g, _, x, y⟩ := c.step (j := j + 1)
      (stepSpec_ldp64Signed _ (wordAddr base j) a b xCtx imm ha hb hab)
      ⟨c.pc, c.fetch hf, fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have rd : read_mem_bytes 16 (r (.GPR xCtx) t + (BitVec.signExtend 64 imm <<< 3)) t =
        (v (k + 1) ++ v k).cast (by decide) := by
      rw [xt, he, read_congr (s := s) (by decide) (fun _ _ => congrFun c.frame.mem_eq_of_pure _), read16_split, hv k (by omega),
        show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega, hv (k + 1) hk]
    rw [rd] at x y
    exact ⟨u, c', g, x.trans (pair_lo _ _), y.trans (pair_hi _ _)⟩
  obtain ⟨t1, c1, g1, a1, b1⟩ := one (gprOf 0) (gprOf 1) 0#7 0 (Cur.start hpc herr) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 0 (by decide))
  obtain ⟨t2, c2, g2, a2, b2⟩ := one (gprOf 2) (gprOf 3) 2#7 2 c1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 1 (by decide))
  obtain ⟨t3, c3, g3, a3, b3⟩ := one (gprOf 4) (gprOf 5) 4#7 4 c2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 2 (by decide))
  obtain ⟨t4, c4, g4, a4, b4⟩ := one (gprOf 6) (gprOf 7) 6#7 6 c3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 3 (by decide))
  obtain ⟨t5, c5, g5, a5, b5⟩ := one (gprOf 8) (gprOf 9) 8#7 8 c4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 4 (by decide))
  obtain ⟨t6, c6, g6, a6, b6⟩ := one (gprOf 10) xCu 10#7 10 c5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hw 5 (by decide))
  have k5 := g6
  have k4 := g5.trans k5
  have k3 := g4.trans k4
  have k2 := g3.trans k3
  have k1 := g2.trans k2
  refine ⟨t6, c6.widen (by decide), fun k => ?_, b6⟩
  match k with
  | 0 => exact (k1.gpr _ (by decide)).trans a1
  | 1 => exact (k1.gpr _ (by decide)).trans b1
  | 2 => exact (k2.gpr _ (by decide)).trans a2
  | 3 => exact (k2.gpr _ (by decide)).trans b2
  | 4 => exact (k3.gpr _ (by decide)).trans a3
  | 5 => exact (k3.gpr _ (by decide)).trans b3
  | 6 => exact (k4.gpr _ (by decide)).trans a4
  | 7 => exact (k4.gpr _ (by decide)).trans b4
  | 8 => exact (k5.gpr _ (by decide)).trans a5
  | 9 => exact (k5.gpr _ (by decide)).trans b5
  | 10 => exact a6

/-- **The pinned frame pointer** from guest `r10` and the stack region's host pointer. -/
theorem loadTop (base : BitVec 64) (i : Nat) (fixed : Bool) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) (hw : HasWords base i s (loadTopWords fixed)) {p : BitVec 64}
    (hp : read_mem_bytes 8 (r (.GPR xCtx) s + BitVec.ofNat 64 0x78) s = p) :
    ∃ t, Cur base (regBit 13 ||| regBit 14 ||| regBit 20) s (i + (loadTopWords fixed).length) t ∧
      r (.GPR xFrameTop) t = p + (r (.GPR (sbpfGpr 10)) s - 0x200000000#64) - (if fixed then 4096#64 else 0#64) := by
  obtain ⟨w0, w1⟩ := hw.append
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldr64 _ (wordAddr base i) xTmp1 xCtx 15#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by simp)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.zeroExtend 64 15#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x78 by decide, hp] at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movz64 _ (wordAddr base (i + 1)) xTmp2 2#16 2#2 (by decide))
    ⟨c1.pc, c1.fetch (w0 1 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e2 : r (.GPR xTmp2) t2 = 0x200000000#64 := e2.trans (by decide)
  obtain ⟨t3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_subReg64 _ (wordAddr base (i + 2)) xTmp2 (gprOf 10) xTmp2 (by decide) (by decide) (by decide))
    ⟨c2.pc, c2.fetch (w0 2 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e2, c2.frame.gpr (gprOf 10) (by decide)] at e3
  obtain ⟨t4, c4, g4, _, e4⟩ := c3.step (j := i + 4)
    (stepSpec_addReg64 _ (wordAddr base (i + 3)) xFrameTop xTmp1 xTmp2 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (w0 3 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g3.gpr xTmp1 (by decide), g2.gpr xTmp1 (by decide), e1, e3] at e4
  cases fixed
  · exact ⟨t4, c4.widen (by decide), e4.trans (BitVec.sub_zero _).symm⟩
  · obtain ⟨t5, c5, g5, e5⟩ := c4.word (word_subShift (rd := xFrameTop) (by decide) 1#12) (w1 0 (by simp))
    refine ⟨t5, c5.widen (by decide), e5.trans ?_⟩
    rw [e4]
    rfl

/-! ## The rebuild and the loads -/

def refillWords (ver : Version) (fixed : Bool) : List (BitVec 32) :=
  tableFillWords ver ++ (loadGuestWords ++ loadTopWords fixed)

/-- The state after the tables are filled and the guest is loaded, for a run entered at `s`. -/
structure Refilled (ver : Version) (env : HostEnv) (base : BitVec 64) (j F : Nat) (fixed : Bool) (v : Nat → BitVec 64)
    (p : BitVec 64) (s t : ArmState) : Prop where
  run   : ∃ k, StepN arm64HostMachine k s t
  pc    : r .PC t = wordAddr base j
  err   : r .ERR t = .None
  prog  : t.program = s.program
  sp    : r (.GPR 31#5) t = r (.GPR 31#5) s
  /-- Everything but the guest's registers, scratch and the frame pointer. -/
  gpr   : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)),
            r (.GPR rn) t = r (.GPR rn) s
  regs  : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = v k.val
  cu    : r (.GPR xCu) t = v 11
  top   : r (.GPR xFrameTop) t = p + (v 10 - 0x200000000#64) - (if fixed then 4096#64 else 0#64)
  cells : Cells t ((tableItems ver).map (Item.cell (fun o => env.field64 s o) F)).reverse
  mem   : ∀ x : BitVec 64, x.toNat < F ∨ F + 160 ≤ x.toNat → t.mem x = s.mem x

/-- **Fill the tables and load the guest.** -/
theorem refill (ver : Version) (env : HostEnv) (hwf : EnvWf env) (base : BitVec 64) (i F : Nat) (fixed : Bool) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (refillWords ver fixed))
    (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat ≤ F) (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len) (v : Nat → BitVec 64)
    (hv : ∀ k, k < 12 → env.field64 s (8 * k) = v k) :
    ∃ t, Refilled ver env base (i + (refillWords ver fixed).length) F fixed v (env.field64 s 0x78) s t := by
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, w2⟩ := hw.append
  obtain ⟨t1, h1⟩ := rebuild ver base i s F env.ctx.toNat (fun o => env.field64 s o) hpc herr w0 hF (by rw [hx]) (by omega)
    (by omega) (by omega) (fun o _ => by rw [hx]; rfl)
  have x1 : r (.GPR xCtx) t1 = env.ctx := (h1.gpr _ (by decide)).trans hx
  -- the context reads as it did
  have rd1 : ∀ o, o + 8 ≤ 0x118 → env.field64 t1 o = env.field64 s o := fun o ho =>
    read_congr (by decide) (fun k hk => h1.mem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]; omega))
  obtain ⟨t2, c2, regs2, cu2⟩ := loadGuest base (i + (tableFillWords ver).length) t1 h1.pc h1.err
    (fun k hk => fetch_prog h1.prog (w1 k hk)) v (fun k hk => by rw [x1]; exact (rd1 _ (by omega)).trans (hv k hk))
  have m2 : t2.mem = t1.mem := c2.frame.mem_eq_of_pure
  obtain ⟨t3, c3, top3⟩ := loadTop base (i + (tableFillWords ver).length + 6) fixed t2 c2.pc c2.frame.err
    (fun k hk => fetch_prog (c2.frame.prog.trans h1.prog) (w2 k hk)) (p := env.field64 s 0x78) (by
      rw [c2.frame.gpr _ (by decide), x1]
      exact (read_congr (by decide) (fun _ _ => congrFun m2 _)).trans (rd1 0x78 (by decide)))
  have m3 : t3.mem = t1.mem := c3.frame.mem_eq_of_pure.trans m2
  obtain ⟨k1, r1⟩ := h1.run
  obtain ⟨k2, r2⟩ := c2.run
  obtain ⟨k3, r3⟩ := c3.run
  refine ⟨t3, ⟨_, (r1.trans r2).trans r3⟩, c3.pc.trans ?_, c3.frame.err, c3.frame.prog.trans (c2.frame.prog.trans h1.prog),
    c3.frame.sp.trans (c2.frame.sp.trans h1.sp), fun rn hrn => ?_, fun k => ?_, (c3.frame.gpr _ (by decide)).trans cu2, ?_,
    h1.cells.keep m3, fun x hx => (congrFun m3 x).trans (h1.mem x hx)⟩
  · congr 1
    simp only [refillWords, List.length_append]
    have : loadGuestWords.length = 6 := rfl
    omega
  · have key : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)),
        (((regBit 13 ||| regBit 14 ||| regBit 20) &&& regBit rn.toNat) == 0) = true ∧
          ((guestMask &&& regBit rn.toNat) == 0) = true ∧ ((slotMask &&& regBit rn.toNat) == 0) = true := by decide
    obtain ⟨a1, a2, a3⟩ := key rn hrn
    exact (c3.frame.gpr rn a1).trans ((c2.frame.gpr rn a2).trans (h1.gpr rn a3))
  · have key : ∀ k : Fin 11, (((regBit 13 ||| regBit 14 ||| regBit 20) &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    exact (c3.frame.gpr _ (key k)).trans (regs2 k)
  · rw [top3, show r (.GPR (sbpfGpr 10)) t2 = v 10 from regs2 10]

#trjitt_verify_axioms loadGuest
#trjitt_verify_axioms loadTop
#trjitt_verify_axioms refill

end Trjitt.Backend.Arm64SlowMem
