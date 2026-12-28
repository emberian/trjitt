import Trjitt.Backend.Arm64SpillKit

/-!
# The register save around the store callback

Before the ARM64 store helper calls the host it writes the fault fields and the meter to the
context and spills the link register, the context pointer and the guest registers. `save` runs these
sixteen words and records every stored value as a memory cell.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (add_toNat read_congr)

/-! ## Memory cells -/

/-- An `n`-byte store is read back by an `n`-byte load. -/
theorem read_write_same {n : Nat} (a : BitVec 64) (v : BitVec (n * 8)) (s : ArmState)
    (ha : a.toNat + n ≤ 2 ^ 64) : read_mem_bytes n a (write_mem_bytes n a v s) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hadd : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := add_toNat (by omega)
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega),
    Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes ha]
  have hnlt : ¬ a + BitVec.ofNat 64 (j / 8) < a := by rw [BitVec.lt_def, hadd]; omega
  have hnge : ¬ (a + BitVec.ofNat 64 (j / 8)).toNat ≥ a.toNat + n := by rw [hadd]; omega
  have hsub : (a + BitVec.ofNat 64 (j / 8) - a).toNat = j / 8 := by
    rw [BitVec.toNat_sub, hadd]; omega
  rw [ite_eq_right hnlt, ite_eq_right hnge, hsub, BitVec.getLsbD_extractLsByte]
  have h1 : j % 8 ≤ 7 := by omega
  have h2 : j / 8 * 8 + j % 8 = j := by omega
  simp [hj, h1, h2]

theorem mem_write_other {n : Nat} (a x : BitVec 64) (v : BitVec (n * 8)) (s : ArmState)
    (ha : a.toNat + n ≤ 2 ^ 64) (hx : x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) :
    (write_mem_bytes n a v s).mem x = s.mem x := by
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  dsimp only
  rcases hx with h | h
  · exact Memory.write_bytes_eq_of_le (by omega) ha
  · exact Memory.write_bytes_eq_of_ge (by omega) ha

/-- `n` bytes at `a` hold `v`; `lo` is the address as a number. -/
structure Cell where
  a  : BitVec 64
  lo : Nat
  n  : Nat
  v  : BitVec (n * 8)

/-- Every cell of `l` holds, at its stated address. -/
def Cells (s : ArmState) (l : List Cell) : Prop :=
  ∀ c ∈ l, c.a.toNat = c.lo ∧ (c.lo + c.n ≤ 2 ^ 64 ∧ c.n ≤ 16) ∧ read_mem_bytes c.n c.a s = c.v

theorem Cells.nil (s : ArmState) : Cells s [] := fun _ h => by cases h

/-- A store adds its cell and keeps every disjoint one. -/
theorem Cells.store {s t : ArmState} {l : List Cell} {a : BitVec 64}
    {n : Nat} {v : BitVec (n * 8)} (h : Cells s l) (hm : t.mem = (write_mem_bytes n a v s).mem) (lo : Nat)
    (ha : a.toNat = lo) (hfit : lo + n ≤ 2 ^ 64 ∧ n ≤ 16)
    (hd : ∀ c ∈ l, c.lo + c.n ≤ lo ∨ lo + n ≤ c.lo) : Cells t (⟨a, lo, n, v⟩ :: l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨ha, hfit, ?_⟩
    dsimp only
    exact (read_congr (by omega) (fun k _ => congrFun hm _)).trans (read_write_same a v s (by omega))
  · obtain ⟨h1, h2, h3⟩ := h c hc
    refine ⟨h1, h2, (Eq.trans ?_ h3)⟩
    refine read_congr (by omega) (fun k hk => (congrFun hm _).trans (mem_write_other a _ v s (by omega) ?_))
    have := hd c hc
    rw [add_toNat (by omega), h1]
    omega

theorem Cells.keep {s t : ArmState} {l : List Cell} (h : Cells s l) (hm : t.mem = s.mem) : Cells t l :=
  fun c hc => ⟨(h c hc).1, (h c hc).2.1, (read_congr (by have := (h c hc).2.1.2; omega)
    (fun _ _ => congrFun hm _)).trans (h c hc).2.2⟩

/-! ## The save -/

/-- Words 87 to 102 of the store helper: count the attempt, publish the fault, spill. -/
def saveWords : List (BitVec 32) :=
  [encodeAddImm64 21#5 21#5 1#12, encodeMovReg64 xCallDepth xWin0, encodeMovReg64 xFrameTop xWin1,
   encodeStr64 xCu xCtx 11#12, encodeStr64 xCallDepth xCtx 31#12, encodeStr32 xFrameTop xCtx 64#12,
   encodeMovz64 xTmp1 (BitVec.ofNat 16 faultKindStoreAv.toNat) 0#2, encodeStr32 xTmp1 xCtx 65#12,
   encodeStr32 31#5 xCtx 24#12, encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-14)),
   encodeStp64Signed (gprOf 0) (gprOf 1) 31#5 2#7, encodeStp64Signed (gprOf 2) (gprOf 3) 31#5 4#7,
   encodeStp64Signed (gprOf 4) (gprOf 5) 31#5 6#7, encodeStp64Signed (gprOf 6) (gprOf 7) 31#5 8#7,
   encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 10#7, encodeStr64 (gprOf 10) 31#5 12#12]

/-- Two registers as one 16-byte value, the first in the low half. -/
def pairOf (s : ArmState) (a b : BitVec 5) : BitVec (16 * 8) :=
  (r (.GPR b) s ++ r (.GPR a) s).cast (by decide)

/-- What `save` leaves in memory, for a call entered with context `C` and stack pointer `S`. -/
def savedCells (s : ArmState) (C S : Nat) : List Cell :=
  [⟨BitVec.ofNat 64 (S - 16), S - 16, 8, r (.GPR (gprOf 10)) s⟩,
   ⟨BitVec.ofNat 64 (S - 32), S - 32, 16, pairOf s (gprOf 8) (gprOf 9)⟩,
   ⟨BitVec.ofNat 64 (S - 48), S - 48, 16, pairOf s (gprOf 6) (gprOf 7)⟩,
   ⟨BitVec.ofNat 64 (S - 64), S - 64, 16, pairOf s (gprOf 4) (gprOf 5)⟩,
   ⟨BitVec.ofNat 64 (S - 80), S - 80, 16, pairOf s (gprOf 2) (gprOf 3)⟩,
   ⟨BitVec.ofNat 64 (S - 96), S - 96, 16, pairOf s (gprOf 0) (gprOf 1)⟩,
   ⟨BitVec.ofNat 64 (S - 112), S - 112, 16, pairOf s xCtx 30#5⟩,
   ⟨BitVec.ofNat 64 (C + 0x60), C + 0x60, 4, 0#32⟩,
   ⟨BitVec.ofNat 64 (C + 0x104), C + 0x104, 4, 2#32⟩,
   ⟨BitVec.ofNat 64 (C + 0x100), C + 0x100, 4, BitVec.setWidth 32 (r (.GPR xWin1) s)⟩,
   ⟨BitVec.ofNat 64 (C + 0xF8), C + 0xF8, 8, r (.GPR xWin0) s⟩,
   ⟨BitVec.ofNat 64 (C + 0x58), C + 0x58, 8, r (.GPR xCu) s⟩]

/-- The bytes `save` may write. -/
def SaveArea (C S a : Nat) : Prop :=
  (C + 0x58 ≤ a ∧ a < C + 0x64) ∨ (C + 0xF8 ≤ a ∧ a < C + 0x108) ∨ (S - 112 ≤ a ∧ a < S)

/-- One store of the sequence, as a transformer of everything `save` tracks. -/
theorem Track.store {s u t : ArmState} {l : List Cell} {a : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    {P : Nat → Prop} (h : Cells u l) (hk : ∀ x : BitVec 64, ¬ P x.toNat → u.mem x = s.mem x)
    (hm : t.mem = (write_mem_bytes n a v u).mem) (lo : Nat) (ha : a = BitVec.ofNat 64 lo)
    (hfit : lo + n ≤ 2 ^ 64 ∧ 1 ≤ n ∧ n ≤ 16) (hd : ∀ c ∈ l, c.lo + c.n ≤ lo ∨ lo + n ≤ c.lo)
    (hp : ∀ x, lo ≤ x → x < lo + n → P x) :
    Cells t (⟨BitVec.ofNat 64 lo, lo, n, v⟩ :: l) ∧ ∀ x : BitVec 64, ¬ P x.toNat → t.mem x = s.mem x := by
  have hlo : a.toNat = lo := by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  subst ha
  refine ⟨h.store hm lo hlo ⟨hfit.1, hfit.2.2⟩ hd, fun x hx => ?_⟩
  refine (congrFun hm x).trans ((mem_write_other _ x v u (by omega) ?_).trans (hk x hx))
  by_cases hc : lo ≤ x.toNat ∧ x.toNat < lo + n
  · exact absurd (hp _ hc.1 hc.2) hx
  · omega

/-- Cells after the first ten words. -/
def headCells (s : ArmState) (C S : Nat) : List Cell := (savedCells s C S).drop 6

/-- Between the halves of `save`: everything but the register spills is done. -/
structure Mid (base : BitVec 64) (i j : Nat) (s : ArmState) (C S : Nat) (l : List Cell) (t : ArmState) : Prop where
  pc    : r .PC t = wordAddr base (i + j)
  err   : r .ERR t = .None
  prog  : t.program = s.program
  cells : Cells t l
  mem   : ∀ x : BitVec 64, ¬ SaveArea C S x.toNat → t.mem x = s.mem x
  sp    : r (.GPR 31#5) t = BitVec.ofNat 64 (S - 112)
  align : CheckSPAlignment t
  addr  : r (.GPR xCallDepth) t = r (.GPR xWin0) s
  width : r (.GPR xFrameTop) t = r (.GPR xWin1) s
  count : r (.GPR 21#5) t = r (.GPR 21#5) s + 1#64
  gpr   : ∀ rn, rn ≠ 31#5 → rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ 21#5 → rn ≠ xTmp1 →
            r (.GPR rn) t = r (.GPR rn) s

theorem fetch_prog {base : BitVec 64} {s t : ArmState} (hp : t.program = s.program) {j : Nat} {op : BitVec 32}
    (hf : fetch_inst (wordAddr base j) s = some op) : fetch_inst (wordAddr base j) t = some op := by
  unfold fetch_inst at hf ⊢
  rw [hp]; exact hf

/-- Words 0 to 9: count the attempt, publish the fault, open the frame. -/
theorem saveHead (base : BitVec 64) (i : Nat) (s : ArmState) (C S : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s saveWords)
    (hsp : CheckSPAlignment s) (hC : (r (.GPR xCtx) s).toNat = C) (hS : (r (.GPR 31#5) s).toNat = S)
    (hroom : 112 ≤ S) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ S - 112 ∨ S ≤ C) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Mid base i 10 s C S (headCells s C S) t := by
  have hSlt := (r (.GPR 31#5) s).isLt
  have hCb : r (.GPR xCtx) s = BitVec.ofNat 64 C := by rw [← hC, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hSb : r (.GPR 31#5) s = BitVec.ofNat 64 S := by rw [← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- count and move
  obtain ⟨s1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_addImm64 _ (wordAddr base i) 21#5 21#5 1#12 (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movReg64 _ (wordAddr base (i + 1)) xCallDepth xWin0 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_movReg64 _ (wordAddr base (i + 2)) xFrameTop xWin1 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have v3 : r (.GPR xCallDepth) s3 = r (.GPR xWin0) s :=
    (g3.gpr _ (by decide)).trans (e2.trans (g1.gpr _ (by decide)))
  have n3 : r (.GPR xFrameTop) s3 = r (.GPR xWin1) s :=
    e3.trans ((g2.gpr _ (by decide)).trans (g1.gpr _ (by decide)))
  have k3 : r (.GPR 21#5) s3 = r (.GPR 21#5) s + 1#64 :=
    (g3.gpr _ (by decide)).trans ((g2.gpr _ (by decide)).trans e1)
  have x3 : r (.GPR xCtx) s3 = BitVec.ofNat 64 C := (c3.frame.gpr _ (by decide)).trans hCb
  have m3 : ∀ x : BitVec 64, ¬ SaveArea C S x.toNat → s3.mem x = s.mem x :=
    fun x _ => congrFun c3.frame.mem_eq_of_pure x
  -- context fields
  obtain ⟨s4, w4⟩ := str64 11#12 (by decide) (by decide) c3.pc c3.frame.err (c3.fetch (hw 3 (by decide)))
  have p4 := w4.program.trans c3.frame.prog
  obtain ⟨l4, m4⟩ := Track.store (Cells.nil s3) m3 w4.mem (C + 0x58)
    (by rw [x3, show (BitVec.zeroExtend 64 11#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x58 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨s5, w5⟩ := str64 31#12 (by decide) (by decide) w4.pc w4.err (fetch_prog p4 (hw 4 (by decide)))
  have p5 := w5.program.trans p4
  obtain ⟨l5, m5⟩ := Track.store l4 m4 w5.mem (C + 0xF8)
    (by rw [w4.gpr, x3, show (BitVec.zeroExtend 64 31#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0xF8 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s6, w6⟩ := str32 64#12 (by decide) (by decide) w5.pc w5.err (fetch_prog p5 (hw 5 (by decide)))
  have p6 := w6.program.trans p5
  obtain ⟨l6, m6⟩ := Track.store l5 m5 w6.mem (C + 0x100)
    (by rw [w5.gpr, w4.gpr, x3, show (BitVec.zeroExtend 64 64#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x100 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s7, c7, g7, _, e7⟩ := (Cur.start w6.pc w6.err).step (j := i + 7)
    (stepSpec_movz64 _ (wordAddr base (i + 6)) xTmp1 _ 0#2 (by decide))
    ⟨w6.pc, fetch_prog p6 (hw 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have p7 := g7.prog.trans p6
  have mm7 : s7.mem = s6.mem := g7.mem_eq_of_pure
  have t7 : r (.GPR xTmp1) s7 = 2#64 := e7.trans (by decide)
  have r7 : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) s7 = r (.GPR rn) s3 := fun rn hn =>
    (g7.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm hn))).trans
      ((w6.gpr rn).trans ((w5.gpr rn).trans (w4.gpr rn)))
  obtain ⟨s8, w8⟩ := str32 65#12 (by decide) (by decide) c7.pc g7.err (fetch_prog p7 (hw 7 (by decide)))
  have p8 := w8.program.trans p7
  obtain ⟨l8, m8⟩ := Track.store (l6.keep mm7) (fun x hx => (congrFun mm7 x).trans (m6 x hx)) w8.mem (C + 0x104)
    (by rw [r7 _ (by decide), x3, show (BitVec.zeroExtend 64 65#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x104 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s9, w9⟩ := str32zr 24#12 (by decide) w8.pc w8.err (fetch_prog p8 (hw 8 (by decide)))
  have p9 := w9.program.trans p8
  obtain ⟨l9, m9⟩ := Track.store l8 m8 w9.mem (C + 0x60)
    (by rw [w8.gpr, r7 _ (by decide), x3, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  have r9 : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) s9 = r (.GPR rn) s3 := fun rn hn =>
    (w9.gpr rn).trans ((w8.gpr rn).trans (r7 rn hn))
  -- the registers the spills read are still the caller's
  have old : ∀ rn, rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ 21#5 → r (.GPR rn) s3 = r (.GPR rn) s :=
    fun rn h1 h2 h3 => (g3.gpr rn (regBit_disj_of_ne (a := xFrameTop) (b := rn) (Ne.symm h2))).trans
      ((g2.gpr rn (regBit_disj_of_ne (a := xCallDepth) (b := rn) (Ne.symm h1))).trans
        (g1.gpr rn (regBit_disj_of_ne (a := 21#5) (b := rn) (Ne.symm h3))))
  have sp9 : r (.GPR 31#5) s9 = r (.GPR 31#5) s := (r9 _ (by decide)).trans (old _ (by decide) (by decide) (by decide))
  -- spills
  have eS : r (.GPR 31#5) s9 + (BitVec.signExtend 64 (BitVec.ofInt 7 (-14)) <<< 3) = BitVec.ofNat 64 (S - 112) := by
    rw [sp9, hSb, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-14)) <<< 3 : BitVec 64) = -112#64 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨s10, st10, pc10, er10, pg10, sp10, g10, mm10⟩ := stpPre (a := xCtx) (b := 30#5) (BitVec.ofInt 7 (-14))
    (by decide) (by decide) (CheckSPAlignment_of_r_sp_eq sp9 hsp) w9.pc w9.err (fetch_prog p9 (hw 9 (by decide))) eS
  have p10 := pg10.trans p9
  have r10 : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → r (.GPR rn) s10 = r (.GPR rn) s3 := fun rn h1 h2 => (g10 rn h1).trans (r9 rn h2)
  have orig : ∀ rn, rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ 21#5 → rn ≠ xTmp1 → r (.GPR rn) s9 = r (.GPR rn) s :=
    fun rn h1 h2 h3 h4 => (r9 rn h4).trans (old rn h1 h2 h3)
  rw [orig 30#5 (by decide) (by decide) (by decide) (by decide),
    orig xCtx (by decide) (by decide) (by decide) (by decide)] at mm10
  obtain ⟨l10, m10⟩ := Track.store l9 m9 mm10 (S - 112) rfl
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inr (by omega)))
  have al10 : CheckSPAlignment s10 := aligned_sub s hsp s10 (-7) (by
    rw [sp10, ← eS, sp9]; congr 1)
  have cv : r (.GPR xCallDepth) s4 = r (.GPR xWin0) s := (w4.gpr _).trans v3
  have cn : r (.GPR xFrameTop) s5 = r (.GPR xWin1) s := (w5.gpr _).trans ((w4.gpr _).trans n3)
  have ccu : r (.GPR xCu) s3 = r (.GPR xCu) s := old _ (by decide) (by decide) (by decide)
  have ck : BitVec.setWidth 32 (r (.GPR xTmp1) s7) = 2#32 := by rw [t7]; rfl
  rw [cv, cn, ccu, ck] at l10
  obtain ⟨ka, ra⟩ := c3.run
  obtain ⟨kb, rb⟩ := c7.run
  exact ⟨_, s10, ((ra.trans (.succ w4.step (.succ w5.step (.succ w6.step (.zero _))))).trans rb).trans
      (.succ w8.step (.succ w9.step (.succ st10 (.zero _)))),
    ⟨pc10, er10, p10, l10, m10, sp10, al10, (r10 _ (by decide) (by decide)).trans v3,
      (r10 _ (by decide) (by decide)).trans n3, (r10 _ (by decide) (by decide)).trans k3,
      fun rn h0 h1 h2 h3 h4 => (r10 rn h0 h4).trans (old rn h1 h2 h3)⟩⟩

/-- One spilled pair at byte `d` of the frame. -/
theorem Mid.spill {base : BitVec 64} {i j C S : Nat} {s u : ArmState} {l : List Cell} (h : Mid base i j s C S l u)
    (a b : BitVec 5) (imm : BitVec 7) (d : Nat) (hS : S < 2 ^ 64) (hroom : 112 ≤ S)
    (ha : a ∉ ([31#5, xCallDepth, xFrameTop, 21#5, xTmp1] : List (BitVec 5)))
    (hb : b ∉ ([31#5, xCallDepth, xFrameTop, 21#5, xTmp1] : List (BitVec 5)))
    (hf : fetch_inst (wordAddr base (i + j)) s = some (encodeStp64Signed a b 31#5 imm))
    (hd : (BitVec.signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 d) (hd2 : d + 16 ≤ 112)
    (hdis : ∀ c ∈ l, c.lo + c.n ≤ S - 112 + d ∨ S - 112 + d + 16 ≤ c.lo) :
    ∃ t, arm64HostMachine.step u t ∧
      Mid base i (j + 1) s C S (⟨BitVec.ofNat 64 (S - 112 + d), S - 112 + d, 16, pairOf s a b⟩ :: l) t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at ha hb
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  obtain ⟨t, wt⟩ := stpsp imm a0 b0 h.align h.pc h.err (fetch_prog h.prog hf)
  have hv : (r (.GPR b) u ++ r (.GPR a) u).cast (by decide : 64 + 64 = 16 * 8) = pairOf s a b := by
    rw [h.gpr a a0 a1 a2 a3 a4, h.gpr b b0 b1 b2 b3 b4]; rfl
  have hwm := wt.mem
  rw [hv] at hwm
  obtain ⟨l', m'⟩ := Track.store h.cells h.mem hwm (S - 112 + d) (by rw [h.sp, hd, ← BitVec.ofNat_add])
    (by omega) hdis (fun x h1 h2 => .inr (.inr (by omega)))
  exact ⟨t, wt.step, ⟨wt.pc, wt.err, wt.program.trans h.prog, l', m', (wt.gpr _).trans h.sp,
    CheckSPAlignment_of_r_sp_eq (wt.gpr 31#5) h.align, (wt.gpr _).trans h.addr, (wt.gpr _).trans h.width,
    (wt.gpr _).trans h.count, fun rn h0 h1 h2 h3 h4 => (wt.gpr rn).trans (h.gpr rn h0 h1 h2 h3 h4)⟩⟩

/-- Words 10 to 15: spill the guest registers. -/
theorem saveTail {base : BitVec 64} {i C S : Nat} {s u : ArmState} (hw : HasWords base i s saveWords)
    (hS : S < 2 ^ 64) (hroom : 112 ≤ S) (hsep : C + 0x118 ≤ S - 112 ∨ S ≤ C)
    (h : Mid base i 10 s C S (headCells s C S) u) :
    ∃ k t, StepN arm64HostMachine k u t ∧ Mid base i 16 s C S (savedCells s C S) t := by
  have e1 : S - 16 = S - 112 + 96 := by omega
  have e2 : S - 32 = S - 112 + 80 := by omega
  have e3 : S - 48 = S - 112 + 64 := by omega
  have e4 : S - 64 = S - 112 + 48 := by omega
  have e5 : S - 80 = S - 112 + 32 := by omega
  have e6 : S - 96 = S - 112 + 16 := by omega
  unfold savedCells
  rw [e1, e2, e3, e4, e5, e6]
  have h : Mid base i 10 s C S
      [⟨BitVec.ofNat 64 (S - 112), S - 112, 16, pairOf s xCtx 30#5⟩,
       ⟨BitVec.ofNat 64 (C + 0x60), C + 0x60, 4, 0#32⟩, ⟨BitVec.ofNat 64 (C + 0x104), C + 0x104, 4, 2#32⟩,
       ⟨BitVec.ofNat 64 (C + 0x100), C + 0x100, 4, BitVec.setWidth 32 (r (.GPR xWin1) s)⟩,
       ⟨BitVec.ofNat 64 (C + 0xF8), C + 0xF8, 8, r (.GPR xWin0) s⟩,
       ⟨BitVec.ofNat 64 (C + 0x58), C + 0x58, 8, r (.GPR xCu) s⟩] u := h
  obtain ⟨u1, t1, h⟩ := h.spill (gprOf 0) (gprOf 1) 2#7 16 hS hroom (by decide) (by decide) (hw 10 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u2, t2, h⟩ := h.spill (gprOf 2) (gprOf 3) 4#7 32 hS hroom (by decide) (by decide) (hw 11 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u3, t3, h⟩ := h.spill (gprOf 4) (gprOf 5) 6#7 48 hS hroom (by decide) (by decide) (hw 12 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u4, t4, h⟩ := h.spill (gprOf 6) (gprOf 7) 8#7 64 hS hroom (by decide) (by decide) (hw 13 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u5, t5, h⟩ := h.spill (gprOf 8) (gprOf 9) 10#7 80 hS hroom (by decide) (by decide) (hw 14 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u6, w6⟩ := str64sp (rt := gprOf 10) 12#12 (by decide) h.align h.pc h.err (fetch_prog h.prog (hw 15 (by decide)))
  have hm := w6.mem
  rw [h.gpr (gprOf 10) (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
  obtain ⟨l6, m6⟩ := Track.store h.cells h.mem hm (S - 112 + 96)
    (by rw [h.sp, show (BitVec.zeroExtend 64 12#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 96 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inr (by omega)))
  exact ⟨_, u6, .succ t1 (.succ t2 (.succ t3 (.succ t4 (.succ t5 (.succ w6.step (.zero _)))))),
    ⟨w6.pc, w6.err, w6.program.trans h.prog, l6, m6, (w6.gpr _).trans h.sp,
      CheckSPAlignment_of_r_sp_eq (w6.gpr 31#5) h.align, (w6.gpr _).trans h.addr, (w6.gpr _).trans h.width,
      (w6.gpr _).trans h.count, fun rn h0 h1 h2 h3 h4 => (w6.gpr rn).trans (h.gpr rn h0 h1 h2 h3 h4)⟩⟩

/-- **The save.** From word `i`, with the context in `x0` and the save area off the context, the host
    is at word `i + 16` with every value stored, the stack pointer 112 lower, the address and width
    in callee-saved registers and the attempt counted. -/
theorem save (base : BitVec 64) (i : Nat) (s : ArmState) (C S : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s saveWords)
    (hsp : CheckSPAlignment s) (hC : (r (.GPR xCtx) s).toNat = C) (hS : (r (.GPR 31#5) s).toNat = S)
    (hroom : 112 ≤ S) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ S - 112 ∨ S ≤ C) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Mid base i 16 s C S (savedCells s C S) t := by
  obtain ⟨k1, u, r1, h1⟩ := saveHead base i s C S hpc herr hw hsp hC hS hroom hCfit hsep
  obtain ⟨k2, t, r2, h2⟩ := saveTail hw (by rw [← hS]; exact (r (.GPR 31#5) s).isLt) hroom hsep h1
  exact ⟨_, t, r1.trans r2, h2⟩

#trjitt_verify_axioms save
#trjitt_verify_axioms read_write_same
#trjitt_verify_axioms Cells.store
#trjitt_verify_axioms Track.store

end Trjitt.Backend.Arm64SlowMem
