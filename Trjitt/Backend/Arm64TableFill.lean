import Trjitt.Backend.Arm64TableSlot
import Trjitt.Backend.Arm64StoreSave
import Trjitt.Backend.Arm64GuestTables

/-!
# The whole ARM64 region-table rebuild

`rebuild` runs the words of `emitArm64InitRegionTables` for programs without stack-frame gaps: ten
entries at `x29`, read table first. It is the last part of the prologue, of the syscall helper and
of the store callback.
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
open Trjitt.Backend.X64Adequacy (slotAdj slotEff effLenWord)

/-- An unused entry: `STP XZR, XZR, [x29, #8*imm]`. -/
theorem zeroSlot (base : BitVec 64) (i : Nat) (imm : BitVec 7) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Signed 31#5 31#5 29#5 imm)) :
    ∃ t, SlotDone base (i + 1) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3)) 0 t := by
  have hs : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64)
      (write_mem_bytes 16 (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3)) 0 s) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeStp64Signed 31#5 31#5 29#5 imm)]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
      LDST.reg_pair_operation, ldst_read, read_gpr_zr, read_gpr, read_pc, hpc, write_pc,
      show ¬ lsb 2#2 0 = 1#1 by decide]
    rfl
  obtain ⟨t, w⟩ := Wrote.of_eq herr hs
  exact ⟨t, ⟨1, .succ w.step (.zero _)⟩, w.pc, w.err, w.program, fun rn _ => w.gpr rn, w.gpr _, w.mem⟩

/-! ## A list of entries -/

/-- One table entry to fill: at byte `d` from `x29`, either unused or a region whose pointer and
    length are at `ctx + off`. -/
structure Item where
  d      : Nat
  used   : Bool
  tag    : Nat
  pair7  : BitVec 7
  off    : Nat
  check  : Bool

def Item.imm (it : Item) : BitVec 7 := BitVec.ofInt 7 (Int.ofNat (it.d / 8))

def Item.words (it : Item) : List (BitVec 32) :=
  if it.used then slotWords it.tag it.pair7 it.check it.imm else [encodeStp64Signed 31#5 31#5 29#5 it.imm]

/-- The encodings mean what the offsets say, and the entry lies in the 160-byte table area. -/
def Item.Ok (it : Item) : Prop :=
  it.d + 16 ≤ 160 ∧ (BitVec.signExtend 64 it.imm <<< 3 : BitVec 64) = BitVec.ofNat 64 it.d ∧
  (it.used = true → it.tag ≤ 4 ∧ it.off + 16 ≤ 0x118 ∧
    (BitVec.signExtend 64 it.pair7 <<< 3 : BitVec 64) = BitVec.ofNat 64 it.off)

/-- The stored pair, from the context word at each offset. -/
def Item.val (W : Nat → BitVec 64) (it : Item) : BitVec (16 * 8) :=
  if it.used then (slotEff it.tag it.check (W (it.off + 8)) (W 0xA8) ++ slotAdj it.tag (W it.off)).cast (by decide)
  else 0

def Item.cell (W : Nat → BitVec 64) (F : Nat) (it : Item) : Cell :=
  ⟨BitVec.ofNat 64 (F + it.d), F + it.d, 16, it.val W⟩

/-- Progress of the rebuild from `s`: the entries of `l` are filled. -/
structure Filled (base : BitVec 64) (j : Nat) (s : ArmState) (F : Nat) (l : List Cell) (t : ArmState) : Prop where
  run   : ∃ k, StepN arm64HostMachine k s t
  pc    : r .PC t = wordAddr base j
  err   : r .ERR t = .None
  prog  : t.program = s.program
  gpr   : ∀ rn : BitVec 5, ((slotMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) t = r (.GPR rn) s
  sp    : r (.GPR 31#5) t = r (.GPR 31#5) s
  cells : Cells t l
  mem   : ∀ x : BitVec 64, x.toNat < F ∨ F + 160 ≤ x.toNat → t.mem x = s.mem x

/-- **Filling a list of entries.** `W o` is the context word at byte `o`. -/
theorem fill (base : BitVec 64) (s : ArmState) (F C : Nat) (W : Nat → BitVec 64)
    (hF : (r (.GPR 29#5) s).toNat = F) (hC : (r (.GPR xCtx) s).toNat = C)
    (hFfit : F + 160 ≤ 2 ^ 64) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ F ∨ F + 160 ≤ C)
    (hW : ∀ o, o + 8 ≤ 0x118 → read_mem_bytes 8 (r (.GPR xCtx) s + BitVec.ofNat 64 o) s = W o) :
    ∀ (items : List Item) (j : Nat) (l : List Cell) (t : ArmState), Filled base j s F l t →
      HasWords base j s (items.flatMap Item.words) → (∀ it ∈ items, it.Ok) →
      (∀ it ∈ items, ∀ c ∈ l, c.lo + c.n ≤ F + it.d ∨ F + it.d + 16 ≤ c.lo) →
      (items.Pairwise fun a b => a.d + 16 ≤ b.d ∨ b.d + 16 ≤ a.d) →
      ∃ u, Filled base (j + (items.flatMap Item.words).length) s F
        ((items.map (Item.cell W F)).reverse ++ l) u := by
  intro items
  induction items with
  | nil => intro j l t h _ _ _ _; exact ⟨t, by simpa using h⟩
  | cons it items ih =>
    intro j l t h hw hok hl hp
    rw [List.flatMap_cons] at hw
    obtain ⟨w0, w1⟩ := hw.append
    obtain ⟨o1, o2, o3⟩ := hok it (by simp)
    have w0 : HasWords base j t it.words := fun k hk => fetch_prog h.prog (w0 k hk)
    have x29 : r (.GPR 29#5) t = BitVec.ofNat 64 F := by
      rw [h.gpr 29#5 (by decide), ← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have x0 : r (.GPR xCtx) t = r (.GPR xCtx) s := h.gpr xCtx (by decide)
    -- the context reads as it did
    have rd : ∀ o, o + 8 ≤ 0x118 → read_mem_bytes 8 (r (.GPR xCtx) t + BitVec.ofNat 64 o) t = W o := by
      intro o ho
      rw [x0, ← hW o ho]
      refine read_congr (by decide) (fun k hk => h.mem _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)]
      omega
    have done : ∃ u, SlotDone base (j + it.words.length) t (BitVec.ofNat 64 (F + it.d)) (it.val W) u := by
      unfold Item.words Item.val
      cases hu : it.used with
      | false =>
        simp only [Item.words, hu, Bool.false_eq_true, ↓reduceIte] at w0 ⊢
        obtain ⟨u, su⟩ := zeroSlot base j it.imm t h.pc h.err (w0 0 (by simp))
        rw [x29, o2, ← BitVec.ofNat_add] at su
        exact ⟨u, su⟩
      | true =>
        obtain ⟨ht, hoff, hpair⟩ := o3 hu
        simp only [Item.words, hu, ↓reduceIte] at w0 ⊢
        obtain ⟨u, su⟩ := tableSlot base j it.tag it.pair7 it.imm it.check ht t h.pc h.err w0
          (ptr := W it.off) (len := W (it.off + 8)) (rv := W 0xA8) (by
            rw [hpair, read16_split, rd it.off (by omega), show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
              ← BitVec.ofNat_add, rd (it.off + 8) (by omega)])
          (fun _ => rd 0xA8 (by decide))
        rw [x29, o2, ← BitVec.ofNat_add] at su
        exact ⟨u, su⟩
    obtain ⟨u, su⟩ := done
    have hlo : (BitVec.ofNat 64 (F + it.d)).toNat = F + it.d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hu : Filled base (j + it.words.length) s F (it.cell W F :: l) u := by
      obtain ⟨k, hk⟩ := h.run
      obtain ⟨k', hk'⟩ := su.run
      refine ⟨⟨k + k', hk.trans hk'⟩, su.pc, su.err, su.prog.trans h.prog,
        fun rn hr => (su.gpr rn hr).trans (h.gpr rn hr), su.sp.trans h.sp,
        h.cells.store su.mem (F + it.d) hlo ⟨by omega, by omega⟩ (hl it (by simp)), fun x hx => ?_⟩
      refine (congrFun su.mem x).trans ((mem_write_other _ x _ t (by rw [hlo]; omega) ?_).trans (h.mem x hx))
      rw [hlo]; omega
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨v, hv⟩ := ih (j + it.words.length) (it.cell W F :: l) u hu w1 (fun a ha => hok a (by simp [ha]))
      (fun a ha c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · have := hd a ha
          show F + it.d + 16 ≤ F + a.d ∨ F + a.d + 16 ≤ F + it.d
          omega
        · exact hl a (by simp [ha]) c hc) hp
    refine ⟨v, ?_⟩
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc, List.map_cons, List.reverse_cons,
      List.append_assoc]
    exact hv

/-! ## The two layouts -/

/-- The ten entries of `emitArm64InitRegionTables` without stack-frame gaps, in store order. -/
def tableItems (ver : Version) : List Item :=
  (if ver.lowerRodataVaddr then [⟨0, true, 0, 13#7, 0x68, false⟩, ⟨16, false, 0, 0#7, 0, false⟩]
   else [⟨0, false, 0, 0#7, 0, false⟩, ⟨16, true, 1, 13#7, 0x68, true⟩]) ++
  [⟨32, true, 2, 15#7, 0x78, false⟩, ⟨48, true, 3, 17#7, 0x88, false⟩, ⟨64, true, 4, 19#7, 0x98, false⟩,
   ⟨80, false, 0, 0#7, 0, false⟩, ⟨96, false, 0, 0#7, 0, false⟩, ⟨112, true, 2, 25#7, 0xC8, false⟩,
   ⟨128, true, 3, 27#7, 0xD8, false⟩, ⟨144, true, 4, 29#7, 0xE8, false⟩]

theorem tableItems_ok (ver : Version) : ∀ it ∈ tableItems ver, it.Ok := by
  unfold Item.Ok
  cases ver <;> decide

theorem tableItems_apart (ver : Version) :
    (tableItems ver).Pairwise fun a b => a.d + 16 ≤ b.d ∨ b.d + 16 ≤ a.d := by
  cases ver <;> decide

/-- The words of a row after the shared limit has been set. -/
def Item.hoistedWords (it : Item) : List (BitVec 32) :=
  if it.used then Hoisted.slotWords it.tag it.pair7 it.check it.imm else [encodeStp64Signed 31#5 31#5 29#5 it.imm]

def Item.hoistedOk (it : Item) : Prop := it.Ok ∧ (it.check = true → it.tag = 1)

theorem tableItems_hoisted (ver : Version) : ∀ it ∈ tableItems ver, it.hoistedOk := by
  unfold Item.hoistedOk Item.Ok
  cases ver <;> decide

namespace Hoisted

/-- An unused entry: `STP XZR, XZR, [x29, #8*imm]`. -/
theorem zeroSlot (base : BitVec 64) (i : Nat) (imm : BitVec 7) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Signed 31#5 31#5 29#5 imm)) :
    ∃ t, SlotDone base (i + 1) s (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3)) 0 t := by
  have hs : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64)
      (write_mem_bytes 16 (r (.GPR 29#5) s + (BitVec.signExtend 64 imm <<< 3)) 0 s) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeStp64Signed 31#5 31#5 29#5 imm)]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
      LDST.reg_pair_operation, ldst_read, read_gpr_zr, read_gpr, read_pc, hpc, write_pc,
      show ¬ lsb 2#2 0 = 1#1 by decide]
    rfl
  obtain ⟨t, w⟩ := Wrote.of_eq herr hs
  exact ⟨t, ⟨1, .succ w.step (.zero _)⟩, w.pc, w.err, w.program, fun rn _ => w.gpr rn, w.gpr _, w.mem⟩

/-- Progress of the rebuild from `s`: the entries of `l` are filled, and only the registers of `m` have changed. -/
structure Filled (m : UInt32) (base : BitVec 64) (j : Nat) (s : ArmState) (F : Nat) (l : List Cell) (t : ArmState) : Prop where
  run   : ∃ k, StepN arm64HostMachine k s t
  pc    : r .PC t = wordAddr base j
  err   : r .ERR t = .None
  prog  : t.program = s.program
  gpr   : ∀ rn : BitVec 5, ((m &&& regBit rn.toNat) == 0) = true → r (.GPR rn) t = r (.GPR rn) s
  sp    : r (.GPR 31#5) t = r (.GPR 31#5) s
  cells : Cells t l
  mem   : ∀ x : BitVec 64, x.toNat < F ∨ F + 160 ≤ x.toNat → t.mem x = s.mem x

/-- **Filling a list of entries.** `W o` is the context word at byte `o`. -/
theorem fill (base : BitVec 64) (s : ArmState) (F C : Nat) (W : Nat → BitVec 64)
    (hF : (r (.GPR 29#5) s).toNat = F) (hC : (r (.GPR xCtx) s).toNat = C) (lim : r (.GPR xWin0) s = 0x100000000#64)
    (hFfit : F + 160 ≤ 2 ^ 64) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ F ∨ F + 160 ≤ C)
    (hW : ∀ o, o + 8 ≤ 0x118 → read_mem_bytes 8 (r (.GPR xCtx) s + BitVec.ofNat 64 o) s = W o) :
    ∀ (items : List Item) (j : Nat) (l : List Cell) (t : ArmState), Filled probeMask base j s F l t →
      HasWords base j s (items.flatMap Item.hoistedWords) → (∀ it ∈ items, it.hoistedOk) →
      (∀ it ∈ items, ∀ c ∈ l, c.lo + c.n ≤ F + it.d ∨ F + it.d + 16 ≤ c.lo) →
      (items.Pairwise fun a b => a.d + 16 ≤ b.d ∨ b.d + 16 ≤ a.d) →
      ∃ u, Filled probeMask base (j + (items.flatMap Item.hoistedWords).length) s F
        ((items.map (Item.cell W F)).reverse ++ l) u := by
  intro items
  induction items with
  | nil => intro j l t h _ _ _ _; exact ⟨t, by simpa using h⟩
  | cons it items ih =>
    intro j l t h hw hok hl hp
    rw [List.flatMap_cons] at hw
    obtain ⟨w0, w1⟩ := hw.append
    obtain ⟨⟨o1, o2, o3⟩, oc⟩ := hok it (by simp)
    have w0 : HasWords base j t it.hoistedWords := fun k hk => fetch_prog h.prog (w0 k hk)
    have x29 : r (.GPR 29#5) t = BitVec.ofNat 64 F := by
      rw [h.gpr 29#5 (by decide), ← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have x0 : r (.GPR xCtx) t = r (.GPR xCtx) s := h.gpr xCtx (by decide)
    -- the context reads as it did
    have rd : ∀ o, o + 8 ≤ 0x118 → read_mem_bytes 8 (r (.GPR xCtx) t + BitVec.ofNat 64 o) t = W o := by
      intro o ho
      rw [x0, ← hW o ho]
      refine read_congr (by decide) (fun k hk => h.mem _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)]
      omega
    have done : ∃ u, SlotDone base (j + it.hoistedWords.length) t (BitVec.ofNat 64 (F + it.d)) (it.val W) u := by
      unfold Item.hoistedWords Item.val
      cases hu : it.used with
      | false =>
        simp only [Item.hoistedWords, hu, Bool.false_eq_true, ↓reduceIte] at w0 ⊢
        obtain ⟨u, su⟩ := zeroSlot base j it.imm t h.pc h.err (w0 0 (by simp))
        rw [x29, o2, ← BitVec.ofNat_add] at su
        exact ⟨u, su⟩
      | true =>
        obtain ⟨ht, hoff, hpair⟩ := o3 hu
        simp only [Item.hoistedWords, hu, ↓reduceIte] at w0 ⊢
        obtain ⟨u, su⟩ := tableSlot base j it.tag it.pair7 it.imm it.check ht oc t h.pc h.err ((h.gpr xWin0 (by decide)).trans lim) w0
          (ptr := W it.off) (len := W (it.off + 8)) (rv := W 0xA8) (by
            rw [hpair, read16_split, rd it.off (by omega), show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
              ← BitVec.ofNat_add, rd (it.off + 8) (by omega)])
          (fun _ => rd 0xA8 (by decide))
        rw [x29, o2, ← BitVec.ofNat_add] at su
        exact ⟨u, su⟩
    obtain ⟨u, su⟩ := done
    have hlo : (BitVec.ofNat 64 (F + it.d)).toNat = F + it.d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hu : Filled probeMask base (j + it.hoistedWords.length) s F (it.cell W F :: l) u := by
      obtain ⟨k, hk⟩ := h.run
      obtain ⟨k', hk'⟩ := su.run
      refine ⟨⟨k + k', hk.trans hk'⟩, su.pc, su.err, su.prog.trans h.prog,
        fun rn hr => (su.gpr rn hr).trans (h.gpr rn hr), su.sp.trans h.sp,
        h.cells.store su.mem (F + it.d) hlo ⟨by omega, by omega⟩ (hl it (by simp)), fun x hx => ?_⟩
      refine (congrFun su.mem x).trans ((mem_write_other _ x _ t (by rw [hlo]; omega) ?_).trans (h.mem x hx))
      rw [hlo]; omega
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨v, hv⟩ := ih (j + it.hoistedWords.length) (it.cell W F :: l) u hu w1 (fun a ha => hok a (by simp [ha]))
      (fun a ha c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · have := hd a ha
          show F + it.d + 16 ≤ F + a.d ∨ F + a.d + 16 ≤ F + it.d
          omega
        · exact hl a (by simp [ha]) c hc) hp
    refine ⟨v, ?_⟩
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc, List.map_cons, List.reverse_cons,
      List.append_assoc]
    exact hv

end Hoisted

/-- The words of the rebuild. -/
def tableFillWords (ver : Version) : List (BitVec 32) := encodeMovz64 xWin0 1#16 2#2 :: (tableItems ver).flatMap Item.hoistedWords

/-- **The rebuild.** Both tables at `x29` hold the entries of the current context. -/
theorem rebuild (ver : Version) (base : BitVec 64) (i : Nat) (s : ArmState) (F C : Nat) (W : Nat → BitVec 64)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (tableFillWords ver))
    (hF : (r (.GPR 29#5) s).toNat = F) (hC : (r (.GPR xCtx) s).toNat = C)
    (hFfit : F + 160 ≤ 2 ^ 64) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ F ∨ F + 160 ≤ C)
    (hW : ∀ o, o + 8 ≤ 0x118 → read_mem_bytes 8 (r (.GPR xCtx) s + BitVec.ofNat 64 o) s = W o) :
    ∃ t, Filled base (i + (tableFillWords ver).length) s F ((tableItems ver).map (Item.cell W F)).reverse t := by
  obtain ⟨s1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xWin0 1#16 2#2 (by decide))
    ⟨hpc, hw 0 (by simp [tableFillWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have lim : r (.GPR xWin0) s1 = 0x100000000#64 := e1.trans Hoisted.limit_movz
  have m1 : s1.mem = s.mem := g1.mem_eq_of_pure
  have w1 : HasWords base (i + 1) s1 ((tableItems ver).flatMap Item.hoistedWords) := by
    have h : HasWords base i s ([encodeMovz64 xWin0 1#16 2#2] ++ (tableItems ver).flatMap Item.hoistedWords) := hw
    exact fun k hk => fetch_prog g1.prog (h.append.2 k hk)
  obtain ⟨t, h⟩ := Hoisted.fill base s1 F C W (by rw [g1.gpr 29#5 (by decide)]; exact hF) (by rw [g1.gpr xCtx (by decide)]; exact hC) lim
    hFfit hCfit hsep (fun o ho => by rw [g1.gpr xCtx (by decide), read_congr (s := s) (by decide) (fun _ _ => congrFun m1 _)]; exact hW o ho)
    (tableItems ver) (i + 1) [] s1
    ⟨⟨0, .zero s1⟩, c1.pc, g1.err, rfl, fun _ _ => rfl, rfl, Cells.nil s1, fun _ _ => rfl⟩ w1 (tableItems_hoisted ver)
    (fun _ _ _ h => by cases h) (tableItems_apart ver)
  obtain ⟨k1, r1⟩ := c1.run
  obtain ⟨k2, r2⟩ := h.run
  have split : ∀ f : Fin 32, ((slotMask &&& regBit f.val) == 0) = true →
      ((probeMask &&& regBit f.val) == 0) = true ∧ ((regBit xWin0.toNat &&& regBit f.val) == 0) = true := by decide
  refine ⟨t, ⟨k1 + k2, r1.trans r2⟩, ?_, h.err, h.prog.trans g1.prog,
    fun rn hr => (h.gpr rn (split rn.toFin hr).1).trans (g1.gpr rn (split rn.toFin hr).2), h.sp.trans g1.sp, ?_,
    fun x hx => (h.mem x hx).trans (congrFun m1 x)⟩
  · rw [show i + (tableFillWords ver).length = i + 1 + ((tableItems ver).flatMap Item.hoistedWords).length by
      unfold tableFillWords; rw [List.length_cons]; omega]
    exact h.pc
  · simpa using h.cells

#trjitt_verify_axioms Hoisted.fill
#trjitt_verify_axioms Hoisted.zeroSlot
#trjitt_verify_axioms fill
#trjitt_verify_axioms rebuild
#trjitt_verify_axioms zeroSlot

end Trjitt.Backend.Arm64SlowMem
