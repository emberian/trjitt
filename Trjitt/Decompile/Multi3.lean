import Trjitt.Decompile.Summary
import Trjitt.Ir.PassBase

/-!
# A summary of `__multi3` in Token-2022

compiler-builtins' `__multi3(ret, a_lo, a_hi, b_lo, b_hi)` stores the low
128 bits of the product `(a_hi:a_lo) * (b_hi:b_lo)` at `ret`. In the pinned
Token-2022 image it occupies the 44 slots from PC 66264 and has 30 call
sites, among them the transfer fee multiply at 46376.

`summary` proves one statement for every call: whatever the caller's
frames, registers and memory, if the two spill slots below the callee's
frame pointer and the 16 result bytes are writable and apart, the callee
returns after at most 44 instructions with the product at `ret`, the
caller's r6 to r10 restored and every other load unchanged. `low_high`
shows that the stored words are the product.
-/

namespace Trjitt.Decompile.Multi3
open Sbpf MemFrame Summary

abbrev entry : Nat := 66264

/-- The relocated slots, as the reference decoder reads them. -/
def table : List (Nat × Insn) := [
  (66264, .stx .b8 10 3 (-16)),
  (66265, .stx .b8 10 1 (-8)),
  (66266, .alu64Reg .mov 1 2),
  (66267, .alu64Imm .lsh 1 32),
  (66268, .alu64Imm .rsh 1 32),
  (66269, .alu64Reg .mov 7 4),
  (66270, .alu64Imm .lsh 7 32),
  (66271, .alu64Imm .rsh 7 32),
  (66272, .alu64Reg .mov 6 2),
  (66273, .alu64Imm .rsh 6 32),
  (66274, .alu64Reg .mov 3 7),
  (66275, .alu64Reg .mul 3 1),
  (66276, .alu64Reg .mul 7 6),
  (66277, .alu64Reg .mov 0 4),
  (66278, .alu64Imm .rsh 0 32),
  (66279, .alu64Reg .mov 9 0),
  (66280, .alu64Reg .mul 9 1),
  (66281, .alu64Reg .mov 1 9),
  (66282, .alu64Reg .add 1 7),
  (66283, .alu64Imm .mov 8 1),
  (66284, .jcc64Reg .lt 1 9 1),
  (66285, .alu64Imm .mov 8 0),
  (66286, .alu64Reg .mov 9 1),
  (66287, .alu64Imm .lsh 9 32),
  (66288, .alu64Reg .mov 7 3),
  (66289, .alu64Reg .add 7 9),
  (66290, .alu64Imm .mov 9 1),
  (66291, .jcc64Reg .lt 7 3 1),
  (66292, .alu64Imm .mov 9 0),
  (66293, .ldx .b8 3 10 (-8)),
  (66294, .stx .b8 3 7 0),
  (66295, .alu64Imm .rsh 1 32),
  (66296, .alu64Imm .lsh 8 32),
  (66297, .alu64Reg .or 8 1),
  (66298, .ldx .b8 1 10 (-16)),
  (66299, .alu64Reg .mul 4 1),
  (66300, .alu64Reg .mul 5 2),
  (66301, .alu64Reg .add 5 4),
  (66302, .alu64Reg .mul 0 6),
  (66303, .alu64Reg .add 0 5),
  (66304, .alu64Reg .add 0 8),
  (66305, .alu64Reg .add 0 9),
  (66306, .stx .b8 3 0 8),
  (66307, .exit)]

/-- The program holds the table. -/
def Prog (p : VerifiedProgram) : Prop := ∀ pc i, List.lookup pc table = some i → Fetch p pc i

def check (text : ByteArray) (x : Nat × Insn) : Bool :=
  match readRawWord text x.1 with
  | some w => w.opc != 0 && decide ((decodeAtWithMode .v0 text x.1 false).toOption = some x.2)
  | none => false

/-- The relocated text decodes to the table. Decidable, and checked per ELF. -/
def Code (text : ByteArray) : Prop := table.all (check text) = true

instance (text : ByteArray) : Decidable (Code text) := by unfold Code; infer_instance

theorem lookup_mem {pc : Nat} {i : Insn} :
    ∀ {l : List (Nat × Insn)}, List.lookup pc l = some i → (pc, i) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq.mp he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem fetches {p : VerifiedProgram} {text : ByteArray} (hd : Decoded p .v0 text false)
    {l : List (Nat × Insn)} (hc : l.all (check text) = true) : ∀ x ∈ l, Fetch p x.1 x.2 := by
  intro ⟨pc, i⟩ hm
  have hk := List.all_eq_true.mp hc _ hm
  unfold check at hk
  dsimp only at hk ⊢
  split at hk
  · rename_i w hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk
    obtain ⟨hn, hdec⟩ := hk
    have : decodeAtWithMode .v0 text pc false = .ok i := by
      cases e : decodeAtWithMode .v0 text pc false <;> simp_all [Except.toOption]
    exact hd.fetch hw hn this
  · cases hk

theorem prog {p : VerifiedProgram} {text : ByteArray} (hd : Decoded p .v0 text false)
    (hc : Code text) : Prog p :=
  fun _ _ h => fetches hd hc _ (lookup_mem h)

/-! ## What it computes -/

abbrev sh : UInt64 := sext32To64 32 &&& 63

def lo32 (x : UInt64) : UInt64 := x <<< sh >>> sh
def hi32 (x : UInt64) : UInt64 := x >>> sh

/-- The two 32 × 32 cross products of the low words, added modulo 2⁶⁴. -/
def cross (a0 b0 : UInt64) : UInt64 := hi32 b0 * lo32 a0 + lo32 b0 * hi32 a0

def low (a0 b0 : UInt64) : UInt64 := lo32 b0 * lo32 a0 + cross a0 b0 <<< sh

def high (a0 a1 b0 b1 : UInt64) : UInt64 :=
  hi32 b0 * hi32 a0 + (b1 * a0 + b0 * a1) +
    ((if cross a0 b0 < hi32 b0 * lo32 a0 then 1 else 0) <<< sh ||| cross a0 b0 >>> sh) +
    (if low a0 b0 < lo32 b0 * lo32 a0 then 1 else 0)

/-! ## The stored words are the product -/

theorem sh_eq : sh = 32 := rfl

theorem lo32_toNat (x : UInt64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [sh_eq, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl]
  have := x.toNat_lt
  omega

theorem hi32_toNat (x : UInt64) : (hi32 x).toNat = x.toNat / 2 ^ 32 := by
  unfold hi32
  rw [sh_eq, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem or_shift (c y : UInt64) (hc : c.toNat ≤ 1) (hy : y.toNat < 2 ^ 32) :
    (c <<< sh ||| y).toNat = 2 ^ 32 * c.toNat + y.toNat := by
  rw [UInt64.toNat_or, sh_eq, UInt64.toNat_shiftLeft]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [show c.toNat <<< 32 % 2 ^ 64 = 2 ^ 32 * c.toNat by rw [Nat.shiftLeft_eq]; omega]
  exact (Nat.two_pow_add_eq_or_of_lt hy _).symm

theorem small {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 64 := by
  have := Nat.mul_le_mul (show x ≤ 4294967295 by omega) (show y ≤ 4294967295 by omega)
  omega

/-- `low` and `high` are the low 128 bits of `(a1:a0) * (b1:b0)`. -/
theorem low_high (a0 a1 b0 b1 : UInt64) :
    (low a0 b0).toNat + 2 ^ 64 * (high a0 a1 b0 b1).toNat =
      ((a0.toNat + 2 ^ 64 * a1.toNat) * (b0.toNat + 2 ^ 64 * b1.toNat)) % 2 ^ 128 := by
  have ha0 := a0.toNat_lt
  have hb0 := b0.toNat_lt
  -- 32-bit halves of the low words.
  have hA : a0.toNat = a0.toNat % 2 ^ 32 + 2 ^ 32 * (a0.toNat / 2 ^ 32) := by omega
  have hB : b0.toNat = b0.toNat % 2 ^ 32 + 2 ^ 32 * (b0.toNat / 2 ^ 32) := by omega
  have aLlt : a0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have bLlt : b0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have aHlt : a0.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have bHlt : b0.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have ell : (lo32 b0 * lo32 a0).toNat = (b0.toNat % 2 ^ 32) * (a0.toNat % 2 ^ 32) := by
    rw [UInt64.toNat_mul, lo32_toNat, lo32_toNat, Nat.mod_eq_of_lt (small bLlt aLlt)]
  have ehl : (hi32 b0 * lo32 a0).toNat = (b0.toNat / 2 ^ 32) * (a0.toNat % 2 ^ 32) := by
    rw [UInt64.toNat_mul, hi32_toNat, lo32_toNat, Nat.mod_eq_of_lt (small bHlt aLlt)]
  have elh : (lo32 b0 * hi32 a0).toNat = (b0.toNat % 2 ^ 32) * (a0.toNat / 2 ^ 32) := by
    rw [UInt64.toNat_mul, lo32_toNat, hi32_toNat, Nat.mod_eq_of_lt (small bLlt aHlt)]
  have ehh : (hi32 b0 * hi32 a0).toNat = (b0.toNat / 2 ^ 32) * (a0.toNat / 2 ^ 32) := by
    rw [UInt64.toNat_mul, hi32_toNat, hi32_toNat, Nat.mod_eq_of_lt (small bHlt aHlt)]
  have sll := small bLlt aLlt
  have shl := small bHlt aLlt
  have slh := small bLlt aHlt
  have shh := small bHlt aHlt
  -- The product of the low words in terms of the four partial products.
  have hprod : a0.toNat * b0.toNat =
      (b0.toNat % 2 ^ 32) * (a0.toNat % 2 ^ 32) +
      2 ^ 32 * ((b0.toNat / 2 ^ 32) * (a0.toNat % 2 ^ 32) + (b0.toNat % 2 ^ 32) * (a0.toNat / 2 ^ 32)) +
      2 ^ 64 * ((b0.toNat / 2 ^ 32) * (a0.toNat / 2 ^ 32)) := by
    generalize a0.toNat % 2 ^ 32 = aL at hA ⊢
    generalize a0.toNat / 2 ^ 32 = aH at hA ⊢
    generalize b0.toNat % 2 ^ 32 = bL at hB ⊢
    generalize b0.toNat / 2 ^ 32 = bH at hB ⊢
    rw [hA, hB, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have e1 : aL * bL = bL * aL := Nat.mul_comm _ _
    have e2 : aL * (2 ^ 32 * bH) = 2 ^ 32 * (bH * aL) := by ac_rfl
    have e3 : 2 ^ 32 * aH * bL = 2 ^ 32 * (bL * aH) := by ac_rfl
    have e4 : 2 ^ 32 * aH * (2 ^ 32 * bH) = 2 ^ 64 * (bH * aH) := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl]; ac_rfl
    rw [e1, e2, e3, e4]
    omega
  have hfull : (a0.toNat + 2 ^ 64 * a1.toNat) * (b0.toNat + 2 ^ 64 * b1.toNat) =
      a0.toNat * b0.toNat + 2 ^ 64 * (b1.toNat * a0.toNat) + 2 ^ 64 * (b0.toNat * a1.toNat) +
      2 ^ 128 * (a1.toNat * b1.toNat) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have e2 : a0.toNat * (2 ^ 64 * b1.toNat) = 2 ^ 64 * (b1.toNat * a0.toNat) := by ac_rfl
    have e3 : 2 ^ 64 * a1.toNat * b0.toNat = 2 ^ 64 * (b0.toNat * a1.toNat) := by ac_rfl
    have e4 : 2 ^ 64 * a1.toNat * (2 ^ 64 * b1.toNat) = 2 ^ 128 * (a1.toNat * b1.toNat) := by
      rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; ac_rfl
    rw [e2, e3, e4]
    omega
  rw [hfull, hprod]
  -- The machine words.
  have ecross : (cross a0 b0).toNat =
      ((b0.toNat / 2 ^ 32) * (a0.toNat % 2 ^ 32) + (b0.toNat % 2 ^ 32) * (a0.toNat / 2 ^ 32)) % 2 ^ 64 := by
    rw [cross, UInt64.toNat_add, ehl, elh]
  have eshl : (cross a0 b0 <<< sh).toNat = (cross a0 b0).toNat * 2 ^ 32 % 2 ^ 64 := by
    rw [sh_eq, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  have elow : (low a0 b0).toNat = ((b0.toNat % 2 ^ 32) * (a0.toNat % 2 ^ 32) +
      (cross a0 b0).toNat * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 := by
    rw [low, UInt64.toNat_add, ell, eshl]
  have eshr : (cross a0 b0 >>> sh).toNat = (cross a0 b0).toNat / 2 ^ 32 := hi32_toNat _
  have hcr := (cross a0 b0).toNat_lt
  unfold high
  have c1 : ∀ c : UInt64, c.toNat ≤ 1 → (c <<< sh ||| cross a0 b0 >>> sh).toNat =
      2 ^ 32 * c.toNat + (cross a0 b0).toNat / 2 ^ 32 := fun c hc => by
    rw [or_shift c _ hc (by rw [eshr]; omega), eshr]
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, ehh,
    UInt64.toNat_mul, UInt64.toNat_mul]
  by_cases h1 : cross a0 b0 < hi32 b0 * lo32 a0 <;>
  by_cases h2 : low a0 b0 < lo32 b0 * lo32 a0 <;>
  simp only [h1, h2, ite_true, ite_false] <;>
  rw [c1 _ (by decide)] <;>
  rw [UInt64.lt_iff_toNat_lt] at h1 h2 <;>
  rw [ehl] at h1 <;> rw [ell] at h2 <;>
  simp only [show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl] <;>
  omega

#trjitt_verify_axioms low_high

/-! ## The contract -/

/-- The entry registers are `r1 = ret`, `r2 = a_lo`, `r3 = a_hi`,
`r4 = b_lo`, `r5 = b_hi` and the callee's frame pointer `r10`. -/
structure Pre (cfg : AgaveConfig) (s : VmState) : Prop where
  size : s.regs.size = 11
  ext : s.mem.extRegions = #[]
  low : 16 ≤ (s.getReg 10).toNat
  fits : (s.getReg 1).toNat + 16 ≤ 2 ^ 64
  spill : Writable cfg s.mem (s.getReg 10 - 16) 8 ∧ Writable cfg s.mem (s.getReg 10 - 8) 8
  out : Writable cfg s.mem (s.getReg 1) 8 ∧ Writable cfg s.mem (s.getReg 1 + 8) 8
  apart : Apart (s.getReg 1) 16 (s.getReg 10 - 16) 16

/-- The returned state: the product's words at `ret`, every load apart from
the result and the spill slots unchanged, and the registers the callee
leaves behind. -/
structure Post (cfg : AgaveConfig) (s t : VmState) : Prop where
  shape : t = { s with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames, mem := t.mem }
  regs : ∀ fr, s.frames.back! = fr → t.regs =
    #[high (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5), s.getReg 3, s.getReg 2,
      s.getReg 1, s.getReg 4 * s.getReg 3, s.getReg 5 * s.getReg 2 + s.getReg 4 * s.getReg 3,
      fr.savedR6, fr.savedR7, fr.savedR8, fr.savedR9, fr.savedR10]
  lo : t.mem.loadWithCfg cfg .b8 (s.getReg 1) = some (low (s.getReg 2) (s.getReg 4))
  hi : t.mem.loadWithCfg cfg .b8 (s.getReg 1 + 8) =
    some (high (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5))
  frame : ∀ w b, Apart b w.bytes.toNat (s.getReg 1) 16 → Apart b w.bytes.toNat (s.getReg 10 - 16) 16 →
    t.mem.loadWithCfg cfg w b = s.mem.loadWithCfg cfg w b
  layout : MemLayoutEq s.mem t.mem
  ext : t.mem.extRegions = #[]
  writable : ∀ b len, Writable cfg s.mem b len → Writable cfg t.mem b len
  /-- Concrete spill and result log for callers that resume symbolic execution. -/
  stores : ∃ m1 m2 m3,
    s.mem.storeWithCfg cfg .b8 (s.getReg 10 - 16) (s.getReg 3) = some m1 ∧
    m1.storeWithCfg cfg .b8 (s.getReg 10 - 8) (s.getReg 1) = some m2 ∧
    m2.storeWithCfg cfg .b8 (s.getReg 1) (low (s.getReg 2) (s.getReg 4)) = some m3 ∧
    m3.storeWithCfg cfg .b8 (s.getReg 1 + 8)
      (high (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5)) = some t.mem

/-! ## The run -/

theorem ea_m16 (x : UInt64) : ea x (-16) = x - 16 := by
  rw [UInt64.sub_eq_add_neg]; rfl

theorem ea_m8 (x : UInt64) : ea x (-8) = x - 8 := by
  rw [UInt64.sub_eq_add_neg]; rfl

theorem ea_0 (x : UInt64) : ea x 0 = x := by
  show x + 0 = x
  simp

theorem ea_8 (x : UInt64) : ea x 8 = x + 8 := rfl

local macro "bud" : tactic => `(tactic| first | omega | ((repeat' split) <;> omega))

local macro "alu" hp:ident hb:ident : tactic => `(tactic| ((first
  | refine Runs.step (aluR ($hp _ _ rfl) (live $hb (by bud)) rfl) ?_
  | refine Runs.step (aluI ($hp _ _ rfl) (live $hb (by bud)) rfl) ?_) <;>
  try regs_norm))

/-- `high` with its two carries as free bits. -/
theorem high_eq (a0 a1 b0 b1 : UInt64) (c1 c2 : Bool)
    (h1 : c1 = decide (cross a0 b0 < hi32 b0 * lo32 a0))
    (h2 : c2 = decide (low a0 b0 < lo32 b0 * lo32 a0)) :
    hi32 b0 * hi32 a0 + (b1 * a0 + b0 * a1) +
      ((if c1 = true then 1 else 0) <<< sh ||| cross a0 b0 >>> sh) +
      (if c2 = true then 1 else 0) = high a0 a1 b0 b1 := by
  subst h1 h2
  simp only [decide_eq_true_eq]
  rfl

theorem run {p : VerifiedProgram} {sys : SyscallHandler} (hp : Prog p) (s : VmState)
    (hpc : s.pc = entry) (hfr : 0 < s.frames.size) (pre : Pre p.cfg s) (hb : Budget s 44) :
    Runs p sys s (fun n t => n ≤ 44 ∧ Returned s t ∧ t.cu = s.cu - Int64.ofInt n ∧
      Post p.cfg s t) := by
  have he : St s entry 0 (Regs.ofArray s.regs) s.mem = s := by
    unfold St
    rw [Regs.ofArray_arr pre.size, ← hpc]
    simp
  suffices h : Runs p sys (St s entry 0 (Regs.ofArray s.regs) s.mem)
      (fun n t => n ≤ 44 ∧ Returned s t ∧ t.cu = s.cu - Int64.ofInt n ∧ Post p.cfg s t) by
    rwa [he] at h
  have hx := pre.ext
  dsimp only [Regs.ofArray]
  -- The two spills.
  obtain ⟨m1, h1⟩ := store_some (cfg := p.cfg) (w := .b8) (s.getReg 3)
    (show Writable p.cfg s.mem (ea (s.getReg 10) (-16)) 8 by rw [ea_m16]; exact pre.spill.1)
  have x1 := (store_layout hx h1).2
  obtain ⟨m2, h2⟩ := store_some (cfg := p.cfg) (w := .b8) (s.getReg 1)
    (show Writable p.cfg m1 (ea (s.getReg 10) (-8)) 8 by
      rw [ea_m8]; exact Writable.store hx h1 pre.spill.2)
  have x2 := (store_layout x1 h2).2
  refine Runs.step (store (hp _ _ rfl) (live hb (by bud)) h1) ?_
  refine Runs.step (store (hp _ _ rfl) (live hb (by bud)) h2) ?_
  iterate 17 alu hp hb
  refine Runs.carry (hp _ _ rfl) (hp _ _ rfl) (hp _ _ rfl) hb (by bud) (by regs_norm) (by regs_norm) ?_
  intro c1 hc1
  regs_norm
  iterate 4 alu hp hb
  refine Runs.carry (hp _ _ rfl) (hp _ _ rfl) (hp _ _ rfl) hb (by bud) (by regs_norm) (by regs_norm) ?_
  intro c2 hc2
  regs_norm
  -- Reload the result pointer from its spill slot.
  have l1 : m2.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-8)) = some (s.getReg 1) :=
    Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h2
  refine Runs.step (load (hp _ _ rfl) (live hb (by bud)) l1) ?_
  regs_norm
  obtain ⟨m3, h3⟩ := store_some (cfg := p.cfg) (w := .b8) (low (s.getReg 2) (s.getReg 4))
    (show Writable p.cfg m2 (ea (s.getReg 1) 0) 8 by
      rw [ea_0]; exact Writable.store x1 h2 (Writable.store hx h1 pre.out.1))
  have x3 := (store_layout x2 h3).2
  refine Runs.step (store (hp _ _ rfl) (live hb (by bud)) h3) ?_
  iterate 3 alu hp hb
  -- Reload a_hi: the result store and the second spill are apart from it.
  have l2 : m3.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-16)) = some (s.getReg 3) := by
    rw [load_store_apart x2 h3 ?_, load_store_apart x1 h2 ?_,
      Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h1]
    · have := pre.low
      rw [ea_m8, ea_m16]
      unfold Apart
      show (s.getReg 10 - 8).toNat + 8 ≤ (s.getReg 10 - 16).toNat ∨
        (s.getReg 10 - 16).toNat + 8 ≤ (s.getReg 10 - 8).toNat
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega),
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp
      omega
    · have := pre.apart
      rw [ea_0, ea_m16]
      unfold Apart at this ⊢
      show (s.getReg 1).toNat + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
  refine Runs.step (load (hp _ _ rfl) (live hb (by bud)) l2) ?_
  regs_norm
  iterate 7 alu hp hb
  refine Runs.store (hp _ _ rfl) (live hb (by bud))
    (by rw [ea_8]; exact Writable.store x2 h3 (Writable.store x1 h2 (Writable.store hx h1 pre.out.2))) ?_
  intro m4 h4
  refine Runs.step (exit (hp _ _ rfl) (live hb (by bud)) hfr) ?_
  refine Runs.done ?_
  regs_norm at hc1 hc2 h4
  have hv := high_eq (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5) c1 c2 hc1 hc2
  have h4' : m3.storeWithCfg p.cfg .b8 (s.getReg 1 + 8)
      (high (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5)) = some m4 := by
    rw [← hv]; exact h4
  rw [ea_m16] at h1
  rw [ea_m8] at h2
  rw [ea_0] at h3
  have x4 := (store_layout x3 h4').2
  have f1 := pre.fits
  have f2 := pre.low
  have e8 : (s.getReg 1 + 8).toNat = (s.getReg 1).toNat + 8 := by
    rw [UInt64.toNat_add]; simp; omega
  have e16 : (s.getReg 10 - 16).toNat = (s.getReg 10).toNat - 16 :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  have e8' : (s.getReg 10 - 8).toNat = (s.getReg 10).toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  have b8 : MemWidth.b8.bytes.toNat = 8 := rfl
  refine ⟨by (repeat' split) <;> omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [leave]
    congr 3
    (repeat' split) <;> omega
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, x4, ?_, ⟨m1,m2,m3,h1,h2,h3,h4'⟩⟩
  · intro fr hfr
    subst hfr
    simp only [leave]
    rw [← hv]
    rfl
  · show m4.loadWithCfg p.cfg .b8 (s.getReg 1) = _
    rw [load_store_apart x3 h4' (by unfold Apart; rw [e8, b8]; omega),
      Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h3]
  · exact Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h4'
  · intro w b ha hb
    have hw := (memWidth_bytes_pos w).1
    unfold Apart at ha hb
    show m4.loadWithCfg p.cfg w b = _
    rw [load_store_apart x3 h4' (by unfold Apart; rw [e8, b8]; omega),
      load_store_apart x2 h3 (by unfold Apart; rw [b8]; omega),
      load_store_apart x1 h2 (by unfold Apart; rw [e8', b8]; omega),
      load_store_apart hx h1 (by unfold Apart; rw [e16, b8]; omega)]
  · exact memLayoutEq_trans (store_layout hx h1).1 (memLayoutEq_trans (store_layout x1 h2).1
      (memLayoutEq_trans (store_layout x2 h3).1 (store_layout x3 h4').1))
  · intro b len h
    exact Writable.store x3 h4' (Writable.store x2 h3 (Writable.store x1 h2 (Writable.store hx h1 h)))

/-- One summary for every call of `__multi3`, in any program holding its
slots and for every syscall handler (the callee makes no syscalls). -/
def summary {p : VerifiedProgram} (sys : SyscallHandler) (hp : Prog p) : Summary p sys where
  entry := entry
  pre := Pre p.cfg
  post := Post p.cfg
  bound := 44
  sound := fun s hpc hfr pre hb => by
    obtain ⟨n, t, hr, hn, ret, hcu, post⟩ := run (sys := sys) hp s hpc hfr pre hb
    exact ⟨n, t, hn, hr, ret, hcu, post⟩

/-! ## Every call site of the pinned image -/

/-- The 30 PCs of `call 66264` in the pinned Token-2022 image. -/
def callers : List Nat := [9034, 39339, 41064, 41120, 41241, 41823, 42258, 42310, 43851, 44243,
  45688, 45699, 45931, 45948, 46376, 47923, 51744, 54837, 54849, 57607, 57614, 57621, 58116,
  62557, 64066, 64073, 64160, 64343, 64736, 65205]

def Sites (text : ByteArray) : Prop := (callers.map (·, Insn.callImm entry)).all (check text) = true

instance (text : ByteArray) : Decidable (Sites text) := by unfold Sites; infer_instance

/-- Checked evidence that an ELF holds `__multi3` and its call sites, with
the program verified under the runtime's configuration. -/
structure Certificate (elf : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  code : Code image.text
  sites : Sites image.text

def certify (elf : ByteArray) : Except String (Certificate elf) := do
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if hc : Code image.text then
        if hs : Sites image.text then
          match hp : verifyProgramWithConfig image.version image.text image.entryPc
              (AgaveConfig.forElf image) with
          | .ok p => return ⟨image, p, hl, hv, hp, hc, hs⟩
          | .error _ => throw "sBPF verification failed"
        else throw "relocated text lacks the call sites"
      else throw "relocated text does not hold __multi3"
    else throw "unexpected sBPF version"

variable {elf : ByteArray}

theorem Certificate.decoded (c : Certificate elf) : Decoded c.prog .v0 c.image.text false := by
  have hv := c.verified
  rw [c.version] at hv
  exact (decoded_config _ hv).1

theorem Certificate.holds (c : Certificate elf) : Prog c.prog := Multi3.prog c.decoded c.code

theorem Certificate.target (c : Certificate elf) :
    entry < c.prog.numSlots ∧ c.prog.insns[entry]!.isSome := by
  have h := c.holds entry _ rfl
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- Every one of the 30 call sites steps over the callee with the one
summary: the caller continues at the next PC with its frames and r6 to r10,
and the result words and the frame of `Post` hold. -/
theorem Certificate.call (c : Certificate elf) (sys : SyscallHandler) {st : VmState}
    (site : st.pc ∈ callers) (depth : st.frames.size + 1 < c.prog.cfg.maxCallDepth)
    (pre : Pre c.prog.cfg (enterCall c.prog st entry)) (hb : Budget st 45) :
    ∃ n t, n ≤ 45 ∧ Reaches c.prog sys st n t ∧ t.frames = st.frames ∧ t.pc = st.pc + 1 ∧
      t.getReg 6 = st.getReg 6 ∧ t.getReg 7 = st.getReg 7 ∧ t.getReg 8 = st.getReg 8 ∧
      t.getReg 9 = st.getReg 9 ∧ t.getReg 10 = st.getReg 10 ∧
      t.cu = st.cu - Int64.ofInt n ∧ Post c.prog.cfg (enterCall c.prog st entry) t := by
  have hf : Fetch c.prog st.pc (.callImm entry) :=
    fetches c.decoded c.sites (st.pc, .callImm entry) (List.mem_map_of_mem site)
  exact (summary sys c.holds).call hf ⟨c.target, depth⟩ pre hb

#trjitt_verify_axioms prog
#trjitt_verify_axioms certify
#trjitt_verify_axioms Certificate.call
#trjitt_verify_axioms run
#trjitt_verify_axioms summary
end Trjitt.Decompile.Multi3
