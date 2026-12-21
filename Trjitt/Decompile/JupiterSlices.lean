import Trjitt.Decompile.Multi3

/-!
# Bytecode slices of the pinned Jupiter v6 image

Jupiter v6 is an sBPF v3 image. Its platform fee, route-plan split and
slippage floor all multiply two 64-bit values into 128 bits with the
compiler-builtins routine at PC 262639 (682 call sites), then divide by
10000. This file holds the facts about those slots.

`Mul.summary` proves one statement for every call of the multiplier: the
routine takes `(r2:r1) * (r4:r3)` and returns the low 128 bits in `r1:r0`.
Its two spill slots are the lowest 16 bytes of its own frame. It is the
register-passing variant of the routine summarized in `Multi3`, and its
result is stated with the same `Multi3.low` and `Multi3.high`.

The dividend the fee slice passes on is exact: with zero high words the
128-bit product does not wrap (`Mul.wide`).
-/

namespace Trjitt.Decompile.Jupiter
open Sbpf MemFrame Summary

namespace Mul
open Multi3 (sh lo32 hi32 cross low high low_high high_eq)

abbrev entry : Nat := 262639

/-- The 43 slots, as the reference decoder reads them. -/
def table : List (Nat × Insn) := [
  (262639, .stx .b8 10 2 (-4088)),
  (262640, .alu64Reg .mov 2 1),
  (262641, .alu64Imm .lsh 2 32),
  (262642, .alu64Imm .rsh 2 32),
  (262643, .alu64Reg .mov 7 3),
  (262644, .alu64Imm .lsh 7 32),
  (262645, .alu64Imm .rsh 7 32),
  (262646, .stx .b8 10 1 (-4096)),
  (262647, .alu64Imm .rsh 1 32),
  (262648, .alu64Reg .mov 0 7),
  (262649, .alu64Reg .mul 0 2),
  (262650, .alu64Reg .mul 7 1),
  (262651, .alu64Reg .mov 5 3),
  (262652, .alu64Imm .rsh 5 32),
  (262653, .alu64Reg .mov 6 5),
  (262654, .alu64Reg .mul 6 2),
  (262655, .alu64Reg .mov 9 6),
  (262656, .alu64Reg .add 9 7),
  (262657, .alu64Imm .mov 2 1),
  (262658, .alu64Imm .mov 8 1),
  (262659, .jcc64Reg .lt 9 6 1),
  (262660, .alu64Imm .mov 8 0),
  (262661, .alu64Reg .mov 6 9),
  (262662, .alu64Imm .lsh 6 32),
  (262663, .alu64Reg .mov 7 0),
  (262664, .alu64Reg .add 7 6),
  (262665, .jcc64Reg .lt 7 0 1),
  (262666, .alu64Imm .mov 2 0),
  (262667, .alu64Imm .rsh 9 32),
  (262668, .alu64Imm .lsh 8 32),
  (262669, .alu64Reg .or 8 9),
  (262670, .ldx .b8 0 10 (-4088)),
  (262671, .alu64Reg .mul 3 0),
  (262672, .ldx .b8 0 10 (-4096)),
  (262673, .alu64Reg .mul 4 0),
  (262674, .alu64Reg .add 4 3),
  (262675, .alu64Reg .mul 5 1),
  (262676, .alu64Reg .add 5 4),
  (262677, .alu64Reg .add 5 8),
  (262678, .alu64Reg .add 5 2),
  (262679, .alu64Reg .mov 0 7),
  (262680, .alu64Reg .mov 1 5),
  (262681, .exit)]

/-- The program holds the table. -/
def Prog (p : VerifiedProgram) : Prop := ∀ pc i, List.lookup pc table = some i → Fetch p pc i

def check (text : ByteArray) (x : Nat × Insn) : Bool :=
  match readRawWord text x.1 with
  | some w => w.opc != 0 && decide ((decodeAtWithMode .v3 text x.1 true).toOption = some x.2)
  | none => false

/-- The relocated text decodes to the table. Decidable, and checked per ELF. -/
def Code (text : ByteArray) : Prop := table.all (check text) = true

instance (text : ByteArray) : Decidable (Code text) := by unfold Code; infer_instance

theorem fetches {p : VerifiedProgram} {text : ByteArray} (hd : Decoded p .v3 text true)
    {l : List (Nat × Insn)} (hc : l.all (check text) = true) : ∀ x ∈ l, Fetch p x.1 x.2 := by
  intro ⟨pc, i⟩ hm
  have hk := List.all_eq_true.mp hc _ hm
  unfold check at hk
  dsimp only at hk ⊢
  split at hk
  · rename_i w hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk
    obtain ⟨hn, hdec⟩ := hk
    have : decodeAtWithMode .v3 text pc true = .ok i := by
      cases e : decodeAtWithMode .v3 text pc true <;> simp_all [Except.toOption]
    exact hd.fetch hw hn this
  · cases hk

theorem prog {p : VerifiedProgram} {text : ByteArray} (hd : Decoded p .v3 text true)
    (hc : Code text) : Prog p :=
  fun _ _ h => fetches hd hc _ (Multi3.lookup_mem h)

/-! ## The contract -/

/-- The entry registers are `r1 = a_lo`, `r2 = a_hi`, `r3 = b_lo`,
`r4 = b_hi`. The callee spills `a_lo` and `a_hi` to the lowest two words of
its own 4096-byte frame. -/
structure Pre (cfg : AgaveConfig) (s : VmState) : Prop where
  size : s.regs.size = 11
  ext : s.mem.extRegions = #[]
  low : 4096 ≤ (s.getReg 10).toNat
  spill : Writable cfg s.mem (s.getReg 10 - 4096) 8 ∧ Writable cfg s.mem (s.getReg 10 - 4088) 8

/-- The returned state: the product's words in `r0` and `r1`, and every
load apart from the two spill slots unchanged. -/
structure Post (cfg : AgaveConfig) (s t : VmState) : Prop where
  shape : t = { s with pc := t.pc, cu := t.cu, regs := t.regs, frames := t.frames, mem := t.mem }
  r0 : t.getReg 0 = low (s.getReg 1) (s.getReg 3)
  r1 : t.getReg 1 = high (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4)
  frame : ∀ w b, Apart b w.bytes.toNat (s.getReg 10 - 4096) 16 →
    t.mem.loadWithCfg cfg w b = s.mem.loadWithCfg cfg w b
  layout : MemLayoutEq s.mem t.mem
  ext : t.mem.extRegions = #[]
  writable : ∀ b len, Writable cfg s.mem b len → Writable cfg t.mem b len

/-- The returned registers hold the low 128 bits of the product. -/
theorem Post.product {cfg : AgaveConfig} {s t : VmState} (h : Post cfg s t) :
    (t.getReg 0).toNat + 2 ^ 64 * (t.getReg 1).toNat =
      (((s.getReg 1).toNat + 2 ^ 64 * (s.getReg 2).toNat) *
        ((s.getReg 3).toNat + 2 ^ 64 * (s.getReg 4).toNat)) % 2 ^ 128 := by
  rw [h.r0, h.r1]
  exact low_high _ _ _ _

/-- With zero high words the product is exact. This is every fee, split and
slippage call: a 64-bit amount times a 16-bit rate. -/
theorem wide (a b : UInt64) :
    (low a b).toNat + 2 ^ 64 * (high a 0 b 0).toNat = a.toNat * b.toNat := by
  have h := low_high a 0 b 0
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hlt : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at h
  rw [h, Nat.mod_eq_of_lt hlt]

/-! ## The run -/

theorem ea_m4088 (x : UInt64) : ea x (-4088) = x - 4088 := by
  rw [UInt64.sub_eq_add_neg]; rfl

theorem ea_m4096 (x : UInt64) : ea x (-4096) = x - 4096 := by
  rw [UInt64.sub_eq_add_neg]; rfl

variable {p : VerifiedProgram} {sys : SyscallHandler}

/-- The second carry: `r2` already holds 1, and `jlt a, b, +1; mov r2, 0`
leaves `r2 = (a < b)` after one or two instructions. -/
theorem carryTail {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {a b : Reg} {N : Nat}
    (h2 : Fetch p pc (.jcc64Reg .lt a b 1)) (h3 : Fetch p (pc + 1) (.alu64Imm .mov 2 0))
    (hb : Budget s N) (hk : k + 2 ≤ N) (h1 : R.r2 = 1) :
    Reaches p sys (St s pc k R m) (if R.get a.toNat < R.get b.toNat then 1 else 2)
      (St s (pc + 2) (k + if R.get a.toNat < R.get b.toNat then 1 else 2)
        (R.set 2 (if R.get a.toNat < R.get b.toNat then 1 else 0)) m) := by
  have e2 := branchR (sys := sys) (R := R) (m := m) (k := k) h2 (live hb (by omega))
  by_cases hc : R.get a.toNat < R.get b.toNat
  · have hj : evalJcc64 .lt (R.get a.toNat) (R.get b.toNat) = true := by simp [evalJcc64, hc]
    have ht : jumpTargetPc pc 1 = pc + 2 := by
      unfold jumpTargetPc
      rw [show (1 : Int16).toInt = 1 from rfl]
      omega
    rw [hj, ite_eq_left rfl, ht] at e2
    have hR : R.set 2 1 = R := by
      rw [Regs.set_2, ← h1]
    simp only [hc, ite_true]
    rw [hR]
    exact Reaches.cons e2 (Reaches.refl _)
  · have hj : evalJcc64 .lt (R.get a.toNat) (R.get b.toNat) = false := by simp [evalJcc64, hc]
    rw [hj] at e2
    have e3 := aluI (sys := sys) (R := R) (m := m) (k := k + 1) (v := 0) h3
      (live hb (by omega)) rfl
    simp only [hc, ite_false]
    exact Reaches.cons e2 (Reaches.cons e3 (Reaches.refl _))

theorem Runs.carryTail {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {a b : Reg} {N : Nat}
    {Q : Nat → VmState → Prop}
    (h2 : Fetch p pc (.jcc64Reg .lt a b 1)) (h3 : Fetch p (pc + 1) (.alu64Imm .mov 2 0))
    (hb : Budget s N) (hk : k + 2 ≤ N) (h1 : R.r2 = 1)
    (rest : ∀ c : Bool, c = decide (R.get a.toNat < R.get b.toNat) →
      Runs p sys (St s (pc + 2) (k + if c then 1 else 2) (R.set 2 (if c then 1 else 0)) m)
        (fun n u => Q ((if c then 1 else 2) + n) u)) :
    Runs p sys (St s pc k R m) Q := by
  have e := Mul.carryTail (sys := sys) (m := m) h2 h3 hb hk h1
  have r := rest _ rfl
  simp only [decide_eq_true_eq] at r
  exact Runs.seq e r

local macro "bud" : tactic => `(tactic| first | omega | ((repeat' split) <;> omega))

local macro "alu" hp:ident hb:ident : tactic => `(tactic| ((first
  | refine Runs.step (aluR ($hp _ _ rfl) (live $hb (by bud)) rfl) ?_
  | refine Runs.step (aluI ($hp _ _ rfl) (live $hb (by bud)) rfl) ?_) <;>
  try regs_norm))

theorem run (hp : Prog p) (s : VmState)
    (hpc : s.pc = entry) (hfr : 0 < s.frames.size) (pre : Pre p.cfg s) (hb : Budget s 43) :
    Runs p sys s (fun n t => n ≤ 43 ∧ Returned s t ∧ t.cu = s.cu - Int64.ofInt n ∧
      Post p.cfg s t) := by
  have he : St s entry 0 (Regs.ofArray s.regs) s.mem = s := by
    unfold St
    rw [Regs.ofArray_arr pre.size, ← hpc]
    simp
  suffices h : Runs p sys (St s entry 0 (Regs.ofArray s.regs) s.mem)
      (fun n t => n ≤ 43 ∧ Returned s t ∧ t.cu = s.cu - Int64.ofInt n ∧ Post p.cfg s t) by
    rwa [he] at h
  have hx := pre.ext
  dsimp only [Regs.ofArray]
  -- The two spills.
  obtain ⟨m1, h1⟩ := store_some (cfg := p.cfg) (w := .b8) (s.getReg 2)
    (show Writable p.cfg s.mem (ea (s.getReg 10) (-4088)) 8 by rw [ea_m4088]; exact pre.spill.2)
  have x1 := (store_layout hx h1).2
  obtain ⟨m2, h2⟩ := store_some (cfg := p.cfg) (w := .b8) (s.getReg 1)
    (show Writable p.cfg m1 (ea (s.getReg 10) (-4096)) 8 by
      rw [ea_m4096]; exact Writable.store hx h1 pre.spill.1)
  have x2 := (store_layout x1 h2).2
  refine Runs.step (store (hp _ _ rfl) (live hb (by bud)) h1) ?_
  iterate 6 alu hp hb
  refine Runs.step (store (hp _ _ rfl) (live hb (by bud)) h2) ?_
  iterate 11 alu hp hb
  refine Summary.Runs.carry (hp _ _ rfl) (hp _ _ rfl) (hp _ _ rfl) hb (by bud) (by regs_norm)
    (by regs_norm) ?_
  intro c1 hc1
  regs_norm
  iterate 4 alu hp hb
  refine Runs.carryTail (hp _ _ rfl) (hp _ _ rfl) hb (by bud) rfl ?_
  intro c2 hc2
  regs_norm
  iterate 3 alu hp hb
  -- Reload a_hi: the second spill is apart from it.
  have f2 := pre.low
  have e96 : (s.getReg 10 - 4096).toNat = (s.getReg 10).toNat - 4096 :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  have e88 : (s.getReg 10 - 4088).toNat = (s.getReg 10).toNat - 4088 :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  have b8 : MemWidth.b8.bytes.toNat = 8 := rfl
  have l1 : m2.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-4088)) = some (s.getReg 2) := by
    rw [load_store_apart x1 h2 ?_, Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h1]
    rw [ea_m4088, ea_m4096]
    unfold Apart
    rw [e96, e88, b8]
    omega
  refine Runs.step (load (hp _ _ rfl) (live hb (by bud)) l1) ?_
  regs_norm
  alu hp hb
  have l2 : m2.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-4096)) = some (s.getReg 1) :=
    Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ h2
  refine Runs.step (load (hp _ _ rfl) (live hb (by bud)) l2) ?_
  regs_norm
  iterate 8 alu hp hb
  refine Runs.step (exit (hp _ _ rfl) (live hb (by bud)) hfr) ?_
  refine Runs.done ?_
  regs_norm at hc1 hc2
  have hv := high_eq (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) c1 c2 hc1 hc2
  rw [ea_m4088] at h1
  rw [ea_m4096] at h2
  refine ⟨by (repeat' split) <;> omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [leave]
    congr 3
    (repeat' split) <;> omega
  refine ⟨rfl, rfl, ?_, ?_, ?_, x2, ?_⟩
  · simp only [leave]
    rw [← hv]
    rfl
  · intro w b ha
    have hw := (memWidth_bytes_pos w).1
    unfold Apart at ha
    show m2.loadWithCfg p.cfg w b = _
    rw [load_store_apart x1 h2 (by unfold Apart; rw [e96, b8]; omega),
      load_store_apart hx h1 (by unfold Apart; rw [e88, b8]; omega)]
  · exact memLayoutEq_trans (store_layout hx h1).1 (store_layout x1 h2).1
  · intro b len h
    exact Writable.store x1 h2 (Writable.store hx h1 h)

/-- One summary for every call of the multiplier, in any program holding
its slots and for every syscall handler (the callee makes no syscalls). -/
def summary (sys : SyscallHandler) (hp : Prog p) : Summary p sys where
  entry := entry
  pre := Pre p.cfg
  post := Post p.cfg
  bound := 43
  sound := fun s hpc hfr pre hb => by
    obtain ⟨n, t, hr, hn, ret, hcu, post⟩ := run (sys := sys) hp s hpc hfr pre hb
    exact ⟨n, t, hn, hr, ret, hcu, post⟩

/-! ## The fee, split and slippage call sites of the pinned image -/

/-- PCs of `call 262639` whose product is next divided by 10000:
404 is the output-side platform fee of `shared_accounts_route`, 106999 the
input-side fee, 29870 the route-plan split of the percent executor and
106930 the slippage floor. -/
def callers : List Nat := [404, 29870, 106930, 106999]

def Sites (text : ByteArray) : Prop := (callers.map (·, Insn.callImm entry)).all (check text) = true

instance (text : ByteArray) : Decidable (Sites text) := by unfold Sites; infer_instance

/-- Checked evidence that an ELF holds the multiplier and these call sites,
with the program verified under the runtime's configuration. -/
structure Certificate (elf : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v3
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  code : Code image.text
  sites : Sites image.text

def certify (elf : ByteArray) : Except String (Certificate elf) := do
  match hl : parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v3 then
      if hc : Code image.text then
        if hs : Sites image.text then
          match hp : verifyProgramWithConfig image.version image.text image.entryPc
              (AgaveConfig.forElf image) with
          | .ok p => return ⟨image, p, hl, hv, hp, hc, hs⟩
          | .error _ => throw "sBPF verification failed"
        else throw "relocated text lacks the call sites"
      else throw "relocated text does not hold the multiplier"
    else throw "unexpected sBPF version"

variable {elf : ByteArray}

theorem Certificate.decoded (c : Certificate elf) : Decoded c.prog .v3 c.image.text true := by
  have hv := c.verified
  rw [c.version] at hv
  exact (decoded_config _ hv).1

theorem Certificate.holds (c : Certificate elf) : Prog c.prog := Mul.prog c.decoded c.code

theorem Certificate.target (c : Certificate elf) :
    entry < c.prog.numSlots ∧ c.prog.insns[entry]!.isSome := by
  have h := c.holds entry _ rfl
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- Each listed call site steps over the multiplier with the one summary:
the caller continues at the next PC with its frames and r6 to r10, and `r1:r0`
hold the product of the two argument pairs. -/
theorem Certificate.call (c : Certificate elf) (sys : SyscallHandler) {st : VmState}
    (site : st.pc ∈ callers) (depth : st.frames.size + 1 < c.prog.cfg.maxCallDepth)
    (pre : Pre c.prog.cfg (enterCall c.prog st entry)) (hb : Budget st 44) :
    ∃ n t, n ≤ 44 ∧ Reaches c.prog sys st n t ∧ t.frames = st.frames ∧ t.pc = st.pc + 1 ∧
      t.getReg 6 = st.getReg 6 ∧ t.getReg 7 = st.getReg 7 ∧ t.getReg 8 = st.getReg 8 ∧
      t.getReg 9 = st.getReg 9 ∧ t.getReg 10 = st.getReg 10 ∧
      t.cu = st.cu - Int64.ofInt n ∧ Post c.prog.cfg (enterCall c.prog st entry) t := by
  have hf : Fetch c.prog st.pc (.callImm entry) :=
    fetches c.decoded c.sites (st.pc, .callImm entry) (List.mem_map_of_mem site)
  exact (summary sys c.holds).call hf ⟨c.target, depth⟩ pre hb

#trjitt_verify_axioms wide
#trjitt_verify_axioms prog
#trjitt_verify_axioms run
#trjitt_verify_axioms summary
#trjitt_verify_axioms certify
#trjitt_verify_axioms Certificate.call
end Mul

/-! ## Branches inside a run -/

section
variable {p : VerifiedProgram} {sys : SyscallHandler}

/-- A register comparison inside a run: one continuation per outcome. -/
theorem Runs.branch {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem} {c : JmpCond}
    {d a : Reg} {off : Int16} {Q : Nat → VmState → Prop}
    (hf : Fetch p pc (.jcc64Reg c d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (taken : evalJcc64 c (R.get d.toNat) (R.get a.toNat) = true →
      Runs p sys (St s (jumpTargetPc pc off) (k + 1) R m) (fun n u => Q (n + 1) u))
    (fall : evalJcc64 c (R.get d.toNat) (R.get a.toNat) = false →
      Runs p sys (St s (pc + 1) (k + 1) R m) (fun n u => Q (n + 1) u)) :
    Runs p sys (St s pc k R m) Q := by
  have e := branchR (sys := sys) (R := R) (m := m) (k := k) hf hl
  cases hj : evalJcc64 c (R.get d.toNat) (R.get a.toNat) with
  | true =>
    rw [hj, ite_eq_left rfl] at e
    exact Runs.step e (taken hj)
  | false =>
    rw [hj, ite_eq_right Bool.false_ne_true] at e
    exact Runs.step e (fall hj)

theorem lt_of_eval {a b : UInt64} (h : evalJcc64 .lt a b = true) : a.toNat < b.toNat := by
  have : a < b := by simpa [evalJcc64] using h
  exact UInt64.lt_iff_toNat_lt.mp this

theorem ge_of_eval {a b : UInt64} (h : evalJcc64 .lt a b = false) : b.toNat ≤ a.toNat := by
  have : ¬a < b := by simpa [evalJcc64] using h
  have := mt UInt64.lt_iff_toNat_lt.mpr this
  omega

theorem le_of_evalGe {a b : UInt64} (h : evalJcc64 .ge a b = true) : b.toNat ≤ a.toNat := by
  have : a ≥ b := by simpa [evalJcc64] using h
  exact UInt64.le_iff_toNat_le.mp this

theorem lt_of_evalGe {a b : UInt64} (h : evalJcc64 .ge a b = false) : a.toNat < b.toNat := by
  have : ¬a ≥ b := by simpa [evalJcc64] using h
  have := mt UInt64.le_iff_toNat_le.mpr this
  omega

end

/-! ## The measured deltas of a swap leg

Each per-venue swap wrapper reads the source and destination token balances
before and after the venue's CPI, then runs the two blocks below. The first
is three guards; the second subtracts. Between them (44 or 45 slots in the
instances listed) the wrapper copies keys and calls `memcpy`, so the two
blocks are separate theorems. `Guard` and `Delta` are parametric in the
block PCs and stack offsets, which differ between wrapper instances. -/

namespace Swap

/-- The guard block at `g`: `r9 = pre_src`, `r6 = post_src`, `r7 = pre_dst`,
`[r10 + inOff] = in_amount`, `[r10 + postOff] = post_dst`. -/
structure Guard (p : VerifiedProgram) (g : Nat) (inOff postOff : Int16) : Prop where
  i0 : Fetch p g (.alu64Reg .mov 2 9)
  i1 : Fetch p (g + 1) (.ldx .b8 1 10 inOff)
  i2 : Fetch p (g + 2) (.alu64Reg .sub 2 1)
  i3 : Fetch p (g + 3) (.alu64Imm .mov 1 6002)
  i4 : Fetch p (g + 4) (.alu64Imm .mov 0 0)
  i5 : Fetch p (g + 5) (.jcc64Reg .lt 6 2 (-11))
  i6 : Fetch p (g + 6) (.jcc64Reg .lt 9 6 (-12))
  i7 : Fetch p (g + 7) (.ldx .b8 2 10 postOff)
  i8 : Fetch p (g + 8) (.alu64Reg .mov 3 7)
  i9 : Fetch p (g + 9) (.alu64Reg .mov 7 2)
  i10 : Fetch p (g + 10) (.jcc64Reg .lt 7 3 (-16))

/-- The subtract block at `d`: `r9 = pre_src`, `r6 = post_src`,
`r7 = post_dst`, `[r10 + preOff] = pre_dst`. -/
structure Delta (p : VerifiedProgram) (d : Nat) (preOff : Int16) : Prop where
  i0 : Fetch p d (.alu64Reg .sub 9 6)
  i1 : Fetch p (d + 1) (.ldx .b8 1 10 preOff)
  i2 : Fetch p (d + 2) (.alu64Reg .sub 7 1)

/-- What the three guards establish: the venue took at most `inAmt` from the
source, did not add to it, and did not take from the destination. -/
def Measured (preSrc postSrc preDst postDst inAmt : UInt64) : Prop :=
  preSrc.toNat ≤ postSrc.toNat + inAmt.toNat ∧ postSrc.toNat ≤ preSrc.toNat ∧
    preDst.toNat ≤ postDst.toNat

variable {p : VerifiedProgram} {sys : SyscallHandler}

theorem target (g k : Nat) (off : Int16) (h5 : 5 ≤ g) (ho : (k : Int) + 1 + off.toInt = -5) :
    jumpTargetPc (g + k) off = g - 5 := by
  unfold jumpTargetPc
  omega

/-- The guard block. From its entry with `in_amount ≤ pre_src` (the wrapper
checks that before the CPI), execution reaches either the error exit `g - 5`
with `r1 = 6002` and the guards violated, or the fall-through `g + 11` with
the guards established, `r7 = post_dst`, and `r6`, `r8`, `r9`, `r10` kept.
Memory and frames are untouched. -/
theorem guard_run {g : Nat} {inOff postOff : Int16} (hg : Guard p g inOff postOff)
    (s : VmState) (hpc : s.pc = g) (h5 : 5 ≤ g) (hsz : s.regs.size = 11) (hb : Budget s 11)
    {inAmt postDst : UInt64}
    (hin : s.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) inOff) = some inAmt)
    (hpd : s.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) postOff) = some postDst)
    (hle : inAmt ≤ s.getReg 9) :
    Runs p sys s (fun n t => n ≤ 11 ∧ t.cu = s.cu - Int64.ofInt n ∧ t.mem = s.mem ∧
      t.frames = s.frames ∧
      ((t.pc = g - 5 ∧ t.getReg 1 = 6002 ∧ t.getReg 0 = 0 ∧
          ¬Measured (s.getReg 9) (s.getReg 6) (s.getReg 7) postDst inAmt) ∨
       (t.pc = g + 11 ∧ Measured (s.getReg 9) (s.getReg 6) (s.getReg 7) postDst inAmt ∧
          t.getReg 9 = s.getReg 9 ∧ t.getReg 6 = s.getReg 6 ∧ t.getReg 7 = postDst ∧
          t.getReg 8 = s.getReg 8 ∧ t.getReg 10 = s.getReg 10))) := by
  have he : St s g 0 (Regs.ofArray s.regs) s.mem = s := by
    unfold St
    rw [Regs.ofArray_arr hsz, ← hpc]
    simp
  suffices h : Runs p sys (St s g 0 (Regs.ofArray s.regs) s.mem) (fun n t => n ≤ 11 ∧
      t.cu = s.cu - Int64.ofInt n ∧ t.mem = s.mem ∧ t.frames = s.frames ∧
      ((t.pc = g - 5 ∧ t.getReg 1 = 6002 ∧ t.getReg 0 = 0 ∧
          ¬Measured (s.getReg 9) (s.getReg 6) (s.getReg 7) postDst inAmt) ∨
       (t.pc = g + 11 ∧ Measured (s.getReg 9) (s.getReg 6) (s.getReg 7) postDst inAmt ∧
          t.getReg 9 = s.getReg 9 ∧ t.getReg 6 = s.getReg 6 ∧ t.getReg 7 = postDst ∧
          t.getReg 8 = s.getReg 8 ∧ t.getReg 10 = s.getReg 10))) by
    rwa [he] at h
  have h9 : (s.getReg 9 - inAmt).toNat = (s.getReg 9).toNat - inAmt.toNat :=
    UInt64.toNat_sub_of_le _ _ hle
  have hle' := UInt64.le_iff_toNat_le.mp hle
  dsimp only [Regs.ofArray]
  refine Runs.step (aluR hg.i0 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.step (load hg.i1 (live hb (by omega)) hin) ?_
  regs_norm
  refine Runs.step (aluR hg.i2 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.step (aluI hg.i3 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.step (aluI hg.i4 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.branch hg.i5 (live hb (by omega)) ?_ ?_
  · intro h
    have h1 : (s.getReg 6).toNat < (s.getReg 9 - inAmt).toNat := lt_of_eval h
    refine Runs.done ⟨by omega, rfl, rfl, rfl, Or.inl ⟨(show jumpTargetPc (g + 5) (-11) = g - 5 from target g 5 (-11) h5 (by decide)), rfl, rfl, ?_⟩⟩
    intro ⟨a, _, _⟩
    omega
  intro h
  have h1 : (s.getReg 9 - inAmt).toNat ≤ (s.getReg 6).toNat := ge_of_eval h
  refine Runs.branch hg.i6 (live hb (by omega)) ?_ ?_
  · intro h
    have h2 : (s.getReg 9).toNat < (s.getReg 6).toNat := lt_of_eval h
    refine Runs.done ⟨by omega, rfl, rfl, rfl, Or.inl ⟨(show jumpTargetPc (g + 6) (-12) = g - 5 from target g 6 (-12) h5 (by decide)), rfl, rfl, ?_⟩⟩
    intro ⟨_, a, _⟩
    omega
  intro h
  have h2 : (s.getReg 6).toNat ≤ (s.getReg 9).toNat := ge_of_eval h
  refine Runs.step (load hg.i7 (live hb (by omega)) hpd) ?_
  regs_norm
  refine Runs.step (aluR hg.i8 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.step (aluR hg.i9 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.branch hg.i10 (live hb (by omega)) ?_ ?_
  · intro h
    have h3 : postDst.toNat < (s.getReg 7).toNat := lt_of_eval h
    refine Runs.done ⟨by omega, rfl, rfl, rfl, Or.inl ⟨(show jumpTargetPc (g + 10) (-16) = g - 5 from target g 10 (-16) h5 (by decide)), rfl, rfl, ?_⟩⟩
    intro ⟨_, _, a⟩
    omega
  intro h
  have h3 : (s.getReg 7).toNat ≤ postDst.toNat := ge_of_eval h
  exact Runs.done ⟨by omega, rfl, rfl, rfl, Or.inr ⟨rfl, ⟨by omega, h2, h3⟩, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The subtract block. With `post_src ≤ pre_src` and `pre_dst ≤ post_dst`
(the fall-through of `guard_run`), three instructions leave
`r9 = in_used = pre_src - post_src` and `r7 = out = post_dst - pre_dst`,
neither wrapped. Memory and frames are untouched. -/
theorem delta_run {d : Nat} {preOff : Int16} (hd : Delta p d preOff)
    (s : VmState) (hpc : s.pc = d) (hsz : s.regs.size = 11) (hb : Budget s 3)
    {preDst : UInt64}
    (hpre : s.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) preOff) = some preDst)
    (hsrc : (s.getReg 6).toNat ≤ (s.getReg 9).toNat)
    (hdst : preDst.toNat ≤ (s.getReg 7).toNat) :
    Runs p sys s (fun n t => n = 3 ∧ t.cu = s.cu - Int64.ofInt n ∧ t.mem = s.mem ∧
      t.frames = s.frames ∧ t.pc = d + 3 ∧
      t.getReg 9 = s.getReg 9 - s.getReg 6 ∧ t.getReg 7 = s.getReg 7 - preDst ∧
      (s.getReg 9).toNat = (s.getReg 6).toNat + (t.getReg 9).toNat ∧
      (s.getReg 7).toNat = preDst.toNat + (t.getReg 7).toNat ∧
      t.getReg 6 = s.getReg 6 ∧ t.getReg 8 = s.getReg 8 ∧ t.getReg 10 = s.getReg 10) := by
  have he : St s d 0 (Regs.ofArray s.regs) s.mem = s := by
    unfold St
    rw [Regs.ofArray_arr hsz, ← hpc]
    simp
  suffices h : Runs p sys (St s d 0 (Regs.ofArray s.regs) s.mem) (fun n t => n = 3 ∧
      t.cu = s.cu - Int64.ofInt n ∧ t.mem = s.mem ∧
      t.frames = s.frames ∧ t.pc = d + 3 ∧
      t.getReg 9 = s.getReg 9 - s.getReg 6 ∧ t.getReg 7 = s.getReg 7 - preDst ∧
      (s.getReg 9).toNat = (s.getReg 6).toNat + (t.getReg 9).toNat ∧
      (s.getReg 7).toNat = preDst.toNat + (t.getReg 7).toNat ∧
      t.getReg 6 = s.getReg 6 ∧ t.getReg 8 = s.getReg 8 ∧ t.getReg 10 = s.getReg 10) by
    rwa [he] at h
  have e1 : (s.getReg 9 - s.getReg 6).toNat = (s.getReg 9).toNat - (s.getReg 6).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsrc)
  have e2 : (s.getReg 7 - preDst).toNat = (s.getReg 7).toNat - preDst.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hdst)
  dsimp only [Regs.ofArray]
  refine Runs.step (aluR hd.i0 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.step (load hd.i1 (live hb (by omega)) hpre) ?_
  regs_norm
  refine Runs.step (aluR hd.i2 (live hb (by omega)) rfl) ?_
  regs_norm
  refine Runs.done ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · show (s.getReg 9).toNat = (s.getReg 6).toNat + (s.getReg 9 - s.getReg 6).toNat
    omega
  · show (s.getReg 7).toNat = preDst.toNat + (s.getReg 7 - preDst).toNat
    omega

/-- The two blocks together, as arithmetic: under the guards the measured
input is at most the request and both balances move by exactly the deltas. -/
theorem measured {preSrc postSrc preDst postDst inAmt : UInt64}
    (h : Measured preSrc postSrc preDst postDst inAmt) :
    (preSrc - postSrc).toNat ≤ inAmt.toNat ∧
    preSrc.toNat = postSrc.toNat + (preSrc - postSrc).toNat ∧
    postDst.toNat = preDst.toNat + (postDst - preDst).toNat := by
  obtain ⟨a, b, c⟩ := h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr b),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c)]
  omega

/-- The 14 slots of one wrapper instance. -/
def rows (g : Nat) (inOff postOff : Int16) (d : Nat) (preOff : Int16) : List (Nat × Insn) := [
  (g, .alu64Reg .mov 2 9), (g + 1, .ldx .b8 1 10 inOff), (g + 2, .alu64Reg .sub 2 1),
  (g + 3, .alu64Imm .mov 1 6002), (g + 4, .alu64Imm .mov 0 0),
  (g + 5, .jcc64Reg .lt 6 2 (-11)), (g + 6, .jcc64Reg .lt 9 6 (-12)),
  (g + 7, .ldx .b8 2 10 postOff), (g + 8, .alu64Reg .mov 3 7), (g + 9, .alu64Reg .mov 7 2),
  (g + 10, .jcc64Reg .lt 7 3 (-16)),
  (d, .alu64Reg .sub 9 6), (d + 1, .ldx .b8 1 10 preOff), (d + 2, .alu64Reg .sub 7 1)]

theorem holds {text : ByteArray} (hdec : Decoded p .v3 text true) {g d : Nat}
    {inOff postOff preOff : Int16}
    (hc : (rows g inOff postOff d preOff).all (Mul.check text) = true) :
    Guard p g inOff postOff ∧ Delta p d preOff := by
  have f := Mul.fetches hdec hc
  exact ⟨⟨f (_, _) (by simp [rows]), f (_, _) (by simp [rows]), f (_, _) (by simp [rows]),
    f (_, _) (by simp [rows]), f (_, _) (by simp [rows]), f (_, _) (by simp [rows]),
    f (_, _) (by simp [rows]), f (_, _) (by simp [rows]), f (_, _) (by simp [rows]),
    f (_, _) (by simp [rows]), f (_, _) (by simp [rows])⟩,
    ⟨f (_, _) (by simp [rows]), f (_, _) (by simp [rows]), f (_, _) (by simp [rows])⟩⟩

/-- Wrapper instances of the pinned image with this exact shape, as
`(g, inOff, postOff, d, preOff)`. The first is the block at PC 7191. The
image has 204 wrappers; the other 131 allocate registers differently. -/
def instances : List (Nat × Int16 × Int16 × Nat × Int16) := [
  (3233, -3392, -4056, 3289, -3392), (3450, -3392, -4056, 3505, -3336), (4112, -3392, -4056, 4167, -3336),
  (4329, -3392, -4056, 4384, -3336), (4549, -3392, -4056, 4604, -3336), (5207, -3392, -4056, 5262, -3336),
  (5427, -3392, -4056, 5482, -3336), (5895, -3392, -4056, 5950, -3336), (6111, -3392, -4056, 6166, -3336),
  (6327, -3392, -4056, 6382, -3336), (6543, -3392, -4056, 6598, -3336), (6759, -3392, -4056, 6814, -3336),
  (6975, -3392, -4056, 7030, -3336), (7191, -3360, -4056, 7246, -3304), (7407, -3392, -4056, 7462, -3336),
  (7623, -3392, -4056, 7678, -3336), (7839, -3392, -4056, 7894, -3336), (8055, -3392, -4056, 8110, -3336),
  (8271, -3392, -4056, 8326, -3336), (8487, -3392, -4056, 8542, -3336), (8703, -3392, -4056, 8758, -3336),
  (8919, -3392, -4056, 8974, -3336), (9594, -3392, -4056, 9650, -3392), (9815, -3392, -4056, 9870, -3336),
  (10254, -3392, -4056, 10309, -3336), (11355, -3392, -4056, 11410, -3336), (11572, -3392, -4056, 11627, -3336),
  (11789, -3360, -4056, 11844, -3304), (12006, -3360, -4056, 12061, -3304), (12223, -3392, -4056, 12278, -3336),
  (12440, -3392, -4056, 12495, -3336), (13572, -3392, -4056, 13627, -3336), (14006, -3392, -4056, 14061, -3336),
  (14443, -3392, -4056, 14498, -3336), (14659, -3392, -4056, 14714, -3336), (14879, -3392, -4056, 14934, -3336),
  (15324, -3392, -4056, 15379, -3336), (15751, -3392, -4056, 15807, -3392), (15969, -3392, -4056, 16024, -3336),
  (16186, -3392, -4056, 16241, -3336), (16403, -3392, -4056, 16458, -3336), (17292, -3392, -4056, 17347, -3336),
  (17509, -3392, -4056, 17564, -3336), (17726, -3392, -4056, 17781, -3336), (17946, -3392, -4056, 18001, -3336),
  (18163, -3392, -4056, 18218, -3336), (18383, -3392, -4056, 18438, -3336), (18600, -3392, -4056, 18655, -3336),
  (18817, -3392, -4056, 18872, -3336), (19037, -3392, -4056, 19092, -3336), (19254, -3392, -4056, 19309, -3336),
  (19471, -3392, -4056, 19526, -3336), (20595, -3392, -4056, 20650, -3336), (20812, -3392, -4056, 20867, -3336),
  (21249, -3392, -4056, 21304, -3336), (21940, -3392, -4056, 21995, -3336), (22157, -3392, -4056, 22212, -3336),
  (22374, -3392, -4056, 22429, -3336), (22591, -3392, -4056, 22646, -3336), (22808, -3392, -4056, 22863, -3336),
  (23024, -3392, -4056, 23079, -3336), (23241, -3392, -4056, 23296, -3336), (23458, -3392, -4056, 23513, -3336),
  (23671, -3392, -4056, 23727, -3392), (23892, -3392, -4056, 23947, -3336), (24112, -3392, -4056, 24167, -3336),
  (25754, -3392, -4056, 25809, -3336), (26214, -3392, -4056, 26269, -3336), (26656, -3392, -4056, 26711, -3336),
  (26875, -3392, -4056, 26930, -3336), (27092, -3392, -4056, 27147, -3336), (28208, -3392, -4056, 28263, -3336),
  (28425, -3392, -4056, 28480, -3336)]

def Sites (text : ByteArray) : Prop :=
  instances.all (fun x => (rows x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).all (Mul.check text)) = true

instance (text : ByteArray) : Decidable (Sites text) := by unfold Sites; infer_instance

theorem sites {text : ByteArray} (hdec : Decoded p .v3 text true) (h : Sites text) :
    ∀ x ∈ instances, Guard p x.1 x.2.1 x.2.2.1 ∧ Delta p x.2.2.2.1 x.2.2.2.2 :=
  fun x hx => holds hdec (List.all_eq_true.mp h x hx)

#trjitt_verify_axioms guard_run
#trjitt_verify_axioms delta_run
#trjitt_verify_axioms measured
#trjitt_verify_axioms sites
end Swap

/-! ## The output-side platform fee of `shared_accounts_route`

After the fee transfer the handler requires `out ≥ fee` and stores
`out - fee` back to the slot holding `out`. -/

namespace Fee

/-- `[r10 - 3672] = out`, `[r10 - 3648] = fee`. -/
def rows : List (Nat × Insn) := [
  (550, .ldx .b8 1 10 (-3672)), (551, .ldx .b8 2 10 (-3648)), (552, .jcc64Reg .ge 1 2 178),
  (731, .ldx .b8 1 10 (-3672)), (732, .ldx .b8 2 10 (-3648)), (733, .alu64Reg .sub 1 2),
  (734, .stx .b8 10 1 (-3672))]

def Prog (p : VerifiedProgram) : Prop := ∀ x ∈ rows, Fetch p x.1 x.2

variable {p : VerifiedProgram} {sys : SyscallHandler}

/-- The guard and the subtraction. From PC 550, execution reaches either
PC 553 (the error 6002 exit) with `out < fee` and memory untouched, or PC 735
with `fee ≤ out`, the slot of `out` rewritten to `out - fee`, and
`(out - fee) + fee = out` without wrapping. -/
theorem sub_run (hp : Prog p) (s : VmState) (hpc : s.pc = 550) (hsz : s.regs.size = 11)
    (hb : Budget s 7) {out fee : UInt64}
    (hout : s.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-3672)) = some out)
    (hfee : s.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-3648)) = some fee)
    (hw : Writable p.cfg s.mem (ea (s.getReg 10) (-3672)) 8) :
    Runs p sys s (fun n t => n ≤ 7 ∧ t.cu = s.cu - Int64.ofInt n ∧ t.frames = s.frames ∧
      t.getReg 10 = s.getReg 10 ∧
      ((t.pc = 553 ∧ out.toNat < fee.toNat ∧ t.mem = s.mem) ∨
       (t.pc = 735 ∧ fee.toNat ≤ out.toNat ∧
          s.mem.storeWithCfg p.cfg .b8 (ea (s.getReg 10) (-3672)) (out - fee) = some t.mem ∧
          t.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-3672)) = some (out - fee) ∧
          (out - fee).toNat + fee.toNat = out.toNat))) := by
  have he : St s 550 0 (Regs.ofArray s.regs) s.mem = s := by
    unfold St
    rw [Regs.ofArray_arr hsz, ← hpc]
    simp
  suffices h : Runs p sys (St s 550 0 (Regs.ofArray s.regs) s.mem) (fun n t => n ≤ 7 ∧
      t.cu = s.cu - Int64.ofInt n ∧ t.frames = s.frames ∧ t.getReg 10 = s.getReg 10 ∧
      ((t.pc = 553 ∧ out.toNat < fee.toNat ∧ t.mem = s.mem) ∨
       (t.pc = 735 ∧ fee.toNat ≤ out.toNat ∧
          s.mem.storeWithCfg p.cfg .b8 (ea (s.getReg 10) (-3672)) (out - fee) = some t.mem ∧
          t.mem.loadWithCfg p.cfg .b8 (ea (s.getReg 10) (-3672)) = some (out - fee) ∧
          (out - fee).toNat + fee.toNat = out.toNat))) by
    rwa [he] at h
  dsimp only [Regs.ofArray]
  refine Runs.step (load (hp (550, .ldx .b8 1 10 (-3672)) (by simp [rows])) (live hb (by omega)) hout) ?_
  regs_norm
  refine Runs.step (load (hp (551, .ldx .b8 2 10 (-3648)) (by simp [rows])) (live hb (by omega)) hfee) ?_
  regs_norm
  refine Runs.branch (hp (552, .jcc64Reg .ge 1 2 178) (by simp [rows])) (live hb (by omega)) ?_ ?_
  · intro h
    have h1 : fee.toNat ≤ out.toNat := le_of_evalGe h
    have e : (out - fee).toNat = out.toNat - fee.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
    obtain ⟨m1, hs⟩ := store_some (cfg := p.cfg) (w := .b8) (out - fee) hw
    have ht : jumpTargetPc 552 178 = 731 := by
      unfold jumpTargetPc
      rw [show (178 : Int16).toInt = 178 from rfl]
      omega
    show Runs p sys (St s (jumpTargetPc 552 178) _ _ _) _
    rw [ht]
    refine Runs.step (load (hp (731, .ldx .b8 1 10 (-3672)) (by simp [rows])) (live hb (by omega)) hout) ?_
    regs_norm
    refine Runs.step (load (hp (732, .ldx .b8 2 10 (-3648)) (by simp [rows])) (live hb (by omega)) hfee) ?_
    regs_norm
    refine Runs.step (aluR (hp (733, .alu64Reg .sub 1 2) (by simp [rows])) (live hb (by omega)) rfl) ?_
    regs_norm
    refine Runs.step (store (hp (734, .stx .b8 10 1 (-3672)) (by simp [rows])) (live hb (by omega)) hs) ?_
    exact Runs.done ⟨by omega, rfl, rfl, rfl, Or.inr ⟨rfl, h1, hs,
      Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ hs, by omega⟩⟩
  · intro h
    have h1 : out.toNat < fee.toNat := lt_of_evalGe h
    exact Runs.done ⟨by omega, rfl, rfl, rfl, Or.inl ⟨rfl, h1, rfl⟩⟩

#trjitt_verify_axioms sub_run
end Fee

/-! ## One certificate for the pinned image -/

/-- Checked evidence that an ELF holds the multiplier with its four call
sites, every listed swap-wrapper instance and the output-fee block. -/
structure Slices (elf : ByteArray) where
  mul : Mul.Certificate elf
  swap : Swap.Sites mul.image.text
  fee : Fee.rows.all (Mul.check mul.image.text) = true

def certify (elf : ByteArray) : Except String (Slices elf) := do
  let c ← Mul.certify elf
  if hs : Swap.Sites c.image.text then
    if hf : Fee.rows.all (Mul.check c.image.text) = true then return ⟨c, hs, hf⟩
    else throw "relocated text lacks the output-fee block"
  else throw "relocated text lacks a swap-wrapper instance"

theorem Slices.swaps {elf : ByteArray} (c : Slices elf) :
    ∀ x ∈ Swap.instances, Swap.Guard c.mul.prog x.1 x.2.1 x.2.2.1 ∧
      Swap.Delta c.mul.prog x.2.2.2.1 x.2.2.2.2 :=
  Swap.sites c.mul.decoded c.swap

theorem Slices.fees {elf : ByteArray} (c : Slices elf) : Fee.Prog c.mul.prog :=
  Mul.fetches c.mul.decoded c.fee

#trjitt_verify_axioms certify
#trjitt_verify_axioms Slices.swaps
#trjitt_verify_axioms Slices.fees

end Trjitt.Decompile.Jupiter
