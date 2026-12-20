import Trjitt.Decompile.HigherOrderCF
import Trjitt.Decompile.Contract
import Trjitt.Decompile.Hook

/-!
# Fuel/CU Step-Indexed Kripke Logical Relations for Unknown & Reentrant CPI Callees

Generalizes `Contract.CpiContract` and `Token2022.Hook.Pending.protected` from 1-shot flat
footprints to a **step-indexed Kripke logical relation** (Ahmed, ESOP 2006; Dreyer–Ahmed–Birkedal,
LMCS 2011) directly over `Trjitt.Sbpf`'s physical compute-unit / instruction-fuel operational
semantics:

* **Physical Step-Index (`k : Nat`)**: Every instruction issued with positive CU
  charges one unit before calling the handler (`(args s).cu = s.cu - 1`, so `(args s).cu.toInt < s.cu.toInt ≤ k`).
  Thus `k : Nat` is a physical step-index with exact Dreyer–Ahmed–Birkedal modal `Later` (`▷`)
  and **Löb induction** (`loeb_induction`).
* **Kripke STS Worlds with Public Rely-Guarantee Preorder + Private Caller Islands (`CpiWorld`)**:
  A world `w : W` carries a preorder `pubLe w w'` (`w ⊑ w'`) modeling valid public state evolution
  (monotonic lamport credits, hook invocation logs, nested protocol transfers), a public shared-account
  invariant `pubInv w buf`, and a private caller-owned island relation `privIsland s t` (caller stack,
  heap, call frames, callee-saved registers `r1..r10`, rodata, and non-delegated private bytes).
* **Foreign Ownership Wall Theorem (`foreign_ownership_wall`)**: Every arbitrary untrusted foreign
  callee meeting the footprint and monotone credit assumptions inhabits `SafeCallee CW k w` for
  all `k` and `w`, advancing `pubInv` along `pubLe` while preserving `privIsland`.
* **Higher-Order Reentrant Composition Theorems (`loeb_reentrant_composition`, `reentrantSysFor_safe`,
  `safeProg_of_yield_safe`)**: Any protocol program preserving `pubInv` at CPI yield points assuming
  `Later SafeCallee` (at `j < k`) composes with ANY parametrically safe reentrant hook (which may
  advance the public world `w ⊑ w'` and re-enter `p` to arbitrary depth subject to the meter and dispatcher depth).
* **Token-2022 `TransferHook` (`PC 44340`) Instantiation & Non-Vacuous 2-Depth Reentrant Witness**:
  Upgrades `Hook.Pending.protected` to full post-hook continuation safety
  (`hook_pending_kripke_protected`), and constructs a concrete executable checks-effects-interactions
  program with a real `Hook.Site` at `PC 44340` and a concrete reentrant hook executing a genuine
  2-depth nested transfer witness (`reentrant_depth2_witness`) where public balances evolve
  `600/400 → 590/410 → 580/420 → 570/430` (conserving sum `1000`), foreign lamports and hook logs
  advance `(0, 100) ⊑ (3, 250)`, and the private sentinel and caller registers r6 through r9 survive.
-/

namespace Trjitt.Decompile.StepIndexedCpi
open Sbpf Contract HigherOrderCF Token2022 Token2022.Hook

/-! ## Part 1: Modal `Later` (`▷`) & Dreyer–Ahmed–Birkedal Löb Induction -/

/-- Step-indexed modal later `▷ P`: `P` holds at every strictly smaller step-index `j < k`. -/
def Later (P : Nat → Prop) (k : Nat) : Prop :=
  ∀ j, j < k → P j

theorem Later.mono {P Q : Nat → Prop} (h : ∀ j, P j → Q j) {k : Nat} (hp : Later P k) :
    Later Q k :=
  fun j hj => h j (hp j hj)

theorem Later.anti_mono {P : Nat → Prop} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (hp : Later P k₂) :
    Later P k₁ :=
  fun j hj => hp j (Nat.lt_of_lt_of_le hj hle)

/-- **Dreyer–Ahmed–Birkedal (2011) Löb Induction Rule**:
`(∀ k, ▷ P k → P k) → ∀ k, P k`. -/
theorem loeb_induction (P : Nat → Prop) (h : ∀ k, Later P k → P k) : ∀ k, P k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih => exact h n ih

/-! ## Part 2: Kripke STS Worlds with Public Preorder + Private Caller Islands -/

/-- A Kripke state-transition world structure for cross-program invocation reasoning:
* `pubLe`: preorder `w ⊑ w'` on public protocol worlds (rely-guarantee evolution).
* `pubInv`: public shared-account invariant on serialized input bytes at world `w`.
* `privIsland`: private caller-owned memory/stack/frame/slice relation preserved across CPIs. -/
structure CpiWorld (W : Type) where
  pubLe : W → W → Prop
  pubLe_refl : ∀ w, pubLe w w
  pubLe_trans : ∀ {w₁ w₂ w₃}, pubLe w₁ w₂ → pubLe w₂ w₃ → pubLe w₁ w₃
  pubInv : W → ByteArray → Prop
  privIsland : VmState → VmState → Prop
  privIsland_refl : ∀ s, privIsland s s
  privIsland_trans : ∀ {s₁ s₂ s₃}, privIsland s₁ s₂ → privIsland s₂ s₃ → privIsland s₁ s₃

/-- Canonical Agave caller private island: preserves program counter, call frames,
callee-saved registers `r1..r10`, rodata, memory layout, stack bytes, heap bytes, and
caller-owned non-delegated input byte indices `privInput`. -/
structure AgavePrivIsland (privInput : Nat → Prop) (s t : VmState) : Prop where
  pc : t.pc = s.pc
  frames : t.frames = s.frames
  nregs : t.regs.size = s.regs.size
  regs : ∀ i, i ≠ 0 → t.regs[i]! = s.regs[i]!
  layout : MemLayoutEq s.mem t.mem
  rodata : t.mem.rodata = s.mem.rodata
  stack : ∀ i, t.mem.stack.data.get! i = s.mem.stack.data.get! i
  heap : ∀ i, t.mem.heap.data.get! i = s.mem.heap.data.get! i
  privBytes : ∀ i, privInput i → t.mem.input.data.get! i = s.mem.input.data.get! i

theorem AgavePrivIsland.refl (privInput : Nat → Prop) (s : VmState) :
    AgavePrivIsland privInput s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, memLayoutEq_refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem AgavePrivIsland.trans {privInput : Nat → Prop} {s₁ s₂ s₃ : VmState}
    (h₁₂ : AgavePrivIsland privInput s₁ s₂) (h₂₃ : AgavePrivIsland privInput s₂ s₃) :
    AgavePrivIsland privInput s₁ s₃ :=
  ⟨h₂₃.pc.trans h₁₂.pc,
   h₂₃.frames.trans h₁₂.frames,
   h₂₃.nregs.trans h₁₂.nregs,
   fun i hi => (h₂₃.regs i hi).trans (h₁₂.regs i hi),
   memLayoutEq_trans h₁₂.layout h₂₃.layout,
   h₂₃.rodata.trans h₁₂.rodata,
   fun i => (h₂₃.stack i).trans (h₁₂.stack i),
   fun i => (h₂₃.heap i).trans (h₁₂.heap i),
   fun i hi => (h₂₃.privBytes i hi).trans (h₁₂.privBytes i hi)⟩

/-- Any `Contract.Within` effect whose write footprint avoids stack, heap, and `privInput`
automatically satisfies `AgavePrivIsland`. -/
theorem AgavePrivIsland.of_within {privInput : Nat → Prop} {e : Effects} {s t : VmState}
    (hw : Within e s t)
    (hstack : ∀ i, ¬e.writes.stack i) (hheap : ∀ i, ¬e.writes.heap i)
    (hpriv : ∀ i, privInput i → ¬e.writes.input i) :
    AgavePrivIsland privInput s t where
  pc := by rw [hw.shape]
  frames := by rw [hw.shape]
  nregs := hw.size
  regs := hw.regs
  layout := hw.layout
  rodata := hw.rodata
  stack := fun i => hw.stack i (hstack i)
  heap := fun i => hw.heap i (hheap i)
  privBytes := fun i hi => hw.input i (hpriv i hi)

/-! ## Part 3: Physical CU Step-Indexed Kripke Logical Relations (`SafeCallee`, `SafeProg`) -/

/-- Physical nonnegative compute-unit count extracted from `Int64`. -/
@[inline] def cuNat (c : Int64) : Nat := c.toInt.toNat

/-- State `s` has nonnegative compute units bounded by the step-index `k`. -/
def ValidBudget (k : Nat) (s : VmState) : Prop :=
  0 ≤ s.cu.toInt ∧ s.cu.toInt ≤ k

theorem ValidBudget.mono {k₁ k₂ : Nat} {s : VmState} (hle : k₁ ≤ k₂) (hb : ValidBudget k₁ s) :
    ValidBudget k₂ s :=
  ⟨hb.1, by have := hb.2; omega⟩

theorem ValidBudget.clean {k : Nat} {s : VmState} (hb : ValidBudget k s) : Clean s :=
  Int64.le_iff_toInt_le.mpr hb.1

/-- Charging 1 CU from a positive state with `ValidBudget k s` strictly drops the
step-index into `ValidBudget (k - 1) (Contract.args s)` (the physical Ahmed/DAB clock tick!). -/
theorem ValidBudget.step_tick {k : Nat} {s : VmState}
    (hb : ValidBudget k s) (hpos : ¬s.cu ≤ 0) :
    1 ≤ k ∧ ValidBudget (k - 1) (Contract.args s) := by
  have hb2 := hb.2
  have hgt0 : 0 < s.cu.toInt := by
    have hnotle := mt Int64.le_iff_toInt_le.mpr hpos
    change ¬s.cu.toInt ≤ 0 at hnotle
    omega
  have hl := s.cu.toInt_lt
  have hsub : (s.cu - 1).toInt = s.cu.toInt - 1 := by
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨by omega, ?_, ?_⟩
  · change 0 ≤ (s.cu - 1).toInt; omega
  · change (s.cu - 1).toInt ≤ ((k - 1 : Nat) : Int); omega

/-- Outcome safety at world `w`: non-increasing CU, private caller island preserved, and
public invariant re-established in some accessible future world `w'` (`pubLe w w'`). -/
def SafeOutcome {W : Type} (CW : CpiWorld W) (w : W) (s : VmState) (out : StepOutcome) : Prop :=
  let t := after out
  t.cu ≤ s.cu ∧
  CW.privIsland s t ∧
  ∃ w', CW.pubLe w w' ∧ CW.pubInv w' t.mem.input.data

theorem SafeOutcome.refl_halt {W : Type} (CW : CpiWorld W) {w : W} {s : VmState} {c : ExitCode}
    (hpub : CW.pubInv w s.mem.input.data) :
    SafeOutcome CW w s (.halt c s) :=
  ⟨Int64.le_refl _, CW.privIsland_refl s, w, CW.pubLe_refl w, hpub⟩

/-- **Step-Indexed Kripke Callee Relation (`SafeCallee`)**:
a syscall/CPI handler `sys` at `hash` is safe at step-index `k` and world `w` iff for every
downward step-index `j ≤ k`, every future world `w'` (`pubLe w w'`), and every call-site
state `s` with `ValidBudget j s` and `pubInv w'`, invoking `sys hash s` produces a `SafeOutcome`. -/
def SafeCallee {W : Type} (CW : CpiWorld W) (k : Nat) (w : W)
    (sys : SyscallHandler) (hash : UInt32) : Prop :=
  ∀ j, j ≤ k → ∀ w', CW.pubLe w w' → ∀ s,
    ValidBudget j s → CW.pubInv w' s.mem.input.data →
    SafeOutcome CW w' s (sys hash s)

theorem SafeCallee.anti_mono {W : Type} {CW : CpiWorld W} {k₁ k₂ : Nat} {w : W}
    {sys : SyscallHandler} {hash : UInt32}
    (hle : k₁ ≤ k₂) (h : SafeCallee CW k₂ w sys hash) :
    SafeCallee CW k₁ w sys hash :=
  fun j hj => h j (Nat.le_trans hj hle)

theorem SafeCallee.world_mono {W : Type} {CW : CpiWorld W} {k : Nat} {w₁ w₂ : W}
    {sys : SyscallHandler} {hash : UInt32}
    (hle : CW.pubLe w₁ w₂) (h : SafeCallee CW k w₁ sys hash) :
    SafeCallee CW k w₂ sys hash :=
  fun j hj w' hw' => h j hj w' (CW.pubLe_trans hle hw')

/-- **Step-Indexed Kripke Program Relation (`SafeProg`)**:
program `p` under `sys` (with entry precondition `entryPre`) is safe at step-index `k` and
world `w` iff for every `j ≤ k`, every future world `w'`, every valid entry state `s`
(`ValidBudget j s`, `pubInv w'`, `entryPre w' s`), and EVERY CU-sufficient fuel bound
`fuel ≥ s.cu.toNat + 1`, `runFuel p sys fuel s` preserves CU monotonicity and advances
`pubInv` into some future world `w''` (`pubLe w' w''`).
Using `s.cu.toNat + 1 ≤ fuel` lets multi-instruction checks-effects-interactions transactions
temporarily update balances internally and restore `pubInv` before CPI yields or exit! -/
def SafeProg {W : Type} (CW : CpiWorld W) (k : Nat) (w : W)
    (p : VerifiedProgram) (sys : SyscallHandler) (entryPre : W → VmState → Prop) : Prop :=
  ∀ j, j ≤ k → ∀ w', CW.pubLe w w' → ∀ s,
    ValidBudget j s → CW.pubInv w' s.mem.input.data → entryPre w' s →
    ∀ fuel, cuNat s.cu + 1 ≤ fuel →
      let t := after (runFuel p sys fuel s)
      t.cu ≤ s.cu ∧ ∃ w'', CW.pubLe w' w'' ∧ CW.pubInv w'' t.mem.input.data

theorem SafeProg.anti_mono {W : Type} {CW : CpiWorld W} {k₁ k₂ : Nat} {w : W}
    {p : VerifiedProgram} {sys : SyscallHandler} {entryPre : W → VmState → Prop}
    (hle : k₁ ≤ k₂) (h : SafeProg CW k₂ w p sys entryPre) :
    SafeProg CW k₁ w p sys entryPre :=
  fun j hj => h j (Nat.le_trans hj hle)

theorem SafeProg.world_mono {W : Type} {CW : CpiWorld W} {k : Nat} {w₁ w₂ : W}
    {p : VerifiedProgram} {sys : SyscallHandler} {entryPre : W → VmState → Prop}
    (hle : CW.pubLe w₁ w₂) (h : SafeProg CW k w₁ p sys entryPre) :
    SafeProg CW k w₂ p sys entryPre :=
  fun j hj w' hw' => h j hj w' (CW.pubLe_trans hle hw')

/-- Bridge from `SafeProg` to `HigherOrderCF.WPn`: if `s` terminates within `fuel` steps
(`EvalN`), then `WPn` holds for the Kripke future-world postcondition! -/
theorem SafeProg.to_wpn {W : Type} {CW : CpiWorld W} {k fuel : Nat} {w : W}
    {p : VerifiedProgram} {sys : SyscallHandler} {entryPre : W → VmState → Prop}
    (hsafe : SafeProg CW k w p sys entryPre) {s : VmState}
    (hb : ValidBudget k s) (hpub : CW.pubInv w s.mem.input.data) (hpre : entryPre w s)
    (hterm : WPn p sys fuel (fun _ _ => True) s) :
    WPn p sys fuel (fun _ t => t.cu ≤ s.cu ∧ ∃ w', CW.pubLe w w' ∧ CW.pubInv w' t.mem.input.data) s := by
  obtain ⟨n, c, t, hle, hev, _⟩ := hterm
  let f := max fuel (cuNat s.cu + 1)
  have hrun := hev.runFuel_eq f (Nat.le_trans hle (Nat.le_max_left _ _))
  have hs := hsafe k (Nat.le_refl k) w (CW.pubLe_refl w) s hb hpub hpre f (Nat.le_max_right _ _)
  rw [hrun] at hs
  exact ⟨n, c, t, hle, hev, hs⟩

/-! ## Part 4: Theorem 1 — Agave Foreign Ownership Wall Theorem -/

/-- Agave's account-ownership write wall for a Kripke world `CW`:
1. The foreign callee's write footprint `W_fp` never touches caller stack, heap, or
   protocol-owned bytes `protOwned`, so `Contract.Within (cpi (W_fp s))` preserves `CW.privIsland`.
2. Any equal-size input update that preserves every byte of `protOwned b` and only increases
   lamport words at `lamportOffs b` advances `CW.pubInv w b` into some future world `w'`
   (`CW.pubLe w w'`). -/
structure AgaveOwnershipWall {W : Type} (CW : CpiWorld W)
    (W_fp : VmState → Footprint)
    (protOwned : ByteArray → Nat → Prop)
    (lamportOffs : ByteArray → Nat → Prop) : Prop where
  priv : ∀ s t, Within (cpi (W_fp s)) s t → CW.privIsland s t
  noProtWrite : ∀ s i, protOwned s.mem.input.data i → ¬(W_fp s).input i
  pubAdvance : ∀ w (b b' : ByteArray),
    b'.size = b.size →
    (∀ i, protOwned b i → b'.get! i = b.get! i) →
    (∀ off, lamportOffs b off → readU64LE b off ≤ readU64LE b' off) →
    CW.pubInv w b →
    ∃ w', CW.pubLe w w' ∧ CW.pubInv w' b'

/-- An arbitrary untrusted foreign callee obeys `ForeignCallee` iff it meets `CpiContract`
for footprint `W_fp` and only performs monotonic lamport credits on `lamportOffs`. -/
structure ForeignCallee (sys : SyscallHandler) (hash : UInt32)
    (W_fp : VmState → Footprint) (lamportOffs : ByteArray → Nat → Prop) : Prop where
  contract : CpiContract sys hash W_fp
  monotonicLamports : ∀ s, Clean s → ∀ off, lamportOffs s.mem.input.data off →
    readU64LE s.mem.input.data off ≤ readU64LE (after (sys hash s)).mem.input.data off

/-- **Theorem 1 (Foreign Ownership Wall)**: every arbitrary untrusted foreign callee meeting the
footprint and monotone credit assumptions inhabits `SafeCallee CW k w sys hash` for **ALL `k`**
and **ALL `w`**, preserving `privIsland` and advancing `pubInv` along `pubLe`! -/
theorem foreign_ownership_wall {W : Type} {CW : CpiWorld W}
    {sys : SyscallHandler} {hash : UInt32}
    {W_fp : VmState → Footprint}
    {protOwned lamportOffs : ByteArray → Nat → Prop}
    (hwall : AgaveOwnershipWall CW W_fp protOwned lamportOffs)
    (hfc : ForeignCallee sys hash W_fp lamportOffs) :
    ∀ k w, SafeCallee CW k w sys hash := by
  intro k w j _ w' _ s hb hpub
  have hclean : Clean s := hb.clean
  have hwithin : Within (cpi (W_fp s)) s (after (sys hash s)) :=
    hfc.contract.within s hclean
  refine ⟨hwithin.budget, hwall.priv s _ hwithin, ?_⟩
  exact hwall.pubAdvance w' s.mem.input.data (after (sys hash s)).mem.input.data
    hwithin.layout.2.2.2.2.1.symm
    (fun i hi => hwithin.input i (hwall.noProtWrite s i hi))
    (fun off hoff => hfc.monotonicLamports s hclean off hoff)
    hpub

/-! ## Part 5: Theorem 2 — Higher-Order Reentrant Composition via Löb Induction -/

/-- **Theorem 2A (Abstract Dreyer–Ahmed–Birkedal Löb Reentrant Composition)**:
for ANY protocol program `p` and ANY syscall handler `sys`:
* If `p`'s body satisfies `SafeProg CW k w p sys entryPre` assuming `Later` (`▷`) callee safety
  at strictly smaller step-indices `j < k` (`hbody`), AND
* `sys invokeHash` satisfies `SafeCallee CW k w sys invokeHash` assuming `SafeProg` at `k`
  (`hcallee`),
then BOTH `SafeProg CW k w p sys entryPre` AND `SafeCallee CW k w sys invokeHash` hold for
**ALL `k : Nat` and ALL worlds `w : W`**! -/
theorem loeb_reentrant_composition {W : Type} {CW : CpiWorld W}
    {p : VerifiedProgram} {sys : SyscallHandler} {invokeHash : UInt32}
    {entryPre : W → VmState → Prop}
    (hbody : ∀ k w,
      Later (fun j => ∀ w', CW.pubLe w w' → SafeCallee CW j w' sys invokeHash) k →
      SafeProg CW k w p sys entryPre)
    (hcallee : ∀ k w,
      (∀ w', CW.pubLe w w' → SafeProg CW k w' p sys entryPre) →
      SafeCallee CW k w sys invokeHash) :
    ∀ k w, SafeProg CW k w p sys entryPre ∧ SafeCallee CW k w sys invokeHash := by
  have hmain : ∀ k, ∀ w, SafeProg CW k w p sys entryPre ∧ SafeCallee CW k w sys invokeHash :=
    loeb_induction (fun k => ∀ w, SafeProg CW k w p sys entryPre ∧ SafeCallee CW k w sys invokeHash)
      fun k ih w => by
        have hprog : ∀ w', CW.pubLe w w' → SafeProg CW k w' p sys entryPre := fun w' _ =>
          hbody k w' (fun j hj w'' _ => (ih j hj w'').2)
        exact ⟨hprog w (CW.pubLe_refl w), hcallee k w hprog⟩
  exact hmain

/-- An untrusted reentrant hook behavior parameterized by an arbitrary callback `reenter`
that invokes the protocol program `p` recursively. -/
abbrev ReentrantHook := (VmState → StepOutcome) → VmState → StepOutcome

/-- Executable depth-indexed CPI syscall dispatcher wiring `invokeHash` to `hook`, where
re-entry runs `p` with the decremented depth dispatcher and CU-bounded fuel. -/
private def dispatch (run : SyscallHandler → Nat → VmState → StepOutcome) (invokeHash : UInt32) (baseSys : SyscallHandler)
    (hook : ReentrantHook) : Nat → SyscallHandler
  | 0, h, s => if h == invokeHash then .halt .outOfCompute s else baseSys h s
  | d + 1, h, s =>
    if h == invokeHash then
      if s.cu ≤ 0 then .halt .outOfCompute s
      else hook (fun s_re =>
        if s_re.cu ≤ 0 then .halt .outOfCompute s_re
        else run (dispatch run invokeHash baseSys hook d) (cuNat s_re.cu + 1) s_re) s
    else baseSys h s

def reentrantSysFor (p : VerifiedProgram) := dispatch (runFuel p)

/-- Step-indexed safety specification for a re-entry callback `cb : VmState → StepOutcome`. -/
def SafeReentry {W : Type} (CW : CpiWorld W) (k : Nat) (w : W)
    (cb : VmState → StepOutcome) (entryPre : W → VmState → Prop) : Prop :=
  ∀ j, j ≤ k → ∀ w', CW.pubLe w w' → ∀ s,
    ValidBudget j s → CW.pubInv w' s.mem.input.data → entryPre w' s →
    let t := after (cb s)
    t.cu ≤ s.cu ∧ ∃ w'', CW.pubLe w' w'' ∧ CW.pubInv w'' t.mem.input.data

/-- A reentrant hook is parametrically safe iff, whenever given ANY safe re-entry callback `cb`
up to step-index `k`, executing `hook cb` produces a `SafeOutcome` (advancing `pubInv` along
`pubLe` and preserving caller `privIsland`). -/
def HookPreservesSafe {W : Type} (CW : CpiWorld W)
    (hook : ReentrantHook) (entryPre : W → VmState → Prop) : Prop :=
  ∀ k w cb, SafeReentry CW k w cb entryPre →
    ∀ j, j ≤ k → ∀ w', CW.pubLe w w' → ∀ s,
      ValidBudget j s → ¬s.cu ≤ 0 → CW.pubInv w' s.mem.input.data →
      SafeOutcome CW w' s (hook cb s)

/-- Protocol body step-indexed obligation parameterized over ANY syscall handler `sys` that
matches `baseSys` off `invokeHash`. -/
def BodySafeFor {W : Type} (CW : CpiWorld W) (p : VerifiedProgram)
    (invokeHash : UInt32) (baseSys : SyscallHandler) (entryPre : W → VmState → Prop) : Prop :=
  ∀ (sys : SyscallHandler), (∀ h s, h ≠ invokeHash → sys h s = baseSys h s) →
    ∀ k w,
      Later (fun j => ∀ w', CW.pubLe w w' → SafeCallee CW j w' sys invokeHash) k →
      SafeProg CW k w p sys entryPre

theorem reentrantSysFor_other (p : VerifiedProgram) (invokeHash : UInt32)
    (baseSys : SyscallHandler) (hook : ReentrantHook) (d : Nat)
    (h : UInt32) (s : VmState) (hne : h ≠ invokeHash) :
    reentrantSysFor p invokeHash baseSys hook d h s = baseSys h s := by
  cases d <;> simp [reentrantSysFor, dispatch, beq_false_of_ne hne]

/-- **Theorem 2B (Concrete Executable Reentrant Composition)**:
for ANY depth `d : Nat`, ANY step-index `k : Nat`, and ANY world `w : W`, combining a
yield-safe protocol body `BodySafeFor` with ANY parametrically safe reentrant hook
`HookPreservesSafe` yields both `SafeProg` and `SafeCallee` for `reentrantSysFor ... d`! -/
theorem reentrantSysFor_safe {W : Type} {CW : CpiWorld W}
    {p : VerifiedProgram} {invokeHash : UInt32} {baseSys : SyscallHandler}
    {hook : ReentrantHook} {entryPre : W → VmState → Prop}
    (hbody : BodySafeFor CW p invokeHash baseSys entryPre)
    (hhook : HookPreservesSafe CW hook entryPre) :
    ∀ d k w,
      SafeProg CW k w p (reentrantSysFor p invokeHash baseSys hook d) entryPre ∧
      SafeCallee CW k w (reentrantSysFor p invokeHash baseSys hook d) invokeHash := by
  let handlers := reentrantSysFor p invokeHash baseSys hook
  -- Quantify over every depth inside the predicate. Only a CU tick permits
  -- the body to assume callee safety. The dispatcher depth is independent.
  have safe : ∀ k, ∀ d w, SafeProg CW k w p (handlers d) entryPre ∧
      SafeCallee CW k w (handlers d) invokeHash := by
    apply loeb_induction
    intro k ih
    have body : ∀ d w, SafeProg CW k w p (handlers d) entryPre :=
      fun d w => hbody _ (reentrantSysFor_other p invokeHash baseSys hook d) k w
        (fun j hj u _ => (ih j hj d u).2)
    intro d w
    refine ⟨body d w, ?_⟩
    intro j hj u hu s hb hp
    cases d with
    | zero =>
      simp only [handlers, reentrantSysFor, dispatch, beq_self_eq_true, ↓reduceIte]
      exact SafeOutcome.refl_halt CW hp
    | succ d =>
      simp only [handlers, reentrantSysFor, dispatch, beq_self_eq_true, ↓reduceIte]
      split
      · exact SafeOutcome.refl_halt CW hp
      · rename_i hpos
        refine hhook k w _ ?_ j hj u hu s hb hpos hp
        intro i hi v hv t ht pub pre
        dsimp only
        split
        · exact ⟨Int64.le_refl _, v, CW.pubLe_refl v, pub⟩
        · exact body d w i hi v hv t ht pub pre (cuNat t.cu + 1) (Nat.le_refl _)
  exact fun d k => safe k d

/-! ## Part 6: Reusable Structural Yield-Safety Verifier (`safeProg_of_yield_safe`) -/

/-- A protocol program's single-step yield discipline: from any state `s` with positive CU,
valid `pubInv w`, and `entryPre w s`, either:
* `s` is at a CPI yield point `.callSyscall invokeHash` (where `after` the syscall returns
  `.cont t`, `entryPre` is re-established in the callee's future world `w'`), OR
* executing `stepInsn p sys s` directly either halts preserving `pubInv` in a future world
  `w'` (with `cu ≤ s.cu`), or continues to `t` with `t.cu.toInt ≤ s.cu.toInt - 1` (`0 ≤ t.cu.toInt`)
  re-establishing `pubInv w'` and `entryPre w' t` in a future world `w'`! -/
def StepYieldSafe {W : Type} (CW : CpiWorld W) (p : VerifiedProgram)
    (invokeHash : UInt32) (sys : SyscallHandler) (entryPre : W → VmState → Prop) : Prop :=
  ∀ w s, 0 < s.cu.toInt → CW.pubInv w s.mem.input.data → entryPre w s →
    (Fetch p s.pc (.callSyscall invokeHash) ∧
      ∀ w' t, CW.pubLe w w' → CW.privIsland (Contract.args s) t →
        CW.pubInv w' t.mem.input.data → entryPre w' t) ∨
    match stepInsn p sys s with
    | .halt _ t => t.cu ≤ s.cu ∧ ∃ w', CW.pubLe w w' ∧ CW.pubInv w' t.mem.input.data
    | .cont t =>
      0 ≤ t.cu.toInt ∧ t.cu.toInt ≤ s.cu.toInt - 1 ∧
      ∃ w', CW.pubLe w w' ∧ CW.pubInv w' t.mem.input.data ∧ entryPre w' t

/-- **Structural Yield-Safety Theorem**: any program obeying `StepYieldSafe` automatically
satisfies `SafeProg CW k w p sys entryPre` given ONLY `Later SafeCallee` (at `j < k`), because
every step (including `.callSyscall invokeHash`) strictly ticks down the physical CU clock! -/
theorem safeProg_of_yield_safe {W : Type} {CW : CpiWorld W}
    {p : VerifiedProgram} {invokeHash : UInt32} {sys : SyscallHandler}
    {entryPre : W → VmState → Prop}
    (hyield : StepYieldSafe CW p invokeHash sys entryPre) :
    ∀ k w,
      Later (fun j => ∀ w', CW.pubLe w w' → SafeCallee CW j w' sys invokeHash) k →
      SafeProg CW k w p sys entryPre := by
  intro k w hcal j hj w' hw' s hb hpub hpre fuel hfuel
  induction fuel generalizing j w' s with
  | zero => omega
  | succ n ih =>
    by_cases hcu : s.cu ≤ 0
    · have hs : stepInsn p sys s = .halt .outOfCompute s := by
        simp only [stepInsn, hcu, ↓reduceIte]
      simp only [runFuel, hs, after]
      exact ⟨Int64.le_refl _, w', CW.pubLe_refl w', hpub⟩
    · have hgt0 : 0 < s.cu.toInt := by
        have hnotle := mt Int64.le_iff_toInt_le.mpr hcu
        change ¬s.cu.toInt ≤ 0 at hnotle; omega
      obtain ⟨hjpos, hb_arg⟩ := hb.step_tick hcu
      rcases hyield w' s hgt0 hpub hpre with ⟨hfetch, hreest⟩ | hlocal
      · have hcal_j : SafeCallee CW (j - 1) w' sys invokeHash :=
          hcal (j - 1) (by omega) w' hw'
        have hout := hcal_j (j - 1) (Nat.le_refl _) w' (CW.pubLe_refl w') (Contract.args s)
          hb_arg hpub
        have hcu_arg_sub : (Contract.args s).cu.toInt = s.cu.toInt - 1 := by
          have hl := s.cu.toInt_lt
          change (s.cu - 1).toInt = _
          rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
            Int.bmod_eq_of_le (by omega) (by omega)]
        have hcu_arg_le : (Contract.args s).cu ≤ s.cu :=
          Int64.le_iff_toInt_le.mpr (by omega)
        rw [Contract.run_syscall hfetch hcu n]
        cases hsys_res : sys invokeHash (Contract.args s) with
        | halt code t =>
          rw [hsys_res] at hout
          obtain ⟨htcu, _, w'', hw'', hpub''⟩ := hout
          exact ⟨Int64.le_trans htcu hcu_arg_le, w'', hw'', hpub''⟩
        | cont t =>
          rw [hsys_res] at hout
          obtain ⟨htcu, hpriv, w'', hw'', hpub''⟩ := hout
          by_cases htpos : t.cu ≤ 0
          · have hrun_t : after (runFuel p sys n t) = t := by
              cases n with
              | zero => rfl
              | succ m => simp only [runFuel, stepInsn, htpos, ↓reduceIte, after]
            dsimp only
            rw [hrun_t]
            exact ⟨Int64.le_trans htcu hcu_arg_le, w'', hw'', hpub''⟩
          · have ht_gt0 : 0 < t.cu.toInt := by
              have := mt Int64.le_iff_toInt_le.mpr htpos
              change ¬t.cu.toInt ≤ 0 at this; omega
            have ht_le_arg : t.cu.toInt ≤ (Contract.args s).cu.toInt :=
              Int64.le_iff_toInt_le.mp htcu
            have hb_t : ValidBudget (j - 1) t := ⟨by omega, by have := hb_arg.2; omega⟩
            have hpre_t : entryPre w'' t := hreest w'' t hw'' hpriv hpub''
            have hsn : (cuNat s.cu : Int) = s.cu.toInt := Int.toNat_of_nonneg (by omega)
            have htn : (cuNat t.cu : Int) = t.cu.toInt := Int.toNat_of_nonneg (by omega)
            dsimp only
            obtain ⟨hfcu, w''', hw''', hpub'''⟩ :=
              ih (j - 1) (by omega) w'' (CW.pubLe_trans hw' hw'') t hb_t hpub'' hpre_t (by omega)
            exact ⟨Int64.le_trans hfcu (Int64.le_trans htcu hcu_arg_le),
              w''', CW.pubLe_trans hw'' hw''', hpub'''⟩
      · rw [runFuel]
        cases hstep : stepInsn p sys s with
        | halt code t =>
          rw [hstep] at hlocal
          exact hlocal
        | cont t =>
          rw [hstep] at hlocal
          obtain ⟨ht0, htdec, w'', hw'', hpub'', hpre''⟩ := hlocal
          have htcu : t.cu ≤ s.cu := Int64.le_iff_toInt_le.mpr (by omega)
          have hb_t : ValidBudget (j - 1) t := ⟨ht0, by have := hb.2; omega⟩
          have hsn : (cuNat s.cu : Int) = s.cu.toInt := Int.toNat_of_nonneg (by omega)
          have htn : (cuNat t.cu : Int) = t.cu.toInt := Int.toNat_of_nonneg ht0
          dsimp only
          obtain ⟨hfcu, w''', hw''', hpub'''⟩ :=
            ih (j - 1) (by omega) w'' (CW.pubLe_trans hw' hw'') t hb_t hpub'' hpre'' (by omega)
          exact ⟨Int64.le_trans hfcu htcu, w''', CW.pubLe_trans hw'' hw''', hpub'''⟩

/-! ## Part 7: Upgrading `Hook.Pending` at `PC 44340` to Kripke Step-Indexed Safety -/

/-- **Kripke Step-Indexed Upgrade of `Token2022.Hook.Pending.protected` (`PC 44340`)**:
given any `Hook.Pending b p sys origin` at `PC 44340`:
1. Any `SafeCallee CW k w₀ sys invokeRust` (whether a 1-shot foreign-wall callee OR an
   arbitrary-depth reentrant hook!) preserves `privIsland` and advances `pubInv` to a future
   world `w₁` (`pubLe w₀ w₁`).
2. Furthermore, whenever the post-hook residual program satisfies `SafeProg CW k w₁ p sys postPre`
   (solving the "says nothing about a later instruction" gap in `Hook.lean`), the **ENTIRE
   end-to-end execution `origin`** all the way to final halt preserves `pubInv` in a future
   world `w₂` (`pubLe w₀ w₂`)! -/
theorem hook_pending_kripke_protected {W : Type} {CW : CpiWorld W}
    {b : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}
    (x : Pending b p sys origin)
    {k : Nat} {w₀ : W}
    (hcal : SafeCallee CW k w₀ sys invokeRust)
    (hbud : x.call.args.cu.toInt ≤ k)
    (hfuel : cuNat x.call.args.cu + 1 ≤ x.call.left)
    (hinit : Token2022.Balances b x.call.args.mem.input.data (Token2022.fields b) 0 →
      CW.pubInv w₀ x.call.args.mem.input.data)
    {postPre : W → VmState → Prop}
    (hpost : ∀ w₁ t, CW.pubLe w₀ w₁ → CW.privIsland x.call.args t →
      CW.pubInv w₁ t.mem.input.data →
      postPre w₁ t ∧ SafeProg CW k w₁ p sys postPre) :
    (SafeOutcome CW w₀ x.call.args (sys invokeRust x.call.args)) ∧
    (∃ w₂, CW.pubLe w₀ w₂ ∧ CW.pubInv w₂ (after origin).mem.input.data) := by
  have hclean : 0 ≤ x.call.args.cu.toInt :=
    Int64.le_iff_toInt_le.mp (args_cu x.call.budget)
  have hb_arg : ValidBudget k x.call.args := ⟨hclean, hbud⟩
  have hpub0 : CW.pubInv w₀ x.call.args.mem.input.data := hinit x.paid
  have hout : SafeOutcome CW w₀ x.call.args (sys invokeRust x.call.args) :=
    hcal k (Nat.le_refl k) w₀ (CW.pubLe_refl w₀) x.call.args hb_arg hpub0
  refine ⟨hout, ?_⟩
  rw [x.call.invoke_eq]
  cases hres : sys invokeRust x.call.args with
  | halt code t =>
    rw [hres] at hout
    obtain ⟨_, _, w₁, hw₁, hpub₁⟩ := hout
    exact ⟨w₁, hw₁, hpub₁⟩
  | cont t =>
    rw [hres] at hout
    obtain ⟨htcu, hpriv, w₁, hw₁, hpub₁⟩ := hout
    obtain ⟨hpre₁, hsafe₁⟩ := hpost w₁ t hw₁ hpriv hpub₁
    by_cases ht0 : t.cu ≤ 0
    · have hrun_t : after (runFuel p sys x.call.left t) = t := by
        cases x.call.left with
        | zero => rfl
        | succ m => simp only [runFuel, stepInsn, ht0, ↓reduceIte, after]
      dsimp only [Site.resume]
      rw [hrun_t]
      exact ⟨w₁, hw₁, hpub₁⟩
    · have ht_gt0 : 0 < t.cu.toInt := by
        have := mt Int64.le_iff_toInt_le.mpr ht0
        change ¬t.cu.toInt ≤ 0 at this; omega
      have hb_t : ValidBudget k t :=
        ⟨by omega, Int.le_trans (Int64.le_iff_toInt_le.mp htcu) hbud⟩
      have hfuel_t : cuNat t.cu + 1 ≤ x.call.left := by
        have h1 : (cuNat t.cu : Int) = t.cu.toInt := Int.toNat_of_nonneg (by omega)
        have h2 : (cuNat x.call.args.cu : Int) = x.call.args.cu.toInt := Int.toNat_of_nonneg hclean
        have h3 : t.cu.toInt ≤ x.call.args.cu.toInt := Int64.le_iff_toInt_le.mp htcu
        omega
      dsimp only [Site.resume]
      obtain ⟨_, w₂, hw₂, hpub₂⟩ :=
        hsafe₁ k (Nat.le_refl k) w₁ (CW.pubLe_refl w₁) t hb_t hpub₁ hpre₁ x.call.left hfuel_t
      exact ⟨w₂, CW.pubLe_trans hw₁ hw₂, hpub₂⟩

/-- A concrete invariant for a token hook. A future world may change other
public data. These two account amounts and the mint supply stay paid. -/
def balanceWorld (b : ByteArray) : CpiWorld Unit where
  pubLe := Eq
  pubLe_refl _ := rfl
  pubLe_trans := Eq.trans
  pubInv _ buf := Balances b buf (fields b) 0
  privIsland := AgavePrivIsland (fun i =>
    within64 src i ∨ within64 (dst (fields b)) i ∨ within64 (supply (fields b)) i)
  privIsland_refl := AgavePrivIsland.refl _
  privIsland_trans := AgavePrivIsland.trans

/-- Instantiate the post-hook rule for the three protected words. Both a
syscall abort and the entire continuing program preserve the payment. -/
theorem hook_pending_balances {b : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler}
    {origin : StepOutcome} (x : Pending b p sys origin)
    {k : Nat} (hcal : SafeCallee (balanceWorld b) k () sys invokeRust)
    (hbud : x.call.args.cu.toInt ≤ k) (hfuel : cuNat x.call.args.cu + 1 ≤ x.call.left)
    {pre : Unit → VmState → Prop}
    (hpost : ∀ t, (balanceWorld b).privIsland x.call.args t →
      Balances b t.mem.input.data (fields b) 0 → pre () t)
    (hsafe : SafeProg (balanceWorld b) k () p sys pre) :
    Balances b (after (sys invokeRust x.call.args)).mem.input.data (fields b) 0 ∧
    Balances b (after origin).mem.input.data (fields b) 0 := by
  obtain ⟨⟨_, _, _, _, now⟩, _, _, final⟩ :=
    hook_pending_kripke_protected x hcal hbud hfuel (fun h => h) (postPre := pre)
      (fun _ t _ hpriv hpub => ⟨hpost t hpriv hpub, hsafe⟩)
  exact ⟨now, final⟩

#trjitt_verify_axioms hook_pending_balances

/-! ## Part 8: Concrete Non-Vacuous 2-Depth Reentrant `TransferHook` Witness at `PC 44340`

Constructs a real executable checks-effects-interactions sBPF program `reentrantHookProg`
with a modeled `Hook.Site` at `PC 44340` (`callSyscall invokeRust`) and a concrete untrusted
reentrant hook `reentrantTransferHook` that:
1. Logs every hook call (`offset 24`, `+1`) and credits foreign lamports (`offset 16`, `+50`),
   genuinely advancing the Kripke public world `w ⊑ w'`.
2. Re-enters `reentrantHookProg` at `PC 44334` while the re-entry counter (`offset 32`) is `> 0`,
   executing a full nested protocol transfer (`src -= 10`, `dst += 10`, conserving `src + dst = 1000`)
   before hitting `PC 44340` again!
3. Leaves caller's private island (stack, heap, frames, callee-saved regs `r1..r10`, and private
   non-delegated metadata at `offset 40`) completely untouched. -/

/-- Kripke world for the Token-2022 `TransferHook` witness: tracks monotonic `(hookLogs, foreignLamports)`. -/
structure HookWorldState where
  hookLogs : Nat
  foreignLamports : Nat
  deriving DecidableEq, Repr

/-- Input layout for the 48-byte concrete witness buffer:
* `[0..8)`:   protocol `src` token balance (starts `600`)
* `[8..16)`:  protocol `dst` token balance (starts `400`, conserved sum `src + dst = 1000`)
* `[16..24)`: foreign account lamports (starts `100`, monotonically credited `+50` per hook)
* `[24..32)`: hook invocation log counter (starts `0`, monotonically incremented `+1` per hook)
* `[32..40)`: remaining re-entry depth counter (starts `2` for a 2-depth reentrant run!)
* `[40..48)`: caller private non-delegated sentinel (`0xCAFEBABE`, part of `privIsland`) -/
abbrev offSrc      : Nat := 0
abbrev offDst      : Nat := 8
abbrev offForeign  : Nat := 16
abbrev offHookLogs : Nat := 24
abbrev offDepth    : Nat := 32
abbrev offPrivate  : Nat := 40

def hookWorldPrivBytes (i : Nat) : Prop := offPrivate ≤ i ∧ i < offPrivate + 8

/-- Public invariant at world `w`: buffer size is `48`, protocol balances conserve
`src + dst = 1000`, foreign lamports `≥ w.foreignLamports`, and hook logs `≥ w.hookLogs`. -/
def hookPubInv (w : HookWorldState) (buf : ByteArray) : Prop :=
  buf.size = 48 ∧
  (readU64LE buf offSrc).toNat + (readU64LE buf offDst).toNat = 1000 ∧
  w.foreignLamports ≤ (readU64LE buf offForeign).toNat ∧
  w.hookLogs ≤ (readU64LE buf offHookLogs).toNat

/-- Concrete `CpiWorld` combining the public monotonic `(hookLogs, foreignLamports)` preorder,
protocol conservation invariant `hookPubInv`, and `AgavePrivIsland hookWorldPrivBytes`. -/
def transferHookCpiWorld : CpiWorld HookWorldState where
  pubLe w₁ w₂ := w₁.hookLogs ≤ w₂.hookLogs ∧ w₁.foreignLamports ≤ w₂.foreignLamports
  pubLe_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  pubLe_trans h₁ h₂ := ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
  pubInv := hookPubInv
  privIsland := AgavePrivIsland hookWorldPrivBytes
  privIsland_refl := AgavePrivIsland.refl hookWorldPrivBytes
  privIsland_trans := AgavePrivIsland.trans

/-- Concrete executable sBPF program with checks-effects-interactions transfer at `PC 44334..44339`,
`TransferHook` CPI site at **`PC 44340`**, and `exit` at `PC 44341`.
Uses symbolic `Array.set!` over `Array.replicate 44342` so `Fetch` proofs are O(1)! -/
def reentrantHookProg : VerifiedProgram :=
  let insns :=
    ((((((((Array.replicate 44342 (some Insn.exit))
      |>.set! 44334 (some (.ldx .b8 2 1 0)))          -- r2 := input[0..8)  (src)
      |>.set! 44335 (some (.alu64Imm .sub 2 10)))     -- r2 := src - 10
      |>.set! 44336 (some (.stx .b8 1 2 0)))          -- input[0..8) := r2
      |>.set! 44337 (some (.ldx .b8 3 1 8)))          -- r3 := input[8..16) (dst)
      |>.set! 44338 (some (.alu64Imm .add 3 10)))     -- r3 := dst + 10
      |>.set! 44339 (some (.stx .b8 1 3 8)))          -- input[8..16) := r3 (conserved!)
      |>.set! 44340 (some (.callSyscall invokeRust))) -- TransferHook CPI at PC 44340!
      |>.set! 44341 (some .exit)                      -- clean exit
  { version := .v0
    entryPc := 44334
    numSlots := 44342
    insns := insns
    isLeader := #[]
    blocks := #[]
    pcToBlock := #[] }

private theorem arr_set_get_same {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp [Array.set!, hi]

private theorem arr_set_get_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  simp [Array.set!, getElem!_def, hne]

private theorem arr_set_size {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

theorem reentrantHookProg_fetch_44334 : Fetch reentrantHookProg 44334 (.ldx .b8 2 1 0) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44339 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44338 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44337 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44336 44334 _ (by decide)]
  rw [arr_set_get_ne _ 44335 44334 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44335 : Fetch reentrantHookProg 44335 (.alu64Imm .sub 2 10) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44335 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44335 _ (by decide)]
  rw [arr_set_get_ne _ 44339 44335 _ (by decide)]
  rw [arr_set_get_ne _ 44338 44335 _ (by decide)]
  rw [arr_set_get_ne _ 44337 44335 _ (by decide)]
  rw [arr_set_get_ne _ 44336 44335 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44336 : Fetch reentrantHookProg 44336 (.stx .b8 1 2 0) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44336 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44336 _ (by decide)]
  rw [arr_set_get_ne _ 44339 44336 _ (by decide)]
  rw [arr_set_get_ne _ 44338 44336 _ (by decide)]
  rw [arr_set_get_ne _ 44337 44336 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44337 : Fetch reentrantHookProg 44337 (.ldx .b8 3 1 8) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44337 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44337 _ (by decide)]
  rw [arr_set_get_ne _ 44339 44337 _ (by decide)]
  rw [arr_set_get_ne _ 44338 44337 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44338 : Fetch reentrantHookProg 44338 (.alu64Imm .add 3 10) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44338 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44338 _ (by decide)]
  rw [arr_set_get_ne _ 44339 44338 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44339 : Fetch reentrantHookProg 44339 (.stx .b8 1 3 8) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44339 _ (by decide)]
  rw [arr_set_get_ne _ 44340 44339 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44340 : Fetch reentrantHookProg 44340 (.callSyscall invokeRust) := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  rw [arr_set_get_ne _ 44341 44340 _ (by decide)]
  apply arr_set_get_same
  simp

theorem reentrantHookProg_fetch_44341 : Fetch reentrantHookProg 44341 .exit := by
  refine ⟨by decide, ?_⟩
  unfold reentrantHookProg
  dsimp only
  apply arr_set_get_same
  simp

/-- Copy the 8-byte private caller slice `[40..48)` from `callerBuf` back over `calleeBuf`
using `SvmSyscalls.blitBytesSlice`, mirroring Agave's CPI write-back boundary that commits
only delegated public accounts `[0..40)`. -/
def mergePublicBytes (callerBuf calleeBuf : ByteArray) : ByteArray :=
  SvmSyscalls.blitBytesSlice calleeBuf offPrivate callerBuf offPrivate 8

theorem mergePublicBytes_size (callerBuf calleeBuf : ByteArray) :
    (mergePublicBytes callerBuf calleeBuf).size = calleeBuf.size :=
  SvmSyscalls.blitBytesSlice_size ..

theorem mergePublicBytes_get!_priv {callerBuf calleeBuf : ByteArray}
    (hc : callerBuf.size = 48) (ht : calleeBuf.size = 48)
    {i : Nat} (hi : hookWorldPrivBytes i) :
    (mergePublicBytes callerBuf calleeBuf).get! i = callerBuf.get! i := by
  unfold hookWorldPrivBytes at hi
  unfold mergePublicBytes
  rw [Contract.blit_get! calleeBuf offPrivate callerBuf offPrivate 8 (by rw [hc]; decide) (by rw [ht]; decide) i,
      ite_eq_left hi]
  congr 1; omega

theorem mergePublicBytes_get!_pub {callerBuf calleeBuf : ByteArray}
    (hc : callerBuf.size = 48) (ht : calleeBuf.size = 48)
    {i : Nat} (hi : i < offPrivate) :
    (mergePublicBytes callerBuf calleeBuf).get! i = calleeBuf.get! i := by
  unfold mergePublicBytes
  rw [Contract.blit_get! calleeBuf offPrivate callerBuf offPrivate 8 (by rw [hc]; decide) (by rw [ht]; decide) i,
      ite_eq_right (by unfold Contract.span; omega)]

theorem mergePublicBytes_readU64_pub {callerBuf calleeBuf : ByteArray}
    (hc : callerBuf.size = 48) (ht : calleeBuf.size = 48)
    {off : Nat} (hoff : off + 8 ≤ offPrivate) :
    readU64LE (mergePublicBytes callerBuf calleeBuf) off = readU64LE calleeBuf off := by
  unfold readU64LE readU32LE
  repeat rw [mergePublicBytes_get!_pub hc ht (by omega)]

theorem mergePublicBytes_hookPubInv {w : HookWorldState} {callerBuf calleeBuf : ByteArray}
    (hc : callerBuf.size = 48) (hpub : hookPubInv w calleeBuf) :
    hookPubInv w (mergePublicBytes callerBuf calleeBuf) := by
  obtain ⟨ht, hsum, hfor, hlog⟩ := hpub
  refine ⟨by rw [mergePublicBytes_size, ht], ?_, ?_, ?_⟩
  · rw [mergePublicBytes_readU64_pub hc ht (by decide),
        mergePublicBytes_readU64_pub hc ht (by decide)]
    exact hsum
  · rw [mergePublicBytes_readU64_pub hc ht (by decide)]; exact hfor
  · rw [mergePublicBytes_readU64_pub hc ht (by decide)]; exact hlog

/-- Fresh Agave child-VM memory for a reentrant CPI call: clean isolated stack + public input
buffer at `base` with `extRegions = #[]`. -/
def childCpiMem (buf : ByteArray) : GuestMem :=
  { rodata := ⟨0x100000000, ByteArray.empty, false⟩
    stack  := ⟨0x200000000, ByteArray.empty, true⟩
    heap   := ⟨0x300000000, ByteArray.empty, true⟩
    input  := ⟨base, buf, true⟩
    extRegions := #[] }

/-- Concrete untrusted reentrant `TransferHook` behavior:
1. Credits foreign lamports (`offForeign`) by `+50` (when no overflow) and increments
   `offHookLogs` by `+1` (when no overflow) — advancing the Kripke public world `w ⊑ w'`!
2. If `offDepth > 0` and `offSrc ≥ 10`, decrements `offDepth` and **re-enters
   `reentrantHookProg` at `PC 44334`** in a fresh child VM frame (`childCpiMem buf2`),
   executing a full nested `-10/+10` transfer + nested hook CPI, then commits ONLY public
   bytes `[0..40)` via `mergePublicBytes`, preserving caller's private island! -/
def reentrantTransferHook : ReentrantHook := fun selfCall s =>
  let buf := s.mem.input.data
  if buf.size != 48 then .halt .syscallAbort s
  else
    let lam := readU64LE buf offForeign
    let logs := readU64LE buf offHookLogs
    let dep := readU64LE buf offDepth
    if lam.toNat + 50 ≥ 2^64 || logs.toNat + 1 ≥ 2^64 then .halt .syscallAbort s
    else
      let buf1 := writeBytesLE (writeBytesLE buf offForeign .b8 (lam + 50)) offHookLogs .b8 (logs + 1)
      if dep == 0 || (readU64LE buf1 offSrc).toNat < 10 || s.cu < 6 then
        let s1 := { s with mem := { s.mem with input := { s.mem.input with data := buf1 } } }
        .cont (s1.setReg 0 0)
      else
        let buf2 := writeBytesLE buf1 offDepth .b8 (dep - 1)
        let s_re : VmState := {
          regs := #[0, base, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
          pc := 44334
          cu := s.cu
          frames := #[]
          mem := childCpiMem buf2
        }
        match selfCall s_re with
        | .halt .ok t_re =>
          if t_re.mem.input.data.size != 48 then .halt .syscallAbort s
          else
            let merged := { s with
              cu := t_re.cu
              mem := { s.mem with input := { s.mem.input with
                data := mergePublicBytes buf t_re.mem.input.data } } }
            .cont (merged.setReg 0 0)
        | .halt c t_re =>
          if t_re.mem.input.data.size != 48 then .halt c { s with cu := t_re.cu }
          else
            .halt c { s with
              cu := t_re.cu
              mem := { s.mem with input := { s.mem.input with
                data := mergePublicBytes buf t_re.mem.input.data } } }
        | .cont t_re =>
          if t_re.mem.input.data.size != 48 then .halt .syscallAbort { s with cu := t_re.cu }
          else
            .halt .syscallAbort { s with
              cu := t_re.cu
              mem := { s.mem with input := { s.mem.input with
                data := mergePublicBytes buf t_re.mem.input.data } } }

/-! ### Concrete Non-Vacuous 2-Depth Reentrant Witness at `PC 44340` -/

/-- Build a 48-byte concrete input buffer with `(src, dst, foreignLamports, hookLogs, depth, priv)`. -/
def mkWitnessBuf (src dst foreign logs depth priv : UInt64) : ByteArray :=
  let b0 := zeroByteArray 48
  let b1 := writeBytesLE b0 offSrc .b8 src
  let b2 := writeBytesLE b1 offDst .b8 dst
  let b3 := writeBytesLE b2 offForeign .b8 foreign
  let b4 := writeBytesLE b3 offHookLogs .b8 logs
  let b5 := writeBytesLE b4 offDepth .b8 depth
  writeBytesLE b5 offPrivate .b8 priv

/-- Initial state for the 2-depth reentrant witness (`src=600, dst=400, foreign=100, logs=0,
depth=2, privateSentinel=0xCAFEBABE`, `cu=100`, `pc=44334`). -/
def witnessInitState : VmState :=
  { regs := #[0, base, 0, 0, 0, 0, 77, 88, 99, 111, 0x200001000]
    pc := 44334
    cu := 100
    frames := #[]
    mem := childCpiMem (mkWitnessBuf 600 400 100 0 2 0xCAFEBABE) }

/-- Executable reentrant syscall handler with depth budget `5` (more than sufficient for 2-depth
reentrancy: depth 0 → depth 1 → depth 2!). -/
def witnessSys : SyscallHandler :=
  reentrantSysFor reentrantHookProg invokeRust defaultSyscallHandler reentrantTransferHook 5


/-- Specialize only the eight fetches. This avoids reducing the padding in
the kernel. Even unexpected PCs retain their reference behavior. -/
private def hookSlot (pc : Nat) : Option Insn :=
  if pc = 44334 then some (.ldx .b8 2 1 0) else
  if pc = 44335 then some (.alu64Imm .sub 2 10) else
  if pc = 44336 then some (.stx .b8 1 2 0) else
  if pc = 44337 then some (.ldx .b8 3 1 8) else
  if pc = 44338 then some (.alu64Imm .add 3 10) else
  if pc = 44339 then some (.stx .b8 1 3 8) else
  if pc = 44340 then some (.callSyscall invokeRust) else
  if pc = 44341 then some .exit else
  reentrantHookProg.insns[pc]!

private theorem hookSlot_eq (pc : Nat) : hookSlot pc = reentrantHookProg.insns[pc]! := by
  unfold hookSlot
  split
  · subst pc; exact reentrantHookProg_fetch_44334.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44335.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44336.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44337.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44338.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44339.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44340.2.symm
  split
  · subst pc; exact reentrantHookProg_fetch_44341.2.symm
  rfl

private def hookRun (sys : SyscallHandler) : Nat → VmState → StepOutcome
  | 0, s => .halt .outOfCompute s
  | n+1, s =>
    match lower reentrantHookProg (hookSlot s.pc) sys s with
    | .halt c t => .halt c t
    | .cont t => hookRun sys n t

private theorem hookRun_eq : hookRun = runFuel reentrantHookProg := by
  funext sys fuel s
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [hookRun, runFuel, hookSlot_eq, lower_eq, fetch_eq]
    cases stepInsn reentrantHookProg sys s with
    | halt => rfl
    | cont t => exact ih t

private def witnessCheck (res : StepOutcome) : Bool :=
  match res with
  | .halt .ok t =>
    let buf := t.mem.input.data
    t.getReg 0 == 0 && t.frames.size == 0 && t.cu == 76 &&
    t.getReg 6 == 77 && t.getReg 7 == 88 && t.getReg 8 == 99 && t.getReg 9 == 111 &&
    readU64LE buf offSrc == 570 && readU64LE buf offDst == 430 &&
    readU64LE buf offForeign == 250 && readU64LE buf offHookLogs == 3 &&
    readU64LE buf offDepth == 0 && readU64LE buf offPrivate == 0xCAFEBABE && buf.size == 48
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem witness_run_exact :
    witnessCheck (runFuel reentrantHookProg witnessSys 101 witnessInitState) = true := by
  unfold witnessSys reentrantSysFor
  rw [← hookRun_eq]
  decide +kernel

/-- Stop before the call so its site is witnessed independently of its result. -/
private def advance (sys : SyscallHandler) : Nat → VmState → Option VmState
  | 0, s => some s
  | n+1, s =>
    match lower reentrantHookProg (hookSlot s.pc) sys s with
    | .halt .. => none
    | .cont t => advance sys n t

private theorem advance_sound (sys : SyscallHandler) {n : Nat} {s t : VmState}
    (h : advance sys n s = some t) (fuel : Nat) :
    runFuel reentrantHookProg sys (fuel + n) s = runFuel reentrantHookProg sys fuel t := by
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    rw [advance, hookSlot_eq, lower_eq, fetch_eq] at h
    rw [Nat.add_succ, runFuel]
    cases he : stepInsn reentrantHookProg sys s with
    | halt => rw [he] at h; cases h
    | cont u => rw [he] at h; exact ih h

theorem witness_site :
    Nonempty (Site reentrantHookProg witnessSys
      (runFuel reentrantHookProg witnessSys 101 witnessInitState)) := by
  have h : (match advance witnessSys 6 witnessInitState with
      | none => false
      | some t => t.pc == 44340 && decide (0 < t.cu)) = true := by decide +kernel
  cases he : advance witnessSys 6 witnessInitState with
  | none => rw [he] at h; cases h
  | some t =>
    rw [he] at h
    change (t.pc == 44340 && decide (0 < t.cu)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨⟨t, 94, h.1, by rw [h.1]; exact reentrantHookProg_fetch_44340,
      Int64.not_le.mpr h.2, advance_sound witnessSys he 95⟩⟩

/-- Three invocations each charge six transfer steps, one CPI and one exit.
The public world advances from (0,100) to (3,250) while preserving the sentinel. -/
theorem reentrant_depth2_witness :
    let origin := runFuel reentrantHookProg witnessSys 101 witnessInitState
    Nonempty (Site reentrantHookProg witnessSys origin) ∧
    ∃ out, origin = .halt .ok out ∧ out.getReg 0 = 0 ∧ out.frames = #[] ∧ out.cu = 76 ∧
      out.getReg 6 = 77 ∧ out.getReg 7 = 88 ∧ out.getReg 8 = 99 ∧ out.getReg 9 = 111 ∧
      readU64LE out.mem.input.data offSrc = 570 ∧
      readU64LE out.mem.input.data offDst = 430 ∧
      readU64LE out.mem.input.data offForeign = 250 ∧
      readU64LE out.mem.input.data offHookLogs = 3 ∧
      readU64LE out.mem.input.data offDepth = 0 ∧
      readU64LE out.mem.input.data offPrivate = 0xCAFEBABE ∧
      hookPubInv ⟨3, 250⟩ out.mem.input.data := by
  refine ⟨witness_site, ?_⟩
  have h := witness_run_exact
  cases he : runFuel reentrantHookProg witnessSys 101 witnessInitState with
  | cont => rw [he] at h; cases h
  | halt c t =>
    rw [he] at h
    cases c <;> simp only [witnessCheck, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0, fr⟩, cu⟩, r6⟩, r7⟩, r8⟩, r9⟩, src⟩, dst⟩, lam⟩, logs⟩, dep⟩, priv⟩, sz⟩ := h
    exact ⟨t, rfl, r0, Array.eq_empty_of_size_eq_zero fr, cu, r6, r7, r8, r9,
      src, dst, lam, logs, dep, priv, sz, by rw [src, dst]; decide,
      by rw [lam]; decide, by rw [logs]; decide⟩

#trjitt_verify_axioms loeb_induction
#trjitt_verify_axioms AgavePrivIsland.of_within
#trjitt_verify_axioms ValidBudget.step_tick
#trjitt_verify_axioms SafeProg.to_wpn
#trjitt_verify_axioms foreign_ownership_wall
#trjitt_verify_axioms loeb_reentrant_composition
#trjitt_verify_axioms reentrantSysFor_safe
#trjitt_verify_axioms safeProg_of_yield_safe
#trjitt_verify_axioms hook_pending_kripke_protected
#trjitt_verify_axioms reentrant_depth2_witness

end Trjitt.Decompile.StepIndexedCpi
