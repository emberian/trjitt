-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.KindWeave
import Trjitt.Decompile.KindUndo
import Trjitt.Ir.SlotSpecialize
import Trjitt.Ir.PackedSem

/-!
# Verified mid-execution partial handover (`Trjitt.Decompile.KindHandover`)

In a merged trace graph (`KindGraph.lean`), an unvisited branch terminates in `.miss`, forcing
the runtime to roll back every prefix write via the undo journal and restart execution of the
original program from `pc = 0`. On multi-branch DeFi contracts (e.g. swaps with long shared
account/header/curve validation prefixes followed by cold referral, tick-crossing, or slippage
branches), discarding a verified prefix wastes tens of thousands of compute units.

This module extends merged trace graphs with **verified mid-execution handover leaves**
(`HTree.handover pc regs units`):

* When a path reaches a clean cut-point (`σ.frames = []`, `σ.stale = []`, all 11 guest
  registers and remaining compute units tracked in `σ`), the graph emits `.handover` instead of
  `.miss`.
* `memRel_empty_eq` proves that an empty stale list (`σ.stale = []`) implies exact byte-for-byte
  equality of the entire `GuestMem` (stack, heap, rodata, input, and all `extRegions`).
* `FollowsH.sound` proves that whenever `hrun` returns `.handover hs`, the original program `P`
  reaches a concrete state `q` in `k` steps with exact PC, all 11 registers, exact remaining CU,
  empty call stack, exact memory, and exact return data (`MatchesHandover q hs`), so continuing
  `P` from `q` for any fuel `n` equals running `P` from `p₀` for `k + n`.
* `handover_packed_resume_sound` composes directly with `SlotSpecialize.resumeBase` and
  `liftVerifiedProgram`, proving that handing over to the packed IR image entered at
  `hs.pc` preserves every observable outcome (`OutcomeObsEq`) at every fuel, including every
  out-of-compute and fault boundary.
* `handover_journal_commit_sound` composes with `KindJournal.Takes`: at a handover cut-point
  `journalMemory` commits the staged prefix in place. On a miss it runs `undoProg` on the
  dirty memory and restores all account bytes, given the stored journal and undo ABI.
* `weaveH` / `knitH` / `knitH_follows` provide constructive proof-carrying graph synthesis with
  handover leaves (zero post-hoc re-checking), illustrated by a concrete multi-branch DeFi swap
  witness (`defiSwapProg`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf
open Trjitt.Ir
open Trjitt.Ir.SlotSpecialize

/-! ## 1. Exact memory equality when no stores are stale -/

theorem byteArray_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have hi := h i h1
    show da[i] = db[i]
    rw [← getElem!_pos da i h1, ← getElem!_pos db i h2]
    exact hi

theorem memRegion_ext_of_sameReg {r s : MemRegion} (hs : SameReg r s)
    (hb : ∀ i, i < r.data.size → r.data.get! i = s.data.get! i) : r = s := by
  cases r with | mk vr dr wr =>
  cases s with | mk vs ds ws =>
  obtain ⟨hv, hsz, hw⟩ := hs
  dsimp only at hv hsz hw hb
  subst hv; subst hw
  congr 1
  exact byteArray_ext_get! hsz hb

/-- When `σ.stale = []`, `MemRel (InStale []) p m` implies exact equality of the entire
    `GuestMem` across stack, heap, rodata, input, and all `extRegions`. -/
theorem memRel_empty_eq {p m : GuestMem} (h : MemRel (InStale []) p m) : p = m := by
  have hno : ∀ a, ¬ InStale [] a := fun _ ⟨_, hs, _⟩ => nomatch hs
  have hreg : ∀ ix, regionAt p ix = regionAt m ix := fun ix =>
    memRegion_ext_of_sameReg (h.lay.reg ix) (fun i hi => h.byte ix i hi (hno _))
  cases p with | mk rp sp hp ip ep =>
  cases m with | mk rm sm hm im em =>
  have e_ro : rp = rm := hreg (.flat .rodata)
  have e_st : sp = sm := hreg (.flat .stack)
  have e_hp : hp = hm := hreg (.flat .heap)
  have e_in : ip = im := hreg (.flat .input)
  have e_ex : ep = em := by
    apply Array.ext
    · exact h.lay.count
    · intro i h1 h2
      have hi := hreg (.ext i)
      simp only [regionAt] at hi
      rwa [getElem!_pos ep i h1, getElem!_pos em i h2] at hi
  subst e_ro; subst e_st; subst e_hp; subst e_in; subst e_ex
  rfl

theorem int64_toUInt64_toInt64 (c : Int64) : c.toUInt64.toInt64 = c := by
  apply Int64.toBitVec_inj.mp
  rfl

/-! ## 2. Trace graphs with verified handover leaves -/

/-- A merged trace tree extended with mid-execution `.handover` leaves. -/
inductive HTree where
  | op (o : GOp) (k : HTree)
  | br (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : HTree)
  | jump (j : Nat) (args : Array Vl)
  | done (r0 units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (j : Nat) (args : Array Vl)
  | handover (pc : Nat) (regs : Array Vl) (units : Vl)
  | miss
  deriving DecidableEq, Repr, Inhabited

def hwrap (os : List GOp) (t : HTree) : HTree := os.foldr .op t

/-- A merged trace graph with handover leaves (node 0 is the program entry). -/
structure HGraph where
  nodes : Array HTree
  deriving Inhabited

/-- Result of running one handover-enabled tree. -/
inductive HRes where
  | jump (j : Nat) (ρ : Vals) (m : GuestMem)
  | done (r0 units : UInt64) (m : GuestMem)
  | call (h : UInt32) (regs : Array UInt64) (units : UInt64) (j : Nat) (args : Array Vl)
      (ρ : Vals) (m : GuestMem)
  | handover (pc : Nat) (regs : Array UInt64) (units : UInt64) (m : GuestMem)

def htree (ver : Version) : HTree → Vals → GuestMem → Option HRes
  | .op o t, ρ, m => (gop ver ρ m o).bind fun q => htree ver t q.1 q.2
  | .br w32 c a b yes no, ρ, m =>
      if jccV w32 c (a.ev ρ) (b.ev ρ) then htree ver yes ρ m else htree ver no ρ m
  | .jump j args, ρ, m => some (.jump j (args.map (·.ev ρ)) m)
  | .done r u, ρ, m => some (.done (r.ev ρ) (u.ev ρ) m)
  | .call h regs u j args, ρ, m => some (.call h (regs.map (·.ev ρ)) (u.ev ρ) j args ρ m)
  | .handover pc regs u, ρ, m => some (.handover pc (regs.map (·.ev ρ)) (u.ev ρ) m)
  | .miss, _, _ => none

theorem htree_hwrap (ver : Version) (t : HTree) :
    ∀ (os : List GOp) (ρ : Vals) (m : GuestMem),
      htree ver (hwrap os t) ρ m = (gops ver os ρ m).bind fun q => htree ver t q.1 q.2
  | [], _, _ => rfl
  | o :: l, ρ, m => by
    simp only [hwrap, List.foldr_cons, htree, gops, Option.bind_assoc]
    congr 1; funext q; exact htree_hwrap ver t l q.1 q.2

/-- Run handover-enabled graph nodes up to a call, exit, or handover. -/
def hseg (ver : Version) (G : HGraph) : Nat → Nat → Vals → GuestMem → Option HRes
  | 0, _, _, _ => none
  | n + 1, j, ρ, m =>
    match htree ver (G.nodes.getD j .miss) ρ m with
    | some (.jump j' ρ' m') => hseg ver G n j' ρ' m'
    | r => r

/-- Concrete architectural VM snapshot exported at a verified handover cut-point. -/
structure HandoverState where
  pc : Nat
  regs : Array UInt64
  units : UInt64
  mem : GuestMem
  returnData : ByteArray
  returnProgramId : ByteArray

/-- Either the trace graph finished the program (`.done`), or it paused at a verified
    mid-execution cut-point (`.handover`) ready to resume the compiled program at `hs.pc`. -/
inductive HOutcome where
  | done (out : Outcome)
  | handover (hs : HandoverState)

/-- Execute a handover-enabled trace graph from node `j`. `none` denotes an early miss (requiring
    rollback) or fuel exhaustion; `some (.handover hs)` denotes a verified mid-execution cut-point
    with non-negative remaining compute units. -/
def hrun (ver : Version) (sys : SyscallHandler) (G : HGraph) (f : Nat) :
    Nat → Nat → Vals → GuestMem → ByteArray → ByteArray → Option HOutcome
  | 0, _, _, _, _, _ => none
  | n + 1, j, ρ, m, rd, rp =>
    match hseg ver G f j ρ m with
    | some (.done r u m') => some (.done ⟨r, u, m', rd, rp⟩)
    | some (.handover pc rs u m') =>
      if u.toNat < 2 ^ 63 then some (.handover ⟨pc, rs, u, m', rd, rp⟩) else none
    | some (.call h regs u j' args ρ' m') =>
      if u.toNat < 2 ^ 63 then
        match sys h (seen regs u m' rd rp) with
        | .cont q =>
          hrun ver sys G f n j'
            (args.map (·.ev ((ρ'.push q.regs[0]!).push q.cu.toUInt64)))
            q.mem q.returnData q.returnProgramId
        | .halt _ _ => none
      else none
    | _ => none

/-! ## 3. Cut-point handover check & exact state reconstruction -/

/-- Decidable check that symbolic state `σ` cleanly supports handing over execution directly to
    compiled sBPF code at `pc`: matching `pc` in bounds, empty call stack, zero stale stores,
    all 11 registers tracked, and compute units tracked. -/
def handoverOk (P : VerifiedProgram) (σ : KSt) (pc : Nat) (regs : Array Vl) (u : Vl) : Bool :=
  decide (σ.pc = pc) && decide (pc < P.numSlots) && σ.frames.isEmpty && σ.stale.isEmpty &&
  decide (regs.size = 11) &&
  (List.range 11).all (fun r => σ.regs.getD r none == some (regs.getD r (.k 0))) &&
  (σ.units == some u)

/-- Exact architectural match between a concrete `VmState` `q` and a `HandoverState` `hs`. -/
structure MatchesHandover (q : VmState) (hs : HandoverState) : Prop where
  pc : q.pc = hs.pc
  regs : q.regs = hs.regs
  cu : q.cu = hs.units.toInt64
  frames : q.frames = #[]
  mem : q.mem = hs.mem
  returnData : q.returnData = hs.returnData
  returnProgramId : q.returnProgramId = hs.returnProgramId

theorem handoverOk_sound {P : VerifiedProgram} {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem}
    {p : VmState} {pc : Nat} {regs : Array Vl} {u : Vl}
    (hok : handoverOk P σ pc regs u = true) (hr : KRel L σ ρ m p) :
    pc < P.numSlots ∧
    p.pc = pc ∧
    p.regs = regs.map (·.ev ρ) ∧
    p.cu = (u.ev ρ).toInt64 ∧
    p.frames = #[] ∧
    p.mem = m ∧
    σ.units = some u := by
  unfold handoverOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hpc, hlt⟩, hfr⟩, hst⟩, hsz⟩, hregs⟩, hu⟩ := hok
  have hpc' : p.pc = pc := hr.pc.trans hpc
  have hframes : p.frames = #[] := by
    have hf := hr.frames
    rw [hfr] at hf
    generalize hrev : p.frames.toList.reverse = fs at hf
    cases hf
    have := congrArg List.length hrev
    simp at this
    exact this
  have hmem : p.mem = m := by
    have hm := hr.mem
    rw [hst] at hm
    exact memRel_empty_eq hm
  have hcu : p.cu = (u.ev ρ).toInt64 := by
    have := (hr.units u hu).2
    rw [← this, int64_toUInt64_toInt64]
  have hreg_eq : p.regs = regs.map (·.ev ρ) := by
    apply Array.ext
    · rw [hr.psz, Array.size_map, hsz]
    · intro i h1 h2
      have hi11 : i < 11 := by rw [hr.psz] at h1; exact h1
      have hg := hregs i (List.mem_range.mpr hi11)
      have his := (hr.regs i hi11 _ hg).2
      have hgetp : p.regs[i]! = p.regs[i] := getElem!_pos p.regs i h1
      have hgetr : regs.getD i (.k 0) = regs[i]'(by omega) := by
        simp [Array.getD_eq_getD_getElem?, show i < regs.size by omega]
      rw [hgetp, hgetr] at his
      simpa [Array.getElem_map] using his
  exact ⟨hlt, hpc', hreg_eq, hcu, hframes, hmem, hu⟩

/-! ## 4. Soundness of handover-enabled trace trees and graphs -/

/-- Inductive soundness witness that an `HTree` follows `P` from symbolic state `σ` up to jumps,
    exits, calls, misses, or verified mid-execution handover cut-points. -/
inductive TracksH (P : VerifiedProgram) (L : Lims) (C : CallSpec) (A : Array KSt) :
    Nat → KSt → HTree → Prop
  | miss {n σ} : TracksH P L C A n σ .miss
  | jump {n σ j args τ} : A[j]? = some τ → entails σ τ args = true →
      TracksH P L C A n σ (.jump j args)
  | call {n σ h regs u j args} : callOk P C A σ (.call h regs u j args) = true →
      TracksH P L C A (n + 1) σ (.call h regs u j args)
  | handover {n σ pc regs u} : handoverOk P σ pc regs u = true →
      TracksH P L C A n σ (.handover pc regs u)
  | ops {n σ os σ' t} : kstep P L σ (wrap os .miss) = some (.one σ' .miss) →
      TracksH P L C A n σ' t → TracksH P L C A (n + 1) σ (hwrap os t)
  | branch {n σ w32 c a b σ₁ σ₂ y z} :
      kstep P L σ (.br w32 c a b .miss .miss) = some (.two σ₁ .miss σ₂ .miss) →
      TracksH P L C A n σ₁ y → TracksH P L C A n σ₂ z →
      TracksH P L C A (n + 1) σ (.br w32 c a b y z)
  | halt {n σ r u} : kstep P L σ (.done r u) = some .halt →
      TracksH P L C A (n + 1) σ (.done r u)
  | ask {n σ w32 c a b yes no} : a.ok σ.n = true → b.ok σ.n = true →
      TracksH P L C A n (σ.side w32 c a b true) yes →
      TracksH P L C A n (σ.side w32 c a b false) no →
      TracksH P L C A (n + 1) σ (.br w32 c a b yes no)
  | peek {n σ w a t} : a.ok σ.n = true → σ.fresh a w.bytes.toNat = true →
      TracksH P L C A n (σ.peek w a) t →
      TracksH P L C A (n + 1) σ (.op (.load w a) t)
  | pay {n σ w a x t} : σ.owes L w a x = true →
      TracksH P L C A n (σ.pay w a) t →
      TracksH P L C A (n + 1) σ (.op (.store w a x) t)
  | bytes {n σ ps last σ' os t} : direct P L C σ ps last = some (σ', os) →
      TracksH P L C A n σ' t →
      TracksH P L C A (n + charge) σ (hwrap os t)

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims}

/-- Units invariant for `HRes`. Unlike `.done` and `.call`, a `.handover` may occur after `k = 0`
    instructions in the current node (e.g., immediately at a cold branch entry). -/
def UnitsH (A : Array KSt) (u : UInt64) (k : Nat) : HRes → Prop
  | .jump j ρ' _ =>
      ∃ (τ : KSt) (v : Vl), A[j]? = some τ ∧ ρ'.size = τ.n ∧ τ.units = some v ∧
        v.ok ρ'.size = true ∧ v.ev ρ' = less u k
  | .done _ v _ => 0 < k ∧ v = less u k
  | .call _ _ v _ _ _ _ => 0 < k ∧ v = less u k
  | .handover _ _ v _ => v = less u k

/-- Operational meaning of running one handover-enabled tree for `k` compute units. -/
def DoesH (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (C : CallSpec) (A : Array KSt)
    (p : VmState) (k : Nat) : HRes → Prop
  | .jump j ρ' m' =>
      ∃ q, Reach P sys p q ∧ q.cu.toInt = p.cu.toInt - k ∧ SameData p q ∧
        ∀ τ, A[j]? = some τ → KRel L τ ρ' m' q
  | .done r _ m' =>
      ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = r ∧
        z.cu.toInt = p.cu.toInt - k ∧ SameData p z ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem m'
  | .call h rs v j args ρ' m' =>
      ∃ q σ regs u, Reach P sys p q ∧ 0 < q.cu ∧ q.cu.toInt = p.cu.toInt - (k - 1 : Nat) ∧
        SameData p q ∧ KRel L σ ρ' m' q ∧ callOk P C A σ (.call h regs u j args) = true ∧
        rs = regs.map (·.ev ρ') ∧ v = u.ev ρ'
  | .handover pc rs v m' =>
      ∃ q, Reach P sys p q ∧ q.cu.toInt = p.cu.toInt - k ∧ SameData p q ∧
        pc < P.numSlots ∧ MatchesHandover q ⟨pc, rs, v, m', p.returnData, p.returnProgramId⟩

def HRes.ends : HRes → Prop
  | .jump .. => False
  | _ => True

def HRes.chargesLast : HRes → Prop
  | .done .. | .call .. => True
  | _ => False

theorem DoesH.cons {C : CallSpec} {A : Array KSt} {p q : VmState} {k c : Nat}
    (h : stepInsn P sys p = .cont q) (hcu : q.cu.toInt = p.cu.toInt - c) (hd : SameData p q) :
    ∀ {res : HRes}, (res.chargesLast → 0 < k) →
      DoesH P sys L C A q k res → DoesH P sys L C A p (k + c) res := by
  have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans hd.1, h.2.trans hd.2⟩
  intro res
  cases res with
  | jump j ρ' m' =>
    rintro - ⟨z, h1, h2, h3, h4⟩
    exact ⟨z, .cons h h1, by omega, tr h3, h4⟩
  | done r v m' =>
    rintro hk ⟨z, w, h1, h2, h3, h4, h5, h6⟩
    exact ⟨z, w, .cons h h1, h2, h3, by omega, tr h5, h6⟩
  | call x rs v j args ρ' m' =>
    rintro hk ⟨z, σ, regs, u, h1, h2, h3, h4, h5⟩
    have := hk trivial
    exact ⟨z, σ, regs, u, .cons h h1, h2, by omega, tr h4, h5⟩
  | handover pc rs v m' =>
    rintro - ⟨z, h1, h2, h3, h4, h5⟩
    refine ⟨z, .cons h h1, by omega, tr h3, h4, ?_⟩
    exact ⟨h5.pc, h5.regs, h5.cu, h5.frames, h5.mem, h5.returnData.trans hd.1, h5.returnProgramId.trans hd.2⟩

private theorem ops_eval_extract {os : List GOp} {σ σ' : KSt} {ρ : Vals} {m : GuestMem}
    (hg : P.cfg.enableStackFrameGaps = false)
    (hs : kstep P L σ (wrap os .miss) = some (.one σ' .miss)) (hn : ρ.size = σ.n)
    {q : Vals × GuestMem} (hq : gops P.version os ρ m = some q) :
    q.1.size = σ'.n ∧
    (∀ v, σ.units = some v → v.ok ρ.size = true →
      ∃ v', σ'.units = some v' ∧ v'.ok q.1.size = true ∧ v'.ev q.1 = v.ev ρ + (0 - 1)) ∧
    (∀ p, 0 < p.cu → KRel L σ ρ m p →
      ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu = p.cu - 1 ∧ KRel L σ' q.1 q.2 p') := by
  obtain ⟨h1, _⟩ := kstep_ops hs
  rcases ops_sound (sys := sys) (m := m) hg hs hn (.jump 0 (allVars σ'.n)) with ⟨hf, _⟩ | ⟨ρ', m', f1, f2, f3, _, _, f4⟩
  · rw [gtree_wrap, hq] at hf; simp [gtree] at hf
  · have hpair := ops_end hq f1 (by rw [hn, h1]) f2
    cases hpair
    exact ⟨f2, f3, f4⟩

private theorem branch_n {w32 : Bool} {c : JmpCond} {a b : Vl} {σ σ₁ σ₂ : KSt}
    (hs : kstep P L σ (.br w32 c a b .miss .miss) = some (.two σ₁ .miss σ₂ .miss)) :
    σ₁.n = σ.n ∧ σ₂.n = σ.n := by
  have br : ∀ {w : Bool} {c' : JmpCond} {x z : Option Vl} {taken nx : Nat},
      kstep.branch σ w c' x z taken nx (.br w32 c a b .miss .miss) = some (.two σ₁ .miss σ₂ .miss) →
      σ₁.n = σ.n ∧ σ₂.n = σ.n := by
    intro w c' x z taken nx h
    unfold kstep.branch at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; exact ⟨side_n .., side_n ..⟩
      · cases h
    · cases h
  unfold kstep at hs
  by_cases hlt : σ.pc ≥ P.numSlots
  · rw [ite_eq_left hlt] at hs; cases hs
  rw [ite_eq_right hlt] at hs
  cases hi : P.insns[σ.pc]! with
  | none => rw [hi] at hs; cases hs
  | some i =>
    rw [hi] at hs
    dsimp only at hs
    cases i with
    | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact br hs
    | _ =>
      exfalso
      dsimp only at hs
      repeat' split at hs
      all_goals first
        | (cases hs; done)
        | (rw [Option.map_eq_some_iff] at hs; obtain ⟨_, _, hs⟩ := hs; cases hs)

private theorem branch_eval_extract {w32 : Bool} {c : JmpCond} {a b : Vl}
    {σ σ₁ σ₂ : KSt} {ρ : Vals} {m : GuestMem}
    (hg : P.cfg.enableStackFrameGaps = false)
    (hs : kstep P L σ (.br w32 c a b .miss .miss) = some (.two σ₁ .miss σ₂ .miss))
    (hn : ρ.size = σ.n) :
    (jccV w32 c (a.ev ρ) (b.ev ρ) = true ∧
      ρ.size = σ₁.n ∧
      (∀ v, σ.units = some v → v.ok ρ.size = true →
        ∃ v', σ₁.units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ + (0 - 1)) ∧
      (∀ p, 0 < p.cu → KRel L σ ρ m p →
        ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu = p.cu - 1 ∧ KRel L σ₁ ρ m p')) ∨
    (jccV w32 c (a.ev ρ) (b.ev ρ) = false ∧
      ρ.size = σ₂.n ∧
      (∀ v, σ.units = some v → v.ok ρ.size = true →
        ∃ v', σ₂.units = some v' ∧ v'.ok ρ.size = true ∧ v'.ev ρ = v.ev ρ + (0 - 1)) ∧
      (∀ p, 0 < p.cu → KRel L σ ρ m p →
        ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu = p.cu - 1 ∧ KRel L σ₂ ρ m p')) := by
  obtain ⟨hn1, hn2⟩ := branch_n hs
  have hs' := branch_two hs (.jump 0 (allVars σ₁.n)) (.jump 1 (allVars σ₂.n))
  rcases kstep_sound (sys := sys) (m := m) hg hs' hn with ⟨ρ', m', f1, f2, f3, _, _, f4⟩ | ⟨ρ', m', f1, f2, f3, _, _, f4⟩
  · simp only [gtree] at f1
    split at f1
    · rename_i hcond
      simp only [Option.some.injEq, Res.jump.injEq, true_and] at f1
      have hsz : ρ.size = σ₁.n := hn.trans hn1.symm
      rw [← hsz, allVars_ev, hsz, ← f2, allVars_ev] at f1
      obtain ⟨rfl, rfl⟩ := f1
      exact .inl ⟨hcond, f2, f3, f4⟩
    · simp only [Option.some.injEq, Res.jump.injEq] at f1
      exact absurd f1.1 (by decide)
  · simp only [gtree] at f1
    split at f1
    · simp only [Option.some.injEq, Res.jump.injEq] at f1
      exact absurd f1.1 (by decide)
    · rename_i hcond
      simp only [Option.some.injEq, Res.jump.injEq, true_and] at f1
      have hsz : ρ.size = σ₂.n := hn.trans hn2.symm
      rw [← hsz, allVars_ev, hsz, ← f2, allVars_ev] at f1
      obtain ⟨rfl, rfl⟩ := f1
      exact .inr ⟨by simpa using hcond, f2, f3, f4⟩

set_option maxRecDepth 4000 in
/-- **Tree soundness with handover**: every result of `htree` (jump, exit, syscall, or handover)
    is faithfully realized by the sBPF program `P`. -/
theorem tracksH_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C)
    {A : Array KSt} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    {n : Nat} {σ : KSt} {t : HTree} (h : TracksH P L C A n σ t) :
    ∀ {ρ : Vals} {m : GuestMem} {res : HRes} {v : Vl},
      htree P.version t ρ m = some res → ρ.size = σ.n → σ.units = some v → v.ok ρ.size = true →
      ∃ k, k ≤ n ∧ UnitsH A (v.ev ρ) k res ∧
        ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res := by
  have stepLift :
      ∀ {n : Nat} {σ σ' : KSt} {t' : HTree} {ρ ρ' : Vals} {m m' : GuestMem} {res : HRes} {v : Vl},
        (∀ x, P.insns[σ.pc]! ≠ some (.callSyscall x)) →
        (∀ {ρ : Vals} {m : GuestMem} {res : HRes} {v : Vl},
          htree P.version t' ρ m = some res → ρ.size = σ'.n → σ'.units = some v → v.ok ρ.size = true →
          ∃ k, k ≤ n ∧ UnitsH A (v.ev ρ) k res ∧
            ∀ p, KRel L σ' ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res) →
        htree P.version t' ρ' m' = some res →
        ρ'.size = σ'.n →
        σ.units = some v →
        v.ok ρ.size = true →
        (∀ v, σ.units = some v → v.ok ρ.size = true →
          ∃ v', σ'.units = some v' ∧ v'.ok ρ'.size = true ∧ v'.ev ρ' = v.ev ρ + (0 - 1)) →
        (∀ p, 0 < p.cu → KRel L σ ρ m p →
          ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu = p.cu - 1 ∧ KRel L σ' ρ' m' p') →
        ∃ k, k ≤ n + 1 ∧ UnitsH A (v.ev ρ) k res ∧
          ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res := by
    intro n σ σ' t' ρ ρ' m m' res v hns ih ht' hsz hv hu fu fstep
    obtain ⟨v', u0, u1, u2⟩ := fu v hv hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht' hsz u0 u1
    rw [u2] at h2
    have hcl : res.chargesLast → 0 < k := by
      intro hc
      cases res with
      | jump => cases hc
      | handover => cases hc
      | done => exact h2.1
      | call => exact h2.1
    refine ⟨k + 1, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_succ]; exact a5⟩
      | done => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
      | call => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
      | handover => show _ = _; rw [less_succ]; exact h2
    · have hpos := cu_steps hcu (Nat.succ_pos k)
      obtain ⟨p', s1, s2, s3⟩ := fstep p hpos hr
      have hcu' : p'.cu.toInt = p.cu.toInt - 1 := by rw [s2]; exact cu_pred hpos
      exact DoesH.cons (c := 1) s1 hcu' (step_data s1 (by rw [hr.pc]; exact hns)) hcl (h3 p' s3 (by omega))
  induction h with
  | miss => intro ρ m res v ht; simp [htree] at ht
  | @jump n σ j args τ hτ h =>
    intro ρ m res v ht hn hv hu
    simp only [htree, Option.some.injEq] at ht
    subst ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hA _ τ hτ).2
    obtain ⟨g1, g2, v', g3, g4⟩ := entails_units (ρ := ρ) (hA _ τ hτ).1 h hw
    rw [hv] at g3; cases g3
    refine ⟨0, by omega, ⟨τ, w, hτ, g1, hw, g2, by rw [less_zero]; exact g4⟩,
      fun p hr _ => ⟨p, .refl p, by simp, ⟨rfl, rfl⟩, fun τ' hτ' => ?_⟩⟩
    rw [hτ] at hτ'; cases hτ'
    exact entails_sound (hA _ τ hτ).1 h hr
  | @call n σ h regs u j args hok =>
    intro ρ m res v ht hn hv hu
    have hok' := hok
    unfold callOk at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h5⟩, -⟩, -⟩ := hok'
    simp only [htree, Option.some.injEq] at ht
    subst ht
    refine ⟨1, by omega, ⟨by omega, ?_⟩,
      fun p hr hcu => ⟨p, σ, regs, u, .refl p, cu_steps hcu (by omega), by simp, ⟨rfl, rfl⟩, hr, hok, rfl, rfl⟩⟩
    rw [hv] at h5
    simp only [Option.map_some, Option.some.injEq] at h5
    rw [h5, Vl.ev_plus, show 1 = 0 + 1 from rfl, less_succ, less_zero]
  | @handover n σ pc regs u hok =>
    intro ρ m res v ht hn hv hu
    simp only [htree, Option.some.injEq] at ht
    subst ht
    have hok' := hok
    unfold handoverOk at hok'
    simp only [Bool.and_eq_true, beq_iff_eq] at hok'
    have hu_eq : σ.units = some u := hok'.2
    rw [hv] at hu_eq; cases hu_eq
    refine ⟨0, by omega, by show _ = _; rw [less_zero], fun p hr _ => ?_⟩
    obtain ⟨hlt, hpc, hregs, hcu, hfr, hmem, _⟩ := handoverOk_sound hok hr
    exact ⟨p, .refl p, by simp, ⟨rfl, rfl⟩, hlt, ⟨hpc, hregs, hcu, hfr, hmem, rfl, rfl⟩⟩
  | @ops n σ os σ' t hs _ ih =>
    intro ρ m res v ht hn hv hu
    rw [htree_hwrap, Option.bind_eq_some_iff] at ht
    obtain ⟨q, hq, ht'⟩ := ht
    obtain ⟨hsz, fu, fstep⟩ := ops_eval_extract hg hs hn hq
    exact stepLift (kstep_notcall hs) ih ht' hsz hv hu fu fstep
  | @branch n σ w32 c a b σ₁ σ₂ y z hs _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    rcases branch_eval_extract (sys := sys) (m := m) hg hs hn with ⟨hc, hsz, fu, fstep⟩ | ⟨hc, hsz, fu, fstep⟩
    · simp only [htree, hc, ↓reduceIte] at ht
      exact stepLift (kstep_notcall hs) ih₁ ht hsz hv hu fu fstep
    · simp only [htree, hc, Bool.false_eq_true, ↓reduceIte] at ht
      exact stepLift (kstep_notcall hs) ih₂ ht hsz hv hu fu fstep
  | @halt n σ r u hs =>
    intro ρ m res v ht hn hv hu
    obtain ⟨r', u', e1, e2, e3⟩ := kstep_sound (sys := sys) (m := m) hg hs hn
    simp only [gtree, Option.some.injEq, Res.done.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    simp only [htree, Option.some.injEq] at ht
    subst ht
    refine ⟨1, by omega, ⟨by omega, by rw [show 1 = 0 + 1 from rfl, less_succ, less_zero]; exact e2 v hv⟩,
      fun p hr hcu => ?_⟩
    have hpos := cu_steps hcu (by omega)
    obtain ⟨q, s1, s2, s3, sd, s4, s5⟩ := e3 p hpos hr
    exact ⟨p, q, .refl p, s1, s2, by rw [s3, cu_pred hpos]; rfl, sd, s4, s5⟩
  | @bytes n σ ps last σ' os t hs _ ih =>
    intro ρ m res v ht hn hv hu
    rw [htree_hwrap, Option.bind_eq_some_iff] at ht
    obtain ⟨q, hq, ht⟩ := ht
    obtain ⟨g1, g2, g3, g4⟩ := direct_sound hC hs hn hq
    obtain ⟨u1, u2⟩ := g2 v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht g1 (by rw [g3, hv]; rfl) (Vl.ok_plus (0 - 11) u1)
    rw [Vl.ev_plus, u2] at h2
    have hcl : res.chargesLast → 0 < k := by
      intro hc
      cases res with
      | jump => cases hc
      | handover => cases hc
      | done => exact h2.1
      | call => exact h2.1
    refine ⟨k + charge, by omega, ?_, fun p hr hcu => ?_⟩
    · cases res with
      | jump => obtain ⟨τ, w, a1, a2, a3, a4, a5⟩ := h2; exact ⟨τ, w, a1, a2, a3, a4, by rw [less_charge]; exact a5⟩
      | done => exact ⟨by have := h2.1; omega, by rw [less_charge]; exact h2.2⟩
      | call => exact ⟨by have := h2.1; omega, by rw [less_charge]; exact h2.2⟩
      | handover => show _ = _; rw [less_charge]; exact h2
    · have hch : charge = 11 := rfl
      obtain ⟨p', s1, s2, s3, s4, s5⟩ := g4 p hr (by omega)
      exact DoesH.cons (c := charge) s1 (by omega) ⟨s3, s4⟩ hcl (h3 p' s5 (by omega))
  | @peek n σ w a t ha hf _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [htree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := ht
    have ha : a.ok ρ.size = true := by rw [hn]; exact ha
    obtain ⟨u1, u2⟩ := Grows.push ρ x v hu
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [KSt.peek, (bound_same _ _ _ _).1]; simp [hn])
      (by rw [KSt.peek, (bound_same _ _ _ _).2]; exact hv) u1
    refine ⟨k, by omega, by rw [← u2]; exact h2, fun p hr hcu => h3 p ?_ hcu⟩
    have K := hr.push x
    have ev : (Vl.v σ.n 0).ev (ρ.push x) = x := by rw [← hn]; exact Vl.ev_new ρ x
    refine KRel.bound (σ := { σ with n := σ.n + 1, cells := ⟨a, w, .v σ.n 0⟩ :: σ.cells })
      { K with cells := fun c hc => ?_ } (by simp [Vl.ok, hn]) (UInt64.zero_le) (by rw [ev]; exact load_le hx)
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨(Grows.push ρ x a ha).1, by simp [Vl.ok, hn], ?_⟩
      show p.mem.load w (a.ev (ρ.push x)) = some ((Vl.v σ.n 0).ev (ρ.push x))
      rw [Vl.ev_push ha, hr.mem.load w _ (fresh_sound hr.bnds hf), hx, ← hn, Vl.ev_new]
    · exact (hr.cells c hc).push x
  | @pay n σ w a x t ho _ ih =>
    intro ρ m res v ht hn hv hu
    simp only [htree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨_, ⟨m', hm, rfl⟩, ht⟩ := ht
    obtain ⟨e1, e2⟩ := pay_same σ w a
    obtain ⟨k, h1, h2, h3⟩ := ih ht (by rw [e1]; exact hn) (by rw [e2]; exact hv) hu
    exact ⟨k, by omega, h2, fun p hr hcu => h3 p (hr.pay ho hm) hcu⟩
  | @ask n σ w32 c a b yes no ha hb _ _ ih₁ ih₂ =>
    intro ρ m res v ht hn hv hu
    have half : ∀ (s : Bool) (t' : HTree), jccV w32 c (a.ev ρ) (b.ev ρ) = s →
        htree P.version t' ρ m = some res →
        (∀ {ρ : Vals} {m : GuestMem} {res : HRes} {v : Vl},
          htree P.version t' ρ m = some res → ρ.size = (σ.side w32 c a b s).n →
          (σ.side w32 c a b s).units = some v → v.ok ρ.size = true →
          ∃ k, k ≤ n ∧ UnitsH A (v.ev ρ) k res ∧
            ∀ p, KRel L (σ.side w32 c a b s) ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res) →
        ∃ k, k ≤ n + 1 ∧ UnitsH A (v.ev ρ) k res ∧
          ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res := by
      intro s t' hj ht' ih
      obtain ⟨v', u1, u2, u3⟩ := side_units hj hv hu
      obtain ⟨k, h1, h2, h3⟩ := ih ht' (hn.trans (side_n ..).symm) u1 u2
      exact ⟨k, by omega, by rw [← u3]; exact h2,
        fun p hr hcu => h3 p (hr.side (by rw [hn]; exact ha) (by rw [hn]; exact hb) hj) hcu⟩
    simp only [htree] at ht
    split at ht
    · rename_i hj; exact half true yes hj ht ih₁
    · rename_i hj; exact half false no (by simpa using hj) ht ih₂

set_option maxRecDepth 4000 in
/-- **Segment soundness with handover**: running from node to node ends at a call, exit, or
    verified handover cut-point. -/
theorem hseg_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C)
    {G : HGraph} {A : Array KSt} {F : Nat}
    (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → TracksH P L C A F τ (G.nodes.getD j .miss))
    {res : HRes} :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (τ : KSt) (v : Vl),
      hseg P.version G n j ρ m = some res → A[j]? = some τ → ρ.size = τ.n →
      τ.units = some v → v.ok ρ.size = true →
      res.ends ∧ ∃ k, k ≤ n * F ∧ UnitsH A (v.ev ρ) k res ∧
        ∀ p, KRel L τ ρ m p → (k : Int) ≤ p.cu.toInt → DoesH P sys L C A p k res
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [hseg] at h
  | n + 1, j, ρ, m, τ, v, h, hτ, hn, hv, hu => by
    unfold hseg at h
    split at h
    · rename_i j' ρ' m₁ ht
      obtain ⟨k, h1, ⟨τ', v', g1, g2, gv, g3, g4⟩, h3⟩ := tracksH_sound hg hC hA (hc _ τ hτ) ht hn hv hu
      obtain ⟨he, l, i2, i3, i4⟩ := hseg_sound hg hC hA hc n j' ρ' m₁ τ' v' h g1 g2 gv g3
      refine ⟨he, k + l, by rw [Nat.succ_mul]; omega, ?_, fun p hr hcu => ?_⟩
      · cases res with
        | jump => cases he
        | done => exact ⟨by have := i3.1; omega, by rw [i3.2, g4, less_less]⟩
        | call => exact ⟨by have := i3.1; omega, by rw [i3.2, g4, less_less]⟩
        | handover => show _ = _; rw [i3, g4, less_less]
      obtain ⟨q, s1, s2, s3, s4⟩ := h3 p hr (by omega)
      have := i4 q (s4 τ' g1) (by omega)
      have tr : ∀ {z}, SameData q z → SameData p z := fun h => ⟨h.1.trans s3.1, h.2.trans s3.2⟩
      cases res with
      | jump => cases he
      | done =>
        have hl := i3.1
        obtain ⟨q', z, t1, t2, t3, t4, t5, t6⟩ := this
        exact ⟨q', z, s1.trans t1, t2, t3, by omega, tr t5, t6⟩
      | call =>
        have hl := i3.1
        obtain ⟨q', σ, regs, u, t1, t2, t3, t4, t5⟩ := this
        exact ⟨q', σ, regs, u, s1.trans t1, t2, by omega, tr t4, t5⟩
      | handover pc rs v m' =>
        obtain ⟨q', t1, t2, t3, t4, t5⟩ := this
        exact ⟨q', s1.trans t1, by omega, tr t3, t4,
          ⟨t5.pc, t5.regs, t5.cu, t5.frames, t5.mem, t5.returnData.trans s3.1, t5.returnProgramId.trans s3.2⟩⟩
    · rename_i hnj
      have he : res.ends := by
        cases res with
        | jump j' ρ' m' => exact absurd h (hnj j' ρ' m')
        | done => trivial
        | call => trivial
        | handover => trivial
      obtain ⟨k, h1, h2, h3⟩ := tracksH_sound hg hC hA (hc _ τ hτ) h hn hv hu
      exact ⟨he, k, by rw [Nat.succ_mul]; omega, h2, h3⟩

/-- Non-negative remaining compute units for a finished outcome (always `True` for `.handover`,
    since `hrun` checks `u.toNat < 2 ^ 63` before returning `.handover`). -/
def HOutcome.unitsOk : HOutcome → Prop
  | .done o => o.units.toNat < 2 ^ 63
  | .handover _ => True

/-- **Graph execution soundness with handover**: either `hrun` finishes the program (`.done`) or
    it reaches a verified mid-execution cut-point (`.handover hs`) whose state `q` matches `hs`
    byte-for-byte across registers, CU, call stack, memory, and return data. -/
theorem hrun_sound (hg : P.cfg.enableStackFrameGaps = false) {C : CallSpec} (hC : Obeys sys C)
    {G : HGraph} {A : Array KSt} {F f : Nat} (hf : f * F < 2 ^ 62)
    (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true)
    (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → TracksH P L C A F τ (G.nodes.getD j .miss))
    {out : HOutcome} (ho : out.unitsOk) :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (p : VmState) (τ : KSt),
      hrun P.version sys G f n j ρ m p.returnData p.returnProgramId = some out →
      A[j]? = some τ → KRel L τ ρ m p → 0 ≤ p.cu.toInt →
      match out with
      | .done o =>
        ∃ q z, Reach P sys p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = o.r0 ∧
          z.cu.toUInt64 = o.units ∧ z.returnData = o.returnData ∧
          z.returnProgramId = o.returnProgramId ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem o.mem
      | .handover hs =>
        ∃ q, Reach P sys p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs
  | 0, _, _, _, _, _, h, _, _, _ => by simp [hrun] at h
  | n + 1, j, ρ, m, p, τ, h, hτ, hr, hcu => by
    unfold hrun at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hA j τ hτ).2
    split at h
    · rename_i r u m' hs
      cases h
      obtain ⟨-, k, k1, ⟨k2, k3⟩, k4⟩ := hseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
      rw [← (hr.units v hv).2] at k3
      obtain ⟨p1, p2⟩ := paid hcu (by omega) k3 ho
      obtain ⟨q, z, s1, s2, s3, s4, s5, s6, s7⟩ := k4 p hr p1
      have hz : 0 ≤ z.cu.toInt := by omega
      have := toUInt64_nonneg hz
      exact ⟨q, z, s1, s2, s3, UInt64.toNat_inj.mp (by dsimp only at p2 ⊢; omega), s5.1, s5.2, s6, s7⟩
    · rename_i pc rs u m' hs
      split at h
      · rename_i hu
        cases h
        obtain ⟨-, k, k1, k3, k4⟩ := hseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
        rw [← (hr.units v hv).2] at k3
        obtain ⟨p1, _⟩ := paid hcu (by omega) k3 hu
        obtain ⟨q, s1, _, _, s4, s5⟩ := k4 p hr p1
        exact ⟨q, s1, s4, s5⟩
      · cases h
    · rename_i c rs u j' args ρ' m' hs
      split at h
      · rename_i hu
        split at h
        · rename_i z hz
          obtain ⟨-, k, k1, ⟨k2, k3⟩, k4⟩ := hseg_sound hg hC hA hc f j ρ m τ v hs hτ hr.vars hv (hr.units v hv).1
          rw [← (hr.units v hv).2] at k3
          obtain ⟨p1, _⟩ := paid hcu (by omega) k3 hu
          obtain ⟨q, σ, regs, w, s1, s2, s3, s4, s5, s6, rfl, rfl⟩ := k4 p hr p1
          rw [← s4.1, ← s4.2] at hz
          obtain ⟨p', τ', t1, t2, t3, t4, t5, t6⟩ := call_step hC (fun j τ h => (hA j τ h).1) s5 s2 s6 hz
          rw [← t4, ← t5] at h
          have hnn : 0 ≤ p'.cu.toInt := by rw [t3]; exact hC.units c _ z (toInt64_nonneg hu) hz
          have ih := hrun_sound hg hC hf hA hc ho n j' _ _ p' τ' h t2 t6 hnn
          cases out with
          | done o =>
            obtain ⟨q', z', u1, u2, u3⟩ := ih
            exact ⟨q', z', s1.trans (.cons t1 u1), u2, u3⟩
          | handover hs =>
            obtain ⟨q', u1, u2, u3⟩ := ih
            exact ⟨q', s1.trans (.cons t1 u1), u2, u3⟩
        · cases h
      · cases h
    · cases h

/-- A handover-enabled graph that follows the program `P`. -/
structure FollowsH (P : VerifiedProgram) (L : Lims) (S : CallSpec) (G : HGraph) (A : Array KSt)
    (F : Nat) : Prop where
  gaps : P.cfg.enableStackFrameGaps = false
  wf : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true ∧ τ.units.isSome = true
  start : ∃ σ, A[0]? = some σ ∧ entails (startSt P L) σ (startArgs L) = true
  nodes : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → TracksH P L S A F τ (G.nodes.getD j .miss)

/-- **End-to-end handover soundness (`FollowsH.sound`).**
    From any valid initial VM state `p` (`Starts P L p`):
    * If `hrun` returns `.done o`, `P` halts `.ok` with the same `r0`, remaining CU, return data,
      and account bytes.
    * If `hrun` returns `.handover hs`, `P` takes `k` prefix steps to a concrete state `q` matching
      `hs` identically (`MatchesHandover q hs`), and for every continuation fuel `e`,
      `runFuel P sys (k + e) p = runFuel P sys e q`. -/
theorem FollowsH.sound {S : CallSpec} (hS : Obeys sys S) {G : HGraph} {A : Array KSt} {F : Nat}
    (hC : FollowsH P L S G A F) {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {out : HOutcome}
    (h : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out)
    (ho : out.unitsOk) :
    match out with
    | .done o =>
      ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = o.r0 ∧
        z.cu.toUInt64 = o.units ∧ z.returnData = o.returnData ∧
        z.returnProgramId = o.returnProgramId ∧ SameAccounts z.mem o.mem
    | .handover hs =>
      ∃ k q, Steps P sys k p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs ∧
        ∀ e, runFuel P sys (k + e) p = runFuel P sys e q := by
  obtain ⟨σ, hσ, h0⟩ := hC.start
  have e := entails_sound (hC.wf 0 σ hσ).1 h0 (begins_rel hp.begins)
  rw [startArgs_ev hp.begins, hp.vals] at e
  have hres := hrun_sound hC.gaps hS hf hC.wf hC.nodes ho n 0 _ _ p σ h hσ e hcu
  cases out with
  | done o =>
    obtain ⟨q, z, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7, s8⟩ := hres
    refine ⟨k + 1, z, fun e => ?_, s3, s4, s5, s6, accounts_same s7 s8⟩
    rw [Nat.add_assoc, s1.run, Nat.add_comm 1 e, runFuel, s2]
  | handover hs =>
    obtain ⟨q, ⟨k, s1⟩, hlt, hm⟩ := hres
    exact ⟨k, q, s1, hlt, hm, fun e => s1.run⟩

/-! ## 5. Direct composition with compiled `PackedIrProg` resumption & journal commit -/

/-- **Packed IR handover (`handover_packed_resume_sound`).**
    Composes `FollowsH.sound` with `liftVerifiedProgram` and `SlotSpecialize.resumeBase`:
    when a handover-enabled trace graph hits `.handover hs`, entering the compiled packed IR
    image `resumeBase (liftVerifiedProgram P) hs.pc` directly at `q` (with `MatchesHandover q hs`)
    produces an observationally identical outcome (`OutcomeObsEq`) to running `P` from `pc = 0`
    for `k + e` steps, for every continuation fuel `e` (including every OOC or fault boundary). -/
theorem handover_packed_resume_sound {S : CallSpec} (hS : Obeys sys S)
    {G : HGraph} {A : Array KSt} {F : Nat} (hC : FollowsH P L S G A F)
    (hlift : LiftExact P)
    (hag : ∀ i, i < (liftVerifiedProgram P).numSlots →
      DirectEntries.agrees (liftVerifiedProgram P) i = true)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F < 2 ^ 62) (hcu : 0 ≤ p.cu.toInt)
    {hs : HandoverState}
    (h : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId =
      some (.handover hs)) :
    ∃ k q, Steps P sys k p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs ∧
      ∀ e, OutcomeObsEq
        (packedSemantics.runFuel (resumeBase (liftVerifiedProgram P) hs.pc) sys e q)
        (runFuel P sys (k + e) p) := by
  obtain ⟨k, q, hsteps, hlt, hmatch, hcont⟩ := hC.sound hS hp hf hcu h trivial
  refine ⟨k, q, hsteps, hlt, hmatch, fun e => ?_⟩
  have h1 := resumeBase_run (liftVerifiedProgram P) hs.pc hag sys e q
  have h2 := runPackedIrFuel_lift_eq_sbpf P hlift sys e q
  rw [h2, ← hcont e] at h1
  exact h1

/-- Run the actual undo image on the journal left by a failed prefix. The logical
    journal is `hJ.takes`, with zero-address slots filtered out. Keep the byte
    relation from `undo_all` through the final jump, move and exit. -/
theorem rollback_journal {Y : Lay} {m₀ m : GuestMem} {es : List (UInt64 × UInt64)}
    (hY : Y.wf L = true) (h0 : World L m₀) (hJ : Jnl L Y m₀ es m)
    {u : VmState} (hu : UndoStarts Y m u) :
    ∃ k z, k ≤ 9 * Y.pairs + 3 ∧ (∀ e, runFuel undoProg sys (k + e) u = .halt .ok z) ∧
      MemRel (OwnAddr L) z.mem m₀ ∧ SameAccounts z.mem m₀ := by
  obtain ⟨-, -, -, -, i0, -, -, -, -, -, -, -, -, i9, i10⟩ := undo_code
  have hW := h0.same hJ.takes.lay
  have hc := hu.units
  have g0 : Go sys u 0 0 (fun r => u.regs[r]!) m := ⟨u, .nil u, by simp, hu.pc, hu.size, hu.frames, hu.mem, fun _ _ => rfl⟩
  obtain ⟨n, R, m', h1, h2, h3, h4, h5⟩ := undo_all hY Y.pairs 0 _ m es g0 hu.regs.1 hu.regs.2
    ⟨hJ.room, Nat.le_refl _, hJ.held, hJ.free, hJ.away, hJ.takes, hW⟩ (by omega)
  have t := h2.jccr (by omega) (by decide) (by decide) i0
  rw [show evalJcc64 .eq (R (1 : Reg).toNat) (R (2 : Reg).toNat) = true by rw [show R (1 : Reg).toNat = Y.jnl from h3, show R (2 : Reg).toNat = Y.jnl from h4]; simp [evalJcc64]] at t
  obtain ⟨w, s1, s2, s3, s4, s5, s6, -⟩ := t.alu (by omega) (by decide) (by decide) i9 (v := 1) rfl
  have hpos : 0 < w.cu := by rw [Int64.lt_iff_toInt_lt, s2]; show (0 : Int) < _; omega
  have e : stepInsn undoProg sys w = .halt .ok { w with cu := w.cu - 1 } := by
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hpos), ite_eq_right (slots_ok s3 (by decide)), s3]
    show (match undoProg.insns[10]! with | none => _ | some i => _) = _
    rw [i10]
    dsimp only
    rw [ite_eq_right (by simp [s5])]
  refine ⟨n + 1 + 1 + 1, { w with cu := w.cu - 1 }, by omega, fun k => ?_, ?_⟩
  · rw [Nat.add_assoc, s1.run, Nat.add_comm 1 k, runFuel, e]
  · change MemRel _ w.mem _ ∧ SameAccounts w.mem _
    rw [s6]
    exact ⟨h5, accounts_same (h0.same h5.lay) h5⟩

/-- Account memory selected at the host boundary. A positive outcome commits
    in place, even with zero undo fuel. Only a miss executes the undo image. -/
def journalMemory (sys : SyscallHandler) (result : Option HOutcome) (fuel : Nat) (u : VmState) :
    Option GuestMem :=
  match result with
  | some (.handover hs) => some hs.mem
  | some (.done out) => some out.mem
  | none =>
    match runFuel undoProg sys fuel u with
    | .halt .ok z => some z.mem
    | _ => none

/-- Execution to an explicit miss leaf. Failed operations and exhausted
fuel have no constructor. The last index is memory at the leaf. -/
inductive TreeMiss (ver : Version) : HTree → Vals → GuestMem → GuestMem → Prop
  | leaf {ρ m} : TreeMiss ver .miss ρ m m
  | op {o t ρ m ρ' m' z} : gop ver ρ m o = some (ρ', m') →
      TreeMiss ver t ρ' m' z → TreeMiss ver (.op o t) ρ m z
  | branch {w c a b y n ρ m z} :
      TreeMiss ver (if jccV w c (a.ev ρ) (b.ev ρ) then y else n) ρ m z →
      TreeMiss ver (.br w c a b y n) ρ m z

theorem TreeMiss.none {v t ρ m z} (h : TreeMiss v t ρ m z) : htree v t ρ m = none := by
  induction h with
  | leaf => rfl
  | op e _ ih => simp only [htree, e, Option.bind_some, ih]
  | branch _ ih =>
    rw [htree]
    split at ih <;> rename_i e <;> simpa only [e, Bool.false_eq_true, ↓reduceIte] using ih

/-- The actual jump chain to a miss within a positive-fuel segment. -/
inductive SegmentMiss (v : Version) (G : HGraph) :
    Nat → Nat → Vals → GuestMem → GuestMem → Prop
  | here {f j ρ m z} : j < G.nodes.size → TreeMiss v (G.nodes.getD j .miss) ρ m z →
      SegmentMiss v G (f + 1) j ρ m z
  | jump {f j ρ m i σ m' z} :
      htree v (G.nodes.getD j .miss) ρ m = some (.jump i σ m') →
      SegmentMiss v G f i σ m' z → SegmentMiss v G (f + 1) j ρ m z

theorem SegmentMiss.none {v G f j ρ m z} (h : SegmentMiss v G f j ρ m z) :
    hseg v G f j ρ m = none := by
  induction h with
  | here _ h => rw [hseg, h.none]
  | jump e _ ih => rw [hseg, e]; exact ih

/-- A miss in this segment or after a sequence of continuing syscalls. -/
inductive RunMiss (v : Version) (sys : SyscallHandler) (G : HGraph) (f : Nat) :
    Nat → Nat → Vals → GuestMem → ByteArray → ByteArray → GuestMem → Prop
  | here {n j ρ m rd rp z} : SegmentMiss v G f j ρ m z →
      RunMiss v sys G f (n + 1) j ρ m rd rp z
  | call {n j ρ m rd rp z h regs u i args σ m' q} :
      hseg v G f j ρ m = some (.call h regs u i args σ m') → u.toNat < 2 ^ 63 →
      sys h (seen regs u m' rd rp) = .cont q →
      RunMiss v sys G f n i (args.map (·.ev ((σ.push q.regs[0]!).push q.cu.toUInt64)))
        q.mem q.returnData q.returnProgramId z →
      RunMiss v sys G f (n + 1) j ρ m rd rp z

theorem RunMiss.none {v G f n j ρ m rd rp z} (h : RunMiss v sys G f n j ρ m rd rp z) :
    hrun v sys G f n j ρ m rd rp = none := by
  induction h with
  | here e => rw [hrun, e.none]
  | call e hu hc _ ih => simp only [hrun, e, hu, ↓reduceIte, hc, ih]

/-- Undo consumes the pairs held in the memory reached at this miss. -/
theorem RunMiss.rollback {v G f n j ρ m rd rp z} (h : RunMiss v sys G f n j ρ m rd rp z)
    {Y : Lay} {ps : List (UInt64 × UInt64)} {u : VmState}
    (hw : World L m) (hy : Y.wf L = true) (_hf : Y.free = false)
    (log : Jnl L Y m ps z) (start : UndoStarts Y z u) :
    hrun v sys G f n j ρ m rd rp = Option.none ∧
    ∃ k w, (∀ e, runFuel undoProg sys (k + e) u = .halt .ok w) ∧ SameAccounts w.mem m := by
  obtain ⟨k, w, _, halted, _, accounts⟩ := rollback_journal (sys := sys) hy hw log start
  exact ⟨h.none, k, w, halted, accounts⟩

/-- Commit a handover in place or run the undo image on a miss. Both clauses concern
    the same invocation. The graph interpreter returns `none` on a miss (including
    exhaustion) and erases the dirty memory. The host supplies that memory and the
    physical journal `Jnl`, which includes `Takes` for exactly its live entries.
    For an explicit miss the last clause tracks the leaf memory through
    jumps and calls, ruling out a mere exhaustion report. -/
theorem handover_journal_commit_sound {S : CallSpec} (hS : Obeys sys S)
    {G : HGraph} {A : Array KSt} {F : Nat} (hC : FollowsH P L S G A F)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F < 2 ^ 62) (hcu : 0 ≤ p.cu.toInt) :
    let result := hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId
    (∀ hs ps, result = some (.handover hs) → Takes L p.mem ps hs.mem →
      ∃ k q, Steps P sys k p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs ∧ q.mem = hs.mem ∧
        (∀ fuel u, journalMemory sys result fuel u = some q.mem) ∧ SameLay q.mem p.mem ∧
        (∀ ix, (regionAt q.mem ix).writable = false →
          (regionAt q.mem ix).data = (regionAt p.mem ix).data) ∧
        ∀ e, runFuel P sys (k + e) p = runFuel P sys e q) ∧
    (result = none → ∀ Y m_dirty ps u, Y.wf L = true → Jnl L Y p.mem ps m_dirty →
      UndoStarts Y m_dirty u →
      ∃ k z, k ≤ 9 * Y.pairs + 3 ∧ (∀ e, runFuel undoProg sys (k + e) u = .halt .ok z) ∧
        (∀ e, journalMemory sys result (k + e) u = some z.mem) ∧
        MemRel (OwnAddr L) z.mem p.mem ∧ SameAccounts z.mem p.mem) ∧
    (∀ (m : GuestMem) (Y : Lay) ps u,
      RunMiss P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId m →
      Y.wf L = true → Y.free = false → Jnl L Y p.mem ps m → UndoStarts Y m u →
      result = none ∧ ∃ k w, (∀ e, runFuel undoProg sys (k + e) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) := by
  intro result
  refine ⟨?_, ?_, fun _ _ _ _ miss hy hn log start => miss.rollback hp.world hy hn log start⟩
  rotate_left
  · intro missed Y m_dirty ps u hY hJ hu
    obtain ⟨k, z, bound, run, restored⟩ := rollback_journal (sys := sys) hY hp.world hJ hu
    exact ⟨k, z, bound, run, fun e => by rw [missed, journalMemory, run e], restored⟩
  intro hs ps h hjnl
  obtain ⟨k, q, hsteps, hpc, hmatch, hcont⟩ := hC.sound hS hp hf hcu h trivial
  exact ⟨k, q, hsteps, hpc, hmatch, hmatch.mem,
    fun _ _ => by rw [h, journalMemory, hmatch.mem],
    by rw [hmatch.mem]; exact hjnl.lay,
    by rw [hmatch.mem]; exact hjnl.fixed, hcont⟩

namespace MissExample

def limits : Lims := { stack := 24, heap := 0 }
def layout : Lay := { ret := 0, units := 0x200000010, jnl := 0x200000000, pairs := 1 }

/-- One prelogged word at the base of input. -/
def mem (b : UInt8) : GuestMem where
  rodata := ⟨0, .empty, false⟩
  stack := ⟨0x200000000, ⟨#[0,0,0,0,4,0,0,0, 5,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0]⟩, true⟩
  heap := ⟨0x300000000, .empty, true⟩
  input := ⟨0x400000000, ⟨#[b,0,0,0,0,0,0,0]⟩, true⟩

def graph : HGraph := ⟨#[.op (.store .b1 (.k 0x400000000) (.k 9)) .miss]⟩
def undo : VmState := {
  regs := #[0,0x200000010,0x200000000,0,0,0,0,0,0,0,0]
  pc := 0, cu := 12, frames := #[], mem := mem 9 }

private theorem ext_empty (i : Nat) : regionAt (mem 5) (.ext i) = default := by
  rw [regionAt, getElem!_neg _ i (by change ¬ i < 0; omega)]

private theorem world : World limits (mem 5) := by
  have active (ix : RIx) (i : Nat) (h : i < (regionAt (mem 5) ix).data.size) :
      ix = .flat .stack ∨ ix = .flat .input := by
    cases ix with
    | ext j => rw [ext_empty] at h; exact absurd h (Nat.not_lt_zero _)
    | flat r => cases r <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (Nat.not_lt_zero _)
  refine ⟨?_, ?_, ⟨rfl, Nat.le_refl _, rfl⟩, ⟨rfl, Nat.le_refl _, rfl⟩, rfl,
    (fun _ _ h => nomatch h), (fun h => nomatch h)⟩
  · intro ix jx i j ne hi hj
    rcases active ix i hi with rfl | rfl <;> rcases active jx j hj with rfl | rfl
    · exact absurd rfl ne
    · change i < 24 at hi
      change 0x200000000 + i ≠ 0x400000000 + j
      omega
    · change j < 24 at hj
      change 0x400000000 + i ≠ 0x200000000 + j
      omega
    · exact absurd rfl ne
  · intro ix
    cases ix with
    | ext j => rw [ext_empty]; decide
    | flat r => cases r <;> decide

private theorem prelogged : Jnl limits layout (mem 5) [(0x400000000,5)] (mem 5) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j) e h
    · cases h; exact ⟨rfl, rfl⟩
    · simp at h
  · intro j lo hi
    change 1 ≤ j at lo
    change j < 1 at hi
    omega
  · intro e he _
    obtain rfl := List.mem_singleton.mp he
    exact .inr (by decide)
  · exact (Takes.refl limits (mem 5)).push world.apart (a := 0x400000000) (v := 5) rfl

/-- A store changes input byte 5 to 9 before a miss. The one-pair undo
program starts on byte 9, halts successfully and restores byte 5. -/
theorem miss_after_one_write :
    RunMiss .v0 defaultSyscallHandler graph 1 1 0 #[0, 12] (mem 5) .empty .empty (mem 9) ∧
    Jnl limits layout (mem 5) [(0x400000000,5)] (mem 9) ∧
    UndoStarts layout (mem 9) undo ∧ undo.mem.input.data.get! 0 = 9 ∧
    ∃ k z, (∀ e, runFuel undoProg defaultSyscallHandler (k + e) undo = .halt .ok z) ∧
      SameAccounts z.mem (mem 5) ∧ z.mem.input.data.get! 0 = 5 := by
  have miss : RunMiss .v0 defaultSyscallHandler graph 1 1 0 #[0, 12] (mem 5) .empty .empty (mem 9) :=
    .here (.here (by decide) (.op (ρ' := #[0, 12]) (m' := mem 9) rfl .leaf))
  have start : UndoStarts layout (mem 9) undo :=
    ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, by decide⟩
  have hy : layout.wf limits = true := by decide
  have store : (mem 5).store .b1 0x400000000 9 = some (mem 9) := rfl
  have log := prelogged.change hy (store_rel store) (by
    intro x hx
    change 0x400000000 ≤ x ∧ x < 0x400000000 + 1 at hx
    refine ⟨.inr (by change 0x200000010 ≤ x; omega), .inr ⟨_, List.mem_cons_self .., by decide, ?_⟩⟩
    change 0x400000000 ≤ x ∧ x < 0x400000000 + 8
    omega) (fun _ h => store_fixed store h)
  obtain ⟨_, k, z, run, same⟩ := miss.rollback world hy rfl log start
  refine ⟨miss, log, start, rfl, k, z, run, same, ?_⟩
  exact same.2 (.flat .input) (by decide) (by decide) 0 (by rw [(same.1.reg _).2.1]; decide)

end MissExample

end

/-! ## 6. Constructive proof-carrying weaving with handover leaves -/

/-- Pre-linked handover tree whose edges still carry their arrival symbolic state `KSt`. -/
inductive BHTree where
  | op (o : GOp) (k : BHTree)
  | br (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : BHTree)
  | edge (σ : KSt)
  | done (r0 units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (σ : KSt)
  | handover (pc : Nat) (regs : Array Vl) (units : Vl)
  | miss
  deriving Inhabited

/-- Adviser actions for constructive weaving, extended with `.handover`. -/
inductive HAdvice where
  | ops (os : List GOp)
  | bytes (ps : List Piece) (last : List GOp)
  | branch (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : Bool)
  | ask (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : Bool)
  | peek (w : MemWidth) (a : Vl)
  | pay (w : MemWidth) (a x : Vl)
  | edge (visit : Nat)
  | done (r0 units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (visit : Nat)
  | handover (pc : Nat) (regs : Array Vl) (units : Vl)
  | pretend (τ : KSt)
  | stop
  deriving Inhabited

def BHTree.wrap (os : List GOp) (t : BHTree) : BHTree := os.foldr .op t

section
variable (P : VerifiedProgram) (L : Lims) (C : CallSpec) {α β : Type}
  (adv : KSt → β → α → HAdvice × (β × β) × α)

/-- Constructively follow `P` from `σ`, emitting verified `.handover` cut-points wherever the
    adviser requests handover at a clean state (`handoverOk`). Untrusted advice that fails
    `handoverOk` degrades safely to `.miss`. -/
def weaveH : Nat → KSt → β → α → BHTree × α
  | 0, _, _, g => (.miss, g)
  | n + 1, σ, b, g =>
    match adv σ b g with
    | (.ops os, b, g) =>
      match kstep P L σ (wrap os .miss) with
      | some (.one τ .miss) => let r := weaveH n τ b.1 g; (.wrap os r.1, r.2)
      | _ => (.miss, g)
    | (.bytes ps last, b, g) =>
      match direct P L C σ ps last with
      | some (τ, os) =>
        if charge ≤ n + 1 then let r := weaveH (n + 1 - charge) τ b.1 g; (.wrap os r.1, r.2)
        else (.miss, g)
      | none => (.miss, g)
    | (.branch w32 c x z y m, b, g) =>
      match kstep P L σ (.br w32 c x z .miss .miss) with
      | some (.two σ₁ .miss σ₂ .miss) =>
        let r := if y then weaveH n σ₁ b.1 g else (.miss, g)
        let s := if m then weaveH n σ₂ b.2 r.2 else (.miss, r.2)
        (.br w32 c x z r.1 s.1, s.2)
      | _ => (.miss, g)
    | (.ask w32 c x z y m, b, g) =>
      if x.ok σ.n ∧ z.ok σ.n then
        let r := if y then weaveH n (σ.side w32 c x z true) b.1 g else (.miss, g)
        let s := if m then weaveH n (σ.side w32 c x z false) b.2 r.2 else (.miss, r.2)
        (.br w32 c x z r.1 s.1, s.2)
      else (.miss, g)
    | (.peek w a, b, g) =>
      if a.ok σ.n && σ.fresh a w.bytes.toNat then
        let r := weaveH n (σ.peek w a) b.1 g; (.op (.load w a) r.1, r.2)
      else (.miss, g)
    | (.pay w a x, b, g) =>
      if σ.owes L w a x then let r := weaveH n (σ.pay w a) b.1 g; (.op (.store w a x) r.1, r.2)
      else (.miss, g)
    | (.edge v, _, g) => (.edge { σ with visit := v }, g)
    | (.done r u, _, g) => (match kstep P L σ (.done r u) with | some .halt => .done r u | _ => .miss, g)
    | (.call h regs u v, _, g) =>
      (if callFits P C σ h regs u then .call h regs u { σ.after C h with visit := v } else .miss, g)
    | (.handover pc regs u, _, g) =>
      (if handoverOk P σ pc regs u then .handover pc regs u else .miss, g)
    | (.pretend τ, b, g) => (.miss, (weaveH n τ b.1 g).2)
    | (.stop, _, g) => (.miss, g)
termination_by n => n
decreasing_by all_goals simp_wf; try (simp only [charge]; omega)

end

def BHTree.link (A : Array KSt) (tgt : KSt → Nat × Array Vl) : BHTree → HTree
  | .op o k => .op o (k.link A tgt)
  | .br w32 c a b y n => .br w32 c a b (y.link A tgt) (n.link A tgt)
  | .edge σ => match arrive A tgt σ with | some (j, args) => .jump j args | none => .miss
  | .done r u => .done r u
  | .call h regs u σ => match arrive A tgt σ with | some (j, args) => .call h regs u j args | none => .miss
  | .handover pc regs u => .handover pc regs u
  | .miss => .miss

section
variable {P : VerifiedProgram} {L : Lims} {C : CallSpec} {α β : Type}
  {adv : KSt → β → α → HAdvice × (β × β) × α}

theorem BHTree.link_wrap (A : Array KSt) (tgt : KSt → Nat × Array Vl) (t : BHTree) :
    ∀ os, (BHTree.wrap os t).link A tgt = hwrap os (t.link A tgt)
  | [] => rfl
  | o :: l => congrArg (HTree.op o) (BHTree.link_wrap A tgt t l)

/-- **Constructive weaving soundness**: every tree produced by `weaveH` satisfies `TracksH`,
    regardless of untrusted adviser behavior. -/
theorem weaveH_tracks (A : Array KSt) (tgt : KSt → Nat × Array Vl) :
    ∀ (n : Nat) (σ : KSt) (b : β) (g : α),
      TracksH P L C A n σ ((weaveH P L C adv n σ b g).1.link A tgt)
  | 0, _, _, _ => by unfold weaveH; exact .miss
  | n + 1, σ, b, g => by
    have side : ∀ (y : Bool) (τ : KSt) (b : β) (g : α),
        TracksH P L C A n τ ((if y then weaveH P L C adv n τ b g else (.miss, g)).1.link A tgt) := by
      intro y τ b g
      cases y
      · exact .miss
      · exact weaveH_tracks A tgt n τ b g
    unfold weaveH
    split
    · split
      · rename_i hs
        dsimp only
        rw [BHTree.link_wrap]
        exact .ops hs (weaveH_tracks A tgt n _ _ _)
      · exact .miss
    · split
      · rename_i τ os hs
        split
        · rename_i hn
          dsimp only
          rw [BHTree.link_wrap]
          have key : ∀ t, TracksH P L C A (n + 1 - charge) τ t →
              TracksH P L C A (n + 1) σ (hwrap os t) := fun t h => by
            have := TracksH.bytes hs h
            rwa [Nat.sub_add_cancel hn] at this
          exact key _ (weaveH_tracks A tgt (n + 1 - charge) τ _ _)
        · exact .miss
      · exact .miss
    · split
      · rename_i hs
        exact .branch hs (side _ _ _ _) (side _ _ _ _)
      · exact .miss
    · split
      · rename_i ha
        exact .ask ha.1 ha.2 (side _ _ _ _) (side _ _ _ _)
      · exact .miss
    · split
      · rename_i ha
        rw [Bool.and_eq_true] at ha
        exact .peek ha.1 ha.2 (weaveH_tracks A tgt n _ _ _)
      · exact .miss
    · split
      · rename_i ha
        exact .pay ha (weaveH_tracks A tgt n _ _ _)
      · exact .miss
    · simp only [BHTree.link]
      split
      · rename_i ha; obtain ⟨τ, h1, h2⟩ := arrive_ok ha; exact .jump h1 h2
      · exact .miss
    · dsimp only
      split
      · rename_i hs; exact .halt hs
      · exact .miss
    · dsimp only
      split
      · rename_i hf
        simp only [BHTree.link]
        split
        · rename_i ha
          obtain ⟨τ, h1, h2⟩ := arrive_ok ha
          refine .call ?_
          unfold callFits at hf
          unfold callOk
          dsimp only
          rw [h1]
          dsimp only
          rw [Bool.and_eq_true]
          exact ⟨hf, h2⟩
        · exact .miss
      · exact .miss
    · dsimp only
      split
      · rename_i hok; exact .handover hok
      · exact .miss
    · exact .miss
    · exact .miss
termination_by n => n
decreasing_by all_goals simp_wf; try (simp only [charge]; omega)

/-- A constructively woven handover tree carrying its proof of `TracksH`. -/
structure WovenH (P : VerifiedProgram) (L : Lims) (C : CallSpec) (n : Nat) where
  σ : KSt
  tree : BHTree
  tracks : ∀ A tgt, TracksH P L C A n σ (tree.link A tgt)

def WovenH.make (P : VerifiedProgram) (L : Lims) (C : CallSpec)
    (adv : KSt → β → α → HAdvice × (β × β) × α) (n : Nat) (σ : KSt) (b : β) (g : α) :
    WovenH P L C n × α :=
  let r := weaveH P L C adv n σ b g
  (⟨σ, r.1, fun A tgt => weaveH_tracks A tgt n σ b g⟩, r.2)

def WovenH.start (P : VerifiedProgram) (L : Lims) (C : CallSpec) (n : Nat) : WovenH P L C n :=
  ⟨startSt P L, .edge (startSt P L), fun A tgt => by
    simp only [BHTree.link]
    split
    · rename_i ha; obtain ⟨τ, h1, h2⟩ := arrive_ok ha; exact .jump h1 h2
    · exact .miss⟩

instance {n : Nat} : Inhabited (WovenH P L C n) := ⟨.start P L C n⟩

def WovenH.state {n : Nat} (w : WovenH P L C n) : KSt :=
  if w.σ.fit L then w.σ else startSt P L

def WovenH.node {n : Nat} (w : WovenH P L C n) (A : Array KSt) (tgt : KSt → Nat × Array Vl) : HTree :=
  if w.σ.fit L then w.tree.link A tgt else .miss

/-- Knit constructively woven handover trees into a verified `HGraph`. -/
def knitH {n : Nat} (ws : Array (WovenH P L C n)) (tgt : KSt → Nat × Array Vl) :
    HGraph × Array KSt :=
  let ws := #[WovenH.start P L C n] ++ ws
  let A := ws.map (·.state)
  (⟨ws.map (·.node A tgt)⟩, A)

private theorem stateH_wf {n : Nat} (w : WovenH P L C n) :
    w.state.wf L = true ∧ w.state.units.isSome = true := by
  have key : ∀ {τ : KSt}, τ.fit L = true → τ.wf L = true ∧ τ.units.isSome = true :=
    fun h => by simpa [KSt.fit] using h
  unfold WovenH.state
  split
  · rename_i h; exact key h
  · exact key (start_fit P L)

/-- **Every graph knitted from `WovenH` trees follows `P` (`knitH_follows`).** -/
theorem knitH_follows (hg : P.cfg.enableStackFrameGaps = false) {n : Nat}
    (ws : Array (WovenH P L C n)) (tgt : KSt → Nat × Array Vl) :
    FollowsH P L C (knitH ws tgt).1 (knitH ws tgt).2 n := by
  refine ⟨hg, fun j τ hj => ?_, ⟨startSt P L, ?_, start_entails P L⟩, fun j τ hj => ?_⟩
  · simp only [knitH, Array.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨w, -, rfl⟩ := hj
    exact stateH_wf w
  · simp only [knitH, Array.getElem?_map,
      Array.getElem?_append_left (show 0 < #[WovenH.start P L C n].size by simp)]
    simp [WovenH.state, WovenH.start]
  · simp only [knitH, Array.getElem?_map, Option.map_eq_some_iff] at hj ⊢
    obtain ⟨w, hw, rfl⟩ := hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, hw, Option.map_some, Option.getD_some]
    unfold WovenH.node WovenH.state
    split
    · exact w.tracks _ _
    · exact .miss

end

/-! ## 7. Concrete multi-branch DeFi swap handover witness -/

namespace DefiWitness

/-- Concrete sBPF v3 multi-branch DeFi swap kernel:
    * Slots 0..3: shared validation / fee-computation prefix on input account (`r1 = 0x400000000`)
      and amount/flag word (`r2`): loads pool balance (`[r1+0]`), checks branch selector (`r2 != 0`).
    * Hot branch (slots 4..6, `r2 == 0`): updates pool balance in-place (`[r1+0] = balance + 1`),
      returns `r0 = 0` directly inside the merged trace graph (`.done`).
    * Cold branch (`pc_cut = 7`, `r2 != 0`): unvisited referral/slippage/tick-crossing tail;
      instead of rolling back the prefix and restarting at `pc = 0`, the graph hands over directly
      to `pc = 7` with all 11 registers, exact remaining CU, and exact guest memory. -/
def defiSwapInsns : Array (Option Insn) := #[
  some (.ldx .b8 3 1 0),             -- pc 0: r3 = [r1 + 0] (pool balance)
  some (.alu64Imm .add 3 1),         -- pc 1: r3 = r3 + 1 (prefix fee/curve step)
  some (.stx .b8 1 3 0),             -- pc 2: [r1 + 0] = r3 (staged prefix account write)
  some (.jcc64Imm .gt 2 3 0),        -- pc 3: if r2 > 0 jump to pc 7 (cold branch cut-point)
  some (.alu64Imm .mov 0 0),         -- pc 4: hot branch: r0 = 0
  some (.exit),                      -- pc 5: hot branch exit
  some (.exit),                      -- pc 6: padding
  some (.alu64Reg .add 3 2),         -- pc 7 (pc_cut): cold branch: r3 += r2
  some (.stx .b8 1 3 0),             -- pc 8: [r1 + 0] = r3
  some (.alu64Reg .mov 0 3),         -- pc 9: r0 = r3
  some (.exit)                       -- pc 10: cold branch exit
]

def defiSwapProg : VerifiedProgram :=
  { version := .v3
    insns := defiSwapInsns
    numSlots := defiSwapInsns.size
    entryPc := 0
    isLeader := Array.replicate defiSwapInsns.size true
    blocks := #[]
    pcToBlock := Array.replicate defiSwapInsns.size (some 0)
    cfg := AgaveConfig.forVersion .v3 }

def defiLims : Lims := { stack := 4096, heap := 4096 }
def defiCallSpec : CallSpec := { reads := fun _ => none, writes := fun _ => none, args := fun _ => 5 }

def defiHandoverRegs : Array Vl :=
  #[.k 0, .k 0x400000000, .v 0 0, .v 2 1, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000]

/-- Merged handover trace graph for `defiSwapProg`:
    runs the shared prefix (`pc 0..3`), finishes hot calls (`r2 = 0`) via `.done`,
    and hands cold calls (`r2 ≠ 0`) directly to `pc_cut = 7` via `.handover`. -/
def defiGraph : HGraph :=
  ⟨#[.op (.load .b8 (.k 0x400000000))
       (.op (.store .b8 (.k 0x400000000) (.v 2 1))
         (.br false .gt (.v 0 0) (.k 0)
           (.handover 7 defiHandoverRegs (.v 1 (0 - 4)))
           (.done (.k 0) (.v 1 (0 - 6)))))]⟩

def defiStates : Array KSt := #[startSt defiSwapProg defiLims]

/-- The multi-branch DeFi swap handover graph follows `defiSwapProg`. -/
theorem defiSwap_follows :
    FollowsH defiSwapProg defiLims defiCallSpec defiGraph defiStates 12 := by
  refine ⟨rfl, fun j τ hj => ?_, ⟨startSt defiSwapProg defiLims, rfl, start_entails _ _⟩, fun j τ hj => ?_⟩
  · cases j with
    | zero =>
      simp only [defiStates, List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      have hfit := start_fit defiSwapProg defiLims
      simpa [KSt.fit] using hfit
    | succ j =>
      simp only [defiStates, List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_nil] at hj
      cases hj
  · cases j with
    | zero =>
      simp only [defiStates, List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      show TracksH defiSwapProg defiLims defiCallSpec defiStates 12 (startSt defiSwapProg defiLims)
        (hwrap [.load .b8 (.k 0x400000000)]
          (hwrap []
            (hwrap [.store .b8 (.k 0x400000000) (.v 2 1)]
              (.br false .gt (.v 0 0) (.k 0)
                (.handover 7 defiHandoverRegs (.v 1 (0 - 4)))
                (hwrap [] (.done (.k 0) (.v 1 (0 - 6))))))))
      refine .ops (by rfl) (.ops (by rfl) (.ops (by rfl) (.branch (by rfl) ?_ ?_)))
      · exact .handover (by rfl)
      · exact .ops (by rfl) (.halt (by rfl))
    | succ j =>
      simp only [defiStates, List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_nil] at hj
      cases hj

/-- On any cold-branch call (`r2 ≠ 0`), `hrun` executes the shared prefix (`pc 0..3`) and returns
    `.handover` directly at `pc_cut = 7` with exact remaining CU `cu - 4` and updated pool balance
    `bal + 1`, ready to resume native execution at `pc = 7` with zero rollback. -/
theorem defiSwap_cold_handover {sys : SyscallHandler} {m m' : GuestMem} {r2 cu bal : UInt64}
    (hr2 : r2 ≠ 0)
    (hload : m.load .b8 0x400000000 = some bal)
    (hstore : m.store .b8 0x400000000 (bal + 1) = some m')
    (hcu : (cu + (0 - 4)).toNat < 2 ^ 63) :
    hrun .v3 sys defiGraph 4 2 0 #[r2, cu] m ByteArray.empty ByteArray.empty =
      some (.handover ⟨7,
        #[0, 0x400000000, r2, bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000],
        cu + (0 - 4), m', ByteArray.empty, ByteArray.empty⟩) := by
  have hgt : jccV false .gt r2 0 = true := by
    simp only [jccV, evalJcc64, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, decide_eq_true_eq]
    rw [UInt64.lt_iff_toNat_lt]
    have : r2.toNat ≠ 0 := fun h => hr2 (UInt64.toNat_inj.mp h)
    show 0 < r2.toNat
    omega
  have hregs :
      Array.map (Vl.ev (#[r2, cu].push bal)) defiHandoverRegs =
      #[0, 0x400000000, r2, bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000] := by
    simp [defiHandoverRegs, Vl.ev]
  have hcu_ev : (Vl.v 1 (0 - 4)).ev (#[r2, cu].push bal) = cu + (0 - 4) := by
    simp [Vl.ev]
  have hval_ev : (Vl.v 2 1).ev (#[r2, cu].push bal) = bal + 1 := by
    simp [Vl.ev]
  have hr2_ev : (Vl.v 0 0).ev (#[r2, cu].push bal) = r2 := by
    simp [Vl.ev]
  have hka : (Vl.k 0x400000000).ev #[r2, cu] = 0x400000000 := rfl
  have hka' : (Vl.k 0x400000000).ev (#[r2, cu].push bal) = 0x400000000 := rfl
  have hk0 : (Vl.k 0).ev (#[r2, cu].push bal) = 0 := rfl
  have hnode : defiGraph.nodes.getD 0 .miss =
      .op (.load .b8 (.k 0x400000000))
        (.op (.store .b8 (.k 0x400000000) (.v 2 1))
          (.br false .gt (.v 0 0) (.k 0)
            (.handover 7 defiHandoverRegs (.v 1 (0 - 4)))
            (.done (.k 0) (.v 1 (0 - 6))))) := rfl
  unfold hrun hseg
  rw [hnode]
  simp only [htree, gop, hka, hload, Option.map_some, Option.bind_some, hka', hval_ev, hstore,
    hr2_ev, hk0, hgt, ↓reduceIte, hregs, hcu_ev, hcu]

/-- With the indicated load and store, the hot branch (`r2 = 0`) finishes
    in the graph with `r0 = 0`. The six-unit debit and balance increment
    are `UInt64` arithmetic. For `cu < 6` the debit wraps. Inferring a funded
    guest run requires the separate unit and simulation conditions. -/
theorem defiSwap_hot_done {sys : SyscallHandler} {m m' : GuestMem} {cu bal : UInt64}
    (hload : m.load .b8 0x400000000 = some bal)
    (hstore : m.store .b8 0x400000000 (bal + 1) = some m') :
    hrun .v3 sys defiGraph 4 2 0 #[0, cu] m ByteArray.empty ByteArray.empty =
      some (.done ⟨0, cu + (0 - 6), m', ByteArray.empty, ByteArray.empty⟩) := by
  have heq : jccV false .gt 0 0 = false := rfl
  have hcu_ev : (Vl.v 1 (0 - 6)).ev (#[0, cu].push bal) = cu + (0 - 6) := by
    simp [Vl.ev]
  have hval_ev : (Vl.v 2 1).ev (#[0, cu].push bal) = bal + 1 := by
    simp [Vl.ev]
  have hr2_ev : (Vl.v 0 0).ev (#[0, cu].push bal) = 0 := by
    simp [Vl.ev]
  have hka : (Vl.k 0x400000000).ev #[0, cu] = 0x400000000 := rfl
  have hka' : (Vl.k 0x400000000).ev (#[0, cu].push bal) = 0x400000000 := rfl
  have hk0 : (Vl.k 0).ev (#[0, cu].push bal) = 0 := rfl
  have hnode : defiGraph.nodes.getD 0 .miss =
      .op (.load .b8 (.k 0x400000000))
        (.op (.store .b8 (.k 0x400000000) (.v 2 1))
          (.br false .gt (.v 0 0) (.k 0)
            (.handover 7 defiHandoverRegs (.v 1 (0 - 4)))
            (.done (.k 0) (.v 1 (0 - 6))))) := rfl
  unfold hrun hseg
  rw [hnode]
  simp only [htree, gop, hka, hload, Option.map_some, Option.bind_some, hka', hval_ev, hstore,
    hr2_ev, hk0, heq, Bool.false_eq_true, ↓reduceIte, hcu_ev]

end DefiWitness

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.memRel_empty_eq
#trjitt_verify_axioms Trjitt.Decompile.Kind.handoverOk_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.tracksH_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.hseg_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.hrun_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.FollowsH.sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.handover_packed_resume_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.rollback_journal
#trjitt_verify_axioms Trjitt.Decompile.Kind.handover_journal_commit_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.MissExample.miss_after_one_write
#trjitt_verify_axioms Trjitt.Decompile.Kind.weaveH_tracks
#trjitt_verify_axioms Trjitt.Decompile.Kind.knitH_follows
#trjitt_verify_axioms Trjitt.Decompile.Kind.DefiWitness.defiSwap_follows
#trjitt_verify_axioms Trjitt.Decompile.Kind.DefiWitness.defiSwap_cold_handover
#trjitt_verify_axioms Trjitt.Decompile.Kind.DefiWitness.defiSwap_hot_done
