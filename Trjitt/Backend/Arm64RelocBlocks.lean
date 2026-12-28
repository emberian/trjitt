import Trjitt.Backend.Arm64RelocStepper
import Trjitt.Backend.Arm64RelocNear

/-!
# Branches of the ARM64 blocks and their stubs

An island as a `Run`: its conditional branches go to blocks, to the epilogues of the traps, or to a stub the island queued, and its footer
binds every queued stub.
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local irreducible] fid

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-- What is bound in the end, whoever branches there: the blocks and the epilogues of the traps. -/
def Fx (t : UInt32) : Prop := t.toNat < plan.blocks.size ∨ ∃ k ∈ ([1, 2, 3, 4, 5, 7] : List UInt32), t = fid plan k

variable {plan} in
theorem fid_lt (hB : plan.blocks.size + 29 < 2 ^ 32) {k : UInt32} (hk : k.toNat < 29) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) : (fid plan k).toNat < N := by
  rw [fid_toNat plan (by omega)]; omega

variable {plan} in
theorem fids_lt (hB : plan.blocks.size + 29 < 2 ^ 32) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) (S : List UInt32) (hS : (S.all fun k => decide (k.toNat < 29)) = true) :
    ∀ t ∈ S.map (fid plan), t.toNat < N := by
  intro t ht
  obtain ⟨k, hk, e⟩ := List.mem_map.mp ht
  rw [← e]
  exact fid_lt hB (of_decide_eq_true (List.all_eq_true.mp hS k hk)) hN

variable {plan} in
theorem fids_fx (S : List UInt32) (hS : (S.all fun k => decide (k ∈ ([1, 2, 3, 4, 5, 7] : List UInt32))) = true) : ∀ t ∈ S.map (fid plan), Fx plan t := by
  intro t ht
  obtain ⟨k, hk, e⟩ := List.mem_map.mp ht
  exact .inr ⟨k, of_decide_eq_true (List.all_eq_true.mp hS k hk), e.symm⟩

theorem pcMap_lt (hB : plan.blocks.size + 29 < 2 ^ 32) (pc : Nat) : (pcMap ir plan)[pc]! = 0xFFFFFFFF ∨ (pcMap ir plan)[pc]!.toNat < plan.blocks.size ∨ (pcMap ir plan).size ≤ pc := by
  have key : ∀ (n i : Nat) (arr : Array UInt32), i + n ≤ plan.blocks.size → (∀ q, q < arr.size → arr[q]! = 0xFFFFFFFF ∨ arr[q]!.toNat < plan.blocks.size) →
      ∀ q, q < (loop (fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr) i n arr).size →
        (loop (fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr) i n arr)[q]! = 0xFFFFFFFF ∨
        (loop (fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr) i n arr)[q]!.toNat < plan.blocks.size := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => h
    | succ n ih =>
      intro i arr hi h
      refine ih (i + 1) _ (by omega) (fun q hq => ?_)
      dsimp only at hq ⊢
      split
      · rename_i hc
        rw [ite_eq_left hc, set_size] at hq
        by_cases e : plan.blocks[i]!.startPc.toNat = q
        · rw [e, set_get _ hq]
          exact .inr (by rw [small_id (by omega)]; omega)
        · rw [set_get_ne _ e]; exact h q hq
      · rename_i hc
        rw [ite_eq_right hc] at hq
        exact h q hq
  by_cases hq : pc < (pcMap ir plan).size
  · refine (key (plan.blocks.size - 0) 0 _ (by omega) (fun q hq => .inl ?_) pc hq).imp id .inl
    rw [Array.size_replicate] at hq
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact hq), Array.getElem_replicate]
  · exact .inr (.inr (by omega))

theorem pcToBlk_lt (hB : plan.blocks.size + 29 < 2 ^ 32) (pc : Nat) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) : (pcToBlk ir plan pc).toNat < N := by
  have f6 : (fid plan 6).toNat < N := fid_lt hB (by decide) hN
  unfold pcToBlk
  split
  · rename_i h
    split
    · exact f6
    · rename_i h'
      rcases pcMap_lt ir plan hB pc with e | e | e
      · rw [e] at h'; exact (h' rfl).elim
      · omega
      · omega
  · exact f6

theorem near_fx (hB : plan.blocks.size < 2 ^ 32) {isl t : UInt32} (h : nearIn ir plan isl t = true) : Fx plan t := by
  unfold nearIn at h
  rw [Bool.and_eq_true, decide_eq_true_eq, (parts_spec ir plan hB).1] at h
  exact .inl h.1

variable {ir plan}

/-- What the shared part of every environment names. -/
theorem env_ok {C : UInt32 → Prop} {N : Nat} (hB : plan.blocks.size + 29 < 2 ^ 32) (hN : plan.blocks.size + 29 ≤ N) (hC : ∀ t, Fx plan t → C t) {e : EmitEnv}
    (h1 : [e.epOk, e.epOoc, e.epDiv, e.epAv, e.epCallDepth, e.epInvalidCall, e.epOverrun, e.epSyscallAbort,
      e.helperLoadSlow, e.helperStoreSlow, e.helperSyscall, e.helperCalleeRet, e.helperCallx] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fid plan))
    (h2 : e.pcToBlockId = pcToBlk ir plan) (h3 : ∃ isl, e.isNearBlock = nearIn ir plan isl)
    (h4 : ∀ pc, ∀ t ∈ [e.divZeroStubOf pc, e.divOvfStubOf pc, e.avLoadStubOf pc, e.avStoreStubOf pc, e.callDepthStubOf pc, e.invalidCallOf pc, e.syscallAbortOf pc],
      t.toNat < N ∧ C t)
    (h5 : ∀ pc tid, e.memCallStubOf pc = some tid → tid.toNat < N := by intro _ _ h; cases h) : EnvOk C N e where
  ep t ht := by
    rw [h1] at ht
    exact fids_lt hB hN _ (by decide) t ht
  blk pc := by rw [h2]; exact pcToBlk_lt ir plan hB pc hN
  near pc h := by
    obtain ⟨isl, h3⟩ := h3
    rw [h2, h3] at h
    rw [h2]
    exact hC _ (near_fx ir plan (by omega) h)
  stub := h4
  memCall := h5

/-- The trap targets of a slot: shared epilogues, or stubs just queued. -/
def Traps (P : UInt32 → Prop) (t : TrapTargets) : Prop :=
  ∀ x ∈ [t.divZero, t.divOvf, t.avLoad, t.avStore, t.callDepth, t.invalidCall, t.sysAbort], P x

theorem Traps.set {P : UInt32 → Prop} {t : TrapTargets} (h : Traps P t) (s : TrapSite) {i : UInt32} (hi : P i) : Traps P (t.set s i) := by
  unfold Traps at *
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at *
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  cases s <;> exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

theorem allocFaults_traps {P : UInt32 → Prop} (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) :
    ∀ (t : TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub), Traps P t → (∀ x ∈ (allocFaults l pc cu t o q).2.2.toList, P x.targetId) →
      Traps P (allocFaults l pc cu t o q).1 := by
  induction l with
  | nil => exact fun _ _ _ h _ => h
  | cons x l ih =>
    intro t o q h hq
    refine ih _ _ _ (h.set _ ?_) hq
    obtain ⟨_, new, e, _⟩ := allocFaults_spec l pc cu (t.set x.1 o.size.toUInt32) (o.push 0)
      (q.push { targetId := o.size.toUInt32, haltPc := pc, cuRefund := cu, exitCode := x.2.1, faultKind := x.2.2.1, faultLen := x.2.2.2 })
    exact hq { targetId := o.size.toUInt32, haltPc := pc, cuRefund := cu, exitCode := x.2.1, faultKind := x.2.2.1, faultLen := x.2.2.2 } (by
      show _ ∈ (allocFaults l _ _ _ _ _).2.2.toList
      rw [e, Array.toList_push]; simp)

theorem shared_traps (hB : plan.blocks.size + 29 < 2 ^ 32) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) {e : EmitEnv}
    (h : [e.epDiv, e.epAv, e.epCallDepth, e.epInvalidCall, e.epSyscallAbort] = [2, 3, 4, 5, 7].map (fid plan)) : Traps (fun t => t.toNat < N ∧ Fx plan t) e.sharedTraps := by
  have key : ∀ x ∈ [e.epDiv, e.epAv, e.epCallDepth, e.epInvalidCall, e.epSyscallAbort], x.toNat < N ∧ Fx plan x := by
    rw [h]
    exact fun x hx => ⟨fids_lt hB hN _ (by decide) x hx, fids_fx _ (by decide) x hx⟩
  unfold Traps EmitEnv.sharedTraps
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at key ⊢
  exact ⟨key.1, key.1, key.2.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2⟩

theorem Traps.mono {P P' : UInt32 → Prop} {t : TrapTargets} (h : Traps P t) (hP : ∀ x, P x → P' x) : Traps P' t := fun x hx => hP x (h x hx)

/-- Every queued id is below the table's size. -/
theorem allocFaults_lt (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) (t : TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub) :
    ∀ x ∈ (allocFaults l pc cu t o q).2.2.toList, x ∈ q.toList ∨ x.targetId.toNat < (allocFaults l pc cu t o q).2.1.size := by
  obtain ⟨_, new, e, h⟩ := allocFaults_extends l pc cu t o q
  intro x hx
  rw [e] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact .inl hx
  · obtain ⟨k, _, h2, h3⟩ := h x hx
    exact .inr (by rw [h3]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h2)

theorem size_lt {o : Nat} {n : Nat} (h : o < n) : o.toUInt32.toNat < n := Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- The stub a call site names has an entry in the target table. -/
theorem allocMemCall_tid (k? : Option StubKey) (o : Array UInt32) (q : Array QueuedMemCall) (hq : ∀ x ∈ q.toList, x.targetId.toNat < o.size)
    {tid : UInt32} (h : (allocMemCall k? o q).1 = some tid) : tid.toNat < (allocMemCall k? o q).2.1.size := by
  rcases allocMemCall_spec k? o q with ⟨m1, _, m3⟩ | ⟨_, _, m1, m2, _⟩
  · obtain ⟨_, _, x, hx, htid, _⟩ := m3 tid h
    rw [m1, ← htid]
    exact hq x hx
  · rw [m1] at h
    cases h
    rw [m2, Array.size_push]
    exact size_lt (Nat.lt_succ_self _)

theorem allocMemCall_lt (k? : Option StubKey) (o : Array UInt32) (q : Array QueuedMemCall) :
    ∀ x ∈ (allocMemCall k? o q).2.2.toList, x ∈ q.toList ∨ x.targetId.toNat < (allocMemCall k? o q).2.1.size := by
  intro x hx
  rcases allocMemCall_spec k? o q with ⟨_, h2, _⟩ | ⟨_, _, _, h1, h2⟩
  · rw [h2] at hx; exact .inl hx
  · rw [h2, Array.toList_push] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · rw [List.mem_singleton.mp hx, h1, Array.size_push]
      exact .inr (size_lt (Nat.lt_succ_self _))

/-! ## Slots -/

/-- Allocation alone. -/
theorem Run.alloc {C B : UInt32 → Prop} {Q : Fixup → Prop} {x : Cur} {b : CodeBuf} {l : List (TrapSite × ExitCode × UInt32 × UInt32)} {pc cu : Nat} :
    ∀ {t : TrapTargets} {o : Array UInt32} {q : Array QueuedFaultStub}, Run C B Q x (b, o) → Run C B Q x (b, (allocFaults l pc cu t o q).2.1) := by
  induction l with
  | nil => exact fun h => h
  | cons x l ih => exact fun h => ih h.push

theorem Run.allocMemCall {C B : UInt32 → Prop} {Q : Fixup → Prop} {x : Cur} {b : CodeBuf}
    {k? : Option StubKey} {o : Array UInt32} {q : Array QueuedMemCall}
    (h : Run C B Q x (b, o)) : Run C B Q x (b, (allocMemCall k? o q).2.1) := by
  rcases allocMemCall_spec k? o q with ⟨h1, _, _⟩ | ⟨_, _, _, h1, _⟩
  · rw [h1]; exact h
  · rw [h1]; exact h.push

/-- The ids an island owes when it has queued what `t` holds. -/
def Owed (plan : MachPlan) (f : Array QueuedFaultStub) (m : Array QueuedWinMiss) (d : Array QueuedDeoptSlice)
    (mc : Array QueuedMemCall) (o : Array (UInt32 × ColdOocBlockDesc)) (u : UInt32) : Prop :=
  Fx plan u ∨ (∃ x ∈ f.toList, u = x.targetId) ∨ (∃ x ∈ m.toList, u = x.targetId) ∨
    (∃ x ∈ d.toList, u = x.targetId) ∨ (∃ x ∈ mc.toList, u = x.targetId) ∨ ∃ x ∈ o.toList, u = x.1

variable {C : UInt32 → Prop} {Q : Fixup → Prop}

theorem run_slot (hB : plan.blocks.size + 29 < 2 ^ 32) (hC : ∀ u, Fx plan u → C u) (isl : UInt32) (bi stop k : Nat) (t : SlotSt) (hN : plan.blocks.size + 29 ≤ t.offs.size)
    (hq : ∀ x ∈ (slotNext ir plan isl bi stop k t).faults.toList, C x.targetId) (hlt : ∀ x ∈ t.faults.toList, x.targetId.toNat < t.offs.size)
    (hmc : ∀ x ∈ t.memCalls.toList, x.targetId.toNat < t.offs.size)
    (hQ : ∀ f : Fixup, nearIn ir plan isl f.2.1 = true → (slotEnv ir plan isl bi (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true → Q f) :
    Run C No Q (t.buf, t.offs) ((slotNext ir plan isl bi stop k t).buf, (slotNext ir plan isl bi stop k t).offs) := by
  have ha : (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1.size ≥ t.offs.size := (allocFaults_keeps 0 _ _ _ _ _ _).size
  have hm : (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1.size ≥
      (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1.size := (allocMemCall_keeps 0 _ _ _).size
  have r : Run C No Q (t.buf, t.offs) (t.buf, (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1) :=
    Run.allocMemCall (Run.alloc (.refl _))
  unfold slotNext at hq ⊢
  split at hq
  · rename_i h
    rw [ite_eq_left h]
    dsimp only at hq ⊢
    cases hp : selectPair64 ir (fixedFrame4K plan.version plan.cfg) t.pc stop (ir.getSlot t.pc) with
    | some p => exact r.emit (T := No) (N := 0) (em_word _ _) (Nat.zero_le _) (fun _ _ _ h => h.elim)
    | none =>
      rw [hp] at hq
      dsimp only at hq ⊢
      have tr : Traps (fun u => u.toNat < (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1.size ∧ C u)
          (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1 := by
        refine allocFaults_traps _ _ _ _ _ _ ((shared_traps hB (by omega) rfl).mono (fun x h => ⟨h.1, hC x h.2⟩)) (fun x hx => ⟨?_, hq x hx⟩)
        rcases allocFaults_lt _ _ _ _ _ _ x hx with h | h
        · exact Nat.lt_of_lt_of_le (hlt x h) (by omega)
        · exact Nat.lt_of_lt_of_le h hm
      have hmc1 : ∀ tid, (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).1 = some tid →
          tid.toNat < (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1.size := by
        intro tid htid
        exact allocMemCall_tid _ _ _ (fun x hx => Nat.lt_of_lt_of_le (hmc x hx) ha) htid
      haveI : EnvOk (fun u => C u ∨ No u) (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1.size
          (slotEnv ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1
            (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).1) :=
        env_ok hB (by omega) (fun u h => .inl (hC u h)) rfl rfl ⟨isl, rfl⟩ (fun _ x hx => ⟨(tr x hx).1, .inl (tr x hx).2⟩)
          (fun _ tid htid => hmc1 tid htid)
      haveI : BitOk (fun u => (slotEnv ir plan isl bi (baseEnv ir plan).sharedTraps).bitNear u = true)
          (slotEnv ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1
            (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).1) :=
        ⟨fun _ h => h⟩
      refine r.emit (T := fun u => (slotEnv ir plan isl bi (baseEnv ir plan).sharedTraps).bitNear u = true) inferInstance (Nat.le_refl _) (fun f _ _ h => hQ f ?_ h)
      exact ((Bool.and_eq_true _ _).mp h).1
  · rename_i h
    rw [ite_eq_right h]
    exact .refl _

theorem coldEnv_ok (hB : plan.blocks.size + 29 < 2 ^ 32) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) (hC : ∀ t, Fx plan t → C t) (isl : UInt32) : EnvOk C N (coldEnv ir plan isl) := by
  refine env_ok hB hN hC rfl rfl ⟨isl, rfl⟩ (fun _ x hx => ?_) (fun _ _ h => by cases h)
  have hx : x ∈ [fid plan 2, fid plan 2, fid plan 3, fid plan 3, fid plan 4, fid plan 5, fid plan 7] := hx
  have hx : x ∈ ([2, 2, 3, 3, 4, 5, 7] : List UInt32).map (fid plan) := hx
  exact ⟨fids_lt hB hN _ (by decide) x hx, hC _ (fids_fx _ (by decide) x hx)⟩

instance (isl : UInt32) : BitOk No (coldEnv ir plan isl) := ⟨fun _ h => (Bool.false_ne_true h).elim⟩

/-! ## Slices -/

/-- What is queued has ids of the table, and a miss stub leaves for a cold replay that is queued too. -/
structure QOk (f : Array QueuedFaultStub) (m : Array QueuedWinMiss) (d : Array QueuedDeoptSlice) (mc : Array QueuedMemCall) (n : Nat) : Prop where
  faults   : ∀ x ∈ f.toList, x.targetId.toNat < n
  misses   : ∀ x ∈ m.toList, x.targetId.toNat < n ∧ x.resumeAfterGuard.toNat < n ∧ ∃ y ∈ d.toList, y.targetId = x.deoptTarget
  deopts   : ∀ x ∈ d.toList, x.targetId.toNat < n ∧ x.resumeTarget.toNat < n
  memCalls : ∀ x ∈ mc.toList, x.targetId.toNat < n

/-- `C` holds for the stubs that are queued. -/
structure Cov (C : UInt32 → Prop) (f : Array QueuedFaultStub) (m : Array QueuedWinMiss) (d : Array QueuedDeoptSlice) (mc : Array QueuedMemCall) : Prop where
  faults   : ∀ x ∈ f.toList, C x.targetId
  misses   : ∀ x ∈ m.toList, C x.targetId
  deopts   : ∀ x ∈ d.toList, C x.targetId
  memCalls : ∀ x ∈ mc.toList, C x.targetId

theorem QOk.grow {f : Array QueuedFaultStub} {m : Array QueuedWinMiss} {d : Array QueuedDeoptSlice} {mc : Array QueuedMemCall} {n n' : Nat} (h : QOk f m d mc n) (hn : n ≤ n') : QOk f m d mc n' :=
  ⟨fun x hx => Nat.lt_of_lt_of_le (h.faults x hx) hn, fun x hx => ⟨Nat.lt_of_lt_of_le (h.misses x hx).1 hn, Nat.lt_of_lt_of_le (h.misses x hx).2.1 hn, (h.misses x hx).2.2⟩,
    fun x hx => ⟨Nat.lt_of_lt_of_le (h.deopts x hx).1 hn, Nat.lt_of_lt_of_le (h.deopts x hx).2 hn⟩,
    fun x hx => Nat.lt_of_lt_of_le (h.memCalls x hx) hn⟩

/-- One piece of a block: the queues stay in order, and if `C` holds for what is queued behind it, its branches aim well. -/
def Piece (plan : MachPlan) (C : UInt32 → Prop) (Q : Fixup → Prop) (t u : SlotSt) : Prop :=
  plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size → QOk t.faults t.misses t.deopts t.memCalls t.offs.size →
    t.offs.size ≤ u.offs.size ∧ QOk u.faults u.misses u.deopts u.memCalls u.offs.size ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → Cov C t.faults t.misses t.deopts t.memCalls) ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → Run C No Q (t.buf, t.offs) (u.buf, u.offs))

theorem Piece.refl (t : SlotSt) : Piece plan C Q t t := fun _ h => ⟨Nat.le_refl _, h, id, fun _ => .refl _⟩

theorem Piece.trans {t u v : SlotSt} (h1 : Piece plan C Q t u) (h2 : Piece plan C Q u v) : Piece plan C Q t v := fun hN hq => by
  obtain ⟨a1, a2, a3, a4⟩ := h1 hN hq
  obtain ⟨b1, b2, b3, b4⟩ := h2 (Nat.le_trans hN a1) a2
  exact ⟨Nat.le_trans a1 b1, b2, fun h => a3 (b3 h), fun h => ((a4 (b3 h)).trans (b4 h)).weak (fun _ h => h.elim) (fun _ h => h)⟩

theorem Piece.loop {g : Nat → SlotSt → SlotSt} (h : ∀ k t, Piece plan C Q t (g k t)) : ∀ (n k : Nat) (t : SlotSt), Piece plan C Q t (loop g k n t)
  | 0, _, _ => .refl _
  | n + 1, k, t => (h k t).trans (Piece.loop h n (k + 1) _)

theorem Cov.of_queues {t u : SlotSt} (q : Queues t u) (h : Cov C u.faults u.misses u.deopts u.memCalls) : Cov C t.faults t.misses t.deopts t.memCalls :=
  ⟨fun x hx => h.faults x (q.faults x hx), fun x hx => h.misses x (q.misses x hx), fun x hx => h.deopts x (q.deopts x hx), fun x hx => h.memCalls x (q.memCalls x hx)⟩

section Pieces
variable (hB : plan.blocks.size + 29 < 2 ^ 32) (hC : ∀ u, Fx plan u → C u) (isl : UInt32) (bi : Nat)
    (hQ : ∀ f : Fixup, nearIn ir plan isl f.2.1 = true → (slotEnv ir plan isl bi (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true → Q f)
include hB hC hQ

theorem piece_slot (stop k : Nat) (t : SlotSt) : Piece plan C Q t (slotNext ir plan isl bi stop k t) := fun hN hq => by
  have q := queues_slot ir plan isl bi stop k t
  refine ⟨q.size, ?_, .of_queues q, fun h => run_slot hB hC isl bi stop k t (by omega) h.faults hq.faults hq.memCalls hQ⟩
  have hs := q.size
  have r : (slotNext ir plan isl bi stop k t).misses = t.misses ∧ (slotNext ir plan isl bi stop k t).deopts = t.deopts ∧
      (∀ x ∈ (slotNext ir plan isl bi stop k t).faults.toList, x ∈ t.faults.toList ∨ x.targetId.toNat < (slotNext ir plan isl bi stop k t).offs.size) ∧
      ∀ x ∈ (slotNext ir plan isl bi stop k t).memCalls.toList, x ∈ t.memCalls.toList ∨ x.targetId.toNat < (slotNext ir plan isl bi stop k t).offs.size := by
    unfold slotNext
    split
    · have hm : (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1.size ≤
          (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).2.1.size :=
        (allocMemCall_keeps 0 _ _ _).size
      dsimp only
      split <;> exact ⟨rfl, rfl, fun x hx => (allocFaults_lt _ _ _ _ _ _ x hx).imp id (fun h => Nat.lt_of_lt_of_le h hm), allocMemCall_lt _ _ _⟩
    · exact ⟨rfl, rfl, fun _ h => .inl h, fun _ h => .inl h⟩
  have g := hq.grow hs
  rw [r.1, r.2.1]
  exact ⟨fun x hx => (r.2.2.1 x hx).elim (g.faults x) id, g.misses, g.deopts, fun x hx => (r.2.2.2 x hx).elim (g.memCalls x) id⟩

omit hB hC hQ in
theorem piece_guard (tbl : Nat) (d : UInt32) (t : SlotSt) (g : WindowGuardPlan) (hd : ∃ y ∈ t.deopts.toList, y.targetId = d) : Piece plan C Q t (guardAt tbl d t g) := fun hN hq => by
  have q := queues_guard tbl d t g
  have z : (guardAt tbl d t g).offs.size = t.offs.size + 2 := by unfold guardAt; dsimp only; rw [set_size, Array.size_push, Array.size_push]
  refine ⟨q.size, ?_, .of_queues q, fun h => ?_⟩
  · have g' := hq.grow q.size
    refine ⟨g'.faults, fun x hx => ?_, g'.deopts, g'.memCalls⟩
    have hx : x ∈ (t.misses.push _).toList := hx
    rw [Array.toList_push] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact g'.misses x hx
    · rw [List.mem_singleton.mp hx, z]
      exact ⟨size_lt (by omega), size_lt (by rw [Array.size_push]; omega), hd⟩
  · have hc : C t.offs.size.toUInt32 := h.misses { targetId := t.offs.size.toUInt32, deoptTarget := d, resumeAfterGuard := (t.offs.push 0).size.toUInt32, guard := g } (by
      show _ ∈ (t.misses.push _).toList
      rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have r : Run C No Q (t.buf, t.offs) (t.buf, (t.offs.push 0).push 0) := (Run.refl _).push.push
    haveI : Cnd (fun u => C u ∨ No u) (t.offs.size + 2) t.offs.size.toUInt32 := { lt := size_lt (by omega), ok := .inl hc }
    have e : Em (fun u => C u ∨ No u) No (t.offs.size + 2) t.buf (emitArm64IndexedWinGuard t.buf g tbl t.offs.size.toUInt32 true) := by
      unfold emitArm64IndexedWinGuard emitArm64SubSpanFlagsToBuf
      dsimp only
      infer_instance
    exact ((r.emit e (by rw [Array.size_push, Array.size_push]; omega) (fun _ _ _ h => h.elim)).set (t.offs.push 0).size (by rw [Array.size_push (xs := t.offs.push 0)]; omega)).weak
      (fun _ h => h.elim) (fun _ h => h)

omit hB hC hQ in
theorem piece_guards (d : UInt32) (l : List WindowGuardPlan) : ∀ t : SlotSt, (∃ y ∈ t.deopts.toList, y.targetId = d) → Piece plan C Q t (l.foldl (guardNext d) t) := by
  induction l with
  | nil => exact fun t _ => .refl _
  | cons g l ih => exact fun t h => (piece_guard _ d t g h).trans (ih _ h)

omit hB hC hQ in
theorem piece_head (k : Nat) (t : SlotSt) : Piece plan C Q t (sliceHead ir plan bi k t) := by
  cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
  · rw [sliceHead_checks rfl h]
    have hx : ∀ x ∈ (checksFrom plan bi (sliceAt ir plan bi k) t).deopts.toList, x ∈ t.deopts.toList ∨
        x.targetId = (t.offs.push 0).size.toUInt32 ∧ x.resumeTarget = t.offs.size.toUInt32 := fun x hx => by
      have hx : x ∈ (t.deopts.push _).toList := hx
      rw [Array.toList_push] at hx
      exact (List.mem_append.mp hx).imp id (fun h => by rw [List.mem_singleton.mp h]; exact ⟨rfl, rfl⟩)
    have old : ∀ x ∈ t.deopts.toList, x ∈ (checksFrom plan bi (sliceAt ir plan bi k) t).deopts.toList := fun x hx => by
      show x ∈ (t.deopts.push _).toList
      rw [Array.toList_push]; exact List.mem_append_left _ hx
    refine Piece.trans (u := checksFrom plan bi (sliceAt ir plan bi k) t) (fun hN hq => ?_) (piece_guards _ _ _ ⟨_, by
      show _ ∈ (t.deopts.push _).toList
      rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩)
    have z : (checksFrom plan bi (sliceAt ir plan bi k) t).offs.size = t.offs.size + 2 := by unfold checksFrom; dsimp only; rw [Array.size_push, Array.size_push]
    have g' := hq.grow (show t.offs.size ≤ t.offs.size + 2 by omega)
    refine ⟨by omega, ?_, fun h => ⟨h.faults, h.misses, fun x hx => h.deopts x (old x hx), h.memCalls⟩, fun _ => (Run.refl _).push.push⟩
    rw [z]
    refine ⟨g'.faults, fun x hx => ?_, fun x h' => ?_, g'.memCalls⟩
    · obtain ⟨a, b, y, c, d⟩ := g'.misses x hx
      exact ⟨a, b, y, old y c, d⟩
    · rcases hx x h' with h' | ⟨e1, e2⟩
      · exact g'.deopts x h'
      · rw [e1, e2]
        exact ⟨size_lt (by rw [Array.size_push]; omega), size_lt (by omega)⟩
  · unfold sliceHead
    dsimp only
    rw [ite_eq_left h]
    exact fun hN hq => ⟨by dsimp only; rw [Array.size_push]; omega, hq.grow (by rw [Array.size_push]; omega), id, fun _ => (Run.refl _).push⟩

omit hQ in
/-- **The way into the next block** goes to blocks only. -/
theorem run_edge (hb : bi < plan.blocks.size) (k : Nat) {x : Cur} (t : SlotSt) (hN : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size) (r : Run C No Q x (t.buf, t.offs)) :
    Run C No Q x ((sliceEdge ir plan isl bi k t).buf, t.offs) := by
  unfold sliceEdge
  split
  · rename_i h
    obtain ⟨-, h1, -, -⟩ := shares_spec ir plan hb h
    haveI := coldEnv_ok (ir := ir) (C := fun u => C u ∨ No u) hB (show plan.blocks.size + 29 ≤ t.offs.size by omega) (fun u h => .inl (hC u h)) isl
    haveI : Jmp (fun u => C u ∨ No u) t.offs.size (bi + 1).toUInt32 := ⟨by rw [small_id (by omega)]; omega⟩
    haveI : Jmp (fun u => C u ∨ No u) t.offs.size (bodyAt plan (bi + 1)).toUInt32 := ⟨size_lt (by unfold bodyAt; omega)⟩
    refine r.emit (T := No) (N := t.offs.size) ?_ (Nat.le_refl _) (fun _ _ _ h => h.elim)
    unfold emitSharedEdgeToBuf emitPayToBuf
    dsimp only
    split <;> dsimp only <;> infer_instance
  · exact r

theorem piece_slice (hb : bi < plan.blocks.size) (k : Nat) (t : SlotSt) : Piece plan C Q t (sliceNext ir plan isl bi k t) := by
  have h : Piece plan C Q t (sliceSlots ir plan isl bi k t) := (piece_head bi k t).trans (Piece.loop (fun k t => piece_slot hB hC isl bi hQ _ k t) _ _ _)
  intro hN hq
  obtain ⟨a1, a2, a3, a4⟩ := h hN hq
  have lt : t.offs.size < (sliceSlots ir plan isl bi k t).offs.size := by
    have h1 : t.offs.size + 1 ≤ (sliceHead ir plan bi k t).offs.size := by
      cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
      · rw [sliceHead_checks rfl h]
        have := (keeps_guards 0 (t.offs.push 0).size.toUInt32 (guardsOf (sliceAt ir plan bi k).kind) (checksFrom plan bi (sliceAt ir plan bi k) t)).offs.size
        have z : (checksFrom plan bi (sliceAt ir plan bi k) t).offs.size = t.offs.size + 2 := by unfold checksFrom; dsimp only; rw [Array.size_push, Array.size_push]
        dsimp only at this; omega
      · unfold sliceHead
        dsimp only
        rw [ite_eq_left h, Array.size_push]; exact Nat.le_refl _
    have h2 := (keeps_slots ir plan 0 isl bi (sliceAt ir plan bi k).endPc.toNat ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 (sliceHead ir plan bi k t)).offs.size
    exact Nat.lt_of_lt_of_le h1 h2
  have z : (sliceNext ir plan isl bi k t).offs.size = (sliceSlots ir plan isl bi k t).offs.size := (bindBody_size _ _ _ _ _).trans (set_size _ _ _)
  obtain ⟨g1, -, r1, r2, r3, -, -⟩ := edge_rest ir plan isl bi k (sliceSlots ir plan isl bi k t)
  have r1 : (sliceNext ir plan isl bi k t).faults = (sliceSlots ir plan isl bi k t).faults := r1
  have r2 : (sliceNext ir plan isl bi k t).misses = (sliceSlots ir plan isl bi k t).misses := r2
  have r3 : (sliceNext ir plan isl bi k t).deopts = (sliceSlots ir plan isl bi k t).deopts := r3
  have r4 : (sliceNext ir plan isl bi k t).memCalls = (sliceSlots ir plan isl bi k t).memCalls := edge_memCalls ir plan isl bi k (sliceSlots ir plan isl bi k t)
  rw [r1, r2, r3, r4]
  refine ⟨by omega, by rw [z]; exact a2, a3, fun h => ?_⟩
  have e0 : Run C No Q (t.buf, t.offs) ((sliceEdge ir plan isl bi k (sliceSlots ir plan isl bi k t)).buf, (sliceSlots ir plan isl bi k t).offs) :=
    run_edge (ir := ir) hB hC isl bi hb k (sliceSlots ir plan isl bi k t) (by omega) (a4 h)
  have e := (e0.set t.offs.size lt).weak (B' := No) (fun _ h => h.elim) (fun _ h => h)
  show Run C No Q _ (_, bindBody plan bi k _ _)
  unfold bindBody
  split
  · have h0 := (keeps_sliceHead ir plan 0 bi k t).buf
    have h1 := (keeps_slots ir plan 0 isl bi (sliceAt ir plan bi k).endPc.toNat ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 (sliceHead ir plan bi k t)).buf
    refine e.label (bodyAt plan bi) _ (by rw [set_size]; unfold bodyAt; omega) (fun hs ha => ?_)
    have l1 := h0.le
    have l2 : (sliceHead ir plan bi k t).buf.bytes.size ≤ (sliceSlots ir plan isl bi k t).buf.bytes.size := h1.le
    have l3 := g1.le
    have l4 : (sliceEdge ir plan isl bi k (sliceSlots ir plan isl bi k t)).buf.bytes.size < 2 ^ 32 := hs.1
    have e := small_id (Nat.lt_of_le_of_lt (Nat.le_trans l2 l3) l4)
    unfold Off
    rw [e]
    exact ⟨l1, Nat.le_trans l2 l3, h0.al ha⟩
  · exact e

/-! ## Blocks -/

theorem run_block (stop : Nat) (t : HotSt) (hb : bi < plan.blocks.size) (hN : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size) (hq : QOk t.faults t.misses t.deopts t.memCalls t.offs.size)
    (ho : ∀ x ∈ t.ooc.toList, x.1.toNat < t.offs.size ∧ x.2.blockId.toNat < plan.blocks.size) :
    let u := blockNext ir plan isl stop bi t
    t.offs.size ≤ u.offs.size ∧ QOk u.faults u.misses u.deopts u.memCalls u.offs.size ∧ (∀ x ∈ u.ooc.toList, x.1.toNat < u.offs.size ∧ x.2.blockId.toNat < plan.blocks.size) ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → Cov C t.faults t.misses t.deopts t.memCalls) ∧ (∀ x ∈ t.ooc.toList, x ∈ u.ooc.toList) ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → (∀ x ∈ u.ooc.toList, C x.1) → Run C (fun v => v.toNat = bi) Q (t.buf, t.offs) (u.buf, u.offs)) := by
  intro u
  have z : (blockHead plan bi t).offs.size = t.offs.size + 1 := by
    show ((t.offs.set! bi _).push 0).size = _
    rw [Array.size_push, set_size]
  have p : Piece plan C Q (blockHead plan bi t) (blockSlots ir plan isl bi t) := Piece.loop (fun k t => piece_slice hB hC isl bi hQ hb k t) _ _ _
  obtain ⟨a1, a2, a3, a4⟩ := p (by omega) (hq.grow (by omega))
  have ez : u.offs.size = (blockSlots ir plan isl bi t).offs.size := set_size _ _ _
  have a1 : t.offs.size + 1 ≤ u.offs.size := by rw [← z, ez]; exact a1
  have oo : ∀ x ∈ u.ooc.toList, x ∈ t.ooc.toList ∨ x = (t.offs.size.toUInt32, descOf plan bi) := by
    show ∀ x ∈ (blockNext ir plan isl stop bi t).ooc.toList, _
    unfold blockNext
    dsimp only
    split
    · intro x hx
      rw [Array.toList_push] at hx
      exact (List.mem_append.mp hx).imp id (fun h => by rw [List.mem_singleton.mp h, set_size])
    · exact fun _ h => .inl h
  refine ⟨by omega, by rw [ez]; exact a2, fun x hx => ?_, a3, ?_, fun h ho => ?_⟩
  · rcases oo x hx with h | h
    · exact ⟨Nat.lt_of_lt_of_le (ho x h).1 (by omega), (ho x h).2⟩
    · rw [h]; exact ⟨size_lt (by omega), Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb⟩
  · show ∀ x ∈ t.ooc.toList, x ∈ (blockNext ir plan isl stop bi t).ooc.toList
    unfold blockNext
    dsimp only
    split
    · exact fun x hx => by rw [Array.toList_push]; exact List.mem_append_left _ hx
    · exact fun _ h => h
  · have e32 : bi.toUInt32.toNat = bi := small_id (by omega)
    have r0 : Run C (fun v => v.toNat = bi) Q (t.buf, t.offs) (t.buf, t.offs.set! bi t.buf.bytes.size.toUInt32) := by
      have := (Run.refl (C := C) (Q := Q) (t.buf, t.offs)).set bi (by omega)
      rwa [e32] at this
    have r1 : Run C (fun v => v.toNat = bi) Q (t.buf, t.offs) ((blockHead plan bi t).buf, (blockHead plan bi t).offs) := by
      refine r0.push.emit (T := No) (N := t.offs.size + 1) (Em.header _ _ (fun hc => ?_)) (by rw [Array.size_push, set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim)
      rw [set_size]
      refine { lt := size_lt (by omega), ok := .inl (ho (t.offs.size.toUInt32, descOf plan bi) ?_) }
      show _ ∈ (blockNext ir plan isl stop bi t).ooc.toList
      unfold blockNext
      dsimp only
      rw [ite_eq_left hc, Array.toList_push, set_size]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have r2 := (r1.trans ((a4 h).weak (B' := No) (fun _ h => h) (fun _ h => h)) : Run C _ Q _ _)
    haveI j6 : Jmp (fun v => C v ∨ (No v ∨ v.toNat = bi)) u.offs.size (fid plan 6) := ⟨fid_lt hB (by decide) (by omega)⟩
    haveI jb : ∀ pc, Jmp (fun v => C v ∨ (No v ∨ v.toNat = bi)) u.offs.size (pcToBlk ir plan pc) := fun pc => ⟨pcToBlk_lt ir plan hB pc (by omega)⟩
    have r3 : Run C (fun v => No v ∨ v.toNat = bi) Q (t.buf, t.offs) ((blockSlots ir plan isl bi t).buf, u.offs) := by
      refine r2.label (lastAt plan bi) _ (by rw [← ez]; unfold lastAt; omega) (fun hs ha => ?_)
      obtain ⟨m, e1, e2, e3, e4⟩ := last_block ir plan isl bi t
      have g0 : Grew t.buf (blockHead plan bi t).buf := by unfold blockHead; infer_instance
      have l0 := g0.le
      have hs1 : (blockSlots ir plan isl bi t).buf.bytes.size < 2 ^ 32 := hs.1
      unfold Off
      rw [e1, small_id (Nat.lt_of_le_of_lt e3 hs1)]
      exact ⟨Nat.le_trans l0 e2, e3, (e4 (g0.al ha)).1⟩
    refine (r3.emit (T := No) (N := u.offs.size) (b' := u.buf) ?_ (Nat.le_refl _) (fun _ _ _ h => h.elim)).weak (fun _ h => .inr h) (fun _ h => h)
    show Em _ _ _ _ (islandJump _ _ _ _ _)
    unfold islandJump
    infer_instance
end Pieces

/-- **The blocks of an island.** Its conditional branches go to `Fx`, or to a stub that is queued. -/
theorem run_hot (hB : plan.blocks.size + 29 < 2 ^ 32) (hC : ∀ u, Fx plan u → C u) (isl : UInt32) (stop : Nat) : ∀ (n lo : Nat) (t : HotSt), lo + n ≤ plan.blocks.size →
    plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size → QOk t.faults t.misses t.deopts t.memCalls t.offs.size → (∀ x ∈ t.ooc.toList, x.1.toNat < t.offs.size ∧ x.2.blockId.toNat < plan.blocks.size) →
    (∀ k, k < n → ∀ f : Fixup, (loop (blockNext ir plan isl stop) lo k t).buf.bytes.size ≤ f.1.toNat → f.1.toNat + 4 ≤ (loop (blockNext ir plan isl stop) lo (k + 1) t).buf.bytes.size →
      nearIn ir plan isl f.2.1 = true → (slotEnv ir plan isl (lo + k) (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true → Q f) →
    let u := loop (blockNext ir plan isl stop) lo n t
    t.offs.size ≤ u.offs.size ∧ QOk u.faults u.misses u.deopts u.memCalls u.offs.size ∧ (∀ x ∈ u.ooc.toList, x.1.toNat < u.offs.size ∧ x.2.blockId.toNat < plan.blocks.size) ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → Cov C t.faults t.misses t.deopts t.memCalls) ∧ (∀ x ∈ t.ooc.toList, x ∈ u.ooc.toList) ∧
    (Cov C u.faults u.misses u.deopts u.memCalls → (∀ x ∈ u.ooc.toList, C x.1) → Run C (fun v => lo ≤ v.toNat ∧ v.toNat < lo + n) Q (t.buf, t.offs) (u.buf, u.offs)) := by
  intro n
  induction n with
  | zero => exact fun lo t _ _ h1 h2 _ => ⟨Nat.le_refl _, h1, h2, id, fun _ h => h, fun _ _ => (Run.refl _).weak (fun _ h => by omega) (fun _ h => h)⟩
  | succ n ih =>
    intro lo t hb hN h1 h2 hQ
    let Q' : Fixup → Prop := fun f => nearIn ir plan isl f.2.1 = true ∧ (slotEnv ir plan isl lo (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := run_block (Q := Q') hB hC isl lo (fun f a b => ⟨a, b⟩) stop t (by omega) hN h1 h2
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ih (lo + 1) (blockNext ir plan isl stop lo t) (by omega) (by omega) a2 a3 (fun k hk f p1 p2 p3 p4 => hQ (k + 1) (by omega) f p1 p2 p3 (by
      rw [show lo + (k + 1) = lo + 1 + k by omega]; exact p4))
    refine ⟨Nat.le_trans a1 b1, b2, b3, fun h => a4 (b4 h), fun x hx => b5 x (a5 x hx), fun h ho => ?_⟩
    have r1 := (a6 (b4 h) (fun x hx => ho x (b5 x hx))).mono (B' := fun v => v.toNat = lo) (C' := C) (Q' := Q) (fun _ h => h) (fun _ _ h => .inl h)
      (fun f p1 p2 p3 => hQ 0 (by omega) f p1 p2 p3.1 p3.2)
    exact (r1.trans (b6 h ho)).weak (fun v h => by omega) (fun _ h => h)

end Phases

#trjitt_verify_axioms run_block
#trjitt_verify_axioms run_hot

end Trjitt.Backend.Arm64Driver
