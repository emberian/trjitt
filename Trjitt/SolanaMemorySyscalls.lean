import Trjitt.SvmSyscalls
import Trjitt.Ir.MemorySyscalls
import Trjitt.SolanaUnits

/-!
# The built-in Solana syscalls write guest memory as compiled code allows

`solanaBuiltin_memorySyscalls`: every built-in syscall, for every configuration, reads what a host can see of
the guest and writes only writable regions. That covers `sol_memcpy_`, `sol_memmove_`, `sol_memset_`,
`sol_memcmp_`, the logs, `sol_sha256`, return data, the sysvar getters and the derived addresses, and the
calls that fail as well as those that go on.

The proof runs the handler on two guests a host cannot tell apart (`Run`) and checks both at once.
-/

namespace Trjitt.SvmSyscalls

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. Two guests in step -/

/-- `a` and `b` look the same to a host, and `a` came from `o` by writes compiled code allows. -/
structure Run (o a b : VmState) : Prop where
  same    : SameGuest a b
  data    : a.returnData = b.returnData
  program : a.returnProgramId = b.returnProgramId
  wfA     : RegsWf a
  wfB     : RegsWf b
  writes  : MemWrites o.mem a.mem
  pc      : a.pc = o.pc
  frames  : a.frames = o.frames
  size    : a.regs.size = o.regs.size
  fp      : a.getReg 10 = o.getReg 10

/-- Both answers continue in step, or both stop with the same code. -/
def InStep (o : VmState) : StepOutcome → StepOutcome → Prop
  | .cont a, .cont b => Run o a b
  | .halt c a, .halt d b => c = d ∧ c ≠ .ok ∧ Run o a b
  | _, _ => False

section
variable {o a b : VmState}

theorem Run.reg (h : Run o a b) (r : Reg) (hr : r.toNat < 11) : b.getReg r = a.getReg r := (h.same.regs _ hr).symm

theorem Run.broke (h : Run o a b) : Run o { a with cu := -1 } { b with cu := -1 } :=
  { h with same := ⟨h.same.regs, rfl, h.same.mem⟩ }

theorem Run.stop (h : Run o a b) {c : ExitCode} (hc : c ≠ .ok) : InStep o (.halt c a) (.halt c b) := ⟨rfl, hc, h⟩

theorem Run.ret (h : Run o a b) (v : UInt64) : Run o (a.setReg 0 v) (b.setReg 0 v) where
  same := ⟨fun i hi => by
      unfold VmState.setReg
      by_cases h0 : i = 0
      · subst h0
        exact (getElem_bang_set_bang_self _ _ _ (Nat.lt_of_lt_of_le (by decide) h.wfA)).trans
          (getElem_bang_set_bang_self _ _ _ (Nat.lt_of_lt_of_le (by decide) h.wfB)).symm
      · have h0' : (0 : Reg).toNat ≠ i := fun e => h0 e.symm
        exact (getElem_bang_set_bang_ne _ _ _ _ h0').trans ((h.same.regs i hi).trans (getElem_bang_set_bang_ne _ _ _ _ h0').symm),
    h.same.cu, h.same.mem⟩
  data := h.data
  program := h.program
  wfA := by unfold RegsWf VmState.setReg; rw [array_set_bang_size]; exact h.wfA
  wfB := by unfold RegsWf VmState.setReg; rw [array_set_bang_size]; exact h.wfB
  writes := h.writes
  pc := h.pc
  frames := h.frames
  size := (array_set_bang_size _ _ _).trans h.size
  fp := (vmState_getReg_setReg_ne a 0 10 v (by decide)).trans h.fp

theorem Run.setMem (h : Run o a b) {m n : GuestMem} (hs : SameMem m n) (hw : MemWrites a.mem m) :
    Run o { a with mem := m } { b with mem := n } :=
  { h with same := ⟨h.same.regs, h.same.cu, hs⟩, writes := h.writes.trans hw }

theorem Run.setReturn (h : Run o a b) (d p : ByteArray) :
    Run o { a with returnData := d, returnProgramId := p } { b with returnData := d, returnProgramId := p } :=
  { h with same := ⟨h.same.regs, h.same.cu, h.same.mem⟩, data := rfl, program := rfl }

/-- The meter runs out for both or for neither. -/
theorem Run.consume (h : Run o a b) (cost : UInt64) :
    (consumeCu a cost = none ∧ consumeCu b cost = none) ∨
      ∃ a' b', consumeCu a cost = some a' ∧ consumeCu b cost = some b' ∧ Run o a' b' := by
  unfold consumeCu
  rw [← h.same.cu]
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, { h with same := ⟨h.same.regs, rfl, h.same.mem⟩ }⟩

end

/-! ## 2. Reading guest memory -/

/-- `m` with other access rights on its flat regions. -/
def withRights (m : GuestMem) (s h i : Bool) : GuestMem :=
  { m with stack := { m.stack with writable := s }, heap := { m.heap with writable := h }, input := { m.input with writable := i } }

theorem _root_.Trjitt.Ir.SameMem.eq {m n : GuestMem} (h : SameMem m n) :
    n = withRights m n.stack.writable n.heap.writable n.input.writable := by
  obtain ⟨h1, ⟨s1, s2, -⟩, ⟨k1, k2, -⟩, ⟨i1, i2, -⟩, h5⟩ := h
  obtain ⟨r, ⟨sv, sd, sw⟩, ⟨hv, hd, hw⟩, ⟨iv, id, iw⟩, e⟩ := n
  unfold withRights
  dsimp only at *
  subst h1 h5 s1 s2 k1 k2 i1 i2
  rfl

section
variable {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (c : SyscallCfg)
include h

theorem same_resolve (v l : UInt64) : resolveReadSlice cfg n v l = resolveReadSlice cfg m v l := by rw [h.eq]; rfl
theorem same_read (v l : UInt64) : readGuestSlice cfg n v l = readGuestSlice cfg m v l := by rw [h.eq]; rfl
theorem same_locate (v l : UInt64) : locateWrite cfg n v l = locateWrite cfg m v l := by rw [h.eq]; rfl
theorem same_aligned (v l : UInt64) (k : Nat) : hostAligned c n v l k = hostAligned c m v l k := by rw [h.eq]; rfl
theorem same_apart (v l : UInt64) : pdaOutsApart cfg n v l = pdaOutsApart cfg m v l := by rw [h.eq]; rfl

theorem same_seeds (d : ByteArray) (off : Nat) : ∀ k i acc, pdaSeedBytes cfg n d off k i acc = pdaSeedBytes cfg m d off k i acc := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i acc
    simp only [pdaSeedBytes, same_read h, ih]

theorem same_logs (d : ByteArray) (off : Nat) : ∀ k i, logDataValidateSlices cfg n d off k i = logDataValidateSlices cfg m d off k i := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i
    simp only [logDataValidateSlices, same_resolve h, ih]

end

theorem Run.pdaInputs {o a b : VmState} (h : Run o a b) (c : SyscallCfg) (k : UInt64) : pdaInputs c b k = pdaInputs c a k := by
  unfold SvmSyscalls.pdaInputs pdaRead
  simp only [h.reg 1 (by decide), h.reg 2 (by decide), h.reg 3 (by decide), same_aligned h.same.mem, same_resolve h.same.mem,
    same_seeds h.same.mem, same_read h.same.mem]

/-! ## 3. Writing guest memory -/

/-- A slice that was found lies in its region. -/
theorem locateWrite_fits {cfg : AgaveConfig} {m : GuestMem} {v l : UInt64} {d : SliceDst} {off : Nat}
    (h : locateWrite cfg m v l = some (d, off)) :
    off + l.toNat ≤ (d.region m).data.size ∧ ∀ i, d = .ext i → i < m.extRegions.size := by
  have flat : ∀ {r : MemRegion} {o : Nat}, r.offsetOf v l = some o → o + l.toNat ≤ r.data.size := by
    intro r o h
    unfold MemRegion.offsetOf at h
    split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h
    · cases h
  unfold locateWrite at h
  split at h
  · cases h; exact ⟨MemRegion.sliceOffset_fit ‹_›, fun _ e => by cases e⟩
  split at h
  · cases h; exact ⟨flat ‹_›, fun _ e => by cases e⟩
  split at h
  · cases h; exact ⟨flat ‹_›, fun _ e => by cases e⟩
  split at h
  · cases h
  cases hx : findExtRegionIdx m.extRegions v l with
  | none => rw [hx] at h; cases h
  | some p =>
    obtain ⟨i, o⟩ := p
    rw [hx] at h
    cases h
    have hb := findExtRegionIdx_bounds hx
    exact ⟨flat hb.2.1, fun _ e => by cases e; exact hb.1⟩

/-- Both guests take a write, or neither. -/
def BothWrite (m : GuestMem) (x y : Option GuestMem) : Prop :=
  (x = none ∧ y = none) ∨ ∃ m' n', x = some m' ∧ y = some n' ∧ SameMem m' n' ∧ MemWrites m m'

theorem setSlice_writes (m : GuestMem) (d : SliceDst) (x : ByteArray) (hw : (d.region m).writable = true)
    (hs : x.size = (d.region m).data.size) : MemWrites m (m.setSlice d x) := by
  have one : ∀ {r : MemRegion}, r.writable = true → x.size = r.data.size → RegionWrites r { r with data := x } :=
    fun hw hs => ⟨rfl, rfl, hs, fun h => absurd (hw.symm.trans h) (by decide)⟩
  cases d with
  | stack => exact ⟨fun rid => by cases rid <;> first | exact one hw hs | exact .refl _, rfl, rfl, fun _ _ => .refl _⟩
  | input => exact ⟨fun rid => by cases rid <;> first | exact one hw hs | exact .refl _, rfl, rfl, fun _ _ => .refl _⟩
  | heap => exact ⟨fun rid => by cases rid <;> first | exact one hw hs | exact .refl _, rfl, rfl, fun _ _ => .refl _⟩
  | ext i =>
    refine ⟨fun rid => by cases rid <;> exact .refl _, rfl, array_set_bang_size _ _ _, fun j hj => ?_⟩
    show RegionWrites _ ((m.extRegions.set! i _)[j]!)
    by_cases e : i = j
    · subst e
      rw [getElem_bang_set_bang_self _ _ _ hj]
      exact one hw hs
    · rw [getElem_bang_set_bang_ne _ _ _ _ e]; exact .refl _

theorem setSlice_same {m n : GuestMem} (h : SameMem m n) (d : SliceDst) (x : ByteArray) (hs : x.size = (d.region m).data.size) :
    SameMem (m.setSlice d x) (n.setSlice d x) := by
  have one : ∀ {r s : MemRegion}, SameRegion r s → x.size = r.data.size → SameRegion { r with data := x } { s with data := x } :=
    fun h hs => ⟨h.vaddr, rfl, fun hz => h.writable (by rw [← hs]; exact hz)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases d with
  | stack => exact ⟨h1, one h2 hs, h3, h4, h5⟩
  | input => exact ⟨h1, h2, h3, one h4 hs, h5⟩
  | heap => exact ⟨h1, h2, one h3 hs, h4, h5⟩
  | ext i => exact ⟨h1, h2, h3, h4, by show m.extRegions.set! i _ = n.extRegions.set! i _; rw [h5]⟩

theorem region_same {m n : GuestMem} (h : SameMem m n) (d : SliceDst) : SameRegion (d.region m) (d.region n) := by
  cases d with
  | stack => exact h.stack
  | input => exact h.input
  | heap => exact h.heap
  | ext i => unfold SliceDst.region; rw [h.ext]; exact .refl _

theorem len_pos {l : UInt64} (h : ¬ (l == 0) = true) : 0 < l.toNat := by
  refine Nat.pos_of_ne_zero fun e => h ?_
  have : l = 0 := UInt64.toNat_inj.mp e
  rw [this]; rfl

/-- What a write does at the place both guests find. -/
theorem same_store {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (v l : UInt64) (hl : ¬ (l == 0) = true)
    (f : ByteArray → Nat → ByteArray) (hf : ∀ x k, (f x k).size = x.size) :
    BothWrite m
      (match locateWrite cfg m v l with
        | some (d, off) => if (d.region m).writable then some (m.setSlice d (f (d.region m).data off)) else none
        | none => none)
      (match locateWrite cfg n v l with
        | some (d, off) => if (d.region n).writable then some (n.setSlice d (f (d.region n).data off)) else none
        | none => none) := by
  rw [same_locate h]
  cases hd : locateWrite cfg m v l with
  | none => exact .inl ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨d, off⟩ := p
    have hr := region_same h d
    have hw := hr.writable (by have := (locateWrite_fits hd).1; have := len_pos hl; omega)
    dsimp only
    rw [← hw, ← hr.data]
    by_cases hc : (d.region m).writable = true
    · rw [if_pos hc, if_pos hc]
      exact .inr ⟨_, _, rfl, rfl, setSlice_same h d _ (hf _ _), setSlice_writes m d _ hc (hf _ _)⟩
    · rw [if_neg hc, if_neg hc]
      exact .inl ⟨rfl, rfl⟩

theorem same_blit {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (v : UInt64) (src : ByteArray) (off : Nat) (l : UInt64) :
    BothWrite m (blitGuestSliceFrom cfg m v src off l) (blitGuestSliceFrom cfg n v src off l) := by
  unfold blitGuestSliceFrom
  by_cases hl : (l == 0) = true
  · rw [if_pos hl, if_pos hl]; exact .inr ⟨_, _, rfl, rfl, h, .refl _⟩
  · rw [if_neg hl, if_neg hl]
    exact same_store h cfg v l hl (fun x k => blitBytesSlice x k src off l.toNat) (fun _ _ => blitBytesSlice_size ..)

theorem same_fill {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (v l : UInt64) (x : UInt8) :
    BothWrite m (fillGuestSlice cfg m v l x) (fillGuestSlice cfg n v l x) := by
  unfold fillGuestSlice
  by_cases hl : (l == 0) = true
  · rw [if_pos hl, if_pos hl]; exact .inr ⟨_, _, rfl, rfl, h, .refl _⟩
  · rw [if_neg hl, if_neg hl]
    exact same_store h cfg v l hl (fun d k => fillBytes d k l.toNat x) (fun _ _ => fillBytes_size ..)

theorem same_write {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (v : UInt64) (src : ByteArray) :
    BothWrite m (writeGuestSlice cfg m v src) (writeGuestSlice cfg n v src) := by
  unfold writeGuestSlice
  by_cases h0 : (src.size == 0) = true
  · rw [if_pos h0, if_pos h0]; exact .inr ⟨_, _, rfl, rfl, h, .refl _⟩
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : src.size ≥ UInt64.size
    · rw [if_pos h1, if_pos h1]; exact .inl ⟨rfl, rfl⟩
    · rw [if_neg h1, if_neg h1]; exact same_blit h cfg v src 0 _

theorem same_canWrite {m n : GuestMem} (h : SameMem m n) (cfg : AgaveConfig) (v l : UInt64) :
    canWriteGuestSlice cfg n v l = canWriteGuestSlice cfg m v l := by
  unfold canWriteGuestSlice
  by_cases hl : (l == 0) = true
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, same_locate h]
    cases hd : locateWrite cfg m v l with
    | none => rfl
    | some p =>
      obtain ⟨d, off⟩ := p
      exact ((region_same h d).writable (by have := (locateWrite_fits hd).1; have := len_pos hl; omega)).symm

/-! ## 4. The handlers -/

section
variable {o a b : VmState}

/-- Both guests take the same branch. -/
theorem InStep.ite {p : Prop} [Decidable p] {x y u v : StepOutcome} (h : p → InStep o x y) (k : ¬ p → InStep o u v) :
    InStep o (if p then x else u) (if p then y else v) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp]; exact h hp
  · rw [if_neg hp, if_neg hp]; exact k hp

/-- Charging: both run out, or both go on. -/
theorem Run.charge (h : Run o a b) (cost : UInt64) {f g : VmState → StepOutcome} (k : ∀ a' b', Run o a' b' → InStep o (f a') (g b')) :
    InStep o (match consumeCu a cost with | none => .halt .outOfCompute { a with cu := -1 } | some s => f s)
      (match consumeCu b cost with | none => .halt .outOfCompute { b with cu := -1 } | some s => g s) := by
  rcases h.consume cost with ⟨e1, e2⟩ | ⟨a', b', e1, e2, r⟩
  · rw [e1, e2]; exact h.broke.stop (by decide)
  · rw [e1, e2]; exact k a' b' r

/-- Writing: both fault, or both go on. -/
theorem Run.store (h : Run o a b) {x y : Option GuestMem} (hw : BothWrite a.mem x y) {f g : GuestMem → StepOutcome}
    (k : ∀ m n, SameMem m n → MemWrites a.mem m → InStep o (f m) (g n)) :
    InStep o (match (generalizing := false) x with | none => .halt .accessViolation a | some m => f m)
      (match (generalizing := false) y with | none => .halt .accessViolation b | some m => g m) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨m, n, rfl, rfl, hs, hw⟩
  · exact h.stop (by decide)
  · exact k m n hs hw

/-- A write with which a call ends. -/
theorem Run.finish (h : Run o a b) {x y : Option GuestMem} (hw : BothWrite a.mem x y) (v : UInt64) :
    InStep o (match (generalizing := false) x with | none => .halt .accessViolation a | some m => .cont ({ a with mem := m }.setReg 0 v))
      (match (generalizing := false) y with | none => .halt .accessViolation b | some m => .cont ({ b with mem := m }.setReg 0 v)) :=
  h.store hw fun _ _ hs hw => (h.setMem hs hw).ret v

theorem Run.sysvarWrite (h : Run o a b) (c : SyscallCfg) (v : UInt64) (d : ByteArray) (r0 : UInt64) :
    InStep o (sysvarWrite c a v d r0) (sysvarWrite c b v d r0) :=
  h.finish (same_write h.same.mem c.vm v d) r0

theorem Run.typedSysvar (h : Run o a b) (c : SyscallCfg) (id : ByteArray) (size n : Nat) (cost : UInt64) :
    InStep o (typedSysvar c id size n cost a) (typedSysvar c id size n cost b) := by
  unfold SvmSyscalls.typedSysvar
  simp only [h.reg 1 (by decide)]
  refine h.charge cost fun a' b' h' => ?_
  simp only [same_aligned h'.same.mem]
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  · exact h'.sysvarWrite c _ _ _

theorem Run.getSysvar (h : Run o a b) (c : SyscallCfg) : InStep o (getSysvar c a) (getSysvar c b) := by
  unfold SvmSyscalls.getSysvar
  simp only [h.reg 1 (by decide), h.reg 2 (by decide), h.reg 3 (by decide), h.reg 4 (by decide)]
  refine h.charge _ fun a' b' h' => ?_
  simp only [same_canWrite h'.same.mem, same_read h'.same.mem]
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.stop (by decide)
  split
  · exact h'.sysvarWrite c _ _ _
  split
  · exact h'.sysvarWrite c _ _ _
  · exact h'.sysvarWrite c _ _ _

theorem Run.pda (h : Run o a b) (c : SyscallCfg) (hash : UInt32) : InStep o (handlePdaSyscall c hash a) (handlePdaSyscall c hash b) := by
  unfold handlePdaSyscall
  simp only [h.pdaInputs, h.reg 4 (by decide), h.reg 5 (by decide)]
  split
  · split
    · exact h.stop (by decide)
    · refine h.charge _ fun a' b' h' => ?_
      split
      · exact h'.sysvarWrite c _ _ _
      · exact h'.sysvarWrite c _ _ _
  split
  · split
    · exact h.stop (by decide)
    · split
      · exact h.charge _ fun a' b' h' => h'.sysvarWrite c _ _ _
      · refine h.charge _ fun a' b' h' => ?_
        simp only [same_apart h'.same.mem]
        split
        · exact h'.stop (by decide)
        · exact h'.store (same_write h'.same.mem c.vm _ _) fun m n hs hw => (h'.setMem hs hw).sysvarWrite c _ _ _
  · exact h.stop (by decide)

theorem Run.sysvars (h : Run o a b) (c : SyscallCfg) (hash : UInt32) : InStep o (handleSysvarSyscall c hash a) (handleSysvarSyscall c hash b) := by
  unfold handleSysvarSyscall
  split
  · exact h.typedSysvar c _ _ _ _
  split
  · exact h.typedSysvar c _ _ _ _
  split
  · exact h.getSysvar c
  · exact h.pda c hash

/-- Hashing slices: both fail alike, or both reach the same hash state. -/
theorem Run.feed (cfg : AgaveConfig) (d : ByteArray) (off : Nat) : ∀ k i {o a b : VmState}, Run o a b → ∀ sha,
    (∃ e a' b', sha256FeedSlices cfg d off k i a sha = .error (e, a') ∧ sha256FeedSlices cfg d off k i b sha = .error (e, b') ∧ e ≠ .ok ∧ Run o a' b') ∨
    ∃ a' b' s, sha256FeedSlices cfg d off k i a sha = .ok (a', s) ∧ sha256FeedSlices cfg d off k i b sha = .ok (b', s) ∧ Run o a' b' := by
  intro k
  induction k with
  | zero => intro i o a b h sha; exact .inr ⟨a, b, sha, rfl, rfl, h⟩
  | succ k ih =>
    intro i o a b h sha
    simp only [sha256FeedSlices]
    rcases h.consume (if readU64LE d (off + i * 16 + 8) / 2 ≥ 10 then readU64LE d (off + i * 16 + 8) / 2 else 10) with
      ⟨e1, e2⟩ | ⟨a', b', e1, e2, r⟩
    · simp only [e1, e2]
      exact .inl ⟨_, _, _, rfl, rfl, by decide, h.broke⟩
    · simp only [e1, e2, same_resolve r.same.mem]
      split
      · exact ih _ r sha
      · split
        · exact .inl ⟨_, _, _, rfl, rfl, by decide, r⟩
        · exact ih _ r _

theorem Run.mainnet (h : Run o a b) (c : SyscallCfg) (hash : UInt32) : InStep o (handleMainnetSyscall c hash a) (handleMainnetSyscall c hash b) := by
  unfold handleMainnetSyscall
  dsimp only
  rw [h.reg 1 (by decide), h.reg 2 (by decide), h.reg 3 (by decide)]
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem]
    split
    · exact h'.stop (by decide)
    · exact h'.ret 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem, same_aligned h'.same.mem]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    split
    · exact h'.broke.stop (by decide)
    split
    · exact h'.broke.stop (by decide)
    refine h'.charge _ fun a2 b2 h2 => ?_
    simp only [same_logs h2.same.mem]
    split
    · exact h2.stop (by decide)
    · exact h2.ret 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · exact h.charge _ fun a' b' h' => h'.ret _
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_read h'.same.mem, ← h'.program]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    · exact (h'.setReturn _ _).ret 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    have hsz : b'.returnData.size = a'.returnData.size := by rw [h'.data]
    simp only [hsz]
    generalize (if a'.returnData.size.toUInt64 < a.getReg 2 then a'.returnData.size.toUInt64 else a.getReg 2) = len
    refine InStep.ite (fun _ => h'.ret _) fun _ => ?_
    refine h'.charge _ fun a2 b2 h2 => ?_
    have hd : BothWrite a2.mem (blitGuestSliceFrom c.vm a2.mem (a.getReg 1) a2.returnData 0 len)
        (blitGuestSliceFrom c.vm b2.mem (a.getReg 1) b2.returnData 0 len) := by
      rw [← h2.data]; exact same_blit h2.same.mem c.vm _ _ _ _
    refine h2.store hd fun m n hs hw => ?_
    have hp : BothWrite m (writeGuestSlice c.vm m (a.getReg 3) (if a2.returnProgramId.size == 32 then a2.returnProgramId else zeroPubkey32))
        (writeGuestSlice c.vm n (a.getReg 3) (if b2.returnProgramId.size == 32 then b2.returnProgramId else zeroPubkey32)) := by
      rw [← h2.program]; exact same_write hs c.vm _ _
    rcases hp with ⟨e1, e2⟩ | ⟨m', n', e1, e2, hs', hw'⟩
    · simp only [e1, e2]; exact h2.stop (by decide)
    · simp only [e1, e2]; exact (h2.setMem hs' (hw.trans hw')).ret _
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · split
    · exact h.stop (by decide)
    refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem, same_aligned h'.same.mem, same_canWrite h'.same.mem]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    rename_i d off _
    split
    · exact h'.stop (by decide)
    rcases Run.feed c.vm d off (a.getReg 2).toNat 0 h' sha256Init with ⟨e, a2, b2, e1, e2, he, h2⟩ | ⟨a2, b2, s, e1, e2, h2⟩
    · simp only [e1, e2]; exact h2.stop he
    · simp only [e1, e2]
      generalize sha256Final s = digest
      exact h2.finish (same_write h2.same.mem c.vm (a.getReg 3) digest) 0
  · exact h.sysvars c hash

/-- **Every built-in syscall keeps two such guests in step.** -/
theorem Run.builtin (h : Run o a b) (c : SyscallCfg) (hash : UInt32) :
    InStep o (solanaBuiltinSyscallHandler c hash a) (solanaBuiltinSyscallHandler c hash b) := by
  unfold solanaBuiltinSyscallHandler
  dsimp only
  rw [h.reg 1 (by decide), h.reg 2 (by decide), h.reg 3 (by decide), h.reg 4 (by decide)]
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · exact h.stop (by decide)
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem]
    split <;> exact h'.stop (by decide)
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    · exact h'.ret 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · exact h.charge _ fun a' b' h' => h'.ret 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    · exact h'.finish (same_blit h'.same.mem c.vm _ _ _ _) 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem]
    split
    · exact h'.stop (by decide)
    · exact h'.finish (same_blit h'.same.mem c.vm _ _ _ _) 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · exact h.charge _ fun a' b' h' => h'.finish (same_fill h'.same.mem c.vm _ _ _) 0
  refine InStep.ite (fun _ => ?_) fun _ => ?_
  · refine h.charge _ fun a' b' h' => ?_
    simp only [same_resolve h'.same.mem, same_aligned h'.same.mem]
    split
    · exact h'.stop (by decide)
    split
    · exact h'.stop (by decide)
    refine h'.store (same_write h'.same.mem c.vm _ _) fun m n hs hw => ?_
    split
    · exact h'.stop (by decide)
    · exact (h'.setMem hs hw).ret 0
  · exact h.mainnet c hash

end

theorem Run.start {a b : VmState} (ha : RegsWf a) (hb : RegsWf b) (h : SameGuest a b) (hd : a.returnData = b.returnData)
    (hp : a.returnProgramId = b.returnProgramId) : Run a a b :=
  ⟨h, hd, hp, ha, hb, .refl _, rfl, rfl, rfl, rfl⟩

/-- **A host can serve every built-in syscall.** -/
theorem solanaBuiltin_memorySyscalls (c : SyscallCfg) : MemorySyscalls (solanaBuiltinSyscallHandler c) where
  writes := fun hash vm hr => by
    have h := (Run.start hr hr ⟨fun _ _ => rfl, rfl, .refl _⟩ rfl rfl).builtin c hash
    cases hv : solanaBuiltinSyscallHandler c hash vm <;> rw [hv] at h
    · exact h.writes
    · exact ⟨h.2.1, h.2.2.writes⟩
  visible := fun hash a b ha hb hs hd hp => by
    have h := (Run.start ha hb hs hd hp).builtin c hash
    cases hv : solanaBuiltinSyscallHandler c hash a <;> cases hw : solanaBuiltinSyscallHandler c hash b <;> rw [hv, hw] at h
    · exact ⟨h.same, h.data, h.program⟩
    · exact h.elim
    · exact h.elim
    · exact ⟨h.1, h.2.2.same⟩

/-- What a built-in syscall leaves alone, whether it goes on or stops. -/
theorem solanaBuiltin_keeps {c : SyscallCfg} {hash : UInt32} {vm vm' : VmState} (hr : RegsWf vm)
    (h : solanaBuiltinSyscallHandler c hash vm = .cont vm' ∨ ∃ e, solanaBuiltinSyscallHandler c hash vm = .halt e vm') :
    MemWrites vm.mem vm'.mem ∧ vm'.pc = vm.pc ∧ vm'.frames = vm.frames ∧ vm'.regs.size = vm.regs.size ∧ vm'.getReg 10 = vm.getReg 10 := by
  have k := (Run.start hr hr ⟨fun _ _ => rfl, rfl, .refl _⟩ rfl rfl).builtin c hash
  rcases h with h | ⟨e, h⟩ <;> rw [h] at k
  · exact ⟨k.writes, k.pc, k.frames, k.size, k.fp⟩
  · exact ⟨k.2.2.writes, k.2.2.pc, k.2.2.frames, k.2.2.size, k.2.2.fp⟩

/-- It is a handler a native backend admits. -/
theorem solanaBuiltin_targetWf (c : SyscallCfg) : TargetSyscallWf (solanaBuiltinSyscallHandler c) where
  pcWf := solanaBuiltinSyscallHandler_pcWf c
  fp := fun h => solanaBuiltinSyscallHandler_fp c _ _ _ h
  haltFp := fun hr h => (solanaBuiltin_keeps hr (.inr ⟨_, h⟩)).2.2.2.2
  rodata := fun hr h => congrArg MemRegion.vaddr (solanaBuiltin_keeps hr (.inl h)).1.rodata
  stack := fun {hash st st'} h => by
    obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := solanaBuiltin_invariants c hash st st' h
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  units := fun {hash st st'} h hu => by
    have k := solanaBuiltin_pays c hash st
    rw [h] at k
    exact ⟨k.2 hu.1, Int.lt_of_le_of_lt k.1 hu.2⟩

#trjitt_verify_axioms solanaBuiltin_memorySyscalls
#trjitt_verify_axioms solanaBuiltin_keeps
#trjitt_verify_axioms solanaBuiltin_targetWf

end Trjitt.SvmSyscalls
