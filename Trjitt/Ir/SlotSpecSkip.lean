-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecCopy

/-!
# System calls a resumed call need not make again (`Trjitt.Ir.SlotSpec`)

`sysSkip` says of a system call the template makes what it costs and where the bytes it leaves come from, when every matching call makes it in
the same way: the same place, the same length, the same compute units. `sysSkip_sound`: the reference handler then continues for each of them.
It covers what programs do before they compute with their per-call data: memory calls, the log line with an instruction's name, the clock and rent, and the
derivation of addresses.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Decompile.FissionCert (byteOf word_ext)
set_option linter.deprecated false

/-! ## 1. Compute units -/

theorem consumeCu_ok (s : VmState) (k : UInt64) (h : (k.toNat : Int) ≤ s.cu.toInt) :
    ∃ c, consumeCu s k = some { s with cu := c } ∧ c.toInt = s.cu.toInt - k.toNat := by
  have h0 : ¬ s.cu < 0 := by rw [Int64.lt_iff_toInt_lt]; show ¬ s.cu.toInt < 0; omega
  have hu : (s.cu.toUInt64.toNat : Int) = s.cu.toInt := by
    have := Int64.toInt_lt s.cu
    have e : s.cu.toInt = Int.bmod s.cu.toUInt64.toNat (2 ^ 64) := by
      show s.cu.toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_bmod]; rfl
    have hl := s.cu.toUInt64.toNat_lt
    rw [e] at h this ⊢
    rw [Int.bmod_def] at *
    split at * <;> omega
  have h1 : ¬ k > s.cu.toUInt64 := by
    show ¬ s.cu.toUInt64 < k
    rw [UInt64.lt_iff_toNat_lt]; omega
  refine ⟨Int64.ofUInt64 (s.cu.toUInt64 - k), by unfold consumeCu; simp only [h0, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte], ?_⟩
  have hs : (s.cu.toUInt64 - k).toNat = s.cu.toUInt64.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have := Int64.toInt_lt s.cu
  show (Int64.ofUInt64 _).toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_bmod]
  show Int.bmod ((s.cu.toUInt64 - k).toNat : Int) _ = _
  rw [hs, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-! ## 2. Memory -/

/-- `n` bytes at `o` replaced by bytes with sources `f` (across flat and external regions). -/
theorem Copy.blitAll {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s)
    {mt : GuestMem} {d : SliceDst} (hd : d.Valid s.mem)
    (htsz : ∀ i, d = .ext i → (mt.extRegions[i]!).data.size = (s.mem.extRegions[i]!).data.size)
    {src : ByteArray} {o so n : Nat} {f : Nat → Nat}
    (hs : so + n ≤ src.size) (hb : o + n ≤ (d.region s.mem).data.size)
    (hf : ∀ k, k < n → SrcOk I (f k) (src.get! (so + k))) :
    Copy (S.putDst mt d o n f) I
      { s with mem := s.mem.setSlice d (blitBytesSlice (d.region s.mem).data o src so n) } := by
  have hdst : MemOk I (S.dst d) (d.region s.mem).data := by
    cases d with
    | stack => exact h.stack
    | input => exact h.input
    | heap  => exact h.heap
    | ext i => exact h.ext i hd
  have hm (sz : Nat) : MemOk I (putSrc (padZeros (S.dst d) sz) o n f)
      (blitBytesSlice (d.region s.mem).data o src so n) := by
    refine (hdst.pad sz).put (blitBytesSlice_size _ _ _ _ _) (fun k hk hi => ?_) fun i hi hn => ?_
    · rw [blit_get! _ _ _ _ _ _ hs hb hi, ite_of_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]; exact hf k hk
    · rw [blit_get! _ _ _ _ _ _ hs hb hi, ite_of_not hn]
  cases d with
  | stack => exact ⟨h.regs, hm (o + n), h.heap, h.input, h.frSize, h.fr, h.ext⟩
  | input => exact ⟨h.regs, h.stack, h.heap, hm (o + n), h.frSize, h.fr, h.ext⟩
  | heap  => exact ⟨h.regs, h.stack, hm (o + n), h.input, h.frSize, h.fr, h.ext⟩
  | ext idx =>
    simp only [Prov.putDst, htsz idx rfl]
    exact h.putExt hd (hm _)

theorem Copy.fillAll {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s)
    {mt : GuestMem} {d : SliceDst} (hd : d.Valid s.mem)
    (htsz : ∀ i, d = .ext i → (mt.extRegions[i]!).data.size = (s.mem.extRegions[i]!).data.size)
    (o n : Nat) (val : UInt8) :
    Copy (S.putDst mt d o n fun _ => 0) I
      { s with mem := s.mem.setSlice d (fillBytes (d.region s.mem).data o n val) } := by
  have hdst : MemOk I (S.dst d) (d.region s.mem).data := by
    cases d with
    | stack => exact h.stack
    | input => exact h.input
    | heap  => exact h.heap
    | ext i => exact h.ext i hd
  have hm (sz : Nat) : MemOk I (putSrc (padZeros (S.dst d) sz) o n fun _ => 0)
      (fillBytes (d.region s.mem).data o n val) := by
    refine (hdst.pad sz).put (fillBytes_size _ _ _ _) (fun _ _ _ => SrcOk.none) fun i _ hn => ?_
    rw [fill_get!, ite_of_not fun hh => hn ⟨hh.1, hh.2.1⟩]
  cases d with
  | stack => exact ⟨h.regs, hm (o + n), h.heap, h.input, h.frSize, h.fr, h.ext⟩
  | input => exact ⟨h.regs, h.stack, h.heap, hm (o + n), h.frSize, h.fr, h.ext⟩
  | heap  => exact ⟨h.regs, h.stack, hm (o + n), h.input, h.frSize, h.fr, h.ext⟩
  | ext idx =>
    simp only [Prov.putDst, htsz idx rfl]
    exact h.putExt hd (hm _)

theorem MemRel.hostAligned_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (c : SyscallCfg) (vaddr len : UInt64) (n : Nat) :
    hostAligned c a vaddr len n = hostAligned c t vaddr len n := by
  simp only [hostAligned, hostOffset, MemRegion.sliceOffset, MemRegion.offsetOf, h.stack.vaddr, h.stack.size,
    h.input.vaddr, h.input.size, h.heap.vaddr, h.heap.size, h.rodata,
    findExtRegionIdx_congr_layout h.extLayout]

theorem MemRel.outsApart_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig) (x y : UInt64) : pdaOutsApart cfg a x y = pdaOutsApart cfg t x y := by
  simp only [pdaOutsApart, h.locateWrite_eq]

/-- Text all of whose bytes are ASCII is valid. -/
theorem utf8_ascii (b : ByteArray) : ∀ (n o : Nat), (∀ k, k < n → b.get! (o + k) ≤ 0x7F) → isValidUtf8Slice.go b n o = true
  | 0, _, _ => by unfold isValidUtf8Slice.go; rfl
  | n + 1, o, h => by
    unfold isValidUtf8Slice.go
    have := h 0 (by omega)
    rw [Nat.add_zero] at this
    simp only [this, ↓reduceIte]
    exact utf8_ascii b n (o + 1) fun k hk => by have := h (k + 1) (by omega); rwa [show o + (k + 1) = o + 1 + k by omega] at this

/-! ## 3. The calls -/

/-- What a system call leaves alone (`extRegions` keep their count, addresses, permissions and lengths). -/
structure Quiet (s s' : VmState) : Prop where
  pc : s'.pc = s.pc
  frames : s'.frames = s.frames
  fv : s'.faultVaddr = s.faultVaddr
  fl : s'.faultLen = s.faultLen
  fk : s'.faultKind = s.faultKind
  rd : s'.returnData = s.returnData
  rp : s'.returnProgramId = s.returnProgramId
  ro : s'.mem.rodata = s.mem.rodata
  ext : extMeta s'.mem = extMeta s.mem

/-- The call goes the same way in `s` whatever its unknown bytes are: it costs `k` and leaves sources `S'`. -/
def Skips (c : SyscallCfg) (h : UInt32) (I : ByteArray) (s : VmState) (k : UInt64) (S' : Prov) : Prop :=
  (k.toNat : Int) ≤ s.cu.toInt → ∃ s', slotHandler c h s = .cont s' ∧ Copy S' I s' ∧ s'.cu.toInt = s.cu.toInt - k.toNat ∧ Quiet s s'

theorem quiet_setSlice {m : GuestMem} {d : SliceDst} (hd : d.Valid m) {da : ByteArray}
    (hsz : da.size = (d.region m).data.size) :
    (m.setSlice d da).rodata = m.rodata ∧ extMeta (m.setSlice d da) = extMeta m := by
  cases d with
  | stack | input | heap => exact ⟨rfl, rfl⟩
  | ext idx => exact ⟨rfl, extMeta_set! m idx da hd hsz⟩

theorem quiet_slice_all {s : VmState} {d : SliceDst} (hd : d.Valid s.mem) (cu : Int64) (da : ByteArray)
    (hsz : da.size = (d.region s.mem).data.size) (v : UInt64) :
    Quiet s (({ s with cu := cu, mem := s.mem.setSlice d da } : VmState).setReg 0 v) := by
  obtain ⟨hro, hext⟩ := quiet_setSlice hd hsz
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hro, hext⟩

/-- `sol_log_`. -/
def skipLog (c : SyscallCfg) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 1 = false ∧ T.reg 2 = false then
    match readKnown c.vm t.mem T (t.getReg 1) (t.getReg 2) with
    | some b => if b.size = (t.getReg 2).toNat ∧ b.data.all (· ≤ 0x7F) then some (if t.getReg 2 ≥ 100 then t.getReg 2 else 100, S.setReg 0 #[]) else none
    | none => none
  else none

/-- An empty slice does not translate either pointer. For a nonempty one, record
the write location and the source of each byte (unknown for a fill). -/
private def memWrite (c : SyscallCfg) (t : VmState) (S : Prov) (copy : Bool) :
    Option (Bool × (Unit → Prov)) :=
  let n := t.getReg 3
  if n == 0 then some (true, fun _ => S)
  else
    (locateWrite c.vm t.mem (t.getReg 1) n).bind fun (d, od) =>
      let writable := (d.region t.mem).writable
      if copy then
        (locRAll c.vm t.mem (t.getReg 2) n).bind fun (rs, os) =>
          let a := S.loc rs
          some (writable, fun _ => S.putDst t.mem d od n.toNat fun k => a.getD (os + k) 0)
      else
        some (writable, fun _ => S.putDst t.mem d od n.toNat fun _ => 0)

/-- `sol_memcpy_` and `sol_memmove_`. -/
def skipCopy (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ 11 ≤ t.regs.size ∧
      (h = SYS_SOL_MEMCPY → absDiffU64 (t.getReg 1) (t.getReg 2) ≥ t.getReg 3) then
    match memWrite c t S true with
    | some (ok, put) => if ok then some (memOpCuCost (t.getReg 3), (put ()).setReg 0 #[]) else none
    | none => none
  else none

/-- `sol_memset_`. -/
def skipSet (c : SyscallCfg) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 1 = false ∧ T.reg 3 = false ∧ 11 ≤ t.regs.size then
    match memWrite c t S false with
    | some (ok, put) => if ok then some (memOpCuCost (t.getReg 3), (put ()).setReg 0 #[]) else none
    | none => none
  else none

/-- `sol_memcmp_` writes four bytes even when both input slices are empty. -/
def skipCmp (c : SyscallCfg) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ T.reg 4 = false ∧
      ((t.getReg 3 == 0) || ((locRAll c.vm t.mem (t.getReg 1) (t.getReg 3)).isSome &&
        (locRAll c.vm t.mem (t.getReg 2) (t.getReg 3)).isSome)) = true ∧ hostAligned c t.mem (t.getReg 4) 4 4 = true then
    match writeSpot c.vm t.mem (t.getReg 4) 4 with
    | some (d, od) =>
      let src := if t.getReg 3 == 0 then 1 else 0
      some (memOpCuCost (t.getReg 3), (S.putDst t.mem d od 4 fun _ => src).setReg 0 #[])
    | none => none
  else none

/-- What the typed getters charge. -/
def typedCost (h : UInt32) (n : Nat) : UInt64 :=
  if h = SYS_SOL_GET_CLOCK_SYSVAR then 140 else if h = SYS_SOL_GET_RENT_SYSVAR then 124 else 100 + UInt64.ofNat n

/-- The typed sysvar getters. -/
def skipTyped (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 1 = false ∧ sysvarOutOk c (t.getReg 1) = true then
    match sysvarImage c h with
    | none => none
    | some bs =>
      match writeSpot c.vm t.mem (t.getReg 1) bs.size with
      | some (d, od) =>
        if hostAligned c t.mem (t.getReg 1) (UInt64.ofNat bs.size) 8 = true then some (typedCost h bs.size, (S.putDst t.mem d od bs.size fun _ => 0).setReg 0 #[]) else none
      | none => none
  else none

/-- `sol_create_program_address`, when it gives an address. -/
def skipCreate (c : SyscallCfg) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 4 = false ∧ hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true then
    match pdaKnown c.vm t T 16 with
    | none => none
    | some (seeds, pid) =>
      let h := c.crypto.sha256 (seeds ++ pid ++ pdaMarker)
      if c.crypto.onCurve h then none
      else
        match writeSpot c.vm t.mem (t.getReg 4) h.size with
        | some (d, od) => some (pdaUnits, (S.putDst t.mem d od h.size fun _ => 0).setReg 0 #[])
        | none => none
  else none

/-- `sol_try_find_program_address`, when it finds one. -/
def skipFind (c : SyscallCfg) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if T.reg 4 = false ∧ T.reg 5 = false ∧ hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true ∧ pdaOutsApart c.vm t.mem (t.getReg 4) (t.getReg 5) = true then
    match pdaKnown c.vm t T 15 with
    | none => none
    | some (seeds, pid) =>
      match pdaFind c.crypto seeds pid 0 255 with
      | none => none
      | some (k, h) =>
        match writeSpot c.vm t.mem (t.getReg 4) h.size, putAt c.vm t.mem T (t.getReg 4) h with
        | some (d, od), some (m1, _) =>
          match writeSpot c.vm m1 (t.getReg 5) 1 with
          | some (e, oe) => some (pdaUnits * (k.toUInt64 + 1), ((S.putDst t.mem d od h.size fun _ => 0).putDst m1 e oe 1 fun _ => 0).setReg 0 #[])
          | none => none
        | _, _ => none
  else none

def sysSkip (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) (S : Prov) : Option (UInt64 × Prov) :=
  if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then skipCopy c h t T S
  else if h = SYS_SOL_MEMSET then skipSet c t T S
  else if h = SYS_SOL_MEMCMP then skipCmp c t T S
  else if h = SYS_SOL_LOG then skipLog c t T S
  else if isTypedGetter h then skipTyped c h t T S
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then skipCreate c t T S
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then skipFind c t T S
  else none

section
variable {c : SyscallCfg} {s t : VmState} {T : Marks} {S S' : Prov} {I : ByteArray} {k : UInt64}

theorem skipLog_sound (hrel : PrefixRel T s t) (hc : Copy S I s) (h : skipLog c t T S = some (k, S')) : Skips c SYS_SOL_LOG I s k S' := by
  intro hcu
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  unfold skipLog at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  split at h
  rotate_left
  · cases h
  rename_i b hb
  split at h
  rotate_left
  · cases h
  rename_i ha
  cases h
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 hg.1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 hg.2
  have hr := readKnown_sound hrel.mem hb
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  have hne : ¬ (SYS_SOL_LOG = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∨ SYS_SOL_LOG = SYS_SOL_GET_LAST_RESTART_SLOT) := by decide
  have h1 : (SYS_SOL_LOG == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_LOG == SYS_SOL_PANIC) = false := by decide
  have hrun : slotHandler c SYS_SOL_LOG s = .cont (({ s with cu := cu } : VmState).setReg 0 0) := by
    unfold slotHandler
    rw [ite_of_not hne]
    unfold solanaBuiltinSyscallHandler
    dsimp only
    simp only [h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, hcu1]
    unfold readGuestSlice at hr
    split at hr
    · cases hr
    rename_i buf off hres
    have hv : isValidUtf8Slice buf off (t.getReg 2).toNat = true := by
      unfold isValidUtf8Slice
      apply utf8_ascii
      intro j hj
      split at hr
      · rename_i hz
        have : t.getReg 2 = 0 := by simpa using hz
        rw [this] at hj; exact absurd hj (Nat.not_lt_zero _)
      · cases hr
        have hsize := ha.1
        rw [ByteArray.size_extract] at hsize
        have hall := Array.all_eq_true.mp ha.2 j (by show j < (buf.extract off (off + (t.getReg 2).toNat)).size; rw [ByteArray.size_extract]; omega)
        have eg : (buf.extract off (off + (t.getReg 2).toNat)).get! j = (buf.extract off (off + (t.getReg 2).toNat)).data[j]'(by
          show j < (buf.extract off (off + (t.getReg 2).toNat)).size; rw [ByteArray.size_extract]; omega) := getElem!_pos _ j _
        rw [← eg, extract_get! buf off _ j (by omega) (by omega)] at hall
        exact of_decide_eq_true hall
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, hrun, (hc.congr (s' := { s with cu := cu }) rfl rfl rfl).setReg hsz (r := 0) (by decide) RegOk.none, hcu2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The handler of a call that is no typed getter of its own. -/
theorem slotHandler_builtin {h : UInt32} (hne : ¬ (h = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∨ h = SYS_SOL_GET_LAST_RESTART_SLOT)) (s : VmState) :
    slotHandler c h s = solanaBuiltinSyscallHandler c h s := by unfold slotHandler; rw [ite_of_not hne]

/-- What is left to show once the handler's result is known. -/
theorem skips_of_all {h : UInt32} {S1 : Prov} (hsz : 11 ≤ s.regs.size) (cu : Int64) (d : SliceDst)
    (hd : d.Valid s.mem) (da : ByteArray) (hdasz : da.size = (d.region s.mem).data.size)
    (hrun : slotHandler c h s = .cont (({ s with cu := cu, mem := s.mem.setSlice d da } : VmState).setReg 0 0))
    (hcu : cu.toInt = s.cu.toInt - k.toNat)
    (hc : Copy S1 I { s with mem := s.mem.setSlice d da }) :
    ∃ s', slotHandler c h s = .cont s' ∧ Copy (S1.setReg 0 #[]) I s' ∧ s'.cu.toInt = s.cu.toInt - k.toNat ∧ Quiet s s' :=
  ⟨_, hrun, (hc.congr (s' := { s with cu := cu, mem := s.mem.setSlice d da }) rfl rfl rfl).setReg hsz (r := 0) (by decide) RegOk.none,
   hcu, quiet_slice_all hd _ _ hdasz _⟩

/-- Empty copies and fills still pay the memory syscall charge and return zero. -/
private theorem skip_empty {h : UInt32} (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE ∨ h = SYS_SOL_MEMSET)
    (hsz : 11 ≤ s.regs.size) (hc : Copy S I s) (hz : s.getReg 3 = 0) :
    Skips c h I s (memOpCuCost 0) (S.setReg 0 #[]) := by
  intro hcu
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  refine ⟨({ s with cu := cu } : VmState).setReg 0 0, ?_,
    (hc.congr (s' := { s with cu := cu }) rfl rfl rfl).setReg hsz (r := 0) (by decide) RegOk.none,
    hcu2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rcases hh with rfl | rfl | rfl <;> rw [slotHandler_builtin (by decide)] <;>
    unfold solanaBuiltinSyscallHandler <;> dsimp only <;>
    simp (config := { decide := true }) only [hz, hcu1, resolveReadSlice, blitGuestSliceFrom, fillGuestSlice,
      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

theorem skipCopy_sound {h : UInt32} (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE) (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipCopy c h t T S = some (k, S')) :
    Skips c h I s k S' := by
  intro hcu
  unfold skipCopy at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g2, g3, sz, g4⟩ := hg
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact sz
  split at hk
  rotate_left
  · cases hk
  rename_i ok put hp
  split at hk
  rotate_left
  · cases hk
  rename_i hwr
  cases hk
  by_cases hz : t.getReg 3 = 0
  · simp only [memWrite, hz, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
    rw [hz] at hcu ⊢
    rw [← hp.2]
    exact skip_empty (hh.imp_right Or.inl) hsz hc ((hrel.regs.vals 3 g3).trans hz) hcu
  have g5 : (t.getReg 3 == 0) = false := by simpa using hz
  simp only [memWrite, g5, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def] at hp
  obtain ⟨⟨d, od⟩, hw, ⟨rs, os⟩, hr, he⟩ := hp
  cases he
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 g1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 g2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  obtain ⟨hd, hb⟩ := locateWrite_cases_all c.vm t.mem _ _ d od hw
  have hdS : d.Valid s.mem := hd.of_memRel hrel.mem
  obtain ⟨hsrc, hrsB⟩ := locRAll_bound c.vm t.mem _ _ rs os hr
  have hres : resolveReadSlice c.vm s.mem (t.getReg 2) (t.getReg 3) = some ((getLoc s.mem rs).data, os) := by
    rw [resolveReadSlice_eq_all c.vm s.mem _ _ g5, hrel.mem.locRAll_eq, hr]; rfl
  have hblit := blitGuestSliceFrom_some c.vm s.mem (t.getReg 1) (getLoc s.mem rs).data os (t.getReg 3) g5 d od
    (by rw [hrel.mem.locateWrite_eq]; exact hw) ((hrel.mem.dstRel_all d hd).writable.trans hwr)
  have hrun : slotHandler c h s = .cont (({ s with cu := cu, mem := s.mem.setSlice d (blitBytesSlice (d.region s.mem).data od (getLoc s.mem rs).data os (t.getReg 3).toNat) } : VmState).setReg 0 0) := by
    rcases hh with rfl | rfl
    · have g4 := g4 rfl
      have h1 : (SYS_SOL_MEMCPY == SYS_ABORT) = false := by decide
      have h2 : (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false := by decide
      have h3 : (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false := by decide
      have h4 : (SYS_SOL_MEMCPY == SYS_SOL_LOG_64 || SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
      have h5 : ¬ absDiffU64 (t.getReg 1) (t.getReg 2) < t.getReg 3 := UInt64.not_lt.mpr g4
      rw [slotHandler_builtin (by decide)]
      unfold solanaBuiltinSyscallHandler
      dsimp only
      simp only [h1, h2, h3, h4, h5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, hcu1, hres, hblit, decide_false, Bool.and_false]
    · have h1 : (SYS_SOL_MEMMOVE == SYS_ABORT) = false := by decide
      have h2 : (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false := by decide
      have h3 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false := by decide
      have h4 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64 || SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
      have h5 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false := by decide
      rw [slotHandler_builtin (by decide)]
      unfold solanaBuiltinSyscallHandler
      dsimp only
      simp only [h1, h2, h3, h4, h5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, hcu1, hres, hblit]
  obtain ⟨hs1, _, _⟩ := hrel.mem.srcAgree_all rs hrsB
  have hrsS : ∀ idx, rs = .ext idx → idx < s.mem.extRegions.size := fun idx he => by
    rw [hrel.mem.extSize]; exact hrsB idx he
  have htsz : ∀ i, d = .ext i → (t.mem.extRegions[i]!).data.size = (s.mem.extRegions[i]!).data.size := fun i he => by
    subst he; exact (hrel.mem.ext i hd).size.symm
  exact skips_of_all hsz cu d hdS _ (blitBytesSlice_size _ _ _ _ _) hrun hcu2
    (hc.blitAll hdS htsz (by rw [hs1]; exact hsrc) (by rw [(hrel.mem.dstRel_all d hd).size]; exact hb)
      fun j hj => hc.loc rs hrsS _ (by rw [hs1]; omega))

theorem skipSet_sound (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipSet c t T S = some (k, S')) : Skips c SYS_SOL_MEMSET I s k S' := by
  intro hcu
  unfold skipSet at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g3, sz⟩ := hg
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact sz
  split at hk
  rotate_left
  · cases hk
  rename_i ok put hp
  split at hk
  rotate_left
  · cases hk
  rename_i hwr
  cases hk
  by_cases hz : t.getReg 3 = 0
  · simp only [memWrite, hz, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
    rw [hz] at hcu ⊢
    rw [← hp.2]
    exact skip_empty (.inr (.inr rfl)) hsz hc ((hrel.regs.vals 3 g3).trans hz) hcu
  have g5 : (t.getReg 3 == 0) = false := by simpa using hz
  simp only [memWrite, g5, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def] at hp
  obtain ⟨⟨d, od⟩, hw, he⟩ := hp
  cases he
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 g1
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  obtain ⟨hd, _⟩ := locateWrite_cases_all c.vm t.mem _ _ d od hw
  have hdS : d.Valid s.mem := hd.of_memRel hrel.mem
  have hwa : (d.region s.mem).writable = true := (hrel.mem.dstRel_all d hd).writable.trans hwr
  have hfill : fillGuestSlice c.vm s.mem (t.getReg 1) (t.getReg 3) (s.getReg 2).toUInt8 =
      some (s.mem.setSlice d (fillBytes (d.region s.mem).data od (t.getReg 3).toNat (s.getReg 2).toUInt8)) := by
    unfold fillGuestSlice
    simp only [g5, Bool.false_eq_true, ↓reduceIte, hrel.mem.locateWrite_eq, hw, hwa]
  have hrun : slotHandler c SYS_SOL_MEMSET s =
      .cont (({ s with cu := cu, mem := s.mem.setSlice d (fillBytes (d.region s.mem).data od (t.getReg 3).toNat (s.getReg 2).toUInt8) } : VmState).setReg 0 0) := by
    have h1 : (SYS_SOL_MEMSET == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_MEMSET == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_MEMSET == SYS_SOL_LOG_64 || SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
    have h5 : (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false := by decide
    have h6 : (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false := by decide
    rw [slotHandler_builtin (by decide)]
    unfold solanaBuiltinSyscallHandler
    dsimp only
    simp only [h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e3, hcu1, hfill]
  have htsz : ∀ i, d = .ext i → (t.mem.extRegions[i]!).data.size = (s.mem.extRegions[i]!).data.size := fun i he => by
    subst he; exact (hrel.mem.ext i hd).size.symm
  exact skips_of_all hsz cu d hdS _ (fillBytes_size _ _ _ _) hrun hcu2
    (hc.fillAll hdS htsz od (t.getReg 3).toNat (s.getReg 2).toUInt8)

/-- A write of known length: where it lands, and that the bytes there lose their sources. -/
theorem write_spot_src {S : Prov} {T : Marks} {a t : GuestMem} (hm : MemRel T a t)
    {vaddr : UInt64} {n : Nat} {d : SliceDst} {od : Nat} (hw : writeSpot c.vm t vaddr n = some (d, od))
    {s : VmState} (hs : s.mem = a) (hc : Copy S I s) (bs : ByteArray) (hbs : bs.size = n) :
    ∀ f : Nat → Nat, (∀ j, j < n → SrcOk I (f j) (bs.get! j)) →
    d.Valid a ∧ writeGuestSlice c.vm a vaddr bs = some (a.setSlice d (blitBytesSlice (d.region a).data od bs 0 n)) ∧
      Copy (S.putDst t d od n f) I { s with mem := a.setSlice d (blitBytesSlice (d.region a).data od bs 0 n) } := by
  intro f hf
  subst hs
  obtain ⟨hd, hb, H⟩ := writeSpot_spec hm hw
  have hdA : d.Valid s.mem := hd.of_memRel hm
  have htsz : ∀ i, d = .ext i → (t.extRegions[i]!).data.size = (s.mem.extRegions[i]!).data.size := fun i he => by
    subst he; exact (hm.ext i hd).size.symm
  exact ⟨hdA, H bs hbs, hc.blitAll hdA htsz (by omega) (by rw [(hm.dstRel_all d hd).size]; exact hb) fun j hj => by simpa using hf j hj⟩

theorem write_spot_all {S : Prov} {T : Marks} {a t : GuestMem} (hm : MemRel T a t)
    {vaddr : UInt64} {n : Nat} {d : SliceDst} {od : Nat} (hw : writeSpot c.vm t vaddr n = some (d, od))
    {s : VmState} (hs : s.mem = a) (hc : Copy S I s) (bs : ByteArray) (hbs : bs.size = n) :
    d.Valid a ∧ writeGuestSlice c.vm a vaddr bs = some (a.setSlice d (blitBytesSlice (d.region a).data od bs 0 n)) ∧
      Copy (S.putDst t d od n fun _ => 0) I { s with mem := a.setSlice d (blitBytesSlice (d.region a).data od bs 0 n) } :=
  write_spot_src hm hw hs hc bs hbs _ fun _ _ => SrcOk.none

theorem skipCmp_sound (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipCmp c t T S = some (k, S')) : Skips c SYS_SOL_MEMCMP I s k S' := by
  intro hcu
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  unfold skipCmp at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  split at hk
  rotate_left
  · cases hk
  rename_i d od hw
  dsimp only at hk
  cases hk
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 g1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 g2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  have e4 : s.getReg 4 = t.getReg 4 := hrel.regs.vals 4 g4
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  have res : ∃ b1 o1 b2 o2,
      resolveReadSlice c.vm s.mem (t.getReg 1) (t.getReg 3) = some (b1, o1) ∧
      resolveReadSlice c.vm s.mem (t.getReg 2) (t.getReg 3) = some (b2, o2) := by
    by_cases hz : (t.getReg 3 == 0) = true
    · exact ⟨.empty, 0, .empty, 0, by simp [resolveReadSlice, hz]⟩
    have hn := Bool.eq_false_iff.mpr hz
    simp only [hn, Bool.false_or, Bool.and_eq_true, Option.isSome_iff_exists] at g5
    obtain ⟨⟨p1, hr1⟩, ⟨p2, hr2⟩⟩ := g5
    simp only [resolveReadSlice_eq_all _ _ _ _ hn, hrel.mem.locRAll_eq, hr1, hr2, Option.map_some]
    exact ⟨_, _, _, _, rfl, rfl⟩
  obtain ⟨b1, o1, b2, o2, r1, r2⟩ := res
  obtain ⟨hd, hwr, hcp⟩ := write_spot_src hrel.mem hw rfl hc
    (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (t.getReg 3).toNat).toUInt32) rfl
    (fun _ => if t.getReg 3 == 0 then 1 else 0) (by
      intro j hj
      split
      · rename_i hz
        rw [beq_iff_eq.mp hz]
        have hj : j < 4 := hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rw [show compareBytesDiffAt b1 o1 b2 o2 (UInt64.toNat 0) = 0 from rfl]
        refine .inr (.inl ⟨by decide, by decide, ?_⟩)
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · exact SrcOk.none)
  have g6 : hostAligned c s.mem (t.getReg 4) 4 4 = true := by rw [hrel.mem.hostAligned_eq]; exact g6
  refine skips_of_all hsz cu d hd _ (blitBytesSlice_size _ _ _ _ _) ?_ hcu2 hcp
  have h1 : (SYS_SOL_MEMCMP == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMCMP == SYS_SOL_LOG_64 || SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false := by decide
  have h6 : (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false := by decide
  have h7 : (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false := by decide
  rw [slotHandler_builtin (by decide)]
  unfold solanaBuiltinSyscallHandler
  dsimp only
  simp only [h1, h2, h3, h4, h5, h6, h7, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4, hcu1, r1, r2, hwr, g6, Bool.not_true]

theorem skipTyped_sound {h : UInt32} (hh : isTypedGetter h = true) (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipTyped c h t T S = some (k, S')) :
    Skips c h I s k S' := by
  intro hcu
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  unfold skipTyped at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g2⟩ := hg
  split at hk
  · cases hk
  rename_i bs hbs
  split at hk
  rotate_left
  · cases hk
  rename_i d od hw
  split at hk
  rotate_left
  · cases hk
  rename_i hal
  cases hk
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 g1
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  obtain ⟨hd, hwr, hcp⟩ := write_spot_all hrel.mem hw rfl hc bs rfl
  rw [← hrel.mem.hostAligned_eq] at hal
  refine skips_of_all hsz cu d hd _ (blitBytesSlice_size _ _ _ _ _) ?_ hcu2 hcp
  have typed : ∀ (id : ByteArray) (sz n : Nat) (cost : UInt64) (e : ByteArray), c.sysvars.find id = some e → e.size = sz → bs = e ++ zeroBytes (n - sz) → UInt64.ofNat bs.size = n.toUInt64 →
      consumeCu s cost = some { s with cu := cu } →
      typedSysvar c id sz n cost s = .cont (({ s with cu := cu, mem := s.mem.setSlice d (blitBytesSlice (d.region s.mem).data od bs 0 bs.size) } : VmState).setReg 0 0) := by
    intro id sz n cost e f1 f2 f3 f4 f5
    unfold typedSysvar sysvarWrite
    rw [← f4]
    simp only [f5, e1, g2, hal, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, f1, f2, bne_self_eq_false, ← f3, hwr]
  have own : typedCost h bs.size = 100 + UInt64.ofNat bs.size →
      typedGetter c h s = .cont (({ s with cu := cu, mem := s.mem.setSlice d (blitBytesSlice (d.region s.mem).data od bs 0 bs.size) } : VmState).setReg 0 0) := fun hcost => by
    rw [hcost] at hcu1
    unfold typedGetter sysvarWrite
    simp only [hbs, hcu1, e1, g2, hal, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hwr]
  simp only [isTypedGetter, Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((rfl | rfl) | rfl) | rfl
  · simp only [sysvarImage, ↓reduceIte, Option.bind_eq_some_iff] at hbs
    obtain ⟨e, he, hbs⟩ := hbs
    split at hbs
    · rename_i h40; cases hbs
      exact typed SYSVAR_CLOCK_ID 40 40 140 e he h40 rfl (by rw [ByteArray.size_append, h40]; rfl) hcu1
    · cases hbs
  · have hne : ¬ SYS_SOL_GET_RENT_SYSVAR = SYS_SOL_GET_CLOCK_SYSVAR := by decide
    simp only [sysvarImage, hne, ↓reduceIte, Option.bind_eq_some_iff] at hbs
    obtain ⟨e, he, hbs⟩ := hbs
    split at hbs
    · rename_i h17; cases hbs
      exact typed SYSVAR_RENT_ID 17 24 124 e he h17 rfl (by rw [ByteArray.size_append, h17]; rfl) hcu1
    · cases hbs
  · exact own rfl
  · exact own rfl

/-- The inputs of a derivation, with the alignment its handler asks for. -/
theorem pda_inputs (hrel : PrefixRel T s t) {mx : UInt64} {p : ByteArray × ByteArray} (h : pdaKnown c.vm t T mx = some p)
    (hal : hostAligned c t.mem (t.getReg 1) (t.getReg 2 * 16) 8 = true) : pdaInputs c s mx = some p := by
  have hr := pdaKnown_sound hrel h
  unfold pdaKnown at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  unfold pdaInputs
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 hg.1, show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 hg.2.1, hrel.mem.hostAligned_eq, hal]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact hr

theorem skipCreate_sound (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipCreate c t T S = some (k, S')) : Skips c SYS_SOL_CREATE_PROGRAM_ADDRESS I s k S' := by
  intro hcu
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  unfold skipCreate at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  split at hk
  · cases hk
  rename_i seeds pid hp
  dsimp only at hk
  split at hk
  · cases hk
  rename_i hcv
  split at hk
  rotate_left
  · cases hk
  rename_i d od hw
  cases hk
  have e4 : s.getReg 4 = t.getReg 4 := hrel.regs.vals 4 hg.1
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  obtain ⟨hd, hwr, hcp⟩ := write_spot_all hrel.mem hw rfl hc _ rfl
  refine skips_of_all hsz cu d hd _ (blitBytesSlice_size _ _ _ _ _) ?_ hcu2 hcp
  rw [slotHandler_builtin (by decide)]
  show handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS s = _
  unfold handlePdaSyscall sysvarWrite
  simp only [beq_self_eq_true, ↓reduceIte, pda_inputs hrel hp hg.2, hcu1, hcv, Bool.false_eq_true, e4, hwr]

theorem skipFind_sound (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : skipFind c t T S = some (k, S')) : Skips c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS I s k S' := by
  intro hcu
  have hsz : 11 ≤ s.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  unfold skipFind at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g4, g5, g6, g7⟩ := hg
  split at hk
  · cases hk
  rename_i seeds pid hp
  split at hk
  · cases hk
  rename_i n h hf
  split at hk
  rotate_left
  · cases hk
  rename_i d od m1 T1 hw hput
  split at hk
  rotate_left
  · cases hk
  rename_i e oe hw2
  cases hk
  have e4 : s.getReg 4 = t.getReg 4 := hrel.regs.vals 4 g4
  have e5 : s.getReg 5 = t.getReg 5 := hrel.regs.vals 5 g5
  obtain ⟨cu, hcu1, hcu2⟩ := consumeCu_ok s _ hcu
  obtain ⟨hd, hwr, hcp⟩ := write_spot_all hrel.mem hw rfl hc h rfl
  obtain ⟨hm1, -, -⟩ := putAt_sound hrel.mem hput hwr
  obtain ⟨he, hwr2, hcp2⟩ := write_spot_all (s := { s with mem := s.mem.setSlice d (blitBytesSlice (d.region s.mem).data od h 0 h.size) }) hm1 hw2 rfl hcp
    (ByteArray.mk #[(255 - n).toUInt8]) rfl
  have hne : (SYS_SOL_TRY_FIND_PROGRAM_ADDRESS == SYS_SOL_CREATE_PROGRAM_ADDRESS) = false := by decide
  have g7 : pdaOutsApart c.vm s.mem (t.getReg 4) (t.getReg 5) = true := by rw [hrel.mem.outsApart_eq]; exact g7
  refine ⟨_, ?_, (hcp2.congr (s' := { s with cu := cu, mem := _ }) rfl rfl rfl).setReg hsz (r := 0) (by decide) (v := 0) RegOk.none, hcu2, ?_⟩
  · rw [slotHandler_builtin (by decide)]
    show handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = _
    unfold handlePdaSyscall sysvarWrite
    simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pda_inputs hrel hp g6, hf, hcu1, e4, e5, g7, Bool.not_true, hwr, hwr2]
  · obtain ⟨hro1, hext1⟩ := quiet_setSlice hd (blitBytesSlice_size _ _ _ _ _)
    obtain ⟨hro2, hext2⟩ := quiet_setSlice he (blitBytesSlice_size _ _ _ _ _)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hro2.trans hro1, hext2.trans hext1⟩

/-- **The calls `sysSkip` accepts go the same way whatever the unknown bytes are.** -/
theorem sysSkip_sound {h : UInt32} (hrel : PrefixRel T s t) (hc : Copy S I s) (hk : sysSkip c h t T S = some (k, S')) : Skips c h I s k S' := by
  unfold sysSkip at hk
  split at hk
  · rename_i hh; exact skipCopy_sound hh hrel hc hk
  split at hk
  · rename_i hh; subst hh; exact skipSet_sound hrel hc hk
  split at hk
  · rename_i hh; subst hh; exact skipCmp_sound hrel hc hk
  split at hk
  · rename_i hh; subst hh; exact skipLog_sound hrel hc hk
  split at hk
  · rename_i hh; exact skipTyped_sound hh hrel hc hk
  split at hk
  · rename_i hh; subst hh; exact skipCreate_sound hrel hc hk
  split at hk
  · rename_i hh; subst hh; exact skipFind_sound hrel hc hk
  · cases hk

end

#trjitt_verify_axioms sysSkip_sound

end Trjitt.Ir.SlotSpec
