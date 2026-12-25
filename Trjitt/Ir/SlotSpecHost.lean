import Trjitt.AxiomGate
import Trjitt.Sha256Congr
import Trjitt.Ir.SlotSpecJoin
import Trjitt.Ir.SlotSpecSys

/-!
# Models of the remaining host calls (`Trjitt.Ir.SlotSpec`)

`builtinModel c` adds to `memModel c`:

* the typed sysvar getters and `sol_get_sysvar`, served from the slot's table `c.sysvars`. A sysvar
  the table lacks ends the prefix;
* `sol_sha256`, `sol_create_program_address`, `sol_try_find_program_address`: computed ahead of time
  when every byte they read is unmarked, so a derived address and its bump are known values;
  otherwise the bytes they may write and `r0` become marked;
* `sol_log_pubkey`, `sol_log_data`, `sol_set_return_data`: only `r0` changes;
  `sol_get_stack_height` marks `r0`; `sol_get_return_data` marks the bytes it may write and `r0`.

`hostModel c W` also steps through cross-program invocations: every input byte `W` marks becomes
marked, so do the data lengths in the account records the caller passed, nothing else changes, and `r0`
is 0.

Soundness is stated against `slotHandler c`, the builtin handler extended by the two typed sysvar
getters it leaves out, and carried to any handler with the same effect on registers and memory
(`SameEffect`, `HostSyscalls`): that is what a host asserts about its own system calls.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend

/-! ## 1. Writes of known and of unknown bytes -/

/-- `n` bytes at `od` of a write destination become marked (`x`) or unmarked. -/
def Marks.put (T : Marks) (d : SliceDst) (od n : Nat) (x : Bool) : Marks :=
  T.setDst d (fillBytes (T.dst d) od n (if x then 1 else 0))

theorem Marks.put_regs (T : Marks) (d : SliceDst) (od n : Nat) (x : Bool) :
    (T.put d od n x).regs = T.regs := T.setDst_regs _ _

theorem Marks.put_fm (T : Marks) (d : SliceDst) (od n : Nat) (x : Bool) :
    (T.put d od n x).fm = T.fm := T.setDst_fm _ _

/-- Where a write of `n` bytes at `vaddr` lands when it can succeed. -/
def writeSpot (cfg : AgaveConfig) (m : GuestMem) (vaddr : UInt64) (n : Nat) : Option (SliceDst × Nat) :=
  if n = 0 ∨ n ≥ UInt64.size then none
  else
    match locateWrite cfg m vaddr (UInt64.ofNat n) with
    | none => none
    | some (d, od) => if (d.region m).writable then some (d, od) else none

/-- Write `bs` at `vaddr`, known to the evaluator. -/
def putAt (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (vaddr : UInt64) (bs : ByteArray) :
    Option (GuestMem × Marks) :=
  (writeSpot cfg m vaddr bs.size).map fun p =>
    (copyData m p.1 p.2 bs 0 bs.size, T.put p.1 p.2 bs.size false)

/-- The `n` bytes at `vaddr` may be overwritten with anything. -/
def havocAt (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (vaddr : UInt64) (n : Nat) : Option Marks :=
  (writeSpot cfg m vaddr n).map fun p => T.put p.1 p.2 n true

theorem toNat_ofNat_size {n : Nat} (h : ¬ n ≥ UInt64.size) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by simpa [UInt64.size] using Nat.lt_of_not_ge h)

theorem writeSpot_spec {cfg : AgaveConfig} {T : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {vaddr : UInt64} {n : Nat} {d : SliceDst} {od : Nat} (h : writeSpot cfg t vaddr n = some (d, od)) :
    d.Valid t ∧ od + n ≤ (d.region t).data.size ∧
    ∀ bs : ByteArray, bs.size = n → writeGuestSlice cfg a vaddr bs =
      some (a.setSlice d (blitBytesSlice (d.region a).data od bs 0 n)) := by
  unfold writeSpot at h
  split at h
  · cases h
  rename_i hn
  simp only [not_or] at hn
  split at h
  · cases h
  rename_i d' od' hl
  split at h
  rotate_left
  · cases h
  rename_i hw
  injection h with h; injection h with h1 h2; subst h1; subst h2
  have hlen := toNat_ofNat_size hn.2
  obtain ⟨hd, hb⟩ := locateWrite_cases_all cfg t _ _ _ _ hl
  rw [hlen] at hb
  refine ⟨hd, hb, fun bs hsz => ?_⟩
  have hwA : (d'.region a).writable = true := (hrel.dstRel_all d' hd).writable.trans hw
  have hlA : locateWrite cfg a vaddr (UInt64.ofNat n) = some (d', od') := by
    rw [hrel.locateWrite_eq]; exact hl
  have h0 : (UInt64.ofNat n == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    have := congrArg UInt64.toNat h0
    rw [hlen] at this
    exact hn.1 this
  have h1 : (n == 0) = false := by simpa using hn.1
  have h2 : ¬ n ≥ UInt64.size := hn.2
  unfold writeGuestSlice
  simp only [hsz, h1, h2, Bool.false_eq_true, ↓reduceIte]
  rw [blitGuestSliceFrom_some cfg a _ _ _ _ h0 d' od' hlA hwA, hlen]

theorem putAt_sound {cfg : AgaveConfig} {T T' : Marks} {a t t' : GuestMem} (hrel : MemRel T a t)
    {vaddr : UInt64} {bs : ByteArray} (h : putAt cfg t T vaddr bs = some (t', T')) {a' : GuestMem}
    (hw : writeGuestSlice cfg a vaddr bs = some a') :
    MemRel T' a' t' ∧ T'.regs = T.regs ∧ T'.fm = T.fm := by
  unfold putAt at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨d, od⟩, hs, he⟩ := h
  injection he with h1 h2; subst h1; subst h2
  obtain ⟨hd, hb, hwr⟩ := writeSpot_spec hrel hs
  rw [hwr bs rfl] at hw
  injection hw with hw; subst hw
  refine ⟨?_, T.put_regs _ _ _ _, T.put_fm _ _ _ _⟩
  refine hrel.setSlice_all d hd _ _ _ ?_
  exact (hrel.dstRel_all d hd).blit od 0 bs.size _ _ _ (by omega) (by omega) hb
    (fillBytes_size _ _ _ _) (fun _ _ _ => rfl) (fun i _ hr' => fill_marks_out _ _ _ _ hr')

/-- Marking a range covers any rewrite of it. -/
theorem MemRel.havoc {T : Marks} {a t : GuestMem} (hrel : MemRel T a t) (d : SliceDst)
    (hd : d.Valid t) (od n : Nat) (da : ByteArray)
    (hsz : da.size = (d.region a).data.size)
    (hout : ∀ i, i < (d.region t).data.size → ¬ (od ≤ i ∧ i < od + n) →
      da.get! i = (d.region a).data.get! i) :
    MemRel (T.put d od n true) (a.setSlice d da) t := by
  have hD := hrel.dstRel_all d hd
  have hself : t = t.setSlice d (d.region t).data := (setSlice_self hd).symm
  rw [hself]
  refine hrel.setSlice_all d hd _ _ _ (hD.update da _ _ hsz rfl (fillBytes_size _ _ _ _) ?_)
  intro i hi hm
  by_cases hr : od ≤ i ∧ i < od + n
  · rw [fill_get!, ite_of_pos ⟨hr.1, hr.2, by rw [hD.mkSize]; exact hi⟩] at hm
    exact absurd hm (by decide)
  · rw [hout i hi hr]
    refine hD.bytes i hi ?_
    rwa [fill_get!, ite_of_not (fun hh => hr ⟨hh.1, hh.2.1⟩)] at hm

theorem havocAt_sound {cfg : AgaveConfig} {T T' : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {vaddr : UInt64} {n : Nat} (h : havocAt cfg t T vaddr n = some T') :
    MemRel T' a t ∧ T'.regs = T.regs ∧ T'.fm = T.fm ∧
    ∀ (bs : ByteArray) (a' : GuestMem), bs.size = n → writeGuestSlice cfg a vaddr bs = some a' →
      MemRel T' a' t := by
  unfold havocAt at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨d, od⟩, hs, he⟩ := h
  subst he
  obtain ⟨hd, hb, hwr⟩ := writeSpot_spec hrel hs
  have hself : a = a.setSlice d (d.region a).data := (setSlice_self (hd.of_memRel hrel)).symm
  refine ⟨?_, T.put_regs _ _ _ _, T.put_fm _ _ _ _, fun bs a' hsz hw => ?_⟩
  · have := hrel.havoc d hd od n _ rfl (fun _ _ _ => rfl)
    rwa [← hself] at this
  · rw [hwr bs hsz] at hw
    injection hw with hw; subst hw
    have hszD := (hrel.dstRel_all d hd).size
    refine hrel.havoc d hd od n _ (blitBytesSlice_size _ _ _ _ _) (fun i hi hr => ?_)
    rw [blit_get! _ _ _ _ _ _ (by omega) (by omega) (by omega), ite_of_not hr]

/-- Related states stay related when compute units and return data change, memories are replaced by
    related ones, and `r0` is set. -/
theorem PrefixRel.ret {T T' : Marks} {s t s' : VmState} (h : PrefixRel T s t) {mt : GuestMem}
    (hm : MemRel T' s'.mem mt) (hregs : T'.regs = T.regs) (hfm : T'.fm = T.fm)
    (hpc : s'.pc = s.pc) (hfr : s'.frames = s.frames) (va vt : UInt64)
    (hsr : s'.regs = s.regs.set! 0 va) (x : Bool) (hv : x = false → va = vt) :
    PrefixRel (T'.setReg 0 x) s' (({ t with mem := mt } : VmState).setReg 0 vt) := by
  have hr := (h.regs.of_regs_eq hregs).set 0 (by decide) va vt x hv
  refine ⟨hpc.trans h.pc, ?_, ?_, hm.setReg 0 x⟩
  · show FramesRel T'.fm s'.frames t.frames
    rw [hfr, hfm]; exact h.frames
  · show RegsRel _ s'.regs (t.regs.set! 0 vt)
    rw [hsr]; exact hr

/-! ## 2. Known reads -/

/-- The `len` bytes at `vaddr`, when none is marked. -/
def readKnown (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (vaddr len : UInt64) : Option ByteArray :=
  if len == 0 then some ByteArray.empty
  else
    match locRAll cfg m vaddr len with
    | none => none
    | some (r, o) =>
      if anyMarkedN (T.loc r) o len.toNat then none
      else some ((getLoc m r).data.extract o (o + len.toNat))

theorem extract_congr {a b : ByteArray} {o n : Nat} (ha : o + n ≤ a.size) (hb : o + n ≤ b.size)
    (h : ∀ k, k < n → a.get! (o + k) = b.get! (o + k)) :
    a.extract o (o + n) = b.extract o (o + n) := by
  have h1 : (a.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  have h2 : (b.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  apply Array.ext
  · exact h1.trans h2.symm
  · intro i hi1 hi2
    have hi : i < n := by rw [← h1]; exact hi1
    have e1 : (a.extract o (o + n)).get! i = (a.extract o (o + n)).data[i] := getElem!_pos _ i hi1
    have e2 : (b.extract o (o + n)).get! i = (b.extract o (o + n)).data[i] := getElem!_pos _ i hi2
    rw [← e1, ← e2, extract_get! a o (o + n) i (by omega) (by omega), extract_get! b o (o + n) i (by omega) (by omega)]
    exact h i hi

theorem readKnown_sound {cfg : AgaveConfig} {T : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {vaddr len : UInt64} {b : ByteArray} (h : readKnown cfg t T vaddr len = some b) :
    readGuestSlice cfg a vaddr len = some b := by
  unfold readKnown at h
  unfold readGuestSlice
  split at h
  · rename_i hz
    simp only [resolveReadSlice, hz, ↓reduceIte]
    exact h
  · rename_i hz
    have hz' : (len == 0) = false := by simpa using hz
    split at h
    · cases h
    rename_i r o hl
    split at h
    · cases h
    rename_i hm
    injection h with h; subst h
    rw [resolveReadSlice_eq_all cfg a _ _ hz', hrel.locRAll_eq, hl]
    simp only [Option.map, hz', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hb, hrB⟩ := locRAll_bound cfg t _ _ r o hl
    obtain ⟨hsz, _, hag⟩ := hrel.srcAgree_all r hrB
    rw [extract_congr (by rw [hsz]; exact hb) hb (fun k hk => hag (o + k) (by omega)
      (anyMarkedN_false _ _ _ (by simpa using hm) k hk))]

/-- A descriptor array of `n` 16-byte entries at `vaddr`, when none of its bytes is marked: the
    buffer it lies in and its offset. -/
def descsKnown (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (vaddr len : UInt64) :
    Option (ByteArray × Nat) :=
  if len == 0 then some (ByteArray.empty, 0)
  else
    match locRAll cfg m vaddr len with
    | none => none
    | some (r, o) =>
      if anyMarkedN (T.loc r) o len.toNat then none else some ((getLoc m r).data, o)

theorem descsKnown_sound {cfg : AgaveConfig} {T : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {vaddr len : UInt64} {dt : ByteArray} {o : Nat} (h : descsKnown cfg t T vaddr len = some (dt, o)) :
    ∃ da, resolveReadSlice cfg a vaddr len = some (da, o) ∧
      ∀ j, j < len.toNat → da.get! (o + j) = dt.get! (o + j) := by
  unfold descsKnown at h
  split at h
  · rename_i hz
    injection h with h; injection h with h1 h2; subst h1; subst h2
    exact ⟨ByteArray.empty, by simp only [resolveReadSlice, hz, ↓reduceIte], fun _ _ => rfl⟩
  · rename_i hz
    have hz' : (len == 0) = false := by simpa using hz
    split at h
    · cases h
    rename_i r o' hl
    split at h
    · cases h
    rename_i hm
    injection h with h; injection h with h1 h2; subst h1; subst h2
    obtain ⟨hb, hrB⟩ := locRAll_bound cfg t _ _ r o' hl
    obtain ⟨hsz, _, hag⟩ := hrel.srcAgree_all r hrB
    refine ⟨(getLoc a r).data, ?_, fun j hj => hag (o' + j) (by omega)
      (anyMarkedN_false _ _ _ (by simpa using hm) j hj)⟩
    rw [resolveReadSlice_eq_all cfg a _ _ hz', hrel.locRAll_eq, hl]; rfl

theorem word_congr {a b : ByteArray} {o : Nat} (h : ∀ k, k < 8 → a.get! (o + k) = b.get! (o + k)) :
    readU64LE a o = readU64LE b o :=
  readRegionBytes_congr ⟨0, a, true⟩ ⟨0, b, true⟩ .b8 o h

/-- Both words of descriptor `idx` agree. -/
theorem desc_congr {a b : ByteArray} {o n idx : Nat}
    (h : ∀ j, j < 16 * n → a.get! (o + j) = b.get! (o + j)) (hi : idx < n) :
    readU64LE a (o + idx * 16) = readU64LE b (o + idx * 16) ∧
    readU64LE a (o + idx * 16 + 8) = readU64LE b (o + idx * 16 + 8) := by
  constructor
  · exact word_congr fun k hk => by have := h (idx * 16 + k) (by omega); rwa [← Nat.add_assoc] at this
  · exact word_congr fun k hk => by
      have := h (idx * 16 + 8 + k) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

theorem mul16_toNat {n mx : UInt64} (h : n ≤ mx) (hmx : mx.toNat < 2 ^ 32) :
    (n * 16).toNat = 16 * n.toNat := by
  have hn : n.toNat ≤ mx.toNat := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 3. Program-derived addresses -/

/-- `pdaSeedBytes` over unmarked seeds. -/
def seedsKnown (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | k + 1, idx, acc =>
    let slen := readU64LE descs (dOff + idx * 16 + 8)
    if slen > 32 then none
    else
      match readKnown cfg m T (readU64LE descs (dOff + idx * 16)) slen with
      | none => none
      | some b => seedsKnown cfg m T descs dOff k (idx + 1) (acc ++ b)

theorem seedsKnown_sound {cfg : AgaveConfig} {T : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {da dt : ByteArray} {o n : Nat} (hd : ∀ j, j < 16 * n → da.get! (o + j) = dt.get! (o + j)) :
    ∀ (k idx : Nat) (acc b : ByteArray), idx + k = n → seedsKnown cfg t T dt o k idx acc = some b →
      pdaSeedBytes cfg a da o k idx acc = some b
  | 0, _, _, _, _, h => h
  | k + 1, idx, acc, b, hn, h => by
    obtain ⟨e1, e2⟩ := desc_congr hd (show idx < n by omega)
    simp only [seedsKnown] at h
    simp only [pdaSeedBytes, e1, e2]
    split at h
    · cases h
    rename_i hle
    simp only [hle, ↓reduceIte]
    split at h
    · cases h
    rename_i sb hs
    rw [readKnown_sound hrel hs]
    exact seedsKnown_sound hrel hd k (idx + 1) _ b (by omega) h

/-- The inputs of a derivation (`pdaRead`), when they are unmarked. -/
def pdaKnown (cfg : AgaveConfig) (t : VmState) (T : Marks) (mx : UInt64) : Option (ByteArray × ByteArray) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ ¬ t.getReg 2 > mx ∧ mx.toNat < 2 ^ 32 then
    match descsKnown cfg t.mem T (t.getReg 1) (t.getReg 2 * 16) with
    | none => none
    | some (descs, dOff) =>
      match seedsKnown cfg t.mem T descs dOff (t.getReg 2).toNat 0 ByteArray.empty with
      | none => none
      | some seeds => (readKnown cfg t.mem T (t.getReg 3) 32).map (seeds, ·)
  else none

theorem pdaKnown_sound {cfg : AgaveConfig} {T : Marks} {s t : VmState} (hrel : PrefixRel T s t)
    {mx : UInt64} {p : ByteArray × ByteArray} (h : pdaKnown cfg t T mx = some p) :
    pdaRead cfg s mx = some p := by
  unfold pdaKnown at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  obtain ⟨h1, h2, h3, hmx, hsm⟩ := hg
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 h1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 h2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 h3
  unfold pdaRead
  simp only [e1, e2, e3, hmx, ↓reduceIte]
  split at h
  · cases h
  rename_i descs dOff hd
  obtain ⟨da, hra, hag⟩ := descsKnown_sound hrel.mem hd
  rw [mul16_toNat (UInt64.not_lt.mp hmx) hsm] at hag
  rw [hra]
  dsimp only
  split at h
  · cases h
  rename_i seeds hs
  rw [seedsKnown_sound hrel.mem hag _ 0 _ _ (by omega) hs]
  rw [Option.map_eq_some_iff] at h
  obtain ⟨pid, hp, rfl⟩ := h
  rw [readKnown_sound hrel.mem hp]
  rfl

/-- `r0` and memory after a call that returned `v` (marked when `x`). -/
def returned (t : VmState) (m : GuestMem) (T : Marks) (v : UInt64) (x : Bool) : VmState × Marks :=
  (({ t with mem := m } : VmState).setReg 0 v, T.setReg 0 x)

/-- `sol_create_program_address`. -/
def modelCreatePda (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  match pdaKnown c.vm t T 16 with
  | some (seeds, pid) =>
    let h := c.crypto.sha256 (seeds ++ pid ++ pdaMarker)
    if c.crypto.onCurve h then some (returned t t.mem T 1 false)
    else if T.reg 4 = false then
      (putAt c.vm t.mem T (t.getReg 4) h).map fun p => returned t p.1 p.2 0 false
    else none
  | none =>
    if T.reg 4 = false then
      (havocAt c.vm t.mem T (t.getReg 4) 32).map fun T' => returned t t.mem T' 0 true
    else none

/-- `sol_try_find_program_address`. -/
def modelFindPda (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  match pdaKnown c.vm t T 15 with
  | some (seeds, pid) =>
    match pdaFind c.crypto seeds pid 0 255 with
    | none => some (returned t t.mem T 1 false)
    | some (k, h) =>
      if T.reg 4 = false ∧ T.reg 5 = false then
        match putAt c.vm t.mem T (t.getReg 4) h with
        | none => none
        | some (m1, T1) =>
          (putAt c.vm m1 T1 (t.getReg 5) (ByteArray.mk #[(255 - k).toUInt8])).map fun p =>
            returned t p.1 p.2 0 false
      else none
  | none =>
    if T.reg 4 = false ∧ T.reg 5 = false then
      match havocAt c.vm t.mem T (t.getReg 4) 32 with
      | none => none
      | some T1 => (havocAt c.vm t.mem T1 (t.getReg 5) 1).map fun T' => returned t t.mem T' 0 true
    else none

/-- Digests of the configured hash have 32 bytes. -/
def _root_.Trjitt.SvmSyscalls.Crypto.Sized (cr : Crypto) : Prop := ∀ m, (cr.sha256 m).size = 32

theorem crypto_default_sized : ({} : Crypto).Sized := sha256_size

theorem sysvarWrite_eq {c : SyscallCfg} {st1 st' : VmState} {dst : UInt64} {bytes : ByteArray}
    {r0 : UInt64} (h : sysvarWrite c st1 dst bytes r0 = .cont st') :
    ∃ mem', writeGuestSlice c.vm st1.mem dst bytes = some mem' ∧
      st' = ({ st1 with mem := mem' } : VmState).setReg 0 r0 := sysvarWrite_cont h

theorem writeGuestSlice_empty (cfg : AgaveConfig) (m : GuestMem) (v : UInt64) :
    writeGuestSlice cfg m v ByteArray.empty = some m := rfl

theorem pdaInputs_read {c : SyscallCfg} {s : VmState} {mx : UInt64} {p : ByteArray × ByteArray}
    (h : pdaInputs c s mx = some p) : pdaRead c.vm s mx = some p := by
  unfold pdaInputs at h
  split at h
  · cases h
  · exact h

theorem create_cont (c : SyscallCfg) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS s = .cont s') :
    ∃ cu seeds pid, pdaRead c.vm s 16 = some (seeds, pid) ∧
      ((c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = true ∧
          s' = ({ s with cu := cu } : VmState).setReg 0 1) ∨
       (c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = false ∧
          ∃ mem', writeGuestSlice c.vm s.mem (s.getReg 4)
              (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) = some mem' ∧
            s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0)) := by
  have hs : handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS s = .cont s' := hs
  unfold handlePdaSyscall at hs
  simp only [beq_self_eq_true, ↓reduceIte] at hs
  split at hs
  · cases hs
  rename_i seeds pid hp
  split at hs
  · cases hs
  rename_i st1 hc
  obtain ⟨cu, rfl⟩ := consumeCu_some hc
  refine ⟨cu, seeds, pid, pdaInputs_read hp, ?_⟩
  split at hs
  · rename_i hon
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_eq hs
    rw [writeGuestSlice_empty] at hw
    injection hw with hw; subst hw
    exact Or.inl ⟨hon, rfl⟩
  · rename_i hon
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_eq hs
    exact Or.inr ⟨by simpa using hon, mem', hw, rfl⟩

theorem find_cont (c : SyscallCfg) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = .cont s') :
    ∃ cu seeds pid, pdaRead c.vm s 15 = some (seeds, pid) ∧
      ((pdaFind c.crypto seeds pid 0 255 = none ∧ s' = ({ s with cu := cu } : VmState).setReg 0 1) ∨
       ∃ k h m1 m2, pdaFind c.crypto seeds pid 0 255 = some (k, h) ∧
          writeGuestSlice c.vm s.mem (s.getReg 4) h = some m1 ∧
          writeGuestSlice c.vm m1 (s.getReg 5) (ByteArray.mk #[(255 - k).toUInt8]) = some m2 ∧
          s' = ({ s with cu := cu, mem := m2 } : VmState).setReg 0 0) := by
  have hne : (SYS_SOL_TRY_FIND_PROGRAM_ADDRESS == SYS_SOL_CREATE_PROGRAM_ADDRESS) = false := by decide
  have hs : handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = .cont s' := hs
  unfold handlePdaSyscall at hs
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
  split at hs
  · cases hs
  rename_i seeds pid hp
  have hp' := pdaInputs_read hp
  split at hs
  · rename_i hf
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_eq hs
    rw [writeGuestSlice_empty] at hw
    injection hw with hw; subst hw
    exact ⟨cu, seeds, pid, hp', Or.inl ⟨hf, rfl⟩⟩
  · rename_i k h hf
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    split at hs
    · cases hs
    rename_i m1 hw1
    obtain ⟨m2, hw2, rfl⟩ := sysvarWrite_eq hs
    exact ⟨cu, seeds, pid, hp', Or.inr ⟨k, h, m1, m2, hf, hw1, hw2, rfl⟩⟩

/-- The digest a bump search returns is one. -/
theorem pdaFind_size {cr : Crypto} (hcr : cr.Sized) {seeds pid : ByteArray} :
    ∀ (n i k : Nat) (h : ByteArray), pdaFind cr seeds pid i n = some (k, h) → h.size = 32
  | 0, _, _, _, hf => by simp [pdaFind] at hf
  | n + 1, i, k, h, hf => by
    simp only [pdaFind] at hf
    split at hf
    · exact pdaFind_size hcr n (i + 1) k h hf
    · injection hf with hf; injection hf with _ h2; subst h2; exact hcr _

theorem modelCreatePda_sound (c : SyscallCfg) (hcr : c.crypto.Sized) (s t : VmState) (T : Marks)
    (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t) (hm : modelCreatePda c t T = some (t', T'))
    (s' : VmState) (hs : solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS s = .cont s') :
    PrefixRel T' s' t' := by
  obtain ⟨cu, seeds, pid, hp, hs⟩ := create_cont c s s' hs
  unfold modelCreatePda at hm
  split at hm
  · rename_i seeds' pid' hk
    rw [pdaKnown_sound hrel hk] at hp
    injection hp with hp; injection hp with h1 h2; subst h1; subst h2
    dsimp only at hm
    split at hm
    · rename_i hon
      injection hm with hm; injection hm with h1 h2; subst h1; subst h2
      rcases hs with ⟨_, rfl⟩ | ⟨hoff, _⟩
      · exact hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 1) hrel.mem rfl rfl rfl rfl
          1 1 rfl false (fun _ => rfl)
      · rw [hon] at hoff; cases hoff
    · rename_i hon
      split at hm
      rotate_left
      · cases hm
      rename_i h4
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨⟨mt, T1⟩, hput, he⟩ := hm
      injection he with h1 h2; subst h1; subst h2
      rcases hs with ⟨hon', _⟩ | ⟨_, mem', hw, rfl⟩
      · exact absurd hon' hon
      · rw [show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h4] at hw
        obtain ⟨hm1, hr1, hf1⟩ := putAt_sound hrel.mem hput hw
        exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0) hm1 hr1 hf1
          rfl rfl 0 0 rfl false (fun _ => rfl)
  · split at hm
    rotate_left
    · cases hm
    rename_i h4
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨T1, hhv, he⟩ := hm
    injection he with h1 h2; subst h1; subst h2
    obtain ⟨hskip, hr1, hf1, hwr⟩ := havocAt_sound hrel.mem hhv
    rcases hs with ⟨_, rfl⟩ | ⟨_, mem', hw, rfl⟩
    · exact hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 1) hskip hr1 hf1 rfl rfl
        1 0 rfl true (fun h => by cases h)
    · rw [show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h4] at hw
      exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0)
        (hwr _ _ (hcr _) hw) hr1 hf1 rfl rfl 0 0 rfl true (fun h => by cases h)

theorem modelFindPda_sound (c : SyscallCfg) (hcr : c.crypto.Sized) (s t : VmState) (T : Marks)
    (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t) (hm : modelFindPda c t T = some (t', T'))
    (s' : VmState) (hs : solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = .cont s') :
    PrefixRel T' s' t' := by
  obtain ⟨cu, seeds, pid, hp, hs⟩ := find_cont c s s' hs
  unfold modelFindPda at hm
  split at hm
  · rename_i seeds' pid' hk
    rw [pdaKnown_sound hrel hk] at hp
    injection hp with hp; injection hp with h1 h2; subst h1; subst h2
    split at hm
    · rename_i hf
      injection hm with hm; injection hm with h1 h2; subst h1; subst h2
      rcases hs with ⟨_, rfl⟩ | ⟨k, h, m1, m2, hf', _⟩
      · exact hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 1) hrel.mem rfl rfl rfl rfl
          1 1 rfl false (fun _ => rfl)
      · rw [hf] at hf'; cases hf'
    · rename_i k h hf
      split at hm
      rotate_left
      · cases hm
      rename_i h45
      split at hm
      · cases hm
      rename_i mt1 T1 hput1
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨⟨mt2, T2⟩, hput2, he⟩ := hm
      injection he with h1 h2; subst h1; subst h2
      rcases hs with ⟨hf', _⟩ | ⟨k', h', m1, m2, hf', hw1, hw2, rfl⟩
      · rw [hf] at hf'; cases hf'
      · rw [hf] at hf'
        injection hf' with hf'; injection hf' with h1 h2; subst h1; subst h2
        rw [show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h45.1] at hw1
        rw [show s.getReg 5 = t.getReg 5 from hrel.regs.vals 5 h45.2] at hw2
        obtain ⟨hm1, hr1, hf1⟩ := putAt_sound hrel.mem hput1 hw1
        obtain ⟨hm2, hr2, hf2⟩ := putAt_sound hm1 hput2 hw2
        exact hrel.ret (s' := ({ s with cu := cu, mem := m2 } : VmState).setReg 0 0) hm2
          (hr2.trans hr1) (hf2.trans hf1) rfl rfl 0 0 rfl false (fun _ => rfl)
  · split at hm
    rotate_left
    · cases hm
    rename_i h45
    split at hm
    · cases hm
    rename_i T1 hh1
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨T2, hh2, he⟩ := hm
    injection he with h1 h2; subst h1; subst h2
    obtain ⟨hskip1, hr1, hf1, hwr1⟩ := havocAt_sound hrel.mem hh1
    rcases hs with ⟨_, rfl⟩ | ⟨k', h', m1, m2, hf', hw1, hw2, rfl⟩
    · obtain ⟨hskip2, hr2, hf2, _⟩ := havocAt_sound hskip1 hh2
      exact hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 1) hskip2 (hr2.trans hr1)
        (hf2.trans hf1) rfl rfl 1 0 rfl true (fun h => by cases h)
    · rw [show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h45.1] at hw1
      rw [show s.getReg 5 = t.getReg 5 from hrel.regs.vals 5 h45.2] at hw2
      have hm1 := hwr1 _ _ (pdaFind_size hcr _ _ _ _ hf') hw1
      obtain ⟨_, hr2, hf2, hwr2⟩ := havocAt_sound hm1 hh2
      exact hrel.ret (s' := ({ s with cu := cu, mem := m2 } : VmState).setReg 0 0)
        (hwr2 _ _ rfl hw2) (hr2.trans hr1) (hf2.trans hf1) rfl rfl 0 0 rfl true (fun h => by cases h)

/-! ## 4. SHA-256 -/

section Sha

attribute [local irreducible] sha256UpdateSlice sha256Final sha256Init

/-- `sha256FeedSlices` over unmarked slices, without its charges. -/
def shaKnown (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → Sha256State → Option Sha256State
  | 0, _, sha => some sha
  | k + 1, idx, sha =>
    let slen := readU64LE descs (dOff + idx * 16 + 8)
    if slen == 0 then shaKnown cfg m T descs dOff k (idx + 1) sha
    else
      match descsKnown cfg m T (readU64LE descs (dOff + idx * 16)) slen with
      | none => none
      | some (b, o) => shaKnown cfg m T descs dOff k (idx + 1) (sha256UpdateSlice sha b o slen.toNat)

theorem shaKnown_sound {cfg : AgaveConfig} {T : Marks} {t : GuestMem}
    {da dt : ByteArray} {o n : Nat} (hd : ∀ j, j < 16 * n → da.get! (o + j) = dt.get! (o + j)) :
    ∀ (k idx : Nat) (sha sha' sha'' : Sha256State) (st st' : VmState), MemRel T st.mem t →
      idx + k = n → shaKnown cfg t T dt o k idx sha = some sha' →
      sha256FeedSlices cfg da o k idx st sha = .ok (st', sha'') → sha'' = sha'
  | 0, _, _, _, _, _, _, _, _, h, hs => by
    simp only [shaKnown] at h; simp only [sha256FeedSlices] at hs
    injection h with h; injection hs with hs; injection hs with _ hs
    exact hs.symm.trans h
  | k + 1, idx, sha, sha', sha'', st, st', hrel, hn, h, hs => by
    obtain ⟨e1, e2⟩ := desc_congr hd (show idx < n by omega)
    simp only [shaKnown] at h
    simp only [sha256FeedSlices, e1, e2] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at h
    · rename_i hz
      simp only [hz, ↓reduceIte] at hs
      exact shaKnown_sound hd k (idx + 1) _ _ _ { st with cu := cu } _ hrel (by omega) h hs
    · rename_i hz
      simp only [hz, Bool.false_eq_true, ↓reduceIte] at hs
      split at h
      · cases h
      rename_i b ob hk
      obtain ⟨ba, hra, hag⟩ := descsKnown_sound hrel hk
      rw [hra] at hs
      dsimp only at hs
      rw [update_congr hag] at hs
      exact shaKnown_sound hd k (idx + 1) _ _ _ { st with cu := cu } _ hrel (by omega) h hs

/-- Feeding slices changes compute units only. -/
theorem feed_frame {cfg : AgaveConfig} {da : ByteArray} {o : Nat} :
    ∀ (k idx : Nat) (sha sha' : Sha256State) (st st' : VmState),
      sha256FeedSlices cfg da o k idx st sha = .ok (st', sha') → ∃ cu, st' = { st with cu := cu }
  | 0, _, _, _, st, _, hs => by
    simp only [sha256FeedSlices] at hs
    injection hs with hs; injection hs with h1 _; subst h1; exact ⟨st.cu, rfl⟩
  | k + 1, idx, sha, sha', st, st', hs => by
    simp only [sha256FeedSlices] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · obtain ⟨cu', rfl⟩ := feed_frame k _ _ _ _ _ hs; exact ⟨cu', rfl⟩
    · split at hs
      · cases hs
      · obtain ⟨cu', rfl⟩ := feed_frame k _ _ _ _ _ hs; exact ⟨cu', rfl⟩

theorem sha_cont (c : SyscallCfg) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_SHA256 s = .cont s') :
    ∃ cu0 cu descs dOff sha mem', ¬ s.getReg 2 > MAX_SHA256_SLICES ∧
      resolveReadSlice c.vm s.mem (s.getReg 1) (s.getReg 2 * 16) = some (descs, dOff) ∧
      sha256FeedSlices c.vm descs dOff (s.getReg 2).toNat 0 { s with cu := cu0 } sha256Init =
        .ok ({ s with cu := cu }, sha) ∧
      writeGuestSlice c.vm s.mem (s.getReg 3) (sha256Final sha) = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  have a1 : (SYS_SOL_SHA256 == SYS_SOL_LOG_PUBKEY) = false := by decide
  have a2 : (SYS_SOL_SHA256 == SYS_SOL_LOG_DATA) = false := by decide
  have a3 : (SYS_SOL_SHA256 == SYS_SOL_GET_STACK_HEIGHT) = false := by decide
  have a4 : (SYS_SOL_SHA256 == SYS_SOL_SET_RETURN_DATA) = false := by decide
  have a5 : (SYS_SOL_SHA256 == SYS_SOL_GET_RETURN_DATA) = false := by decide
  have hs : handleMainnetSyscall c SYS_SOL_SHA256 s = .cont s' := hs
  unfold handleMainnetSyscall at hs
  simp only [a1, a2, a3, a4, a5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
  split at hs
  · cases hs
  rename_i hmx
  split at hs
  · cases hs
  rename_i st1 hc
  obtain ⟨cu0, rfl⟩ := consumeCu_some hc
  split at hs
  · cases hs
  split at hs
  · cases hs
  rename_i descs dOff hr
  split at hs
  · cases hs
  split at hs
  · cases hs
  rename_i stE shaE hf
  split at hs
  · cases hs
  rename_i mem' hw
  injection hs with hs
  obtain ⟨cu, rfl⟩ := feed_frame _ _ _ _ _ _ hf
  exact ⟨cu0, cu, descs, dOff, shaE, mem', hmx, hr, hf, hw, hs.symm⟩

/-- The digest `sol_sha256` computes, when every byte it reads is unmarked. -/
def shaDigestKnown (cfg : AgaveConfig) (t : VmState) (T : Marks) : Option ByteArray :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ ¬ t.getReg 2 > MAX_SHA256_SLICES then
    match descsKnown cfg t.mem T (t.getReg 1) (t.getReg 2 * 16) with
    | none => none
    | some (descs, dOff) =>
      (shaKnown cfg t.mem T descs dOff (t.getReg 2).toNat 0 sha256Init).map sha256Final
  else none

/-- `sol_sha256`. -/
def modelSha (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 3 = false then
    match shaDigestKnown c.vm t T with
    | some d => (putAt c.vm t.mem T (t.getReg 3) d).map fun p => returned t p.1 p.2 0 false
    | none => (havocAt c.vm t.mem T (t.getReg 3) 32).map fun T' => returned t t.mem T' 0 false
  else none

theorem modelSha_sound (c : SyscallCfg) (s t : VmState) (T : Marks)
    (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t) (hm : modelSha c t T = some (t', T'))
    (s' : VmState) (hs : solanaBuiltinSyscallHandler c SYS_SOL_SHA256 s = .cont s') :
    PrefixRel T' s' t' := by
  obtain ⟨cu0, cu, descs, dOff, sha, mem', hmx, hr, hf, hw, rfl⟩ := sha_cont c s s' hs
  unfold modelSha at hm
  split at hm
  rotate_left
  · cases hm
  rename_i h3
  rw [show s.getReg 3 = t.getReg 3 from hrel.regs.vals 3 h3] at hw
  split at hm
  · rename_i d hd
    have hdig : sha256Final sha = d := by
      unfold shaDigestKnown at hd
      split at hd
      rotate_left
      · cases hd
      rename_i hg
      obtain ⟨h1, h2, hmx'⟩ := hg
      split at hd
      · cases hd
      rename_i dt o hk
      rw [Option.map_eq_some_iff] at hd
      obtain ⟨sha', hsk, rfl⟩ := hd
      obtain ⟨da, hra, hag⟩ := descsKnown_sound hrel.mem hk
      rw [mul16_toNat (UInt64.not_lt.mp hmx') (by decide)] at hag
      rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1,
        show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 h2, hra] at hr
      injection hr with hr; injection hr with h1 h2; subst h1; subst h2
      rw [show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 ‹_›] at hf
      rw [shaKnown_sound hag _ 0 _ _ _ { s with cu := cu0 } _ hrel.mem (by omega) hsk hf]
    rw [hdig] at hw
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨⟨mt, T1⟩, hput, he⟩ := hm
    injection he with h1 h2; subst h1; subst h2
    obtain ⟨hm1, hr1, hf1⟩ := putAt_sound hrel.mem hput hw
    exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0) hm1 hr1 hf1
      rfl rfl 0 0 rfl false (fun _ => rfl)
  · rw [Option.map_eq_some_iff] at hm
    obtain ⟨T1, hhv, he⟩ := hm
    injection he with h1 h2; subst h1; subst h2
    obtain ⟨_, hr1, hf1, hwr⟩ := havocAt_sound hrel.mem hhv
    exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0)
      (hwr _ _ (sha256Final_size _) hw) hr1 hf1 rfl rfl 0 0 rfl false (fun _ => rfl)

end Sha

/-! ## 5. Sysvars -/

def SYSVAR_EPOCH_SCHEDULE_ID : ByteArray := ByteArray.mk #[
  0x06, 0xa7, 0xd5, 0x17, 0x18, 0xdc, 0x3f, 0xee, 0x02, 0xd3, 0xe4, 0x7f, 0x01, 0x00, 0xf8, 0xb0,
  0x54, 0xf7, 0x94, 0x2e, 0x60, 0x59, 0x1e, 0x3f, 0x50, 0x87, 0x19, 0xa8, 0x05, 0x00, 0x00, 0x00]

def SYSVAR_LAST_RESTART_SLOT_ID : ByteArray := ByteArray.mk #[
  0x06, 0xa7, 0xd5, 0x17, 0x19, 0x06, 0xdd, 0xe1, 0xcd, 0x3f, 0x94, 0x7d, 0xca, 0xb4, 0xc8, 0xf4,
  0xf4, 0xf5, 0x1b, 0xad, 0x0f, 0x98, 0x13, 0xb8, 0x00, 0xd2, 0x89, 0x47, 0x1f, 0xc0, 0x00, 0x00]

abbrev SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR : UInt32 := 0x23a29a61
abbrev SYS_SOL_GET_LAST_RESTART_SLOT : UInt32 := 0x188a0031

theorem slot_hashes_match_murmur3 :
    ElfReloc.murmur3_32_str "sol_get_epoch_schedule_sysvar" = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∧
    ElfReloc.murmur3_32_str "sol_get_last_restart_slot" = SYS_SOL_GET_LAST_RESTART_SLOT := by
  decide +kernel

/-- The `#[repr(C)]` image of the epoch schedule: the 33 bytes of its account data with the seven
    padding bytes after the `warmup` flag. -/
def epochScheduleImage (d : ByteArray) : Option ByteArray :=
  if d.size = 33 then some (d.extract 0 17 ++ zeroBytes 7 ++ d.extract 17 33) else none

/-- What each typed sysvar getter writes at `r1`, from the slot's table. -/
def sysvarImage (c : SyscallCfg) (h : UInt32) : Option ByteArray :=
  if h = SYS_SOL_GET_CLOCK_SYSVAR then
    (c.sysvars.find SYSVAR_CLOCK_ID).bind fun d => if d.size = 40 then some (d ++ zeroBytes (40 - 40)) else none
  else if h = SYS_SOL_GET_RENT_SYSVAR then
    (c.sysvars.find SYSVAR_RENT_ID).bind fun d => if d.size = 17 then some (d ++ zeroBytes (24 - 17)) else none
  else if h = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR then
    (c.sysvars.find SYSVAR_EPOCH_SCHEDULE_ID).bind epochScheduleImage
  else if h = SYS_SOL_GET_LAST_RESTART_SLOT then
    (c.sysvars.find SYSVAR_LAST_RESTART_SLOT_ID).bind fun d => if d.size = 8 then some d else none
  else none

/-- The two typed getters the builtin handler leaves out (Agave `SyscallGetEpochScheduleSysvar`,
    `SyscallGetLastRestartSlotSysvar`): 100 units plus the size of the image. -/
def typedGetter (c : SyscallCfg) (h : UInt32) (st : VmState) : StepOutcome :=
  match sysvarImage c h with
  | none => .halt .syscallAbort st
  | some bs =>
    match consumeCu st (100 + UInt64.ofNat bs.size) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      if !sysvarOutOk c (st.getReg 1) || !hostAligned c st1.mem (st.getReg 1) (UInt64.ofNat bs.size) 8 then
        .halt .syscallAbort st1
      else sysvarWrite c st1 (st.getReg 1) bs 0

/-- The reference handler the models are stated against: the builtin handler with the epoch schedule
    and last restart slot getters. -/
def slotHandler (c : SyscallCfg) : SyscallHandler := fun h st =>
  if h = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∨ h = SYS_SOL_GET_LAST_RESTART_SLOT then typedGetter c h st
  else solanaBuiltinSyscallHandler c h st

def isTypedGetter (h : UInt32) : Bool :=
  h == SYS_SOL_GET_CLOCK_SYSVAR || h == SYS_SOL_GET_RENT_SYSVAR ||
  h == SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR || h == SYS_SOL_GET_LAST_RESTART_SLOT

theorem typedSysvar_image {c : SyscallCfg} {id : ByteArray} {size n : Nat} {cost : UInt64}
    {s s' : VmState} (hs : typedSysvar c id size n cost s = .cont s') :
    ∃ cu d mem', c.sysvars.find id = some d ∧ d.size = size ∧
      writeGuestSlice c.vm s.mem (s.getReg 1) (d ++ zeroBytes (n - size)) = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  unfold typedSysvar at hs
  split at hs
  · cases hs
  rename_i st1 hc
  obtain ⟨cu, rfl⟩ := consumeCu_some hc
  split at hs
  · cases hs
  split at hs
  · cases hs
  rename_i d hf
  split at hs
  · cases hs
  rename_i hsz
  obtain ⟨mem', hw, rfl⟩ := sysvarWrite_cont hs
  exact ⟨cu, d, mem', hf, by simpa using hsz, hw, rfl⟩

/-- A typed getter that returns has written the image of the table's entry. -/
theorem typedGetter_cont (c : SyscallCfg) (h : UInt32) (hh : isTypedGetter h = true) (s s' : VmState)
    (hs : slotHandler c h s = .cont s') :
    ∃ cu bs mem', sysvarImage c h = some bs ∧ writeGuestSlice c.vm s.mem (s.getReg 1) bs = some mem' ∧
      s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
  have hgen : ∀ h, typedGetter c h s = .cont s' →
      ∃ cu bs mem', sysvarImage c h = some bs ∧ writeGuestSlice c.vm s.mem (s.getReg 1) bs = some mem' ∧
        s' = ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0 := by
    intro h hs
    unfold typedGetter at hs
    split at hs
    · cases hs
    rename_i bs hi
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_cont hs
    exact ⟨cu, bs, mem', hi, hw, rfl⟩
  simp only [isTypedGetter, Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((rfl | rfl) | rfl) | rfl
  · have hs : typedSysvar c SYSVAR_CLOCK_ID 40 40 140 s = .cont s' := hs
    obtain ⟨cu, d, mem', hf, hsz, hw, rfl⟩ := typedSysvar_image hs
    exact ⟨cu, _, mem', by simp only [sysvarImage, ↓reduceIte, hf, Option.bind, hsz], hw, rfl⟩
  · have hs : typedSysvar c SYSVAR_RENT_ID 17 24 124 s = .cont s' := hs
    obtain ⟨cu, d, mem', hf, hsz, hw, rfl⟩ := typedSysvar_image hs
    have hne : ¬ SYS_SOL_GET_RENT_SYSVAR = SYS_SOL_GET_CLOCK_SYSVAR := by decide
    exact ⟨cu, _, mem', by simp only [sysvarImage, hne, ↓reduceIte, hf, Option.bind, hsz], hw, rfl⟩
  · exact hgen _ hs
  · exact hgen _ hs

/-- The typed sysvar getters. -/
def modelTyped (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false then
    match sysvarImage c h with
    | none => none
    | some bs => (putAt c.vm t.mem T (t.getReg 1) bs).map fun p => returned t p.1 p.2 0 false
  else none

theorem modelTyped_sound (c : SyscallCfg) (h : UInt32) (hh : isTypedGetter h = true) (s t : VmState)
    (T : Marks) (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t)
    (hm : modelTyped c h t T = some (t', T')) (s' : VmState) (hs : slotHandler c h s = .cont s') :
    PrefixRel T' s' t' := by
  obtain ⟨cu, bs, mem', hi, hw, rfl⟩ := typedGetter_cont c h hh s s' hs
  unfold modelTyped at hm
  split at hm
  rotate_left
  · cases hm
  rename_i h1
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1] at hw
  rw [hi] at hm
  dsimp only at hm
  rw [Option.map_eq_some_iff] at hm
  obtain ⟨⟨mt, T1⟩, hput, he⟩ := hm
  injection he with h1 h2; subst h1; subst h2
  obtain ⟨hm1, hr1, hf1⟩ := putAt_sound hrel.mem hput hw
  exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0) hm1 hr1 hf1
    rfl rfl 0 0 rfl false (fun _ => rfl)

/-- `sol_get_sysvar` for an id the slot's table holds. -/
def modelGetSysvar (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ T.reg 4 = false then
    match readKnown c.vm t.mem T (t.getReg 1) 32 with
    | none => none
    | some id =>
      match c.sysvars.find id with
      | none => none
      | some d =>
        if d.size < (t.getReg 3 + t.getReg 4).toNat then some (returned t t.mem T 1 false)
        else
          (putAt c.vm t.mem T (t.getReg 2)
            (d.extract (t.getReg 3).toNat (t.getReg 3 + t.getReg 4).toNat)).map fun p =>
              returned t p.1 p.2 0 false
  else none

theorem modelGetSysvar_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s t) (hm : modelGetSysvar c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR s = .cont s') : PrefixRel T' s' t' := by
  have hs : getSysvar c s = .cont s' := hs
  unfold modelGetSysvar at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold getSysvar at hs
  dsimp only at hs
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1,
    show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 h2,
    show s.getReg 3 = t.getReg 3 from hrel.regs.vals 3 h3,
    show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h4] at hs
  split at hs
  · cases hs
  rename_i st1 hc
  obtain ⟨cu, rfl⟩ := consumeCu_some hc
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hm
  · cases hm
  rename_i id hid
  dsimp only at hs
  rw [readKnown_sound hrel.mem hid] at hs
  dsimp only at hs
  split at hs
  · cases hs
  split at hm
  · cases hm
  rename_i d hf
  rw [hf] at hs
  dsimp only at hs
  split at hm
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at hs
    injection hm with hm; injection hm with h1 h2; subst h1; subst h2
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_cont hs
    rw [writeGuestSlice_empty] at hw
    injection hw with hw; subst hw
    exact hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 1) hrel.mem rfl rfl rfl rfl
      1 1 rfl false (fun _ => rfl)
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at hs
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨⟨mt, T1⟩, hput, he⟩ := hm
    injection he with h1 h2; subst h1; subst h2
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_cont hs
    obtain ⟨hm1, hr1, hf1⟩ := putAt_sound hrel.mem hput hw
    exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0) hm1 hr1 hf1
      rfl rfl 0 0 rfl false (fun _ => rfl)

/-! ## 6. Logging, stack height and return data -/

/-- The calls that change nothing but `r0`. -/
def onlyR0 (h : UInt32) : Bool :=
  h == SYS_SOL_LOG_PUBKEY || h == SYS_SOL_LOG_DATA || h == SYS_SOL_SET_RETURN_DATA ||
  h == SYS_SOL_GET_STACK_HEIGHT

theorem onlyR0_cont (c : SyscallCfg) (h : UInt32) (hh : onlyR0 h = true) (s s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') :
    ∃ cu rd rp v, s' = ({ s with cu := cu, returnData := rd, returnProgramId := rp } : VmState).setReg 0 v ∧
      (h ≠ SYS_SOL_GET_STACK_HEIGHT → v = 0) := by
  simp only [onlyR0, Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((rfl | rfl) | rfl) | rfl
  · have hs : handleMainnetSyscall c SYS_SOL_LOG_PUBKEY s = .cont s' := hs
    unfold handleMainnetSyscall at hs
    simp only [beq_self_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    injection hs with hs
    exact ⟨cu, s.returnData, s.returnProgramId, 0, hs.symm, fun _ => rfl⟩
  · have a1 : (SYS_SOL_LOG_DATA == SYS_SOL_LOG_PUBKEY) = false := by decide
    have hs : handleMainnetSyscall c SYS_SOL_LOG_DATA s = .cont s' := hs
    unfold handleMainnetSyscall at hs
    simp only [a1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    rename_i st2 hc2
    obtain ⟨cu2, rfl⟩ := consumeCu_some hc2
    split at hs
    · cases hs
    injection hs with hs
    exact ⟨cu2, s.returnData, s.returnProgramId, 0, hs.symm, fun _ => rfl⟩
  · have a1 : (SYS_SOL_SET_RETURN_DATA == SYS_SOL_LOG_PUBKEY) = false := by decide
    have a2 : (SYS_SOL_SET_RETURN_DATA == SYS_SOL_LOG_DATA) = false := by decide
    have a3 : (SYS_SOL_SET_RETURN_DATA == SYS_SOL_GET_STACK_HEIGHT) = false := by decide
    have hs : handleMainnetSyscall c SYS_SOL_SET_RETURN_DATA s = .cont s' := hs
    unfold handleMainnetSyscall at hs
    simp only [a1, a2, a3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    split at hs
    · cases hs
    split at hs
    · cases hs
    injection hs with hs
    exact ⟨cu, _, _, 0, hs.symm, fun _ => rfl⟩
  · have a1 : (SYS_SOL_GET_STACK_HEIGHT == SYS_SOL_LOG_PUBKEY) = false := by decide
    have a2 : (SYS_SOL_GET_STACK_HEIGHT == SYS_SOL_LOG_DATA) = false := by decide
    have hs : handleMainnetSyscall c SYS_SOL_GET_STACK_HEIGHT s = .cont s' := hs
    unfold handleMainnetSyscall at hs
    simp only [a1, a2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · cases hs
    rename_i st1 hc
    obtain ⟨cu, rfl⟩ := consumeCu_some hc
    injection hs with hs
    exact ⟨cu, s.returnData, s.returnProgramId, _, hs.symm, fun hne => absurd rfl hne⟩

/-- A slice of at most `n` bytes lands where the slice of `n` bytes and the slice of one byte do. -/
theorem offsetOf_mono {r : MemRegion} {v : UInt64} {a b : UInt64} (hab : a.toNat ≤ b.toNat) :
    (∀ o, r.offsetOf v b = some o → r.offsetOf v a = some o) ∧
    (r.offsetOf v a = none → r.offsetOf v b = none) := by
  unfold MemRegion.offsetOf
  dsimp only
  constructor
  · intro o h
    split at h
    · split at h
      · rename_i h1 h2
        rw [ite_of_pos h1, ite_of_pos (by omega)]; exact h
      · cases h
    · cases h
  · intro h
    split at h
    · split at h
      · cases h
      · rename_i h1 h2
        rw [ite_of_pos h1, ite_of_not (by omega)]
    · rename_i h1
      rw [ite_of_not h1]

theorem sliceOffset_mono {cfg : AgaveConfig} {r : MemRegion} {v : UInt64} {a b : UInt64}
    (hab : a.toNat ≤ b.toNat) :
    (∀ o, r.sliceOffset cfg v b = some o → r.sliceOffset cfg v a = some o) ∧
    (r.sliceOffset cfg v a = none → r.sliceOffset cfg v b = none) := by
  unfold MemRegion.sliceOffset
  dsimp only
  split
  rotate_left
  · exact offsetOf_mono hab
  split
  rotate_left
  · exact ⟨fun _ h => h, fun h => h⟩
  split
  · exact ⟨fun _ h => h, fun h => h⟩
  constructor
  · intro o h
    split at h
    · rw [ite_of_pos (by omega)]; exact h
    · cases h
  · intro h
    split at h
    · cases h
    · rw [ite_of_not (by omega)]

theorem findExtRegionIdxGo_ge {exts : Array MemRegion} {v len : UInt64} :
    ∀ {start j o}, findExtRegionIdxGo exts v len start = some (j, o) → start ≤ j := by
  intro start
  fun_induction findExtRegionIdxGo exts v len start with
  | case1 i _ _ _ => intro j o h; injection h with h; injection h with h _; omega
  | case2 i _ _ ih => intro j o h; have := ih h; omega
  | case3 _ _ => intro _ _ h; cases h

theorem findExtRegionIdxGo_mid {exts : Array MemRegion} {v a k b : UInt64}
    (h1 : a.toNat ≤ k.toNat) (h2 : k.toNat ≤ b.toNat) :
    ∀ {start : Nat} {p : Nat × Nat},
      findExtRegionIdxGo exts v a start = some p →
      findExtRegionIdxGo exts v b start = some p →
      findExtRegionIdxGo exts v k start = some p := by
  intro start
  fun_induction findExtRegionIdxGo exts v b start with
  | case1 i hi ob hmatch =>
    intro p ha hb
    injection hb with hb; subst hb
    conv => lhs; unfold findExtRegionIdxGo
    simp only [hi, ↓reduceDIte, (offsetOf_mono h2).1 ob hmatch]
  | case2 i hi hnone ih =>
    intro ⟨j, o⟩ ha hb
    have hge : i + 1 ≤ j := findExtRegionIdxGo_ge hb
    unfold findExtRegionIdxGo at ha
    simp only [hi, ↓reduceDIte] at ha
    cases hoa : (exts[i]).offsetOf v a with
    | some oa =>
      rw [hoa] at ha; injection ha with ha; injection ha with hij _; omega
    | none =>
      rw [hoa] at ha
      conv => lhs; unfold findExtRegionIdxGo
      simp only [hi, ↓reduceDIte, (offsetOf_mono h1).2 hoa]
      exact ih ha hb
  | case3 _ _ => intro _ _ hb; cases hb

theorem locateWrite_mid {cfg : AgaveConfig} {m : GuestMem} {v : UInt64} {a k b : UInt64}
    (h1 : a.toNat ≤ k.toNat) (h2 : k.toNat ≤ b.toNat)
    {p : SliceDst × Nat} (ha : locateWrite cfg m v a = some p) (hb : locateWrite cfg m v b = some p) :
    locateWrite cfg m v k = some p := by
  unfold locateWrite at ha hb ⊢
  cases sb : m.stack.sliceOffset cfg v b with
  | some o =>
    rw [sb] at hb; rw [(sliceOffset_mono h2).1 o sb]; exact hb
  | none =>
    rw [sb] at hb
    cases sa : m.stack.sliceOffset cfg v a with
    | some o =>
      rw [sa] at ha
      injection ha with ha; subst ha
      exfalso; revert hb
      cases m.input.offsetOf v b <;> cases m.heap.offsetOf v b <;>
        cases m.rodata.offsetOf v b <;> cases findExtRegionIdx m.extRegions v b <;> simp
    | none =>
      rw [sa] at ha
      rw [(sliceOffset_mono h1).2 sa]
      dsimp only at ha hb ⊢
      cases ib : m.input.offsetOf v b with
      | some o => rw [ib] at hb; rw [(offsetOf_mono h2).1 o ib]; exact hb
      | none =>
        rw [ib] at hb
        cases ia : m.input.offsetOf v a with
        | some o =>
          rw [ia] at ha
          injection ha with ha; subst ha
          exfalso; revert hb
          cases m.heap.offsetOf v b <;> cases m.rodata.offsetOf v b <;>
            cases findExtRegionIdx m.extRegions v b <;> simp
        | none =>
          rw [ia] at ha
          rw [(offsetOf_mono h1).2 ia]
          dsimp only at ha hb ⊢
          cases hb' : m.heap.offsetOf v b with
          | some o => rw [hb'] at hb; rw [(offsetOf_mono h2).1 o hb']; exact hb
          | none =>
            rw [hb'] at hb
            cases ha' : m.heap.offsetOf v a with
            | some o =>
              rw [ha'] at ha
              injection ha with ha; subst ha
              exfalso; revert hb
              cases m.rodata.offsetOf v b <;> cases findExtRegionIdx m.extRegions v b <;> simp
            | none =>
              rw [ha'] at ha
              rw [(offsetOf_mono h1).2 ha']
              dsimp only at ha hb ⊢
              cases rb : m.rodata.offsetOf v b with
              | some o => rw [rb] at hb; cases hb
              | none =>
                rw [rb] at hb
                cases ra : m.rodata.offsetOf v a with
                | some o => rw [ra] at ha; cases ha
                | none =>
                  rw [ra] at ha
                  rw [(offsetOf_mono h1).2 ra]
                  dsimp only at ha hb ⊢
                  rw [Option.map_eq_some_iff] at ha hb
                  obtain ⟨⟨ja, oa⟩, hfa, hea⟩ := ha
                  obtain ⟨⟨jb, ob⟩, hfb, heb⟩ := hb
                  unfold findExtRegionIdx at hfa hfb ⊢
                  subst hea
                  injection heb with heb1 heb2; injection heb1 with heb1; subst heb1; subst heb2
                  rw [findExtRegionIdxGo_mid h1 h2 hfa hfb]; rfl

/-- At most `n` bytes at `vaddr` may be overwritten. The slice of one byte must land where the slice
    of `n` bytes does, so that every length in between does too. -/
def havocUpTo (cfg : AgaveConfig) (m : GuestMem) (T : Marks) (vaddr : UInt64) (n : UInt64) : Option Marks :=
  match writeSpot cfg m vaddr n.toNat with
  | none => none
  | some (d, od) =>
    if locateWrite cfg m vaddr 1 = some (d, od) then some (T.put d od n.toNat true) else none

theorem blit_outside (dst : ByteArray) (dOff : Nat) (src : ByteArray) (sOff len i : Nat)
    (h : ¬ (dOff ≤ i ∧ i < dOff + len)) :
    (blitBytesSlice dst dOff src sOff len).get! i = dst.get! i := by
  by_cases hc : sOff + len ≤ src.size ∧ dOff + len ≤ dst.size
  · by_cases hi : i < dst.size
    · rw [blit_get! dst dOff src sOff len i hc.1 hc.2 hi, ite_of_not h]
    · rw [get!_oob _ _ (by rw [blitBytesSlice_size]; exact hi), get!_oob _ _ hi]
  · unfold blitBytesSlice
    rw [ite_of_not (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc)]

theorem havocUpTo_sound {cfg : AgaveConfig} {T T' : Marks} {a t : GuestMem} (hrel : MemRel T a t)
    {vaddr n : UInt64} (h : havocUpTo cfg t T vaddr n = some T') :
    MemRel T' a t ∧ T'.regs = T.regs ∧ T'.fm = T.fm ∧
    ∀ (src : ByteArray) (so : Nat) (k : UInt64) (a' : GuestMem), (k == 0) = false → k.toNat ≤ n.toNat →
      blitGuestSliceFrom cfg a vaddr src so k = some a' → MemRel T' a' t := by
  unfold havocUpTo at h
  split at h
  · cases h
  rename_i d od hs
  split at h
  rotate_left
  · cases h
  rename_i hone
  injection h with h; subst h
  have hs' := hs
  unfold writeSpot at hs'
  split at hs'
  · cases hs'
  split at hs'
  · cases hs'
  rename_i d' od' hl
  split at hs'
  rotate_left
  · cases hs'
  injection hs' with hs'; injection hs' with e1 e2; subst e1; subst e2
  rw [UInt64.ofNat_toNat] at hl
  obtain ⟨hd, hb, _⟩ := writeSpot_spec hrel hs
  have hself : a = a.setSlice d' (d'.region a).data := (setSlice_self (hd.of_memRel hrel)).symm
  refine ⟨?_, T.put_regs _ _ _ _, T.put_fm _ _ _ _, fun src so k a' hk hkn hw => ?_⟩
  · have := hrel.havoc d' hd od' n.toNat _ rfl (fun _ _ _ => rfl)
    rwa [← hself] at this
  · have hk0 : k.toNat ≠ 0 := fun h0 => by
      have : k = 0 := UInt64.toNat_inj.mp h0
      subst this; exact absurd hk (by decide)
    have hlk := locateWrite_mid (show (1 : UInt64).toNat ≤ k.toNat by
      show 1 ≤ k.toNat; omega) hkn hone hl
    unfold blitGuestSliceFrom at hw
    simp only [hk, Bool.false_eq_true, ↓reduceIte, hrel.locateWrite_eq, hlk] at hw
    split at hw
    rotate_left
    · cases hw
    injection hw with hw; subst hw
    exact hrel.havoc d' hd od' n.toNat _ (blitBytesSlice_size _ _ _ _ _)
      (fun i _ hr => blit_outside _ _ _ _ _ _ (fun hh => hr ⟨hh.1, by omega⟩))

/-- `sol_get_return_data`: what another program left there is not known. -/
def modelGetReturn (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false then
    if t.getReg 2 == 0 then some (returned t t.mem T 0 true)
    else
      match havocUpTo c.vm t.mem T (t.getReg 1) (t.getReg 2) with
      | none => none
      | some T1 => (havocAt c.vm t.mem T1 (t.getReg 3) 32).map fun T' => returned t t.mem T' 0 true
  else none

theorem modelGetReturn_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s t) (hm : modelGetReturn c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_GET_RETURN_DATA s = .cont s') : PrefixRel T' s' t' := by
  have a1 : (SYS_SOL_GET_RETURN_DATA == SYS_SOL_LOG_PUBKEY) = false := by decide
  have a2 : (SYS_SOL_GET_RETURN_DATA == SYS_SOL_LOG_DATA) = false := by decide
  have a3 : (SYS_SOL_GET_RETURN_DATA == SYS_SOL_GET_STACK_HEIGHT) = false := by decide
  have a4 : (SYS_SOL_GET_RETURN_DATA == SYS_SOL_SET_RETURN_DATA) = false := by decide
  have hs : handleMainnetSyscall c SYS_SOL_GET_RETURN_DATA s = .cont s' := hs
  unfold modelGetReturn at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨h1, h2, h3⟩ := hg
  unfold handleMainnetSyscall at hs
  simp only [a1, a2, a3, a4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hs
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1,
    show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 h2,
    show s.getReg 3 = t.getReg 3 from hrel.regs.vals 3 h3] at hs
  split at hs
  · cases hs
  rename_i st1 hc
  obtain ⟨cu, rfl⟩ := consumeCu_some hc
  dsimp only at hs
  generalize hk : (if s.returnData.size.toUInt64 < t.getReg 2 then s.returnData.size.toUInt64
    else t.getReg 2) = k at hs
  have hkn : k.toNat ≤ (t.getReg 2).toNat := by
    subst hk
    split
    · rename_i hlt; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
    · exact Nat.le_refl _
  have hsame : ∀ (T1 : Marks) (cu : Int64) (v : UInt64), MemRel T1 s.mem t.mem → T1.regs = T.regs →
      T1.fm = T.fm → PrefixRel (T1.setReg 0 true) (({ s with cu := cu } : VmState).setReg 0 v)
        (({ t with mem := t.mem } : VmState).setReg 0 0) := fun T1 cu v hm1 hr hf =>
    hrel.ret (s' := ({ s with cu := cu } : VmState).setReg 0 v) hm1 hr hf rfl rfl v 0 rfl true
      (fun h => by cases h)
  split at hm
  · rename_i hz
    injection hm with hm; injection hm with e1 e2; subst e1; subst e2
    have hk0 : (k == 0) = true := by
      have h0 : (t.getReg 2).toNat = 0 := by rw [beq_iff_eq.mp hz]; rfl
      rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by show k.toNat = 0; omega)
    simp only [hk0, ↓reduceIte] at hs
    injection hs with hs; subst hs
    exact hsame T cu _ hrel.mem rfl rfl
  split at hm
  · cases hm
  rename_i T1 hh1
  rw [Option.map_eq_some_iff] at hm
  obtain ⟨T2, hh2, he⟩ := hm
  injection he with e1 e2; subst e1; subst e2
  obtain ⟨hskip1, hr1, hf1, hwr1⟩ := havocUpTo_sound hrel.mem hh1
  split at hs
  · injection hs with hs; subst hs
    obtain ⟨hskip2, hr2, hf2, _⟩ := havocAt_sound hskip1 hh2
    exact hsame _ cu _ hskip2 (hr2.trans hr1) (hf2.trans hf1)
  rename_i hk0
  split at hs
  · cases hs
  rename_i st2 hc2
  obtain ⟨cu2, rfl⟩ := consumeCu_some hc2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i mem1 hb1
  split at hs
  · cases hs
  rename_i mem2 hw2
  injection hs with hs; subst hs
  have hm1 := hwr1 _ 0 k _ (by simpa using hk0) hkn hb1
  obtain ⟨_, hr2, hf2, hwr2⟩ := havocAt_sound hm1 hh2
  have hpid : (if s.returnProgramId.size == 32 then s.returnProgramId else zeroPubkey32).size = 32 := by
    split
    · rename_i h; exact beq_iff_eq.mp h
    · rfl
  exact hrel.ret (s' := ({ s with cu := cu2, mem := mem2 } : VmState).setReg 0 _)
    (hwr2 _ _ hpid hw2) (hr2.trans hr1) (hf2.trans hf1) rfl rfl _ 0 rfl true (fun h => by cases h)

/-! ## 7. Memory calls with unknown pointers -/

/-- `sol_memcpy_` and `sol_memmove_` from an unknown source: the destination becomes unknown. -/
def modelCopyAny (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 3 = false ∧ (t.getReg 3 == 0) = false then
    (havocUpTo c.vm t.mem T (t.getReg 1) (t.getReg 3)).map fun T' => returned t t.mem T' 0 false
  else none

theorem modelCopyAny_sound (c : SyscallCfg) (h : UInt32) (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE)
    (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t)
    (hm : modelCopyAny c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') : PrefixRel T' s' t' := by
  obtain ⟨cu, srcBuf, srcOff, mem', _, hb, rfl⟩ := builtin_copy_cont c h hh s s' hs
  unfold modelCopyAny at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨h1, h3, hz⟩ := hg
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1,
    show s.getReg 3 = t.getReg 3 from hrel.regs.vals 3 h3] at hb
  rw [Option.map_eq_some_iff] at hm
  obtain ⟨T1, hhv, he⟩ := hm
  injection he with e1 e2; subst e1; subst e2
  obtain ⟨_, hr1, hf1, hwr⟩ := havocUpTo_sound hrel.mem hhv
  exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0)
    (hwr _ _ _ _ hz (Nat.le_refl _) hb) hr1 hf1 rfl rfl 0 0 rfl false (fun _ => rfl)

/-- `sol_memcmp_` of unknown ranges: the result is unknown. -/
def modelCmpAny (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 4 = false then
    (havocAt c.vm t.mem T (t.getReg 4) 4).map fun T' => returned t t.mem T' 0 false
  else none

theorem modelCmpAny_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s t) (hm : modelCmpAny c t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s = .cont s') : PrefixRel T' s' t' := by
  obtain ⟨cu, b1, off1, b2, off2, mem', _, _, hw, rfl⟩ := builtin_cmp_cont c s s' hs
  unfold modelCmpAny at hm
  split at hm
  rotate_left
  · cases hm
  rename_i h4
  rw [show s.getReg 4 = t.getReg 4 from hrel.regs.vals 4 h4] at hw
  rw [Option.map_eq_some_iff] at hm
  obtain ⟨T1, hhv, he⟩ := hm
  injection he with e1 e2; subst e1; subst e2
  obtain ⟨_, hr1, hf1, hwr⟩ := havocAt_sound hrel.mem hhv
  exact hrel.ret (s' := ({ s with cu := cu, mem := mem' } : VmState).setReg 0 0) (hwr _ _ rfl hw) hr1 hf1
    rfl rfl 0 0 rfl false (fun _ => rfl)

/-- The memory and logging calls: `memModel`, or the weaker effect when a pointer is unknown. -/
def memAny (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  match memModel c h t T with
  | some r => some r
  | none =>
    if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then modelCopyAny c t T
    else if h = SYS_SOL_MEMCMP then modelCmpAny c t T
    else none

theorem memAny_sound (c : SyscallCfg) (h : UInt32) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s t) (hm : memAny c h t T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h s = .cont s') : PrefixRel T' s' t' := by
  unfold memAny at hm
  split at hm
  · rename_i r hr
    injection hm with hm; subst hm
    exact (memModel_sound c).step h s t T _ _ hrel hr s' hs
  split at hm
  · rename_i hh; exact modelCopyAny_sound c h hh s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh; subst hh; exact modelCmpAny_sound c s t T t' T' hrel hm s' hs
  · cases hm

/-! ## 8. The builtin model -/

/-- Model of every system call of `slotHandler c` the evaluator can step through. -/
def builtinStep (c : SyscallCfg) (h : UInt32) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if isTypedGetter h then modelTyped c h t T
  else if h = SYS_SOL_GET_SYSVAR then modelGetSysvar c t T
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then modelCreatePda c t T
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then modelFindPda c t T
  else if h = SYS_SOL_SHA256 then modelSha c t T
  else if h = SYS_SOL_GET_RETURN_DATA then modelGetReturn c t T
  else if onlyR0 h then some (returned t t.mem T 0 (h == SYS_SOL_GET_STACK_HEIGHT))
  else memAny c h t T

def builtinModel (c : SyscallCfg) : SysModel := { step := builtinStep c, stops := stopsRun }

theorem slotHandler_stops (c : SyscallCfg) (h : UInt32) (s s' : VmState) (hh : stopsRun h = true) :
    slotHandler c h s ≠ .cont s' := by
  have hne : ¬ (h = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∨ h = SYS_SOL_GET_LAST_RESTART_SLOT) := by
    simp only [stopsRun, Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with rfl | rfl <;> decide
  unfold slotHandler
  rw [ite_of_not hne]
  exact builtin_stops c h s s' hh

/-- **The builtin model is sound for the reference handler.** -/
theorem builtinModel_sound (c : SyscallCfg) (hcr : c.crypto.Sized) :
    (builtinModel c).Sound (slotHandler c) := by
  refine ⟨?_, fun h s s' hh => slotHandler_stops c h s s' hh⟩
  intro h s t T t' T' hrel hm s' hs
  simp only [builtinModel] at hm
  unfold builtinStep at hm
  split at hm
  · rename_i hh
    exact modelTyped_sound c h hh s t T t' T' hrel hm s' hs
  rename_i hnt
  have hs : solanaBuiltinSyscallHandler c h s = .cont s' := by
    unfold slotHandler at hs
    rw [ite_of_not] at hs
    · exact hs
    · intro hh
      apply hnt
      simp only [isTypedGetter, Bool.or_eq_true, beq_iff_eq]
      rcases hh with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  split at hm
  · rename_i hh; subst hh; exact modelGetSysvar_sound c s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh; subst hh; exact modelCreatePda_sound c hcr s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh; subst hh; exact modelFindPda_sound c hcr s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh; subst hh; exact modelSha_sound c s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh; subst hh; exact modelGetReturn_sound c s t T t' T' hrel hm s' hs
  split at hm
  · rename_i hh
    injection hm with hm; injection hm with e1 e2; subst e1; subst e2
    obtain ⟨cu, rd, rp, v, rfl, hv⟩ := onlyR0_cont c h hh s s' hs
    exact hrel.ret (s' := ({ s with cu := cu, returnData := rd, returnProgramId := rp } : VmState).setReg 0 v)
      hrel.mem rfl rfl rfl rfl v 0 rfl _ (fun h0 => hv (beq_eq_false_iff_ne.mp h0))
  · exact memAny_sound c h s t T t' T' hrel hm s' hs

/-! ## 9. Cross-program invocation -/

/-- The cross-program invocation syscalls (`sol_invoke_signed_rust`, `sol_invoke_signed_c`). -/
def isCpiHash (h : UInt32) : Bool := h == 0xd7449092 || h == 0xa22b9c85

/-- Addresses of the data lengths in the caller's account records: `k` records at `base`, words read by
    `rd`. A Rust `AccountInfo` (48 bytes) holds at 16 a pointer to the `Rc` whose slice length lies 32
    bytes in; a C `SolAccountInfo` (56 bytes) holds the length at 16. When an invocation resizes an
    account the runtime stores the new length there (Agave `update_caller_account`). -/
def lenAddrs (rd : UInt64 → Option UInt64) (rust : Bool) (base : UInt64) : Nat → Option (List UInt64)
  | 0 => some []
  | k + 1 =>
    match lenAddrs rd rust base k with
    | none => none
    | some as =>
      if rust then (rd (base + 48 * k.toUInt64 + 16)).map fun p => (p + 32) :: as
      else some ((base + 56 * k.toUInt64 + 16) :: as)

theorem lenAddrs_mono {rd rd' : UInt64 → Option UInt64} (h : ∀ v x, rd v = some x → rd' v = some x)
    (rust : Bool) (base : UInt64) : ∀ (k : Nat) (as : List UInt64),
    lenAddrs rd rust base k = some as → lenAddrs rd' rust base k = some as
  | 0, _, ha => ha
  | k + 1, as, ha => by
    unfold lenAddrs at ha ⊢
    split at ha
    · cases ha
    rename_i as' hk
    rw [lenAddrs_mono h rust base k as' hk]
    dsimp only
    split at ha
    · rename_i hr
      rw [ite_of_pos hr]
      rw [Option.map_eq_some_iff] at ha ⊢
      obtain ⟨p, hp, he⟩ := ha
      exact ⟨p, h _ _ hp, he⟩
    · rename_i hr
      rw [ite_of_not hr]; exact ha

/-- The length words of an invocation's account records (`r2`, count `r3`). -/
def cpiLens (cfg : AgaveConfig) (h : UInt32) (s : VmState) : Option (List UInt64) :=
  lenAddrs (fun v => (readGuestSlice cfg s.mem v 8).map (readU64LE · 0)) (h == 0xd7449092) (s.getReg 2)
    (s.getReg 3).toNat

/-- `m'` is `m` after some of the 8-byte words at the addresses were overwritten. -/
def WordsWritten (cfg : AgaveConfig) : List UInt64 → GuestMem → GuestMem → Prop
  | [], m, m' => m' = m
  | a :: as, m, m' => ∃ m1, (m1 = m ∨ ∃ bs : ByteArray, bs.size = 8 ∧ writeGuestSlice cfg m a bs = some m1) ∧
      WordsWritten cfg as m1 m'

/-- What a program that invokes another sees when the call returns: `r0 = 0`, its registers, call
    stack and `.rodata` as they were; input bytes changed at most where `W` is set (lamports, owner,
    data length, data and growth area of the accounts the runtime copies back); and in all of its
    memory nothing else but the data lengths in the account records it passed. -/
structure CpiFrame (cfg : AgaveConfig) (W : ByteArray) (h : UInt32) (s s' : VmState) : Prop where
  pc     : s'.pc = s.pc
  frames : s'.frames = s.frames
  regs   : s'.regs = s.regs.set! 0 0
  mem    : ∃ (d : ByteArray) (as : List UInt64), d.size = s.mem.input.data.size ∧
    (∀ i, W.get! i = 0 → d.get! i = s.mem.input.data.get! i) ∧ cpiLens cfg h s = some as ∧
    WordsWritten cfg as { s.mem with input := { s.mem.input with data := d } } s'.mem

/-- Marks of the input after an invocation that may write where `W` is set. -/
def cpiMarks (t : VmState) (T : Marks) (W : ByteArray) : Marks :=
  { T with input := joinMarks t.mem.input.data t.mem.input.data T.input W }

/-- The words at the addresses become unknown. -/
def havocWords (cfg : AgaveConfig) (m : GuestMem) : List UInt64 → Marks → Option Marks
  | [], T => some T
  | a :: as, T => (havocAt cfg m T a 8).bind (havocWords cfg m as)

theorem havocWords_sound {cfg : AgaveConfig} {t : GuestMem} : ∀ (as : List UInt64) (T T' : Marks)
    (a a' : GuestMem), MemRel T a t → havocWords cfg t as T = some T' → WordsWritten cfg as a a' →
    MemRel T' a' t ∧ T'.regs = T.regs ∧ T'.fm = T.fm
  | [], T, T', a, a', hrel, h, hw => by
    injection h with h; subst h
    have hw : a' = a := hw
    subst hw; exact ⟨hrel, rfl, rfl⟩
  | v :: as, T, T', a, a', hrel, h, hw => by
    unfold havocWords at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨T1, h1, h2⟩ := h
    obtain ⟨m1, hm1, hw⟩ := hw
    obtain ⟨hskip, hr, hf, hwr⟩ := havocAt_sound hrel h1
    have hrel1 : MemRel T1 m1 t := by
      rcases hm1 with rfl | ⟨bs, hsz, hb⟩
      · exact hskip
      · exact hwr bs m1 hsz hb
    obtain ⟨g1, g2, g3⟩ := havocWords_sound as T1 T' m1 a' hrel1 h2 hw
    exact ⟨g1, g2.trans hr, g3.trans hf⟩

/-- Account records an invocation may pass (Agave allows 128 account infos). -/
def maxCpiInfos : UInt64 := 256

/-- An invocation that returns. -/
def modelCpi (cfg : AgaveConfig) (W : ByteArray) (h : UInt32) (t : VmState) (T : Marks) :
    Option (VmState × Marks) :=
  if W.size = T.input.size ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ t.getReg 3 ≤ maxCpiInfos then
    match lenAddrs (fun v => (readKnown cfg t.mem T v 8).map (readU64LE · 0)) (h == 0xd7449092) (t.getReg 2)
        (t.getReg 3).toNat with
    | none => none
    | some as => (havocWords cfg t.mem as (cpiMarks t T W)).map fun T' => returned t t.mem T' 0 false
  else none

theorem modelCpi_sound (cfg : AgaveConfig) (W : ByteArray) (h : UInt32) (s t : VmState) (T : Marks)
    (t' : VmState) (T' : Marks) (hrel : PrefixRel T s t) (hm : modelCpi cfg W h t T = some (t', T'))
    (s' : VmState) (hf : CpiFrame cfg W h s s') : PrefixRel T' s' t' := by
  unfold modelCpi at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨hW, h2, h3, _⟩ := hg
  split at hm
  · cases hm
  rename_i as has
  rw [Option.map_eq_some_iff] at hm
  obtain ⟨T1, hhv, he⟩ := hm
  injection he with e1 e2; subst e1; subst e2
  obtain ⟨d, as', hdsz, hdg, hlens, hww⟩ := hf.mem
  have hsame : as' = as := by
    unfold cpiLens at hlens
    rw [show s.getReg 2 = t.getReg 2 from hrel.regs.vals 2 h2,
      show s.getReg 3 = t.getReg 3 from hrel.regs.vals 3 h3] at hlens
    have := lenAddrs_mono (rd' := fun v => (readGuestSlice cfg s.mem v 8).map (readU64LE · 0))
      (fun v x hx => by
        rw [Option.map_eq_some_iff] at hx ⊢
        obtain ⟨b, hb, hx⟩ := hx
        exact ⟨b, readKnown_sound hrel.mem hb, hx⟩) _ _ _ _ has
    rw [this] at hlens
    injection hlens with hlens; exact hlens.symm
  subst hsame
  have hi := hrel.mem.input
  have key := joinMarks_spec t.mem.input.data t.mem.input.data T.input W rfl hW.symm hi.mkSize
  have hrel1 : MemRel (cpiMarks t T W) { s.mem with input := { s.mem.input with data := d } } t.mem := by
    refine ⟨hrel.mem.stack, ⟨hi.vaddr, hi.writable, hdsz.trans hi.size, ?_, fun i hlt hm0 => ?_⟩,
      hrel.mem.heap, hrel.mem.rodata, hrel.mem.extSize, hrel.mem.mkExt, hrel.mem.ext⟩
    · exact (joinMarks_size _ _ _ _).trans hi.mkSize
    · obtain ⟨h1, h2, _⟩ := key i hlt hm0
      exact (hdg i h2).trans (hi.bytes i hlt h1)
  obtain ⟨g1, g2, g3⟩ := havocWords_sound as' _ _ _ _ hrel1 hhv hww
  exact hrel.ret g1 g2 g3 hf.pc hf.frames 0 0 hf.regs false (fun _ => rfl)

/-- The program an invocation calls, read from guest memory where the runtime reads it: inline in the
    Rust instruction record at `r1`, behind its first pointer in the C record. -/
def cpiCallee (cfg : AgaveConfig) (h : UInt32) (s : VmState) : Option ByteArray :=
  if h == 0xd7449092 then readGuestSlice cfg s.mem (s.getReg 1 + 48) 32
  else (readGuestSlice cfg s.mem (s.getReg 1) 8).bind fun p => readGuestSlice cfg s.mem (readU64LE p 0) 32

/-- `cpiCallee`, when it is the same for every call the template covers. -/
def calleeKnown (cfg : AgaveConfig) (h : UInt32) (t : VmState) (T : Marks) : Option ByteArray :=
  if T.reg 1 = false then
    if h == 0xd7449092 then readKnown cfg t.mem T (t.getReg 1 + 48) 32
    else (readKnown cfg t.mem T (t.getReg 1) 8).bind fun p => readKnown cfg t.mem T (readU64LE p 0) 32
  else none

theorem calleeKnown_sound {cfg : AgaveConfig} {h : UInt32} {T : Marks} {s t : VmState}
    (hrel : PrefixRel T s t) {b : ByteArray} (hk : calleeKnown cfg h t T = some b) :
    cpiCallee cfg h s = some b := by
  unfold calleeKnown at hk
  split at hk
  rotate_left
  · cases hk
  rename_i h1
  unfold cpiCallee
  rw [show s.getReg 1 = t.getReg 1 from hrel.regs.vals 1 h1]
  split at hk
  · rename_i hh; rw [ite_of_pos hh]; exact readKnown_sound hrel.mem hk
  · rename_i hh
    rw [ite_of_not hh]
    rw [Option.bind_eq_some_iff] at hk ⊢
    obtain ⟨p, hp, hq⟩ := hk
    exact ⟨p, readKnown_sound hrel.mem hp, readKnown_sound hrel.mem hq⟩

/-! ## 10. A host's own handler -/

/-- `M` restricted to the calls `allow` selects. -/
def SysModel.only (allow : UInt32 → Bool) (M : SysModel) : SysModel where
  step h t T := if allow h then M h t T else none
  stops h := allow h && M.stops h

/-- The memory calls and the three plain logging calls. -/
def isMemOrLog (h : UInt32) : Bool :=
  h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET || h == SYS_SOL_MEMCMP ||
  h == SYS_SOL_LOG || h == SYS_SOL_LOG_64 || h == SYS_SOL_LOG_COMPUTE_UNITS

/-- Every system call the builtin model covers. -/
def isStdCall (h : UInt32) : Bool :=
  isMemOrLog h || isTypedGetter h || onlyR0 h || stopsRun h || h == SYS_SOL_GET_SYSVAR ||
  h == SYS_SOL_CREATE_PROGRAM_ADDRESS || h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS || h == SYS_SOL_SHA256 ||
  h == SYS_SOL_GET_RETURN_DATA

/-- The evaluator's model of a host: `builtinModel c`, and invocations that write where `W` is set. -/
def hostModel (c : SyscallCfg) (W : ByteArray) : SysModel where
  step h t T := if isCpiHash h then modelCpi c.vm W h t T else builtinStep c h t T
  stops := stopsRun

/-- What a host asserts about the calls `allow` selects. A call that returns has the effect of the
    reference handler on pc, call stack, registers and memory, for some budget and some return data
    (so a host may charge other costs); an invocation that returns stays inside `CpiFrame W`.
    `abort` and `sol_panic_` do not return. Nothing is asserted about how a call stops the program. -/
structure HostSyscalls (c : SyscallCfg) (allow : UInt32 → Bool) (W : ByteArray) (sys : SyscallHandler) :
    Prop where
  std : ∀ h s s', allow h = true → isCpiHash h = false → sys h s = .cont s' →
    ∃ cu rd rp r, slotHandler c h { s with cu := cu, returnData := rd, returnProgramId := rp } = .cont r ∧
      r.pc = s'.pc ∧ r.frames = s'.frames ∧ r.regs = s'.regs ∧ r.mem = s'.mem
  cpi : ∀ h s s', allow h = true → isCpiHash h = true → sys h s = .cont s' →
    CpiFrame c.vm W h s s'
  halt : ∀ h s s', allow h = true → stopsRun h = true → sys h s ≠ .cont s'

/-- **The host model is sound for every host that meets the contract.** -/
theorem hostModel_sound (c : SyscallCfg) (hcr : c.crypto.Sized) (allow : UInt32 → Bool) (W : ByteArray)
    (sys : SyscallHandler) (H : HostSyscalls c allow W sys) :
    (SysModel.only allow (hostModel c W)).Sound sys := by
  refine ⟨?_, fun h s s' hh => ?_⟩
  rotate_left
  · simp only [SysModel.only, hostModel, Bool.and_eq_true] at hh
    exact H.halt h s s' hh.1 hh.2
  intro h s t T t' T' hrel hm s' hs
  simp only [SysModel.only] at hm
  split at hm
  rotate_left
  · cases hm
  rename_i ha
  simp only [hostModel] at hm
  split at hm
  · rename_i hcpi
    exact modelCpi_sound c.vm W h s t T t' T' hrel hm s' (H.cpi h s s' ha hcpi hs)
  · rename_i hcpi
    obtain ⟨cu, rd, rp, r, hr, e1, e2, e3, e4⟩ := H.std h s s' ha (by simpa using hcpi) hs
    have hrel1 : PrefixRel T { s with cu := cu, returnData := rd, returnProgramId := rp } t :=
      ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
    have := (builtinModel_sound c hcr).step h _ t T t' T' hrel1 hm r hr
    exact ⟨e1 ▸ this.pc, e2 ▸ this.frames, e3 ▸ this.regs, e4 ▸ this.mem⟩

/-- The reference handler meets the contract. Every invocation stops the program there. -/
theorem slotHandler_hostSyscalls (c : SyscallCfg) (allow : UInt32 → Bool) (W : ByteArray) :
    HostSyscalls c allow W (slotHandler c) where
  std := fun h s s' _ _ hs => ⟨s.cu, s.returnData, s.returnProgramId, s', hs, rfl, rfl, rfl, rfl⟩
  halt := fun h s s' _ hh => slotHandler_stops c h s s' hh
  cpi := by
    intro h s s' _ hh hs
    simp only [isCpiHash, Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with rfl | rfl
    · have h1 : slotHandler c 0xd7449092 s = .halt .syscallAbort s := rfl
      rw [h1] at hs; cases hs
    · have h1 : slotHandler c 0xa22b9c85 s = .halt .syscallAbort s := rfl
      rw [h1] at hs; cases hs

theorem slotHandler_pcWf (c : SyscallCfg) : SyscallPcWf (slotHandler c) := by
  intro h st st' hwf hs
  by_cases hh : h = SYS_SOL_GET_EPOCH_SCHEDULE_SYSVAR ∨ h = SYS_SOL_GET_LAST_RESTART_SLOT
  · have ht : isTypedGetter h = true := by rcases hh with rfl | rfl <;> decide
    obtain ⟨cu, bs, mem', _, _, rfl⟩ := typedGetter_cont c h ht st st' hs
    refine ⟨?_, rfl, rfl⟩
    show 11 ≤ (st.regs.set! 0 0).size
    rw [array_set_bang_size]; exact hwf
  · unfold slotHandler at hs
    rw [ite_of_not hh] at hs
    exact solanaBuiltinSyscallHandler_pcWf c h st st' hwf hs

#trjitt_verify_axioms modelCreatePda_sound
#trjitt_verify_axioms modelFindPda_sound
#trjitt_verify_axioms modelSha_sound
#trjitt_verify_axioms builtinModel_sound
#trjitt_verify_axioms hostModel_sound
#trjitt_verify_axioms slotHandler_hostSyscalls
#trjitt_verify_axioms slotHandler_pcWf
#trjitt_verify_axioms calleeKnown_sound

end Trjitt.Ir.SlotSpec
