import Trjitt.Backend.X64OpSimMem
import Trjitt.Backend.X64ExtFastProofs
import Trjitt.Backend.X64LayoutProofs
import Trjitt.Backend.X64RunKit

/-!
# The window guard of a slice on x86-64

A `checkedWindow` slot writes no bytes of its own: its check is the guard at the head of the
slice. The guard adds the window's start address up, indexes one of the two window tables of the
entry frame by its high half and compares the low half plus the span with the length it finds.

`table_hit` is the meaning of a passed comparison: the table words are those the refresh helper
computes from the context (`MemInv.tables`), so the sum of address and `adj_base` is the host
pointer of the window (`WinPtr`). A disabled entry has length zero and never passes, whatever its
`adj_base` holds; regions that are not writable need no separate case.

`sim_deadSiblingGuard` runs the emitted guard. Control reaches its end with the window register at
the host pointer (`WinAt`, what `fastWin*` asks for), or the miss label with the guest address in
the window register. `sim_checkedWindow` is the slot itself.
-/

namespace Trjitt.Backend.X64OpSimWinGuard
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64StoreFault (Is St Keep ccVal ccTracked)
open Trjitt.Backend.X64Adequacy (effLenWord slotAdj slotEff tblWords tblOver upd)
open Trjitt.Backend.IndexedWinGuard (canonicalTagVaddr_toNat emitAdd64rm_bytes emitCmp64rm_bytes
  step_shift32imm_ac step_add64rm_ac)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## 1. A passed table check -/

theorem canon_toNat {tag : Nat} (ht : tag < 5) : (canonicalTagVaddr tag).toNat = tag * 2 ^ 32 :=
  canonicalTagVaddr_toNat tag (by omega)

theorem effLen_le (n : Nat) : (effLenWord (BitVec.ofNat 64 n)).toNat ≤ n := by
  unfold effLenWord
  split
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  · exact Nat.zero_le _

/-- `va + (p - tag * 2^32)` is `p` advanced by the offset of `va` in its 4 GiB band. -/
theorem adj_add {tag lo : Nat} (ht : tag < 5) (p : Addr) :
    BitVec.ofNat 64 (tag * 2 ^ 32 + lo) + slotAdj tag p = Addr.add p lo := by
  have e : (canonicalTagVaddr tag).toBitVec = BitVec.ofNat 64 (tag * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact canon_toNat ht
  unfold slotAdj Addr.add
  split
  · next h => subst h; rw [Nat.zero_mul, Nat.zero_add, BitVec.add_comm]
  · rw [e, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
    generalize BitVec.ofNat 64 (tag * 2 ^ 32) = x
    rw [show x + BitVec.ofNat 64 lo + (p + -x) = p + BitVec.ofNat 64 lo + (x + -x) by ac_rfl,
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

/-- Word `0` (`adj_base`) and word `1` (`eff_len`) of entry `tag` of a table. -/
def entryWord (wr : Bool) (tag i : Nat) : Nat := (if wr then 10 else 0) + 2 * tag + i

theorem effLenWord_le (l : BitVec 64) : (effLenWord l).toNat ≤ 4294967296 := by
  unfold effLenWord
  split
  · assumption
  · exact Nat.zero_le _

theorem slotEff_le (tag : Nat) (check : Bool) (l rv : BitVec 64) :
    (slotEff tag check l rv).toNat ≤ 4294967296 := by
  unfold slotEff
  split
  · exact Nat.zero_le _
  · exact effLenWord_le l

/-- A table's length words are at most `2^32`. -/
theorem entryLen_le {ver : Version} {cfg : AgaveConfig} {cw : Nat → BitVec 64} {wr : Bool}
    {tag : Nat} (ht : tag < 5) : (tblWords ver cfg cw (entryWord wr tag 1)).toNat ≤ 2 ^ 32 := by
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  cases wr <;> cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    simp [entryWord, tblWords, tblOver, upd, rodataTagOf, hl, hg, -BitVec.toNat_ofNat, slotEff_le,
      effLenWord_le]

section Table

variable {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {st : PackedIrState} {s : State}

theorem winPtr_of_region {m : GuestMem} {rid : MemRegionId} {tag lo span : Nat} {wr : Bool}
    {A : BitVec 64} (ht : tag < 5) (hv : (getRegion m rid).vaddr.toNat = tag * 2 ^ 32)
    (hin : lo + span ≤ (getRegion m rid).data.size)
    (hwr : wr = true → (getRegion m rid).writable = true) (hA : A = slotAdj tag (HL.flatPtr rid)) :
    WinPtr HL m (tag * 2 ^ 32 + lo) span wr (BitVec.ofNat 64 (tag * 2 ^ 32 + lo) + A) := by
  subst hA
  refine .flat rid (by omega) (by omega) hwr ?_
  rw [adj_add ht, hv, Nat.add_sub_cancel_left]

/-- Flat store windows never extend past the writable part of a region. -/
class WindowBounds (policy : HostLayout → GuestMem → Prop) : Prop where
  bound : ∀ {L m}, policy L m → ∀ rid, L.opened rid ≤
    if (getRegion m rid).writable then (getRegion m rid).data.size else 0

instance {P : HostLayout → GuestMem → Prop} [TablePolicy P] : WindowBounds P where
  bound h := TablePolicy.opened h

/-- **A passed table check is a window.** When `lo + span` is at most the length word of entry
    `tag`, the window of `span > 0` bytes at `tag * 2^32 + lo` lies in one flat region, writable
    for the write table, and address plus `adj_base` is its host pointer. -/
theorem table_hit {policy : HostLayout → GuestMem → Prop}
    (hm : GuestMapped ver feat env HL st.vm.mem s policy) {tag lo span : Nat} {wr : Bool}
    (ht : tag < 5) (h0 : 0 < span)
    (hle : lo + span ≤ (tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
      (entryWord wr tag 1)).toNat) :
    WinPtr HL st.vm.mem (tag * 2 ^ 32 + lo) span wr (BitVec.ofNat 64 (tag * 2 ^ 32 + lo) +
      tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k)) (entryWord wr tag 0)) := by
  haveI := hm.policy_ok
  have pr := hm.flat_ptr .rodata
  have ps := hm.flat_ptr .stack
  have ph := hm.flat_ptr .heap
  have pi := hm.flat_ptr .input
  have lr := hm.flat_len .rodata
  have ls := hm.flat_len .stack
  have lh := hm.flat_len .heap
  have li := hm.flat_len .input
  have qs := hm.flat_wptr .stack (by decide)
  have qh := hm.flat_wptr .heap (by decide)
  have qi := hm.flat_wptr .input (by decide)
  have ms := hm.flat_wlen .stack (by decide)
  have mh := hm.flat_wlen .heap (by decide)
  have mi := hm.flat_wlen .input (by decide)
  have zr : (getRegion st.vm.mem .rodata).data.size ≤ 2 ^ 32 := hm.rodata_size
  have zs := hm.flat_size .stack (by decide)
  have zh := hm.flat_size .heap (by decide)
  have zi := hm.flat_size .input (by decide)
  have vs : (getRegion st.vm.mem .stack).vaddr.toNat = 2 * 2 ^ 32 := by
    rw [hm.flat_vaddr .stack (by decide)]; rfl
  have vh : (getRegion st.vm.mem .heap).vaddr.toNat = 3 * 2 ^ 32 := by
    rw [hm.flat_vaddr .heap (by decide)]; rfl
  have vi : (getRegion st.vm.mem .input).vaddr.toNat = 4 * 2 ^ 32 := by
    rw [hm.flat_vaddr .input (by decide)]; rfl
  have rv := hm.rodata_vaddr
  simp only [flatPtrOff, flatLenOff, flatWptrOff, flatWlenOff] at pr ps ph pi lr ls lh li qs qh qi ms mh mi
  -- a region behind an entry whose length word is the region's length
  have fin : ∀ (rid : MemRegionId) (E A : BitVec 64),
      (getRegion st.vm.mem rid).data.size ≤ 2 ^ 32 →
      (getRegion st.vm.mem rid).vaddr.toNat = tag * 2 ^ 32 →
      (wr = true → rid ≠ .rodata) →
      E = effLenWord (BitVec.ofNat 64 (if wr = true then HL.opened rid else (getRegion st.vm.mem rid).data.size)) →
      lo + span ≤ E.toNat → A = slotAdj tag (HL.flatPtr rid) →
      WinPtr HL st.vm.mem (tag * 2 ^ 32 + lo) span wr
        (BitVec.ofNat 64 (tag * 2 ^ 32 + lo) + A) := by
    intro rid E A hz hv _ hE hl hA
    subst hE
    have hle := effLen_le (if wr = true then HL.opened rid else (getRegion st.vm.mem rid).data.size)
    cases wr with
    | false => exact winPtr_of_region ht hv (Nat.le_trans hl hle) (fun h => nomatch h) hA
    | true =>
      have h1 : lo + span ≤ HL.opened rid := Nat.le_trans hl hle
      have bound := WindowBounds.bound hm.ext_ok rid
      split at bound
      · next rw => exact winPtr_of_region ht hv (Nat.le_trans h1 bound) (fun _ => rw) hA
      · omega
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  cases wr <;> cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    simp [entryWord, tblWords, tblOver, upd, rodataTagOf, hl, hg] at hle ⊢
  all_goals first
    | omega
    | exact fin .stack _ _ zs vs (by simp) (by rw [ls]; simp) hle (by rw [ps])
    | exact fin .heap _ _ zh vh (by simp) (by rw [lh]; simp) hle (by rw [ph])
    | exact fin .input _ _ zi vi (by simp) (by rw [li]; simp) hle (by rw [pi])
    | exact fin .stack _ _ zs vs (by simp) (by rw [ms]; simp) hle (by rw [qs])
    | exact fin .heap _ _ zh vh (by simp) (by rw [mh]; simp) hle (by rw [qh])
    | exact fin .input _ _ zi vi (by simp) (by rw [mi]; simp) hle (by rw [qi])
    | (have h := fin .rodata _ (slotAdj 0 (env.field64 s.proc.mm.mem 104)) zr (by
        rw [ite_eq_left hl] at rv
        rw [show (getRegion st.vm.mem .rodata).vaddr = 0 from rv, Nat.zero_mul]
        rfl) (by simp) (by rw [lr]; simp) hle (by rw [pr])
       rw [Nat.zero_mul, Nat.zero_add] at h
       exact h)
    | (rw [ite_eq_right (by rw [hl]; decide)] at rv
       unfold slotEff at hle
       split at hle
       · simp at hle; omega
       · next hc =>
         have h1 : (canonicalTagVaddr 1).toBitVec = st.vm.mem.rodata.vaddr.toBitVec := by
           rw [← rv]
           refine Classical.byContradiction fun h => hc ⟨rfl, fun h' => h ?_⟩
           exact (BitVec.xor_eq_zero_iff).mp h'
         exact fin .rodata _ _ zr (by
           show st.vm.mem.rodata.vaddr.toBitVec.toNat = _
           rw [← h1]
           exact canon_toNat (tag := 1) ht) (by simp) (by rw [lr]; simp) hle (by rw [pr]))

end Table

/-! ## 2. Runs that write registers only -/

/-- `k` host steps from `s0` reach image offset `off` with general registers `G`; memory, vector
    registers and everything else `Is` follows, but `CF` and `ZF`, are those of `s0`. -/
def Go (prof : Profile) (base : Addr) (s0 : State) (k off : Nat) (G : Gprs) : Prop :=
  ExecSteps prof k s0 fun t => ∃ cf zf, Is s0.cpu.pkru s0.cpu.rflags.df t
    ⟨Addr.add base off, G, s0.proc.mm.mem, s0.cpu.vec, cf, zf⟩

/-- `b'` is `b` with the bytes `bs` appended and no fixup. -/
structure Piece (b b' : CodeBuf) (bs : List Byte) : Prop where
  bytes : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)
  fix   : b'.fixups = b.fixups

theorem Piece.ext {b b' cb : CodeBuf} {bs : List Byte} (h : Piece b b' bs) (e : X64Ext b' cb) :
    X64Ext b cb :=
  (X64Ext.of_pure (by rw [h.bytes]; exact CodeBuf.isPrefix_pushBytes _ _) h.fix).trans e

theorem Piece.wf {b b' : CodeBuf} {bs : List Byte} (h : Piece b b' bs) (hw : CodeBufFixupsWf b) :
    CodeBufFixupsWf b' :=
  wf_of_ext_count hw (X64Ext.of_pure (by rw [h.bytes]; exact CodeBuf.isPrefix_pushBytes _ _) h.fix)
    (by rw [h.fix])

/-- The fixup-free instructions of the guard. -/
theorem piece_mov64rr (b : CodeBuf) (x y : X64Reg) : Piece b (emitMov64rr b x y) (mov64rr x y) :=
  ⟨emitMov64rr_bytes _ _ _, rfl⟩

theorem piece_mov32rr (b : CodeBuf) (x y : X64Reg) : Piece b (emitMov32rr b x y) (mov32rr x y) :=
  ⟨emitMov32rr_bytes _ _ _, rfl⟩

theorem piece_shift64 (b : CodeBuf) (op : X64ShiftOp) (x : X64Reg) (i : UInt8) :
    Piece b (emitShift64imm b op x i) (shift64imm op x i) := ⟨emitShift64imm_bytes _ _ _ _, rfl⟩

theorem piece_shift32 (b : CodeBuf) (op : X64ShiftOp) (x : X64Reg) (i : UInt8) :
    Piece b (emitShift32imm b op x i) (shift32imm op x i) := ⟨emitShift32imm_bytes _ _ _ _, rfl⟩

theorem piece_alu32ri (b : CodeBuf) (op : X64AluOp) (x : X64Reg) (i : Int32) :
    Piece b (emitAlu32ri32 b op x i) (alu32ri32 op x i) :=
  ⟨emitAlu32ri32_bytes _ _ _ _, by unfold emitAlu32ri32; split <;> rfl⟩

theorem piece_lea (b : CodeBuf) (x y : X64Reg) (d : Int32) :
    Piece b (emitLea64Disp b x y d) (lea64Disp x y d) := ⟨emitLea64Disp_bytes _ _ _ _, rfl⟩

theorem piece_add64rm (b : CodeBuf) (x y : X64Reg) (d : Int32) :
    Piece b (emitAdd64rm b x y d) (add64rm x y d) := ⟨emitAdd64rm_bytes _ _ _ _, rfl⟩

theorem piece_cmp64rm (b : CodeBuf) (x y : X64Reg) (d : Int32) :
    Piece b (emitCmp64rm b x y d) (cmp64rm x y d) := ⟨emitCmp64rm_bytes _ _ _ _, rfl⟩

section Runs

variable {prof : Profile} {base : Addr} {s0 : State} {k : Nat} {G G' : Gprs} {b b' cb : CodeBuf}
  {offs : Array UInt32} {tid : UInt32} {bs : List Byte}

/-- A state reached by a step that writes no memory and keeps the flags `Is` follows. -/
theorem is_of_stateAt {pk : BitVec 32} {df : Bool} {s t : State} {σ : St} {rip : Addr} {g : Gprs}
    (h : Is pk df s σ) (ht : StateAt s t rip g) :
    ∃ cf zf, Is pk df t ⟨rip, g, σ.mem, σ.vec, cf, zf⟩ :=
  ⟨_, _, ht.rip_eq, ht.gprs_eq, (congrArg (·.mm.mem) ht.proc_eq).trans h.mem,
    ht.vec_eq.trans h.vec, rfl, rfl, ht.tf_false, ht.ac_eq.trans h.ac, ht.df_eq.trans h.df,
    ht.pkru_eq.trans h.pkru, (congrArg (·.shstk) ht.thread_eq).trans h.shstk⟩

theorem Go.start (htf : s0.cpu.rflags.tf = false) (hac : s0.cpu.rflags.ac = false)
    (hss : s0.thread.shstk = none) {off : Nat} (hrip : s0.cpu.rip = Addr.add base off) :
    Go prof base s0 0 off s0.cpu.gpr := by
  have h := Is.of_state htf hac hss
  rw [hrip] at h
  exact ExecSteps.zero ⟨_, _, h⟩

/-- Append one fixup-free instruction. -/
theorem Go.one (h : Go prof base s0 k (x64RemapOff cb offs b.bytes.size) G) (P : Piece b b' bs)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b' cb)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs tid).1)
    (one : ∀ (t : State) (cf zf : Bool), Is s0.cpu.pkru s0.cpu.rflags.df t
        ⟨Addr.add base (x64RemapOff cb offs b.bytes.size), G, s0.proc.mm.mem, s0.cpu.vec, cf, zf⟩ →
      BytesAt prof.feat t (Addr.add base (x64RemapOff cb offs b.bytes.size)) bs →
      ExecSteps prof 1 t (fun t' => ∃ cf zf, Is s0.cpu.pkru s0.cpu.rflags.df t'
        ⟨Addr.add base (x64RemapOff cb offs b.bytes.size + bs.length), G', s0.proc.mm.mem,
          s0.cpu.vec, cf, zf⟩)) :
    Go prof base s0 (k + 1) (x64RemapOff cb offs b'.bytes.size) G' := by
  obtain ⟨hb, ho⟩ := lay_bytes offs tid hw wf P.bytes P.fix ext
  rw [ho]
  refine ExecSteps.trans h fun t ⟨cf, zf, ht⟩ => ?_
  exact one t cf zf ht (zellic_bytesAt_of_x64BytesAt_enc
    (loadedX64_of_same_mem_pkru hload ht.mem ht.pkru) hb)

/-- Append a compare and the fixed-width conditional branch after it. -/
theorem Go.cmpJcc (h : Go prof base s0 k (x64RemapOff cb offs b.bytes.size) G) (P : Piece b b' bs)
    {cc : X64Cond} {miss : UInt32} {taken : Bool} (hw : CodeBufFixupsWf b)
    (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b' cc miss) cb)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs tid).1)
    (hid : miss.toNat < offs.size) (hbound : offs[miss.toNat]!.toNat ≤ cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hin : x64RemapOff cb offs offs[miss.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size)
    (hcc : ccTracked cc = true)
    (one : ∀ (t : State) (cf zf : Bool), Is s0.cpu.pkru s0.cpu.rflags.df t
        ⟨Addr.add base (x64RemapOff cb offs b.bytes.size), G, s0.proc.mm.mem, s0.cpu.vec, cf, zf⟩ →
      BytesAt prof.feat t (Addr.add base (x64RemapOff cb offs b.bytes.size)) bs →
      ExecSteps prof 1 t (fun t' => ∃ cf zf, ccVal cc cf zf = taken ∧
        Is s0.cpu.pkru s0.cpu.rflags.df t'
          ⟨Addr.add base (x64RemapOff cb offs b.bytes.size + bs.length), G, s0.proc.mm.mem,
            s0.cpu.vec, cf, zf⟩)) :
    Go prof base s0 (k + (1 + 1)) (if taken then x64RemapOff cb offs offs[miss.toNat]!.toNat
      else x64RemapOff cb offs (emitJccFixup b' cc miss).bytes.size) G := by
  obtain ⟨ext', wf'⟩ := ext_of_jcc wf ext
  obtain ⟨hb, ho⟩ := lay_bytes offs tid hw wf P.bytes P.fix ext'
  obtain ⟨hJ, he⟩ := lay_jcc offs tid (P.wf hw) wf ext hid hbound
  rw [he]
  rw [ho] at hJ ⊢
  have hlt : x64RemapOff cb offs b.bytes.size + bs.length + 6 < 2 ^ 31 := by
    rw [← ho, ← he]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1) hsize
  have hJlt : x64RemapOff cb offs offs[miss.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  refine ExecSteps.trans h fun t ⟨cf, zf, ht⟩ => ?_
  refine ExecSteps.trans (one t cf zf ht (zellic_bytesAt_of_x64BytesAt_enc
    (loadedX64_of_same_mem_pkru hload ht.mem ht.pkru) hb)) fun t1 ⟨cf1, zf1, hv, h1⟩ => ?_
  have hl1 := loadedX64_of_same_mem_pkru hload h1.mem h1.pkru
  refine (jcc_either_rel8_or_rel32_spec prof t1 base _ cc _ _ _ hl1 h1.rip h1.tf
    (fun _ => (hl1 _ hin).1) hlt hJlt hJ).mono fun t2 h2 => ?_
  have hc : ({ t1.cpu.rflags with rf := false } : Rflags).cond cc.code = taken := by
    rw [X64StoreFault.cond_eq_ccVal _ _ hcc, h1.cf, h1.zf]; exact hv
  have h2' : StateAt t1 t2 (if ({ t1.cpu.rflags with rf := false } : Rflags).cond cc.code
    then base.add (x64RemapOff cb offs offs[miss.toNat]!.toNat) else base.add _) t1.cpu.gpr := h2
  rw [hc, h1.gpr] at h2'
  obtain ⟨cf2, zf2, h3⟩ := is_of_stateAt h1 h2'
  refine ⟨cf2, zf2, ?_⟩
  cases taken <;> exact h3

end Runs

/-! ## 3. The guard -/

theorem bv_beq {n : Nat} (x y : BitVec n) : (x == y) = decide (x.toNat = y.toNat) := by
  by_cases h : x.toNat = y.toNat
  · rw [decide_eq_true h]; exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)
  · rw [decide_eq_false h]; exact beq_eq_false_iff_ne.mpr fun h' => h (by rw [h'])

theorem regs_ne {ws : UInt8} (h : ws = 0 ∨ ws = 1) :
    let w := winHostReg ws
    let p := if ws == 0 then x64Win1 else x64Win0
    w ≠ rax ∧ w ≠ rsp ∧ w ≠ rbp ∧ w ≠ x64Cu ∧ p ≠ rax ∧ p ≠ rsp ∧ p ≠ rbp ∧ p ≠ x64Cu ∧ w ≠ p ∧
      (∀ i : Fin 10, w ≠ hostReg i) ∧ (∀ i : Fin 10, p ≠ hostReg i) ∧
      w ∈ [rax, rdx, rcx] ∧ p ∈ [rax, rdx, rcx] := by
  rcases h with rfl | rfl <;> decide

section Guard

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {st : PackedIrState} {prof : Profile} {s0 : State}
  {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}

/-- The window's guest start address in the window register. -/
theorem go_winStart {b : CodeBuf} {w : X64Reg} {r : Sbpf.Reg} {mo : Int32}
    (hI : MemInv ver cfg prof.feat env HL L top st s0) (hrel : X64SimRel st.vm s0)
    (hr : r.toNat < 11) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64WinStart b w r mo) cb)
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base (finalizeX64CodeBuf cb offs tid).1)
    (h : Go prof env.code.base s0 0 (x64RemapOff cb offs b.bytes.size) s0.cpu.gpr) :
    ∃ k, Go prof env.code.base s0 k (x64RemapOff cb offs (emitX64WinStart b w r mo).bytes.size)
      (s0.cpu.gpr.set w (st.vm.getReg r + sextInt64 mo.toInt).toBitVec) ∧
      CodeBufFixupsWf (emitX64WinStart b w r mo) := by
  have hz : mo = 0 → st.vm.getReg r + sextInt64 mo.toInt = st.vm.getReg r := by
    rintro rfl
    rw [← sext32To64_eq_sextInt64, show sext32To64 0 = 0 by decide]
    exact UInt64.add_zero _
  have ha : ∀ x : UInt64, x.toBitVec + mo.toBitVec.signExtend 64 =
      (x + sextInt64 mo.toInt).toBitVec := fun x => by
    rw [← sext32To64_eq_sextInt64, UInt64.toBitVec_add, sext32To64_toBitVec]
  unfold emitX64WinStart at ext ⊢
  by_cases h10 : r.toNat < 10
  · simp only [h10, ↓reduceIte] at ext ⊢
    have hv : s0.cpu.gpr.get (hostRegOf r) = (st.vm.getReg r).toBitVec := by
      have e : hostRegOf r = hostReg ⟨r.toNat, h10⟩ := by unfold hostRegOf; simp [h10]
      rw [e]; exact x64SimRel_read hrel h10
    by_cases hm : (mo == 0) = true
    · simp only [hm, ↓reduceIte] at ext ⊢
      have P : Piece b (emitMov64rr b w (hostRegOf r)) (mov64rr w (hostRegOf r)) :=
        ⟨emitMov64rr_bytes _ _ _, rfl⟩
      refine ⟨_, h.one P hw wf ext hload fun t cf zf ht hc => ?_, P.wf hw⟩
      refine (X64StoreFault.K.mov64rr ht _ _ _ hc rfl).mono fun t' ht' => ⟨cf, zf, ?_⟩
      rw [hz (beq_iff_eq.mp hm), ← hv]
      exact ht'
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at ext ⊢
      have P : Piece b (emitLea64Disp b w (hostRegOf r) mo) (lea64Disp w (hostRegOf r) mo) :=
        ⟨emitLea64Disp_bytes _ _ _ _, rfl⟩
      refine ⟨_, h.one P hw wf ext hload fun t cf zf ht hc => ?_, P.wf hw⟩
      refine (X64StoreFault.K.lea64 ht _ _ _ _ hc rfl).mono fun t' ht' => ⟨cf, zf, ?_⟩
      rw [← ha, ← hv]
      exact ht'
  · simp only [h10, ↓reduceIte] at ext ⊢
    have e10 : r = 10 := UInt8.toNat_inj.mp (by show r.toNat = 10; omega)
    subst e10
    obtain ⟨hi, hrsp, hroom, hle, -⟩ := hI.rsp
    have htop := hI.topIn
    have hv : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hi + 32)) =
        (st.vm.getReg 10).toBitVec := by
      rw [← addr_add_add, ← hrsp]; exact hI.inv.header.r10
    have P : Piece b (emitMov64rm b w rsp frameOffGuestR10) (mov64rm w rsp frameOffGuestR10) :=
      ⟨emitMov64rm_bytes _ _ _ _, rfl⟩
    have step := fun e => h.one (G' := s0.cpu.gpr.set w (st.vm.getReg 10).toBitVec) P hw wf e hload
      fun t cf zf ht hc => by
        refine (X64StoreFault.K.mov64rm ht _ _ _ _ env.stack (hi + 32) hc
          (spanPerm_frame ht.pkru (fun _ _ _ _ => by rw [ht.mem]) hI.env_ok.stack_read) (by omega)
          (X64StoreFault.ea_off hrsp (by decide)) rfl).mono fun t' ht' => ⟨cf, zf, ?_⟩
        rw [← hv]
        exact ht'
    by_cases hm : (mo == 0) = true
    · simp only [hm, ↓reduceIte] at ext ⊢
      rw [hz (beq_iff_eq.mp hm)]
      exact ⟨_, step ext, P.wf hw⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at ext ⊢
      have P2 : Piece (emitMov64rm b w rsp frameOffGuestR10)
          (emitLea64Disp (emitMov64rm b w rsp frameOffGuestR10) w w mo) (lea64Disp w w mo) :=
        ⟨emitLea64Disp_bytes _ _ _ _, rfl⟩
      refine ⟨_, (step (P2.ext ext)).one P2 (P.wf hw) wf ext hload fun t cf zf ht hc => ?_,
        P2.wf (P.wf hw)⟩
      refine (X64StoreFault.K.lea64 ht _ _ _ _ hc rfl).mono fun t' ht' => ⟨cf, zf, ?_⟩
      rw [gprs_get_set_self, gprs_set_set_self, ha] at ht'
      exact ht'

/-- `tag = va >>> 32` and `lo = va mod 2^32`. -/
theorem split_va (va : UInt64) : va.toNat = va.toNat / 2 ^ 32 * 2 ^ 32 + va.toNat % 2 ^ 32 := by
  omega

/-- The table offset the guard computes from the start address. -/
theorem tagOff {x : BitVec 64} (h : x.toNat / 2 ^ 32 < 5) :
    ((evalX64Shift .shl ((x >>> 32).setWidth 32) ((4 : UInt8).toNat % 32)).setWidth 64 : BitVec 64) =
      BitVec.ofNat 64 (16 * (x.toNat / 2 ^ 32)) := by
  apply BitVec.eq_of_toNat_eq
  show (((x >>> 32).setWidth 32 <<< 4).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

variable {a : X64Arch} {ms : X64Arch.MachineState} {b : CodeBuf} {n : Int}

theorem winStart_wf {b : CodeBuf} {w : X64Reg} {r : Sbpf.Reg} {mo : Int32}
    (hw : CodeBufFixupsWf b) : CodeBufFixupsWf (emitX64WinStart b w r mo) := by
  have hl : ∀ (b : CodeBuf) (x y : X64Reg) (d : Int32), CodeBufFixupsWf b →
      CodeBufFixupsWf (emitLea64Disp b x y d) := fun b x y d h => (piece_lea b x y d).wf h
  have hm : CodeBufFixupsWf (emitMov64rm b w rsp frameOffGuestR10) :=
    (show Piece b _ _ from ⟨emitMov64rm_bytes _ _ _ _, rfl⟩).wf hw
  unfold emitX64WinStart
  dsimp only
  split <;> split
  · exact (piece_mov64rr _ _ _).wf hw
  · exact hl _ _ _ _ hw
  · exact hm
  · exact hl _ _ _ _ hm

/-- The XMM mirror of window `ws`. -/
def mirror (ws : UInt8) : Fin 16 := if ws == 0 then 5 else 6

end Guard

/-! ## 4. The slot -/

section Slot

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState}
  {ir : PackedIrProg} {sys : SyscallHandler} {n : Int} {off : Nat} {img : ByteArray} {plan : MachPlan}
  {es : EmitState} {ws : UInt8} {wr : Bool} {base : Sbpf.Reg} {mo : Int32} {span : UInt32}

/-- The emitter writes nothing for the slot. -/
theorem emitX64Op_checkedWindow {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan es pc (.checkedWindow ws wr base mo span) paid cuB w0 w1 slow redirect = es :=
  rfl

/-- The effect of a slot without code: the invariant, the host state and every host window. -/
def WinSlotEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (L : X64Site) (top : Nat) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun st s st' t =>
  MemInv ver cfg feat env HL L top st' t ∧ t = s ∧ st'.vm.mem = st.vm.mem ∧
    st'.vm.regs = st.vm.regs ∧
    ∀ reg b mo span wr, WinAt HL st s reg b mo span wr → WinAt HL st' t reg b mo span wr

/-- What the guest's cached window is after the slot, if there is one. -/
theorem checkWindow_fields {m : GuestMem} {r : Sbpf.Reg} {v : UInt64} {mo : Int} {span : Nat}
    {wr : Bool} {lw : LiveWindow} (h : checkWindow m r v mo span wr = some lw) :
    lw.baseReg = r ∧ lw.minOff = mo ∧ lw.span = span ∧ lw.writable = wr := by
  unfold checkWindow at h
  cases wr <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte] at h <;>
    repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | cases h

/-- **`checkedWindow`**: the guest charges one unit and caches the window it checks, the host does
    nothing. Every host window pointer stays good, and the window the guest caches, if any, is
    the one the slot names. -/
theorem sim_checkedWindow (hws : ws = 0 ∨ ws = 1)
    (hop : ir.getSlot st.vm.pc = .checkedWindow ws wr base mo span)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1)) (hat : X64At a.profile.feat env.code.base img off ms.1) :
    SlotStep a (fun s0 s s1 t => (WinSlotEff ver cfg a.profile.feat env HL L top) s0 s s1 t ∧
        WinExpectHolds s1 ws (.exact ⟨base, mo, span, wr⟩))
      env.code.base img ir sys st ms n (st.vm.pc + 1) off := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and] at hstep
  refine ⟨_, ms, 0, hstep, ?_⟩
  have hx : ∀ (x : PackedIrState) (w : Option LiveWindow), (x.setWin ws w).vm = x.vm ∧
      (x.setWin ws w).coldMidBlock = x.coldMidBlock ∧ (x.setWin ws w).getWin ws = w := by
    intro x w
    rcases hws with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  generalize hlw : (if ir.cfg.enableStackFrameGaps = true then none else checkWindow _ _ _ _ _ _) = lw
  obtain ⟨hvm, hcm, hgw⟩ := hx _ lw
  refine ⟨by rw [hvm], by rw [hvm], by rw [hvm], by rw [hcm], .zero _,
    ⟨x64SimRel_of_regs hrel.1 (by rw [hvm]), by rw [hvm, hrel.2]; exact cu_debit_step _ _⟩, hat,
    ⟨?_, rfl, by rw [hvm], by rw [hvm], fun reg b mo' span' wr' h => ?_⟩, fun w h => ?_⟩
  · have hp := hI.inv.proc
    exact hI.sameMem rfl rfl rfl rfl hp.ac hI.df hp.shstk (by rw [hvm]) (by rw [hvm])
      (by rw [hvm]; rfl)
  · exact h.keep rfl (by rw [hvm]; rfl) (by rw [hvm]; exact extMemLayoutEq_refl _)
  · rw [hgw] at h
    subst h
    split at hlw
    · cases hlw
    · exact checkWindow_fields hlw

end Slot

#trjitt_verify_axioms table_hit
#trjitt_verify_axioms go_winStart
#trjitt_verify_axioms checkWindow_fields
#trjitt_verify_axioms emitX64Op_checkedWindow
#trjitt_verify_axioms sim_checkedWindow

#trjitt_verify_axioms canon_toNat
#trjitt_verify_axioms effLen_le
#trjitt_verify_axioms adj_add
#trjitt_verify_axioms effLenWord_le
#trjitt_verify_axioms slotEff_le
#trjitt_verify_axioms entryLen_le
#trjitt_verify_axioms winPtr_of_region
#trjitt_verify_axioms Piece.ext
#trjitt_verify_axioms Piece.wf
#trjitt_verify_axioms piece_mov64rr
#trjitt_verify_axioms piece_mov32rr
#trjitt_verify_axioms piece_shift64
#trjitt_verify_axioms piece_shift32
#trjitt_verify_axioms piece_alu32ri
#trjitt_verify_axioms piece_lea
#trjitt_verify_axioms piece_add64rm
#trjitt_verify_axioms piece_cmp64rm
#trjitt_verify_axioms is_of_stateAt
#trjitt_verify_axioms Go.start
#trjitt_verify_axioms Go.one
#trjitt_verify_axioms Go.cmpJcc
#trjitt_verify_axioms bv_beq
#trjitt_verify_axioms regs_ne
#trjitt_verify_axioms split_va
#trjitt_verify_axioms tagOff
#trjitt_verify_axioms winStart_wf

end Trjitt.Backend.X64OpSimWinGuard
