import Trjitt.Backend.Arm64StoreCow
import Trjitt.Backend.Arm64SlowLoad
import Trjitt.Backend.Arm64GuestWrite

/-!
# The ARM64 store helper as a call

`storeHelper` runs `emitSlowMemHelperToBuf` for stores from its first word to its `RET`: save six
registers, look the address up, ask the host once for a pending copy-on-write entry, look up again,
restore and return. It comes back with the host address the guest's store writes, or with 0 when the
guest refuses the store.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.GuestStore
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestExtStoreOk flatPtrOff flatLenOff flatWptrOff flatWlenOff)
open Trjitt.Backend.X64StoreFaultGuest (Within)

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-! ## What the lookup reads -/

/-- The store lookup's tables from the memory mapping. Growable entries are allowed. -/
theorem storeTables_of_mapped (hm : GuestMapped ver env L m s) (hx : r (.GPR xCtx) s = env.ctx) :
    StoreTables s (viewOf L m .stack) (viewOf L m .input) (viewOf L m .heap) L.extPtr
      (rawTable L m.extRegions.size) := by
  have pair : ∀ off, read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 off) s =
      (env.field64 s (off + 8) ++ env.field64 s off).cast (by decide) := fun off => by rw [hx]; exact ctx_pair s off
  have hlen : (rawTable L m.extRegions.size).length = m.extRegions.size := rawTable_length
  have flat : ∀ rid, rid ≠ .rodata →
      read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 (flatWptrOff rid)) s =
        ((viewOf L m rid).len ++ (viewOf L m rid).host).cast (by decide) := by
    intro rid hr
    rw [pair, hm.flat_wptr rid hr, show flatWptrOff rid + 8 = flatWlenOff rid by cases rid <;> rfl,
      hm.flat_wlen rid hr]
    rfl
  refine
    { stack_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .stack (by decide))
      input_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .input (by decide))
      heap_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .heap (by decide))
      stack_at := flat .stack (by decide)
      input_at := flat .input (by decide)
      heap_at := flat .heap (by decide)
      table_at := ?_
      table_len := ?_
      sorted := fun j k hj hk hjk => by
        rw [rawTable_get, rawTable_get]; exact raw_sorted hm hjk (by rwa [hlen] at hk)
      entries := fun k hk => ?_ }
  · refine (pair 0x108).trans ?_
    rw [hm.ext_ptr, hm.ext_count, hlen]
  · have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    rw [hlen]; omega
  · have hk' : k < m.extRegions.size := by omega
    obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at k hk'
    have he : (rawTable L m.extRegions.size)[k] = rawEntry L k := rawTable_get hk
    rw [he]
    refine ⟨⟨?_, h3⟩, h4⟩
    rw [read16_split, h1, h2]
    rfl

/-! ## The region tables in terms of the guest memory -/

/-- `W` gives the context words that describe the flat regions of `m` under `L`. -/
structure CtxWords (ver : Version) (L : HostLayout) (m : GuestMem) (W : Nat → BitVec 64) : Prop where
  ptr    : ∀ rid, W (flatPtrOff rid) = L.flatPtr rid
  len    : ∀ rid, W (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  wptr   : ∀ rid, rid ≠ .rodata → W (flatWptrOff rid) = L.flatPtr rid
  wlen   : ∀ rid, rid ≠ .rodata → W (flatWlenOff rid) =
             BitVec.ofNat 64 (if (getRegion m rid).writable then (getRegion m rid).data.size else 0)
  rodata : ver.lowerRodataVaddr = false → W 0xA8 = m.rodata.vaddr.toBitVec

/-- Both region tables at `F` describe the flat regions of `m` under `L`. -/
def RegionTables (ver : Version) (L : HostLayout) (m : GuestMem) (F : Nat) (s : ArmState) : Prop :=
  ∃ W, CtxWords ver L m W ∧ Cells s ((tableItems ver).map (Item.cell W F)).reverse

/-- A rebuild from the current context describes the mapped guest memory. -/
theorem regionTables_of_fields (hm : GuestMapped ver env L m s) {W : Nat → BitVec 64} {F : Nat} {t : ArmState}
    (hW : ∀ o, o + 8 ≤ 0x118 → env.field64 s o = W o)
    (hc : Cells t ((tableItems ver).map (Item.cell W F)).reverse) : RegionTables ver L m F t := by
  refine ⟨W, ⟨fun rid => ?_, fun rid => ?_, fun rid hr => ?_, fun rid hr => ?_, fun hv => ?_⟩, hc⟩
  · rw [← hW _ (by cases rid <;> decide)]; exact hm.flat_ptr rid
  · rw [← hW _ (by cases rid <;> decide)]; exact hm.flat_len rid
  · rw [← hW _ (by cases rid <;> decide)]; exact hm.flat_wptr rid hr
  · rw [← hW _ (by cases rid <;> decide)]; exact hm.flat_wlen rid hr
  · have rv := hm.rodata_vaddr
    rw [hv, ite_eq_right (by decide)] at rv
    rw [← hW _ (by decide)]; exact rv

/-- The tables read 160 bytes. -/
theorem RegionTables.congr {F : Nat} {t : ArmState} (h : RegionTables ver L m F s)
    (hmem : ∀ x : BitVec 64, F ≤ x.toNat → x.toNat < F + 160 → t.mem x = s.mem x) : RegionTables ver L m F t := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W, hW, fun c hc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h c hc
  have hr : F ≤ c.lo ∧ c.lo + c.n ≤ F + 160 := by
    simp only [List.mem_reverse, List.mem_map] at hc
    obtain ⟨it, hit, rfl⟩ := hc
    have hok := (tableItems_ok ver it hit).1
    exact ⟨Nat.le_add_right _ _, show F + it.d + 16 ≤ F + 160 by omega⟩
  refine ⟨h1, h2, (read_congr (by omega) (fun k hk => ?_)).trans h3⟩
  have ha : (c.a + BitVec.ofNat 64 k).toNat = c.a.toNat + k := add_toNat (by omega)
  exact hmem _ (by omega) (by omega)

/-- The tables depend on the flat regions' pointers, sizes and access only. -/
theorem RegionTables.relayout {L' : HostLayout} {m' : GuestMem} {F : Nat} (h : RegionTables ver L m F s)
    (hp : L'.flatPtr = L.flatPtr)
    (hl : ∀ rid, (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧
      (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable) : RegionTables ver L' m' F s := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W, ⟨fun rid => ?_, fun rid => ?_, fun rid hr => ?_, fun rid hr => ?_, fun hv => ?_⟩, h⟩
  · rw [hp]; exact hW.ptr rid
  · rw [(hl rid).2.1]; exact hW.len rid
  · rw [hp]; exact hW.wptr rid hr
  · rw [(hl rid).2.1, (hl rid).2.2]; exact hW.wlen rid hr
  · have e : m'.rodata.vaddr = m.rodata.vaddr := (hl .rodata).1
    rw [e]; exact hW.rodata hv

/-! ## The guest side of the three ways out -/

/-- A store no flat view serves can only succeed in an ext region. -/
theorem ext_of_miss (hm : GuestMapped ver env L m s) {w : MemWidth} {v x : UInt64} {cfg : AgaveConfig}
    (hg : cfg.enableStackFrameGaps = false)
    (hmiss : serve [viewOf L m .stack, viewOf L m .input, viewOf L m .heap] v.toBitVec
      (BitVec.ofNat 64 w.bytes.toNat) = none)
    (hs : (m.storeWithCfg cfg w v x).isSome = true) : GuestExtStoreOk m v w.bytes.toNat := by
  have hn : (BitVec.ofNat 64 w.bytes.toNat).toNat = w.bytes.toNat := width_toNat w
  have hpos : 1 ≤ (BitVec.ofNat 64 w.bytes.toNat).toNat := by rw [hn]; exact (memWidth_bytes_pos w).1
  refine ((store_isSome_iff (GuestMapped.regions hm) hg w v x).mp hs).resolve_left ?_
  rintro ⟨rid, hr, hw, hin⟩
  have hv := (inView_iff hm hr hpos).mpr ⟨hw, by rw [hn]; exact hin⟩
  unfold serve at hmiss
  rw [List.find?_eq_none] at hmiss
  cases rid with
  | rodata => exact absurd rfl hr
  | stack => exact hmiss (viewOf L m .stack) (by simp) (decide_eq_true hv)
  | input => exact hmiss (viewOf L m .input) (by simp) (decide_eq_true hv)
  | heap => exact hmiss (viewOf L m .heap) (by simp) (decide_eq_true hv)

/-- A store whose last byte wraps around the address space is refused by the guest. -/
theorem store_wrap (hm : GuestMapped ver env L m s) {w : MemWidth} {v : UInt64}
    (hv : 2 ^ 64 ≤ v.toNat + (w.bytes.toNat - 1)) (cfg : AgaveConfig) (x : UInt64)
    (hg : cfg.enableStackFrameGaps = false) : m.storeWithCfg cfg w v x = none := by
  have hpos := (memWidth_bytes_pos w).1
  cases hst : m.storeWithCfg cfg w v x with
  | none => rfl
  | some m' =>
    exfalso
    have hs := (store_isSome_iff (GuestMapped.regions hm) hg w v x).mp (by rw [hst]; rfl)
    rcases hs with ⟨rid, hr, _, h1, h2⟩ | ⟨i, hi, _, h1, h2⟩
    · have hz := hm.flat_size rid hr
      rw [hm.flat_vaddr rid hr] at h1 h2
      have hb : (X64HostOracle.flatBase rid).toNat ≤ 4 * 2 ^ 32 := by cases rid <;> decide
      omega
    · have := hm.ext_nowrap i hi
      omega

/-- The host address of a served store is not 0, the helper's "no region" answer. -/
theorem writesTo_ne_zero (hm : GuestMapped ver env L m s) {v : UInt64} {w : MemWidth} {h : BitVec 64}
    (hs : WritesTo L m v w h) : h ≠ 0#64 := by
  have hpos := (memWidth_bytes_pos w).1
  have key : ∀ (sp : HostSpan) (o : Nat), L.Owns m sp → o < sp.len → sp.base + BitVec.ofNat 64 o ≠ 0#64 := by
    intro sp o ho hlt hz
    have hc := hm.owned_canon sp ho
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    have hz := congrArg BitVec.toNat hz
    rw [add_toNat (by omega)] at hz
    refine hm.owned_nonnull sp ho (by omega) (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hz
    show sp.base.toNat = 0
    omega
  cases hs with
  | flat rid _ _ hin hh _ =>
    rw [hh]; have := hin.2
    exact key _ _ (.flat rid) (by show _ < (getRegion m rid).data.size; omega)
  | ext i hi _ _ hlen _ hh _ =>
    rw [hh]; rw [ext_vm hm hi] at hlen
    exact key _ _ (.ext i hi) (by show _ < (L.ext i).len.toNat; omega)

/-- With an entry that takes the store directly, the search hits. -/
theorem storeAll_of_storeHit (hm : GuestMapped ver env L m s) {v : UInt64} {w : MemWidth}
    (hs : L.StoreHit m v w.bytes.toNat) (l : List Entry) :
    ∃ h, storeAll l (rawTable L m.extRegions.size) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) = .hit h := by
  have hn : (BitVec.ofNat 64 w.bytes.toNat).toNat = w.bytes.toNat := width_toNat w
  unfold storeAll
  cases serve l v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) with
  | some e => exact ⟨_, rfl⟩
  | none => exact find_of_storeHit hm (by rw [hn]; exact (memWidth_bytes_pos w).1) (by rw [hn]; exact hs)

/-! ## The words -/

/-- Save six registers and clear the attempt counter. -/
def storeEnterWords : List (BitVec 32) :=
  [encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2)),
   encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)),
   encodeStp64Pre 21#5 22#5 31#5 (BitVec.ofInt 7 (-2)), encodeMovz64 21#5 0#16 0#2]

/-- The failure exit: fault kind, a zero result and the guest address, then leave. -/
def storeMissWords : List (BitVec 32) :=
  [encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindStoreAv.toNat) 0#2, encodeMovz64 xTmp1 0#16 0#2,
   encodeMovReg64 xTmp3 xWin0]

/-- Restore the six registers and return. -/
def storeLeaveWords : List (BitVec 32) :=
  [encodeLdp64Post 21#5 22#5 31#5 2#7, encodeLdp64Post xCallDepth xFrameTop 31#5 2#7,
   encodeLdp64Post xWin0 xWin1 31#5 2#7, encodeRet 30#5]

/-- The store helper without stack-frame gaps. -/
def storeHelperWords (ver : Version) : List (BitVec 32) :=
  storeEnterWords ++ (guardWords 64 ++ (storeLookupWords ++ (storeMissWords ++ (storeLeaveWords ++
    (storeLeaveWords ++ cowWords ver)))))

/-- The state between the pushes and the pops of a call entered at `s`. The bytes from the caller's
    stack pointer up are the caller's, except the region tables at `F`. -/
structure InStore (env : HostEnv) (F : Nat) (s u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  sp      : r (.GPR 31#5) u = r (.GPR 31#5) s - 48#64
  regs    : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) u = r (.GPR (sbpfGpr k.val)) s
  ctx     : r (.GPR xCtx) u = r (.GPR xCtx) s
  link    : r (.GPR 30#5) u = r (.GPR 30#5) s
  cu      : r (.GPR xCu) u = r (.GPR xCu) s
  high    : ∀ rn : BitVec 5, 22 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u = r (.GPR rn) s
  low     : read_mem_bytes 16 (r (.GPR 31#5) s - 48#64) u =
              (r (.GPR 22#5) s ++ r (.GPR 21#5) s).cast (by decide)
  mid     : read_mem_bytes 16 (r (.GPR 31#5) s - 32#64) u =
              (r (.GPR xFrameTop) s ++ r (.GPR xCallDepth) s).cast (by decide)
  top     : read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) u =
              (r (.GPR xWin1) s ++ r (.GPR xWin0) s).cast (by decide)
  above   : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
              x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < F ∨ F + 160 ≤ x.toNat) → u.mem x = s.mem x
  held    : r (.GPR xCtx) s = env.ctx → RegsHeld env s u

/-- The helper returned from the call entered at `s`: to `x30`, with the stack pointer and every
    register but `x13`, `x14`, `x15` and the platform register `x18` as they were, and with the
    caller's stack unchanged outside the region tables. -/
structure StoreReturned (env : HostEnv) (F : Nat) (s t : ArmState) : Prop where
  pc      : r .PC t = r (.GPR 30#5) s
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 → r (.GPR rn) t = r (.GPR rn) s
  above   : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
              x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < F ∨ F + 160 ≤ x.toNat) → t.mem x = s.mem x
  held    : r (.GPR xCtx) s = env.ctx → RegsHeld env s t

theorem InStore.run {base : BitVec 64} {mk : UInt32} {F i : Nat} {s u t : ArmState} (h : InStore env F s u)
    (c : Cur base mk u i t) (hk : ((mk &&& allMask) == mk) = true) : InStore env F s t := by
  have cw : Cur base allMask u i t := c.widen hk
  have hmem : t.mem = u.mem := cw.frame.mem_eq_of_pure
  have rd : ∀ a, read_mem_bytes 16 a t = read_mem_bytes 16 a u :=
    fun a => read_congr (by decide) (fun k _ => congrFun hmem _)
  have g : ∀ k : Fin 11, ((allMask &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
  have hh : ∀ y : Fin 32, 22 ≤ y.val → y.val ≤ 29 → ((allMask &&& regBit y.val) == 0) = true := by decide
  exact ⟨cw.frame.err, cw.frame.prog.trans h.program, cw.frame.sp.trans h.sp,
    fun k => (cw.frame.gpr _ (g k)).trans (h.regs k), (cw.frame.gpr _ (by decide)).trans h.ctx,
    (cw.frame.gpr _ (by decide)).trans h.link, (cw.frame.gpr _ (by decide)).trans h.cu,
    fun rn h1 h2 => (cw.frame.gpr rn (hh rn.toFin h1 h2)).trans (h.high rn h1 h2),
    (rd _).trans h.low, (rd _).trans h.mid, (rd _).trans h.top,
    fun x h1 h2 h3 => (congrFun hmem x).trans (h.above x h1 h2 h3), fun hx x h1 h2 => (congrFun hmem x).trans (h.held hx x h1 h2)⟩

theorem sp_sub {s : ArmState} (n : Nat) (h : n ≤ (r (.GPR 31#5) s).toNat) :
    (r (.GPR 31#5) s - BitVec.ofNat 64 n).toNat = (r (.GPR 31#5) s).toNat - n := by
  have := (r (.GPR 31#5) s).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The host callback keeps the saved registers: they lie above the stack pointer it was called with. -/
theorem InStore.cow {F S : Nat} {v : UInt64} {s u t : ArmState} (h : InStore env F s u)
    (hS : S = (r (.GPR 31#5) s).toNat - 48) (room : 48 ≤ (r (.GPR 31#5) s).toNat)
    (hF : (r (.GPR 31#5) s).toNat ≤ F) (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hx : r (.GPR xCtx) s = env.ctx) (c : CowKept env u S F v t) : InStore env F s t := by
  have hlt := (r (.GPR 31#5) s).isLt
  have rd : ∀ n : Nat, 16 ≤ n → n ≤ 48 → read_mem_bytes 16 (r (.GPR 31#5) s - BitVec.ofNat 64 n) t =
      read_mem_bytes 16 (r (.GPR 31#5) s - BitVec.ofNat 64 n) u := by
    intro n h1 h2
    have hs := sp_sub (s := s) n (by omega)
    refine read_congr (by decide) (fun k hk => c.above _ ?_ ?_ ?_) <;> rw [add_toNat (by omega), hs] <;> omega
  exact ⟨c.err, c.prog.trans h.program, c.sp.trans h.sp, fun k => (c.regs k).trans (h.regs k), c.ctx.trans hx.symm,
    c.link.trans h.link, c.cu.trans h.cu, fun rn h1 h2 => (c.high rn h1 h2).trans (h.high rn h1 h2),
    (rd 48 (by omega) (by omega)).trans h.low, (rd 32 (by omega) (by omega)).trans h.mid,
    (rd 16 (by omega) (by omega)).trans h.top,
    fun x h1 h2 h3 => (c.above x (by omega) h2 h3).trans (h.above x h1 h2 h3),
    fun hx x h1 h2 => (c.held x h1 h2).trans (h.held hx x h1 h2)⟩

theorem sub_ofInt {x : BitVec 64} (k : Nat) (hk : k ≤ 3) :
    x - BitVec.ofNat 64 (16 * k) = x + BitVec.ofInt 64 (16 * -(k : Int)) := by
  rw [BitVec.sub_eq_add_neg]
  congr 1
  have : ∀ j : Fin 4, -BitVec.ofNat 64 (16 * j.val) = BitVec.ofInt 64 (16 * -(j.val : Int)) := by decide
  exact this ⟨k, by omega⟩

/-- The entry: three pushes and the cleared counter. -/
theorem storeEnter (base : BitVec 64) (j F : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) (hsp : CheckSPAlignment s) (hw : HasWords base j s storeEnterWords)
    (room : 48 ≤ (r (.GPR 31#5) s).toNat) (off : ∀ x : BitVec 64, env.ctx.toNat ≤ x.toNat → x.toNat < env.ctx.toNat + 0x58 → ¬ Below48 (r (.GPR 31#5) s) x) :
    ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (j + 4) ∧ InStore env F s t ∧
      r (.GPR 21#5) t = 0#64 ∧ r (.GPR xTmp1) t = r (.GPR xTmp1) s ∧ r (.GPR xTmp2) t = r (.GPR xTmp2) s ∧
      ∀ x : BitVec 64, ¬ Below48 (r (.GPR 31#5) s) x → t.mem x = s.mem x := by
  have hlt := (r (.GPR 31#5) s).isLt
  have n16 := sp_sub (s := s) 16 (by omega)
  have n32 := sp_sub (s := s) 32 (by omega)
  have n48 := sp_sub (s := s) 48 (by omega)
  have down : ∀ x : BitVec 64, x - 16#64 - 16#64 = x - 32#64 ∧ x - 32#64 - 16#64 = x - 48#64 := by
    intro x; constructor <;> rw [BitVec.sub_sub] <;> rfl
  obtain ⟨t1, r1, p1, e1, g1, s1, o1, m1⟩ := push base j xWin0 xWin1 (by decide) (by decide) s hpc herr
    hsp (hw 0 (by decide))
  obtain ⟨t2, r2, p2, e2, g2, s2, o2, m2⟩ := push base (j + 1) xCallDepth xFrameTop (by decide) (by decide)
    t1 p1 e1 (aligned_sub s hsp t1 (-1) (s1.trans (sub_ofInt 1 (by decide)))) (fetch_prog g1 (hw 1 (by decide)))
  rw [s1, (down _).1] at s2 m2
  obtain ⟨t3, r3, p3, e3, g3, s3, o3, m3⟩ := push base (j + 2) 21#5 22#5 (by decide) (by decide)
    t2 p2 e2 (aligned_sub s hsp t2 (-2) (s2.trans (sub_ofInt 2 (by decide))))
    (fetch_prog (g2.trans g1) (hw 2 (by decide)))
  rw [s2, (down _).2] at s3 m3
  have pr3 : t3.program = s.program := g3.trans (g2.trans g1)
  obtain ⟨t4, c4, g4, _, v4⟩ := (Cur.start p3 e3).step (j := j + 4)
    (stepSpec_movz64 _ (wordAddr base (j + 3)) 21#5 0#16 0#2 (by decide))
    ⟨p3, fetch_prog pr3 (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [o1 _ (by decide), o1 _ (by decide)] at m2
  rw [o2 _ (by decide), o2 _ (by decide), o1 _ (by decide), o1 _ (by decide)] at m3
  have m4 : t4.mem = t3.mem := g4.mem_eq_of_pure
  have old : ∀ rn, rn ≠ 31#5 → rn ≠ 21#5 → r (.GPR rn) t4 = r (.GPR rn) s := fun rn h1 h2 =>
    (g4.gpr rn (regBit_disj_of_ne (a := 21#5) (b := rn) (Ne.symm h2))).trans
      ((o3 rn h1).trans ((o2 rn h1).trans (o1 rn h1)))
  have out : ∀ x : BitVec 64, x.toNat < (r (.GPR 31#5) s).toNat - 48 ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat →
      t4.mem x = s.mem x := fun x hx =>
    (congrFun m4 x).trans ((congrFun m3 x).trans ((mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48]; omega)).trans
      ((congrFun m2 x).trans ((mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32]; omega)).trans
        ((congrFun m1 x).trans (mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)))))))
  have a16 : ∀ k, k < 16 → (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 16 + k :=
    fun k hk => (add_toNat (by rw [n16]; omega)).trans (by rw [n16])
  have a32 : ∀ k, k < 16 → (r (.GPR 31#5) s - 32#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 32 + k :=
    fun k hk => (add_toNat (by rw [n32]; omega)).trans (by rw [n32])
  have gm : ∀ k : Fin 11, sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 21#5 := by decide
  obtain ⟨kc, rc⟩ := c4.run
  refine ⟨_, t4, (StepN.succ r1 (.succ r2 (.succ r3 (.zero _)))).trans rc, c4.pc,
    ⟨c4.frame.err, c4.frame.prog.trans pr3, c4.frame.sp.trans s3, fun k => old _ (gm k).1 (gm k).2,
      old _ (by decide) (by decide), old _ (by decide) (by decide), old _ (by decide) (by decide),
      fun rn h1 h2 => old rn (by rintro rfl; revert h2; decide) (by rintro rfl; revert h1; decide), ?_, ?_, ?_,
      fun x h1 _ _ => out x (.inr h1), fun _ x h1 h2 => out x (by have := off x h1 h2; unfold Below48 at this; omega)⟩,
    v4.trans (by decide), old _ (by decide) (by decide), old _ (by decide) (by decide),
    fun x hx => out x (by unfold Below48 at hx; omega)⟩
  · rw [read_congr (by decide) (fun k _ => (congrFun m4 _).trans (congrFun m3 _))]
    exact read16_write16_same _ _ _ (by rw [n48]; omega)
  · rw [read_congr (s := t2) (by decide) (fun k hk => (congrFun m4 _).trans ((congrFun m3 _).trans
        (mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48, a32 k hk]; omega)))),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n32]; omega)
  · rw [read_congr (s := t2) (by decide) (fun k hk => (congrFun m4 _).trans ((congrFun m3 _).trans
        (mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48, a16 k hk]; omega)))),
      read_congr (s := t1) (by decide) (fun k hk => (congrFun m2 _).trans
        (mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32, a16 k hk]; omega))),
      read_congr (by decide) (fun k _ => congrFun m1 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)

/-- The four leaving words. They write no memory. -/
theorem storeLeave (base : BitVec 64) (i F : Nat) {s u : ArmState} (h : InStore env F s u)
    (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s) (hw : HasWords base i s storeLeaveWords) :
    ∃ k t, StepN arm64HostMachine k u t ∧ StoreReturned env F s t ∧ t.mem = u.mem ∧
      r (.GPR xTmp1) t = r (.GPR xTmp1) u ∧ r (.GPR xTmp3) t = r (.GPR xTmp3) u := by
  have up : ∀ x : BitVec 64, x - 48#64 + 16#64 = x - 32#64 ∧ x - 32#64 + 16#64 = x - 16#64 ∧ x - 16#64 + 16#64 = x := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
  obtain ⟨t1, r1, p1, e1, g1, s1, a1, b1, o1, m1⟩ := pop base i 21#5 22#5 (by decide) (by decide) (by decide) u hpc
    h.err (aligned_sub s hsp u (-3) (h.sp.trans (sub_ofInt 3 (by decide)))) (fetch_prog h.program (hw 0 (by decide)))
    (by rw [h.sp]; exact h.low)
  rw [h.sp, (up _).1] at s1
  obtain ⟨t2, r2, p2, e2, g2, s2, a2, b2, o2, m2⟩ := pop base (i + 1) xCallDepth xFrameTop (by decide) (by decide)
    (by decide) t1 p1 e1 (aligned_sub s hsp t1 (-2) (s1.trans (sub_ofInt 2 (by decide))))
    (fetch_prog (g1.trans h.program) (hw 1 (by decide)))
    (by rw [s1, read_congr (by decide) (fun k _ => congrFun m1 _)]; exact h.mid)
  rw [s1, (up _).2.1] at s2
  obtain ⟨t3, r3, p3, e3, g3, s3, a3, b3, o3, m3⟩ := pop base (i + 2) xWin0 xWin1 (by decide) (by decide)
    (by decide) t2 p2 e2 (aligned_sub s hsp t2 (-1) (s2.trans (sub_ofInt 1 (by decide))))
    (fetch_prog (g2.trans (g1.trans h.program)) (hw 2 (by decide)))
    (by rw [s2, read_congr (by decide) (fun k _ => (congrFun m2 _).trans (congrFun m1 _))]; exact h.top)
  rw [s2, (up _).2.2] at s3
  have pr3 : t3.program = s.program := g3.trans (g2.trans (g1.trans h.program))
  obtain ⟨hf, pc⟩ := (stepSpec_ret defaultZoneMap _ 30#5).sound t3 e3 ⟨p3, fetch_prog pr3 (hw 3 (by decide))⟩
  have all : ∀ rn, r (.GPR rn) (runSteps stepi_arm64_ext 1 t3) = r (.GPR rn) t3 := fun rn => hf.gpr rn (by simp)
  have keep : ∀ rn, rn ∉ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5)) →
      r (.GPR rn) t3 = r (.GPR rn) u := by
    intro rn hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := hn
    exact (o3 rn n0 n5 n6).trans ((o2 rn n0 n3 n4).trans (o1 rn n0 n1 n2))
  have hmem : (runSteps stepi_arm64_ext 1 t3).mem = u.mem := hf.mem_eq_of_pure.trans (m3.trans (m2.trans m1))
  refine ⟨4, runSteps stepi_arm64_ext 1 t3, .succ r1 (.succ r2 (.succ r3 (.succ rfl (.zero _)))),
    ⟨?_, hf.err, hf.prog.trans pr3, fun rn n1 n2 n3 n4 => ?_, fun x h1 h2 h3 => (congrFun hmem x).trans (h.above x h1 h2 h3),
      fun hx x h1 h2 => (congrFun hmem x).trans (h.held hx x h1 h2)⟩,
    hmem, (all _).trans (keep _ (by decide)), (all _).trans (keep _ (by decide))⟩
  · rw [pc, keep _ (by decide)]; exact h.link
  rw [all]
  have key : ∀ f : Fin 32, BitVec.ofFin f ∈ ([xTmp1, xTmp2, xTmp3, 18#5] : List (BitVec 5)) ∨
      BitVec.ofFin f ∈ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5)) ∨
      BitVec.ofFin f ∈ ([xCtx, xCu, 30#5] : List (BitVec 5)) ∨ (∃ k : Fin 11, BitVec.ofFin f = sbpfGpr k.val) ∨
      (22 ≤ f.val ∧ f.val ≤ 29) := by decide
  by_cases hin : rn ∈ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s3
    · exact (o3 _ (by decide) (by decide) (by decide)).trans ((o2 _ (by decide) (by decide) (by decide)).trans a1)
    · exact (o3 _ (by decide) (by decide) (by decide)).trans ((o2 _ (by decide) (by decide) (by decide)).trans b1)
    · exact (o3 _ (by decide) (by decide) (by decide)).trans a2
    · exact (o3 _ (by decide) (by decide) (by decide)).trans b2
    · exact a3
    · exact b3
  · rw [keep rn hin]
    rcases key rn.toFin with hc | hc | hc | ⟨k, hc⟩ | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc | hc
      · exact absurd hc n1
      · exact absurd hc n2
      · exact absurd hc n3
      · exact absurd hc n4
    · exact absurd hc hin
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc
      · have hc : rn = xCtx := hc
        rw [hc]; exact h.ctx
      · have hc : rn = xCu := hc
        rw [hc]; exact h.cu
      · have hc : rn = 30#5 := hc
        rw [hc]; exact h.link
    · have hc : rn = sbpfGpr k.val := hc
      rw [hc]; exact h.regs k
    · exact h.high rn hc.1 hc.2

#trjitt_verify_axioms InStore.cow
#trjitt_verify_axioms storeEnter
#trjitt_verify_axioms storeLeave
#trjitt_verify_axioms storeTables_of_mapped
#trjitt_verify_axioms regionTables_of_fields
#trjitt_verify_axioms ext_of_miss
#trjitt_verify_axioms store_wrap
#trjitt_verify_axioms writesTo_ne_zero

end Trjitt.Backend.Arm64SlowMem
