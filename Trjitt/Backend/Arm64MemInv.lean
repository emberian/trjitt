import Trjitt.Backend.Arm64StxSlot

/-!
# The ARM64 invariant with general memory

`MemInv` is what every block boundary maintains when slots may touch any guest region:
`Arm64Rel.Inv` (call depth, frame pointers, saved caller frames), the full guest-memory mapping
including the ext regions, the region tables, a usable trampoline, and the placement of the native
stack. `memInv_quiet`, `memInv_slowLoaded` and `memInv_stored` show that register-only slots, slow
loads and slow stores preserve it.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide flatPtrOff flatLenOff)

/-- Host facts of one activation that no slot changes: the arena describes the flat regions of the
    layout, and the native stack holds the frame base with room for every active call. -/
structure Site (arena : NativeArena) (env : HostEnv) (fb : BitVec 64) : Prop where
  ctx     : arena.ctxBase = env.ctx
  wf      : EnvWf env
  aligned : Aligned fb 4
  -- the callers' saved registers lie below `fb`, and the 160 bytes of the region tables above it
  top     : fb.toNat + 160 ≤ env.stack.base.toNat + env.stack.len

/-- The invariant of a block boundary with general memory. -/
structure MemInv (ver : Version) (arena : NativeArena) (env : HostEnv) (fixed calls : Bool)
    (fb : BitVec 64) (ret : Stk) (st : PackedIrState) (s : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  inv    : Arm64Rel.Inv arena fixed calls fb ret st s
  site   : Site arena env fb
  -- 16 bytes for the slot's own push or a replay's stub, 16 for the cold stepper's, 48 for the store helper's and 112 for its host call
  room   : env.stack.base.toNat + 192 + ret.off st.vm.frames.size ≤ fb.toNat
  mapped : ∃ L : HostLayout, (∀ rid, L.flatPtr rid = arena.regionPtr rid) ∧
             HostMem ver env L st.vm.mem fb.toNat s

variable {ver : Version} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool}
  {fb : BitVec 64} {ret : Stk} {st st' : PackedIrState} {s t : ArmState}

theorem MemInv.sp_toNat (h : MemInv ver arena env fixed calls fb ret st s) :
    (r (.GPR 31#5) s).toNat = fb.toNat - ret.off st.vm.frames.size := by
  have hr := h.room
  have hf := fb.isLt
  have hmod : ret.off st.vm.frames.size % 2 ^ 64 = ret.off st.vm.frames.size := Nat.mod_eq_of_lt (by omega)
  rw [h.inv.sp, BitVec.toNat_sub, BitVec.toNat_ofNat, hmod]
  omega

theorem MemInv.stackRoom (h : MemInv ver arena env fixed calls fb ret st s) :
    env.stack.base.toNat + 192 ≤ (r (.GPR 31#5) s).toNat ∧ (r (.GPR 31#5) s).toNat ≤ fb.toNat := by
  have hr := h.room
  have ht := h.site.top
  rw [h.sp_toNat]
  omega

theorem MemInv.spAligned (h : MemInv ver arena env fixed calls fb ret st s) : CheckSPAlignment s := by
  have ha := aligned4_add_mul16 fb (-((ret.off st.vm.frames.size / 16 : Nat) : Int)) h.site.aligned
  refine CheckSPAlignment_of_r_sp_aligned ?_ ha
  rw [h.inv.sp, BitVec.sub_eq_add_neg]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]
  congr 2
  have := ret.off_mod st.vm.frames.size
  omega

/-- A `Quiet` slot preserves the invariant. -/
theorem memInv_quiet (hq : Quiet st s st' t) (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  obtain ⟨hf, hm, hfr, _⟩ := id hq
  obtain ⟨L, hp, hg⟩ := h.mapped
  have hmem : t.mem = s.mem := hf.mem_eq_of_pure
  refine ⟨inv_quiet arena fixed calls fb ret st s st' t hq h.inv, h.site, by rw [hfr]; exact h.room,
    L, hp, ?_⟩
  rw [hm]
  exact hg.congr h.site.wf hmem

/-- Host code that writes no register the invariant reads, and memory only in the 64 bytes below `sp` and in the remembered
    ext-region index, preserves the invariant: those bytes lie below every saved caller frame, and the index is not a field it reads. -/
theorem memInv_low64 (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames) (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s)
    (kept : ∀ a, ¬ Below64 (r (.GPR 31#5) s) a → ¬ Hint env.ctx a → t.mem a = s.mem a) (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  obtain ⟨L, hp, hg, htab, htr⟩ := h.mapped
  have hsr := h.stackRoom
  have htp := h.site.top
  have hx0 : r (.GPR xCtx) s = env.ctx := h.inv.ctx.1.trans h.site.ctx
  have hcs := h.site.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have hg' := mapped_below64 hg h.site.wf ⟨by omega, by omega⟩ kept
  have hsp := h.sp_toNat
  have hroom := h.room
  have hfb := fb.isLt
  -- every byte of the native stack at or above the stack pointer
  have hst := h.site.wf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hst
  have up : ∀ (a : BitVec 64) (n : Nat), n < 2 ^ 64 → (r (.GPR 31#5) s).toNat ≤ a.toNat →
      a.toNat + n ≤ env.stack.base.toNat + env.stack.len → read_mem_bytes n a t = read_mem_bytes n a s := by
    intro a n hn h1 h2
    refine read_congr hn (fun k hkn => kept _ ?_ ?_)
    · unfold Below64; rw [add_toNat (by omega)]; omega
    · unfold Hint; rw [add_toNat (by omega)]; omega
  -- the context's fields behind the exit code
  have ctxm : ∀ d, 0x64 ≤ d → d < 0x118 → t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) := by
    intro d h1 h2
    refine kept _ ?_ ?_
    · unfold Below64; rw [h.site.wf.ctx_add (by omega)]; omega
    · unfold Hint; rw [h.site.wf.ctx_add (by omega)]; omega
  have hctx : ∀ d, 0x64 ≤ d → d + 8 ≤ 0x118 →
      read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 d) s := by
    intro d hd hd8
    refine read_congr (by decide) (fun k hkn => ?_)
    rw [h.site.ctx, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctxm _ (by omega) (by omega)
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st.vm.mem rid) t := by
    intro rid k hkn
    have := hg'.flat_sync rid k hkn
    rwa [hp rid] at this
  have slot : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd8
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    have ha := frameAt_nat (k := ret) (fb := fb) (j := j) (by omega)
    have hn : (frameAt ret fb j + BitVec.ofNat 64 d).toNat = (frameAt ret fb j).toNat + d := add_toNat (by omega)
    exact up _ 8 (by decide) (by omega) (by omega)
  obtain ⟨hc, hgm, hdepth, htop, hfp, hsp', hchain⟩ := h.inv
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  obtain ⟨g1, g2, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hgm
  have inv' : Arm64Rel.Inv arena fixed calls fb ret st' t := by
    unfold Arm64Rel.Inv
    rw [hm, hfr, h10]
    refine ⟨⟨(reg 0#5 (by decide)).trans c0, (hctx 104 (by omega) (by omega)).trans c1, (hctx 112 (by omega) (by omega)).trans c2,
        (hctx 120 (by omega) (by omega)).trans c3, (hctx 128 (by omega) (by omega)).trans c4, (hctx 136 (by omega) (by omega)).trans c5,
        (hctx 144 (by omega) (by omega)).trans c6, (hctx 152 (by omega) (by omega)).trans c7, (hctx 160 (by omega) (by omega)).trans c8⟩,
      ⟨g1, g2, hsync .rodata, g4, g5, hsync .stack, g7, g8, hsync .heap, g10, g11, hsync .input⟩,
      fun hcl => (reg xCallDepth (by decide)).trans (hdepth hcl), (reg xFrameTop (by decide)).trans htop,
      (reg 29#5 (by decide)).trans hfp, (reg 31#5 (by decide)).trans hsp', hchain.congr slot (fun _ => reg 30#5 (by decide)) fun _ => rfl⟩
  refine ⟨inv', h.site, by rw [hfr]; exact h.room, L, hp, ?_⟩
  rw [hm]
  exact ⟨hg', htab.congr (fun x h1 _ => kept x (by unfold Below64; omega) (by unfold Hint; omega)),
    htr.congr h.site.wf (fun x hx => by
      have := h.site.wf.ready_apart hx
      exact kept x (by unfold Below64; omega) (by unfold Hint; omega))⟩

theorem memInv_low (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames) (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s)
    (kept : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → ¬ Hint env.ctx a → t.mem a = s.mem a) (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t :=
  memInv_low64 hm hfr h10 reg (fun a h64 hh => kept a (fun h48 => h64 ⟨by unfold Below48 at h48; omega, h48.2⟩) hh) h

/-- **A slow load preserves the invariant.** -/
theorem memInv_slowLoaded {dst : Reg} (hd : dst.toNat < 10)
    (hq : SlowLoaded (gprOf dst) st s st' t) (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  obtain ⟨hk, hm, hfr, h10⟩ := hq
  have hx0 : r (.GPR xCtx) s = env.ctx := h.inv.ctx.1.trans h.site.ctx
  refine memInv_low64 hm hfr h10 (fun rn hrn => ?_) (hx0 ▸ hk.mem) h
  have key : ∀ d : Fin 10, ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
      x ≠ xTmp1 ∧ x ≠ xTmp2 ∧ x ≠ xTmp3 ∧ x ≠ sbpfGpr d.val := by decide
  obtain ⟨n1, n2, n3, n4⟩ := key ⟨dst.toNat, hd⟩ rn hrn
  exact hk.gpr rn n1 n2 n3 (fun he => n4 (by injection he))

/-- **A slow store preserves the invariant.** The host callback may move ext regions, and the helper may
    refill the region tables; saved caller frames and the flat regions stay. -/
theorem memInv_stored {L : HostLayout} (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid)
    (hq : StoreEff ver env L fb.toNat st s st' t) (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  obtain ⟨hk, hfr, h10, hlay, L', hp, hm'⟩ := hq
  have hsr := h.stackRoom
  have htp := h.site.top
  have hsp := h.sp_toNat
  have hroom := h.room
  have hfb := fb.isLt
  have hp' : ∀ rid, L'.flatPtr rid = arena.regionPtr rid := fun rid => by rw [hp]; exact hL rid
  have hg' := hm'.mapped
  have reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)) →
      r (.GPR rn) t = r (.GPR rn) s := by
    intro rn hrn
    have key : ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
        x ≠ xTmp1 ∧ x ≠ xTmp2 ∧ x ≠ xTmp3 ∧ x ≠ 18#5 := by decide
    obtain ⟨n1, n2, n3, n4⟩ := key rn hrn
    exact hk.gpr rn n1 n2 n3 n4
  have slot : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd8
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    have ha := frameAt_nat (k := ret) (fb := fb) (j := j) (by omega)
    refine read_congr (by decide) (fun k hkn => hk.above _ ?_ ?_ ?_) <;>
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)] <;> omega
  obtain ⟨hc, hgm, hdepth, htop, hfp, hsp', hchain⟩ := h.inv
  have lay : ∀ rid, (getRegion st'.vm.mem rid).data.size = arena.regionLen rid := fun rid =>
    (layout_flat hlay rid).2.1.trans (hgm.region_synced rid).1
  have ptr : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatPtrOff rid)) t = arena.regionPtr rid :=
    fun rid => by rw [h.site.ctx]; exact (hg'.flat_ptr rid).trans (hp' rid)
  have len : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatLenOff rid)) t =
      BitVec.ofNat 64 (arena.regionLen rid) := fun rid => by
    rw [h.site.ctx, ← lay rid]; exact hg'.flat_len rid
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st'.vm.mem rid) t := by
    intro rid k hkn
    have := hg'.flat_sync rid k hkn
    rwa [hp' rid] at this
  have wr : ∀ rid, (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable :=
    fun rid => (layout_flat hlay rid).2.2
  obtain ⟨_, g2, _, _, g5, _, _, g8, _, _, g11, _⟩ := hgm
  have inv' : Arm64Rel.Inv arena fixed calls fb ret st' t := by
    unfold Arm64Rel.Inv
    rw [hfr, h10]
    refine ⟨⟨(reg 0#5 (by decide)).trans hc.1, ptr .rodata, len .rodata, ptr .stack, len .stack, ptr .heap,
        len .heap, ptr .input, len .input⟩,
      ⟨lay .rodata, (wr .rodata).trans g2, hsync .rodata, lay .stack, (wr .stack).trans g5, hsync .stack,
        lay .heap, (wr .heap).trans g8, hsync .heap, lay .input, (wr .input).trans g11, hsync .input⟩,
      fun hcl => (reg xCallDepth (by decide)).trans (hdepth hcl), (reg xFrameTop (by decide)).trans htop,
      (reg 29#5 (by decide)).trans hfp, (reg 31#5 (by decide)).trans hsp', hchain.congr slot (fun _ => reg 30#5 (by decide)) fun _ => rfl⟩
  exact ⟨inv', h.site, by rw [hfr]; exact h.room, L', hp', hm'⟩

/-- **Host code with a lazy-read callback preserves `MemInv`**: guest memory, frames and `r10` are unchanged,
    registers read by the invariant stay, saved caller frames above `sp` (outside `[fb, fb+160)`) stay, and the
    new layout keeps the flat region pointers. -/
theorem memInv_oracle {L L' : HostLayout} (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid)
    (hp : L'.flatPtr = L.flatPtr) (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames)
    (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)) →
      r (.GPR rn) t = r (.GPR rn) s)
    (above : ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len →
      (a.toNat < fb.toNat ∨ fb.toNat + 160 ≤ a.toNat) → t.mem a = s.mem a)
    (hm' : HostMem ver env L' st.vm.mem fb.toNat t)
    (h : MemInv ver arena env fixed calls fb ret st s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  have hsr := h.stackRoom
  have htp := h.site.top
  have hsp := h.sp_toNat
  have hroom := h.room
  have hfb := fb.isLt
  have hp' : ∀ rid, L'.flatPtr rid = arena.regionPtr rid := fun rid => by rw [hp]; exact hL rid
  have hg' := hm'.mapped
  have slot : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd8
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    have ha := frameAt_nat (k := ret) (fb := fb) (j := j) (by omega)
    refine read_congr (by decide) (fun k hkn => above _ ?_ ?_ ?_) <;>
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)] <;> omega
  obtain ⟨hc, hgm, hdepth, htop, hfp, hsp', hchain⟩ := h.inv
  have lay : ∀ rid, (getRegion st'.vm.mem rid).data.size = arena.regionLen rid := fun rid => by
    rw [hm]; exact (hgm.region_synced rid).1
  have ptr : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatPtrOff rid)) t = arena.regionPtr rid :=
    fun rid => by rw [h.site.ctx]; exact (hg'.flat_ptr rid).trans (hp' rid)
  have len : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatLenOff rid)) t =
      BitVec.ofNat 64 (arena.regionLen rid) := fun rid => by
    rw [h.site.ctx, ← lay rid, hm]; exact hg'.flat_len rid
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st'.vm.mem rid) t := by
    intro rid k hkn
    rw [hm] at hkn ⊢
    have := hg'.flat_sync rid k hkn
    rwa [hp' rid] at this
  have wr : ∀ rid, (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable :=
    fun rid => by rw [hm]
  obtain ⟨_, g2, _, _, g5, _, _, g8, _, _, g11, _⟩ := hgm
  have inv' : Arm64Rel.Inv arena fixed calls fb ret st' t := by
    unfold Arm64Rel.Inv
    rw [hfr, h10]
    refine ⟨⟨(reg 0#5 (by decide)).trans hc.1, ptr .rodata, len .rodata, ptr .stack, len .stack, ptr .heap,
        len .heap, ptr .input, len .input⟩,
      ⟨lay .rodata, (wr .rodata).trans g2, hsync .rodata, lay .stack, (wr .stack).trans g5, hsync .stack,
        lay .heap, (wr .heap).trans g8, hsync .heap, lay .input, (wr .input).trans g11, hsync .input⟩,
      fun hcl => (reg xCallDepth (by decide)).trans (hdepth hcl), (reg xFrameTop (by decide)).trans htop,
      (reg 29#5 (by decide)).trans hfp, (reg 31#5 (by decide)).trans hsp', hchain.congr slot (fun _ => reg 30#5 (by decide)) fun _ => rfl⟩
  exact ⟨inv', h.site, by rw [hfr]; exact h.room, L', hp', hm ▸ hm'⟩

/-- The invariant gives a store slot everything but the host's promise and the helper's code. -/
theorem MemInv.storeHere {sys : SyscallHandler} {H : HostCallContract ver env sys} {base : BitVec 64} {J : Nat}
    (h : MemInv ver arena env fixed calls fb ret st s) (hs : ServesFaults H)
    (hw : HelperAt true base J s (storeHelperWords ver)) :
    ∃ L : HostLayout, (∀ rid, L.flatPtr rid = arena.regionPtr rid) ∧ StoreHere H L fb.toNat base J st.vm.mem s := by
  obtain ⟨L, hp, hm⟩ := h.mapped
  exact ⟨L, hp, hs, h.site.wf, hm, hw, h.inv.ctx.1.trans h.site.ctx, h.spAligned, congrArg BitVec.toNat h.inv.fp,
    Nat.le_trans (by omega) h.stackRoom.1, h.stackRoom.2, h.site.top⟩

/-- A slow store keeps `MemInv`, as an effect on slot steps. -/
theorem store_step_keeps {sys : SyscallHandler} {H : HostCallContract ver env sys} {base : BitVec 64}
    {img : ByteArray} {ir : PackedIrProg} {g : HostSide} {L : HostLayout} (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid)
    {n next i' : Nat} (h : OSlotStep H (StoreEff ver env L fb.toNat) base img ir st s g n next i')
    (hi : MemInv ver arena env fixed calls fb ret st s) :
    OSlotStep H (Keep (MemInv ver arena env fixed calls fb ret)) base img ir st s g n next i' := by
  obtain ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, memInv_stored hL h9 hi⟩

/-- A slow load keeps `MemInv`, as an effect on slot steps. -/
theorem ldx_step_keeps {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
    {dst : Reg} (hd : dst.toNat < 10) {n next i' : Nat}
    (h : SlotStep (SlowLoaded (gprOf dst)) base img ir sys st s n next i')
    (hi : MemInv ver arena env fixed calls fb ret st s) :
    SlotStep (Keep (MemInv ver arena env fixed calls fb ret)) base img ir sys st s n next i' := by
  obtain ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, memInv_slowLoaded hd h9 hi⟩

#trjitt_verify_axioms ldx_step_keeps
#trjitt_verify_axioms memInv_quiet
#trjitt_verify_axioms memInv_low
#trjitt_verify_axioms memInv_slowLoaded
#trjitt_verify_axioms memInv_stored
#trjitt_verify_axioms store_step_keeps
#trjitt_verify_axioms MemInv.storeHere

end Trjitt.Backend.Arm64SlowMem
