import Trjitt.Backend.Arm64FaultPath
import Trjitt.Backend.Arm64Relocation
import Trjitt.Backend.Arm64MemInv

/-!
# The ARM64 caller frame

`push_host` runs `emitCallPushToBuf` for every version and configuration: the depth test, the
64-byte frame, the depth counter and the frame-pointer bump. `memInv_push` and `memInv_pop` say that
pushing a frame and popping it keep the block-boundary invariant, whatever the call depth.
-/

namespace Trjitt.Backend.Arm64Call
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr)

variable {ver : Version} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool}
  {fb : BitVec 64} {ret : Stk} {st st' : PackedIrState} {s t : ArmState}

/-- What the push leaves: the frame's 64 bytes hold the caller's `r6..r10`, frame pointer and link,
    and nothing else in memory changed. -/
structure Pushed (s t : ArmState) : Prop where
  mem  : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t.mem a = s.mem a
  r6   : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64) t = r (.GPR (sbpfGpr 6)) s
  r7   : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 8#64) t = r (.GPR (sbpfGpr 7)) s
  r8   : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 16#64) t = r (.GPR (sbpfGpr 8)) s
  r9   : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 24#64) t = r (.GPR (sbpfGpr 9)) s
  r10  : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 32#64) t = r (.GPR (sbpfGpr 10)) s
  top  : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 40#64) t = r (.GPR xFrameTop) s
  link : read_mem_bytes 8 (r (.GPR 31#5) s - 64#64 + 48#64) t = r (.GPR 30#5) s

/-- A guest frame holds what the machine pushed. -/
structure FrameOf (st : PackedIrState) (cf : CallFrame) : Prop where
  r6  : cf.savedR6 = st.vm.getReg 6
  r7  : cf.savedR7 = st.vm.getReg 7
  r8  : cf.savedR8 = st.vm.getReg 8
  r9  : cf.savedR9 = st.vm.getReg 9
  r10 : cf.savedR10 = st.vm.getReg 10

/-- Memory outside `[lo, fb)` on the native stack is untouched, so everything the invariant reads
    there and off the stack survives. -/
theorem kept_reads (h : MemInv ver arena env fixed calls fb ret st s) {lo : Nat}
    (hlo : env.stack.base.toNat ≤ lo) {hi : Nat} (hh : hi ≤ fb.toNat)
    (hmem : ∀ a : BitVec 64, a.toNat < lo ∨ hi ≤ a.toNat → t.mem a = s.mem a) :
    (∀ d, d + 8 ≤ 0x118 → read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 d) s) ∧
    (∃ L : HostLayout, (∀ rid, L.flatPtr rid = arena.regionPtr rid) ∧ HostMem ver env L st.vm.mem fb.toNat t) := by
  obtain ⟨L, hp, hg, htab, htr⟩ := h.mapped
  have htp := h.site.top
  have hcs := h.site.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have ctxm : ∀ d, d < 0x118 → t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) := by
    intro d hd
    refine hmem _ ?_
    rw [h.site.wf.ctx_add (by omega)]
    omega
  refine ⟨fun d hd => read_congr (by decide) (fun k hk => ?_), L, hp, ?_, ?_, ?_⟩
  · rw [h.site.ctx, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctxm _ (by omega)
  · refine hg.frame (fun sp hsp a h1 h2 => hmem a ?_) (fun j hj => ctxm j (by omega))
    have hdj := (hg.owned_sep sp hsp).2
    unfold HostSpan.disjoint at hdj
    omega
  · exact htab.congr (fun x h1 _ => hmem x (by omega))
  · exact htr.congr h.site.wf (fun x hx => hmem x (by have := h.site.wf.ready_apart hx; omega))

theorem sp_frame (h : MemInv ver arena env fixed calls fb ret st s) :
    r (.GPR 31#5) s - BitVec.ofNat 64 (ret.span st.vm.frames.size) = frameAt ret fb st.vm.frames.size := by
  rw [h.inv.sp]
  unfold frameAt
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]; rfl

/-- The kind of the next frame is free. -/
theorem MemInv.mark (h : MemInv ver arena env fixed calls fb ret st s) (b : Bool) : MemInv ver arena env fixed calls fb (ret.mark st.vm.frames.size b) st s :=
  ⟨{ h.inv with sp := by rw [ret.off_mark _ _ _ (Nat.le_refl _)]; exact h.inv.sp, chain := h.inv.chain.mark b }, h.site,
    by rw [ret.off_mark _ _ _ (Nat.le_refl _)]; exact h.room, h.mapped⟩

/-- A frame of `span` bytes at `p` holds the caller's `r6..r10`, frame pointer and, at `lk`, its link. Nothing else in memory changed. -/
structure Framed (p : BitVec 64) (span lk : Nat) (s t : ArmState) : Prop where
  mem  : ∀ a : BitVec 64, a.toNat < p.toNat ∨ p.toNat + span ≤ a.toNat → t.mem a = s.mem a
  r6   : read_mem_bytes 8 p t = r (.GPR (sbpfGpr 6)) s
  r7   : read_mem_bytes 8 (p + 8#64) t = r (.GPR (sbpfGpr 7)) s
  r8   : read_mem_bytes 8 (p + 16#64) t = r (.GPR (sbpfGpr 8)) s
  r9   : read_mem_bytes 8 (p + 24#64) t = r (.GPR (sbpfGpr 9)) s
  r10  : read_mem_bytes 8 (p + 32#64) t = r (.GPR (sbpfGpr 10)) s
  top  : read_mem_bytes 8 (p + 40#64) t = r (.GPR xFrameTop) s
  link : read_mem_bytes 8 (p + BitVec.ofNat 64 lk) t = r (.GPR 30#5) s

/-- The frame compiled code pushes. -/
theorem Pushed.framed {n : Nat} (h : Pushed s t) (ho : ret.out n = false) (hsp : 64 ≤ (r (.GPR 31#5) s).toNat) :
    Framed (r (.GPR 31#5) s - BitVec.ofNat 64 (ret.span n)) (ret.span n) (ret.linkAt n) s t := by
  have e1 : ret.span n = 64 := by unfold Stk.span; rw [ho]; rfl
  have e2 : ret.linkAt n = 48 := by unfold Stk.linkAt; rw [ho]; rfl
  have ep : (r (.GPR 31#5) s - 64#64).toNat = (r (.GPR 31#5) s).toNat - 64 := by
    have := (r (.GPR 31#5) s).isLt
    rw [BitVec.toNat_sub, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
  rw [e1, e2]
  exact ⟨fun a ha => h.mem a (by rw [show BitVec.ofNat 64 64 = 64#64 from rfl, ep] at ha; omega), h.r6, h.r7, h.r8, h.r9, h.r10, h.top, h.link⟩

/-- **Pushing a frame keeps the invariant**, at every call depth. -/
theorem memInv_push (h : MemInv ver arena env fixed calls fb ret st s) {cf : CallFrame}
    (hP : Framed (r (.GPR 31#5) s - BitVec.ofNat 64 (ret.span st.vm.frames.size)) (ret.span st.vm.frames.size) (ret.linkAt st.vm.frames.size) s t)
    (hslot : ret.out st.vm.frames.size = true → read_mem_bytes 8 (r (.GPR 31#5) s - BitVec.ofNat 64 (ret.span st.vm.frames.size) + 72#64) t = BitVec.ofNat 64 cf.returnPc)
    (hb : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) s = (st.vm.getReg k.val.toUInt8).toBitVec)
    (hF : FrameOf st cf) (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames.push cf)
    (room : env.stack.base.toNat + 192 + ret.off (st.vm.frames.size + 1) ≤ fb.toNat)
    (hctx : r (.GPR 0#5) t = r (.GPR 0#5) s) (hfp : r (.GPR 29#5) t = r (.GPR 29#5) s)
    (hsp : r (.GPR 31#5) t = r (.GPR 31#5) s - BitVec.ofNat 64 (ret.span st.vm.frames.size))
    (hdep : r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 1#64)
    (htop : r (.GPR xFrameTop) t = hostFrameTop arena fixed (st'.vm.getReg 10))
    (hlink : r (.GPR 30#5) t = ret.addr st.vm.frames.size cf.returnPc) :
    MemInv ver arena env fixed calls fb ret st' t := by
  have hsn := h.sp_toNat
  have hf := fb.isLt
  have key := sp_frame h
  have hon : ret.off (st.vm.frames.size + 1) = ret.off st.vm.frames.size + ret.span st.vm.frames.size := rfl
  have at_n := frameAt_nat (k := ret) (fb := fb) (j := st.vm.frames.size) (by omega)
  rw [key] at hP hslot
  obtain ⟨hcr, hmap⟩ := kept_reads h (lo := (frameAt ret fb st.vm.frames.size).toNat) (hi := (r (.GPR 31#5) s).toNat)
    (by omega) (by omega) (fun a ha => hP.mem a (by omega))
  have old : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t = read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    have ha := frameAt_nat (k := ret) (fb := fb) (j := j) (by omega)
    refine read_congr (by decide) (fun k hk => hP.mem _ (.inr ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)]
    omega
  obtain ⟨hc, hgm, hdepth, _, hfp0, hsp0, hsaved, hl, hsl⟩ := h.inv
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  obtain ⟨g1, g2, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hgm
  obtain ⟨L, hp, hM⟩ := hmap
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st.vm.mem rid) t := by
    intro rid k hk
    have := hM.mapped.flat_sync rid k hk
    rwa [hp rid] at this
  have b := fun (k : Fin 11) => hb k
  refine ⟨?_, h.site, by rw [hfr, Array.size_push]; exact room, L, hp, by rw [hm]; exact hM⟩
  unfold Arm64Rel.Inv
  rw [hm, hfr]
  refine ⟨⟨hctx.trans c0, (hcr 104 (by omega)).trans c1, (hcr 112 (by omega)).trans c2,
      (hcr 120 (by omega)).trans c3, (hcr 128 (by omega)).trans c4, (hcr 136 (by omega)).trans c5,
      (hcr 144 (by omega)).trans c6, (hcr 152 (by omega)).trans c7, (hcr 160 (by omega)).trans c8⟩,
    ⟨g1, g2, hsync .rodata, g4, g5, hsync .stack, g7, g8, hsync .heap, g10, g11, hsync .input⟩,
    fun hcl => ?_, htop, hfp.trans hfp0, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj ho => ?_⟩
  · rw [hdep, hdepth hcl, Array.size_push, BitVec.ofNat_add]
  · rw [hsp, key, Array.size_push]; rfl
  · rw [Array.size_push] at hj
    by_cases hlast : j = st.vm.frames.size
    · subst hlast
      rw [Array.getElem_push_eq]
      refine ⟨hP.r6.trans ((b 6).trans (congrArg _ hF.r6.symm)), hP.r7.trans ((b 7).trans (congrArg _ hF.r7.symm)),
        hP.r8.trans ((b 8).trans (congrArg _ hF.r8.symm)), hP.r9.trans ((b 9).trans (congrArg _ hF.r9.symm)),
        hP.r10.trans ((b 10).trans (congrArg _ hF.r10.symm)), hP.top.trans (h.inv.top.trans ?_)⟩
      rw [hF.r10]
    · have hj' : j < st.vm.frames.size := by omega
      rw [Array.getElem_push_lt hj']
      obtain ⟨a6, a7, a8, a9, a10, atop⟩ := hsaved j hj'
      have sp := (ret.span_ge j).1
      have s0 := old j hj' 0 (by omega)
      simp only [BitVec.add_zero] at s0
      exact ⟨s0.trans a6, (old j hj' 8 (by omega)).trans a7, (old j hj' 16 (by omega)).trans a8,
        (old j hj' 24 (by omega)).trans a9, (old j hj' 32 (by omega)).trans a10, (old j hj' 40 (by omega)).trans atop⟩
  · rw [Array.size_push] at hj ⊢
    by_cases hlast : j = st.vm.frames.size
    · subst hlast
      rw [ite_eq_left rfl, Array.getElem_push_eq]; exact hlink
    · have hj' : j < st.vm.frames.size := by omega
      rw [ite_eq_right (by omega), Array.getElem_push_lt hj']
      have h0 := hl j hj'
      by_cases hin : j + 1 = st.vm.frames.size
      · rw [ite_eq_left hin] at h0
        rw [hin]; exact hP.link.trans h0
      · rw [ite_eq_right hin] at h0
        exact (old (j + 1) (by omega) _ (ret.linkAt_le _)).trans h0
  · rw [Array.size_push] at hj
    by_cases hlast : j = st.vm.frames.size
    · subst hlast
      rw [Array.getElem_push_eq]; exact hslot ho
    · have hj' : j < st.vm.frames.size := by omega
      rw [Array.getElem_push_lt hj']
      exact (old j hj' 72 (by unfold Stk.span; rw [ho]; decide)).trans (hsl j hj' ho)

/-- **Popping a frame keeps the invariant.** The callee's return reloads the frame's registers and the
    call site the caller's link. -/
theorem memInv_pop (h : MemInv ver arena env fixed calls fb ret st s) {n : Nat}
    (hn : st.vm.frames.size = n + 1) (hmem : t.mem = s.mem) (hm : st'.vm.mem = st.vm.mem)
    (hfr : st'.vm.frames = st.vm.frames.pop)
    (hctx : r (.GPR 0#5) t = r (.GPR 0#5) s) (hfp : r (.GPR 29#5) t = r (.GPR 29#5) s)
    (hsp : r (.GPR 31#5) t = r (.GPR 31#5) s + BitVec.ofNat 64 (ret.span n))
    (hdep : r (.GPR xCallDepth) t = r (.GPR xCallDepth) s - 1#64)
    (htop : r (.GPR xFrameTop) t = hostFrameTop arena fixed (st'.vm.getReg 10))
    (hlink : r (.GPR 30#5) t = read_mem_bytes 8 (frameAt ret fb n + BitVec.ofNat 64 (ret.linkAt n)) s) :
    MemInv ver arena env fixed calls fb ret st' t := by
  obtain ⟨hc, hgm, hdepth, _, hfp0, hsp0, hsaved, hl, hsl⟩ := h.inv
  have hroom := h.room
  have rd : ∀ (n : Nat) (a : BitVec 64), read_mem_bytes n a t = read_mem_bytes n a s := read_mem_bytes_of_mem_eq hmem
  obtain ⟨L, hp, hM⟩ := h.mapped
  have hsz : st'.vm.frames.size = n := by rw [hfr, Array.size_pop, hn]; rfl
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hgm
  have sync : ∀ (p : BitVec 64) (reg : MemRegion), RegionBytesSynced p reg s → RegionBytesSynced p reg t :=
    fun p reg hb i hi => (congrFun hmem _).trans (hb i hi)
  have get : ∀ (j : Nat) (hj : j < st'.vm.frames.size), st'.vm.frames[j] = st.vm.frames[j]'(by omega) := by
    intro j hj; simp only [hfr, Array.getElem_pop]
  refine ⟨?_, h.site, by
      have := ret.off_lt (show n < st.vm.frames.size by omega)
      have hs : ret.off (n + 1) = ret.off n + ret.span n := rfl
      rw [hsz]; omega, L, hp, by rw [hm]; exact hM.congr h.site.wf hmem⟩
  unfold Arm64Rel.Inv
  rw [hm]
  refine ⟨⟨hctx.trans c0, (rd _ _).trans c1, (rd _ _).trans c2, (rd _ _).trans c3, (rd _ _).trans c4,
      (rd _ _).trans c5, (rd _ _).trans c6, (rd _ _).trans c7, (rd _ _).trans c8⟩,
    ⟨g1, g2, sync _ _ g3, g4, g5, sync _ _ g6, g7, g8, sync _ _ g9, g10, g11, sync _ _ g12⟩,
    fun hcl => ?_, htop, hfp.trans hfp0, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj ho => ?_⟩
  · rw [hdep, hdepth hcl, hsz, hn, BitVec.ofNat_add, BitVec.add_sub_cancel]
  · rw [hsp, hsp0, hsz, hn, show ret.off (n + 1) = ret.off n + ret.span n from rfl, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  · rw [get j hj]
    obtain ⟨a6, a7, a8, a9, a10, atop⟩ := hsaved j (by omega)
    exact ⟨(rd _ _).trans a6, (rd _ _).trans a7, (rd _ _).trans a8, (rd _ _).trans a9, (rd _ _).trans a10,
      (rd _ _).trans atop⟩
  · have h0 := hl j (by omega)
    rw [ite_eq_right (by omega)] at h0
    rw [get j hj]
    by_cases hin : j + 1 = st'.vm.frames.size
    · rw [ite_eq_left hin, hlink]
      rwa [show j + 1 = n by omega] at h0
    · rw [ite_eq_right hin, rd]; exact h0
  · rw [get j hj, rd]; exact hsl j (by omega) ho

/-! ## The machine half -/

/-- Half of a 16-byte read. -/
theorem read_half (M : Memory) (a : BitVec 64) (d : Nat) (hd : d = 0 ∨ d = 8) :
    Memory.read_bytes 8 (a + BitVec.ofNat 64 d) M = extractLsb' (8 * d) 64 (Memory.read_bytes 16 a M) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [Memory.getLsbD_read_bytes (by decide), BitVec.getLsbD_extractLsb', Memory.getLsbD_read_bytes (by decide)]
  have h1 : bit < 8 * 8 := hbit
  have h2 : 8 * d + bit < 16 * 8 := by omega
  simp only [h1, h2, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show d + bit / 8 = (8 * d + bit) / 8 by omega,
    show bit % 8 = (8 * d + bit) % 8 by omega]

theorem read_pair {M : Memory} {a hi lo : BitVec 64} (ha : a.toNat + 16 ≤ 2 ^ 64) :
    Memory.read_bytes 8 a (Memory.write_bytes 16 a ((hi ++ lo).cast (by decide)) M) = lo ∧
    Memory.read_bytes 8 (a + 8#64) (Memory.write_bytes 16 a ((hi ++ lo).cast (by decide)) M) = hi := by
  have h0 := read_half (Memory.write_bytes 16 a ((hi ++ lo).cast (by decide)) M) a 0 (.inl rfl)
  have h8 := read_half (Memory.write_bytes 16 a ((hi ++ lo).cast (by decide)) M) a 8 (.inr rfl)
  rw [read_same ha (by decide)] at h0 h8
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  exact ⟨h0.trans (pair_lo hi lo), h8.trans (pair_hi hi lo)⟩

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat} {tgt : UInt32}

local notation "img" => applyArm64Fixups cb offs

/-- `STP Xa, XZR, [SP, #8*imm]`. -/
theorem stpzr {a : BitVec 5} (imm : BitVec 7) (ha : a ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Signed a 31#5 31#5 imm)) :
    ∃ t, Wrote base i s (r (.GPR 31#5) s + (BitVec.signExtend 64 imm <<< 3)) 16
      ((0#64 ++ r (.GPR a) s).cast (by decide)) t := by
  refine Wrote.of_eq herr ?_
  rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeStp64Signed a 31#5 31#5 imm)]
  simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
    LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
    LDST.reg_pair_operation, ldst_read, read_gpr_zr, read_gpr, ha, hsp, read_pc, hpc, write_pc,
    show ¬lsb 2#2 0 = 1#1 by decide]
  rfl'

theorem next (h : Here base img b i s) (op : BitVec 32) (he : r .ERR t = .None) (hg : t.program = s.program)
    (hp : r .PC t = wordAddr base (i + 1)) : Here base img (b.emitArm64Word op) (i + 1) t :=
  ⟨he, h.wf.emitArm64Word op, by rw [emitArm64Word_size, h.pos]; omega, loadedArm64_of_program_eq h.at'.1 hg, hp⟩

/-- The five words of a pushed frame. -/
def frameWords (b : CodeBuf) : CodeBuf :=
  ((((b.emitArm64Word (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8)))).emitArm64Word
    (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)).emitArm64Word
    (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7)).emitArm64Word
    (encodeStp64Signed 30#5 31#5 31#5 6#7)).emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 1#12)

theorem frame_host (h : Here base img b i s) (ext : CodeBufExtends (frameWords b) cb) (hsp : CheckSPAlignment s)
    (room : 64 ≤ (r (.GPR 31#5) s).toNat) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Here base img (frameWords b) (i + 5) t ∧ Pushed s t ∧
      r (.GPR 31#5) t = r (.GPR 31#5) s - 64#64 ∧ r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 1#64 ∧
      ∀ rn, rn ≠ 31#5 → rn ≠ xCallDepth → r (.GPR rn) t = r (.GPR rn) s := by
  unfold frameWords at ext ⊢
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  have e2 := (CodeBufExtends.emitArm64Word _ _).trans e3
  have e1 := (CodeBufExtends.emitArm64Word _ _).trans e2
  have hlt := (r (.GPR 31#5) s).isLt
  generalize hS : r (.GPR 31#5) s - 64#64 = S
  have nS : S.toNat = (r (.GPR 31#5) s).toNat - 64 := by
    rw [← hS, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨t1, st1, p1, er1, pr1, sp1, o1, m1⟩ := stpPre (BitVec.ofInt 7 (-8)) (by decide) (by decide) hsp h.at'.2 h.err
    (fetch_emitted_word h.wf h.pos e1 h.at'.1) (sp' := S) (by rw [← hS, BitVec.sub_eq_add_neg]; rfl)
  have h1 := next h (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8))) er1 pr1 p1
  have al1 : CheckSPAlignment t1 := aligned_sub s hsp t1 (-4) (by
    rw [sp1, ← hS, BitVec.sub_eq_add_neg]; rfl)
  obtain ⟨t2, w2⟩ := stpsp 2#7 (by decide) (by decide) al1 h1.at'.2 er1 (fetch_emitted_word h1.wf h1.pos e2 h1.at'.1)
  have h2 := next h1 (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7) w2.err w2.program w2.pc
  obtain ⟨t3, w3⟩ := stpsp 4#7 (by decide) (by decide) (CheckSPAlignment_of_r_sp_eq (w2.gpr _) al1) h2.at'.2 w2.err
    (fetch_emitted_word h2.wf h2.pos e3 h2.at'.1)
  have h3 := next h2 (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7) w3.err w3.program w3.pc
  obtain ⟨t4, w4⟩ := stpzr 6#7 (by decide)
    (CheckSPAlignment_of_r_sp_eq (w3.gpr _) (CheckSPAlignment_of_r_sp_eq (w2.gpr _) al1)) h3.at'.2 w3.err
    (fetch_emitted_word h3.wf h3.pos e4 h3.at'.1)
  have h4 := next h3 (encodeStp64Signed 30#5 31#5 31#5 6#7) w4.err w4.program w4.pc
  obtain ⟨t5, h5, v5⟩ := run_word (.of_step fun a => stepSpec_addImm64 _ a xCallDepth xCallDepth 1#12 (by decide)) h4 ext
  obtain ⟨k5, r5⟩ := h5.run
  have o4 : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t4 = r (.GPR rn) s := fun rn hn =>
    (w4.gpr rn).trans ((w3.gpr rn).trans ((w2.gpr rn).trans (o1 rn hn)))
  have a16 : (S + 16#64).toNat = S.toNat + 16 := add_nat (i := 16) (by omega)
  have a32 : (S + 32#64).toNat = S.toNat + 32 := add_nat (i := 32) (by omega)
  have a48 : (S + 48#64).toNat = S.toNat + 48 := add_nat (i := 48) (by omega)
  have mem5 : t5.mem = Memory.write_bytes 16 (S + 48#64) ((0#64 ++ r (.GPR 30#5) s).cast (by decide))
      (Memory.write_bytes 16 (S + 32#64) ((r (.GPR xFrameTop) s ++ r (.GPR (sbpfGpr 10)) s).cast (by decide))
      (Memory.write_bytes 16 (S + 16#64) ((r (.GPR (sbpfGpr 9)) s ++ r (.GPR (sbpfGpr 8)) s).cast (by decide))
      (Memory.write_bytes 16 S ((r (.GPR (sbpfGpr 7)) s ++ r (.GPR (sbpfGpr 6)) s).cast (by decide)) s.mem))) := by
    rw [h5.frame.mem_eq_of_pure, w4.mem, Memory.write_mem_bytes_eq_mem_write_bytes, w3.mem,
      Memory.write_mem_bytes_eq_mem_write_bytes, w2.mem, Memory.write_mem_bytes_eq_mem_write_bytes, m1,
      Memory.write_mem_bytes_eq_mem_write_bytes, w3.gpr, w3.gpr, w2.gpr, w2.gpr, w2.gpr, w2.gpr, sp1,
      o1 _ (by decide), o1 _ (by decide), o1 _ (by decide), o1 _ (by decide), o1 _ (by decide)]
    rfl
  have out : ∀ (x : BitVec 64) (n : Nat) (v : BitVec (16 * 8)) (M : Memory), n ≤ 48 →
      x.toNat < S.toNat ∨ S.toNat + 64 ≤ x.toNat →
      Memory.write_bytes 16 (S + BitVec.ofNat 64 n) v M x = M x := by
    intro x n v M hn hx
    have e : (S + BitVec.ofNat 64 n).toNat = S.toNat + n := add_nat (by omega)
    rw [Memory.write_bytes_eq (by omega)]
    by_cases hc : x < S + BitVec.ofNat 64 n
    · simp only [hc, ↓reduceIte]
    · have : x.toNat ≥ (S + BitVec.ofNat 64 n).toNat + 16 := by rw [BitVec.lt_def] at hc; omega
      simp only [hc, ge_iff_le, this, ↓reduceIte]
  have pr := fun {M : Memory} {hi lo : BitVec 64} => read_pair (M := M) (a := S) (hi := hi) (lo := lo) (by omega)
  have pr16 := fun {M : Memory} {hi lo : BitVec 64} => read_pair (M := M) (a := S + 16#64) (hi := hi) (lo := lo) (by omega)
  have pr32 := fun {M : Memory} {hi lo : BitVec 64} => read_pair (M := M) (a := S + 32#64) (hi := hi) (lo := lo) (by omega)
  have pr48 := fun {M : Memory} {hi lo : BitVec 64} => read_pair (M := M) (a := S + 48#64) (hi := hi) (lo := lo) (by omega)
  have a8 : (S + 8#64).toNat = S.toNat + 8 := add_nat (i := 8) (by omega)
  have a24 : S + 24#64 = S + 16#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : S + 40#64 = S + 32#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have n24 : (S + 16#64 + 8#64).toNat = S.toNat + 24 := by rw [← a24]; exact add_nat (i := 24) (by omega)
  have n40 : (S + 32#64 + 8#64).toNat = S.toNat + 40 := by rw [← a40]; exact add_nat (i := 40) (by omega)
  refine ⟨_, t5, .succ st1 (.succ w2.step (.succ w3.step (.succ w4.step r5))), h5.here,
    ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun rn n1 n2 => ?_⟩
  · have hx' : x.toNat < S.toNat ∨ S.toNat + 64 ≤ x.toNat := by omega
    rw [mem5]
    refine (out x 48 _ _ (by omega) hx').trans ((out x 32 _ _ (by omega) hx').trans ((out x 16 _ _ (by omega) hx').trans ?_))
    have := out x 0 ((r (.GPR (sbpfGpr 7)) s ++ r (.GPR (sbpfGpr 6)) s).cast (by decide)) s.mem (by omega) hx'
    rwa [show S + BitVec.ofNat 64 0 = S by simp] at this
  · rw [hS, read_state, mem5, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega)]; exact pr.1
  · rw [hS, read_state, mem5, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega),
      read_apart (by omega) (by omega) (by omega)]; exact pr.2
  · rw [hS, read_state, mem5, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact pr16.1
  · rw [hS, a24, read_state, mem5, read_apart (by omega) (by omega) (by omega), read_apart (by omega) (by omega) (by omega)]
    exact pr16.2
  · rw [hS, read_state, mem5, read_apart (by omega) (by omega) (by omega)]; exact pr32.1
  · rw [hS, a40, read_state, mem5, read_apart (by omega) (by omega) (by omega)]; exact pr32.2
  · rw [hS, read_state, mem5]; exact pr48.1
  · rw [h5.frame.sp, w4.gpr, w3.gpr, w2.gpr, sp1]
  · rw [v5, o4 _ (by decide)]; rfl
  · rw [h5.frame.gpr rn (spares_regBit (Ne.symm n2)), o4 rn n1]

end

#trjitt_verify_axioms MemInv.mark
#trjitt_verify_axioms Pushed.framed
#trjitt_verify_axioms memInv_push
#trjitt_verify_axioms memInv_pop
#trjitt_verify_axioms frame_host

end Trjitt.Backend.Arm64Call
