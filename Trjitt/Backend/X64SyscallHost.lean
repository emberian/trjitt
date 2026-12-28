import Trjitt.Backend.X64CallDirect

/-!
# The host-call contract against the block-boundary relation

What `GuestMapped` gives the block-boundary relation when the host may have moved guest regions:
a new placement (`movedAbi`), its memory facts, and its window tables.
-/

namespace Trjitt.Backend.X64OpSimCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat HostLayout GuestMapped EnvOk CallAbi
  SyscallEntry SyscallResult SysVReturn CtxHolds HostCallContract HostSide TrampOk AtCallback)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## The host contract's view of an activation -/

/-- The execution environment of the host contract for placement `a`. -/
def oracleEnv (a : X64Abi) : X64HostOracle.HostEnv := ⟨a.ctx, a.codeSpan, a.stackSpan, a.answers⟩

/-- The placement after a host call that may have moved guest regions: the same image, context,
    host stack and C caller, with the region pointers of the layout `L`. -/
def movedAbi (a : X64Abi) (L : HostLayout) : X64Abi :=
  { a with
    rodataPtr := L.flatPtr .rodata, stackPtr := L.flatPtr .stack
    heapPtr := L.flatPtr .heap, inputPtr := L.flatPtr .input }

/-- `L` puts the flat guest regions where `a` has them. -/
def LayoutOf (a : X64Abi) (L : HostLayout) : Prop :=
  L.flatPtr .rodata = a.rodataPtr ∧ L.flatPtr .stack = a.stackPtr ∧
  L.flatPtr .heap = a.heapPtr ∧ L.flatPtr .input = a.inputPtr

theorem layoutOf_moved (a : X64Abi) (L : HostLayout) : LayoutOf (movedAbi a L) L :=
  ⟨rfl, rfl, rfl, rfl⟩

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version}

theorem envOk_of_hostEnv (hwf : AbiWf a) {s : State} (h : HostEnv prof a img s) :
    EnvOk prof.feat (oracleEnv a) s where
  ctx_canon := hwf.ctxCanon
  stack_canon := hwf.stackCanon
  code_canon := hwf.codeCanon
  ctx_stack := hwf.ctx_stack
  ctx_code := hwf.ctx_code
  stack_code := hwf.stack_code
  ctx_read := h.ctxR
  ctx_write := h.ctxW
  stack_read := h.stackR
  stack_write := h.stackW
  noalias := h.noAlias

/-- Guest memory held under a layout that agrees with the placement gives the three memory facts
    of the block-boundary relation. -/
theorem hostParts_of_mapped {L : HostLayout} {m : GuestMem} {s : State}
    (hL : LayoutOf a L) (he : HostEnv prof a img s)
    (h : GuestMapped ver prof.feat (oracleEnv a) L m s) :
    X86GuestMemMapped (a.arena m) m s.proc.mm.mem ∧ X64CtxMeta (a.arena m) s ∧
      X64Perms prof.feat (a.arena m) s := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  have sy : ∀ rid, X86RegionBytesSynced (L.flatPtr rid) (getRegion m rid) s.proc.mm.mem := h.flat_sync
  have e : ∀ rid, L.flatPtr rid = (a.arena m).regionPtr rid := by
    intro rid; cases rid <;> assumption
  have sy' : ∀ rid, X86RegionBytesSynced ((a.arena m).regionPtr rid) (getRegion m rid)
      s.proc.mm.mem := fun rid => by rw [← e rid]; exact sy rid
  refine ⟨⟨rfl, h.rodata_ro, sy' .rodata, rfl, rfl, sy' .stack, rfl, rfl, sy' .heap, rfl, rfl,
    sy' .input⟩, ?_, ?_⟩
  · exact ⟨(h.flat_ptr .rodata).trans l1, h.flat_len .rodata, (h.flat_ptr .stack).trans l2,
      h.flat_len .stack, (h.flat_ptr .heap).trans l3, h.flat_len .heap,
      (h.flat_ptr .input).trans l4, h.flat_len .input,
      (h.flat_wptr .stack (by decide)).trans l2, (h.flat_wptr .heap (by decide)).trans l3, (h.flat_wptr .input (by decide)).trans l4⟩
  · refine ⟨fun rid => ?_, fun rid hw => ?_, he.stackR, he.stackW, he.ctxR, he.ctxW⟩
    · have hr := h.owned_read _ (.flat rid)
      rw [e rid] at hr
      cases rid <;> exact hr
    · cases rid with
      | rodata => exact absurd hw Bool.false_ne_true
      | stack => have hr := h.flat_write .stack hw; rw [e] at hr; exact hr
      | heap => have hr := h.flat_write .heap hw; rw [e] at hr; exact hr
      | input => have hr := h.flat_write .input hw; rw [e] at hr; exact hr

theorem placed_mono {l l' : RegionLens} (h : Placed a l)
    (h1 : l'.rodata ≤ l.rodata) (h2 : l'.stack ≤ l.stack) (h3 : l'.heap ≤ l.heap)
    (h4 : l'.input ≤ l.input) : Placed a l' := by
  have e : ∀ i (hi : i < 7), (a.spans l')[i].base = (a.spans l)[i].base ∧
      (a.spans l')[i].len ≤ (a.spans l)[i].len := by
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ => exact ⟨rfl, Nat.le_refl _⟩
    | 3, _ => exact ⟨rfl, h1⟩
    | 4, _ => exact ⟨rfl, h2⟩
    | 5, _ => exact ⟨rfl, h3⟩
    | 6, _ => exact ⟨rfl, h4⟩
  refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_⟩
  · have := h.1 i hi
    obtain ⟨e1, e2⟩ := e i hi
    unfold HostSpan.canonicalLa48 at this ⊢
    rw [e1]; omega
  · have := h.2 i j hi hj hne
    obtain ⟨e1, e2⟩ := e i hi
    obtain ⟨e3, e4⟩ := e j hj
    unfold HostSpan.disjoint at this ⊢
    rw [e1, e3]; omega

/-- A mapped guest memory is placed: its flat regions are canonical, disjoint from each other and
    from the image, the context and the host stack. -/
theorem placed_of_mapped {L : HostLayout} {m : GuestMem} {s : State} (hwf : AbiWf a)
    (h : GuestMapped ver prof.feat (oracleEnv a) L m s) : Placed (movedAbi a L) (.ofMem m) := by
  have c : ∀ rid, HostSpan.canonicalLa48 ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ :=
    fun rid => h.owned_canon _ (.flat rid)
  have o : ∀ rid, HostSpan.disjoint ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ a.ctxSpan ∧
      HostSpan.disjoint ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ a.stackSpan ∧
      HostSpan.disjoint ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ a.codeSpan :=
    fun rid => h.owned_sep _ (.flat rid)
  have ap : ∀ r r', r ≠ r' → HostSpan.disjoint ⟨L.flatPtr r, (getRegion m r).data.size⟩
      ⟨L.flatPtr r', (getRegion m r').data.size⟩ := fun r r' hne =>
    h.apart (.flat r) (.flat r') trivial trivial (fun he => hne (by injection he))
  have hp : List.Pairwise HostSpan.disjoint ((movedAbi a L).spans (.ofMem m)) := by
    unfold X64Abi.spans
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨hwf.ctx_code.symm, hwf.stack_code.symm, (o .rodata).2.2.symm, (o .stack).2.2.symm,
        (o .heap).2.2.symm, (o .input).2.2.symm⟩,
      ⟨hwf.ctx_stack, (o .rodata).1.symm, (o .stack).1.symm, (o .heap).1.symm, (o .input).1.symm⟩,
      ⟨(o .rodata).2.1.symm, (o .stack).2.1.symm, (o .heap).2.1.symm, (o .input).2.1.symm⟩,
      ⟨ap .rodata .stack (by decide), ap .rodata .heap (by decide), ap .rodata .input (by decide)⟩,
      ⟨ap .stack .heap (by decide), ap .stack .input (by decide)⟩,
      ap .heap .input (by decide), fun _ hf => hf.elim, List.Pairwise.nil⟩
  refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_⟩
  · have hi' : i < 7 := hi
    match i, hi' with
    | 0, _ => exact hwf.codeCanon
    | 1, _ => exact hwf.ctxCanon
    | 2, _ => exact hwf.stackCanon
    | 3, _ => exact c .rodata
    | 4, _ => exact c .stack
    | 5, _ => exact c .heap
    | 6, _ => exact c .input
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hp j i hj hi hgt).symm

theorem movedAbi_wf {L : HostLayout} {m : GuestMem} {s : State} (hwf : AbiWf a)
    (h : GuestMapped ver prof.feat (oracleEnv a) L m s) : AbiWf (movedAbi a L) :=
  { codeAligned := hwf.codeAligned
    codePages := hwf.codePages
    codeReach := hwf.codeReach
    stackAligned := hwf.stackAligned
    stackRoom := hwf.stackRoom
    retCanon := hwf.retCanon
    placed := placed_mono (placed_of_mapped hwf h) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) }

/-- Every call record is a multiple of 16 bytes, so `rsp` keeps the alignment of the entry
    frame. -/
theorem framesMapped_aligned {L : X64Site} {m : ZellicX86.Memory} {fs : Array CallFrame} {p : Addr}
    {r10 : UInt64} (h : FramesMapped L m fs p r10) (hroom : 112 * fs.size ≤ L.entryRsp.toNat) :
    p.toNat % 16 = L.entryRsp.toNat % 16 := by
  induction h with
  | entry _ => rfl
  | @push fs p cf r10 k caller _ _ ih =>
    rw [Array.size_push] at hroom
    obtain ⟨b1, b2⟩ := caller.offset_nat (by omega)
    have hk := k.bytes_le
    have h16 : k.bytes % 16 = 0 := by cases k <;> simp [CallKind.bytes]
    have e : (p - BitVec.ofNat 64 k.bytes).toNat = p.toNat - k.bytes := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have := ih (by omega)
    omega

end

#trjitt_verify_axioms hostParts_of_mapped
#trjitt_verify_axioms placed_of_mapped
#trjitt_verify_axioms movedAbi_wf
#trjitt_verify_axioms framesMapped_aligned

end Trjitt.Backend.X64OpSimCall
