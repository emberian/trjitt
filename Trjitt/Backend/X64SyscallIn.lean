import Trjitt.Backend.X64CallDirect
import Trjitt.Backend.X64SysKit

/-!
# From a syscall site to the host callback

The shared trampoline block by block (`TrampAt`), and the run through the site and its first half:
the guest synced into the context, the block's debit refunded, the callback about to run.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## The syscall trampoline, block by block -/

/-- A syscall site up to its `call` of the shared trampoline. -/
def sysSiteItems (hash pc32 : UInt32) (refund : Nat) (tramp : UInt32) : List Item :=
  optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++
    [.ins (mov32ri rax hash), .ins (mov32ri rcx pc32), .rel [0xE8#8] tramp]

/-- The call into the native memory leaf, taken only when the external-region table pointer is
    all ones: `cmp qword [rdx+0x110], 0; jne slow; call [rdx+0xB8]; jnc slow; pop rcx; ret`. -/
def leafBytes : List Byte :=
  [0x48#8, 0x83#8, 0xBA#8, 0x10#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x75#8, 0x0A#8, 0xFF#8, 0x92#8,
   0xB8#8, 0x00#8, 0x00#8, 0x00#8, 0x73#8, 0x02#8, 0x59#8, 0xC3#8]

/-- Entry: save the call pc, load the context, probe for the native leaf. -/
def trEntry : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 rcx), .ins (mov64rm rdx rsp 24), .ins KY.probeBytes,
   .ins (jccRel8 .ne (Int8.ofInt ((20 : Nat) : Int))), .ins leafBytes]

/-- Sync the guest into the context and load the callback. -/
def trSync : List Item :=
  [.ins (mov32mr rdx 0x64 rax), .ins (mov32mi rdx 0x60 0), .ins (mov32mi rdx 0x104 0),
   .ins (mov64mr rdx 0 rbx),
   .ins (mov64mr rdx 8 rdi),
   .ins (mov64mr rdx 16 rsi),
   .ins (mov64mr rdx 24 r8),
   .ins (mov64mr rdx 32 r9),
   .ins (mov64mr rdx 40 r10),
   .ins (mov64mr rdx 48 r11),
   .ins (mov64mr rdx 56 r12),
   .ins (mov64mr rdx 64 r13),
   .ins (mov64mr rdx 72 r14),
   .ins (mov64rm rax rsp 48), .ins (mov64mr rdx 80 rax), .ins (mov64mr rdx 0x58 r15),
   .ins (mov64rm rax rdx 0xB0), .ins (test64rr rax rax)]

def trCall : List Item := [.ins (mov64rr rdi rdx), .ins (Trjitt.Emit.X64Encoder.callReg rax)]

/-- After the callback: did the host promise that no region moved? -/
def trHint : List Item :=
  [.ins (mov64rm rdi rsp 24), .ins (mov32rm rax rdi 0x104),
   .ins (alu32ri32 .cmp rax (Int32.ofInt (-2147483648)))]

def trConsume : List Item := [.ins (mov32mi rdi 0x104 0)]

/-- Reload the guest from the context, pin `rbp` again, read the exit code. -/
def trResume (bias : Nat) : List Item :=
  [.ins (mov64rr rdx rdi),
   .ins (mov64rm rbx rdx 0),
   .ins (mov64rm rdi rdx 8),
   .ins (mov64rm rsi rdx 16),
   .ins (mov64rm r8 rdx 24),
   .ins (mov64rm r9 rdx 32),
   .ins (mov64rm r10 rdx 40),
   .ins (mov64rm r11 rdx 48),
   .ins (mov64rm r12 rdx 56),
   .ins (mov64rm r13 rdx 64),
   .ins (mov64rm r14 rdx 72),
   .ins (mov64rm r15 rdx 0x58), .ins (mov64rm rax rsp 48), 
   .ins (Trjitt.Emit.X64Encoder.mov64ri rbp 0xFFFFFFFE00000000), .ins (alu64rr .add rbp rax),
   .ins (mov64rm rcx rdx 0x78), .ins (pinFrameInsn bias), .ins (mov32rm rax rdx 0x60),
   .ins (test32rr rax rax)]

def trReturn : List Item := [.ins (alu64ri32 .add rsp 8), .ins Trjitt.Emit.X64Encoder.ret]

/-- Regions may have moved: refill the window tables, unless the call failed. -/
def trRefresh : List Item := [.ins (mov32rm rax rdi 0x60), .ins (test32rr rax rax)]

def trRefill (refresh : UInt32) : List Item := [.ins (mov64rm rsi rsp 64), .rel [0xE8#8] refresh]

def trNull : List Item := [.ins (mov32ri rax ExitCode.syscallAbort.toUInt32)]

def trAbort (epi : UInt32) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.pop64 rcx), .ins (alu64ri32 .add rsp 8), .rel [0xE9#8] epi]

/-! Image offsets of the blocks of a trampoline at `K`, in layout order; `j`-names are the
branches between them. -/

def oSync (K : Nat) : Nat := K + itemsLen trEntry
def jNull (K : Nat) : Nat := oSync K + itemsLen trSync
def oCall (K : Nat) : Nat := jNull K + 6
def oHint (K : Nat) : Nat := oCall K + itemsLen trCall
def jMoved (K : Nat) : Nat := oHint K + itemsLen trHint
def oConsume (K : Nat) : Nat := jMoved K + 6
def oResume (K : Nat) : Nat := oConsume K + itemsLen trConsume
def jAbort (K bias : Nat) : Nat := oResume K + itemsLen (trResume bias)
def oReturn (K bias : Nat) : Nat := jAbort K bias + 6
def oRefresh (K bias : Nat) : Nat := oReturn K bias + itemsLen trReturn
def jFailed (K bias : Nat) : Nat := oRefresh K bias + itemsLen trRefresh
def oRefill (K bias : Nat) : Nat := jFailed K bias + 6
def jBack (K bias : Nat) (refresh : UInt32) : Nat := oRefill K bias + itemsLen (trRefill refresh)
def oNull (K bias : Nat) (refresh : UInt32) : Nat := jBack K bias refresh + 5
def oAbort (K bias : Nat) (refresh : UInt32) : Nat := oNull K bias refresh + itemsLen trNull

/-- **The trampoline `emitX64SyscallTramp` in the image**, at offset `K`, with its internal
    branches at their targets. -/
structure TrampAt (img : ByteArray) (off : UInt32 → Nat) (K bias : Nat) (refresh epi : UInt32) :
    Prop where
  entry   : ItemsAt img off K trEntry
  sync    : ItemsAt img off (oSync K) trSync
  null    : CodeBuf.SliceAt img (jNull K)
    ((jccRel32 .e (rel32Disp (jNull K + 6) (oNull K bias refresh))).map byteToU8)
  call    : ItemsAt img off (oCall K) trCall
  hint    : ItemsAt img off (oHint K) trHint
  moved   : CodeBuf.SliceAt img (jMoved K)
    ((jccRel32 .ne (rel32Disp (jMoved K + 6) (oRefresh K bias))).map byteToU8)
  consume : ItemsAt img off (oConsume K) trConsume
  resume  : ItemsAt img off (oResume K) (trResume bias)
  abortJ  : CodeBuf.SliceAt img (jAbort K bias)
    ((jccRel32 .ne (rel32Disp (jAbort K bias + 6) (oAbort K bias refresh))).map byteToU8)
  ret     : ItemsAt img off (oReturn K bias) trReturn
  refreshB : ItemsAt img off (oRefresh K bias) trRefresh
  failed  : CodeBuf.SliceAt img (jFailed K bias)
    ((jccRel32 .ne (rel32Disp (jFailed K bias + 6) (oResume K))).map byteToU8)
  refill  : ItemsAt img off (oRefill K bias) (trRefill refresh)
  back    : CodeBuf.SliceAt img (jBack K bias refresh)
    ((jmpRel32 (rel32Disp (jBack K bias refresh + 5) (oResume K))).map byteToU8)
  nullB   : ItemsAt img off (oNull K bias refresh) trNull
  abort   : ItemsAt img off (oAbort K bias refresh) (trAbort epi)

theorem TrampAt.bound {img : ByteArray} {off : UInt32 → Nat} {K bias : Nat} {refresh epi : UInt32}
    (h : TrampAt img off K bias refresh epi) :
    oAbort K bias refresh < img.size := by
  have := h.abort.1.1
  have hp : 0 < (Trjitt.Emit.X64Encoder.pop64 rcx).length := by decide
  rw [List.length_map] at this
  omega

/-- The words the callback finds, and that must survive it. -/
def callbackFacts (a : X64Abi) (g : Gprs) (q kH kR : Nat) (pcv r10v depth entry cu T X : BitVec 64)
    (hash : UInt32) : List Fact :=
  [.w64 (.stk q) (a.codeBase.add kH), .w64 (.stk (q + 8)) pcv, .w64 (.stk (q + 16)) (a.codeBase.add kR),
   .w64 (.ctx 0) g.rbx, .w64 (.ctx 8) g.rdi, .w64 (.ctx 16) g.rsi, .w64 (.ctx 24) g.r8, .w64 (.ctx 32) g.r9,
   .w64 (.ctx 40) g.r10, .w64 (.ctx 48) g.r11, .w64 (.ctx 56) g.r12, .w64 (.ctx 64) g.r13, .w64 (.ctx 72) g.r14,
   .w64 (.ctx 80) r10v, .w64 (.ctx 0x58) cu, .w32 (.ctx 0x64) hash.toBitVec, .w32 (.ctx 0x60) 0#32,
   .w32 (.ctx 0x104) 0#32, .w64 (.stk (q + 24 + 8)) a.ctx, .w64 (.stk (q + 24 + 32)) r10v,
   .w64 (.stk (q + 24 + 40)) depth, .w64 (.stk (q + 24 + 48)) entry, .w64 (.ctx 0xB0) T,
   .w64 (.ctx 0x108) X]

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {off : UInt32 → Nat}

theorem setWidth_64_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- **From the `call` of the trampoline to the first instruction of the callback.** The syscall's hash is in `eax`, its pc in `rcx`. -/
theorem sysCall_run {q k3 bias : Nat} {c' : Bool} {s0 s3 : State} {g : Gprs} {hash tramp refresh epi : UInt32}
    {pcv r10v depth entry T X : BitVec 64} (z : RunIn prof a img (q + 24) s0) (hc' : c' = true)
    (h3 : CS a q (q + 24) c' s0 k3 g (callerHeader (q + 24) a.ctx depth r10v entry ++
      [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X]) s3)
    (hrax : g.rax = hash.toBitVec.setWidth 64) (hrcx : g.rcx = pcv) (hsp' : g.rsp = a.stackBase.add (q + 24))
    (c4 : CodeBuf.SliceAt img k3 ((callRel32 (rel32Disp (k3 + 5) (off tramp))).map byteToU8))
    (htr : TrampAt img off (off tramp) bias refresh epi)
    (hT : ¬ T = 0#64) (hTc : Addr.canonical prof.feat.la57 T = true) (hX : X ≠ BitVec.allOnes 64) :
    ExecReach prof s3 (CS a q (q + 24) true s0 (T - a.codeBase).toNat
      { g with rax := T, rdx := a.ctx, rdi := a.ctx, rsp := a.stackBase.add q }
      (callbackFacts a g q (oHint (off tramp)) (k3 + 5) pcv r10v depth entry g.r15 T X hash)) := by
  subst hc'
  have hbnd := htr.bound
  unfold callerHeader at h3
  simp only [List.cons_append, List.nil_append] at h3
  have hen := htr.entry
  have hsy := htr.sync
  have hca := htr.call
  have hnu := htr.null
  simp only [trEntry, ItemsAt] at hen
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hen
  simp only [trSync, ItemsAt] at hsy
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, -⟩ := hsy
  simp only [trCall, ItemsAt] at hca
  obtain ⟨d1, d2, -⟩ := hca
  have hord : oSync (off tramp) < img.size := by
    have := b1.1
    rw [List.length_map] at this
    have hp : 0 < (mov32mr rdx 0x64 rax).length := by decide
    omega
  krun h3.call z (off tramp) (q + 16) hsp' (by omega) (by omega) (by kclear) (by
    refine Nat.lt_of_le_of_lt ?_ hord; unfold oSync; omega) c4 => s4 h4
  krun h4.push z rcx (q + 8) rfl (by omega) (by omega) (by kclear) a1 => s5 h5
  krun h5.load z rdx rsp 24 (.stk (q + 24 + 8)) a.ctx (by kmem) (eas 24) a2 => s6 h6
  have hj2 : (jccRel8 .ne (Int8.ofInt ((20 : Nat) : Int))).length = 2 := rfl
  have hp8 : KY.probeBytes.length = 8 := rfl
  have hl20 : leafBytes.length = 20 := rfl
  have es : off tramp + (Trjitt.Emit.X64Encoder.push64 rcx).length + (mov64rm rdx rsp 24).length + 8 +
      2 + 20 = oSync (off tramp) := by
    unfold oSync trEntry
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, hj2, hp8,
      hl20]
    omega
  kruns ExecReach.of_steps (h6.probeJne z X (by kmem) hX rfl (by rw [es]; exact hord) a3 a4)
    => s7 h7
  replace h7 := h7.cast es rfl (fun _ hf => hf)
  have h10 := h7
  krun h10.storeW z rdx 0x64 rax (.ctx 0x64) (show 0x64 + 4 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b1 => s11 h11
  krun h11.storeI z rdx 0x60 0 (.ctx 0x60) (show 0x60 + 4 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b2 => s12 h12
  krun h12.storeI z rdx 0x104 0 (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
    ⟨rfl, Or.inr (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b3 => s13 h13
  krun h13.store z rdx 0 rbx (.ctx 0) (show 0 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b4 => s14 h14
  krun h14.store z rdx 8 rdi (.ctx 8) (show 8 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b5 => s15 h15
  krun h15.store z rdx 16 rsi (.ctx 16) (show 16 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b6 => s16 h16
  krun h16.store z rdx 24 r8 (.ctx 24) (show 24 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b7 => s17 h17
  krun h17.store z rdx 32 r9 (.ctx 32) (show 32 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b8 => s18 h18
  krun h18.store z rdx 40 r10 (.ctx 40) (show 40 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b9 => s19 h19
  krun h19.store z rdx 48 r11 (.ctx 48) (show 48 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b10 => s20 h20
  krun h20.store z rdx 56 r12 (.ctx 56) (show 56 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b11 => s21 h21
  krun h21.store z rdx 64 r13 (.ctx 64) (show 64 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b12 => s22 h22
  krun h22.store z rdx 72 r14 (.ctx 72) (show 72 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b13 => s23 h23
  krun h23.load z rax rsp 48 (.stk (q + 24 + 32)) r10v (by kmem) (eas 48) b14 => s24 h24
  krun h24.store z rdx 80 rax (.ctx 80) (show 80 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b15 => s25 h25
  krun h25.store z rdx 0x58 r15 (.ctx 0x58) (show 0x58 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inl (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) b16 => s26 h26
  krun h26.load z rax rdx 0xB0 (.ctx 0xB0) T (by kmem) (ea_ctxt rfl (by decide +kernel)) b17 => s27 h27

  have ej : oSync (off tramp) + (itemsLen trSync - (test64rr rax rax).length) +
      (test64rr rax rax).length = jNull (off tramp) := by
    have hl : (test64rr rax rax).length ≤ itemsLen trSync := by unfold trSync; klen
    unfold jNull; omega
  replace h27 := h27.cast
    (k' := oSync (off tramp) + (itemsLen trSync - (test64rr rax rax).length))
    (by unfold trSync; klen) rfl (fun _ hf => hf)
  have b18' : CodeBuf.SliceAt img (oSync (off tramp) + (itemsLen trSync - (test64rr rax rax).length))
      ((test64rr rax rax).map byteToU8) := by
    refine Eq.mp (congrArg (fun o => CodeBuf.SliceAt img o ((test64rr rax rax).map byteToU8)) ?_) b18
    unfold trSync; klen
  rw [← ej] at hnu
  kruns ExecReach.of_steps (h27.testJe_f z rax (oNull (off tramp) bias refresh)
    (Nat.lt_of_le_of_lt (by unfold oAbort; omega) hbnd) b18' hnu hT) => sJ hJ
  rw [ej] at hJ
  krun hJ.mov64rr z rdi rdx d1 => sK hK
  krun hK.callOut z rax q hTc rfl (by omega) (by omega) (by kclear) d2 => sL hL
  rw [hrax, setWidth_64_32, hrcx] at hL
  refine ExecReach.refl (hL.cast rfl (by rw [hrcx]) ?_)
  have k2 : oHint (off tramp) = oCall (off tramp) + (mov64rr rdi rdx).length +
      (Trjitt.Emit.X64Encoder.callReg rax).length := by unfold oHint trCall; klen
  rw [k2]
  intro f hf
  simp only [callbackFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kmem

/-- **From a syscall site to the first instruction of the callback.** -/
theorem sysIn_run {q kS bias refund : Nat} {s0 : State} {hash pc32 tramp refresh epi : UInt32}
    {r10v depth entry T X : BitVec 64}
    (z : RunIn prof a img (q + 24) s0) (hrip : s0.cpu.rip = a.codeBase.add kS)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24))
    (hH : Held a s0.proc.mm.mem (callerHeader (q + 24) a.ctx depth r10v entry ++
      [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X]))
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (htr : TrampAt img off (off tramp) bias refresh epi)
    (hT : ¬ T = 0#64) (hTc : Addr.canonical prof.feat.la57 T = true) (hX : X ≠ BitVec.allOnes 64) :
    ExecReach prof s0 (CS a q (q + 24) true s0 (T - a.codeBase).toNat
      { s0.cpu.gpr with
        rax := T, rcx := pc32.toBitVec.setWidth 64, rdx := a.ctx, rdi := a.ctx
        r15 := s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64
        rsp := a.stackBase.add q }
      (callbackFacts a s0.cpu.gpr q (oHint (off tramp))
        (kS + itemsLen (sysSiteItems hash pc32 refund tramp)) (pc32.toBitVec.setWidth 64) r10v depth
        entry (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash)) := by
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 24) := hsp
  have h0 := CS.start (lo := q) (c := true) z hrip hH
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hsite
  obtain ⟨c2, c3, c4, -⟩ := c2
  kruns h0.optAdd z _ x64Cu _ (optRefund_zero refund) c1 => s1 h1
  krun h1.mov32ri z rax hash c2 => s2 h2
  krun h2.mov32ri z rcx pc32 c3 => s3 h3
  have e5 : kS + itemsLen (sysSiteItems hash pc32 refund tramp) =
      kS + itemsLen (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund))) + (mov32ri rax hash).length +
        (mov32ri rcx pc32).length + 5 := by unfold sysSiteItems; klen
  rw [e5]
  exact sysCall_run z rfl h3 rfl rfl hsp' c4 htr hT hTc hX

end

#trjitt_verify_axioms sysCall_run
#trjitt_verify_axioms sysIn_run

end Trjitt.Backend.X64OpSimCall
