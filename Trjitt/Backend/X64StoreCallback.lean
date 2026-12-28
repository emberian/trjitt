import Trjitt.Backend.SkewPatch
import Trjitt.Backend.X64TranslateSpec
import Trjitt.Backend.X64RefreshProofs
import Trjitt.Backend.X64LazyWidthSteps

/-!
# The store helper's host callback

`emitX64TranslateHelper ver cfg true b (some refTgt)` asks the host when the table entry a store
falls in is copy-on-write or may grow. This file follows that path:

* `store_to_cow`: from the helper's first byte to the callback block when `NeedsHost`.
* `cow_null`: a null trampoline, or a meter below 0, makes the helper return `0` without a call.
* `cow_to_callee`: the seven register saves, the fault arguments in the context, the two vector
  spills and `call r14`. The callee starts in a `FaultEntry` state at the trampoline address.
* `cow_failed`, `cow_served`: after the host returns, either the helper returns `0`, or it
  refreshes the window tables and restarts with the register guarantees of `Resumed`.
* `store_translate_host`: the whole helper, for every store. After a served fault the second
  pass finds the bytes in a writable entry, so there is exactly one retry.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs

/-! ## 1. Steps and path lemmas the callback block adds -/

/-- `MOV dword [base + disp], imm32`. -/
theorem K.mov32mi {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
    {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (base : X64Reg)
    (disp : Int32) (imm : UInt32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32mi base disp imm))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.mov32mi base disp imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, wr32 mem (Addr.add sp.base off) imm.toBitVec, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc
    (fun f => X64Lazy.decode_mov32mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, ?_, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [State.withMem, wr32]

#trjitt_verify_axioms K.mov32mi

theorem vecSetXmmLo_self (vec : VecRegs) (x : Fin 16) (v : BitVec 64) :
    ((vecSetXmmLo vec x v).zmm (xmmOf x.val)).setWidth 64 = v := by
  simp only [vecSetXmmLo, withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  have h1 : i < 128 := by omega
  simp [hi, h1]

theorem vecSetXmmLo_ne (vec : VecRegs) {x y : Fin 16} (hne : y ≠ x) (v : BitVec 64) :
    (vecSetXmmLo vec x v).zmm (xmmOf y.val) = vec.zmm (xmmOf y.val) := by
  have h : xmmOf y.val ≠ xmmOf x.val := fun h => hne (xmmOf_injective h)
  simp [vecSetXmmLo, withZmm, h]

theorem MemFrame.mapped {W : Addr → Prop} {feat : Features} {s : State} {mem : ZellicX86.Memory}
    {sp : HostSpan} {acc : Access} (h : MemFrame W s.proc.mm.mem mem)
    (hp : X86SpanPerm feat s sp acc) {i : Nat} (hi : i < sp.len) :
    (mem.map (pageOf (Addr.add sp.base i))).isSome = true := by
  have hc := (hp i hi).2
  rw [← h.check feat s.cpu.pkru acc] at hc
  exact x86_mapped_of_check_none hc

section RunMore

variable {prof : Profile} {X : Act} {s : State}

theorem Run.mono {X' : Act} {σ : St} {o : Nat} {vs : List (BitVec 64)} (h : Run X s σ o vs)
    (h0 : X'.s0 = X.s0) (hst : X'.stack = X.stack) (hW : ∀ a, X.W a → X'.W a) :
    Run X' s σ o vs := by
  obtain ⟨s0, W, stack⟩ := X
  obtain ⟨s0', W', stack'⟩ := X'
  cases h0; cases hst
  exact ⟨h.is, h.frame.mono hW, h.sp, h.fit, h.words⟩

/-- A state whose stack already holds the words `vs` starts a run. -/
theorem Run.resume {W : Addr → Prop} {stack : HostSpan} {s : State} {o : Nat} {r : Addr}
    {vs : List (BitVec 64)}
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hss : s.thread.shstk = none) (hna : X86PrivNoAlias s.proc.mm.mem)
    (hrip : s.cpu.rip = r)
    (hrsp : s.cpu.gpr.get rsp = Addr.add stack.base o) (ho : o + 8 * vs.length ≤ stack.len)
    (hw : ∀ i (hi : i < vs.length), rd64 s.proc.mm.mem (Addr.add stack.base (o + 8 * i)) = vs[i]) :
    Run ⟨s, W, stack⟩ s
      ⟨r, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ o vs :=
  ⟨⟨hrip, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩, MemFrame.refl hna, hrsp, ho, hw⟩

variable {rip rip' : Addr} {g g' : Gprs} {mem : ZellicX86.Memory} {vec vec' : VecRegs}
  {cf zf cf' zf' : Bool} {o : Nat} {vs : List (BitVec 64)}

/-- A step that stores a word outside the native stack. -/
theorem Run.store {a : Addr} {bs : List Byte}
    (h : Run X s ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (hstep : ExecSteps prof 1 s (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rip', g, writeBytes mem a bs, vec, cf, zf⟩))
    (hW : ∀ i, i < bs.length → X.W (Addr.add a i))
    (hsep : ∀ i, i < bs.length → ∀ j, j < X.stack.len → Addr.add a i ≠ Addr.add X.stack.base j) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨rip', g, writeBytes mem a bs, vec, cf, zf⟩ o vs) := by
  refine hstep.mono fun s' hs => ⟨hs, h.frame.write a bs hW, h.sp, h.fit, ?_⟩
  intro i hi
  have hfit := h.fit
  refine (rd64_congr fun j hj => ?_).trans (h.words i hi)
  rw [addr_add_add]
  exact x86_readByte_writeBytes_other _ _ _ _ h.frame.noalias
    (fun k hk => (hsep k hk _ (by omega)).symm)

/-- A step that pushes the word `v`. -/
theorem Run.pushed (hX : ActOk prof.feat X) {v : BitVec 64}
    (h : Run X s ⟨rip, g, mem, vec, cf, zf⟩ (o + 8) vs)
    (hstep : ExecSteps prof 1 s (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rip', g.set rsp (Addr.add X.stack.base o), wr64 mem (Addr.add X.stack.base o) v,
        vec, cf, zf⟩))
    (hW : ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i)) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨rip', g.set rsp (Addr.add X.stack.base o), wr64 mem (Addr.add X.stack.base o) v,
        vec, cf, zf⟩ o (v :: vs)) := by
  have hfit := h.fit
  refine hstep.mono fun s' hs => ⟨hs, h.frame.wr64 _ _ hW,
    (gprs_get_set_self g rsp (Addr.add X.stack.base o) : (g.set rsp _).get rsp = _),
    by simp only [List.length_cons]; omega, ?_⟩
  intro i hi
  have hna := h.frame.noalias
  show rd64 (wr64 mem (Addr.add X.stack.base o) v) (Addr.add X.stack.base (o + 8 * i)) =
    (v :: vs)[i]
  cases i with
  | zero =>
    have hnat := span_add_toNat hX.canon (i := o) (by omega)
    have hcan := hX.canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    rw [show o + 8 * 0 = o by omega,
      rd64_wr64_same hna (by rw [hnat]; omega) (fun j hj => by
        rw [addr_add_add]; exact h.frame.mapped hX.write (by omega))]
    rfl
  | succ j =>
    simp only [List.length_cons] at hi
    rw [rd64_wr64_other hna (sep_span hX.canon (by omega) (by omega) (by omega)),
      show o + 8 * (j + 1) = o + 8 + 8 * j by omega]
    exact h.words j (by omega)

end RunMore

#trjitt_verify_axioms Run.store
#trjitt_verify_axioms Run.pushed

/-! ## 2. The callback block's code -/

/-- The callback block at helper offset `445`, without the `call rel32` of the refresh helper at
    offset `574`, and the failed-callback tail at offset `603`. -/
structure CowCodeP (P : Nat → List Byte → Prop) : Prop where
  ctx     : P 445 (Trjitt.Emit.X64Encoder.mov64rm r13 rsp 64)
  tramp   : P 450 (Trjitt.Emit.X64Encoder.mov64rm r14 r13 0xB0)
  testCu  : P 457 (Trjitt.Emit.X64Encoder.test64rr r15 r15)
  jgeCu   : P 460 (jccRel8 .ge 3)
  drop    : P 462 (alu32rr .xor r14 r14)
  test    : P 465 (Trjitt.Emit.X64Encoder.test64rr r14 r14)
  jeNull  : P 468 (jccRel32 .e (-42))
  pushRax : P 474 (Trjitt.Emit.X64Encoder.push64 rax)
  pushRcx : P 475 (Trjitt.Emit.X64Encoder.push64 rcx)
  pushRdx : P 476 (Trjitt.Emit.X64Encoder.push64 rdx)
  pushRsi : P 477 (Trjitt.Emit.X64Encoder.push64 rsi)
  pushRdi : P 478 (Trjitt.Emit.X64Encoder.push64 rdi)
  pushR8  : P 479 (Trjitt.Emit.X64Encoder.push64 r8)
  pushR9  : P 481 (Trjitt.Emit.X64Encoder.push64 r9)
  arg     : P 483 (Trjitt.Emit.X64Encoder.mov64rr rdi r13)
  stCu    : P 486 (Trjitt.Emit.X64Encoder.mov64mr rdi 0x58 r15)
  stVaddr : P 490 (Trjitt.Emit.X64Encoder.mov64mr rdi 0xF8 rax)
  stLen   : P 497 (Trjitt.Emit.X64Encoder.mov32mr rdi 0x100 rcx)
  stKind  : P 503 (Trjitt.Emit.X64Encoder.mov32mi rdi 0x104 2)
  stExit  : P 513 (Trjitt.Emit.X64Encoder.mov32mi rdi 0x60 0)
  getX5   : P 520 (movqGprFromXmmBytes rax 5)
  pushX5  : P 525 (Trjitt.Emit.X64Encoder.push64 rax)
  getX6   : P 526 (movqGprFromXmmBytes rax 6)
  pushX6  : P 531 (Trjitt.Emit.X64Encoder.push64 rax)
  call    : P 532 (Trjitt.Emit.X64Encoder.callReg r14)
  popX6   : P 535 (Trjitt.Emit.X64Encoder.pop64 rax)
  setX6   : P 536 (movqXmmFromGprBytes 6 rax)
  popX5   : P 541 (Trjitt.Emit.X64Encoder.pop64 rax)
  setX5   : P 542 (movqXmmFromGprBytes 5 rax)
  ldCu    : P 547 (Trjitt.Emit.X64Encoder.mov64rm r15 r13 0x58)
  ldExit  : P 551 (Trjitt.Emit.X64Encoder.mov32rm rax r13 0x60)
  tstExit : P 555 (Trjitt.Emit.X64Encoder.test32rr rax rax)
  jneFail : P 557 (jccRel32 .ne 40)
  argRef  : P 563 (Trjitt.Emit.X64Encoder.mov64rr rdi r13)
  entRsp  : P 566 (Trjitt.Emit.X64Encoder.mov64rm rsi rsp 160)
  popR9   : P 579 (Trjitt.Emit.X64Encoder.pop64 r9)
  popR8   : P 581 (Trjitt.Emit.X64Encoder.pop64 r8)
  popRdi  : P 583 (Trjitt.Emit.X64Encoder.pop64 rdi)
  popRsi  : P 584 (Trjitt.Emit.X64Encoder.pop64 rsi)
  popRdx  : P 585 (Trjitt.Emit.X64Encoder.pop64 rdx)
  popRcx  : P 586 (Trjitt.Emit.X64Encoder.pop64 rcx)
  popRax  : P 587 (Trjitt.Emit.X64Encoder.pop64 rax)
  popR14  : P 588 (Trjitt.Emit.X64Encoder.pop64 r14)
  popR13  : P 590 (Trjitt.Emit.X64Encoder.pop64 r13)
  popR12  : P 592 (Trjitt.Emit.X64Encoder.pop64 r12)
  popR10  : P 594 (Trjitt.Emit.X64Encoder.pop64 r10)
  popR11  : P 596 (Trjitt.Emit.X64Encoder.pop64 r11)
  jmpTop  : P 598 (jmpRel32 (-603))
  fpopR9  : P 603 (Trjitt.Emit.X64Encoder.pop64 r9)
  fpopR8  : P 605 (Trjitt.Emit.X64Encoder.pop64 r8)
  fpopRdi : P 607 (Trjitt.Emit.X64Encoder.pop64 rdi)
  fpopRsi : P 608 (Trjitt.Emit.X64Encoder.pop64 rsi)
  fpopRdx : P 609 (Trjitt.Emit.X64Encoder.pop64 rdx)
  fpopRcx : P 610 (Trjitt.Emit.X64Encoder.pop64 rcx)
  fpopRax : P 611 (Trjitt.Emit.X64Encoder.pop64 rax)
  fjmp    : P 612 (jmpRel32 (-185))

theorem CowCodeP.imp {P Q : Nat → List Byte → Prop} (h : ∀ k bs, P k bs → Q k bs)
    (c : CowCodeP P) : CowCodeP Q := by
  cases c; constructor <;> (apply h; assumption)

/-- The callback block's code is in place wherever the production store helper is loaded. -/
theorem cowCode_of_helperAt {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {disp : Int32}
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : X64StoreFaultLayout.StoreHelperAt buf off disp) :
    CowCodeP (InsnAt feat s env off) := by
  constructor <;>
    exact insnAt_of_helperAt hload hlen h _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

#trjitt_verify_axioms cowCode_of_helperAt

/-- An image stays loaded across anything that keeps the bytes and rights of the code span. -/
theorem loaded_kept {feat : Features} {s t : State} {env : HostEnv} {buf : ByteArray}
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (hpk : t.cpu.pkru = s.cpu.pkru)
    (hk : SpanKept env.code s.proc.mm.mem t.proc.mm.mem) :
    Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 feat t env.code.base buf := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hload i hi
  obtain ⟨k1, k2⟩ := hk i (by omega)
  exact ⟨h1, by rw [hpk, k2]; exact h2, by rw [k1]; exact h3⟩

/-! ## 3. From the helper's entry to the callback block -/

section Cow

variable {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {off lo width : Nat} {vaddr : UInt64}

/-- A store that needs the host reaches the callback block with the five registers the search
    uses saved on the stack and everything else as at entry. -/
theorem store_to_cow
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hK : CowCodeP (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hneed : NeedsHost L vaddr width) :
    ExecReach prof s (fun s' => ∃ r10v r11v r12v r13v r14v mem' cf' zf',
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) 445,
          searchRegs ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx)
            (Addr.add env.stack.base lo) r10v r11v r12v r13v r14v,
          mem', s.cpu.vec, cf', zf'⟩ lo
        [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
          s.cpu.gpr.get r11]) := by
  obtain ⟨hnowrap, hflat, i, hcand, hwhy⟩ := hneed
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  have hcow : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 445) = true :=
    (codeK_of_insnAt (hi := lo + 40) henv (by omega) _ _ hK.ctx).canon (by decide +kernel)
  have hrcx : ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx =
      BitVec.ofNat 64 width := hE.rcx
  refine ExecReach.trans (store_to_located hE hrip hrax hC hm hnowrap hflat hcand) ?_
  rintro s1 ⟨r10v, r14v, m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_bounds F C.ext hcand.lt h1) ?_
  rintro s2 ⟨c2, z2, hin, hout⟩
  rw [hrcx] at hin hout
  rcases hwhy with ⟨hbd, hfl⟩ | ⟨hbd, hfl⟩
  · refine (ext_perm_cow F C.ext hcand.lt hfl hcow
      (hin ((ext_inbounds_iff hE.wlt hcand.le).mpr hbd))).mono ?_
    rintro s3 ⟨_, _, _, h3⟩
    exact ⟨_, _, _, _, _, _, _, _, h3⟩
  · refine (ext_grow_cow F C.ext hcand.lt hfl hcow
      (hout (fun h => hbd ((ext_inbounds_iff hE.wlt hcand.le).mp h)))).mono ?_
    rintro s3 ⟨_, _, _, h3⟩
    exact ⟨_, _, _, _, _, _, _, _, h3⟩

theorem sext_i32_0xB0 : (0xB0 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0xB0 := by
  decide +kernel
theorem sext_i32_0x58 : (0x58 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x58 := by
  decide +kernel
theorem sext_i32_0x60 : (0x60 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x60 := by
  decide +kernel
theorem sext_i32_0xF8 : (0xF8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0xF8 := by
  decide +kernel
theorem sext_i32_0x100 : (0x100 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x100 := by
  decide +kernel
theorem sext_i32_0x104 : (0x104 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x104 := by
  decide +kernel

/-- Where the helper calls: the trampoline, or nowhere when the meter is below 0. -/
def gated (cu tr : BitVec 64) : BitVec 64 := if cu.toInt < 0 then 0 else tr

/-- The head of the block: `r13 = ctx`, `r14` the gated trampoline, `ZF` whether that is null. -/
theorem cow_head {X : Act} {ctx : Addr} {n : Nat} {tab : Addr} {ext : Nat → ExtEntry}
    {st : State} {e : Addr} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    {vs : List (BitVec 64)}
    (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {r10v r11v r12v r13v r14v tr : BitVec 64}
    (htr : rd64 X.s0.proc.mm.mem (Addr.add ctx 0xB0) = tr)
    (h : Run X st ⟨Addr.add e 445,
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecReach prof st (fun s' => Run X s' ⟨Addr.add e 468,
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx (gated (g.get r15) tr),
      mem, vec, false, gated (g.get r15) tr &&& gated (g.get r15) tr == 0⟩ lo vs) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  have hpre : ExecSteps prof 2 st (fun s2 => Run X s2 ⟨Addr.add e 457,
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx tr, mem, vec, cf, zf⟩ lo vs) := by
    kstep (Run.load64 h r13 rsp 64 450 X.stack (lo + 64) ctx C.ctx hX.read (by omega)
      (ea_off rfl sext_i32_64) ((h.kept64 F.slotK).trans F.slot)) => s1 h1
    exact Run.load64 h1 r14 r13 0xB0 457 ⟨ctx, 0x918⟩ 0xB0 tr C.tramp F.ctxR
      (show 0xB0 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0xB0)
      ((h1.kept64 (F.ctxK 0xB0 8 (by decide))).trans htr)
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s2 h2
  have hcu : (searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx tr).get r15 = g.get r15 := rfl
  have h3 := K.test_jge8 h2.is r15 3 460 462 465
    (fun s1 e1 e2 => ⟨(h2.code C.testCu).of_same_mem_pkru e1 e2, (h2.code C.jgeCu).of_same_mem_pkru e1 e2⟩)
    (tgt_fwd _ _ 3 _ (by decide +kernel)) (C.test.canon (by decide +kernel))
  rw [hcu] at h3
  refine ExecReach.trans (ExecReach.of_steps h3) fun s3 i3 => ?_
  have h3 : Run X s3 ⟨_, _, _, _, _, _⟩ lo vs := ⟨i3, h2.frame, h2.sp, h2.fit, h2.words⟩
  unfold gated
  by_cases hlow : (g.get r15).toInt < 0
  · simp only [hlow, ↓reduceIte] at h3 ⊢
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 (K.xor32rr h3.is r14 r14 465 (h3.code C.drop)) rfl))
      fun s4 h4 => ?_
    rw [xor_self_zext] at h4
    exact (ExecReach.of_steps (Run.reg h4 (K.test64rr h4.is r14 r14 468 (h4.code C.test)) rfl)).mono
      fun s5 h5 => h5
  · simp only [hlow, ↓reduceIte] at h3 ⊢
    exact (ExecReach.of_steps (Run.reg h3 (K.test64rr h3.is r14 r14 468 (h3.code C.test)) rfl)).mono
      fun s5 h5 => h5

/-- With a null trampoline, or a meter below 0, the helper gives up: it returns `0`. -/
theorem cow_null
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hK : CowCodeP (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hneed : NeedsHost L vaddr width)
    (htr : gated (s.cpu.gpr.get r15) (env.tramp s.proc.mm.mem) = 0) :
    ExecReach prof s (Exit env (lo + 40) s 0) := by
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have K' := hK.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  refine ExecReach.trans (store_to_cow hE hrip hrax hC hK hm hneed) ?_
  rintro s1 ⟨_, _, _, _, _, m1, c1, z1, h1⟩
  refine ExecReach.trans (cow_head F K' (tr := env.tramp s.proc.mm.mem) rfl h1) ?_
  intro s2 h2
  have he : gated (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get r15)
      (env.tramp s.proc.mm.mem) = 0 := htr
  have hj := K.jcc32_taken h2.is .e (-42) 474 432 (h2.code K'.jeNull) rfl (cc_e_t (by rw [he]; decide))
    (tgt_abs _ 474 432 _ (by decide +kernel)) (C.ext.fpop14.canon (by decide +kernel))
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h2 hj rfl)) ?_
  intro s3 h3
  exact (ext_fail F C.ext h3).mono fun s' hs => exit_of_extExit hs

end Cow

#trjitt_verify_axioms store_to_cow
#trjitt_verify_axioms cow_null
/-! ## 4. Saving the registers and calling the host -/

/-- What the helper may write up to the host call: the native stack below its entry `rsp`, and
    the context's meter, exit code and fault fields. -/
def CallbackW (env : HostEnv) (hi : Nat) (a : Addr) : Prop :=
  StackBelow env hi a ∨
  (env.ctx.toNat + 0x58 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x64) ∨
  (env.ctx.toNat + 0xF8 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x108)

/-- The fault arguments stand in the context at `ctx`. -/
structure CtxArgs (ctx : Addr) (mem : ZellicX86.Memory) (cu va : BitVec 64) (len : BitVec 32) :
    Prop where
  cu    : rd64 mem (Addr.add ctx 0x58) = cu
  vaddr : rd64 mem (Addr.add ctx 0xF8) = va
  len   : rd32 mem (Addr.add ctx 0x100) = len
  kind  : rd32 mem (Addr.add ctx 0x104) = 2
  exit0 : rd32 mem (Addr.add ctx 0x60) = 0

/-- What the context stores need of the activation: a canonical writable context apart from the
    native stack, whose scratch fields may be written. -/
structure CtxFrame (feat : Features) (X : Act) (ctx : Addr) : Prop where
  canon : (⟨ctx, 0x918⟩ : HostSpan).canonicalLa48
  write : X86SpanPerm feat X.s0 ⟨ctx, 0x918⟩ .write
  apart : (⟨ctx, 0x918⟩ : HostSpan).disjoint X.stack
  lowW  : ∀ i, 0x58 ≤ i → i < 0x64 → X.W (Addr.add ctx i)
  highW : ∀ i, 0xF8 ≤ i → i < 0x108 → X.W (Addr.add ctx i)

section Callee

variable {prof : Profile} {X : Act} {st : State} {e ctx : Addr} {q : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {vs : List (BitVec 64)}

theorem CtxFrame.sep (F : CtxFrame prof.feat X ctx) (hX : ActOk prof.feat X) {o n : Nat}
    (h : o + n ≤ 0x918) : ∀ i, i < n → ∀ j, j < X.stack.len →
      Addr.add (Addr.add ctx o) i ≠ Addr.add X.stack.base j := by
  intro i hi j hj heq
  have h1 := span_add_toNat F.canon (i := o + i) (by show o + i ≤ 0x918; omega)
  have h2 := span_add_toNat hX.canon (i := j) (by omega)
  have hd := F.apart
  unfold HostSpan.disjoint at hd
  dsimp only at h1 hd
  rw [addr_add_add] at heq
  rw [heq, h2] at h1
  omega

/-- The seven register saves and `rdi := ctx`. -/
theorem cow_saves (hX : ActOk prof.feat X)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 80 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (h13 : g.get r13 = ctx)
    (h : Run X st ⟨Addr.add e 474, g, mem, vec, cf, zf⟩ (q + 80) vs) :
    ExecSteps prof 8 st (fun s' => ∃ mem',
      Run X s' ⟨Addr.add e 486, (g.set rsp (Addr.add X.stack.base (q + 24))).set rdi ctx,
        mem', vec, cf, zf⟩ (q + 24)
        (g.get r9 :: g.get r8 :: g.get rdi :: g.get rsi :: g.get rdx :: g.get rcx ::
          g.get rax :: vs)) := by
  kstep (Run.push hX h rax 475 C.pushRax (hW (q + 72) (by omega) (by omega))) => s1 h1
  kstep (Run.push hX h1 rcx 476 C.pushRcx (hW (q + 64) (by omega) (by omega))) => s2 h2
  kstep (Run.push hX h2 rdx 477 C.pushRdx (hW (q + 56) (by omega) (by omega))) => s3 h3
  kstep (Run.push hX h3 rsi 478 C.pushRsi (hW (q + 48) (by omega) (by omega))) => s4 h4
  kstep (Run.push hX h4 rdi 479 C.pushRdi (hW (q + 40) (by omega) (by omega))) => s5 h5
  kstep (Run.push hX h5 r8 481 C.pushR8 (hW (q + 32) (by omega) (by omega))) => s6 h6
  kstep (Run.push hX h6 r9 483 C.pushR9 (hW (q + 24) (by omega) (by omega))) => s7 h7
  have h8 := K.mov64rr h7.is rdi r13 486 (h7.code C.arg)
  refine (Run.reg h7 h8 (by kit_rsp)).mono ?_
  intro s8 h8
  kit_norm at h8
  exact ⟨_, h8.congr_g (by kit_gext h13)⟩

/-- The five stores leave the fault arguments, whatever the memory before them. -/
theorem ctxArgs_stored {W : Addr → Prop} {s0 : State} {feat : Features}
    (hcan : (⟨ctx, 0x918⟩ : HostSpan).canonicalLa48)
    (hwr : X86SpanPerm feat s0 ⟨ctx, 0x918⟩ .write)
    (h : MemFrame W s0.proc.mm.mem mem) (cu va : BitVec 64) (len : BitVec 32) :
    CtxArgs ctx (wr32 (wr32 (wr32 (wr64 (wr64 mem (Addr.add ctx 0x58) cu) (Addr.add ctx 0xF8) va)
      (Addr.add ctx 0x100) len) (Addr.add ctx 0x104) 2) (Addr.add ctx 0x60) 0) cu va len := by
  have hb : ctx.toNat + 0x918 < 2 ^ 47 := hcan
  have f0 : MemFrame (fun _ => True) s0.proc.mm.mem mem := h.mono fun _ _ => trivial
  have f1 := f0.wr64 (Addr.add ctx 0x58) cu fun _ _ => trivial
  have f2 := f1.wr64 (Addr.add ctx 0xF8) va fun _ _ => trivial
  have f3 := f2.wr32 (Addr.add ctx 0x100) len fun _ _ => trivial
  have f4 := f3.wr32 (Addr.add ctx 0x104) 2 fun _ _ => trivial
  have nw : ∀ o' n, o' + n ≤ 0x918 → (Addr.add ctx o').toNat + n ≤ 2 ^ 64 := fun o' n h1 => by
    have := span_add_toNat hcan (i := o') (by show o' ≤ 0x918; omega)
    dsimp only at this
    omega
  have sp : ∀ (o1 n1 o2 n2 : Nat), o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1 → o1 + n1 ≤ 0x918 →
      o2 + n2 ≤ 0x918 → Sep (Addr.add ctx o1) n1 (Addr.add ctx o2) n2 :=
    fun o1 n1 o2 n2 h1 h2 h3 => sep_span (sp := ⟨ctx, 0x918⟩) hcan h1 h2 h3
  have mp : ∀ {m' : ZellicX86.Memory}, MemFrame (fun _ => True) s0.proc.mm.mem m' →
      ∀ o' n, o' + n ≤ 0x918 → ∀ k, k < n →
        (m'.map (pageOf (Addr.add (Addr.add ctx o') k))).isSome = true :=
    fun hr o' n h1 k hk => by
      rw [addr_add_add]
      exact hr.mapped (sp := ⟨ctx, 0x918⟩) hwr (show o' + k < 0x918 by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rd64_wr32_other f4.noalias (sp 0x58 8 0x60 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f3.noalias (sp 0x58 8 0x104 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f2.noalias (sp 0x58 8 0x100 4 (by decide) (by decide) (by decide)),
      rd64_wr64_other f1.noalias (sp 0x58 8 0xF8 8 (by decide) (by decide) (by decide)),
      rd64_wr64_same f0.noalias (nw 0x58 8 (by decide)) (mp f0 0x58 8 (by decide))]
  · rw [rd64_wr32_other f4.noalias (sp 0xF8 8 0x60 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f3.noalias (sp 0xF8 8 0x104 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f2.noalias (sp 0xF8 8 0x100 4 (by decide) (by decide) (by decide)),
      rd64_wr64_same f1.noalias (nw 0xF8 8 (by decide)) (mp f1 0xF8 8 (by decide))]
  · rw [rd32_wr32_other f4.noalias (sp 0x100 4 0x60 4 (by decide) (by decide) (by decide)),
      rd32_wr32_other f3.noalias (sp 0x100 4 0x104 4 (by decide) (by decide) (by decide)),
      rd32_wr32_same f2.noalias (nw 0x100 4 (by decide)) (mp f2 0x100 4 (by decide))]
  · rw [rd32_wr32_other f4.noalias (sp 0x104 4 0x60 4 (by decide) (by decide) (by decide)),
      rd32_wr32_same f3.noalias (nw 0x104 4 (by decide)) (mp f3 0x104 4 (by decide))]
  · rw [rd32_wr32_same f4.noalias (nw 0x60 4 (by decide)) (mp f4 0x60 4 (by decide))]

/-- A step that stores a 64-bit word in the context. -/
theorem Run.ctx64 (F : CtxFrame prof.feat X ctx) (hX : ActOk prof.feat X) {rip rip' : Addr}
    {o d : Nat} {v : BitVec 64} (hd : d + 8 ≤ 0x918)
    (hW : ∀ i, i < 8 → X.W (Addr.add (Addr.add ctx d) i))
    (h : Run X st ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (t : ExecSteps prof 1 st (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rip', g, wr64 mem (Addr.add ctx d) v, vec, cf, zf⟩)) :
    ExecSteps prof 1 st (fun s' => Run X s'
      ⟨rip', g, wr64 mem (Addr.add ctx d) v, vec, cf, zf⟩ o vs) :=
  Run.store (bs := toBytesLE v 8) h t (by rw [zellicX86_toBytesLE_length]; exact hW)
    (by rw [zellicX86_toBytesLE_length]; exact F.sep hX hd)

/-- A step that stores a 32-bit word in the context. -/
theorem Run.ctx32 (F : CtxFrame prof.feat X ctx) (hX : ActOk prof.feat X) {rip rip' : Addr}
    {o d : Nat} {v : BitVec 32} (hd : d + 4 ≤ 0x918)
    (hW : ∀ i, i < 4 → X.W (Addr.add (Addr.add ctx d) i))
    (h : Run X st ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (t : ExecSteps prof 1 st (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rip', g, wr32 mem (Addr.add ctx d) v, vec, cf, zf⟩)) :
    ExecSteps prof 1 st (fun s' => Run X s'
      ⟨rip', g, wr32 mem (Addr.add ctx d) v, vec, cf, zf⟩ o vs) :=
  Run.store (bs := toBytesLE v 4) h t (by rw [zellicX86_toBytesLE_length]; exact hW)
    (by rw [zellicX86_toBytesLE_length]; exact F.sep hX hd)

/-- The five context stores: meter, fault address, length and kind, and a zero exit code. -/
theorem cow_args (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs)) {o : Nat}
    (hdi : g.get rdi = ctx)
    (h : Run X st ⟨Addr.add e 486, g, mem, vec, cf, zf⟩ o vs) :
    ExecSteps prof 5 st (fun s' => ∃ mem',
      Run X s' ⟨Addr.add e 520, g, mem', vec, cf, zf⟩ o vs ∧
      CtxArgs ctx mem' (g.get r15) (g.get rax) ((g.get rcx).setWidth 32)) := by
  have low : ∀ o' n, 0x58 ≤ o' → o' + n ≤ 0x64 → ∀ i, i < n →
      X.W (Addr.add (Addr.add ctx o') i) := fun o' n h1 h2 i hi => by
    rw [addr_add_add]; exact F.lowW _ (by omega) (by omega)
  have high : ∀ o' n, 0xF8 ≤ o' → o' + n ≤ 0x108 → ∀ i, i < n →
      X.W (Addr.add (Addr.add ctx o') i) := fun o' n h1 h2 i hi => by
    rw [addr_add_add]; exact F.highW _ (by omega) (by omega)
  have t1 := K.mov64mr h.is rdi 0x58 r15 490 ⟨ctx, 0x918⟩ 0x58 (h.code C.stCu) (h.perm F.write)
    (by show 0x58 + 8 ≤ 0x918; decide) (ea_base hdi sext_i32_0x58)
  refine ExecSteps.step (Run.ctx64 F hX (d := 0x58) (by decide)
    (low 0x58 8 (by decide) (by decide)) h t1) ?_
  intro s1 h1
  have t2 := K.mov64mr h1.is rdi 0xF8 rax 497 ⟨ctx, 0x918⟩ 0xF8 (h1.code C.stVaddr)
    (h1.perm F.write) (by show 0xF8 + 8 ≤ 0x918; decide) (ea_base hdi sext_i32_0xF8)
  refine ExecSteps.step (Run.ctx64 F hX (d := 0xF8) (by decide)
    (high 0xF8 8 (by decide) (by decide)) h1 t2) ?_
  intro s2 h2
  have t3 := K.mov32mr h2.is rdi 0x100 rcx 503 ⟨ctx, 0x918⟩ 0x100 (h2.code C.stLen)
    (h2.perm F.write) (by show 0x100 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x100)
  refine ExecSteps.step (Run.ctx32 F hX (d := 0x100) (by decide)
    (high 0x100 4 (by decide) (by decide)) h2 t3) ?_
  intro s3 h3
  have t4 := K.mov32mi h3.is rdi 0x104 2 513 ⟨ctx, 0x918⟩ 0x104 (h3.code C.stKind)
    (h3.perm F.write) (by show 0x104 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x104)
  refine ExecSteps.step (Run.ctx32 F hX (d := 0x104) (by decide)
    (high 0x104 4 (by decide) (by decide)) h3 t4) ?_
  intro s4 h4
  have t5 := K.mov32mi h4.is rdi 0x60 0 520 ⟨ctx, 0x918⟩ 0x60 (h4.code C.stExit)
    (h4.perm F.write) (by show 0x60 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x60)
  refine (Run.ctx32 F hX (d := 0x60) (by decide)
    (low 0x60 4 (by decide) (by decide)) h4 t5).mono ?_
  intro s5 h5
  exact ⟨_, h5, ctxArgs_stored F.canon F.write h.frame _ _ _⟩

theorem CtxArgs.push (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    {cu va v : BitVec 64} {len : BitVec 32} {o : Nat} (h : CtxArgs ctx mem cu va len)
    (hna : X86PrivNoAlias mem) (ho : o + 8 ≤ X.stack.len) :
    CtxArgs ctx (wr64 mem (Addr.add X.stack.base o) v) cu va len := by
  have sp : ∀ o' n, o' + n ≤ 0x918 → Sep (Addr.add ctx o') n (Addr.add X.stack.base o) 8 :=
    fun o' n h1 i hi j hj => by
      rw [addr_add_add X.stack.base]; exact F.sep hX h1 i hi _ (by omega)
  exact ⟨(rd64_wr64_other hna (sp _ _ (by decide))).trans h.cu,
    (rd64_wr64_other hna (sp _ _ (by decide))).trans h.vaddr,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.len,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.kind,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.exit0⟩

/-- The two vector spills and the call: control is at the trampoline with the return address
    `e + 535` on the stack. -/
theorem cow_call (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 80 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    {cu va : BitVec 64} {len : BitVec 32} (ha : CtxArgs ctx mem cu va len)
    (h : Run X st ⟨Addr.add e 520, g, mem, vec, cf, zf⟩ (q + 24) vs)
    (hcan : Addr.canonical prof.feat.la57 (g.get r14) = true) :
    ExecSteps prof 5 st (fun s' => ∃ mem',
      Run X s' ⟨g.get r14,
        (g.set rsp (Addr.add X.stack.base q)).set rax ((vec.zmm (xmmOf 6)).setWidth 64),
        mem', vec, cf, zf⟩ q
        (Addr.add e 535 :: (vec.zmm (xmmOf 6)).setWidth 64 ::
          (vec.zmm (xmmOf 5)).setWidth 64 :: vs) ∧
      CtxArgs ctx mem' cu va len) := by
  have hfit := h.fit
  kreg h (K.movqGprFromXmm h.is rax 5 525 (h.code C.getX5)) => s1 h1
  kstep (Run.push hX h1 rax 526 C.pushX5 (hW (q + 16) (by omega) (by omega))) => s2 h2
  have a2 := ha.push hX F (o := q + 16) (v := (vec.zmm (xmmOf 5)).setWidth 64) h1.frame.noalias
    (by omega)
  kreg h2 (K.movqGprFromXmm h2.is rax 6 531 (h2.code C.getX6)) => s3 h3
  kstep (Run.push hX h3 rax 532 C.pushX6 (hW (q + 8) (by omega) (by omega))) => s4 h4
  have a4 := a2.push hX F (o := q + 8) (v := (vec.zmm (xmmOf 6)).setWidth 64) h3.frame.noalias
    (by omega)
  have t5 := K.callReg h4.is r14 535 X.stack q (h4.code C.call) (h4.perm hX.write) (by omega)
    h4.sp hcan
  refine (Run.pushed hX h4 t5 (hW q (by omega) (by omega))).mono ?_
  intro s5 h5
  kit_norm at h5
  exact ⟨_, by kit_norm_goal; exact h5, a4.push hX F h4.frame.noalias (by omega)⟩

/-- The block from the null test to the trampoline, over any register file with `r13 = ctx`. -/
theorem cow_block (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 80 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (h13 : g.get r13 = ctx)
    (hcan : Addr.canonical prof.feat.la57 (g.get r14) = true)
    (h : Run X st ⟨Addr.add e 474, g, mem, vec, cf, zf⟩ (q + 80) vs) :
    ExecReach prof st (fun s' => ∃ g' mem',
      Run X s' ⟨g.get r14, g', mem', vec, cf, zf⟩ q
        (Addr.add e 535 :: (vec.zmm (xmmOf 6)).setWidth 64 :: (vec.zmm (xmmOf 5)).setWidth 64 ::
          g.get r9 :: g.get r8 :: g.get rdi :: g.get rsi :: g.get rdx :: g.get rcx ::
          g.get rax :: vs) ∧
      CtxArgs ctx mem' (g.get r15) (g.get rax) ((g.get rcx).setWidth 32) ∧
      g'.get rdi = ctx ∧ g'.get r13 = g.get r13 ∧ g'.get rbx = g.get rbx ∧
      g'.get rbp = g.get rbp) := by
  refine ExecReach.trans (ExecReach.of_steps (cow_saves hX C hW h13 h)) ?_
  rintro s4 ⟨m4, h4⟩
  refine ExecReach.trans (ExecReach.of_steps (cow_args hX F C rfl h4)) ?_
  rintro s5 ⟨m5, h5, a5⟩
  refine (ExecReach.of_steps (cow_call hX F C hW a5 h5 hcan)).mono ?_
  rintro s6 ⟨m6, h6, a6⟩
  exact ⟨_, m6, h6, a6, rfl, rfl, rfl, rfl⟩

end Callee

#trjitt_verify_axioms cow_saves
#trjitt_verify_axioms cow_args
#trjitt_verify_axioms cow_call

/-- What a store helper's host callback needs of the entry state beyond `Entry`.

    * `align`: `rsp` is 16-byte aligned at the helper's first byte, as after the slow path's one
      push and its `call`. The callee then sees `rsp + 8` aligned.
    * `below`: the entry frame at `stack.base + top` starts at least 16 bytes above that `rsp`,
      so its window tables lie above every stack word the helper reads.
    * `room`: the stack span holds the 216-byte entry frame, the six registers the prologue saved
      and the image's return address.
    * `entryRsp`: the current frame's `entry_rsp` slot holds the address of the entry frame.
    * `tramp`: the context's trampoline is set, canonical and outside the code image. With a null
      trampoline the helper refuses every such store.

    `Entry.room` already covers the block's own pushes, which reach 120 bytes below `rsp`. -/
structure CallbackReady (feat : Features) (env : HostEnv) (hi top : Nat) (s : State) : Prop where
  align    : (env.stack.base.toNat + hi) % 16 = 0
  below    : hi + 16 ≤ top
  room     : top + 272 ≤ env.stack.len
  entryRsp : rd64 s.proc.mm.mem (Addr.add env.stack.base (hi + 64)) =
               Addr.add env.stack.base top
  tramp    : TrampOk feat env s.proc.mm.mem

theorem TrampOk.of_eq {feat : Features} {env : HostEnv} {mem mem' : ZellicX86.Memory}
    (h : env.tramp mem' = env.tramp mem) (ht : TrampOk feat env mem) : TrampOk feat env mem' :=
  ⟨by rw [h]; exact ht.ne, by rw [h]; exact ht.canon, by rw [h]; exact ht.out⟩

/-- Writes to the native stack keep the trampoline. -/
theorem TrampOk.of_stackFrame {feat : Features} {env : HostEnv} {s : State}
    {mem mem' : ZellicX86.Memory} (henv : EnvOk feat env s)
    (hrd : ∀ a : Addr, ¬ (env.stack.base.toNat ≤ a.toNat ∧
      a.toNat < env.stack.base.toNat + env.stack.len) → mem'.readByte a = mem.readByte a)
    (ht : TrampOk feat env mem) : TrampOk feat env mem' := by
  refine TrampOk.of_eq (rd64_congr fun i hi => hrd _ ?_) ht
  rw [addr_add_add]
  have hn := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i)
    (by show 0xB0 + i ≤ 0x918; omega)
  have hd := henv.ctx_stack
  unfold HostSpan.disjoint at hd
  dsimp only [HostEnv.ctxSpan] at hn hd
  omega

/-- The words on the native stack when the host is entered, from `rsp` up: the return address
    into the helper at `ret`, the low halves of `xmm6` and `xmm5`, and the twelve registers. -/
def calleeWords (s : State) (ret : Addr) : List (BitVec 64) :=
  [ret, xmmLo s 6, xmmLo s 5, s.cpu.gpr.get r9, s.cpu.gpr.get r8, s.cpu.gpr.get rdi,
    s.cpu.gpr.get rsi, s.cpu.gpr.get rdx, s.cpu.gpr.get rcx, s.cpu.gpr.get rax,
    s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
    s.cpu.gpr.get r11]

/-- The state at the callee's first instruction, seen from the helper's entry state `s`. -/
structure AtCallee (env : HostEnv) (q : Nat) (ret : Addr) (s s1 : State) : Prop where
  pkru  : s1.cpu.pkru = s.cpu.pkru
  shstk : s1.thread.shstk = none
  rsp   : s1.cpu.gpr.get rsp = Addr.add env.stack.base q
  r13   : s1.cpu.gpr.get r13 = env.ctx
  rbx   : s1.cpu.gpr.get rbx = s.cpu.gpr.get rbx
  rbp   : s1.cpu.gpr.get rbp = s.cpu.gpr.get rbp
  words : ∀ i (hi : i < (calleeWords s ret).length),
            rd64 s1.proc.mm.mem (Addr.add env.stack.base (q + 8 * i)) = (calleeWords s ret)[i]
  frame : MemFrame (CallbackW env (q + 120)) s.proc.mm.mem s1.proc.mm.mem
  tramp : env.tramp s1.proc.mm.mem = env.tramp s.proc.mm.mem

section Enter

variable {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {off q width top : Nat} {vaddr : UInt64}

theorem callbackW_code (henv : EnvOk prof.feat env s) {hi : Nat} (hhi : hi ≤ env.stack.len)
    {i : Nat} (hi' : i < env.code.len) : ¬ CallbackW env hi (Addr.add env.code.base i) := by
  have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hi')
  have h1 := henv.ctx_code
  have h2 := henv.stack_code
  unfold HostSpan.disjoint HostEnv.ctxSpan at h1
  unfold HostSpan.disjoint at h2
  dsimp only at h1
  unfold CallbackW StackBelow
  omega

theorem MemFrame.envOk {W : Addr → Prop} {t : State} (henv : EnvOk prof.feat env s)
    (hf : MemFrame W s.proc.mm.mem t.proc.mm.mem) (hpk : t.cpu.pkru = s.cpu.pkru) :
    EnvOk prof.feat env t :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame hpk hf.check henv.ctx_read
    ctx_write := spanPerm_frame hpk hf.check henv.ctx_write
    stack_read := spanPerm_frame hpk hf.check henv.stack_read
    stack_write := spanPerm_frame hpk hf.check henv.stack_write
    noalias := hf.noalias }

/-- From the entry past the null test, with a trampoline set: `r13 = ctx`, `r14` the trampoline,
    and the registers the block saves next as at entry. -/
theorem cow_reach {lo hi : Nat} (hlo : hi = lo + 40)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hK : CowCodeP (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hneed : NeedsHost L vaddr width)
    (hlow : ¬ (s.cpu.gpr.get r15).toInt < 0) (hne : env.tramp s.proc.mm.mem ≠ 0) :
    ExecReach prof s (fun s1 => ∃ g mem cf zf,
      Run ⟨s, StackBelow env hi, env.stack⟩ s1
        ⟨Addr.add (Addr.add env.code.base off) 474, g, mem, s.cpu.vec, cf, zf⟩ lo
        [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
          s.cpu.gpr.get r11] ∧
      g.get r13 = env.ctx ∧ g.get r14 = env.tramp s.proc.mm.mem ∧
      ∀ r, r ∉ [rsp, r10, r11, r12, r13, r14] → g.get r = s.cpu.gpr.get r) := by
  subst hlo
  have henv := hE.env
  have htop := hE.top
  have F0 := extFrame_of_entry hE hm
  have K0 := hK.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  refine ExecReach.trans (store_to_cow hE hrip hrax hC hK hm hneed) ?_
  rintro s1 ⟨_, _, _, _, _, m1, c1, z1, h1⟩
  refine ExecReach.trans (cow_head F0 K0 (tr := env.tramp s.proc.mm.mem) rfl h1) ?_
  intro s2 h2
  rw [show gated (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get r15)
    (env.tramp s.proc.mm.mem) = env.tramp s.proc.mm.mem from ite_eq_right hlow] at h2
  refine (ExecReach.of_steps (Run.reg h2 (K.jcc32_fall h2.is .e (-42) 474
    (h2.code K0.jeNull) rfl (cc_e_f (and_self_ne hne))) rfl)).mono ?_
  intro s3 h3
  refine ⟨_, _, _, _, h3, rfl, rfl, ?_⟩
  dsimp only [searchRegs]
  kit_keep

/-- The block from its null test to the trampoline, over the wider write set. -/
theorem cow_enter
    (hE : Entry prof.feat env s (q + 120) width)
    (hR : CallbackReady prof.feat env (q + 120) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hK : CowCodeP (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hneed : NeedsHost L vaddr width) (hlow : ¬ (s.cpu.gpr.get r15).toInt < 0) :
    ExecReach prof s (fun s1 => ∃ g mem cf zf,
      Run ⟨s, CallbackW env (q + 120), env.stack⟩ s1
        ⟨env.tramp s.proc.mm.mem, g, mem, s.cpu.vec, cf, zf⟩ q
        (calleeWords s (Addr.add (Addr.add env.code.base off) 535)) ∧
      CtxArgs env.ctx mem (s.cpu.gpr.get r15) (s.cpu.gpr.get rax)
        ((s.cpu.gpr.get rcx).setWidth 32) ∧
      g.get rdi = env.ctx ∧ g.get r13 = env.ctx ∧ g.get rbx = s.cpu.gpr.get rbx ∧
      g.get rbp = s.cpu.gpr.get rbp) := by
  have henv := hE.env
  have htop := hE.top
  have hX : ActOk prof.feat ⟨s, CallbackW env (q + 120), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have K1 : CowCodeP (fun k bs => CodeK prof.feat ⟨s, CallbackW env (q + 120), env.stack⟩
      (Addr.add (Addr.add env.code.base off) k) bs) := hK.imp (fun k bs h => ⟨h.1, fun i hi => by
    rw [addr_add_add, addr_add_add]
    exact callbackW_code henv (by omega) (by have := h.2; omega)⟩)
  have hctxN : ∀ i, i ≤ 0x918 → (Addr.add env.ctx i).toNat = env.ctx.toNat + i := fun i hi =>
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon hi
  have F : CtxFrame prof.feat ⟨s, CallbackW env (q + 120), env.stack⟩ env.ctx :=
    { canon := henv.ctx_canon
      write := henv.ctx_write
      apart := henv.ctx_stack
      lowW := fun i h1 h2 => Or.inr (Or.inl (by rw [hctxN i (by omega)]; omega))
      highW := fun i h1 h2 => Or.inr (Or.inr (by rw [hctxN i (by omega)]; omega)) }
  have hW : ∀ o, q ≤ o → o + 8 ≤ q + 80 → ∀ i, i < 8 →
      CallbackW env (q + 120) (Addr.add (Addr.add env.stack.base o) i) := fun o _ h2 i hi =>
    Or.inl (stackBelow_push henv (hi := q + 120) (by omega) (by omega) i hi)
  refine ExecReach.trans (cow_reach (lo := q + 80) (by omega) hE hrip hrax hC hK hm hneed hlow
    hR.tramp.ne) ?_
  rintro s3 ⟨g, m3, c3, z3, h3, g13, g14, gk⟩
  have h3 := h3.mono (X' := ⟨s, CallbackW env (q + 120), env.stack⟩) rfl rfl
    (fun a ha => Or.inl ha)
  refine (cow_block hX F K1 hW g13 (by rw [g14]; exact hR.tramp.canon) h3).mono ?_
  rintro s6 ⟨g6, m6, h6, a6, e1, e2, e3, e4⟩
  rw [g14, gk r9 (by decide), gk r8 (by decide), gk rdi (by decide), gk rsi (by decide),
    gk rdx (by decide), gk rcx (by decide), gk rax (by decide)] at h6
  rw [gk r15 (by decide), gk rax (by decide), gk rcx (by decide)] at a6
  exact ⟨g6, m6, _, _, h6, a6, e1, e2.trans g13, e3.trans (gk rbx (by decide)),
    e4.trans (gk rbp (by decide))⟩

/-- **The callback block up to the call.** A store that needs the host reaches the trampoline
    in a `FaultEntry` state for that store, with the meter in `r15` written to the context. -/
theorem cow_to_callee
    (hE : Entry prof.feat env s (q + 120) width)
    (hR : CallbackReady prof.feat env (q + 120) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hK : CowCodeP (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hneed : NeedsHost L vaddr width) (hlow : ¬ (s.cpu.gpr.get r15).toInt < 0) (hw8 : width ≤ 8) :
    ExecReach prof s (fun s1 =>
      FaultEntry ver prof.feat env L m vaddr width (s.cpu.gpr.get r15) s1 ∧ AtCallback env s1 ∧
      AtCallee env q (Addr.add (Addr.add env.code.base off) 535) s s1) := by
  have henv := hE.env
  have htop := hE.top
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  refine (cow_enter hE hR hrip hrax hC hK hm hneed hlow).mono ?_
  rintro s6 ⟨g6, m6, c6, z6, h6, a6, gdi, g13, gbx, gbp⟩
  have eg : s6.cpu.gpr = g6 := h6.is.gpr
  have em : s6.proc.mm.mem = m6 := h6.is.mem
  have er : s6.cpu.rip = env.tramp s.proc.mm.mem := h6.is.rip
  have hf : MemFrame (CallbackW env (q + 120)) s.proc.mm.mem s6.proc.mm.mem := by
    rw [em]; exact h6.frame
  have hpk6 : s6.cpu.pkru = s.cpu.pkru := h6.is.pkru
  have henv6 := MemFrame.envOk henv hf hpk6
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  have hrsp : s6.cpu.gpr.get rsp = Addr.add env.stack.base q := by rw [eg]; exact h6.sp
  have hrsp' : s6.cpu.gpr.rsp = Addr.add env.stack.base q := hrsp
  have hdi : s6.cpu.gpr.rdi = env.ctx := by rw [eg]; exact gdi
  have hmap : ∀ a, MappedBytes env L m a → ¬ CallbackW env (q + 120) a := by
    intro a ha hw
    obtain ⟨g1, g2, g3⟩ := mappedBytes_not_scratch hm henv ha
    unfold CallbackW StackBelow at hw
    omega
  have hm6 := hm.frame henv hpk6 hf.check (fun a ha => hf.read a (hmap a ha))
  have htr : env.tramp s6.proc.mm.mem = env.tramp s.proc.mm.mem :=
    field64_frame (L := L) (m := m) henv (fun a ha => hf.read a (hmap a ha)) 0xB0 (by decide)
  rw [← em] at a6
  have halign := hR.align
  have hfe : FaultEntry ver prof.feat env L m vaddr width (s.cpu.gpr.get r15) s6 :=
    { abi := ⟨hdi, by rw [hrsp', hspN]; omega, by rw [hrsp', hspN]; omega,
        h6.is.df.trans hE.df⟩
      env_ok := henv6
      kind := a6.kind
      fvaddr := a6.vaddr.trans hrax
      flen := by
        refine a6.len.trans ?_
        rw [hE.rcx]
        apply BitVec.eq_of_toNat_eq
        simp
      width_pos := hE.wpos
      width_le := hw8
      exit0 := a6.exit0
      cu := a6.cu
      mapped := hm6 }
  refine ⟨hfe, ⟨hdi, er.trans htr.symm, by rw [er]; exact hR.tramp.out⟩, ?_⟩
  exact
    { pkru := hpk6
      shstk := h6.is.shstk
      rsp := hrsp
      r13 := by rw [eg]; exact g13
      rbx := by rw [eg]; exact gbx
      rbp := by rw [eg]; exact gbp
      words := by rw [em]; exact h6.words
      frame := hf
      tramp := htr }

end Enter

#trjitt_verify_axioms cow_to_callee

/-! ## 5. The window tables of the entry frame -/

/-- The two window tables of the entry frame at `stack.base + top` hold what the refresh helper
    writes for the region fields the context holds: word `j` of the tables is word `j` of
    `tblWords`. -/
def TablesHold (ver : Version) (cfg : AgaveConfig) (env : HostEnv) (top : Nat)
    (mem : ZellicX86.Memory) : Prop :=
  ∀ j, j < 20 → rd64 mem (Addr.add env.stack.base (top + (56 + 8 * j))) =
    X64Adequacy.tblWords ver cfg (fun k => env.field64 mem (8 * k)) j

/-- `tblWords` reads the pointer and length fields, and `rodata_vaddr` only on the versions
    that do not fix it at zero. -/
theorem tblWords_congr (ver : Version) (cfg : AgaveConfig) {cw cw' : Nat → BitVec 64}
    (h : ∀ k, (13 ≤ k ∧ k ≤ 20) ∨ (25 ≤ k ∧ k ≤ 30) → cw k = cw' k)
    (h21 : ver.lowerRodataVaddr = false → cw 21 = cw' 21) :
    X64Adequacy.tblWords ver cfg cw = X64Adequacy.tblWords ver cfg cw' := by
  unfold X64Adequacy.tblWords X64Adequacy.tblOver
  cases hl : ver.lowerRodataVaddr
  · simp only [X64Adequacy.slotEff_false, h21 hl, h 13 (by decide), h 14 (by decide),
      h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide),
      h 20 (by decide), h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide),
      h 29 (by decide), h 30 (by decide)]
  · simp only [Bool.not_true, X64Adequacy.slotEff_false, h 13 (by decide), h 14 (by decide),
      h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide),
      h 20 (by decide), h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide),
      h 29 (by decide), h 30 (by decide)]

/-- The placement the window-table helper sees when the store helper calls it. -/
def refreshAbi (env : HostEnv) (top : Nat) : X64Adequacy.X64Abi where
  codeBase := env.code.base
  codeLen := env.code.len
  ctx := env.ctx
  stackBase := env.stack.base
  stackDepth := top + 264
  retAddr := 0
  saved := ⟨0, 0, 0, 0, 0, 0⟩
  rodataPtr := 0
  stackPtr := 0
  heapPtr := 0
  inputPtr := 0
  syscallTramp := 0
  userData := 0

theorem refreshAbi_frameBase (env : HostEnv) (top : Nat) :
    (refreshAbi env top).frameBase = Addr.add env.stack.base top := by
  unfold X64Adequacy.X64Abi.frameBase
  show Addr.add env.stack.base (top + 264 - 264) = _
  rw [Nat.add_sub_cancel]

theorem refreshAbi_wf {feat : Features} {env : HostEnv} {s : State} {top : Nat}
    (henv : EnvOk feat env s) (h8 : 8 ≤ top) (hroom : top + 272 ≤ env.stack.len) :
    X64Adequacy.RefreshWf (refreshAbi env top) := by
  have h1 := henv.stack_canon
  have h2 := henv.stack_code
  have h3 := henv.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit at h1
  unfold HostSpan.disjoint at h2 h3
  refine ⟨henv.code_canon, henv.ctx_canon, ?_, ?_, ?_, ?_⟩
  · show env.stack.base.toNat + (top + 264 + 8) < 2 ^ 47
    omega
  · show env.stack.base.toNat + (top + 264 + 8) ≤ env.code.base.toNat ∨
      env.code.base.toNat + env.code.len ≤ env.stack.base.toNat
    omega
  · show env.ctxSpan.base.toNat + env.ctxSpan.len ≤ env.stack.base.toNat ∨
      env.stack.base.toNat + (top + 264 + 8) ≤ env.ctxSpan.base.toNat
    omega
  · show 272 ≤ top + 264
    omega

theorem tblW_refreshAbi {feat : Features} {env : HostEnv} {s : State} {top : Nat}
    (henv : EnvOk feat env s) (hroom : top + 272 ≤ env.stack.len) (a : Addr) :
    X64Adequacy.tblW (refreshAbi env top) a ↔ TableBytes env top a := by
  unfold X64Adequacy.tblW TableBytes
  rw [refreshAbi_frameBase, span_add_toNat henv.stack_canon (by omega)]

/-- The refresh helper lies inside the image. -/
theorem refresh_lt {ver : Version} {cfg : AgaveConfig} {bRef : Trjitt.Tactics.FrameSpec.CodeBuf}
    {buf : ByteArray} {refOff : Nat}
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff) :
    refOff < buf.size := by
  have h := (hem.to_sliceAt (X64Adequacy.refreshHelper_bytes ver cfg bRef)).1.1
  have hz : 0 < (X64Adequacy.zeroInsns ver cfg).flatten.length := by
    unfold X64Adequacy.zeroInsns
    rw [List.flatten_append, List.length_append]
    exact Nat.add_pos_left (by decide +kernel) _
  unfold X64Adequacy.tableInsns at h
  rw [List.length_map, List.flatten_append, List.length_append] at h
  omega

#trjitt_verify_axioms tblWords_congr
#trjitt_verify_axioms refreshAbi_wf

/-! ## 6. After the host returns -/

/-- The twelve registers the helper saved, most recent first. -/
def savedRegs (s : State) : List (BitVec 64) :=
  [s.cpu.gpr.get r9, s.cpu.gpr.get r8, s.cpu.gpr.get rdi, s.cpu.gpr.get rsi, s.cpu.gpr.get rdx,
    s.cpu.gpr.get rcx, s.cpu.gpr.get rax, s.cpu.gpr.get r14, s.cpu.gpr.get r13,
    s.cpu.gpr.get r12, s.cpu.gpr.get r10, s.cpu.gpr.get r11]

section Return

variable {prof : Profile} {X : Act} {s st : State} {e ctx : Addr} {q : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {vs : List (BitVec 64)}

/-- The registers the callee must keep and the block does not reload from the stack. -/
structure KeptRegs (s : State) (g : Gprs) : Prop where
  rbx : g.get rbx = s.cpu.gpr.get rbx
  rbp : g.get rbp = s.cpu.gpr.get rbp
  r15 : g.get r15 = s.cpu.gpr.get r15

/-- Restoring `xmm6` and `xmm5`, reloading the meter and testing the exit code. -/
theorem cow_reload (hX : ActOk prof.feat X)
    (hR : X86SpanPerm prof.feat X.s0 ⟨ctx, 0x918⟩ .read)
    (hKeep : ∀ off n, off + n ≤ 0x918 → ∀ i, i < n → ¬ X.W (Addr.add (Addr.add ctx off) i))
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {cu x5 x6 : BitVec 64} {ec : BitVec 32}
    (hcu : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x58) = cu)
    (hec : rd32 X.s0.proc.mm.mem (Addr.add ctx 0x60) = ec)
    (h13 : g.get r13 = ctx)
    (h : Run X st ⟨Addr.add e 535, g, mem, vec, cf, zf⟩ (q + 8) (x6 :: x5 :: vs)) :
    ExecSteps prof 7 st (fun s' => Run X s' ⟨Addr.add e 557,
      ((g.set rsp (Addr.add X.stack.base (q + 24))).set r15 cu).set rax (ec.setWidth 64),
      mem, vecSetXmmLo (vecSetXmmLo vec 6 x6) 5 x5, false, ec &&& ec == 0⟩ (q + 24) vs) := by
  kit_norm at h13
  kstep (Run.pop hX h rax 536 C.popX6) => s1 h1
  kreg h1 (K.movqXmmFromGpr h1.is 6 rax 541 (h1.code C.setX6)) => s2 h2
  kstep (Run.pop hX h2 rax 542 C.popX5) => s3 h3
  kreg h3 (K.movqXmmFromGpr h3.is 5 rax 547 (h3.code C.setX5)) => s4 h4
  kstep (Run.load64 h4 r15 r13 0x58 551 ⟨ctx, 0x918⟩ 0x58 cu C.ldCu hR
    (show 0x58 + 8 ≤ 0x918 by decide) (ea_base h13 sext_i32_0x58)
    ((h4.kept64 (hKeep 0x58 8 (by decide))).trans hcu)) => s5 h5
  kstep (Run.load32 h5 rax r13 0x60 555 ⟨ctx, 0x918⟩ 0x60 ec C.ldExit hR
    (show 0x60 + 4 ≤ 0x918 by decide) (ea_base h13 sext_i32_0x60)
    ((h5.kept32 (hKeep 0x60 4 (by decide))).trans hec)) => s6 h6
  have h7 := K.test32rr h6.is rax rax 557 (h6.code C.tstExit)
  refine (Run.reg h6 h7 rfl).mono ?_
  intro s7 h7
  kit_norm at h7
  simp only [zext_trunc32] at h7
  kit_norm_goal
  exact h7

/-- The failed-callback tail: every saved register comes back and the helper returns `0`. -/
theorem cow_fail_tail (hX : ActOk prof.feat X)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (D : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hk : KeptRegs s g)
    (hin : q + 128 ≤ X.stack.len)
    (hretK : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (q + 120)) i))
    (hcan : Addr.canonical prof.feat.la57
      (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (q + 120))) = true)
    (h : Run X st ⟨Addr.add e 603, g, mem, vec, cf, zf⟩ (q + 24) (savedRegs s)) :
    ExecSteps prof 15 st (fun s' => ∃ cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (q + 120)),
          (s.cpu.gpr.set rax 0).set rsp (Addr.add X.stack.base (q + 128)),
          mem, vec, cf', zf'⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem) := by
  obtain ⟨hbx, hbp, h15⟩ := hk
  unfold savedRegs at h
  kstep (Run.pop hX h r9 605 C.fpopR9) => s1 h1
  kstep (Run.pop hX h1 r8 607 C.fpopR8) => s2 h2
  kstep (Run.pop hX h2 rdi 608 C.fpopRdi) => s3 h3
  kstep (Run.pop hX h3 rsi 609 C.fpopRsi) => s4 h4
  kstep (Run.pop hX h4 rdx 610 C.fpopRdx) => s5 h5
  kstep (Run.pop hX h5 rcx 611 C.fpopRcx) => s6 h6
  kstep (Run.pop hX h6 rax 612 C.fpopRax) => s7 h7
  kreg h7 (K.jmp32 h7.is (-185) 617 432 (h7.code C.fjmp)
    (tgt_abs _ 617 432 _ (by decide +kernel)) (D.fpop14.canon (by decide +kernel))) => s8 h8
  kstep (Run.pop hX h8 r14 434 D.fpop14) => s9 h9
  kstep (Run.pop hX h9 r13 436 D.fpop13) => s10 h10
  kstep (Run.pop hX h10 r12 438 D.fpop12) => s11 h11
  kstep (Run.pop hX h11 r10 440 D.fpop10) => s12 h12
  kstep (Run.pop hX h12 r11 442 D.fpop11) => s13 h13
  kreg h13 (K.xor32rr h13.is rax rax 444 (h13.code D.fxor)) => s14 h14
  rw [xor_self_zext] at h14
  refine (Run.ret hX h14 D.fret hin hretK hcan).mono ?_
  rintro s15 ⟨h15', hf⟩
  refine ⟨_, _, h15'.congr_g ?_, hf⟩
  apply gprs_ext
  intro r
  rcases r with ⟨r, hlt⟩
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    first | rfl | exact hbx | exact hbp | exact h15
  | n + 16, hlt => omega

/-- The served-callback tail: every register is the entry one again and control is at the
    helper's first byte. -/
theorem cow_retry_tail (hX : ActOk prof.feat X)
    (C : CowCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hk : KeptRegs s g)
    (htop : Addr.canonical prof.feat.la57 (Addr.add e 0) = true)
    (hsp : s.cpu.gpr.get rsp = Addr.add X.stack.base (q + 120))
    (h : Run X st ⟨Addr.add e 579, g, mem, vec, cf, zf⟩ (q + 24) (savedRegs s)) :
    ExecSteps prof 13 st (fun s' =>
      Run X s' ⟨Addr.add e 0, s.cpu.gpr, mem, vec, cf, zf⟩ (q + 120) []) := by
  obtain ⟨hbx, hbp, h15⟩ := hk
  unfold savedRegs at h
  kstep (Run.pop hX h r9 581 C.popR9) => s1 h1
  kstep (Run.pop hX h1 r8 583 C.popR8) => s2 h2
  kstep (Run.pop hX h2 rdi 584 C.popRdi) => s3 h3
  kstep (Run.pop hX h3 rsi 585 C.popRsi) => s4 h4
  kstep (Run.pop hX h4 rdx 586 C.popRdx) => s5 h5
  kstep (Run.pop hX h5 rcx 587 C.popRcx) => s6 h6
  kstep (Run.pop hX h6 rax 588 C.popRax) => s7 h7
  kstep (Run.pop hX h7 r14 590 C.popR14) => s8 h8
  kstep (Run.pop hX h8 r13 592 C.popR13) => s9 h9
  kstep (Run.pop hX h9 r12 594 C.popR12) => s10 h10
  kstep (Run.pop hX h10 r10 596 C.popR10) => s11 h11
  kstep (Run.pop hX h11 r11 598 C.popR11) => s12 h12
  have h13 := K.jmp32 h12.is (-603) 603 0 (h12.code C.jmpTop)
    (tgt_abs _ 603 0 _ (by decide +kernel)) htop
  refine (Run.reg h12 h13 rfl).mono ?_
  intro s13 h13
  refine h13.congr_g ?_
  apply gprs_ext
  intro r
  rcases r with ⟨r, hlt⟩
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    first | rfl | exact hbx | exact hbp | exact h15 | exact hsp.symm
  | n + 16, hlt => omega

end Return

#trjitt_verify_axioms cow_reload
#trjitt_verify_axioms cow_fail_tail
#trjitt_verify_axioms cow_retry_tail

/-- The helper is back at its first byte after a served callback. Every general register and the
    low halves of `xmm5` and `xmm6` are those of the entry state `s`, and the code image and
    every native-stack byte from `rsp` up are kept, the window tables excepted. -/
structure Resumed (feat : Features) (env : HostEnv) (hi top : Nat) (s s' : State) : Prop where
  rip    : s'.cpu.rip = s.cpu.rip
  gpr    : s'.cpu.gpr = s.cpu.gpr
  xmm5   : xmmLo s' 5 = xmmLo s 5
  xmm6   : xmmLo s' 6 = xmmLo s 6
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  df     : s'.cpu.rflags.df = false
  pkru   : s'.cpu.pkru = s.cpu.pkru
  shstk  : s'.thread.shstk = none
  env_ok : EnvOk feat env s'
  tramp  : TrampOk feat env s.proc.mm.mem → TrampOk feat env s'.proc.mm.mem
  code   : SpanKept env.code s.proc.mm.mem s'.proc.mm.mem
  frames : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len → ¬ TableBytes env top a →
             s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a

section After

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s s1 t : State} {off q width top refOff : Nat} {buf : ByteArray}
  {disp : Int32} {bRef : Trjitt.Tactics.FrameSpec.CodeBuf}

/-- What the callee's return leaves: control after the call with the words the helper pushed. -/
theorem callee_back (hE : Entry prof.feat env s (q + 120) width) {ret : Addr}
    (hA : AtCallee env q ret s s1) (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (W : Addr → Prop) :
    Run ⟨t, W, env.stack⟩ t
      ⟨ret, t.cpu.gpr, t.proc.mm.mem, t.cpu.vec, t.cpu.rflags.cf, t.cpu.rflags.zf⟩ (q + 8)
      (xmmLo s 6 :: xmmLo s 5 :: savedRegs s) := by
  have htop := hE.top
  have hrsp : s1.cpu.gpr.rsp = Addr.add env.stack.base q := hA.rsp
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  refine Run.resume hV.tf hV.ac (hV.shstk.trans hA.shstk) henv.noalias ?_ ?_
    (by show q + 8 + 8 * 14 ≤ env.stack.len; omega) ?_
  · rw [hV.rip, hrsp]
    exact hA.words 0 (by show 0 < 15; decide)
  · show t.cpu.gpr.rsp = _
    rw [hV.rsp, hrsp]
    simp only [Addr.add, BitVec.add_assoc]
    congr 1
    exact (BitVec.ofNat_add q 8).symm
  · intro i hi
    have hi' : i < 14 := hi
    refine Eq.trans ?_ (hA.words (i + 1) (by show i + 1 < 15; omega))
    rw [show q + 8 * (i + 1) = q + 8 + 8 * i by omega]
    refine rd64_congr fun j hj => ?_
    rw [addr_add_add]
    have hn := span_add_toNat henv.stack_canon (i := q + 8 + 8 * i + j) (by omega)
    exact hV.frames _ (by rw [hrsp, hspN, hn]; omega) (by rw [hn]; omega)

theorem callee_kept {ret : Addr} (hA : AtCallee env q ret s s1)
    (hV : SysVReturn prof.feat env s1 t) :
    t.cpu.gpr.get r13 = env.ctx ∧ t.cpu.gpr.get rbx = s.cpu.gpr.get rbx ∧
      t.cpu.gpr.get rbp = s.cpu.gpr.get rbp :=
  ⟨hV.r13.trans hA.r13, hV.rbx.trans hA.rbx, hV.rbp.trans hA.rbp⟩

/-- From the entry to the return of the callback, the code image and the native stack from the
    entry `rsp` up are kept. -/
theorem callee_frames (hE : Entry prof.feat env s (q + 120) width) {ret : Addr}
    (hA : AtCallee env q ret s s1) (hV : SysVReturn prof.feat env s1 t) :
    SpanKept env.code s.proc.mm.mem t.proc.mm.mem ∧
    ∀ a : Addr, env.stack.base.toNat + (q + 120) ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len →
      t.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a := by
  have henv := hE.env
  have htop := hE.top
  have hrsp : s1.cpu.gpr.rsp = Addr.add env.stack.base q := hA.rsp
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  refine ⟨fun i hi => ?_, fun a h1 h2 => ?_⟩
  · obtain ⟨k1, k2⟩ := hV.code i hi
    exact ⟨k1.trans (hA.frame.read _ (callbackW_code henv (by omega) hi)),
      fun f p c => (k2 f p c).trans (hA.frame.check f p c _)⟩
  · refine (hV.frames a (by rw [hrsp, hspN]; omega) h2).trans (hA.frame.read a ?_)
    have hcs := henv.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcs
    unfold CallbackW StackBelow
    omega

/-- The two vector registers the block restores. -/
theorem restored_xmm {v : VecRegs} {x5 x6 : BitVec 64} :
    (((vecSetXmmLo (vecSetXmmLo v 6 x6) 5 x5).zmm (xmmOf 5)).setWidth 64 = x5) ∧
    (((vecSetXmmLo (vecSetXmmLo v 6 x6) 5 x5).zmm (xmmOf 6)).setWidth 64 = x6) := by
  refine ⟨vecSetXmmLo_self _ 5 _, ?_⟩
  have h := vecSetXmmLo_ne (vecSetXmmLo v 6 x6) (x := 5) (y := 6) (by decide) x5
  exact (congrArg (BitVec.setWidth 64) h).trans (vecSetXmmLo_self v 6 x6)

/-- What the block needs of its code and context at the callback's return. -/
theorem after_reload
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hE : Entry prof.feat env s (q + 120) width)
    (hA : AtCallee env q (Addr.add (Addr.add env.code.base off) 535) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15) :
    ExecSteps prof 7 t (fun s' => ∃ g',
      Run ⟨t, StackBelow env (q + 24), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) 557, g', t.proc.mm.mem,
          vecSetXmmLo (vecSetXmmLo t.cpu.vec 6 (xmmLo s 6)) 5 (xmmLo s 5), false,
          env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0⟩ (q + 24)
        (savedRegs s) ∧
      KeptRegs s g' ∧ g'.get r13 = env.ctx) := by
  have htop := hE.top
  obtain ⟨h13, hbx, hbp⟩ := callee_kept hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk (callee_frames hE hA hV).1
  have C := (cowCode_of_helperAt hloadt hlen hat).imp
    (codeK_of_insnAt (hi := q + 24) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 24), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  refine (cow_reload (ctx := env.ctx) hX henv.ctx_read (fun o n hn =>
    stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack (by omega) hn) C
    hcu rfl h13 (callee_back hE hA hV henv _)).mono ?_
  intro s7 h7
  exact ⟨_, h7, ⟨hbx, hbp, rfl⟩, h13⟩

/-- **A refused fault.** When the host reports an exit code, the helper returns `0` with every
    register but `rax` and `rsp` as at entry. -/
theorem cow_failed
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hE : Entry prof.feat env s (q + 120) width)
    (hA : AtCallee env q (Addr.add (Addr.add env.code.base off) 535) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15) (hregs : RegsKept env s.proc.mm.mem t.proc.mm.mem)
    (hec : env.exitCode t.proc.mm.mem ≠ 0) :
    ExecReach prof t (fun s' => Returned prof.feat env (q + 120) top s 0 s' ∧
      s'.cpu.pkru = t.cpu.pkru ∧
      MemFrame (StackBelow env (q + 24)) t.proc.mm.mem s'.proc.mm.mem) := by
  have htop := hE.top
  obtain ⟨hcode, hfr⟩ := callee_frames hE hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk hcode
  have C := (cowCode_of_helperAt hloadt hlen hat).imp
    (codeK_of_insnAt (hi := q + 24) henv (by omega))
  have D := (storeCode_of_helperAt hloadt hlen hat).ext.imp
    (codeK_of_insnAt (hi := q + 24) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 24), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hret : rd64 t.proc.mm.mem (Addr.add env.stack.base (q + 120)) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 120)) := rd64_congr fun j hj => by
    rw [addr_add_add]
    have hn := span_add_toNat henv.stack_canon (i := q + 120 + j) (by omega)
    exact hfr _ (by rw [hn]; omega) (by rw [hn]; omega)
  refine ExecReach.trans (ExecReach.of_steps (after_reload hload hlen hat hE hA hV henv hcu)) ?_
  rintro s7 ⟨g7, h7, hk7, _⟩
  have hz : (env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0) = false := by
    rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hec
  have hj := K.jcc32_taken h7.is .ne 40 563 603 (h7.code C.jneFail) rfl (cc_ne_t hz)
    (tgt_fwd _ _ 40 _ (by decide +kernel)) (C.fpopR9.canon (by decide +kernel))
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 hj rfl)) ?_
  intro s8 h8
  refine (ExecReach.of_steps (cow_fail_tail hX C D hk7 (by show q + 128 ≤ env.stack.len; omega)
    (stackBelow_above henv (by omega) (by omega))
    (by show Addr.canonical _ (rd64 t.proc.mm.mem _) = true; rw [hret]; exact hE.ret) h8)).mono ?_
  rintro s9 ⟨_, _, h9, hf9⟩
  have hf : MemFrame (StackBelow env (q + 24)) t.proc.mm.mem s9.proc.mm.mem := by
    rw [h9.mem]; exact hf9
  have hx := restored_xmm (v := t.cpu.vec) (x5 := xmmLo s 5) (x6 := xmmLo s 6)
  refine ⟨?_, h9.pkru, hf⟩
  exact
    { rip := h9.rip.trans hret
      rax := by rw [h9.gpr]; rfl
      rsp := by rw [h9.gpr]; rfl
      keep := by rw [h9.gpr]; kit_keep
      xmm5 := by unfold xmmLo; rw [h9.vec]; exact hx.1
      xmm6 := by unfold xmmLo; rw [h9.vec]; exact hx.2
      tf := h9.tf
      ac := h9.ac
      df := h9.df.trans hV.df
      pkru := h9.pkru.trans hpk
      shstk := h9.shstk
      env_ok := MemFrame.envOk henv hf h9.pkru
      tramp := fun h => TrampOk.of_stackFrame henv
        (fun a ha => hf.read a (by unfold StackBelow; omega)) (hV.tramp (TrampOk.of_eq hA.tramp h))
      regs := hregs.trans (regsKept_of_stack henv fun a ha => hf.read a (by unfold StackBelow; omega))
      code := fun i hi => by
        have hn : ¬ StackBelow env (q + 24) (Addr.add env.code.base i) := fun h =>
          callbackW_code henv (hi := q + 24) (by omega) hi (Or.inl h)
        obtain ⟨k1, k2⟩ := hcode i hi
        exact ⟨(hf.read _ hn).trans k1, fun f p c => (hf.check f p c _).trans (k2 f p c)⟩
      frames := fun a h1 h2 _ => (hf.read a (by unfold StackBelow; omega)).trans (hfr a h1 h2) }

/-- After a successful callback, the helper restarts with valid tables.
    `Resumed` restores the general registers and the low halves of XMM5 and
    XMM6. The remaining vector contents are unspecified. The memory frame
    compares the restart with the state returned by the callback. -/
theorem cow_served
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff)
    (hdisp : Addr.add env.code.base (off + 579) + disp.toBitVec.signExtend 64 =
      Addr.add env.code.base refOff)
    (hE : Entry prof.feat env s (q + 120) width)
    (hR : CallbackReady prof.feat env (q + 120) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hA : AtCallee env q (Addr.add (Addr.add env.code.base off) 535) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15)
    (hec : env.exitCode t.proc.mm.mem = 0) :
    ExecReach prof t (fun s' => Resumed prof.feat env (q + 120) top s s' ∧
      s'.cpu.pkru = t.cpu.pkru ∧
      MemFrame (fun a => StackBelow env (q + 24) a ∨ TableBytes env top a)
        t.proc.mm.mem s'.proc.mm.mem ∧
      TablesHold ver cfg env top s'.proc.mm.mem) := by
  have htop := hE.top
  have hbelow := hR.below
  have hroom := hR.room
  obtain ⟨hcode, hfr⟩ := callee_frames hE hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk hcode
  have hinsn := cowCode_of_helperAt hloadt hlen hat
  have C := hinsn.imp (codeK_of_insnAt (hi := q + 24) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 24), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hsN : ∀ o, o ≤ env.stack.len →
      (Addr.add env.stack.base o).toNat = env.stack.base.toNat + o :=
    fun o ho => span_add_toNat henv.stack_canon ho
  have hslot : rd64 t.proc.mm.mem (Addr.add env.stack.base (q + 184)) =
      Addr.add env.stack.base top := by
    refine Eq.trans (rd64_congr fun j hj => ?_) hR.entryRsp
    rw [addr_add_add]
    have hn := hsN (q + 184 + j) (by omega)
    exact hfr _ (by rw [hn]; omega) (by rw [hn]; omega)
  have hrefL := refresh_lt hem
  refine ExecReach.trans (ExecReach.of_steps (after_reload hload hlen hat hE hA hV henv hcu)) ?_
  rintro s7 ⟨g7, h7, hk7, h13⟩
  have hz : (env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0) = true := by
    rw [hec]; decide
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 (K.jcc32_fall h7.is .ne 40 563
    (h7.code C.jneFail) rfl (cc_ne_f hz)) rfl)) ?_
  intro s8 h8
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h8 (K.mov64rr h8.is rdi r13 566
    (h8.code C.argRef)) (by kit_rsp))) ?_
  intro s9 h9
  rw [h13] at h9
  refine ExecReach.trans (ExecReach.of_steps (Run.load64 h9 rsi rsp 160 574 env.stack (q + 184)
    (Addr.add env.stack.base top) C.entRsp hX.read (by omega)
    (ea_off (o := q + 24) (d := 160) h9.sp sext_i32_160)
    ((h9.kept64 (stackBelow_above henv (by omega) (by omega))).trans hslot))) ?_
  intro s10 h10
  -- the call of the refresh helper
  have hcallB : BytesAt prof.feat s10 (Addr.add env.code.base (off + 574)) (callRel32 disp) := by
    have hb := hat.bound
    rw [X64StoreFaultLayout.storeHelperBytes_length] at hb
    refine h10.code ⟨by rw [← addr_add_add]; exact hat.bytesAt_call hloadt, fun i hi => ?_⟩
    have hi5 : i < 5 := hi
    rw [addr_add_add]
    exact fun h => callbackW_code henv (hi := q + 24) (by omega)
      (show off + 574 + i < env.code.len by omega) (Or.inl h)
  have i10 := h10.is
  rw [addr_add_add] at i10
  have hcanR : Addr.canonical prof.feat.la57 (Addr.add env.code.base refOff) = true :=
    (hloadt refOff hrefL).1
  have tc := K.callRel32 i10 disp (off + 579) refOff env.stack (q + 16) hcallB
    (h10.perm hX.write) (by omega) h10.sp hdisp hcanR (by omega)
  refine ExecReach.trans (ExecReach.of_steps (Run.pushed hX h10 tc
    (stackBelow_push henv (by omega) (by omega)))) ?_
  intro s11 h11
  -- the refresh helper itself
  have hf11 : MemFrame (StackBelow env (q + 24)) t.proc.mm.mem s11.proc.mm.mem := by
    rw [h11.is.mem]; exact h11.frame
  have henv11 := MemFrame.envOk henv hf11 h11.is.pkru
  have hload11 := loaded_kept hloadt hlen h11.is.pkru (fun i hi =>
    ⟨hf11.read _ (fun h => callbackW_code henv (hi := q + 24) (by omega) hi (Or.inl h)),
      fun f p c => hf11.check f p c _⟩)
  have hsub : ∀ {acc : Access}, X86SpanPerm prof.feat s11 env.stack acc →
      X86SpanPerm prof.feat s11 (refreshAbi env top).stackSpan acc := fun h i hi =>
    h i (Nat.lt_of_lt_of_le hi (by show top + 264 + 8 ≤ env.stack.len; omega))
  have hAE : X64Adequacy.HostEnv prof (refreshAbi env top) buf s11 :=
    { imgFits := hlen
      loaded := hload11
      noAlias := henv11.noalias
      ctxR := henv11.ctx_read
      ctxW := henv11.ctx_write
      stackR := hsub henv11.stack_read
      stackW := hsub henv11.stack_write
      tf := h11.is.tf
      ac := h11.is.ac
      shstk := h11.is.shstk }
  have hwf := refreshAbi_wf henv (by omega) hroom
  have hdi : s11.cpu.gpr.get rdi = env.ctx := by rw [h11.is.gpr]; rfl
  have hsi : s11.cpu.gpr.get rsi = (refreshAbi env top).frameBase := by
    rw [h11.is.gpr, refreshAbi_frameBase]; rfl
  have hret11 : rd64 s11.proc.mm.mem (Addr.add env.stack.base (q + 16)) =
      Addr.add (Addr.add env.code.base off) 579 := by
    rw [h11.is.mem, addr_add_add]
    exact h11.words 0 (by simp)
  have hcan571 : Addr.canonical prof.feat.la57
      (Addr.add (Addr.add env.code.base off) 579) = true := C.popR9.canon (by decide +kernel)
  refine ExecReach.trans (X64Adequacy.refreshHelper_words prof (refreshAbi env top) buf
    (fun k => rd64 s11.proc.mm.mem (Addr.add env.ctx (8 * k))) bRef ver cfg refOff (q + 16) hwf
    hem _ s11 h11.is.rip hAE (fun _ _ => rfl) hdi hsi
    (by show q + 16 + 8 ≤ top + 264 - 264 + 56; omega) (by rw [h11.is.gpr]; rfl) hret11
    hcan571) ?_
  rintro s12 ⟨g12, m12, c12, z12, t12, k12, hsp12, hT⟩
  have hf12 : MemFrame (TableBytes env top) s11.proc.mm.mem s12.proc.mm.mem := by
    rw [t12.is.mem]
    exact t12.frame.mono (fun a ha => (tblW_refreshAbi henv hroom a).mp ha)
  have hpk12 : s12.cpu.pkru = s11.cpu.pkru := t12.is.pkru
  have henv12 := MemFrame.envOk henv11 hf12 hpk12
  -- the bytes outside the tables, in particular code, context and the pushed words
  have hoffT : ∀ a : Addr, env.code.base.toNat ≤ a.toNat →
      a.toNat < env.code.base.toNat + env.code.len → ¬ TableBytes env top a := by
    intro a h1 h2 h3
    have hd := henv.stack_code
    unfold HostSpan.disjoint at hd
    unfold TableBytes at h3
    omega
  have hload12 := loaded_kept hload11 hlen hpk12 (fun i hi => by
    have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
    exact ⟨hf12.read _ (hoffT _ (by omega) (by omega)), fun f p c => hf12.check f p c _⟩)
  have C12 := (cowCode_of_helperAt hload12 hlen hat).imp (Q := fun k bs => CodeK prof.feat
    ⟨s12, fun _ => False, env.stack⟩ (Addr.add (Addr.add env.code.base off) k) bs)
    (fun k bs h => ⟨h.1, fun _ _ h => h⟩)
  have hX12 : ActOk prof.feat ⟨s12, fun _ => False, env.stack⟩ :=
    ⟨henv12.stack_canon, henv12.stack_read, henv12.stack_write⟩
  have h12 : Run ⟨s12, fun _ => False, env.stack⟩ s12
      ⟨Addr.add (Addr.add env.code.base off) 579, s12.cpu.gpr, s12.proc.mm.mem, s12.cpu.vec,
        s12.cpu.rflags.cf, s12.cpu.rflags.zf⟩ (q + 24) (savedRegs s) := by
    refine Run.resume t12.is.tf t12.is.ac t12.is.shstk henv12.noalias t12.is.rip
      (by rw [t12.is.gpr]; exact hsp12) (by show q + 24 + 8 * 12 ≤ env.stack.len; omega) ?_
    intro i hi
    have hi' : i < 12 := hi
    have hw : rd64 s11.proc.mm.mem (Addr.add env.stack.base (q + 24 + 8 * i)) =
        (savedRegs s)[i] := by
      have h := h11.words (i + 1) (by show i + 1 < 13; omega)
      rw [List.getElem_cons_succ] at h
      rw [h11.is.mem, show q + 24 + 8 * i = q + 16 + 8 * (i + 1) by omega]
      exact h
    refine Eq.trans ?_ hw
    refine rd64_congr fun j hj => hf12.read _ ?_
    rw [addr_add_add]
    unfold TableBytes
    rw [hsN _ (by omega)]
    omega
  have hk12 : KeptRegs s s12.cpu.gpr := by
    have hb : ∀ r, r ∉ [rax, rcx, rdx, rsp] → s12.cpu.gpr.get r = s11.cpu.gpr.get r :=
      fun r hr => by rw [t12.is.gpr]; exact k12 r hr
    refine ⟨(hb rbx (by decide)).trans ?_, (hb rbp (by decide)).trans ?_,
      (hb r15 (by decide)).trans ?_⟩
    · rw [h11.is.gpr]; exact hk7.rbx
    · rw [h11.is.gpr]; exact hk7.rbp
    · rw [h11.is.gpr]; exact hk7.r15
  have hcan0 : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 0) = true := by
    have hb := hat.bound
    rw [X64StoreFaultLayout.storeHelperBytes_length] at hb
    rw [addr_add_zero]
    exact (hloadt off (by omega)).1
  refine (ExecReach.of_steps (cow_retry_tail hX12 C12 hk12 hcan0 hE.rsp h12)).mono ?_
  intro s13 h13
  have em : s13.proc.mm.mem = s12.proc.mm.mem := h13.is.mem
  have hf : MemFrame (fun a => StackBelow env (q + 24) a ∨ TableBytes env top a)
      t.proc.mm.mem s13.proc.mm.mem := by
    rw [em]
    exact (hf11.mono fun a h => Or.inl h).trans (hf12.mono fun a h => Or.inr h)
  have hpk13 : s13.cpu.pkru = t.cpu.pkru := h13.is.pkru.trans (hpk12.trans h11.is.pkru)
  have hvec : s13.cpu.vec =
      vecSetXmmLo (vecSetXmmLo t.cpu.vec 6 (xmmLo s 6)) 5 (xmmLo s 5) :=
    h13.is.vec.trans (t12.is.vec.trans h11.is.vec)
  have hx := restored_xmm (v := t.cpu.vec) (x5 := xmmLo s 5) (x6 := xmmLo s 6)
  refine ⟨?_, hpk13, hf, ?_⟩
  · exact
      { rip := by rw [h13.is.rip, addr_add_zero, hrip]
        gpr := h13.is.gpr
        xmm5 := by unfold xmmLo; rw [hvec]; exact hx.1
        xmm6 := by unfold xmmLo; rw [hvec]; exact hx.2
        tf := h13.is.tf
        ac := h13.is.ac
        df := h13.is.df.trans (t12.is.df.trans (h11.is.df.trans hV.df))
        pkru := hpk13.trans hpk
        shstk := h13.is.shstk
        env_ok := MemFrame.envOk henv hf hpk13
        tramp := fun h => TrampOk.of_stackFrame henv
          (fun a ha => hf.read a (by unfold StackBelow TableBytes; omega))
          (hV.tramp (TrampOk.of_eq hA.tramp h))
        code := fun i hi => by
          have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
          obtain ⟨k1, k2⟩ := hcode i hi
          refine ⟨(hf.read _ ?_).trans k1, fun f p c => (hf.check f p c _).trans (k2 f p c)⟩
          rintro (h | h)
          · exact callbackW_code henv (hi := q + 24) (by omega) hi (Or.inl h)
          · exact hoffT _ (by omega) (by omega) h
        frames := fun a h1 h2 h3 => (hf.read a (fun h => h.elim
          (fun h => by unfold StackBelow at h; omega) h3)).trans (hfr a h1 h2) }
  · intro j hj
    have hj' := hT j hj
    rw [show m12 = s13.proc.mm.mem from (em.trans t12.is.mem).symm] at hj'
    unfold X64Adequacy.tblWord at hj'
    rw [show (refreshAbi env top).stackDepth - 264 = top from Nat.add_sub_cancel top 264] at hj'
    refine Eq.trans hj' (congrFun (tblWords_congr ver cfg ?_ ?_) j)
    all_goals
      have hfld : ∀ k, k < 35 → rd64 s11.proc.mm.mem (Addr.add env.ctx (8 * k)) =
          env.field64 s13.proc.mm.mem (8 * k) := by
        intro k hk
        rw [em]
        refine rd64_congr fun i hi => (hf12.read _ ?_).symm
        rw [addr_add_add]
        have hn := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 8 * k + i)
          (by show 8 * k + i ≤ 0x918; omega)
        have hd := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        dsimp only [HostEnv.ctxSpan] at hn hd
        unfold TableBytes
        omega
    · intro k hk
      exact hfld k (by omega)
    · intro _
      exact hfld 21 (by decide)

end After

#trjitt_verify_axioms cow_failed
#trjitt_verify_axioms cow_served

/-! ## 7. The window tables across the helper -/

/-- Two guest memories mapped with flat regions of the same sizes, in the same place and open as far, give the region fields the
    window tables are built from the same values. -/
theorem tblWords_mapped {P : HostLayout → GuestMem → Prop} {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv}
    {L L' : HostLayout} {m m' : GuestMem} {s s' : State}
    (hm : GuestMapped ver feat env L m s P) (hm' : GuestMapped ver feat env L' m' s' P)
    (hflat : L'.flatPtr = L.flatPtr) (hopen : L'.opened = L.opened)
    (hsz : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size) (hrv : m'.rodata.vaddr = m.rodata.vaddr) :
    X64Adequacy.tblWords ver cfg (fun k => env.field64 s'.proc.mm.mem (8 * k)) =
      X64Adequacy.tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k)) := by
  have hp : ∀ rid, env.field64 s'.proc.mm.mem (flatPtrOff rid) =
      env.field64 s.proc.mm.mem (flatPtrOff rid) := fun rid => by
    rw [hm'.flat_ptr, hm.flat_ptr, hflat]
  have hl : ∀ rid, env.field64 s'.proc.mm.mem (flatLenOff rid) =
      env.field64 s.proc.mm.mem (flatLenOff rid) := fun rid => by
    rw [hm'.flat_len, hm.flat_len, hsz]
  have hwp : ∀ rid, rid ≠ .rodata → env.field64 s'.proc.mm.mem (flatWptrOff rid) =
      env.field64 s.proc.mm.mem (flatWptrOff rid) := fun rid h => by
    rw [hm'.flat_wptr rid h, hm.flat_wptr rid h, hflat]
  have hwl : ∀ rid, rid ≠ .rodata → env.field64 s'.proc.mm.mem (flatWlenOff rid) =
      env.field64 s.proc.mm.mem (flatWlenOff rid) := fun rid h => by
    rw [hm'.flat_wlen rid h, hm.flat_wlen rid h, hopen]
  refine tblWords_congr ver cfg ?_ ?_
  · intro k hk
    have hc : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 25 ∨
        k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp .rodata
    · exact hl .rodata
    · exact hp .stack
    · exact hl .stack
    · exact hp .heap
    · exact hl .heap
    · exact hp .input
    · exact hl .input
    · exact hwp .stack (by decide)
    · exact hwl .stack (by decide)
    · exact hwp .heap (by decide)
    · exact hwl .heap (by decide)
    · exact hwp .input (by decide)
    · exact hwl .input (by decide)
  · intro hv
    have h1 := hm.rodata_vaddr
    have h2 := hm'.rodata_vaddr
    rw [hv] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact h2.trans ((congrArg UInt64.toBitVec hrv).trans h1.symm)

section Tables

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv}
  {L L' : HostLayout} {m : GuestMem} {s s' : State} {top : Nat}

/-- Tables that were right and are untouched stay right. -/
theorem TablesHold.of_bytes {P : HostLayout → GuestMem → Prop} (henv : EnvOk feat env s) (hroom : top + 272 ≤ env.stack.len)
    (hm : GuestMapped ver feat env L m s P) (hm' : GuestMapped ver feat env L' m s' P)
    (hflat : L'.flatPtr = L.flatPtr) (hopen : L'.opened = L.opened)
    (hb : ∀ a, TableBytes env top a → s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a)
    (h : TablesHold ver cfg env top s.proc.mm.mem) :
    TablesHold ver cfg env top s'.proc.mm.mem := by
  intro j hj
  rw [tblWords_mapped hm hm' hflat hopen (fun _ => rfl) rfl]
  refine Eq.trans (rd64_congr fun i hi => hb _ ?_) (h j hj)
  rw [addr_add_add]
  unfold TableBytes
  rw [span_add_toNat henv.stack_canon (by omega)]
  omega

end Tables

#trjitt_verify_axioms tblWords_mapped
#trjitt_verify_axioms TablesHold.of_bytes

/-! ## 8. The whole store helper -/

section Whole

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {L L' : HostLayout}
  {m : GuestMem} {s s' s'' : State} {hi top width : Nat} {res : BitVec 64}

theorem Resumed.refl (hE : Entry prof.feat env s hi width) : Resumed prof.feat env hi top s s :=
  ⟨rfl, rfl, rfl, rfl, hE.tf, hE.ac, hE.df, rfl, hE.shstk, hE.env, id,
    fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

/-- A stack word the helper reads above its entry `rsp` survives the callback. -/
theorem Resumed.word (hr : Resumed prof.feat env hi top s s')
    (hbelow : hi + 16 ≤ top) (hroom : top + 272 ≤ env.stack.len) {o : Nat} (h1 : hi ≤ o)
    (h2 : o + 8 ≤ hi + 72) :
    rd64 s'.proc.mm.mem (Addr.add env.stack.base o) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base o) := by
  refine rd64_congr fun i hi' => ?_
  rw [addr_add_add]
  have hn := span_add_toNat hr.env_ok.stack_canon (i := o + i) (by omega)
  exact hr.frames _ (by omega) (by omega) (by unfold TableBytes; omega)

/-- The resumed helper is in an entry state for the same store. -/
theorem Resumed.entry (hr : Resumed prof.feat env hi top s s')
    (hE : Entry prof.feat env s hi width)
    (hbelow : hi + 16 ≤ top) (hroom : top + 272 ≤ env.stack.len) :
    Entry prof.feat env s' hi width :=
  { tf := hr.tf
    ac := hr.ac
    df := hr.df
    shstk := hr.shstk
    rsp := by rw [hr.gpr]; exact hE.rsp
    room := hE.room
    top := hE.top
    ctx := (hr.word hbelow hroom (by omega) (by omega)).trans hE.ctx
    rcx := by rw [hr.gpr]; exact hE.rcx
    wpos := hE.wpos
    wlt := hE.wlt
    ret := by rw [hr.word hbelow hroom (Nat.le_refl _) (by omega)]; exact hE.ret
    env := hr.env_ok }

/-- The quiet pass after a resume, seen from the first entry. -/
theorem Resumed.returned (hr : Resumed prof.feat env hi top s s')
    (hE : Entry prof.feat env s hi width)
    (hbelow : hi + 16 ≤ top) (hroom : top + 272 ≤ env.stack.len)
    (hregs : RegsKept env s.proc.mm.mem s'.proc.mm.mem)
    (hx : Exit env hi s' res s'') : Returned prof.feat env hi top s res s'' := by
  have hE' := hr.entry hE hbelow hroom
  have henv' := exit_envOk hE' hx
  obtain ⟨hpk, hchk, _, hrd⟩ := exit_frame hx
  obtain ⟨g', mem', cf', zf', his, hax, hsp, hkeep, _⟩ := hx
  exact
    { rip := his.rip.trans (hr.word hbelow hroom (Nat.le_refl _) (by omega))
      rax := by rw [his.gpr]; exact hax
      rsp := by rw [his.gpr]; exact hsp
      keep := by rw [his.gpr, ← hr.gpr]; exact hkeep
      xmm5 := Eq.trans (by unfold xmmLo; rw [his.vec]) hr.xmm5
      xmm6 := Eq.trans (by unfold xmmLo; rw [his.vec]) hr.xmm6
      tf := his.tf
      ac := his.ac
      df := his.df.trans hr.df
      pkru := hpk.trans hr.pkru
      shstk := his.shstk
      env_ok := henv'
      tramp := fun h => TrampOk.of_stackFrame hE.env
        (fun a ha => hrd a (by unfold StackBelow; omega)) (hr.tramp h)
      regs := hregs.trans (regsKept_of_stack hE.env fun a ha => hrd a (by have := hE.top; unfold StackBelow; omega))
      code := fun i hi' => by
        obtain ⟨k1, k2⟩ := hr.code i hi'
        have hn : ¬ StackBelow env hi (Addr.add env.code.base i) := fun h =>
          callbackW_code hE.env (hi := hi) (by omega) hi' (Or.inl h)
        exact ⟨(hrd _ hn).trans k1, fun f p c => (hchk f p c _).trans (k2 f p c)⟩
      frames := fun a h1 h2 h3 =>
        (hrd a (by unfold StackBelow; omega)).trans (hr.frames a h1 h2 h3) }

/-- Writes to the native stack keep the guest memory mapped. -/
theorem mapped_of_stackFrame {P : HostLayout → GuestMem → Prop} {W : Addr → Prop} (hm : GuestMapped ver prof.feat env L m s P)
    (henv : EnvOk prof.feat env s) (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hf : MemFrame W s.proc.mm.mem s'.proc.mm.mem)
    (hW : ∀ a, W a → env.stack.base.toNat ≤ a.toNat ∧
      a.toNat < env.stack.base.toNat + env.stack.len) :
    GuestMapped ver prof.feat env L m s' P :=
  hm.frame henv hpk hf.check fun a ha =>
    hf.read a fun hw => (mappedBytes_not_scratch hm henv ha).2.2 (hW a hw)

/-- A store hit rules out a callback by uniqueness of the matching region. -/
theorem not_needsHost_of_storeHit {addr : UInt64} (h : L.StoreHit addr width) : ¬ NeedsHost L addr width := by
  rintro ⟨_, hno, c', hc', hwhy⟩
  obtain ⟨c, hc, hfl, hbd⟩ := h.resolve_left hno
  have e : c = c' := hc.unique hc'
  subst e
  rcases hwhy with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [hfl] at h2
    exact absurd h2 (by decide)
  · exact h1 hbd

/-- A writable account can serve its last word with all flat windows shut. -/
theorem last_word_without_callback :
    let L : HostLayout := ⟨fun _ => 0, fun _ => 0, fun _ => 0x8000, 0x9000, 1,
      fun _ => ⟨0x400000100, 16, 0x8000, 1⟩, fun _ => .ext 0⟩
    ¬ L.Open 0x400000108 8 ∧ L.StoreHit 0x400000108 8 ∧ ¬ NeedsHost L 0x400000108 8 := by
  intro L
  have hit : L.StoreHit 0x400000108 8 :=
    .inr ⟨0, ⟨by decide, by decide, fun j hj hj' => by
      have : j < 1 := hj'
      omega⟩, by decide, by decide⟩
  refine ⟨?_, hit, not_needsHost_of_storeHit hit⟩
  rintro ⟨rid, -, -, h⟩
  have : _ + 8 ≤ 0 := h
  omega

end Whole

/-! ## Count fault callbacks between pure ISA segments -/

section
variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {tables : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys tables}
  {s : State} {fast need : Prop} {blocked : Prop} {request retry P Q : State → Prop}

/-- The only non-ISA step is the indicated contract call. A successful reply
    reaches the refreshed retry point. A failed reply returns zero directly. -/
def OneFault (a : X64Arch) (H : HostCallContract ver a.profile env sys tables)
    (request retry P : State → Prop) (u : State) : Prop :=
  request u ∧ AtCallback env u ∧ ∀ g, ∃ t, H.call u g t g ∧
    ((env.exitCode t.proc.mm.mem = 0 ∧ ExecReach a.profile t (fun r => retry r ∧ ExecReach a.profile r P)) ∨
     (env.exitCode t.proc.mm.mem ≠ 0 ∧ ExecReach a.profile t (fun v => v.cpu.gpr.get rax = 0 ∧ P v)))

/-- An ISA prefix either returns directly or reaches a single fault callback.
    A fast prefix can serve a different covering row before the helper search.
    At the helper itself `fast` is false. A negative prepaid meter blocks
    stores only. Reads can open a row even with a prepaid suffix. -/
def HelperRun (a : X64Arch) (H : HostCallContract ver a.profile env sys tables)
    (s : State) (blocked : Prop) (fast need : Prop) (request retry P : State → Prop) : Prop :=
  ExecReach a.profile s fun u =>
    (((fast ∨ ¬ need) ∨ (blocked ∧ u.cpu.gpr.get rax = 0)) ∧ P u) ∨
    (need ∧ ¬ blocked ∧ OneFault a H request retry P u)

/-- A blocked miss suppresses dispatch, including the retry.
    The whole run is pure ISA and returns the null pointer. -/
theorem HelperRun.refused (run : HelperRun a H s blocked fast need request retry P)
    (miss : ¬ fast) (required : need) (low : blocked) :
    ExecReach a.profile s (fun t => t.cpu.gpr.get rax = 0 ∧ P t) := by
  refine ExecReach.mono run ?_
  rintro t (⟨(skip | ⟨_, zero⟩), out⟩ | ⟨_, paid, _⟩)
  · exact absurd required (skip.resolve_left miss)
  · exact ⟨zero, out⟩
  · exact absurd low paid

/-- An unblocked miss reaches exactly one callback between ISA segments. -/
theorem HelperRun.single (run : HelperRun a H s blocked fast need request retry P)
    (miss : ¬ fast) (required : need) (paid : ¬ blocked) :
    ExecReach a.profile s (OneFault a H request retry P) := by
  refine ExecReach.mono run ?_
  rintro t (⟨(skip | ⟨low, _⟩), _⟩ | ⟨_, _, call⟩)
  · exact absurd required (skip.resolve_left miss)
  · exact absurd low paid
  · exact call

/-- Forget the path decomposition, keeping the result of the same execution. -/
theorem HelperRun.reach (run : HelperRun a H s blocked fast need request retry P) :
    X64Arch.OReach a H s P := by
  intro g pos
  obtain ⟨k, u, r, out⟩ := X64Adequacy.X64Arch.of_execReach a run pos
  have before := X64Arch.stepN_oracle_of_machine a H g r
  rcases out with ⟨_, done⟩ | ⟨_, _, _, atCall, call⟩
  · exact ⟨k, (u, g), before, done, rfl⟩
  obtain ⟨t, step, after⟩ := call g
  have tail : ExecReach a.profile t P := by
    rcases after with ⟨_, served⟩ | ⟨_, failed⟩
    · exact served.trans fun _ h => h.2
    · exact failed.mono fun _ h => h.2
  obtain ⟨n, v, path, result⟩ := X64Adequacy.X64Arch.of_execReach a tail u.2
  have rest : StepN (a.oracleMachine H) (n + 1) (u, g) (v, g) :=
    .succ (ms₁ := ((t, u.2), g)) (.inr ⟨atCall, step, rfl⟩) (X64Arch.stepN_oracle_of_machine a H g path)
  exact ⟨_, (v, g), before.trans rest, result, rfl⟩

theorem HelperRun.afterPrefix (run : HelperRun a H s blocked False need request retry P)
    (allow : Prop) (f : ∀ t, P t → Q t) : HelperRun a H s blocked allow need request retry Q := by
  refine ExecReach.mono run ?_
  rintro u (⟨skip, result⟩ | ⟨required, paid, req, atCall, call⟩)
  · exact .inl ⟨skip.imp_left (fun h => h.imp_left False.elim), f u result⟩
  refine .inr ⟨required, paid, req, atCall, fun g => ?_⟩
  obtain ⟨t, step, tail⟩ := call g
  refine ⟨t, step, ?_⟩
  rcases tail with ⟨ok, served⟩ | ⟨err, failed⟩
  · exact .inl ⟨ok, served.mono fun _ h => ⟨h.1, h.2.mono f⟩⟩
  · exact .inr ⟨err, failed.mono fun v h => ⟨h.1, f v h.2⟩⟩

#trjitt_verify_axioms HelperRun.refused
#trjitt_verify_axioms HelperRun.single
#trjitt_verify_axioms HelperRun.reach
end

/-- On `NeedsHost`, a negative r15 returns zero by ISA alone. Otherwise
    a single store callback either fails with zero or reaches a refreshed hit
    and one pure-ISA retry. Only the refusal branch may return zero for a
    guest-valid store. The ordinary translation path uses no callback. -/
theorem store_translate_host (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : HostLayout)
    (m : GuestMem) (s : State) (buf : ByteArray) (bRef : Trjitt.Tactics.FrameSpec.CodeBuf)
    (off refOff hi top : Nat) (disp : Int32) (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 a.profile.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff)
    (hdisp : Addr.add env.code.base (off + 579) + disp.toBitVec.signExtend 64 =
      Addr.add env.code.base refOff)
    (hE : Entry a.profile.feat env s hi w.bytes.toNat)
    (hR : CallbackReady a.profile.feat env hi top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver a.profile.feat env L m s)
    (hserv : L.Servable a.profile.feat env m s) (hS : ServesFaults H) :
    HelperRun a H s ((s.cpu.gpr.get r15).toInt < 0) False (NeedsHost L addr w.bytes.toNat)
      (fun u => FaultEntry ver a.profile.feat env L m addr w.bytes.toNat (s.cpu.gpr.get r15) u)
      (fun r => r.cpu.rip = Addr.add env.code.base off ∧ r.cpu.gpr = s.cpu.gpr ∧
        TablesHold ver cfg env top r.proc.mm.mem ∧
        ∃ J, GuestMapped ver a.profile.feat env J m r ∧ J.StoreHit addr w.bytes.toNat)
      (fun s' => ∃ L' res,
      Returned a.profile.feat env hi top s res s' ∧
      (StoreTranslated ver a.profile.feat cfg env L L' m w addr v res s s' ∨ StoreRefused ver a.profile.feat env L L' m res s s') ∧
      (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem)) := by
  have hbelow := hR.below
  have hroom := hR.room
  have henv := hE.env
  unfold HelperRun
  by_cases hneed : NeedsHost L addr w.bytes.toNat
  · obtain ⟨q, rfl⟩ : ∃ q, hi = q + 120 := ⟨hi - 120, by have := hE.room; omega⟩
    have htop := hE.top
    have hstkT : ∀ b, StackBelow env (q + 24) b ∨ TableBytes env top b →
        env.stack.base.toNat ≤ b.toNat ∧ b.toNat < env.stack.base.toNat + env.stack.len := by
      intro b hb
      unfold StackBelow TableBytes at hb
      omega
    by_cases hlow : (s.cpu.gpr.get r15).toInt < 0
    · refine ExecReach.mono (cow_null (lo := q + 80) hE hrip hrax (storeCode_of_helperAt hload hlen hat)
        (cowCode_of_helperAt hload hlen hat) hm hneed (ite_eq_left hlow)) ?_
      rintro s5 hx
      have hm5 := exit_mapped hE hm hx
      have hbytes : ∀ b, TableBytes env top b →
          s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb =>
        (exit_frame hx).2.2.2 b (by unfold StackBelow; unfold TableBytes at hb; omega)
      have ret := (Resumed.refl hE).returned hE hbelow hroom (fun _ _ => rfl) hx
      refine .inl ⟨.inr ⟨hlow, ret.rax⟩, ?_⟩
      exact ⟨L, 0, ret,
        .inr ⟨hlow, rfl, rfl, fun h => h.frame (exit_frame hx).1 (exit_frame hx).2.1 (fun _ => rfl) rfl, hm5⟩,
        fun hT => hT.of_bytes henv hroom hm hm5 rfl rfl hbytes⟩
    refine ExecReach.mono (cow_to_callee hE hR hrip hrax
      (storeCode_of_helperAt hload hlen hat) (cowCode_of_helperAt hload hlen hat) hm hneed hlow (X64StoreFaultGuest.memWidth_bytes_le w)) ?_
    rintro s1 ⟨hF, hAt, hA⟩
    have hserv1 : L.Servable a.profile.feat env m s1 :=
      hserv.frame hA.pkru hA.frame.check (fun _ => rfl) rfl
    -- what the contract says about the call, whatever the host side
    refine .inr ⟨hneed, hlow, hF, hAt, fun g => ?_⟩
    obtain ⟨t, g', ht⟩ := H.returns (g := g) (Or.inl (Or.inl ⟨L, m, addr, w.bytes.toNat, _, hF⟩))
    obtain ⟨hr, hg⟩ := H.fault_sound ht hF
    subst hg
    refine ⟨t, ht, ?_⟩
    have hV := H.sysv ht
    have hFR := hr
    have hlive := fun hok => H.fault_live ht hF hok (hS hF hserv1 hok)
    have henvt := hV.env_ok hF.env_ok
    obtain ⟨hcu, hregs, L', hflat, hmt, hsv, hserved, hshut⟩ := hFR
    have hkeep : RegsKept env s.proc.mm.mem t.proc.mm.mem :=
      (regsKept_of_read henv fun a h1 h2 => hA.frame.read a fun hb => by
        have hd := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        unfold CallbackW StackBelow at hb
        dsimp only at hd
        omega).trans hregs
    have hservt := hsv hserv1
    by_cases hec : env.exitCode t.proc.mm.mem = 0
    · -- served: refresh, retry, and the second pass hits
      have hhit := (hserved hec).1
      refine .inl ⟨hec, ?_⟩
      refine ExecReach.mono (cow_served (cfg := cfg) hload hlen hat hem hdisp hE hR
        hrip hA hV henvt hcu hec) ?_
      rintro s4 ⟨hr, hpk4, hf4, hT4⟩
      have hm4 := mapped_of_stackFrame hmt henvt hpk4 hf4 hstkT
      refine ⟨⟨hr.rip.trans hrip, hr.gpr, hT4, L', hm4, (hserved hec).1⟩, ?_⟩
      have hE4 := hr.entry hE hbelow hroom
      have hload4 := loaded_kept hload hlen hr.pkru hr.code
      refine ExecReach.mono (store_translate_loaded a.profile ver cfg env L' m s4 buf
        off _ disp w addr v hcfg hload4 hlen hat hE4 (hr.rip.trans hrip)
        (by rw [hr.gpr]; exact hrax) hm4
        (not_needsHost_of_storeHit hhit)) ?_
      rintro s5 ⟨res, hx, htr⟩
      have hT5 : TablesHold ver cfg env top s5.proc.mm.mem :=
        hT4.of_bytes hr.env_ok hroom hm4 htr.mapped rfl rfl fun b hb =>
          (exit_frame hx).2.2.2 b (by unfold StackBelow; unfold TableBytes at hb; omega)
      exact ⟨L', res, hr.returned hE hbelow hroom (hkeep.trans (regsKept_of_stack henvt fun a ha =>
          hf4.read a fun hb => ha (hstkT a hb))) hx, .inl ⟨hflat, fun _ => (hservt.frame
          hpk4 hf4.check (fun _ => rfl) rfl).frame (exit_frame hx).1 (exit_frame hx).2.1
          (fun _ => rfl) rfl, htr⟩,
        fun _ => hT5⟩
    · -- refused: only a store the guest rejects is refused
      have hguest : m.storeWithCfg cfg w addr v = none := by
        cases hg : m.storeWithCfg cfg w addr v with
        | none => rfl
        | some m' =>
          exact absurd (hlive ((X64StoreFaultGuest.store_isSome_iff hm hcfg w addr v).mp (by rw [hg]; rfl))) hec
      refine .inr ⟨hec, ?_⟩
      refine ExecReach.mono (cow_failed (top := top) hload hlen hat hE hA hV henvt hcu
        hkeep hec) ?_
      rintro s5 ⟨hret, hpk5, hf5⟩
      have hm5 := mapped_of_stackFrame hmt henvt hpk5 hf5 (fun b hb => hstkT b (Or.inl hb))
      have hbytes : ∀ b, TableBytes env top b →
          s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb => by
        have h2 := hstkT b (Or.inr hb)
        unfold TableBytes at hb
        exact (hf5.read b (by unfold StackBelow; omega)).trans
          ((callee_frames hE hA hV).2 b (by omega) h2.2)
      refine ⟨hret.rax, ?_⟩
      exact ⟨L', 0, hret, .inl ⟨hflat, fun _ => hservt.frame hpk5 hf5.check (fun _ => rfl) rfl, ⟨hret.env_ok, hm5, fun _ => rfl,
        fun m' h => (by rw [hguest] at h; cases h), fun h => absurd rfl h⟩⟩,
        fun hT => hT.of_bytes henv hroom hm hm5 hflat (hshut hec) hbytes⟩
  · refine ExecReach.mono (store_translate_loaded a.profile ver cfg env L m s buf off hi
      disp w addr v hcfg hload hlen hat hE hrip hrax hm hneed) ?_
    rintro s5 ⟨res, hx, htr⟩
    have hbytes : ∀ b, TableBytes env top b →
        s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb =>
      (exit_frame hx).2.2.2 b (by unfold StackBelow; unfold TableBytes at hb; omega)
    refine .inl ⟨.inl (.inr hneed), ?_⟩
    exact ⟨L, res, (Resumed.refl hE).returned hE hbelow hroom (fun _ _ => rfl) hx, .inl ⟨rfl, fun h => h.frame
      (exit_frame hx).1 (exit_frame hx).2.1 (fun _ => rfl) rfl, htr⟩,
      fun hT => hT.of_bytes henv hroom hm htr.mapped rfl rfl hbytes⟩

#trjitt_verify_axioms not_needsHost_of_storeHit
#trjitt_verify_axioms store_translate_host

/-- The two dispatch outcomes specialized to the store helper's entry ABI. -/
theorem store_translate_miss (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : HostLayout)
    (m : GuestMem) (s : State) (buf : ByteArray) (bRef : Trjitt.Tactics.FrameSpec.CodeBuf)
    (off refOff hi top : Nat) (disp : Int32) (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 a.profile.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff)
    (hdisp : Addr.add env.code.base (off + 579) + disp.toBitVec.signExtend 64 =
      Addr.add env.code.base refOff)
    (hE : Entry a.profile.feat env s hi w.bytes.toNat)
    (hR : CallbackReady a.profile.feat env hi top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver a.profile.feat env L m s)
    (hserv : L.Servable a.profile.feat env m s) (hS : ServesFaults H)
    (need : NeedsHost L addr w.bytes.toNat) :
    ((s.cpu.gpr.get r15).toInt < 0 → ExecReach a.profile s (Returned a.profile.feat env hi top s 0)) ∧
    (0 ≤ (s.cpu.gpr.get r15).toInt → ExecReach a.profile s
      (OneFault a H (fun u => FaultEntry ver a.profile.feat env L m addr w.bytes.toNat (s.cpu.gpr.get r15) u)
        (fun r => r.cpu.rip = Addr.add env.code.base off ∧ r.cpu.gpr = s.cpu.gpr ∧
          TablesHold ver cfg env top r.proc.mm.mem ∧
          ∃ J, GuestMapped ver a.profile.feat env J m r ∧ J.StoreHit addr w.bytes.toNat)
        (fun t => ∃ res, Returned a.profile.feat env hi top s res t))) := by
  have path := store_translate_host a H cfg L m s buf bRef off refOff hi top disp w addr v
    hcfg hload hlen hat hem hdisp hE hR hrip hrax hm hserv hS
  have run := path.afterPrefix False (Q := fun t => ∃ res, Returned a.profile.feat env hi top s res t)
    fun _ ⟨_, res, ret, _⟩ => ⟨res, ret⟩
  refine ⟨fun low => ?_, fun paid => run.single id need (Int.not_lt.mpr paid)⟩
  refine (run.refused id need low).mono ?_
  rintro t ⟨zero, res, ret⟩
  rw [← zero, ret.rax]
  exact ret

#trjitt_verify_axioms store_translate_miss

/-- Change only the meter. The address, width, mapping, return address
    and callback setup are identical for the two boundary cases. -/
def setHelperMeter (s : State) (cu : BitVec 64) : State :=
  { s with cpu := { s.cpu with gpr := { s.cpu.gpr with r15 := cu } } }

theorem helper_entry_meter {feat : Features} {env : HostEnv} {ver : Version}
    {s : State} {hi top width : Nat} {L : HostLayout} {m : GuestMem}
    {tables : HostLayout → GuestMem → Prop} (cu : BitVec 64)
    (E : Entry feat env s hi width) (C : CallbackReady feat env hi top s)
    (M : GuestMapped ver feat env L m s tables) (V : L.Servable feat env m s) :
    let t := setHelperMeter s cu
    Entry feat env t hi width ∧ CallbackReady feat env hi top t ∧
    GuestMapped ver feat env L m t tables ∧ L.Servable feat env m t ∧
    t.cpu.gpr.get r15 = cu := by
  intro t
  have O := E.env
  exact ⟨⟨E.tf, E.ac, E.df, E.shstk, E.rsp, E.room, E.top, E.ctx, E.rcx, E.wpos, E.wlt, E.ret,
      ⟨O.ctx_canon, O.stack_canon, O.code_canon, O.ctx_stack, O.ctx_code, O.stack_code,
       O.ctx_read, O.ctx_write, O.stack_read, O.stack_write, O.noalias⟩⟩,
    ⟨C.align, C.below, C.room, C.entryRsp, C.tramp⟩,
    M.frame O rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl),
    V.frame rfl (fun _ _ _ _ => rfl) (fun _ => rfl) rfl, rfl⟩

/-- The actual trampoline gate used by `cow_head` and `lazy_head` differs
    on -1 and 0 even with exactly the same nonnull trampoline. -/
theorem helper_meter_boundary (s : State) {tr : BitVec 64} (live : tr ≠ 0) :
    let low := (setHelperMeter s (-1)).cpu.gpr.get r15
    let paid := (setHelperMeter s 0).cpu.gpr.get r15
    low.toInt < 0 ∧ gated low tr = 0 ∧ 0 ≤ paid.toInt ∧ gated paid tr = tr ∧ gated paid tr ≠ 0 :=
  ⟨by change (-1 : BitVec 64).toInt < 0; decide, rfl,
    by change 0 ≤ (0 : BitVec 64).toInt; decide, rfl, live⟩

#trjitt_verify_axioms helper_entry_meter
#trjitt_verify_axioms helper_meter_boundary

open X64HostOracle.LazyWitness in
/-- The materialized one-byte account really does require copy-on-write
    even though the guest accepts the store. A writable row avoids dispatch. -/
theorem store_miss_example :
    let L := byteLayout.reveal (fun _ => 1)
    let J := L.setRowFlags 0 1
    TableOk L byteMem ∧ GuestStoreOk byteMem 0x400001000 1 ∧
    NeedsHost L 0x400001000 1 ∧ ¬ L.StoreHit 0x400001000 1 ∧
    J.StoreHit 0x400001000 1 ∧ ¬ NeedsHost J 0x400001000 1 := by
  intro L J
  have closed : ¬ L.Open 0x400001000 1 := by
    rintro ⟨rid, _, _, fits⟩
    change _ + 1 ≤ 0 at fits
    omega
  have old := byte_ready.2.2.1
  have c : Candidate L 0x400001000 0 := ⟨old.lt, old.le, old.last⟩
  have c' : Candidate J 0x400001000 0 := ⟨c.lt, c.le, c.last⟩
  refine ⟨byte_ready.1.logical, .inr ⟨0, by decide, rfl, by decide, by decide⟩,
    ⟨by decide, closed, 0, c, .inl ⟨by decide +kernel, by decide⟩⟩, ?_,
    .inr ⟨0, c', by decide, by decide +kernel⟩, ?_⟩
  · intro ok
    obtain ⟨j, h, flags, _⟩ := ok.resolve_left closed
    rw [h.unique c] at flags
    exact absurd flags (by decide)
  · rintro ⟨_, _, j, h, why⟩
    rw [h.unique c'] at why
    exact absurd why (by decide +kernel)

#trjitt_verify_axioms store_miss_example

end Trjitt.Backend.X64StoreFault
