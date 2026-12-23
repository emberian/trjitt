import Trjitt.Backend.X64StoreFaultKit
import Trjitt.Backend.X64StoreFaultLayout
import Trjitt.Backend.X64StoreFaultGuest

/-!
# The store slow path of the x86-64 direct-mapping memory model

`emitX64TranslateHelper ver cfg true b (some refTgt)` translates a guest store address in `rax`
(width in `rcx`) to a host pointer, or returns `rax = 0`. This file follows the helper through
`ZellicX86.step`, one theorem per path that does not call the host:

* `wrap_guard`: `vaddr + (width - 1)` overflows 64 bits, so the helper returns `0`.
* `flat_hit`: a writable stack, input or heap region holds the bytes.
* `ext_hit`: a writable, not copy-on-write table entry holds the bytes.
* `ext_fail_readonly`, `ext_fail_oob`, `ext_fail_none`: the table refuses the store.
* `store_translate`: for a guest `storeWithCfg` (no stack-frame gaps) that does not need the
  host callback, the helper's result is `0` exactly when the guest store faults, and otherwise
  it is the host address at which the caller's store keeps `GuestMapped` for the guest result.

The helper's bytes enter as code-placement structures (`WrapCode`, `RegionCode`, `ExtCode`): one
field per instruction, at its offset in the helper and with its resolved displacement.
`storeCode_of_helperAt` derives them from the production helper's placement in a loaded image.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs

/-! ## 1. Entry, exit and code placement -/

/-- Native-stack addresses below offset `hi`: what the helper may write when it does not call
    the host. -/
def StackBelow (env : HostEnv) (hi : Nat) (a : Addr) : Prop :=
  env.stack.base.toNat ≤ a.toNat ∧ a.toNat < env.stack.base.toNat + hi

/-- The state at the helper's first instruction: `rsp = stack.base + hi` with room for the
    helper's pushes below and the caller's frame above (`[rsp + 24]` holds the context pointer),
    `rcx` is the access width, the return address is canonical, and `TF = AC = DF = 0`. -/
structure Entry (feat : Features) (env : HostEnv) (s : State) (hi width : Nat) : Prop where
  tf    : s.cpu.rflags.tf = false
  ac    : s.cpu.rflags.ac = false
  df    : s.cpu.rflags.df = false
  shstk : s.thread.shstk = none
  rsp   : s.cpu.gpr.get rsp = Addr.add env.stack.base hi
  room  : 120 ≤ hi
  top   : hi + 72 ≤ env.stack.len
  ctx   : rd64 s.proc.mm.mem (Addr.add env.stack.base (hi + 24)) = env.ctx
  rcx   : s.cpu.gpr.get rcx = BitVec.ofNat 64 width
  wpos  : 1 ≤ width
  wlt   : width < 2 ^ 32
  ret   : Addr.canonical feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base hi)) = true
  env   : EnvOk feat env s

/-- The helper returned `res` to its caller: control is at the return address with `rsp`
    popped, `rax = res`, every other general register and the vector registers are those of the
    entry state `s`, and memory differs from the entry memory only below the entry `rsp`. -/
def Exit (env : HostEnv) (hi : Nat) (s : State) (res : BitVec 64) (s' : State) : Prop :=
  ∃ g' mem' cf' zf',
    Is s.cpu.pkru s.cpu.rflags.df s'
      ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base hi), g', mem', s.cpu.vec, cf', zf'⟩ ∧
    g'.get rax = res ∧ g'.get rsp = Addr.add env.stack.base (hi + 8) ∧
    Keep [rax, rsp] s.cpu.gpr g' ∧
    MemFrame (StackBelow env hi) s.proc.mm.mem mem'

/-- The instruction bytes `bs` sit at offset `k` of a helper placed at offset `off` of the code
    image, in state `s`. -/
def InsnAt (feat : Features) (s : State) (env : HostEnv) (off k : Nat) (bs : List Byte) : Prop :=
  BytesAt feat s (Addr.add (Addr.add env.code.base off) k) bs ∧ off + k + bs.length ≤ env.code.len

theorem stackBelow_push {feat : Features} {env : HostEnv} {s : State} (henv : EnvOk feat env s)
    {hi o : Nat} (ho : o + 8 ≤ hi) (hhi : hi ≤ env.stack.len) :
    ∀ i, i < 8 → StackBelow env hi (Addr.add (Addr.add env.stack.base o) i) := by
  intro i hi'
  rw [addr_add_add]
  have := span_add_toNat henv.stack_canon (i := o + i) (by omega)
  unfold StackBelow
  omega

theorem stackBelow_above {feat : Features} {env : HostEnv} {s : State} (henv : EnvOk feat env s)
    {hi o n : Nat} (ho : hi ≤ o) (hlen : o + n ≤ env.stack.len) :
    ∀ i, i < n → ¬ StackBelow env hi (Addr.add (Addr.add env.stack.base o) i) := by
  intro i hi'
  rw [addr_add_add]
  have := span_add_toNat henv.stack_canon (i := o + i) (by omega)
  unfold StackBelow
  omega

/-- A byte range inside a canonical span disjoint from the native stack is not below `rsp`. -/
theorem stackBelow_other {feat : Features} {env : HostEnv} {s : State} (_henv : EnvOk feat env s)
    {sp : HostSpan} (hcan : sp.canonicalLa48) (hd : sp.disjoint env.stack)
    {hi o n : Nat} (hhi : hi ≤ env.stack.len) (hlen : o + n ≤ sp.len) :
    ∀ i, i < n → ¬ StackBelow env hi (Addr.add (Addr.add sp.base o) i) := by
  intro i hi'
  rw [addr_add_add]
  have := span_add_toNat hcan (i := o + i) (by omega)
  unfold StackBelow
  unfold HostSpan.disjoint at hd
  omega

theorem codeK_of_insnAt {feat : Features} {env : HostEnv} {s : State} {off hi : Nat}
    (henv : EnvOk feat env s) (hhi : hi ≤ env.stack.len) (k : Nat) (bs : List Byte)
    (h : InsnAt feat s env off k bs) :
    CodeK feat ⟨s, StackBelow env hi, env.stack⟩ (Addr.add (Addr.add env.code.base off) k) bs := by
  refine ⟨h.1, ?_⟩
  rw [addr_add_add]
  exact stackBelow_other henv henv.code_canon (HostSpan.disjoint_symm henv.stack_code) hhi h.2

/-! ## 2. The wrap guard -/

/-- The helper's first ten instructions: the 64-bit wrap guard and the reload of the context
    pointer. -/
structure WrapCode (P : Nat → List Byte → Prop) : Prop where
  push : P 0 (Trjitt.Emit.X64Encoder.push64 r11)
  test : P 2 (Trjitt.Emit.X64Encoder.test64rr rcx rcx)
  je   : P 5 (jccRel8 .e 14)
  lea  : P 7 (lea64Disp r11 rcx (-1))
  add  : P 11 (alu64rr .add r11 rax)
  jae  : P 14 (jccRel8 .ae 5)
  pop  : P 16 (Trjitt.Emit.X64Encoder.pop64 r11)
  xor  : P 18 (alu32rr .xor rax rax)
  ret  : P 20 Trjitt.Emit.X64Encoder.ret
  ctx  : P 21 (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 32)

theorem WrapCode.imp {P Q : Nat → List Byte → Prop} (h : ∀ k bs, P k bs → Q k bs)
    (c : WrapCode P) : WrapCode Q := by
  cases c; constructor <;> (apply h; assumption)

theorem width_ne_zero {width : Nat} (h1 : 1 ≤ width) (h2 : width < 2 ^ 32) :
    (BitVec.ofNat 64 width &&& BitVec.ofNat 64 width == 0) = false := by
  rw [BitVec.and_self]
  apply beq_eq_false_iff_ne.mpr
  intro h
  have hn : (BitVec.ofNat 64 width).toNat ≠ 0 := by rw [BitVec.toNat_ofNat]; omega
  rw [h] at hn
  exact hn rfl

theorem width_pred {width : Nat} (h1 : 1 ≤ width) (h2 : width < 2 ^ 32) :
    (BitVec.ofNat 64 width + (-1 : Int32).toBitVec.signExtend 64).toNat = width - 1 := by
  have hm : (-1 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Item 1. When `vaddr + (width - 1)` does not fit in 64 bits the helper returns `0` after
    nine instructions. -/
theorem wrap_guard (prof : Profile) (env : HostEnv) (s : State) (off hi width : Nat)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hC : WrapCode (InsnAt prof.feat s env off))
    (hwrap : 2 ^ 64 ≤ (s.cpu.gpr.get rax).toNat + (width - 1)) :
    ExecSteps prof 9 s (Exit env hi s 0) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 8 := ⟨hi - 8, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have hX : ActOk prof.feat ⟨s, StackBelow env (lo + 8), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have C := hC.imp (codeK_of_insnAt (hi := lo + 8) henv (by omega))
  have hrcx : s.cpu.gpr.rcx = BitVec.ofNat 64 width := hE.rcx
  have hz := width_ne_zero hE.wpos hE.wlt
  rw [← hrcx] at hz
  have hcf : decide (2 ^ 64 ≤ (s.cpu.gpr.rcx + (-1 : Int32).toBitVec.signExtend 64).toNat +
      s.cpu.gpr.rax.toNat) = true := by
    rw [hrcx, width_pred hE.wpos hE.wlt]
    exact decide_eq_true (by have : (s.cpu.gpr.get rax).toNat = s.cpu.gpr.rax.toNat := rfl; omega)
  have h0 := Run.start (W := StackBelow env (lo + 8)) (stack := env.stack) hE.tf hE.ac hE.shstk
    henv.noalias hrip hE.rsp (by omega)
  kstep (Run.push hX h0 r11 2 C.push (stackBelow_push henv (by omega) (by omega))) => s1 h1
  kreg h1 (K.test64rr h1.is rcx rcx 5 (h1.code C.test)) => s2 h2
  kreg h2 (K.jcc8_fall h2.is .e 14 7 (h2.code C.je) rfl (cc_e_f hz)) => s3 h3
  kreg h3 (K.lea64 h3.is r11 rcx (-1) 11 (h3.code C.lea)) => s4 h4
  kreg h4 (K.add64rr h4.is r11 rax 14 (h4.code C.add)) => s5 h5
  kreg h5 (K.jcc8_fall h5.is .ae 5 16 (h5.code C.jae) rfl (cc_ae_f hcf)) => s6 h6
  kstep (Run.pop hX h6 r11 18 C.pop) => s7 h7
  kreg h7 (K.xor32rr h7.is rax rax 20 (h7.code C.xor)) => s8 h8
  refine (Run.ret hX h8 C.ret (show lo + 8 + 8 ≤ env.stack.len by omega)
    (stackBelow_above henv (Nat.le_refl _) (by omega)) hE.ret).mono ?_
  rintro s9 ⟨h9, hf⟩
  refine ⟨_, _, _, _, h9, ?_, rfl, ?_, hf⟩
  · show ((s.cpu.gpr.rax.setWidth 32 ^^^ s.cpu.gpr.rax.setWidth 32).setWidth 64) = 0
    simp
  · kit_keep

#trjitt_verify_axioms wrap_guard

/-! ## 3. One flat-region attempt -/

/-- One `emitRegionTry` block at helper offset `k0` (no stack-gap check): the tag test, the
    bounds test against the store length field, the hit return and the miss landing. -/
structure RegionCode (P : Nat → List Byte → Prop) (k0 : Nat) (tag ptrOff lenOff : Int32) :
    Prop where
  push1 : P k0 (Trjitt.Emit.X64Encoder.push64 rax)
  shr   : P (k0 + 1) (Trjitt.Emit.X64Encoder.shift64imm .shr rax 32)
  cmp   : P (k0 + 5) (alu64ri32 .cmp rax tag)
  pop1  : P (k0 + 9) (Trjitt.Emit.X64Encoder.pop64 rax)
  jne   : P (k0 + 10) (jccRel8 .ne 53)
  push2 : P (k0 + 12) (Trjitt.Emit.X64Encoder.push64 rax)
  zext  : P (k0 + 13) (Trjitt.Emit.X64Encoder.mov32rr rax rax)
  ctx1  : P (k0 + 15) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  len   : P (k0 + 20) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff)
  sub   : P (k0 + 27) (alu64rr .sub r11 rcx)
  jb    : P (k0 + 30) (jccRel8 .b 27)
  cmpb  : P (k0 + 32) (alu64rr .cmp rax r11)
  ja    : P (k0 + 35) (jccRel8 .a 22)
  ctx2  : P (k0 + 37) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  ptr   : P (k0 + 42) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff)
  add   : P (k0 + 49) (alu64rr .add rax r11)
  drop  : P (k0 + 52) (alu64ri32 .add rsp 8)
  pop2  : P (k0 + 56) (Trjitt.Emit.X64Encoder.pop64 r11)
  ret   : P (k0 + 58) Trjitt.Emit.X64Encoder.ret
  pop3  : P (k0 + 59) (Trjitt.Emit.X64Encoder.pop64 rax)
  ctx3  : P (k0 + 60) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 32)

theorem RegionCode.imp {P Q : Nat → List Byte → Prop} {k0 : Nat} {tag ptrOff lenOff : Int32}
    (h : ∀ k bs, P k bs → Q k bs) (c : RegionCode P k0 tag ptrOff lenOff) :
    RegionCode Q k0 tag ptrOff lenOff := by
  cases c; constructor <;> (apply h; assumption)

/-- Encoding facts of a region attempt: the tag `t` is an 8-bit immediate and the context
    offsets `dp`, `dl` of the pointer and length fields are 32-bit displacements. -/
structure RegionParams (tag ptrOff lenOff : Int32) (t dp dl : Nat) : Prop where
  tag_len : (alu64ri32 .cmp rax tag).length = 4
  len_len : (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff).length = 7
  ptr_len : (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff).length = 7
  tag_val : tag.toBitVec.signExtend 64 = BitVec.ofNat 64 t
  len_val : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dl
  ptr_val : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dp
  len_fit : dl + 8 ≤ 0x118
  ptr_fit : dp + 8 ≤ 0x118

theorem regionParams_stack : RegionParams 2 0xC8 0xD0 2 0xC8 0xD0 := by
  constructor <;> decide +kernel

theorem regionParams_input : RegionParams 4 0xE8 0xF0 4 0xE8 0xF0 := by
  constructor <;> decide +kernel

theorem regionParams_heap : RegionParams 3 0xD8 0xE0 3 0xD8 0xE0 := by
  constructor <;> decide +kernel

/-- What a region attempt needs of its surroundings. `rsp = stack.base + (o + 8)` (one word
    below the helper's entry `rsp`), the word at `stack.base + (o + 40)` is the context pointer
    `ctx` and is not written, the context is readable and not written, and the slot the block
    pushes into may be written. -/
structure RegionFrame (feat : Features) (X : Act) (ctx : Addr) (o : Nat) : Prop where
  act    : ActOk feat X
  ctxR   : X86SpanPerm feat X.s0 ⟨ctx, 0x118⟩ .read
  ctxK   : ∀ off n, off + n ≤ 0x118 → ∀ i, i < n → ¬ X.W (Addr.add (Addr.add ctx off) i)
  slot   : rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 40)) = ctx
  slotK  : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (o + 40)) i)
  slotIn : o + 48 ≤ X.stack.len
  pushW  : ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i)

section Region

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {k0 : Nat}
  {tag ptrOff lenOff : Int32} {t dp dl : Nat} {ctx : Addr} {o : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- (a) The tag does not match: five instructions later control is past the block with every
    register and the stack as before. -/
theorem region_tag_miss {vs : List (BitVec 64)}
    (P : RegionParams tag ptrOff lenOff t dp dl) (F : RegionFrame prof.feat X ctx o)
    (C : RegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 tag ptrOff lenOff)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) vs)
    (hmiss : (g.get rax >>> 32 == BitVec.ofNat 64 t) = false)
    (hnext : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 65)) = true) :
    ExecSteps prof 5 s (fun s' => ∃ mem' cf' zf',
      Run X s' ⟨Addr.add e (k0 + 65), g, mem', vec, cf', zf'⟩ (o + 8) vs) := by
  have hX := F.act
  have hsp := h.sp
  kit_norm at hmiss
  kstep (Run.push hX h rax (k0 + 1) C.push1 F.pushW) => s1 h1
  kregx h1 (K.shift64imm h1.is .shr rax 32 (k0 + 5) (h1.code C.shr)) => s2 h2
  kreg h2 (K.cmp64ri h2.is rax tag (k0 + 9) (h2.code C.cmp) (kadd P.tag_len)) => s3 h3
  kstep (Run.pop hX h3 rax (k0 + 10) C.pop1) => s4 h4
  have hzf : (evalX64Shift .shr g.rax ((32 : UInt8).toNat % 64) ==
      tag.toBitVec.signExtend 64) = false := by
    rw [P.tag_val, evalShr32]; exact hmiss
  have h5 := K.jcc8_taken h4.is .ne 53 (k0 + 12) (k0 + 65) (h4.code C.jne) rfl (cc_ne_t hzf)
    (tgt_fwd _ _ 53 _ (by decide +kernel)) hnext
  refine (Run.reg h4 h5 rfl).mono ?_
  intro s5 h5
  exact ⟨_, _, _, h5.congr_g (by kit_gext hsp)⟩

/-- The first ten instructions of a region attempt whose tag matches: control is at the first
    bounds branch with `rax` the low 32 bits of the address, `r11 = wlen - width`, and the
    address saved on the stack. -/
theorem region_prefix {vs : List (BitVec 64)}
    (P : RegionParams tag ptrOff lenOff t dp dl) (F : RegionFrame prof.feat X ctx o)
    (C : RegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 tag ptrOff lenOff)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) vs)
    {wl : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (htag : g.get rax >>> 32 = BitVec.ofNat 64 t) :
    ExecSteps prof 10 s (fun s' => ∃ mem',
      Run X s' ⟨Addr.add e (k0 + 30),
        ((g.set rsp (Addr.add X.stack.base o)).set rax
          (((g.get rax).setWidth 32).setWidth 64)).set r11 (wl - g.get rcx),
        mem', vec, decide (wl.toNat < (g.get rcx).toNat), wl == g.get rcx⟩
        o (g.get rax :: vs)) := by
  have hX := F.act
  have hsp := h.sp
  have hin := F.slotIn
  kit_norm at htag
  kstep (Run.push hX h rax (k0 + 1) C.push1 F.pushW) => s1 h1
  kregx h1 (K.shift64imm h1.is .shr rax 32 (k0 + 5) (h1.code C.shr)) => s2 h2
  kreg h2 (K.cmp64ri h2.is rax tag (k0 + 9) (h2.code C.cmp) (kadd P.tag_len)) => s3 h3
  kstep (Run.pop hX h3 rax (k0 + 10) C.pop1) => s4 h4
  have hzf : (evalX64Shift .shr g.rax ((32 : UInt8).toNat % 64) ==
      tag.toBitVec.signExtend 64) = true := by
    rw [P.tag_val, evalShr32, htag]; exact beq_self_eq_true _
  kreg h4 (K.jcc8_fall h4.is .ne 53 (k0 + 12) (h4.code C.jne) rfl (cc_ne_f hzf)) => s5 h5
  kstep (Run.push hX h5 rax (k0 + 13) C.push2 F.pushW) => s6 h6
  kreg h6 (K.mov32rr h6.is rax rax (k0 + 15) (h6.code C.zext)) => s7 h7
  kstep (Run.load64 h7 r11 rsp 40 (k0 + 20) X.stack (o + 40) ctx C.ctx1 hX.read (by omega)
    (ea_off rfl sext_i32_40) ((h7.kept64 F.slotK).trans F.slot)) => s8 h8
  kstep (Run.load64 h8 r11 r11 lenOff (k0 + 27) ⟨ctx, 0x118⟩ dl wl C.len F.ctxR P.len_fit
    (ea_base rfl P.len_val) ((h8.kept64 (F.ctxK dl 8 P.len_fit)).trans hwl)
    (kadd P.len_len)) => s9 h9
  have h10 := K.sub64rr h9.is r11 rcx (k0 + 30) (h9.code C.sub)
  refine (Run.reg h9 h10 (by kit_rsp)).mono ?_
  intro s10 h10
  kit_norm at h10
  exact ⟨_, h10.congr_g (by kit_gext hsp)⟩

/-- (b) The tag matches but the access is out of the region's store bounds: control is past
    the block with `r11` reloaded with the context pointer and everything else as before. -/
theorem region_bounds_miss {vs : List (BitVec 64)}
    (P : RegionParams tag ptrOff lenOff t dp dl) (F : RegionFrame prof.feat X ctx o)
    (C : RegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 tag ptrOff lenOff)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) vs)
    {wl : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (htag : g.get rax >>> 32 = BitVec.ofNat 64 t)
    (hmiss : wl.toNat < (g.get rcx).toNat ∨
      (wl - g.get rcx).toNat < (((g.get rax).setWidth 32).setWidth 64).toNat) :
    ExecReach prof s (fun s' => ∃ mem' cf' zf',
      Run X s' ⟨Addr.add e (k0 + 65), g.set r11 ctx, mem', vec, cf', zf'⟩ (o + 8) vs) := by
  have hX := F.act
  have hsp := h.sp
  have hin := F.slotIn
  kit_norm at hmiss
  have hland : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 59)) = true :=
    C.pop3.canon (by decide +kernel)
  -- the miss landing: restore the address and reload the context pointer
  have tail : ∀ (s' : State) (mem' : ZellicX86.Memory) (cf' zf' : Bool) (r11v : BitVec 64),
      Run X s' ⟨Addr.add e (k0 + 59),
        { g with rsp := Addr.add X.stack.base o,
                 rax := (g.rax.setWidth 32).setWidth 64, r11 := r11v },
        mem', vec, cf', zf'⟩ o (g.rax :: vs) →
      ExecSteps prof 2 s' (fun s'' => ∃ mem'' cf'' zf'',
        Run X s'' ⟨Addr.add e (k0 + 65), g.set r11 ctx, mem'', vec, cf'', zf''⟩ (o + 8) vs) := by
    intro s' mem' cf' zf' r11v h'
    kstep (Run.pop hX h' rax (k0 + 60) C.pop3) => t1 g1
    have g2 := Run.load64 g1 r11 rsp 32 (k0 + 65) X.stack (o + 40) ctx C.ctx3 hX.read (by omega)
      (ea_off (o := o + 8) (d := 32) rfl sext_i32_32) ((g1.kept64 F.slotK).trans F.slot)
    refine g2.mono ?_
    intro t2 g2
    kit_norm at g2
    exact ⟨_, _, _, g2.congr_g (by kit_gext hsp)⟩
  refine ExecReach.trans (ExecReach.of_steps (region_prefix P F C h hwl htag)) ?_
  rintro s10 ⟨mem10, h10⟩
  kit_norm at h10
  by_cases hb : wl.toNat < g.rcx.toNat
  · -- `jb` taken
    have hj := K.jcc8_taken h10.is .b 27 (k0 + 32) (k0 + 59) (h10.code C.jb) rfl
      (cc_b_t (decide_eq_true hb)) (tgt_fwd _ _ 27 _ (by decide +kernel)) hland
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h10 hj rfl)) ?_
    intro s11 h11
    exact ExecReach.of_steps (tail s11 _ _ _ _ h11)
  · have hgt : (wl - g.rcx).toNat < ((g.rax.setWidth 32).setWidth 64).toNat := by
      rcases hmiss with h1 | h1
      · exact absurd h1 hb
      · exact h1
    have hj := K.jcc8_fall h10.is .b 27 (k0 + 32) (h10.code C.jb) rfl
      (cc_b_f (decide_eq_false hb))
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h10 hj rfl)) ?_
    intro s11 h11
    have hc := K.cmp64rr h11.is rax r11 (k0 + 35) (h11.code C.cmpb)
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h11 hc rfl)) ?_
    intro s12 h12
    kit_norm at h12
    have hcf : decide (((g.rax.setWidth 32).setWidth 64).toNat < (wl - g.rcx).toNat) = false :=
      decide_eq_false (by omega)
    have hzf : ((g.rax.setWidth 32).setWidth 64 == wl - g.rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at hgt
      exact Nat.lt_irrefl _ hgt
    have hj2 := K.jcc8_taken h12.is .a 22 (k0 + 37) (k0 + 59) (h12.code C.ja) rfl
      (cc_a_t hcf hzf) (tgt_fwd _ _ 22 _ (by decide +kernel)) hland
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h12 hj2 rfl)) ?_
    intro s13 h13
    exact ExecReach.of_steps (tail s13 _ _ _ _ h13)

/-- (c) The tag matches and the access is inside the region's store bounds: the helper
    returns `wptr + off`, where `off` is the low 32 bits of the address. -/
theorem region_hit {v11 : BitVec 64}
    (P : RegionParams tag ptrOff lenOff t dp dl) (F : RegionFrame prof.feat X ctx o)
    (C : RegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 tag ptrOff lenOff)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) [v11])
    {wl wp : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx dp) = wp)
    (htag : g.get rax >>> 32 = BitVec.ofNat 64 t)
    (hlen : (g.get rcx).toNat ≤ wl.toNat)
    (hoff : (((g.get rax).setWidth 32).setWidth 64).toNat ≤ (wl - g.get rcx).toNat)
    (hretIn : o + 24 ≤ X.stack.len)
    (hretK : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (o + 16)) i))
    (hcan : Addr.canonical prof.feat.la57
      (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16))) = true) :
    ExecSteps prof 19 s (fun s' => ∃ mem' cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16)),
          ((g.set rax (((g.get rax).setWidth 32).setWidth 64 + wp)).set r11 v11).set rsp
            (Addr.add X.stack.base (o + 24)),
          mem', vec, cf', zf'⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem') := by
  have hX := F.act
  have hsp := h.sp
  have hin := F.slotIn
  kit_norm at hlen
  kit_norm at hoff
  refine ExecSteps.trans (n1 := 10) (n2 := 9) (region_prefix P F C h hwl htag) ?_
  rintro s10 ⟨mem10, h10⟩
  kit_norm at h10
  kreg h10 (K.jcc8_fall h10.is .b 27 (k0 + 32) (h10.code C.jb) rfl
    (cc_b_f (decide_eq_false (by omega)))) => s11 h11
  kreg h11 (K.cmp64rr h11.is rax r11 (k0 + 35) (h11.code C.cmpb)) => s12 h12
  have hbe : decide (((g.rax.setWidth 32).setWidth 64).toNat < (wl - g.rcx).toNat) = true ∨
      ((g.rax.setWidth 32).setWidth 64 == wl - g.rcx) = true := by
    by_cases hlt : ((g.rax.setWidth 32).setWidth 64).toNat < (wl - g.rcx).toNat
    · exact Or.inl (decide_eq_true hlt)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
  kreg h12 (K.jcc8_fall h12.is .a 22 (k0 + 37) (h12.code C.ja) rfl (cc_a_f hbe)) => s13 h13
  kstep (Run.load64 h13 r11 rsp 40 (k0 + 42) X.stack (o + 40) ctx C.ctx2 hX.read (by omega)
    (ea_off rfl sext_i32_40) ((h13.kept64 F.slotK).trans F.slot)) => s14 h14
  kstep (Run.load64 h14 r11 r11 ptrOff (k0 + 49) ⟨ctx, 0x118⟩ dp wp C.ptr F.ctxR P.ptr_fit
    (ea_base rfl P.ptr_val) ((h14.kept64 (F.ctxK dp 8 P.ptr_fit)).trans hwp)
    (kadd P.ptr_len)) => s15 h15
  kreg h15 (K.add64rr h15.is rax r11 (k0 + 52) (h15.code C.add)) => s16 h16
  kstepx (Run.drop h16 (k0 + 56) C.drop) => s17 h17
  kstep (Run.pop hX h17 r11 (k0 + 58) C.pop2) => s18 h18
  refine (Run.ret hX h18 C.ret hretIn hretK hcan).mono ?_
  rintro s19 ⟨h19, hf⟩
  kit_norm at h19
  exact ⟨_, _, _, h19.congr_g (by kit_gext hsp), hf⟩

end Region

#trjitt_verify_axioms region_tag_miss
#trjitt_verify_axioms region_prefix
#trjitt_verify_axioms region_bounds_miss
#trjitt_verify_axioms region_hit

/-! ## 4. Flat-region hits -/

/-- The helper through its three flat-region attempts (stack, input, heap; tags 2, 4, 3). -/
structure FlatCode (P : Nat → List Byte → Prop) : Prop where
  wrap  : WrapCode P
  stack : RegionCode P 26 2 0xC8 0xD0
  input : RegionCode P 91 4 0xE8 0xF0
  heap  : RegionCode P 156 3 0xD8 0xE0

theorem FlatCode.imp {P Q : Nat → List Byte → Prop} (h : ∀ k bs, P k bs → Q k bs)
    (c : FlatCode P) : FlatCode Q :=
  ⟨c.wrap.imp h, c.stack.imp h, c.input.imp h, c.heap.imp h⟩

/-- The first seven instructions when the wrap guard passes: `r11` is saved and reloaded with
    the context pointer. -/
theorem prologue {prof : Profile} {env : HostEnv} {s : State} {off lo width : Nat}
    (hE : Entry prof.feat env s (lo + 16) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (C : WrapCode (fun k bs => CodeK prof.feat ⟨s, StackBelow env (lo + 16), env.stack⟩
      (Addr.add (Addr.add env.code.base off) k) bs))
    (hnowrap : (s.cpu.gpr.get rax).toNat + (width - 1) < 2 ^ 64) :
    ExecSteps prof 7 s (fun s' => ∃ mem' cf' zf',
      Run ⟨s, StackBelow env (lo + 16), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) 26,
          (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 8))).set r11 env.ctx,
          mem', s.cpu.vec, cf', zf'⟩
        (lo + 8) [s.cpu.gpr.get r11]) := by
  have henv := hE.env
  have htop := hE.top
  have hX : ActOk prof.feat ⟨s, StackBelow env (lo + 16), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hrcx : s.cpu.gpr.rcx = BitVec.ofNat 64 width := hE.rcx
  have hz := width_ne_zero hE.wpos hE.wlt
  rw [← hrcx] at hz
  have hcf : decide (2 ^ 64 ≤ (s.cpu.gpr.rcx + (-1 : Int32).toBitVec.signExtend 64).toNat +
      s.cpu.gpr.rax.toNat) = false := by
    rw [hrcx, width_pred hE.wpos hE.wlt]
    exact decide_eq_false (by have : (s.cpu.gpr.get rax).toNat = s.cpu.gpr.rax.toNat := rfl; omega)
  have h0 := Run.start (W := StackBelow env (lo + 16)) (stack := env.stack) hE.tf hE.ac hE.shstk
    henv.noalias hrip hE.rsp (by omega)
  kstep (Run.push hX h0 r11 2 C.push (stackBelow_push henv (by omega) (by omega))) => s1 h1
  kreg h1 (K.test64rr h1.is rcx rcx 5 (h1.code C.test)) => s2 h2
  kreg h2 (K.jcc8_fall h2.is .e 14 7 (h2.code C.je) rfl (cc_e_f hz)) => s3 h3
  kreg h3 (K.lea64 h3.is r11 rcx (-1) 11 (h3.code C.lea)) => s4 h4
  kreg h4 (K.add64rr h4.is r11 rax 14 (h4.code C.add)) => s5 h5
  kreg h5 (K.jcc8_taken h5.is .ae 5 16 21 (h5.code C.jae) rfl (cc_ae_t hcf)
    (tgt_fwd _ _ 5 _ (by decide +kernel)) (C.ctx.canon (by decide +kernel))) => s6 h6
  have h7 := Run.load64 h6 r11 rsp 32 26 env.stack (lo + 40) env.ctx C.ctx hX.read
    (show lo + 40 + 8 ≤ env.stack.len by omega)
    (ea_off (o := lo + 8) (d := 32) rfl sext_i32_32)
    ((h6.kept64 (stackBelow_above henv (by omega) (show lo + 40 + 8 ≤ env.stack.len by omega))).trans
      hE.ctx)
  refine h7.mono ?_
  intro s7 h7
  kit_norm at h7
  exact ⟨_, _, _, h7.congr_g (by kit_gext rfl)⟩

/-- The surroundings of the region attempts in a helper entered at `rsp = stack.base + lo + 16`. -/
theorem regionFrame_of_entry {prof : Profile} {env : HostEnv} {s : State} {lo width : Nat}
    (hE : Entry prof.feat env s (lo + 16) width) :
    RegionFrame prof.feat ⟨s, StackBelow env (lo + 16), env.stack⟩ env.ctx lo := by
  have henv := hE.env
  have htop := hE.top
  exact
    { act := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
      ctxR := henv.ctx_read
      ctxK := fun off n hn =>
        stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack (by omega) hn
      slot := hE.ctx
      slotK := stackBelow_above henv (by omega) (show lo + 40 + 8 ≤ env.stack.len by omega)
      slotIn := show lo + 48 ≤ env.stack.len by omega
      pushW := stackBelow_push henv (by omega) (by omega) }

theorem offsetOf_some {r : MemRegion} {vaddr len : UInt64} {o : Nat}
    (h : r.offsetOf vaddr len = some o) :
    r.vaddr.toNat ≤ vaddr.toNat ∧ o = vaddr.toNat - r.vaddr.toNat ∧ o + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  by_cases hge : vaddr ≥ r.vaddr
  · simp only [hge, ↓reduceIte] at h
    by_cases hb : (vaddr - r.vaddr).toNat + len.toNat ≤ r.data.size
    · simp only [hb, ↓reduceIte] at h
      have ho : (vaddr - r.vaddr).toNat = o := Option.some.inj h
      have hle : r.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge
      rw [UInt64.toNat_sub_of_le _ _ hge] at ho hb
      exact ⟨hle, ho.symm, by omega⟩
    · simp only [hb, ↓reduceIte] at h; cases h
  · simp only [hge, ↓reduceIte] at h; cases h

/-- Tag and 32-bit offset of an address `t * 2^32 + o` with `o < 2^32`. -/
theorem flat_split {vaddr : UInt64} {t o : Nat} (ho : o < 2 ^ 32)
    (hv : vaddr.toNat = t * 2 ^ 32 + o) :
    vaddr.toBitVec >>> 32 = BitVec.ofNat 64 t ∧
    (vaddr.toBitVec.setWidth 32).setWidth 64 = BitVec.ofNat 64 o := by
  have hvn : vaddr.toBitVec.toNat = vaddr.toNat := rfl
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hvn, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hvn, BitVec.toNat_ofNat]
    omega

theorem ofNat_beq_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- What `GuestMapped` says about a writable flat region that contains the access. -/
theorem flat_facts {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw : (getRegion m rid).writable = true)
    {vaddr : UInt64} {width o : Nat} (hw2 : width < 2 ^ 32)
    (ho : (getRegion m rid).offsetOf vaddr (UInt64.ofNat width) = some o) :
    rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid)) =
      BitVec.ofNat 64 (getRegion m rid).data.size ∧
    rd64 s.proc.mm.mem (Addr.add env.ctx (flatWptrOff rid)) = L.flatPtr rid ∧
    vaddr.toNat = (flatBase rid).toNat + o ∧ o + width ≤ (getRegion m rid).data.size ∧
    (getRegion m rid).data.size ≤ 2 ^ 32 := by
  obtain ⟨hle, hoeq, hbound⟩ := offsetOf_some ho
  rw [hm.flat_vaddr rid hrid] at hle hoeq
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hbound
  have hlen := hm.flat_wlen rid hrid
  rw [hw] at hlen
  exact ⟨hlen, hm.flat_wptr rid hrid, by omega, hbound, hm.flat_size rid hrid⟩

/-- The bounds test of a region attempt passes for an in-bounds access. -/
theorem flat_bounds {o width size : Nat} (hb : o + width ≤ size) (hsz : size ≤ 2 ^ 32) :
    (BitVec.ofNat 64 width).toNat ≤ (BitVec.ofNat 64 size).toNat ∧
    (BitVec.ofNat 64 o).toNat ≤ (BitVec.ofNat 64 size - BitVec.ofNat 64 width).toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A region hit entered from the prologue's register file is the helper's exit. -/
theorem exit_of_region_hit {env : HostEnv} {s s' : State} {lo : Nat} {res : BitVec 64}
    (h : ∃ mem' cf' zf',
      Is s.cpu.pkru s.cpu.rflags.df s'
        ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base (lo + 16)),
          ((((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 8))).set r11 env.ctx).set rax
            res).set r11 (s.cpu.gpr.get r11)).set rsp (Addr.add env.stack.base (lo + 24)),
          mem', s.cpu.vec, cf', zf'⟩ ∧
      MemFrame (StackBelow env (lo + 16)) s.proc.mm.mem mem') :
    Exit env (lo + 16) s res s' := by
  obtain ⟨mem', cf', zf', his, hf⟩ := h
  refine ⟨_, _, _, _, his, rfl, rfl, ?_, hf⟩
  kit_keep

/-- Item 2. A store into a writable flat region (stack, input or heap) that the guest
    semantics places at offset `o` of the region returns the host pointer `flatPtr rid + o`. -/
theorem flat_hit (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (s : State) (off hi width : Nat) (vaddr : UInt64) (rid : MemRegionId) (o : Nat)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : FlatCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hrid : rid ≠ .rodata) (hw : (getRegion m rid).writable = true)
    (ho : (getRegion m rid).offsetOf vaddr (UInt64.ofNat width) = some o) :
    ExecReach prof s (Exit env hi s (L.flatPtr rid + BitVec.ofNat 64 o)) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 16 := ⟨hi - 16, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have hw1 := hE.wpos
  have hw2 := hE.wlt
  have C := hC.imp (codeK_of_insnAt (hi := lo + 16) henv (by omega))
  have F := regionFrame_of_entry hE
  obtain ⟨hwl, hwp, hv, hb, hsz⟩ := flat_facts hm hrid hw hw2 ho
  have hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 width := hE.rcx
  have hretK := stackBelow_above henv (Nat.le_refl (lo + 16))
    (show lo + 16 + 8 ≤ env.stack.len by omega)
  obtain ⟨hlen, hoff⟩ := flat_bounds hb hsz
  have hnowrap : (s.cpu.gpr.get rax).toNat + (width - 1) < 2 ^ 64 := by
    have : (s.cpu.gpr.get rax).toNat = vaddr.toNat := by rw [hrax]; rfl
    have hbase : (flatBase rid).toNat ≤ 4 * 2 ^ 32 := by cases rid <;> decide +kernel
    omega
  refine ExecReach.trans (ExecReach.of_steps (prologue hE hrip C.wrap hnowrap)) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  have finish : ∀ {s' : State} {x : BitVec 64}, x = BitVec.ofNat 64 o →
      (∃ mem' cf' zf',
        Is s.cpu.pkru s.cpu.rflags.df s'
          ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base (lo + 16)),
            ((((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 8))).set r11 env.ctx).set rax
              (x + L.flatPtr rid)).set r11 (s.cpu.gpr.get r11)).set rsp
                (Addr.add env.stack.base (lo + 24)),
            mem', s.cpu.vec, cf', zf'⟩ ∧
        MemFrame (StackBelow env (lo + 16)) s.proc.mm.mem mem') →
      Exit env (lo + 16) s (L.flatPtr rid + BitVec.ofNat 64 o) s' := by
    intro s' x hx h
    have := exit_of_region_hit h
    rwa [hx, BitVec.add_comm] at this
  cases rid with
  | rodata => exact absurd rfl hrid
  | stack =>
    obtain ⟨htag, hoff32⟩ := flat_split (t := 2) (o := o) (vaddr := vaddr) (by omega)
      (by have : (flatBase .stack).toNat = 2 * 2 ^ 32 := by decide +kernel
          omega)
    rw [← hrax] at htag hoff32
    rw [← hrcx] at hlen hoff
    rw [← hoff32] at hoff
    exact (ExecReach.of_steps (region_hit regionParams_stack F C.stack h1 hwl hwp htag hlen hoff
      (show lo + 24 ≤ env.stack.len by omega) hretK hE.ret)).mono fun s' h => finish hoff32 h
  | input =>
    obtain ⟨htag, hoff32⟩ := flat_split (t := 4) (o := o) (vaddr := vaddr) (by omega)
      (by have : (flatBase .input).toNat = 4 * 2 ^ 32 := by decide +kernel
          omega)
    rw [← hrax] at htag hoff32
    rw [← hrcx] at hlen hoff
    rw [← hoff32] at hoff
    have hm2 : (s.cpu.gpr.get rax >>> 32 == BitVec.ofNat 64 2) = false := by
      rw [htag]; exact ofNat_beq_false (by decide) (by decide) (by decide)
    refine ExecReach.trans (ExecReach.of_steps (region_tag_miss regionParams_stack F C.stack h1 hm2
      (C.input.push1.canon (by decide +kernel)))) ?_
    rintro s2 ⟨m2, c2, z2, h2⟩
    exact (ExecReach.of_steps (region_hit regionParams_input F C.input h2 hwl hwp htag hlen hoff
      (show lo + 24 ≤ env.stack.len by omega) hretK hE.ret)).mono fun s' h => finish hoff32 h
  | heap =>
    obtain ⟨htag, hoff32⟩ := flat_split (t := 3) (o := o) (vaddr := vaddr) (by omega)
      (by have : (flatBase .heap).toNat = 3 * 2 ^ 32 := by decide +kernel
          omega)
    rw [← hrax] at htag hoff32
    rw [← hrcx] at hlen hoff
    rw [← hoff32] at hoff
    have hm2 : (s.cpu.gpr.get rax >>> 32 == BitVec.ofNat 64 2) = false := by
      rw [htag]; exact ofNat_beq_false (by decide) (by decide) (by decide)
    have hm4 : (s.cpu.gpr.get rax >>> 32 == BitVec.ofNat 64 4) = false := by
      rw [htag]; exact ofNat_beq_false (by decide) (by decide) (by decide)
    refine ExecReach.trans (ExecReach.of_steps (region_tag_miss regionParams_stack F C.stack h1 hm2
      (C.input.push1.canon (by decide +kernel)))) ?_
    rintro s2 ⟨m2, c2, z2, h2⟩
    refine ExecReach.trans (ExecReach.of_steps (region_tag_miss regionParams_input F C.input h2 hm4
      (C.heap.push1.canon (by decide +kernel)))) ?_
    rintro s3 ⟨m3, c3, z3, h3⟩
    exact (ExecReach.of_steps (region_hit regionParams_heap F C.heap h3 hwl hwp htag hlen hoff
      (show lo + 24 ≤ env.stack.len by omega) hretK hE.ret)).mono fun s' h => finish hoff32 h

#trjitt_verify_axioms prologue
#trjitt_verify_axioms flat_hit

/-! ## 5. The extended-region table: code, surroundings and the two return tails -/

/-- The helper from the four extra pushes through the table search, the bounds and permission
    tests, the hit and fail returns, and the growth check. -/
structure ExtCode (P : Nat → List Byte → Prop) : Prop where
  push_r10 : P 221 (Trjitt.Emit.X64Encoder.push64 r10)
  push_r12 : P 223 (Trjitt.Emit.X64Encoder.push64 r12)
  push_r13 : P 225 (Trjitt.Emit.X64Encoder.push64 r13)
  push_r14 : P 227 (Trjitt.Emit.X64Encoder.push64 r14)
  ctx      : P 229 (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 64)
  count    : P 234 (Trjitt.Emit.X64Encoder.mov64rm r12 r11 0x110)
  test_cnt : P 241 (Trjitt.Emit.X64Encoder.test64rr r12 r12)
  je_cnt   : P 244 (jccRel32 .e 182)
  ptr      : P 250 (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x108)
  test_ptr : P 257 (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_ptr   : P 260 (jccRel32 .e 166)
  zero_lo  : P 266 (alu32rr .xor r13 r13)
  cmp_lh   : P 269 (alu64rr .cmp r13 r12)
  jae_done : P 272 (jccRel32 .ae 46)
  mov_mid  : P 278 (Trjitt.Emit.X64Encoder.mov64rr r14 r12)
  sub_mid  : P 281 (alu64rr .sub r14 r13)
  shr_mid  : P 284 (Trjitt.Emit.X64Encoder.shift64imm .shr r14 1)
  add_mid  : P 288 (alu64rr .add r14 r13)
  mov_ix   : P 291 (Trjitt.Emit.X64Encoder.mov64rr r10 r14)
  shl_ix   : P 294 (Trjitt.Emit.X64Encoder.shift64imm .shl r10 5)
  add_ix   : P 298 (alu64rr .add r10 r11)
  load_vm  : P 301 (Trjitt.Emit.X64Encoder.mov64rm r10 r10 0)
  cmp_vm   : P 304 (alu64rr .cmp rax r10)
  cmovb    : P 307 (cmovcc64rr .b r12 r14)
  lea_inc  : P 311 (lea64Disp r14 r14 1)
  cmovae   : P 315 (cmovcc64rr .ae r13 r14)
  jmp_loop : P 319 (jmpRel32 (-55))
  test_lo  : P 324 (Trjitt.Emit.X64Encoder.test64rr r13 r13)
  je_lo    : P 327 (jccRel32 .e 99)
  dec      : P 333 (alu64ri32 .sub r13 1)
  shl_e    : P 337 (Trjitt.Emit.X64Encoder.shift64imm .shl r13 5)
  add_e    : P 341 (alu64rr .add r11 r13)
  mov_off  : P 344 (Trjitt.Emit.X64Encoder.mov64rr r12 rax)
  load_vm2 : P 347 (Trjitt.Emit.X64Encoder.mov64rm r13 r11 0)
  sub_off  : P 350 (alu64rr .sub r12 r13)
  jb_below : P 353 (jccRel32 .b 73)
  load_len : P 359 (Trjitt.Emit.X64Encoder.mov64rm r13 r11 8)
  sub_len  : P 363 (alu64rr .sub r13 rcx)
  jb_len   : P 366 (jccRel32 .b 237)
  cmp_off  : P 372 (alu64rr .cmp r12 r13)
  ja_off   : P 375 (jccRel32 .a 228)
  load_fl  : P 381 (Trjitt.Emit.X64Encoder.mov32rm r13 r11 24)
  and3     : P 385 (alu32ri32 .and r13 3)
  cmp1     : P 389 (alu32ri32 .cmp r13 1)
  je_hit   : P 393 (jccRel32 .e 15)
  cmp2     : P 399 (alu32ri32 .cmp r13 2)
  je_cow   : P 403 (jccRel32 .e 36)
  jmp_fail : P 409 (jmpRel32 18)
  load_hp  : P 414 (Trjitt.Emit.X64Encoder.mov64rm rax r11 16)
  add_hp   : P 418 (alu64rr .add rax r12)
  hpop14   : P 421 (Trjitt.Emit.X64Encoder.pop64 r14)
  hpop13   : P 423 (Trjitt.Emit.X64Encoder.pop64 r13)
  hpop12   : P 425 (Trjitt.Emit.X64Encoder.pop64 r12)
  hpop10   : P 427 (Trjitt.Emit.X64Encoder.pop64 r10)
  hpop11   : P 429 (Trjitt.Emit.X64Encoder.pop64 r11)
  hret     : P 431 Trjitt.Emit.X64Encoder.ret
  fpop14   : P 432 (Trjitt.Emit.X64Encoder.pop64 r14)
  fpop13   : P 434 (Trjitt.Emit.X64Encoder.pop64 r13)
  fpop12   : P 436 (Trjitt.Emit.X64Encoder.pop64 r12)
  fpop10   : P 438 (Trjitt.Emit.X64Encoder.pop64 r10)
  fpop11   : P 440 (Trjitt.Emit.X64Encoder.pop64 r11)
  fxor     : P 442 (alu32rr .xor rax rax)
  fret     : P 444 Trjitt.Emit.X64Encoder.ret
  g_load   : P 609 (Trjitt.Emit.X64Encoder.mov32rm r13 r11 24)
  g_and    : P 613 (alu32ri32 .and r13 6)
  g_jne    : P 617 (jccRel32 .ne (-178))
  g_jmp    : P 623 (jmpRel32 (-196))

theorem ExtCode.imp {P Q : Nat → List Byte → Prop} (h : ∀ k bs, P k bs → Q k bs)
    (c : ExtCode P) : ExtCode Q := by
  cases c; constructor <;> (apply h; assumption)

/-- What the table search needs of its surroundings. `rsp = stack.base + lo` after the helper's
    five pushes, the word at `stack.base + (lo + 64)` is the context pointer, the return address
    is at `stack.base + (lo + 40)`, the context holds the table pointer `tab` and the entry count
    `n`, and the `n` entries `ext i` sit in a readable table that is not written. -/
structure ExtFrame (feat : Features) (X : Act) (ctx : Addr) (lo n : Nat) (tab : Addr)
    (ext : Nat → ExtEntry) : Prop where
  act      : ActOk feat X
  ctxR     : X86SpanPerm feat X.s0 ⟨ctx, 0x118⟩ .read
  ctxK     : ∀ off k, off + k ≤ 0x118 → ∀ i, i < k → ¬ X.W (Addr.add (Addr.add ctx off) i)
  slot     : rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 64)) = ctx
  slotK    : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (lo + 64)) i)
  slotIn   : lo + 72 ≤ X.stack.len
  pushW    : ∀ o, lo ≤ o → o + 8 ≤ lo + 32 →
               ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i)
  retK     : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (lo + 40)) i)
  retCanon : Addr.canonical feat.la57
               (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40))) = true
  count    : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x110) = BitVec.ofNat 64 n
  ptr      : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x108) = tab
  tabCanon : (⟨tab, 32 * n⟩ : HostSpan).canonicalLa48
  tabR     : X86SpanPerm feat X.s0 ⟨tab, 32 * n⟩ .read
  tabK     : ∀ off k, off + k ≤ 32 * n → ∀ i, i < k → ¬ X.W (Addr.add (Addr.add tab off) i)
  entries  : ∀ i, i < n → (ext i).At X.s0.proc.mm.mem (Addr.add tab (32 * i))
  tab_ne   : n ≠ 0 → tab ≠ 0

section ExtTails

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- The fail return: restore the five saved registers and return `0`. -/
theorem ext_fail_tail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {v14 v13 v12 v10 v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e 432, g, mem, vec, cf, zf⟩ lo [v14, v13, v12, v10, v11]) :
    ExecSteps prof 7 s (fun s' => ∃ cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40)),
          ((((((g.set r14 v14).set r13 v13).set r12 v12).set r10 v10).set r11 v11).set rax 0).set
            rsp (Addr.add X.stack.base (lo + 48)),
          mem, vec, cf', zf'⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem) := by
  have hX := F.act
  have hin := F.slotIn
  kstep (Run.pop hX h r14 434 C.fpop14) => s1 h1
  kstep (Run.pop hX h1 r13 436 C.fpop13) => s2 h2
  kstep (Run.pop hX h2 r12 438 C.fpop12) => s3 h3
  kstep (Run.pop hX h3 r10 440 C.fpop10) => s4 h4
  kstep (Run.pop hX h4 r11 442 C.fpop11) => s5 h5
  kreg h5 (K.xor32rr h5.is rax rax 444 (h5.code C.fxor)) => s6 h6
  rw [xor_self_zext] at h6
  refine (Run.ret hX h6 C.fret (by omega) F.retK F.retCanon).mono ?_
  rintro s7 ⟨h7, hf⟩
  kit_norm at h7
  exact ⟨_, _, by kit_norm_goal; exact h7, hf⟩

/-- The hit return: load the entry's host pointer, add the offset in `r12`, restore the five
    saved registers and return. -/
theorem ext_hit_tail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {v14 v13 v12 v10 v11 : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e 414, g, mem, vec, cf, zf⟩ lo [v14, v13, v12, v10, v11])
    (hr11 : g.get r11 = Addr.add tab (32 * i)) :
    ExecSteps prof 8 s (fun s' => ∃ cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40)),
          ((((((g.set rax ((ext i).hostPtr + g.get r12)).set r14 v14).set r13 v13).set r12 v12).set
            r10 v10).set r11 v11).set rsp (Addr.add X.stack.base (lo + 48)),
          mem, vec, cf', zf'⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem) := by
  have hX := F.act
  have hin := F.slotIn
  kstep (Run.load64 h rax r11 16 418 ⟨tab, 32 * n⟩ (32 * i + 16) (ext i).hostPtr C.load_hp F.tabR
    (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) hr11 sext_i32_16)
    ((h.kept64 (F.tabK (32 * i + 16) 8 (by omega))).trans
      (by have := (F.entries i hi).2.2.1; rwa [addr_add_add] at this))) => s1 h1
  kreg h1 (K.add64rr h1.is rax r12 421 (h1.code C.add_hp)) => s2 h2
  kstep (Run.pop hX h2 r14 423 C.hpop14) => s3 h3
  kstep (Run.pop hX h3 r13 425 C.hpop13) => s4 h4
  kstep (Run.pop hX h4 r12 427 C.hpop12) => s5 h5
  kstep (Run.pop hX h5 r10 429 C.hpop10) => s6 h6
  kstep (Run.pop hX h6 r11 431 C.hpop11) => s7 h7
  refine (Run.ret hX h7 C.hret (by omega) F.retK F.retCanon).mono ?_
  rintro s8 ⟨h8, hf⟩
  kit_norm at h8
  exact ⟨_, _, by kit_norm_goal; exact h8, hf⟩

end ExtTails

#trjitt_verify_axioms ext_fail_tail
#trjitt_verify_axioms ext_hit_tail

/-! ## 6. The table search -/

/-- The register file during the table search: the incoming registers with `rsp` and the five
    registers the search uses. -/
def searchRegs (g : Gprs) (sp r10v r11v r12v r13v r14v : BitVec 64) : Gprs :=
  { g with rsp := sp, r10 := r10v, r11 := r11v, r12 := r12v, r13 := r13v, r14 := r14v }

/-- The helper has returned `res` from its extended-region part: every register is the one it
    had before the four extra pushes, except `rax = res`, the restored `r11` and the popped
    `rsp`. -/
def ExtExit (X : Act) (lo : Nat) (g : Gprs) (vec : VecRegs) (v11 res : BitVec 64) (s' : State) :
    Prop :=
  ∃ mem' cf' zf',
    Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40)),
        ((g.set r11 v11).set rax res).set rsp (Addr.add X.stack.base (lo + 48)),
        mem', vec, cf', zf'⟩ ∧
    MemFrame X.W X.s0.proc.mm.mem mem'

theorem ofNat_and_self_ne {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& BitVec.ofNat 64 x == 0) = false := by
  rw [BitVec.and_self]
  apply beq_eq_false_iff_ne.mpr
  intro h
  have hn : (BitVec.ofNat 64 x).toNat ≠ 0 := by rw [BitVec.toNat_ofNat]; omega
  rw [h] at hn
  exact hn rfl

theorem and_self_ne {x : BitVec 64} (h0 : x ≠ 0) : (x &&& x == 0) = false := by
  rw [BitVec.and_self]
  exact beq_eq_false_iff_ne.mpr h0

theorem ea_tab (tab : Addr) (x : Nat) :
    BitVec.ofNat 64 x + tab + (0 : Int32).toBitVec.signExtend 64 = Addr.add tab x := by
  rw [sext_i32_0]
  simp [Addr.add, BitVec.add_comm]

theorem table_bound {tab : Addr} {n : Nat} (h : (⟨tab, 32 * n⟩ : HostSpan).canonicalLa48) :
    32 * n < 2 ^ 47 := by
  unfold HostSpan.canonicalLa48 la48UserLimit at h
  dsimp only at h
  omega

section ExtSearch

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- The fail return from any point of the search. -/
theorem ext_fail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {sp r10v r11v r12v r13v r14v v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e 432, searchRegs g sp r10v r11v r12v r13v r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  refine (ExecReach.of_steps (ext_fail_tail F C h)).mono ?_
  rintro s' ⟨cf', zf', his, hf⟩
  dsimp only [searchRegs] at his
  kit_norm at his
  exact ⟨_, _, _, by kit_norm_goal; exact his, hf⟩

/-- Entering the table search: the four pushes and the loads of the entry count and the table
    pointer. With no entries the helper fails; otherwise control is at the head of the binary
    search with `lo = 0` and `hi = n`. -/
theorem ext_enter (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs)) {v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e 221, g, mem, vec, cf, zf⟩ (lo + 32) [v11]) :
    ExecReach prof s (fun s' =>
      (n = 0 ∧ ExtExit X lo g vec v11 0 s') ∨
      (n ≠ 0 ∧ ∃ r14v mem' cf' zf',
        Run X s' ⟨Addr.add e 269,
          searchRegs g (Addr.add X.stack.base lo) (g.get r10) tab (BitVec.ofNat 64 n)
            (BitVec.ofNat 64 0) r14v,
          mem', vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hn := table_bound F.tabCanon
  have hpre : ExecSteps prof 7 s (fun s' => Run X s' ⟨Addr.add e 244,
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) ctx (BitVec.ofNat 64 n) (g.get r13)
        (g.get r14),
      wr64 (wr64 (wr64 (wr64 mem (Addr.add X.stack.base (lo + 24)) (g.get r10))
        (Addr.add X.stack.base (lo + 16)) (g.get r12))
        (Addr.add X.stack.base (lo + 8)) (g.get r13))
        (Addr.add X.stack.base lo) (g.get r14),
      vec, false, BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    kstep (Run.push hX h r10 223 C.push_r10 (F.pushW (lo + 24) (by omega) (by omega))) => s1 h1
    kstep (Run.push hX h1 r12 225 C.push_r12 (F.pushW (lo + 16) (by omega) (by omega))) => s2 h2
    kstep (Run.push hX h2 r13 227 C.push_r13 (F.pushW (lo + 8) (by omega) (by omega))) => s3 h3
    kstep (Run.push hX h3 r14 229 C.push_r14 (F.pushW lo (by omega) (by omega))) => s4 h4
    kstep (Run.load64 h4 r11 rsp 64 234 X.stack (lo + 64) ctx C.ctx hX.read (by omega)
      (ea_off rfl sext_i32_64) ((h4.kept64 F.slotK).trans F.slot)) => s5 h5
    kstep (Run.load64 h5 r12 r11 0x110 241 ⟨ctx, 0x118⟩ 0x110 (BitVec.ofNat 64 n) C.count F.ctxR
      (show 0x110 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0x110)
      ((h5.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count)) => s6 h6
    have h7 := K.test64rr h6.is r12 r12 244 (h6.code C.test_cnt)
    refine (Run.reg h6 h7 rfl).mono ?_
    intro s7 h7
    dsimp only [searchRegs]
    kit_norm_goal
    exact h7
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  · intro s7 h7
    dsimp only [searchRegs] at h7
    kit_norm at h7
    by_cases hn0 : n = 0
    · -- no entries: fail
      have hz : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = true := by subst hn0; rfl
      have hj := K.jcc32_taken h7.is .e 182 250 432 (h7.code C.je_cnt) rfl (cc_e_t hz)
        (tgt_fwd _ _ 182 _ (by decide +kernel)) (C.fpop14.canon (by decide +kernel))
      refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 hj rfl)) ?_
      intro s8 h8
      exact (ext_fail F C (sp := Addr.add X.stack.base lo) h8).mono fun s' hs => Or.inl ⟨hn0, hs⟩
    · have hz := ofNat_and_self_ne hn0 (by omega)
      have htz := and_self_ne (F.tab_ne hn0)
      refine ExecReach.of_steps (n := 5) ?_
      kreg h7 (K.jcc32_fall h7.is .e 182 250 (h7.code C.je_cnt) rfl (cc_e_f hz)) => s8 h8
      kstep (Run.load64 h8 r11 r11 0x108 257 ⟨ctx, 0x118⟩ 0x108 tab C.ptr F.ctxR
        (show 0x108 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0x108) ((h8.kept64 (F.ctxK 0x108 8 (by decide))).trans F.ptr)) => s9 h9
      kreg h9 (K.test64rr h9.is r11 r11 260 (h9.code C.test_ptr)) => s10 h10
      kreg h10 (K.jcc32_fall h10.is .e 166 266 (h10.code C.je_ptr) rfl (cc_e_f htz)) => s11 h11
      have h12 := K.xor32rr h11.is r13 r13 269 (h11.code C.zero_lo)
      refine (Run.reg h11 h12 (by kit_rsp)).mono ?_
      intro s12 h12
      kit_norm at h12
      rw [xor_self_zext] at h12
      exact Or.inr ⟨hn0, _, _, _, _, by dsimp only [searchRegs]; kit_norm_goal; exact h12⟩

/-- One iteration of the binary search with `lo = a < hi = b`: the midpoint entry's `vm_addr` is
    compared with the address and one of the two bounds moves. -/
theorem ext_loop_body (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {a b : Nat} (hab : a < b) (hbn : b ≤ n)
    {s0 : State} {r10v r14v : BitVec 64} {m0 : ZellicX86.Memory} {c0 z0 : Bool}
    (h : Run X s0 ⟨Addr.add e 269,
      searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) r14v,
      m0, vec, c0, z0⟩ lo vs) :
    ExecSteps prof 15 s0 (fun s' => ∃ r10v' r14v' cf' zf',
      ((g.get rax).toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat →
        Run X s' ⟨Addr.add e 269,
          searchRegs g (Addr.add X.stack.base lo) r10v' tab (BitVec.ofNat 64 ((b - a) / 2 + a))
            (BitVec.ofNat 64 a) r14v',
          m0, vec, cf', zf'⟩ lo vs) ∧
      (¬ (g.get rax).toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat →
        Run X s' ⟨Addr.add e 269,
          searchRegs g (Addr.add X.stack.base lo) r10v' tab (BitVec.ofNat 64 b)
            (BitVec.ofNat 64 ((b - a) / 2 + a + 1)) r14v',
          m0, vec, cf', zf'⟩ lo vs)) := by
  have hn := table_bound F.tabCanon
  have hmid : (b - a) / 2 + a < n := by omega
  dsimp only [searchRegs] at h
  have hcf : decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = true := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  kreg h (K.cmp64rr h.is r13 r12 272 (h.code C.cmp_lh)) => s1 h1
  kreg h1 (K.jcc32_fall h1.is .ae 46 278 (h1.code C.jae_done) rfl (cc_ae_f hcf)) => s2 h2
  kreg h2 (K.mov64rr h2.is r14 r12 281 (h2.code C.mov_mid)) => s3 h3
  kreg h3 (K.sub64rr h3.is r14 r13 284 (h3.code C.sub_mid)) => s4 h4
  kregx h4 (K.shift64imm h4.is .shr r14 1 288 (h4.code C.shr_mid)) => s5 h5
  kreg h5 (K.add64rr h5.is r14 r13 291 (h5.code C.add_mid)) => s6 h6
  rw [evalShr1, ofNat_sub_ofNat (Nat.le_of_lt hab) (by omega), ofNat_shr1 (by omega),
    ← BitVec.ofNat_add] at h6
  kreg h6 (K.mov64rr h6.is r10 r14 294 (h6.code C.mov_ix)) => s7 h7
  kregx h7 (K.shift64imm h7.is .shl r10 5 298 (h7.code C.shl_ix)) => s8 h8
  kreg h8 (K.add64rr h8.is r10 r11 301 (h8.code C.add_ix)) => s9 h9
  rw [evalShl5, ofNat_shl5] at h9
  kstep (Run.load64 h9 r10 r10 0 304 ⟨tab, 32 * n⟩ (32 * ((b - a) / 2 + a))
    (ext ((b - a) / 2 + a)).vmAddr C.load_vm F.tabR
    (show 32 * ((b - a) / 2 + a) + 8 ≤ 32 * n by omega) (ea_tab tab _)
    ((h9.kept64 (F.tabK (32 * ((b - a) / 2 + a)) 8 (by omega))).trans
      (F.entries _ hmid).1)) => s10 h10
  kreg h10 (K.cmp64rr h10.is rax r10 307 (h10.code C.cmp_vm)) => s11 h11
  have hloop : Addr.canonical prof.feat.la57 (Addr.add e 269) = true :=
    C.cmp_lh.canon (by decide +kernel)
  by_cases hlt : (g.get rax).toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat
  · have hc : decide (g.rax.toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat) = true :=
      decide_eq_true hlt
    kreg h11 (K.cmov64_t h11.is .b r12 r14 311 (h11.code C.cmovb) rfl (cc_b_t hc)) => s12 h12
    kreg h12 (K.lea64 h12.is r14 r14 1 315 (h12.code C.lea_inc)) => s13 h13
    kreg h13 (K.cmov64_f h13.is .ae r13 r14 319 (h13.code C.cmovae) rfl (cc_ae_f hc)) => s14 h14
    have h15 := K.jmp32 h14.is (-55) 324 269 (h14.code C.jmp_loop)
      (tgt_abs _ 324 269 _ (by decide +kernel)) hloop
    refine (Run.reg h14 h15 rfl).mono ?_
    intro s15 h15
    exact ⟨_, _, _, _, fun _ => by dsimp only [searchRegs]; exact h15, fun hn' => absurd hlt hn'⟩
  · have hc : decide (g.rax.toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat) = false :=
      decide_eq_false hlt
    kreg h11 (K.cmov64_f h11.is .b r12 r14 311 (h11.code C.cmovb) rfl (cc_b_f hc)) => s12 h12
    kreg h12 (K.lea64 h12.is r14 r14 1 315 (h12.code C.lea_inc)) => s13 h13
    rw [sext_i32_1, ← BitVec.ofNat_add] at h13
    kreg h13 (K.cmov64_t h13.is .ae r13 r14 319 (h13.code C.cmovae) rfl (cc_ae_t hc)) => s14 h14
    have h15 := K.jmp32 h14.is (-55) 324 269 (h14.code C.jmp_loop)
      (tgt_abs _ 324 269 _ (by decide +kernel)) hloop
    refine (Run.reg h14 h15 rfl).mono ?_
    intro s15 h15
    exact ⟨_, _, _, _, fun hl => absurd hl hlt, fun _ => by dsimp only [searchRegs]; exact h15⟩

/-- Item 3. The binary search over a table whose `vm_addr`s are ascending: from bounds `a ≤ b`
    that bracket the answer it reaches the test after the loop with `r13 = c`, the number of
    entries whose `vm_addr` is at most the address. -/
theorem ext_loop (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    {vs : List (BitVec 64)} :
    ∀ (f a b : Nat), b - a ≤ f → a ≤ b → b ≤ n →
      (∀ j, j < a → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) →
      (∀ j, b ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) →
      ∀ (s0 : State) (r10v r14v : BitVec 64) (m0 : ZellicX86.Memory) (c0 z0 : Bool),
        Run X s0 ⟨Addr.add e 269,
          searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)
            r14v,
          m0, vec, c0, z0⟩ lo vs →
        ExecReach prof s0 (fun s' => ∃ c r10v' r12v' r14v' cf' zf',
          c ≤ n ∧ (∀ j, j < c → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) ∧
          (∀ j, c ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) ∧
          Run X s' ⟨Addr.add e 324,
            searchRegs g (Addr.add X.stack.base lo) r10v' tab r12v' (BitVec.ofNat 64 c) r14v',
            m0, vec, cf', zf'⟩ lo vs) := by
  have hdone : Addr.canonical prof.feat.la57 (Addr.add e 324) = true :=
    C.test_lo.canon (by decide +kernel)
  have exit : ∀ (a : Nat), a ≤ n →
      (∀ j, j < a → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) →
      (∀ j, a ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) →
      ∀ (s0 : State) (r10v r14v : BitVec 64) (m0 : ZellicX86.Memory) (c0 z0 : Bool),
        Run X s0 ⟨Addr.add e 269,
          searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 a) (BitVec.ofNat 64 a)
            r14v,
          m0, vec, c0, z0⟩ lo vs →
        ExecReach prof s0 (fun s' => ∃ c r10v' r12v' r14v' cf' zf',
          c ≤ n ∧ (∀ j, j < c → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) ∧
          (∀ j, c ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) ∧
          Run X s' ⟨Addr.add e 324,
            searchRegs g (Addr.add X.stack.base lo) r10v' tab r12v' (BitVec.ofNat 64 c) r14v',
            m0, vec, cf', zf'⟩ lo vs) := by
    intro a han hlo hhi s0 r10v r14v m0 c0 z0 h
    dsimp only [searchRegs] at h
    have hcf : decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 a).toNat) = false :=
      decide_eq_false (Nat.lt_irrefl _)
    refine ExecReach.of_steps (n := 2) ?_
    kreg h (K.cmp64rr h.is r13 r12 272 (h.code C.cmp_lh)) => s1 h1
    have h2 := K.jcc32_taken h1.is .ae 46 278 324 (h1.code C.jae_done) rfl (cc_ae_t hcf)
      (tgt_fwd _ _ 46 _ (by decide +kernel)) hdone
    refine (Run.reg h1 h2 rfl).mono ?_
    intro s2 h2
    exact ⟨a, _, _, _, _, _, han, hlo, hhi, by dsimp only [searchRegs]; exact h2⟩
  intro f
  induction f with
  | zero =>
    intro a b hf hab hbn hlo hhi s0 r10v r14v m0 c0 z0 h
    have hEq : a = b := by omega
    subst hEq
    exact exit a hbn hlo hhi s0 r10v r14v m0 c0 z0 h
  | succ f ih =>
    intro a b hf hab hbn hlo hhi s0 r10v r14v m0 c0 z0 h
    by_cases hEq : a = b
    · subst hEq
      exact exit a hbn hlo hhi s0 r10v r14v m0 c0 z0 h
    · have hlt : a < b := by omega
      refine ExecReach.trans (ExecReach.of_steps (ext_loop_body F C hlt hbn h)) ?_
      rintro s1 ⟨r10v', r14v', cf', zf', hL, hR⟩
      by_cases hcmp : (g.get rax).toNat < (ext ((b - a) / 2 + a)).vmAddr.toNat
      · refine ih a ((b - a) / 2 + a) (by omega) (by omega) (by omega) hlo ?_ s1 _ _ m0 _ _
          (hL hcmp)
        intro j hj hjn
        exact Nat.lt_of_lt_of_le hcmp (hmono _ j hj hjn)
      · refine ih ((b - a) / 2 + a + 1) b (by omega) (by omega) hbn ?_ hhi s1 _ _ m0 _ _
          (hR hcmp)
        intro j hj
        exact Nat.le_trans (hmono j _ (by omega) (by omega)) (Nat.le_of_not_lt hcmp)

theorem ea_tab' (tab : Addr) (x : Nat) :
    tab + BitVec.ofNat 64 x + (0 : Int32).toBitVec.signExtend 64 = Addr.add tab x := by
  rw [sext_i32_0]
  simp [Addr.add]

theorem zext_trunc32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- After the search with no entry at or below the address (`c = 0`) the helper fails. -/
theorem ext_locate_none (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {r10v r12v r14v v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e 324,
      searchRegs g (Addr.add X.stack.base lo) r10v tab r12v (BitVec.ofNat 64 0) r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  dsimp only [searchRegs] at h
  refine ExecReach.trans (ExecReach.of_steps (n := 2) (P := fun s' => ∃ cf' zf',
    Run X s' ⟨Addr.add e 432,
      searchRegs g (Addr.add X.stack.base lo) r10v tab r12v (BitVec.ofNat 64 0) r14v,
      mem, vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) ?_) ?_
  · kreg h (K.test64rr h.is r13 r13 327 (h.code C.test_lo)) => s1 h1
    have h2 := K.jcc32_taken h1.is .e 99 333 432 (h1.code C.je_lo) rfl
      (cc_e_t (show (BitVec.ofNat 64 0 &&& BitVec.ofNat 64 0 == 0) = true from rfl))
      (tgt_fwd _ _ 99 _ (by decide +kernel)) (C.fpop14.canon (by decide +kernel))
    refine (Run.reg h1 h2 rfl).mono ?_
    intro s2 h2
    exact ⟨_, _, by dsimp only [searchRegs]; exact h2⟩
  · rintro s2 ⟨cf', zf', h2⟩
    exact ext_fail F C h2

/-- After the search with `c ≥ 1` entries at or below the address: `r11` points at entry
    `c - 1`, `r12` is the offset of the address in it and `r13` its `vm_addr`. -/
theorem ext_locate (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (hle : (ext i).vmAddr.toNat ≤ (g.get rax).toNat)
    (h : Run X s ⟨Addr.add e 324,
      searchRegs g (Addr.add X.stack.base lo) r10v tab r12v (BitVec.ofNat 64 (i + 1)) r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecSteps prof 9 s (fun s' => ∃ cf' zf',
      Run X s' ⟨Addr.add e 359,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
          (g.get rax - (ext i).vmAddr) (ext i).vmAddr r14v,
        mem, vec, cf', zf'⟩ lo vs) := by
  have hn := table_bound F.tabCanon
  dsimp only [searchRegs] at h
  kit_norm at hle
  have hz := ofNat_and_self_ne (x := i + 1) (by omega) (by omega)
  kreg h (K.test64rr h.is r13 r13 327 (h.code C.test_lo)) => s1 h1
  kreg h1 (K.jcc32_fall h1.is .e 99 333 (h1.code C.je_lo) rfl (cc_e_f hz)) => s2 h2
  kreg h2 (K.sub64ri h2.is r13 1 337 (h2.code C.dec)) => s3 h3
  rw [sext_i32_1, ofNat_sub_ofNat (by omega) (by omega), show i + 1 - 1 = i by omega] at h3
  kregx h3 (K.shift64imm h3.is .shl r13 5 341 (h3.code C.shl_e)) => s4 h4
  rw [evalShl5, ofNat_shl5] at h4
  kreg h4 (K.add64rr h4.is r11 r13 344 (h4.code C.add_e)) => s5 h5
  kreg h5 (K.mov64rr h5.is r12 rax 347 (h5.code C.mov_off)) => s6 h6
  kstep (Run.load64 h6 r13 r11 0 350 ⟨tab, 32 * n⟩ (32 * i) (ext i).vmAddr C.load_vm2 F.tabR
    (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _)
    ((h6.kept64 (F.tabK (32 * i) 8 (by omega))).trans (F.entries i hi).1)) => s7 h7
  kreg h7 (K.sub64rr h7.is r12 r13 353 (h7.code C.sub_off)) => s8 h8
  have hcf : decide (g.rax.toNat < (ext i).vmAddr.toNat) = false := decide_eq_false (by omega)
  have h9 := K.jcc32_fall h8.is .b 73 359 (h8.code C.jb_below) rfl (cc_b_f hcf)
  refine (Run.reg h8 h9 rfl).mono ?_
  intro s9 h9
  exact ⟨_, _, by dsimp only [searchRegs]; kit_norm_goal; exact h9⟩

/-- The bounds test on the located entry: inside the entry's `len` control goes on to the
    permission test, otherwise to the growth check. -/
theorem ext_bounds (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e 359,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecReach prof s (fun s' => ∃ cf' zf',
      (((g.get rcx).toNat ≤ (ext i).len.toNat ∧
          r12v.toNat ≤ ((ext i).len - g.get rcx).toNat) →
        Run X s' ⟨Addr.add e 381,
          searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
            ((ext i).len - g.get rcx) r14v,
          mem, vec, cf', zf'⟩ lo vs) ∧
      (¬ ((g.get rcx).toNat ≤ (ext i).len.toNat ∧
          r12v.toNat ≤ ((ext i).len - g.get rcx).toNat) →
        Run X s' ⟨Addr.add e 609,
          searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
            ((ext i).len - g.get rcx) r14v,
          mem, vec, cf', zf'⟩ lo vs)) := by
  have hn := table_bound F.tabCanon
  dsimp only [searchRegs] at h
  have hgrow : Addr.canonical prof.feat.la57 (Addr.add e 609) = true :=
    C.g_load.canon (by decide +kernel)
  have hpre : ExecSteps prof 2 s (fun s' =>
      Run X s' ⟨Addr.add e 366,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          ((ext i).len - g.get rcx) r14v,
        mem, vec, decide ((ext i).len.toNat < (g.get rcx).toNat), (ext i).len == g.get rcx⟩
        lo vs) := by
    kstep (Run.load64 h r13 r11 8 363 ⟨tab, 32 * n⟩ (32 * i + 8) (ext i).len C.load_len F.tabR
      (show 32 * i + 8 + 8 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8)
      ((h.kept64 (F.tabK (32 * i + 8) 8 (by omega))).trans
        (by have := (F.entries i hi).2.1; rwa [addr_add_add] at this))) => s1 h1
    have h2 := K.sub64rr h1.is r13 rcx 366 (h1.code C.sub_len)
    refine (Run.reg h1 h2 (by kit_rsp)).mono ?_
    intro s2 h2
    dsimp only [searchRegs]
    kit_norm_goal
    exact h2
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s2 h2
  dsimp only [searchRegs] at h2
  kit_norm at h2
  by_cases hb : (ext i).len.toNat < g.rcx.toNat
  · have hj := K.jcc32_taken h2.is .b 237 372 609 (h2.code C.jb_len) rfl
      (cc_b_t (decide_eq_true hb)) (tgt_fwd _ _ 237 _ (by decide +kernel)) hgrow
    refine (ExecReach.of_steps (Run.reg h2 hj rfl)).mono ?_
    intro s3 h3
    refine ⟨_, _, fun hin => absurd hin.1 (Nat.not_le_of_lt hb),
      fun _ => by dsimp only [searchRegs]; kit_norm_goal; exact h3⟩
  · have hj := K.jcc32_fall h2.is .b 237 372 (h2.code C.jb_len) rfl
      (cc_b_f (decide_eq_false hb))
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h2 hj rfl)) ?_
    intro s3 h3
    have hc := K.cmp64rr h3.is r12 r13 375 (h3.code C.cmp_off)
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 hc rfl)) ?_
    intro s4 h4
    kit_norm at h4
    by_cases ha : ((ext i).len - g.rcx).toNat < r12v.toNat
    · have hcf : decide (r12v.toNat < ((ext i).len - g.rcx).toNat) = false :=
        decide_eq_false (by omega)
      have hzf : (r12v == (ext i).len - g.rcx) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq
        rw [heq] at ha
        exact Nat.lt_irrefl _ ha
      have hj2 := K.jcc32_taken h4.is .a 228 381 609 (h4.code C.ja_off) rfl (cc_a_t hcf hzf)
        (tgt_fwd _ _ 228 _ (by decide +kernel)) hgrow
      refine (ExecReach.of_steps (Run.reg h4 hj2 rfl)).mono ?_
      intro s5 h5
      refine ⟨_, _, fun hin => absurd hin.2 (Nat.not_le_of_lt ha),
        fun _ => by dsimp only [searchRegs]; kit_norm_goal; exact h5⟩
    · have hbe : decide (r12v.toNat < ((ext i).len - g.rcx).toNat) = true ∨
          (r12v == (ext i).len - g.rcx) = true := by
        by_cases hlt : r12v.toNat < ((ext i).len - g.rcx).toNat
        · exact Or.inl (decide_eq_true hlt)
        · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
      have hj2 := K.jcc32_fall h4.is .a 228 381 (h4.code C.ja_off) rfl (cc_a_f hbe)
      refine (ExecReach.of_steps (Run.reg h4 hj2 rfl)).mono ?_
      intro s5 h5
      refine ⟨_, _, fun _ => by dsimp only [searchRegs]; kit_norm_goal; exact h5,
        fun hout => absurd ⟨Nat.le_of_not_lt hb, Nat.le_of_not_lt ha⟩ hout⟩

theorem i32_bv_1 : (1 : Int32).toBitVec = 1 := by decide +kernel
theorem i32_bv_2 : (2 : Int32).toBitVec = 2 := by decide +kernel
theorem i32_bv_3 : (3 : Int32).toBitVec = 3 := by decide +kernel
theorem i32_bv_6 : (6 : Int32).toBitVec = 6 := by decide +kernel

/-- The permission test's first three instructions: `r13 = flags & 3` and `ZF` says whether it
    is `1`. -/
theorem ext_perm_prefix (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e 381,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecSteps prof 3 s (fun s' => ∃ cf',
      Run X s' ⟨Addr.add e 393,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          (((ext i).flags &&& 3).setWidth 64) r14v,
        mem, vec, cf', (ext i).flags &&& 3 == 1⟩ lo vs) := by
  have hn := table_bound F.tabCanon
  dsimp only [searchRegs] at h
  kstep (Run.load32 h r13 r11 24 385 ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags C.load_fl F.tabR
    (show 32 * i + 24 + 4 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24)
    ((h.kept32 (F.tabK (32 * i + 24) 4 (by omega))).trans
      (by have := (F.entries i hi).2.2.2; rwa [addr_add_add] at this))) => s1 h1
  kreg h1 (K.and32ri h1.is r13 3 389 (h1.code C.and3)) => s2 h2
  simp only [zext_trunc32, i32_bv_3] at h2
  have h3 := K.cmp32ri h2.is r13 1 393 (h2.code C.cmp1)
  refine (Run.reg h2 h3 rfl).mono ?_
  intro s3 h3
  kit_norm at h3
  simp only [zext_trunc32, i32_bv_1] at h3
  exact ⟨_, by dsimp only [searchRegs]; exact h3⟩

/-- Item 4, table part. A located entry with `flags & 3 = 1` (writable, not copy-on-write):
    the helper returns `host_ptr + off`. -/
theorem ext_perm_hit (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (hfl : (ext i).flags &&& 3 = 1)
    (h : Run X s ⟨Addr.add e 381,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 ((ext i).hostPtr + r12v)) := by
  refine ExecReach.trans (ExecReach.of_steps (ext_perm_prefix F C hi h)) ?_
  rintro s3 ⟨cf3, h3⟩
  dsimp only [searchRegs] at h3
  have hz : ((ext i).flags &&& 3 == 1) = true := by rw [hfl]; rfl
  have h4 := K.jcc32_taken h3.is .e 15 399 414 (h3.code C.je_hit) rfl (cc_e_t hz)
    (tgt_fwd _ _ 15 _ (by decide +kernel)) (C.load_hp.canon (by decide +kernel))
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 h4 rfl)) ?_
  intro s4 h4
  refine (ExecReach.of_steps (ext_hit_tail F C hi h4 rfl)).mono ?_
  rintro s' ⟨cf', zf', his, hf⟩
  kit_norm at his
  exact ⟨_, _, _, by kit_norm_goal; exact his, hf⟩

/-- A located entry in bounds with `flags & 3 = 2` (copy-on-write): control reaches the host
    callback sequence. -/
theorem ext_perm_cow (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (hfl : (ext i).flags &&& 3 = 2)
    (hcow : Addr.canonical prof.feat.la57 (Addr.add e 445) = true)
    (h : Run X s ⟨Addr.add e 381,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecReach prof s (fun s' => ∃ r13v' cf' zf',
      Run X s' ⟨Addr.add e 445,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v' r14v,
        mem, vec, cf', zf'⟩ lo vs) := by
  refine ExecReach.trans (ExecReach.of_steps (ext_perm_prefix F C hi h)) ?_
  rintro s3 ⟨cf3, h3⟩
  dsimp only [searchRegs] at h3
  have hz : ((ext i).flags &&& 3 == 1) = false := by rw [hfl]; decide
  refine ExecReach.of_steps (n := 3) ?_
  kreg h3 (K.jcc32_fall h3.is .e 15 399 (h3.code C.je_hit) rfl (cc_e_f hz)) => s4 h4
  kreg h4 (K.cmp32ri h4.is r13 2 403 (h4.code C.cmp2)) => s5 h5
  simp only [zext_trunc32, i32_bv_2] at h5
  have hz2 : ((ext i).flags &&& 3 == 2) = true := by rw [hfl]; rfl
  have h6 := K.jcc32_taken h5.is .e 36 409 445 (h5.code C.je_cow) rfl (cc_e_t hz2)
    (tgt_fwd _ _ 36 _ (by decide +kernel)) hcow
  refine (Run.reg h5 h6 rfl).mono ?_
  intro s6 h6
  exact ⟨_, _, _, by dsimp only [searchRegs]; exact h6⟩

/-- Item 5, table part. A located entry in bounds with `flags & 3` neither `1` nor `2`
    (read-only): the helper fails. -/
theorem ext_perm_fail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (hfl1 : (ext i).flags &&& 3 ≠ 1) (hfl2 : (ext i).flags &&& 3 ≠ 2)
    (h : Run X s ⟨Addr.add e 381,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  refine ExecReach.trans (ExecReach.of_steps (ext_perm_prefix F C hi h)) ?_
  rintro s3 ⟨cf3, h3⟩
  dsimp only [searchRegs] at h3
  have hz : ((ext i).flags &&& 3 == 1) = false := beq_eq_false_iff_ne.mpr hfl1
  have hpre : ExecSteps prof 4 s3 (fun s' => ∃ cf' zf',
      Run X s' ⟨Addr.add e 432,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          (((ext i).flags &&& 3).setWidth 64) r14v,
        mem, vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    kreg h3 (K.jcc32_fall h3.is .e 15 399 (h3.code C.je_hit) rfl (cc_e_f hz)) => s4 h4
    kreg h4 (K.cmp32ri h4.is r13 2 403 (h4.code C.cmp2)) => s5 h5
    simp only [zext_trunc32, i32_bv_2] at h5
    have hz2 : ((ext i).flags &&& 3 == 2) = false := beq_eq_false_iff_ne.mpr hfl2
    kreg h5 (K.jcc32_fall h5.is .e 36 409 (h5.code C.je_cow) rfl (cc_e_f hz2)) => s6 h6
    have h7 := K.jmp32 h6.is 18 414 432 (h6.code C.jmp_fail)
      (tgt_fwd _ _ 18 _ (by decide +kernel)) (C.fpop14.canon (by decide +kernel))
    refine (Run.reg h6 h7 rfl).mono ?_
    intro s7 h7
    exact ⟨_, _, by dsimp only [searchRegs]; exact h7⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s7 ⟨cf7, zf7, h7⟩
  exact ext_fail F C h7

/-- The growth check's first two instructions: `ZF` says whether `flags & 6` is zero. -/
theorem ext_grow_prefix (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e 609,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecSteps prof 2 s (fun s' =>
      Run X s' ⟨Addr.add e 617,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          (((ext i).flags &&& 6).setWidth 64) r14v,
        mem, vec, false, (ext i).flags &&& 6 == 0⟩ lo vs) := by
  have hn := table_bound F.tabCanon
  dsimp only [searchRegs] at h
  kstep (Run.load32 h r13 r11 24 613 ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags C.g_load F.tabR
    (show 32 * i + 24 + 4 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24)
    ((h.kept32 (F.tabK (32 * i + 24) 4 (by omega))).trans
      (by have := (F.entries i hi).2.2.2; rwa [addr_add_add] at this))) => s1 h1
  have h2 := K.and32ri h1.is r13 6 617 (h1.code C.g_and)
  refine (Run.reg h1 h2 (by kit_rsp)).mono ?_
  intro s2 h2
  kit_norm at h2
  simp only [zext_trunc32, i32_bv_6] at h2
  dsimp only [searchRegs]
  exact h2

/-- Item 5, table part. A located entry out of bounds with `flags & 6 = 0` (neither
    copy-on-write nor growable): the helper fails. -/
theorem ext_grow_fail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (hfl : (ext i).flags &&& 6 = 0)
    (h : Run X s ⟨Addr.add e 609,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  refine ExecReach.trans (ExecReach.of_steps (ext_grow_prefix F C hi h)) ?_
  intro s2 h2
  dsimp only [searchRegs] at h2
  have hz : ((ext i).flags &&& 6 == 0) = true := by rw [hfl]; rfl
  have hpre : ExecSteps prof 2 s2 (fun s' =>
      Run X s' ⟨Addr.add e 432,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          (((ext i).flags &&& 6).setWidth 64) r14v,
        mem, vec, false, (ext i).flags &&& 6 == 0⟩
        lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    kreg h2 (K.jcc32_fall h2.is .ne (-178) 623 (h2.code C.g_jne) rfl (cc_ne_f hz)) => s3 h3
    have h4 := K.jmp32 h3.is (-196) 628 432 (h3.code C.g_jmp)
      (tgt_abs _ 628 432 _ (by decide +kernel)) (C.fpop14.canon (by decide +kernel))
    refine (Run.reg h3 h4 rfl).mono ?_
    intro s4 h4
    dsimp only [searchRegs]
    exact h4
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s4 h4
  exact ext_fail F C h4

/-- A located entry out of bounds with `flags & 6 ≠ 0` (copy-on-write or growable): control
    reaches the host callback sequence. -/
theorem ext_grow_cow (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : ExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs))
    {vs : List (BitVec 64)} {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (hfl : (ext i).flags &&& 6 ≠ 0)
    (hcow : Addr.canonical prof.feat.la57 (Addr.add e 445) = true)
    (h : Run X s ⟨Addr.add e 609,
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecReach prof s (fun s' => ∃ r13v' cf' zf',
      Run X s' ⟨Addr.add e 445,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v' r14v,
        mem, vec, cf', zf'⟩ lo vs) := by
  refine ExecReach.trans (ExecReach.of_steps (ext_grow_prefix F C hi h)) ?_
  intro s2 h2
  dsimp only [searchRegs] at h2
  have hz : ((ext i).flags &&& 6 == 0) = false := beq_eq_false_iff_ne.mpr hfl
  have h3 := K.jcc32_taken h2.is .ne (-178) 623 445 (h2.code C.g_jne) rfl (cc_ne_t hz)
    (tgt_abs _ 623 445 _ (by decide +kernel)) hcow
  refine (ExecReach.of_steps (Run.reg h2 h3 rfl)).mono ?_
  intro s3 h3
  exact ⟨_, _, _, by dsimp only [searchRegs]; exact h3⟩

end ExtSearch

#trjitt_verify_axioms ext_enter
#trjitt_verify_axioms ext_loop_body
#trjitt_verify_axioms ext_loop
#trjitt_verify_axioms ext_locate_none
#trjitt_verify_axioms ext_locate
#trjitt_verify_axioms ext_bounds
#trjitt_verify_axioms ext_perm_hit
#trjitt_verify_axioms ext_perm_cow
#trjitt_verify_axioms ext_perm_fail
#trjitt_verify_axioms ext_grow_fail
#trjitt_verify_axioms ext_grow_cow

/-! ## 7. From the entry to the located table entry -/

/-- The store helper without its host-callback sequence. -/
structure StoreCode (P : Nat → List Byte → Prop) : Prop where
  flat : FlatCode P
  ext  : ExtCode P

theorem StoreCode.imp {P Q : Nat → List Byte → Prop} (h : ∀ k bs, P k bs → Q k bs)
    (c : StoreCode P) : StoreCode Q :=
  ⟨c.flat.imp h, c.ext.imp h⟩

/-- No flat region accepts the store: the guest semantics finds the bytes in none of the
    writable ones among stack, input and heap. -/
def FlatMiss (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  ∀ rid, rid ≠ .rodata → (getRegion m rid).writable = true →
    (getRegion m rid).offsetOf vaddr (UInt64.ofNat width) = none

theorem offsetOf_of_bounds {r : MemRegion} {vaddr len : UInt64}
    (hle : r.vaddr.toNat ≤ vaddr.toNat)
    (hb : vaddr.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size) :
    r.offsetOf vaddr len = some (vaddr.toNat - r.vaddr.toNat) := by
  have hge : vaddr ≥ r.vaddr := UInt64.le_iff_toNat_le.mpr hle
  unfold MemRegion.offsetOf
  simp only [hge, ↓reduceIte]
  rw [UInt64.toNat_sub_of_le _ _ hge]
  simp only [hb, ↓reduceIte]

/-- A region attempt that does not hit: whether the tag differs or the bounds test fails,
    control is past the block with every register as before. -/
theorem region_miss {prof : Profile} {X : Act} {s : State} {e : Addr} {k0 : Nat}
    {tag ptrOff lenOff : Int32} {t dp dl : Nat} {ctx : Addr} {o : Nat}
    {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {vs : List (BitVec 64)}
    (P : RegionParams tag ptrOff lenOff t dp dl) (F : RegionFrame prof.feat X ctx o)
    (C : RegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 tag ptrOff lenOff)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) vs)
    (hr11 : g.get r11 = ctx)
    {wl : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hmiss : g.get rax >>> 32 = BitVec.ofNat 64 t →
      wl.toNat < (g.get rcx).toNat ∨
      (wl - g.get rcx).toNat < (((g.get rax).setWidth 32).setWidth 64).toNat)
    (hnext : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 65)) = true) :
    ExecReach prof s (fun s' => ∃ mem' cf' zf',
      Run X s' ⟨Addr.add e (k0 + 65), g, mem', vec, cf', zf'⟩ (o + 8) vs) := by
  by_cases htag : g.get rax >>> 32 = BitVec.ofNat 64 t
  · refine (region_bounds_miss P F C h hwl htag (hmiss htag)).mono ?_
    rintro s' ⟨mem', cf', zf', h'⟩
    exact ⟨_, _, _, h'.congr_g (by kit_gext hr11)⟩
  · exact ExecReach.of_steps
      (region_tag_miss P F C h (beq_eq_false_iff_ne.mpr htag) hnext)

/-- The bounds test of a region attempt fails when the guest region does not take the bytes. -/
theorem flat_miss_arith {va : BitVec 64} {t width size : Nat} {wr : Bool}
    (hsz : size ≤ 2 ^ 32) (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32) (ht : t < 2 ^ 32)
    (htag : va >>> 32 = BitVec.ofNat 64 t)
    (hno : wr = true → ¬ (t * 2 ^ 32 ≤ va.toNat ∧ va.toNat - t * 2 ^ 32 + width ≤ size)) :
    (BitVec.ofNat 64 (if wr then size else 0)).toNat < (BitVec.ofNat 64 width).toNat ∨
    (BitVec.ofNat 64 (if wr then size else 0) - BitVec.ofNat 64 width).toNat <
      ((va.setWidth 32).setWidth 64).toNat := by
  have hq := congrArg BitVec.toNat htag
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hq
  have hva := va.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  cases wr with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    have hno' := hno rfl
    simp only [↓reduceIte]
    omega

/-- What `GuestMapped` and `FlatMiss` give the bounds test of the attempt on flat region `rid`
    with tag `t`. -/
theorem flat_region_miss {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} (hm : GuestMapped ver feat env L m s) {vaddr : UInt64}
    {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32) (hflat : FlatMiss m vaddr width)
    (rid : MemRegionId) (hrid : rid ≠ .rodata) {t : Nat} (ht : t < 2 ^ 32)
    (hbase : (flatBase rid).toNat = t * 2 ^ 32)
    (htag : vaddr.toBitVec >>> 32 = BitVec.ofNat 64 t) :
    (rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid))).toNat <
        (BitVec.ofNat 64 width).toNat ∨
    (rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid)) - BitVec.ofNat 64 width).toNat <
      ((vaddr.toBitVec.setWidth 32).setWidth 64).toNat := by
  have hlen : rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid)) = BitVec.ofNat 64
      (if (getRegion m rid).writable then (getRegion m rid).data.size else 0) :=
    hm.flat_wlen rid hrid
  rw [hlen]
  refine flat_miss_arith (hm.flat_size rid hrid) hw1 hw2 ht htag ?_
  intro hw ⟨hle, hb⟩
  have hv := hm.flat_vaddr rid hrid
  have hsome := offsetOf_of_bounds (r := getRegion m rid) (vaddr := vaddr)
    (len := UInt64.ofNat width) (by rw [hv, hbase]; exact hle)
    (by rw [hv, hbase, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hb)
  rw [hflat rid hrid hw] at hsome
  cases hsome

/-- From the entry, past the wrap guard and the three flat regions, to the first of the four
    extra pushes. -/
theorem store_to_ext {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} {off lo width : Nat} {vaddr : UInt64}
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (C : FlatCode (fun k bs => CodeK prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩
      (Addr.add (Addr.add env.code.base off) k) bs))
    (hm : GuestMapped ver prof.feat env L m s)
    (hnowrap : vaddr.toNat + (width - 1) < 2 ^ 64)
    (hflat : FlatMiss m vaddr width)
    (hnext : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 221) = true) :
    ExecReach prof s (fun s' => ∃ mem' cf' zf',
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) 221,
          (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx,
          mem', s.cpu.vec, cf', zf'⟩
        (lo + 32) [s.cpu.gpr.get r11]) := by
  have hw1 := hE.wpos
  have hw2 := hE.wlt
  have hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 width := hE.rcx
  have F : RegionFrame prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ env.ctx (lo + 24) :=
    regionFrame_of_entry (lo := lo + 24) hE
  have hpro := prologue (lo := lo + 24) hE hrip C.wrap
    (by have : (s.cpu.gpr.get rax).toNat = vaddr.toNat := by rw [hrax]; rfl
        omega)
  have miss : ∀ (rid : MemRegionId) (hrid : rid ≠ .rodata) (t : Nat), t < 2 ^ 32 →
      (flatBase rid).toNat = t * 2 ^ 32 →
      s.cpu.gpr.get rax >>> 32 = BitVec.ofNat 64 t →
      (rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid))).toNat <
          (s.cpu.gpr.get rcx).toNat ∨
      (rd64 s.proc.mm.mem (Addr.add env.ctx (flatWlenOff rid)) - s.cpu.gpr.get rcx).toNat <
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat := by
    intro rid hrid t ht hbase htag
    rw [hrax] at htag ⊢
    rw [hrcx]
    exact flat_region_miss hm hw1 hw2 hflat rid hrid ht hbase htag
  refine ExecReach.trans (ExecReach.of_steps hpro) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (region_miss regionParams_stack F C.stack h1 rfl rfl
    (miss .stack (by decide) 2 (by decide) (by decide +kernel))
    (C.input.push1.canon (by decide +kernel))) ?_
  rintro s2 ⟨m2, c2, z2, h2⟩
  refine ExecReach.trans (region_miss regionParams_input F C.input h2 rfl rfl
    (miss .input (by decide) 4 (by decide) (by decide +kernel))
    (C.heap.push1.canon (by decide +kernel))) ?_
  rintro s3 ⟨m3, c3, z3, h3⟩
  exact region_miss regionParams_heap F C.heap h3 rfl rfl
    (miss .heap (by decide) 3 (by decide) (by decide +kernel)) hnext

#trjitt_verify_axioms region_miss
#trjitt_verify_axioms store_to_ext

/-- The surroundings of the table search in a helper entered at `rsp = stack.base + lo + 40`
    over a mapped guest memory. -/
theorem extFrame_of_entry {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} {lo width : Nat}
    (hE : Entry prof.feat env s (lo + 40) width) (hm : GuestMapped ver prof.feat env L m s) :
    ExtFrame prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ env.ctx lo m.extRegions.size
      L.extPtr L.ext := by
  have henv := hE.env
  have htop := hE.top
  exact
    { act := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
      ctxR := henv.ctx_read
      ctxK := fun off k hk =>
        stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack (by omega) hk
      slot := hE.ctx
      slotK := stackBelow_above henv (by omega) (show lo + 64 + 8 ≤ env.stack.len by omega)
      slotIn := show lo + 72 ≤ env.stack.len by omega
      pushW := fun o _ h2 => stackBelow_push henv (by omega) (by omega)
      retK := stackBelow_above henv (Nat.le_refl _) (show lo + 40 + 8 ≤ env.stack.len by omega)
      retCanon := hE.ret
      count := hm.ext_count
      ptr := hm.ext_ptr
      tabCanon := hm.owned_canon _ .table
      tabR := hm.owned_read _ .table
      tabK := fun off k hk =>
        stackBelow_other henv (sp := ⟨L.extPtr, 32 * m.extRegions.size⟩)
          (hm.owned_canon _ .table) (hm.owned_sep _ .table).2.1 (by omega) hk
      entries := hm.ext_at
      tab_ne := hm.ext_ptr_ne }

theorem ext_vm {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {s : State} (hm : GuestMapped ver feat env L m s) {i : Nat} (hi : i < m.extRegions.size) :
    (L.ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := by
  rw [(hm.ext_rel i hi).vaddr_eq]; rfl

/-- The table's `vm_addr`s ascend. -/
theorem ext_mono {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {s : State} (hm : GuestMapped ver feat env L m s) :
    ∀ i j, i ≤ j → j < m.extRegions.size → (L.ext i).vmAddr.toNat ≤ (L.ext j).vmAddr.toNat := by
  intro i j hij hj
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · rw [ext_vm hm (by omega), ext_vm hm hj]
    have := hm.ext_sorted i j hlt hj
    omega

/-- The helper's extended-region exit, entered from the prologue's register file, is the
    helper's exit. -/
theorem exit_of_extExit {env : HostEnv} {s s' : State} {lo : Nat} {res : BitVec 64}
    (h : ExtExit ⟨s, StackBelow env (lo + 40), env.stack⟩ lo
      ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx) s.cpu.vec
      (s.cpu.gpr.get r11) res s') :
    Exit env (lo + 40) s res s' := by
  obtain ⟨mem', cf', zf', his, hf⟩ := h
  refine ⟨_, _, _, _, his, rfl, rfl, ?_, hf⟩
  kit_keep

/-- The bounds test on a table entry, as arithmetic on the address, the entry and the width. -/
theorem ext_inbounds_iff {va vm len : BitVec 64} {width : Nat} (hw2 : width < 2 ^ 32)
    (hle : vm.toNat ≤ va.toNat) :
    ((BitVec.ofNat 64 width).toNat ≤ len.toNat ∧
      (va - vm).toNat ≤ (len - BitVec.ofNat 64 width).toNat) ↔
    va.toNat - vm.toNat + width ≤ len.toNat := by
  have h1 := va.isLt
  have h2 := vm.isLt
  have h3 := len.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section Located

variable {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {off lo width : Nat} {vaddr : UInt64}

/-- Entry `i` is the table entry the search stops at: its `vm_addr` is at most the address and
    every later entry's is above it. -/
def Candidate (L : HostLayout) (m : GuestMem) (vaddr : UInt64) (i : Nat) : Prop :=
  i < m.extRegions.size ∧ (L.ext i).vmAddr.toNat ≤ vaddr.toNat ∧
  ∀ j, i < j → j < m.extRegions.size → vaddr.toNat < (L.ext j).vmAddr.toNat

/-- From the entry to the bounds test on the candidate entry `i`: `r11` points at the entry
    and `r12` is the offset of the address in it. -/
theorem store_to_located {i : Nat}
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hnowrap : vaddr.toNat + (width - 1) < 2 ^ 64)
    (hflat : FlatMiss m vaddr width)
    (hcand : Candidate L m vaddr i) :
    ExecReach prof s (fun s' => ∃ r10v r14v mem' cf' zf',
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) 359,
          searchRegs ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx)
            (Addr.add env.stack.base lo) r10v (Addr.add L.extPtr (32 * i))
            (vaddr.toBitVec - (L.ext i).vmAddr) (L.ext i).vmAddr r14v,
          mem', s.cpu.vec, cf', zf'⟩ lo
        [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
          s.cpu.gpr.get r11]) := by
  obtain ⟨hi, hlo, habove⟩ := hcand
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  have hG : ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rax =
      vaddr.toBitVec := hrax
  have hva : (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get
      rax).toNat = vaddr.toNat := by rw [hG]; rfl
  refine ExecReach.trans (store_to_ext hE hrip hrax C.flat hm hnowrap hflat
    (C.ext.push_r10.canon (by decide +kernel))) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_enter F C.ext h1) ?_
  rintro s2 (⟨hn0, _⟩ | ⟨hn0, r14v, m2, c2, z2, h2⟩)
  · omega
  · refine ExecReach.trans (ext_loop F C.ext (ext_mono hm) m.extRegions.size 0 m.extRegions.size
      (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
      (fun j hj hjn => absurd hjn (by omega)) s2 _ _ m2 _ _ h2) ?_
    rintro s3 ⟨c, r10v, r12v, r14v', cf3, zf3, hcn, hbelow, habv, h3⟩
    rw [hva] at hbelow habv
    have hc : c = i + 1 := by
      have h1 : i < c := by
        rcases Nat.lt_or_ge i c with h | h
        · exact h
        · have := habv i h hi
          omega
      have h2 : c ≤ i + 1 := by
        rcases Nat.lt_or_ge (i + 1) c with h | h
        · have h3 := hbelow (i + 1) h
          have h4 := habove (i + 1) (by omega) (by omega)
          omega
        · exact h
      omega
    subst hc
    refine (ExecReach.of_steps (ext_locate F C.ext hi (by rw [hva]; exact hlo) h3)).mono ?_
    rintro s4 ⟨cf4, zf4, h4⟩
    rw [hG] at h4
    exact ⟨_, _, _, _, _, h4⟩

/-- A table entry that takes the store directly makes every flat region miss, and is the
    candidate the search stops at. -/
theorem storeHit_facts {i : Nat} (hm : GuestMapped ver prof.feat env L m s) (hw1 : 1 ≤ width)
    (hw2 : width < 2 ^ 32) (hi : i < m.extRegions.size)
    (hlo : (L.ext i).vmAddr.toNat ≤ vaddr.toNat)
    (hbd : vaddr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat) :
    vaddr.toNat + (width - 1) < 2 ^ 64 ∧ FlatMiss m vaddr width ∧ Candidate L m vaddr i := by
  have hvm := ext_vm hm hi
  have hlen := (hm.ext_rel i hi).len_le
  have hnw := hm.ext_nowrap i hi
  refine ⟨by omega, ?_, hi, hlo, ?_⟩
  · intro rid hrid hw
    cases hoff : (getRegion m rid).offsetOf vaddr (UInt64.ofNat width) with
    | none => rfl
    | some o =>
      obtain ⟨h1, h2, h3⟩ := offsetOf_some hoff
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h3
      have hd := hm.ext_flat_disj i hi rid
      unfold guestDisjoint at hd
      omega
  · intro j hij hj
    rw [ext_vm hm hj]
    have := hm.ext_sorted i j hij hj
    omega

/-- Item 4. A store whose bytes lie inside a table entry that is writable and not
    copy-on-write returns `host_ptr + (vaddr - vm_addr)`. -/
theorem ext_hit (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (s : State) (off hi width : Nat) (vaddr : UInt64) (i : Nat)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hlt : i < m.extRegions.size)
    (hfl : (L.ext i).flags &&& 3 = 1)
    (hlo : (L.ext i).vmAddr.toNat ≤ vaddr.toNat)
    (hbd : vaddr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat) :
    ExecReach prof s
      (Exit env hi s ((L.ext i).hostPtr + (vaddr.toBitVec - (L.ext i).vmAddr))) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  obtain ⟨hnowrap, hflat, hcand⟩ := storeHit_facts (s := s) hm hE.wpos hE.wlt hlt hlo hbd
  have hrcx : ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx =
      BitVec.ofNat 64 width := hE.rcx
  refine ExecReach.trans (store_to_located hE hrip hrax hC hm hnowrap hflat hcand) ?_
  rintro s1 ⟨r10v, r14v, m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_bounds F C.ext hlt h1) ?_
  rintro s2 ⟨c2, z2, hin, _⟩
  have hb : (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get
        rcx).toNat ≤ (L.ext i).len.toNat ∧
      (vaddr.toBitVec - (L.ext i).vmAddr).toNat ≤ ((L.ext i).len -
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx).toNat := by
    rw [hrcx]
    exact (ext_inbounds_iff hE.wlt hlo).mpr hbd
  exact (ext_perm_hit F C.ext hlt hfl (hin hb)).mono fun s' hs => exit_of_extExit hs

/-- Item 5 (read-only). The candidate entry holds the bytes but `flags & 3` is neither `1` nor
    `2`: the helper returns `0`. -/
theorem ext_fail_readonly (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (vaddr : UInt64) (i : Nat)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hnowrap : vaddr.toNat + (width - 1) < 2 ^ 64)
    (hflat : FlatMiss m vaddr width)
    (hcand : Candidate L m vaddr i)
    (hbd : vaddr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat)
    (hfl1 : (L.ext i).flags &&& 3 ≠ 1) (hfl2 : (L.ext i).flags &&& 3 ≠ 2) :
    ExecReach prof s (Exit env hi s 0) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  have hrcx : ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx =
      BitVec.ofNat 64 width := hE.rcx
  refine ExecReach.trans (store_to_located hE hrip hrax hC hm hnowrap hflat hcand) ?_
  rintro s1 ⟨r10v, r14v, m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_bounds F C.ext hcand.1 h1) ?_
  rintro s2 ⟨c2, z2, hin, _⟩
  have hb : (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get
        rcx).toNat ≤ (L.ext i).len.toNat ∧
      (vaddr.toBitVec - (L.ext i).vmAddr).toNat ≤ ((L.ext i).len -
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx).toNat := by
    rw [hrcx]
    exact (ext_inbounds_iff hE.wlt hcand.2.1).mpr hbd
  exact (ext_perm_fail F C.ext hcand.1 hfl1 hfl2 (hin hb)).mono fun s' hs => exit_of_extExit hs

/-- Item 5 (out of bounds). The bytes do not fit in the candidate entry and it is neither
    copy-on-write nor growable (`flags & 6 = 0`): the helper returns `0`. -/
theorem ext_fail_oob (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (vaddr : UInt64) (i : Nat)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hnowrap : vaddr.toNat + (width - 1) < 2 ^ 64)
    (hflat : FlatMiss m vaddr width)
    (hcand : Candidate L m vaddr i)
    (hbd : ¬ vaddr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat)
    (hfl : (L.ext i).flags &&& 6 = 0) :
    ExecReach prof s (Exit env hi s 0) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  have hrcx : ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx =
      BitVec.ofNat 64 width := hE.rcx
  refine ExecReach.trans (store_to_located hE hrip hrax hC hm hnowrap hflat hcand) ?_
  rintro s1 ⟨r10v, r14v, m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_bounds F C.ext hcand.1 h1) ?_
  rintro s2 ⟨c2, z2, _, hout⟩
  have hb : ¬ ((((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get
        rcx).toNat ≤ (L.ext i).len.toNat ∧
      (vaddr.toBitVec - (L.ext i).vmAddr).toNat ≤ ((L.ext i).len -
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get rcx).toNat) := by
    rw [hrcx]
    exact fun h => hbd ((ext_inbounds_iff hE.wlt hcand.2.1).mp h)
  exact (ext_grow_fail F C.ext hcand.1 hfl (hout hb)).mono fun s' hs => exit_of_extExit hs

/-- Item 5 (unmapped). No table entry starts at or below the address: the helper returns
    `0`. -/
theorem ext_fail_none (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (vaddr : UInt64)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hnowrap : vaddr.toNat + (width - 1) < 2 ^ 64)
    (hflat : FlatMiss m vaddr width)
    (hnone : ∀ j, j < m.extRegions.size → vaddr.toNat < (L.ext j).vmAddr.toNat) :
    ExecReach prof s (Exit env hi s 0) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  have hva : (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get
      rax).toNat = vaddr.toNat := by
    show (s.cpu.gpr.get rax).toNat = _
    rw [hrax]; rfl
  refine ExecReach.trans (store_to_ext hE hrip hrax C.flat hm hnowrap hflat
    (C.ext.push_r10.canon (by decide +kernel))) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (ext_enter F C.ext h1) ?_
  rintro s2 (⟨_, hx⟩ | ⟨hn0, r14v, m2, c2, z2, h2⟩)
  · exact ExecReach.refl (exit_of_extExit hx)
  · refine ExecReach.trans (ext_loop F C.ext (ext_mono hm) m.extRegions.size 0 m.extRegions.size
      (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
      (fun j hj hjn => absurd hjn (by omega)) s2 _ _ m2 _ _ h2) ?_
    rintro s3 ⟨c, r10v, r12v, r14v', cf3, zf3, hcn, hbelow, habv, h3⟩
    rw [hva] at hbelow
    have hc : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact h
      · have h3 := hbelow 0 h
        have h4 := hnone 0 (by omega)
        omega
    subst hc
    exact (ext_locate_none F C.ext h3).mono fun s' hs => exit_of_extExit hs

end Located

#trjitt_verify_axioms store_to_located
#trjitt_verify_axioms ext_hit
#trjitt_verify_axioms ext_fail_readonly
#trjitt_verify_axioms ext_fail_oob
#trjitt_verify_axioms ext_fail_none

/-! ## 8. The production bytes -/

theorem insnAt_of_helperAt {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {disp : Int32}
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (k : Nat) (enc : List Byte)
    (henc : (X64StoreFaultLayout.storeHelperBytes.drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ X64StoreFaultLayout.storeHelperCallSlot ∨
      X64StoreFaultLayout.storeHelperCallSlot + 4 ≤ k)
    (hk : k + enc.length ≤ 628) : InsnAt feat s env off k enc := by
  refine ⟨h.bytesAt_entry hload k enc henc hfix, ?_⟩
  have hb := h.bound
  rw [X64StoreFaultLayout.storeHelperBytes_length] at hb
  omega

/-- The code hypotheses of the path theorems hold wherever the production store helper is
    loaded. -/
theorem storeCode_of_helperAt {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {disp : Int32}
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : X64StoreFaultLayout.StoreHelperAt buf off disp) :
    StoreCode (InsnAt feat s env off) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> constructor <;>
    exact insnAt_of_helperAt hload hlen h _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

#trjitt_verify_axioms storeCode_of_helperAt

/-! ## 9. The guest store -/

/-- The host pointer `p` stands for the `span` guest bytes at `va`: they lie in one flat region,
    or in the host bytes of one ext-region entry, and `p` is where the first of them is. With
    `wr`, the region is writable and, for an entry, no copy-on-write is pending. -/
inductive _root_.Trjitt.Backend.X64OpSimMem.WinPtr (HL : HostLayout) (m : GuestMem) (va span : Nat) (wr : Bool) (p : Addr) : Prop
  | flat (rid : MemRegionId) (lo : (getRegion m rid).vaddr.toNat ≤ va)
      (hi : va - (getRegion m rid).vaddr.toNat + span ≤ (getRegion m rid).data.size)
      (hwr : wr = true → (getRegion m rid).writable = true)
      (hp : p = Addr.add (HL.flatPtr rid) (va - (getRegion m rid).vaddr.toNat))
  | ext (i : Nat) (hi : i < m.extRegions.size) (lo : (HL.ext i).vmAddr.toNat ≤ va)
      (hb : va - (HL.ext i).vmAddr.toNat + span ≤ (HL.ext i).len.toNat)
      (hwr : wr = true → (HL.ext i).flags &&& 3 = 1)
      (hp : p = Addr.add (HL.ext i).hostPtr (va - (HL.ext i).vmAddr.toNat))

/-- What the helper's result `res` means for the guest store of the `w` low bytes of `v` at
    `addr`, in the state `s'` the helper returns in. The same guest memory is still mapped. If
    the guest store faults, `res = 0`. If it yields `m'`, `res` is a non-null host address the
    caller may write `w` bytes at, inside one host span that holds guest data, and any state whose memory is `s'`'s after that write holds
    `m'`. -/
structure Translated (ver : Version) (feat : Features) (cfg : AgaveConfig) (env : HostEnv)
    (L : HostLayout) (m : GuestMem) (w : MemWidth) (addr v : UInt64) (res : BitVec 64)
    (s' : State) : Prop where
  env_ok : EnvOk feat env s'
  mapped : GuestMapped ver feat env L m s'
  fault  : m.storeWithCfg cfg w addr v = none → res = 0
  hit    : ∀ m', m.storeWithCfg cfg w addr v = some m' →
             res ≠ 0 ∧ X86SpanPerm feat s' ⟨res, w.bytes.toNat⟩ .write ∧
             (∃ sp o, L.Owns m sp ∧ res = Addr.add sp.base o ∧ o + w.bytes.toNat ≤ sp.len) ∧
             ∀ s'' : State,
               s''.proc.mm.mem =
                 writeBytes s'.proc.mm.mem res (toBytesLE v.toBitVec w.bytes.toNat) →
               s''.cpu.pkru = s'.cpu.pkru →
               GuestMapped ver feat env L m' s'' ∧ EnvOk feat env s''
  /-- The result is the place of these bytes, in a region stores go straight to. -/
  place  : res ≠ 0 → X64OpSimMem.WinPtr L m addr.toNat w.bytes.toNat true res

/-- The store takes the helper's host-callback path: no flat region accepts it, and the table
    entry the search stops at either holds the bytes and is copy-on-write, or does not hold them
    and is copy-on-write or growable. -/
def NeedsHost (L : HostLayout) (m : GuestMem) (addr : UInt64) (width : Nat) : Prop :=
  addr.toNat + (width - 1) < 2 ^ 64 ∧ FlatMiss m addr width ∧
  ∃ c, Candidate L m addr c ∧
    ((addr.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat ∧
        (L.ext c).flags &&& 3 = 2) ∨
     (¬ addr.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat ∧
        (L.ext c).flags &&& 6 ≠ 0))

theorem span_add_ne_zero {sp : HostSpan} (hc : sp.canonicalLa48) (hn : sp.base ≠ 0) {o : Nat}
    (ho : o ≤ sp.len) : Addr.add sp.base o ≠ 0 := by
  intro h
  have h1 := span_add_toNat hc ho
  rw [h] at h1
  have h2 : (0 : BitVec 64).toNat = 0 := rfl
  have h3 : sp.base.toNat ≠ 0 := fun h0 => hn (BitVec.eq_of_toNat_eq h0)
  omega

theorem subspan_perm {feat : Features} {s : State} {base : Addr} {len o n : Nat} {acc : Access}
    (h : X86SpanPerm feat s ⟨base, len⟩ acc) (hb : o + n ≤ len) :
    X86SpanPerm feat s ⟨Addr.add base o, n⟩ acc := by
  intro i hi
  have hi' : i < n := hi
  have h1 := h (o + i) (by show o + i < len; omega)
  have e : Addr.add (Addr.add base o) i = Addr.add base (o + i) := addr_add_add base o i
  show Addr.canonical feat.la57 (Addr.add (Addr.add base o) i) = true ∧
    s.proc.mm.mem.check feat s.cpu.pkru acc (Addr.add (Addr.add base o) i) = none
  rw [e]
  exact h1

theorem toBitVec_sub_eq {addr : UInt64} {y : BitVec 64} (h : y.toNat ≤ addr.toNat) :
    addr.toBitVec - y = BitVec.ofNat 64 (addr.toNat - y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : addr.toBitVec.toNat = addr.toNat := rfl
  have h2 := addr.toBitVec.isLt
  have h3 := y.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
  omega

section Compose

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s s' : State} {hi width : Nat} {w : MemWidth} {addr v : UInt64}
  {res : BitVec 64}

theorem exit_frame (hx : Exit env hi s res s') :
    s'.cpu.pkru = s.cpu.pkru ∧
    (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
      s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
    X86PrivNoAlias s'.proc.mm.mem ∧
    (∀ a : Addr, ¬ StackBelow env hi a →
      s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a) := by
  obtain ⟨g', mem', cf', zf', his, _, _, _, hf⟩ := hx
  refine ⟨his.pkru, ?_, ?_, ?_⟩
  · intro feat pk acc a; rw [his.mem]; exact hf.check feat pk acc a
  · rw [his.mem]; exact hf.noalias
  · intro a ha; rw [his.mem]; exact hf.read a ha

/-- The helper leaves the context and the native stack mapped. -/
theorem exit_envOk (hE : Entry prof.feat env s hi width) (hx : Exit env hi s res s') :
    EnvOk prof.feat env s' := by
  obtain ⟨hpk, hchk, hna, _⟩ := exit_frame hx
  have henv := hE.env
  exact
    { ctx_canon := henv.ctx_canon
      stack_canon := henv.stack_canon
      code_canon := henv.code_canon
      ctx_stack := henv.ctx_stack
      ctx_code := henv.ctx_code
      stack_code := henv.stack_code
      ctx_read := spanPerm_frame hpk hchk henv.ctx_read
      ctx_write := spanPerm_frame hpk hchk henv.ctx_write
      stack_read := spanPerm_frame hpk hchk henv.stack_read
      stack_write := spanPerm_frame hpk hchk henv.stack_write
      noalias := hna }

/-- The helper writes only native-stack bytes below its entry `rsp`, so the guest memory it was
    entered with is still mapped when it returns. -/
theorem exit_mapped (hE : Entry prof.feat env s hi width)
    (hm : GuestMapped ver prof.feat env L m s) (hx : Exit env hi s res s') :
    GuestMapped ver prof.feat env L m s' := by
  obtain ⟨hpk, hchk, _, hrd⟩ := exit_frame hx
  refine hm.frame hE.env hpk hchk (fun a ha => hrd a ?_)
  have h3 := (mappedBytes_not_scratch hm hE.env ha).2.2
  have := hE.top
  unfold StackBelow
  omega

theorem translated_none (hE : Entry prof.feat env s hi width)
    (hm : GuestMapped ver prof.feat env L m s) (hx : Exit env hi s 0 s')
    (hguest : m.storeWithCfg cfg w addr v = none) :
    Translated ver prof.feat cfg env L m w addr v 0 s' :=
  ⟨exit_envOk hE hx, exit_mapped hE hm hx, fun _ => rfl,
    fun m' h => (by rw [hguest] at h; cases h), fun h => absurd rfl h⟩

theorem translated_flat {rid : MemRegionId} (hE : Entry prof.feat env s hi width)
    (hm : GuestMapped ver prof.feat env L m s) (hcfg : cfg.enableStackFrameGaps = false)
    (hrid : rid ≠ .rodata) (hw : (getRegion m rid).writable = true)
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat)
    (hx : Exit env hi s
      (L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) s') :
    Translated ver prof.feat cfg env L m w addr v
      (L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) s' := by
  have henv' := exit_envOk hE hx
  have hm' := exit_mapped hE hm hx
  have hguest := X64StoreFaultGuest.store_flat hm hcfg hrid v hin
  simp only [hw, ↓reduceIte] at hguest
  have hb := hin.2
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hcan := hm.owned_canon _ (.flat rid)
  have hnn := hm.owned_nonnull _ (.flat rid)
    (by show (getRegion m rid).data.size ≠ 0; omega)
  refine ⟨henv', hm', fun h => ?_, fun m' h => ?_, fun _ => .flat rid hin.1 hin.2 (fun _ => hw) rfl⟩
  · rw [hguest] at h; cases h
  · rw [hguest] at h
    obtain rfl := Option.some.inj h
    refine ⟨span_add_ne_zero hcan hnn (by show _ ≤ (getRegion m rid).data.size; omega),
      subspan_perm (hm'.flat_write rid hw) hb, ⟨_, _, .flat rid, rfl, hb⟩, ?_⟩
    intro s'' hmem hpk
    exact X64StoreFaultGuest.guestMapped_store_flat hm' henv' hrid v hb hmem hpk

theorem translated_ext {c : Nat} (hE : Entry prof.feat env s hi width)
    (hm : GuestMapped ver prof.feat env L m s) (hcfg : cfg.enableStackFrameGaps = false)
    (hc : X64StoreFaultGuest.Candidate L m addr c)
    (hbd : addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat ≤ (L.ext c).len.toNat)
    (hfl : (L.ext c).flags &&& 3 = 1)
    (hx : Exit env hi s ((L.ext c).hostPtr + (addr.toBitVec - (L.ext c).vmAddr)) s') :
    Translated ver prof.feat cfg env L m w addr v
      ((L.ext c).hostPtr + (addr.toBitVec - (L.ext c).vmAddr)) s' := by
  have henv' := exit_envOk hE hx
  have hm' := exit_mapped hE hm hx
  have hguest := X64StoreFaultGuest.candidate_writable hm hcfg hc v hbd (Or.inl hfl)
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hcan := hm.owned_canon _ (.ext c hc.lt)
  have hnn := hm.owned_nonnull _ (.ext c hc.lt) (by show (L.ext c).len.toNat ≠ 0; omega)
  rw [toBitVec_sub_eq hc.le]
  refine ⟨henv', hm', fun h => ?_, fun m' h => ?_, fun _ => .ext c hc.lt hc.le hbd (fun _ => hfl) rfl⟩
  · rw [hguest] at h; cases h
  · rw [hguest] at h
    obtain rfl := Option.some.inj h
    refine ⟨span_add_ne_zero hcan hnn (by show _ ≤ (L.ext c).len.toNat; omega),
      subspan_perm ((hm'.ext_rel c hc.lt).write hfl) hbd, ⟨_, _, .ext c hc.lt, rfl, hbd⟩, ?_⟩
    intro s'' hmem hpk
    exact X64StoreFaultGuest.guestMapped_store_ext hm' henv' hc.lt v hbd hmem hpk

end Compose

/-- Item 7, for every store that does not take the host-callback path. The helper returns, and
    its result is the translation of the guest store `m.storeWithCfg cfg w addr v`: `0` when the
    guest store faults, otherwise the host address of the bytes. -/
theorem store_translate (prof : Profile) (ver : Version) (cfg : AgaveConfig) (env : HostEnv)
    (L : HostLayout) (m : GuestMem) (s : State) (off hi : Nat) (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : StoreCode (InsnAt prof.feat s env off))
    (hm : GuestMapped ver prof.feat env L m s)
    (hquiet : ¬ NeedsHost L m addr w.bytes.toNat) :
    ExecReach prof s (fun s' => ∃ res, Exit env hi s res s' ∧
      Translated ver prof.feat cfg env L m w addr v res s') := by
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hwb : UInt64.ofNat w.bytes.toNat = w.bytes := by cases w <;> rfl
  by_cases hwrap : 2 ^ 64 ≤ addr.toNat + (w.bytes.toNat - 1)
  · refine (ExecReach.of_steps (wrap_guard prof env s off hi _ hE hrip hC.flat.wrap
      (by rw [hrax]; exact hwrap))).mono ?_
    intro s' hx
    exact ⟨0, hx, translated_none hE hm hx (X64StoreFaultGuest.store_wrap hm hcfg v hwrap)⟩
  have hnowrap : addr.toNat + (w.bytes.toNat - 1) < 2 ^ 64 := by omega
  by_cases hfl : ∃ rid, rid ≠ MemRegionId.rodata ∧ (getRegion m rid).writable = true ∧
      X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat
  · obtain ⟨rid, hrid, hw, hin⟩ := hfl
    have ho : (getRegion m rid).offsetOf addr (UInt64.ofNat w.bytes.toNat) =
        some (addr.toNat - (getRegion m rid).vaddr.toNat) := by
      rw [hwb]; exact X64StoreFaultGuest.offsetOf_eq_some_iff.mpr ⟨hin, rfl⟩
    refine (flat_hit prof ver env L m s off hi _ addr rid _ hE hrip hrax hC.flat hm hrid hw
      ho).mono ?_
    intro s' hx
    exact ⟨_, hx, translated_flat hE hm hcfg hrid hw hin hx⟩
  have hflatG : ∀ rid, rid ≠ MemRegionId.rodata →
      X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat →
      (getRegion m rid).writable = false := by
    intro rid hrid hin
    cases hwr : (getRegion m rid).writable with
    | false => rfl
    | true => exact absurd ⟨rid, hrid, hwr, hin⟩ hfl
  have hflat : FlatMiss m addr w.bytes.toNat := by
    intro rid hrid hwr
    rw [hwb]
    refine X64StoreFaultGuest.offsetOf_eq_none_iff.mpr (fun hin => ?_)
    have := hflatG rid hrid hin
    rw [hwr] at this
    cases this
  have hbs := X64StoreFaultGuest.bsRun_search (key := fun i => (L.ext i).vmAddr.toNat)
    (x := addr.toNat) (n := m.extRegions.size)
    (fun i j hij hj => X64StoreFaultGuest.ext_key_mono hm hij hj)
  obtain ⟨lo, hlo_le, hcount⟩ : ∃ lo, lo ≤ m.extRegions.size ∧
      ∀ i, i < m.extRegions.size → ((L.ext i).vmAddr.toNat ≤ addr.toNat ↔ i < lo) :=
    ⟨_, hbs.2.1, hbs.2.2⟩
  by_cases hlo0 : lo = 0
  · subst hlo0
    have hnone := X64StoreFaultGuest.no_candidate_of_count hcount
    refine (ext_fail_none prof ver env L m s off hi _ addr hE hrip hrax hC hm hnowrap hflat
      hnone).mono ?_
    intro s' hx
    exact ⟨0, hx, translated_none hE hm hx
      (X64StoreFaultGuest.no_candidate_none hm hcfg v hflatG hnone)⟩
  obtain ⟨c, hcG⟩ : ∃ c, X64StoreFaultGuest.Candidate L m addr c :=
    ⟨_, X64StoreFaultGuest.candidate_of_count hlo_le hcount (by omega)⟩
  have hc : Candidate L m addr c := ⟨hcG.lt, hcG.le, hcG.last⟩
  by_cases hbd : addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat ≤ (L.ext c).len.toNat
  · by_cases h1 : (L.ext c).flags &&& 3 = 1
    · refine (ext_hit prof ver env L m s off hi _ addr c hE hrip hrax hC hm hcG.lt h1 hcG.le
        hbd).mono ?_
      intro s' hx
      exact ⟨_, hx, translated_ext hE hm hcfg hcG hbd h1 hx⟩
    · have h2 : (L.ext c).flags &&& 3 ≠ 2 := fun h2 =>
        hquiet ⟨hnowrap, hflat, c, hc, Or.inl ⟨hbd, h2⟩⟩
      refine (ext_fail_readonly prof ver env L m s off hi _ addr c hE hrip hrax hC hm hnowrap
        hflat hc hbd h1 h2).mono ?_
      intro s' hx
      exact ⟨0, hx, translated_none hE hm hx
        (X64StoreFaultGuest.candidate_readonly hm hcfg hcG v hbd h1 h2)⟩
  · have h6 : (L.ext c).flags &&& 6 = 0 := Classical.byContradiction fun h6 =>
      hquiet ⟨hnowrap, hflat, c, hc, Or.inr ⟨hbd, h6⟩⟩
    refine (ext_fail_oob prof ver env L m s off hi _ addr c hE hrip hrax hC hm hnowrap hflat hc
      hbd h6).mono ?_
    intro s' hx
    exact ⟨0, hx, translated_none hE hm hx
      (X64StoreFaultGuest.candidate_oob_fixed hm hcfg hcG v hflatG (by omega) h6)⟩

/-- `store_translate` for the production store helper loaded at offset `off` of the image. -/
theorem store_translate_loaded (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray) (off hi : Nat)
    (disp : Int32) (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : Trjitt.Tactics.FrameSpec.CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : X64StoreFaultLayout.StoreHelperAt buf off disp)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s)
    (hquiet : ¬ NeedsHost L m addr w.bytes.toNat) :
    ExecReach prof s (fun s' => ∃ res, Exit env hi s res s' ∧
      Translated ver prof.feat cfg env L m w addr v res s') :=
  store_translate prof ver cfg env L m s off hi w addr v hcfg hE hrip hrax
    (storeCode_of_helperAt hload hlen hat) hm hquiet

#trjitt_verify_axioms exit_mapped
#trjitt_verify_axioms store_translate
#trjitt_verify_axioms store_translate_loaded

end Trjitt.Backend.X64StoreFault
