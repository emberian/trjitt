import Trjitt.Backend.X64OpSimMem
import Trjitt.Backend.X64SlowSite

/-!
# Running a slow memory access

`site_call` takes a block state at the head of a slow access to the first instruction of the
translation helper, with everything the helper theorems ask for (`AtHelper`). `site_miss` and
`site_hit` take the helper's return to the fault stub and to the access.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64SlowExec
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault Trjitt.Backend.X64SlowSite
open Trjitt.Backend.X64OpSimMem

/-- The displacement of a `rel32` branch leads from its end to its target. -/
theorem relDisp_add (base : Addr) {src tgt : Nat} (hs : src < 2 ^ 31) (ht : tgt < 2 ^ 31) :
    Addr.add base src + (relDisp src tgt).toBitVec.signExtend 64 = Addr.add base tgt := by
  unfold relDisp
  have hw : (Int32.ofInt ((tgt : Int) - (src : Int))).toBitVec.toInt = (tgt : Int) - (src : Int) := by
    change (BitVec.ofInt 32 ((tgt : Int) - (src : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsext : (Int32.ofInt ((tgt : Int) - (src : Int))).toBitVec.signExtend 64 =
      BitVec.ofInt 64 (Int32.ofInt ((tgt : Int) - (src : Int))).toBitVec.toInt := rfl
  rw [hsext, hw]
  simp only [Addr.add]
  have hsum : BitVec.ofNat 64 src + BitVec.ofInt 64 ((tgt : Int) - (src : Int)) =
      BitVec.ofNat 64 tgt := by
    rw [← BitVec.ofInt_natCast (w := 64) src, ← BitVec.ofInt_add,
      show (src : Int) + ((tgt : Int) - (src : Int)) = (tgt : Int) by omega, BitVec.ofInt_natCast]
  rw [BitVec.add_assoc, hsum]

/-- Image bytes are instructions of any activation that writes only the native stack below
    `hi`. -/
theorem codeK_img {feat : Features} {env : HostEnv} {s : State} {img : ByteArray} {k hi : Nat}
    {bs : List Byte} (henv : EnvOk feat env s) (hhi : hi ≤ env.stack.len)
    (hload : CodeBuf.LoadedX64 feat s env.code.base img) (hlen : img.size ≤ env.code.len)
    (h : X64BytesAt img k (bs.map byteToU8)) :
    CodeK feat ⟨s, StackBelow env hi, env.stack⟩ (Addr.add env.code.base k) bs := by
  have hb := bytesAt_of_sliceAt_x64 hload h
  refine ⟨hb, stackBelow_other henv henv.code_canon (HostSpan.disjoint_symm henv.stack_code) hhi ?_⟩
  have h1 := h.1
  rw [List.length_map] at h1
  omega

theorem x64BytesAt_split {img : ByteArray} {k : Nat} {xs ys : List Byte}
    (h : X64BytesAt img k ((xs ++ ys).map byteToU8)) :
    X64BytesAt img k (xs.map byteToU8) ∧ X64BytesAt img (k + xs.length) (ys.map byteToU8) := by
  rw [List.map_append, x64BytesAt_append_iff, List.length_map] at h
  exact h

section Exec

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top hi : Nat} {st : PackedIrState} {s : State} {img : ByteArray}

/-- The guest address a slow access computes. -/
def guestAddr (st : PackedIrState) (src : Sbpf.Reg) (disp : Int32) : UInt64 :=
  st.vm.getReg src + sext32To64 disp

/-- The state at the first instruction of the translation helper: the helper's own entry
    condition, the address in `rax`, the return address and the saved address on the stack, and
    everything else as in the block state `s`. -/
structure AtHelper (feat : Features) (ver : Version) (env : HostEnv) (HL : HostLayout)
    (m : GuestMem) (hi T ret : Nat) (w : MemWidth) (va : UInt64) (img : ByteArray)
    (s s1 : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  entry  : Entry feat env s1 (hi - 16) w.bytes.toNat
  rip    : s1.cpu.rip = Addr.add env.code.base T
  raxV   : s1.cpu.gpr.get rax = va.toBitVec
  retA   : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hi - 16)) = Addr.add env.code.base ret
  saved  : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hi - 8)) = va.toBitVec
  keep   : Keep [rax, rcx, rsp] s.cpu.gpr s1.cpu.gpr
  vec    : s1.cpu.vec = s.cpu.vec
  pkru   : s1.cpu.pkru = s.cpu.pkru
  mapped : GuestMapped ver feat env HL m s1 policy
  loaded : CodeBuf.LoadedX64 feat s1 env.code.base img
  frame  : MemFrame (StackBelow env hi) s.proc.mm.mem s1.proc.mm.mem

/-- `rax := r[src] + disp`, from the register or the frame header. -/
theorem addr_run {X : Act} {src : Sbpf.Reg} {disp : Int32} {e : Addr} {k o : Nat} {g : Gprs}
    {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {s1 : State}
    (hsrc : src.toNat < 11)
    (h : Run X s1 ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o [])
    (hX : ActOk prof.feat X)
    (c : CodeK prof.feat X (Addr.add e k) (addrInsns src disp).flatten)
    (hreg : ∀ h : src.toNat < 10, g.get (hostReg ⟨src.toNat, h⟩) = (st.vm.getReg src).toBitVec)
    (h10 : rd64 mem (Addr.add X.stack.base (o + 32)) = (st.vm.getReg 10).toBitVec)
    (hin : o + 40 ≤ X.stack.len) :
    ExecReach prof s1 (fun s2 => ∃ g' cf' zf',
      Run X s2 ⟨Addr.add e (k + (addrInsns src disp).flatten.length), g', mem, vec, cf', zf'⟩ o [] ∧
      g'.get rax = (guestAddr st src disp).toBitVec ∧ Keep [rax] g g') := by
  have hva : (guestAddr st src disp).toBitVec =
      (st.vm.getReg src).toBitVec + disp.toBitVec.signExtend 64 := by
    unfold guestAddr; rw [UInt64.toBitVec_add, sext32To64_toBitVec]
  have h0 : (disp == 0) = true → disp.toBitVec.signExtend 64 = 0#64 := fun hz => by
    rw [beq_iff_eq.mp hz]; decide
  have hrsp : ∀ (x : BitVec 64), (g.set rax x).get rsp = g.get rsp := fun x =>
    gprs_get_set_ne _ (by decide) _
  unfold addrInsns at c ⊢
  by_cases hlt : src.toNat < 10
  · simp only [hlt, ↓reduceIte] at c ⊢
    have hr : g.get (hostRegOf src) = (st.vm.getReg src).toBitVec := by
      unfold hostRegOf; simp only [hlt, ↓reduceDIte]; exact hreg hlt
    by_cases hz : (disp == 0) = true
    · simp only [hz, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil] at c ⊢
      refine ExecReach.of_steps ((Run.reg h (K.mov64rr h.is rax (hostRegOf src) _ (h.code c) rfl)
        (hrsp _)).mono fun s2 h2 => ⟨_, _, _, h2, ?_, keep_set _ _ _⟩)
      rw [gprs_get_set_self, hr, hva, h0 hz, BitVec.add_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
        List.append_nil] at c ⊢
      refine ExecReach.of_steps ((Run.reg h (K.lea64 h.is rax (hostRegOf src) disp _ (h.code c) rfl)
        (hrsp _)).mono fun s2 h2 => ⟨_, _, _, h2, ?_, keep_set _ _ _⟩)
      rw [gprs_get_set_self, hr, hva]
  · have hs : src = 10 := UInt8.toNat_inj.mp (by show src.toNat = 10; omega)
    subst hs
    simp only [show ¬ (10 : Sbpf.Reg).toNat < 10 by decide, ↓reduceIte] at c ⊢
    have load : ∀ (c1 : CodeK prof.feat X (Addr.add e k) (mov64rm rax rsp frameOffGuestR10)),
        ExecSteps prof 1 s1 (fun s2 => Run X s2 ⟨Addr.add e
          (k + (mov64rm rax rsp frameOffGuestR10).length), g.set rax (st.vm.getReg 10).toBitVec,
          mem, vec, cf, zf⟩ o []) := fun c1 =>
      Run.load64 h rax rsp frameOffGuestR10 _ X.stack (o + 32) _ c1 hX.read (by omega)
        (ea_off h.sp sext_i32_32) h10 rfl (hrsp _)
    by_cases hz : (disp == 0) = true
    · simp only [hz, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil] at c ⊢
      refine ExecReach.of_steps ((load c).mono fun s2 h2 => ⟨_, _, _, h2, ?_, keep_set _ _ _⟩)
      rw [gprs_get_set_self, hva, h0 hz, BitVec.add_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil,
        List.append_nil] at c ⊢
      have c1 : CodeK prof.feat X (Addr.add e k) (mov64rm rax rsp frameOffGuestR10) :=
        ⟨c.1.append_left, fun i hi => c.2 i (by rw [List.length_append]; omega)⟩
      have c2 : CodeK prof.feat X
          (Addr.add e (k + (mov64rm rax rsp frameOffGuestR10).length)) (lea64Disp rax rax disp) := by
        rw [← addr_add_add]
        refine ⟨c.1.append_right, fun i hi => ?_⟩
        rw [addr_add_add]
        exact c.2 _ (by rw [List.length_append]; omega)
      refine ExecReach.trans (ExecReach.of_steps (load c1)) fun s2 h2 => ?_
      refine ExecReach.of_steps ((Run.reg h2 (K.lea64 h2.is rax rax disp _ (h2.code c2) rfl)
        (gprs_get_set_ne _ (by decide) _)).mono fun s3 h3 => ?_)
      rw [Nat.add_assoc, ← List.length_append] at h3
      refine ⟨_, _, _, h3, ?_, (keep_set _ _ _).trans (keep_set _ _ _)⟩
      rw [gprs_get_set_self, gprs_get_set_self, hva]

/-- **From the block to the helper.** -/
theorem site_call {policy : HostLayout → GuestMem → Prop} {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off H T F : Nat} {n : Int} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg prof.feat env HL L top st s policy) (hrel : X64Boundary s st n)
    (hhi : s.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi) (hle : hi ≤ top)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base img) (hlen : img.size ≤ env.code.len)
    (hsz : img.size < 2 ^ 31) (hT : T < img.size)
    (S : SiteAt img off H T F (headBytes w src disp) tail) :
    ExecReach prof s (fun u => AtHelper prof.feat ver env HL st.vm.mem hi T (off + H + 5) w
      (guestAddr st src disp) img s u policy) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 16 := ⟨hi - 16, by unfold helperRoom at hroom; omega⟩
  have henv := hI.env_ok
  have hp := hI.inv.proc
  have htop := hI.topIn
  have hcs := henv.stack_canon
  have hX : ActOk prof.feat ⟨s, StackBelow env (lo + 16), env.stack⟩ :=
    ⟨hcs, henv.stack_read, henv.stack_write⟩
  have code : ∀ {k : Nat} {bs : List Byte}, X64BytesAt img k (bs.map byteToU8) →
      CodeK prof.feat ⟨s, StackBelow env (lo + 16), env.stack⟩ (Addr.add env.code.base k) bs :=
    fun h => codeK_img henv (by omega) hload hlen h
  have hcall : X64BytesAt img (off + H) ((callRel32 (relDisp (off + H + 5) T)).map byteToU8) := by
    have e : (callRel32 (relDisp (off + H + 5) T)).map byteToU8 =
        [0xE8] ++ CodeBuf.i32LEBytes (relDisp (off + H + 5) T) := by
      rw [← le32i_map_byteToU8_eq]; rfl
    rw [e]; exact S.call
  have hbnd := hcall.1
  have hHlen := S.len
  unfold headBytes at hHlen
  rw [List.length_append, List.length_append] at hHlen
  have hsplit := x64BytesAt_split (xs := (addrInsns src disp).flatten) S.head
  have hsplit2 := x64BytesAt_split (xs := mov32ri rcx w.bytes.toUInt32) hsplit.2
  have h0 : Run ⟨s, StackBelow env (lo + 16), env.stack⟩ s ⟨Addr.add env.code.base off, s.cpu.gpr,
      s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ (lo + 16) [] :=
    Run.resume hrel.1.1 hp.ac hp.shstk henv.noalias hrip hhi (by simp only [List.length_nil]; omega)
      (fun i hi => absurd hi (by simp))
  have hr10 : rd64 s.proc.mm.mem (Addr.add env.stack.base (lo + 16 + 32)) =
      (st.vm.getReg 10).toBitVec := by
    rw [← addr_add_add, ← hhi]; exact hI.inv.header.r10
  have hctx : rd64 s.proc.mm.mem (Addr.add env.stack.base (lo + 16 + 8)) = env.ctx := by
    rw [← addr_add_add, ← hhi, hI.ctx]; exact hI.inv.header.ctx
  refine ExecReach.trans (addr_run (st := st) hsrc h0 hX (code hsplit.1)
    (fun h => by
      rw [boundaryReg hrel]
      exact congrArg (fun x => (st.vm.getReg x).toBitVec) (UInt8.toNat_inj.mp (by
        rw [fin10_toUInt8_toNat]))) hr10 (by show lo + 16 + 40 ≤ env.stack.len; omega)) ?_
  rintro s1 ⟨g1, cf1, zf1, h1, hrax, hk1⟩
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h1 (X64Adequacy.KX.mov32ri h1.is rcx
    w.bytes.toUInt32 _ (h1.code (code hsplit2.1)) rfl) (gprs_get_set_ne _ (by decide) _))) ?_
  intro s2 h2
  refine ExecReach.trans (ExecReach.of_steps (Run.push (o := lo + 8) hX h2 rax (off + H)
    (code hsplit2.2) (stackBelow_push henv (by omega) (by omega)) (by omega))) ?_
  intro s3 h3
  have hTc : Addr.canonical prof.feat.la57 (Addr.add env.code.base T) = true := (hload T hT).1
  refine ExecReach.of_steps ((Run.pushed (o := lo) hX h3 (K.callRel32 h3.is (relDisp (off + H + 5) T)
    (off + H + 5) T env.stack lo (h3.code (code hcall)) (h3.perm hX.write) (by omega) h3.sp
    (relDisp_add _ (by rw [List.length_map, show (callRel32 (relDisp (off + H + 5) T)).length = 5 from rfl] at hbnd; omega) (by omega)) hTc)
    (stackBelow_push henv (by omega) (by omega))).mono fun s4 h4 => ?_)
  have hw32 : (w.bytes.toUInt32.toBitVec.setWidth 64) = BitVec.ofNat 64 w.bytes.toNat := by
    cases w <;> decide
  have hf := h4.frame
  have kept : ∀ o, lo + 16 ≤ o → o + 8 ≤ env.stack.len →
      rd64 s4.proc.mm.mem (Addr.add env.stack.base o) =
        rd64 s.proc.mm.mem (Addr.add env.stack.base o) := fun o h1 h2 => by
    rw [h4.is.mem]; exact hf.rd64 (stackBelow_above henv h1 h2)
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hle8 := X64StoreFaultGuest.memWidth_bytes_le w
  have henv4 : EnvOk prof.feat env s4 := MemFrame.envOk henv (by rw [h4.is.mem]; exact hf) h4.is.pkru
  have hretc : Addr.canonical prof.feat.la57 (Addr.add env.code.base (off + H + 5)) = true := by
    have := S.miss.1
    have hm : missBytes.length = 18 := by decide +kernel
    rw [List.length_map, hm] at this
    exact (hload (off + H + 5) (by omega)).1
  have w0 : rd64 s4.proc.mm.mem (Addr.add env.stack.base lo) =
      Addr.add env.code.base (off + H + 5) := by
    have := h4.words 0 (by simp)
    rw [h4.is.mem]; simpa using this
  have w1 : rd64 s4.proc.mm.mem (Addr.add env.stack.base (lo + 8)) =
      (guestAddr st src disp).toBitVec := by
    have := h4.words 1 (by simp)
    rw [h4.is.mem]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.mul_one] at this
    rw [this, gprs_get_set_ne _ (by decide)]; exact hrax
  exact
    { entry := by
        refine ⟨h4.is.tf, h4.is.ac, h4.is.df.trans hI.df, h4.is.shstk, ?_, ?_, ?_, ?_, ?_, hpos,
          by omega, ?_, henv4⟩
        · rw [h4.is.gpr, Nat.add_sub_cancel]; exact h4.sp
        · unfold helperRoom at hroom; omega
        · omega
        · rw [Nat.add_sub_cancel, show lo + 24 = lo + 16 + 8 by omega, kept _ (by omega) (by omega)]
          exact hctx
        · rw [h4.is.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
            gprs_get_set_self, hw32]
        · rw [Nat.add_sub_cancel, w0]; exact hretc
      rip := h4.is.rip
      raxV := by
        rw [h4.is.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
          gprs_get_set_ne _ (by decide)]; exact hrax
      retA := by rw [Nat.add_sub_cancel]; exact w0
      saved := by rw [show lo + 16 - 8 = lo + 8 by omega]; exact w1
      keep := by
        intro r hr
        have n1 : r ≠ rax := fun h => hr (by simp [h])
        have n2 : r ≠ rcx := fun h => hr (by simp [h])
        have n3 : r ≠ rsp := fun h => hr (by simp [h])
        rw [h4.is.gpr, gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ (Ne.symm n3),
          gprs_get_set_ne _ (Ne.symm n2)]
        exact hk1 r (fun h => n1 (List.mem_singleton.mp h))
      vec := h4.is.vec
      pkru := h4.is.pkru
      mapped := hI.mapped.frame henv h4.is.pkru (by rw [h4.is.mem]; exact hf.check)
        (fun a ha => by
          rw [h4.is.mem]
          refine hf.read a fun hs => ?_
          have := (mappedBytes_not_scratch hI.mapped henv ha).2.2
          unfold StackBelow at hs
          omega)
      loaded := by
        intro i hi
        obtain ⟨g1, g2, g3⟩ := hload i hi
        refine ⟨g1, by rw [h4.is.pkru, h4.is.mem, hf.check]; exact g2, ?_⟩
        rw [h4.is.mem, hf.read _ (by
          have := stackBelow_other henv henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
            (hi := lo + 16) (o := i) (n := 1) (by omega) (by omega) 0 (by decide)
          rwa [addr_add_add, Nat.add_zero] at this)]
        exact g3
      frame := by rw [h4.is.mem]; exact hf }

/-- What the block sees when the helper is back: the state `s'` with `rsp` one word below the
    block's, the result in `rax`, `rcx` unchanged since the call, and every register the block
    owns as in `s`. -/
structure Back (feat : Features) (ver : Version) (cfg : AgaveConfig) (env : HostEnv)
    (HL' : HostLayout) (L : X64Site) (top hi off' : Nat) (st : PackedIrState) (img : ByteArray)
    (va : UInt64) (res : BitVec 64) (s s' : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  is     : Is s.cpu.pkru false s' ⟨Addr.add env.code.base off', s'.cpu.gpr, s'.proc.mm.mem,
             s'.cpu.vec, s'.cpu.rflags.cf, s'.cpu.rflags.zf⟩
  raxV   : s'.cpu.gpr.get rax = res
  rspV   : s'.cpu.gpr.get rsp = Addr.add env.stack.base (hi - 8)
  keep   : Keep [rax, rcx, rsp] s.cpu.gpr s'.cpu.gpr
  saved  : rd64 s'.proc.mm.mem (Addr.add env.stack.base (hi - 8)) = va.toBitVec
  frames : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
             a.toNat < env.stack.base.toNat + top + 272 → ¬ TableBytes env top a →
             s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a
  loaded : CodeBuf.LoadedX64 feat s' env.code.base img
  env_ok : EnvOk feat env s'
  flat   : HL'.flatPtr = L.arena.regionPtr
  serv   : HL'.Servable feat env st.vm.mem s'
  mapped : GuestMapped ver feat env HL' st.vm.mem s' policy
  tables : TablesHold ver cfg env top s'.proc.mm.mem
  tramp  : TrampOk feat env s'.proc.mm.mem
  codeR  : X86SpanPerm feat s' env.code .read

theorem back_of_returned {policy : HostLayout → GuestMem → Prop} {HL' : HostLayout} {T ret : Nat} {w : MemWidth} {va : UInt64}
    {res : BitVec 64} {s1 s' : State}
    (hI : MemInv ver cfg prof.feat env HL L top st s policy) (hroom : helperRoom ≤ hi) (hle : hi ≤ top)
    (hlen : img.size ≤ env.code.len)
    (A : AtHelper prof.feat ver env HL st.vm.mem hi T ret w va img s s1 policy)
    (R : Returned prof.feat env (hi - 16) top s1 res s')
    (hflat : HL'.flatPtr = HL.flatPtr) (hserv : HL'.Servable prof.feat env st.vm.mem s')
    (hm : GuestMapped ver prof.feat env HL' st.vm.mem s' policy)
    (htab : TablesHold ver cfg env top s'.proc.mm.mem) :
    Back prof.feat ver cfg env HL' L top hi ret st img va res s s' policy := by
  have henv := hI.env_ok
  have htop := hI.topIn
  have hcs := henv.stack_canon
  unfold helperRoom at hroom
  have hbyte : ∀ a : Addr, env.stack.base.toNat + (hi - 16) ≤ a.toNat →
      a.toNat < env.stack.base.toNat + top + 272 → ¬ TableBytes env top a →
      s'.proc.mm.mem.readByte a = s1.proc.mm.mem.readByte a := fun a h1 h2 h3 =>
    R.frames a h1 (by omega) h3
  refine
    { is := ⟨R.rip.trans A.retA, rfl, rfl, rfl, rfl, rfl, R.tf, R.ac, R.df,
        R.pkru.trans A.pkru, R.shstk⟩
      raxV := R.rax
      rspV := by rw [R.rsp]; exact congrArg (Addr.add _) (by omega)
      keep := (A.keep.trans (R.keep.mono (fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact h.elim Or.inl (fun h => Or.inr (Or.inr h)))))
      saved := ?_
      frames := fun a h1 h2 h3 => (hbyte a (by omega) h2 h3).trans (A.frame.read a (by
        unfold StackBelow; omega))
      loaded := fun i hi => ?_
      env_ok := R.env_ok
      flat := hflat.trans hI.flat
      serv := hserv
      mapped := hm
      tables := htab
      tramp := R.tramp ?_
      codeR := fun i hi => ?_ }
  · rw [← A.saved]
    refine rd64_congr fun i hi' => hbyte _ ?_ ?_ ?_ <;>
      (try unfold TableBytes) <;> rw [addr_add_add, span_add_toNat hcs (by omega)] <;> omega
  · obtain ⟨g1, g2, g3⟩ := A.loaded i hi
    obtain ⟨k1, k2⟩ := R.code i (by omega)
    exact ⟨g1, by rw [R.pkru, k2]; exact g2, k1.trans g3⟩
  · have ht := hI.tramp
    have e : env.tramp s1.proc.mm.mem = env.tramp s.proc.mm.mem := by
      refine A.frame.rd64 fun i hi' => ?_
      have := stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack
        (hi := hi) (o := 0xB0) (n := 8) (by omega) (by show 0xB0 + 8 ≤ 0x918; omega) i hi'
      exact this
    exact ⟨by rw [e]; exact ht.ne, by rw [e]; exact ht.canon, by rw [e]; exact ht.out⟩
  · obtain ⟨g1, g2⟩ := spanPerm_frame A.pkru A.frame.check hI.codeR i hi
    exact ⟨g1, by rw [R.pkru, (R.code i hi).2]; exact g2⟩

/-- The block invariant holds again once `rsp` is back. -/
theorem Back.memInv {policy : HostLayout → GuestMem → Prop} {HL' : HostLayout} {off' : Nat} {va : UInt64} {res : BitVec 64} {s' t : State}
    (hI : MemInv ver cfg prof.feat env HL L top st s policy)
    (hhi : s.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hle : hi ≤ top)
    (B : Back prof.feat ver cfg env HL' L top hi off' st img va res s s' policy)
    (hrsp : t.cpu.gpr.get rsp = Addr.add env.stack.base hi)
    (hrbp : t.cpu.gpr.get rbp = s'.cpu.gpr.get rbp)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false)
    (hss : t.thread.shstk = none)
    (henv : EnvOk prof.feat env t) (hpk : t.cpu.pkru = s'.cpu.pkru)
    (hchk : ∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
      t.proc.mm.mem.check feat pk acc a = s'.proc.mm.mem.check feat pk acc a)
    (hread : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
      a.toNat < env.stack.base.toNat + top + 272 →
      t.proc.mm.mem.readByte a = s'.proc.mm.mem.readByte a)
    (hm : GuestMapped ver prof.feat env HL' st.vm.mem t policy)
    (htab : TablesHold ver cfg env top t.proc.mm.mem)
    (htr : TrampOk prof.feat env t.proc.mm.mem) :
    MemInv ver cfg prof.feat env HL' L top st t policy := by
  have hcs := hI.env_ok.stack_canon
  have htop := hI.topIn
  refine hI.rebuild (hrsp.trans hhi.symm) (hrbp.trans (B.keep rbp (by decide))) hac hdf hss henv rfl
    rfl (fun a h1 h2 h3 => ?_) (spanPerm_frame hpk hchk B.codeR) (fun _ => ⟨rfl, rfl⟩) B.flat
    (B.serv.frame hpk hchk (fun _ => rfl) rfl) hm htab htr
  rw [hhi, span_add_toNat hcs (by omega)] at h1
  exact (hread a h1 h2).trans (B.frames a h1 h2 h3)

/-- **Landing of a translated access**: `test; jne; add rsp, 8`. The block state is back, with the
    pointer in `rax`. -/
theorem site_hit {policy : HostLayout → GuestMem → Prop} {HL' : HostLayout} {off H T F : Nat} {n : Int} {hd tail : List Byte} {va : UInt64}
    {res : BitVec 64} {s' : State}
    (hI : MemInv ver cfg prof.feat env HL L top st s policy) (hrel : X64Boundary s st n)
    (hhi : s.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi) (hle : hi ≤ top)
    (S : SiteAt img off H T F hd tail)
    (B : Back prof.feat ver cfg env HL' L top hi (off + H + 5) st img va res s s' policy) (hres : res ≠ 0) :
    ExecReach prof s' (fun t => MemInv ver cfg prof.feat env HL' L top st t policy ∧ X64Boundary t st n ∧
      X64At prof.feat env.code.base img (off + H + 28 + (alu64ri32 .add rsp 8).length) t ∧
      t.cpu.gpr.get rax = res ∧ t.proc.mm.mem = s'.proc.mm.mem ∧ t.cpu.pkru = s'.cpu.pkru ∧
      t.cpu.vec = s'.cpu.vec ∧ Keep [rax, rcx] s.cpu.gpr t.cpu.gpr) := by
  have hcs := hI.env_ok.stack_canon
  have htop := hI.topIn
  unfold helperRoom at hroom
  have code : ∀ {k : Nat} {bs : List Byte} {t : State}, X64BytesAt img k (bs.map byteToU8) →
      t.proc.mm.mem = s'.proc.mm.mem → t.cpu.pkru = s'.cpu.pkru →
      BytesAt prof.feat t (Addr.add env.code.base k) bs := fun h h1 h2 =>
    (bytesAt_of_sliceAt_x64 B.loaded h).of_same_mem_pkru h1 h2
  have hm18 : missBytes.length = 18 := by decide +kernel
  have m1 := x64BytesAt_split (xs := test64rr rax rax) S.miss
  have m2 := x64BytesAt_split (xs := jccRel8 .ne 18) m1.2
  have d1 := x64BytesAt_split (xs := alu64ri32 .add rsp 8) S.hit
  have hpk := B.is.pkru
  have hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (off + H + 28)) = true := by
    have := d1.1.1
    have hl : 0 < (alu64ri32 .add rsp 8).length := by decide +kernel
    rw [List.length_map] at this
    exact (B.loaded (off + H + 28) (by omega)).1
  refine ExecReach.trans (ExecReach.of_steps (K.test64rr B.is rax rax (off + H + 5 + 3)
    (code m1.1 rfl rfl))) fun s2 h2 => ?_
  have hz : (s'.cpu.gpr.get rax &&& s'.cpu.gpr.get rax == 0) = false := by
    rw [B.raxV, BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hres
  refine ExecReach.trans (ExecReach.of_steps (K.jcc8_taken h2 .ne 18 (off + H + 5 + 3 + 2)
    (off + H + 28) (code m2.1 h2.mem (h2.pkru.trans hpk.symm)) rfl (cc_ne_t hz)
    (tgt_fwd _ _ 18 _ (by decide +kernel)) hcan)) fun s3 h3 => ?_
  refine ExecReach.of_steps ((K.add64ri h3 rsp 8 _ (code d1.1 h3.mem (h3.pkru.trans hpk.symm))
    rfl).mono fun t ht => ?_)
  have hg : ∀ r, r ≠ rsp → t.cpu.gpr.get r = s'.cpu.gpr.get r := fun r hr => by
    rw [ht.gpr]; exact gprs_get_set_ne _ (Ne.symm hr) _
  have hsp : t.cpu.gpr.get rsp = Addr.add env.stack.base hi := by
    rw [ht.gpr, gprs_get_set_self, B.rspV, sext_i32_8]
    show Addr.add (Addr.add _ _) 8 = _
    rw [addr_add_add]; exact congrArg (Addr.add _) (by omega)
  have hpk' : t.cpu.pkru = s'.cpu.pkru := ht.pkru.trans hpk.symm
  have hkeep : Keep [rax, rcx] s.cpu.gpr t.cpu.gpr := fun r hr => by
    by_cases h : r = rsp
    · subst h; rw [hsp, hhi]
    · rw [hg r h]; exact B.keep r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2, h⟩)
  refine ⟨B.memInv (t := t) hI hhi hle hsp (hg _ (by decide)) ht.ac ht.df
    ht.shstk (envOk_of_sameMem B.env_ok ht.mem hpk') hpk' (fun _ _ _ _ => by rw [ht.mem]) (fun a _ _ => by rw [ht.mem])
    (B.mapped.frame B.env_ok hpk' (fun _ _ _ _ => by rw [ht.mem]) (fun _ _ => by rw [ht.mem]))
    (by rw [ht.mem]; exact B.tables) (by rw [ht.mem]; exact B.tramp), ?_,
    ⟨ht.rip, loadedX64_of_same_mem_pkru B.loaded ht.mem hpk'⟩, (hg _ (by decide)).trans B.raxV,
    ht.mem, hpk', ht.vec, hkeep⟩
  refine ⟨⟨ht.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩
  · rw [hkeep _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨X64IsaLemmas.hostReg_ne_rax i, X64IsaLemmas.hostReg_ne_rcx i⟩)]
    exact hrel.1.2.2 i
  · rw [hkeep x64Cu (by decide)]; exact hrel.2

/-- **The miss path**: `test; jne; pop rax; mov rcx, [rsp + 8]; mov [rcx + 0xF8], rax; jmp`. The
    host stands at the fault stub with the block state back and the faulting address in
    `ctx.fault_vaddr`. -/
theorem site_miss {policy : HostLayout → GuestMem → Prop} {HL' : HostLayout} {off H T F : Nat} {n : Int} {hd tail : List Byte} {va : UInt64}
    {s' : State}
    (hI : MemInv ver cfg prof.feat env HL L top st s policy) (hrel : X64Boundary s st n)
    (hhi : s.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi) (hle : hi ≤ top)
    (hlen : img.size ≤ env.code.len) (hsz : img.size < 2 ^ 31) (hF : F < img.size)
    (S : SiteAt img off H T F hd tail)
    (B : Back prof.feat ver cfg env HL' L top hi (off + H + 5) st img va 0 s s' policy) :
    ExecReach prof s' (fun t => MemInv ver cfg prof.feat env HL' L top st t policy ∧ X64Boundary t st n ∧
      X64At prof.feat env.code.base img F t ∧ env.faultVaddr t.proc.mm.mem = va.toBitVec ∧
      t.cpu.vec = s'.cpu.vec ∧ Keep [rax, rcx] s.cpu.gpr t.cpu.gpr) := by
  have hcs := hI.env_ok.stack_canon
  have htop := hI.topIn
  unfold helperRoom at hroom
  have henv := B.env_ok
  have hcl : env.ctxSpan.len = 0x918 := rfl
  have code : ∀ {k : Nat} {bs : List Byte} {t : State}, X64BytesAt img k (bs.map byteToU8) →
      t.proc.mm.mem = s'.proc.mm.mem → t.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat t (Addr.add env.code.base k) bs := fun h h1 h2 =>
    (bytesAt_of_sliceAt_x64 B.loaded h).of_same_mem_pkru h1 (h2.trans B.is.pkru.symm)
  have hm18 : missBytes.length = 18 := by decide +kernel
  have m1 := x64BytesAt_split (xs := test64rr rax rax) S.miss
  have m2 := x64BytesAt_split (xs := jccRel8 .ne 18) m1.2
  have m3 := x64BytesAt_split (xs := pop64 rax) m2.2
  have m4 := x64BytesAt_split (xs := mov64rm rcx rsp frameOffCtx) m3.2
  have l1 : (test64rr rax rax).length = 3 := by decide +kernel
  have l2 : (jccRel8 .ne 18).length = 2 := by decide +kernel
  have l3 : (pop64 rax).length = 1 := by decide +kernel
  have l4 : (mov64rm rcx rsp frameOffCtx).length = 5 := by decide +kernel
  have l5 : (mov64mr rcx ctxOffFaultVaddr rax).length = 7 := by decide +kernel
  rw [l1] at m1 m2 m3 m4
  rw [l2] at m2 m3 m4
  rw [l3] at m3 m4
  rw [l4] at m4
  have hjmp : X64BytesAt img (off + H + 23) ((jmpRel32 (relDisp (off + H + 28) F)).map byteToU8) := by
    have e : (jmpRel32 (relDisp (off + H + 28) F)).map byteToU8 =
        [0xE9] ++ CodeBuf.i32LEBytes (relDisp (off + H + 28) F) := by
      rw [← le32i_map_byteToU8_eq]; rfl
    rw [e]; exact S.jmp
  have hbnd := S.hit.1
  have hctxW : rd64 s'.proc.mm.mem (Addr.add env.stack.base (hi + 8)) = env.ctx := by
    have e : rd64 s'.proc.mm.mem (Addr.add env.stack.base (hi + 8)) =
        rd64 s.proc.mm.mem (Addr.add env.stack.base (hi + 8)) :=
      rd64_congr fun i hi' => by
        rw [addr_add_add]
        exact B.frames _ (by rw [span_add_toNat hcs (by omega)]; omega)
          (by rw [span_add_toNat hcs (by omega)]; omega)
          (by unfold TableBytes; rw [span_add_toNat hcs (by omega)]; omega)
    rw [e, ← addr_add_add, ← hhi, hI.ctx]; exact hI.inv.header.ctx
  have perm : ∀ {t : State} {sp : HostSpan} {acc : Access}, t.proc.mm.mem = s'.proc.mm.mem →
      t.cpu.pkru = s.cpu.pkru → X86SpanPerm prof.feat s' sp acc → X86SpanPerm prof.feat t sp acc :=
    fun h1 h2 h => spanPerm_frame (h2.trans B.is.pkru.symm) (fun _ _ _ _ => by rw [h1]) h
  refine ExecReach.trans (ExecReach.of_steps (K.test64rr B.is rax rax (off + H + 5 + 3)
    (code m1.1 rfl B.is.pkru))) fun s2 h2 => ?_
  have hz : (s'.cpu.gpr.get rax &&& s'.cpu.gpr.get rax == 0) = true := by rw [B.raxV]; rfl
  refine ExecReach.trans (ExecReach.of_steps (K.jcc8_fall h2 .ne 18 (off + H + 5 + 3 + 2)
    (code m2.1 h2.mem h2.pkru) rfl (cc_ne_f hz))) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (K.pop64 h3 rax (off + H + 5 + 3 + 2 + 1) env.stack (hi - 8)
    (code m3.1 h3.mem h3.pkru) (perm h3.mem h3.pkru henv.stack_read) (by omega) B.rspV
    (by rw [l3]))) fun s4 h4 => ?_
  have hsp4 : hi - 8 + 8 = hi := by omega
  rw [hsp4, B.saved] at h4
  refine ExecReach.trans (ExecReach.of_steps (K.mov64rm h4 rcx rsp frameOffCtx
    (off + H + 5 + 3 + 2 + 1 + 5) env.stack (hi + 8) (code m4.1 h4.mem h4.pkru)
    (perm h4.mem h4.pkru henv.stack_read) (by omega)
    (ea_off (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) sext_i32_8)
    (by rw [l4]))) fun s5 h5 => ?_
  rw [hctxW] at h5
  refine ExecReach.trans (ExecReach.of_steps (K.mov64mr h5 rcx ctxOffFaultVaddr rax
    (off + H + 5 + 3 + 2 + 1 + 5 + 7) env.ctxSpan 0xF8 (code m4.2 h5.mem h5.pkru)
    (perm h5.mem h5.pkru henv.ctx_write) (by rw [hcl]; decide)
    (ea_base (gprs_get_set_self _ _ _) sext_i32_0xF8) (by rw [l5]))) fun s6 h6 => ?_
  have hrax6 : ((((s'.cpu.gpr.set rsp (Addr.add env.stack.base hi)).set rax va.toBitVec).set rcx
      env.ctx).get rax) = va.toBitVec := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  rw [hrax6] at h6
  -- the write: `ctx.fault_vaddr`
  have hw : X64StoreFaultGuest.WroteIn s' s6 env.ctxSpan 0xF8 (toBytesLE va.toBitVec 8) :=
    ⟨h6.mem, h6.pkru.trans B.is.pkru.symm, by rw [zellicX86_toBytesLE_length, hcl]; decide⟩
  have hload6 : CodeBuf.LoadedX64 prof.feat s6 env.code.base img := by
    intro i hi'
    obtain ⟨g1, g2, g3⟩ := B.loaded i hi'
    refine ⟨g1, by rw [hw.pkru, hw.check henv.noalias]; exact g2, ?_⟩
    rw [hw.other henv.noalias henv.ctx_canon henv.code_canon henv.ctx_code i (by omega)]
    exact g3
  have hcanF : Addr.canonical prof.feat.la57 (Addr.add env.code.base F) = true := (B.loaded F hF).1
  have e23 : off + H + 5 + 3 + 2 + 1 + 5 + 7 = off + H + 23 := by omega
  rw [e23] at h6
  refine ExecReach.of_steps ((K.jmp32 h6 (relDisp (off + H + 28) F) (off + H + 28) F
    (bytesAt_of_sliceAt_x64 hload6 hjmp) (relDisp_add _ (by omega) (by omega)) hcanF (by omega)).mono fun t ht => ?_)
  have hw' : X64StoreFaultGuest.WroteIn s' t env.ctxSpan 0xF8 (toBytesLE va.toBitVec 8) :=
    ⟨ht.mem, ht.pkru.trans B.is.pkru.symm, by rw [zellicX86_toBytesLE_length, hcl]; decide⟩
  have hg : ∀ r, r ≠ rsp → r ≠ rax → r ≠ rcx → t.cpu.gpr.get r = s'.cpu.gpr.get r :=
    fun r n1 n2 n3 => by
      rw [ht.gpr, gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ (Ne.symm n2),
        gprs_get_set_ne _ (Ne.symm n1)]
  have hsp : t.cpu.gpr.get rsp = Addr.add env.stack.base hi := by
    rw [ht.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hkeep : Keep [rax, rcx] s.cpu.gpr t.cpu.gpr := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    by_cases h : r = rsp
    · subst h; rw [hsp, hhi]
    · rw [hg r h hr.1 hr.2]
      exact B.keep r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2, h⟩)
  have hstack : ∀ i, i < env.stack.len → t.proc.mm.mem.readByte (Addr.add env.stack.base i) =
      s'.proc.mm.mem.readByte (Addr.add env.stack.base i) := fun i hi' =>
    hw'.other henv.noalias henv.ctx_canon hcs henv.ctx_stack i hi'
  have hbyte : ∀ a : Addr, ¬ (env.ctx.toNat + 0xF8 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x100) →
      t.proc.mm.mem.readByte a = s'.proc.mm.mem.readByte a := by
    intro a ha
    rw [hw'.mem]
    refine x86_readByte_writeBytes_other _ _ _ _ henv.noalias (fun i hi' heq => ha ?_)
    rw [zellicX86_toBytesLE_length] at hi'
    have := span_add_toNat henv.ctx_canon (i := 0xF8 + i) (by show 0xF8 + i ≤ 0x918; omega)
    rw [heq, addr_add_add]
    change (Addr.add env.ctx (0xF8 + i)).toNat = env.ctx.toNat + (0xF8 + i) at this
    have g1 : env.ctx.toNat + 0xF8 ≤ (Addr.add env.ctx (0xF8 + i)).toNat := by rw [this]; omega
    have g2 : (Addr.add env.ctx (0xF8 + i)).toNat < env.ctx.toNat + 0x100 := by rw [this]; omega
    exact ⟨g1, g2⟩
  have hfield : ∀ o, o + 8 ≤ 0xF8 → env.field64 t.proc.mm.mem o = env.field64 s'.proc.mm.mem o := by
    intro o ho
    refine rd64_congr fun i hi' => hbyte _ ?_
    rw [addr_add_add]
    have := span_add_toNat henv.ctx_canon (i := o + i) (by show o + i ≤ 0x918; omega)
    change (Addr.add env.ctx (o + i)).toNat = env.ctx.toNat + (o + i) at this
    omega
  have htab : TablesHold ver cfg env top t.proc.mm.mem := by
    intro j hj
    rw [tblWords_congr ver cfg (fun k hk => hfield (8 * k) (by omega)) (fun _ => hfield _ (by decide)),
      ← B.tables j hj]
    refine rd64_congr fun i hi' => ?_
    rw [addr_add_add]; exact hstack _ (by omega)
  have htr : TrampOk prof.feat env t.proc.mm.mem := by
    have e : env.tramp t.proc.mm.mem = env.tramp s'.proc.mm.mem := hfield 0xB0 (by decide)
    exact ⟨by rw [e]; exact B.tramp.ne, by rw [e]; exact B.tramp.canon, by rw [e]; exact B.tramp.out⟩
  have hmap : GuestMapped ver prof.feat env HL' st.vm.mem t policy :=
    B.mapped.frame henv hw'.pkru (hw'.check henv.noalias) (fun a ha => hbyte a (fun h => by
      have := (mappedBytes_not_scratch B.mapped henv ha).2.1
      omega))
  refine ⟨B.memInv (t := t) hI hhi hle hsp (hg _ (by decide) (by decide) (by decide)) ht.ac ht.df ht.shstk (hw'.envOk henv) hw'.pkru (hw'.check henv.noalias) (fun a h1 h2 => ?_) hmap htab htr, ?_,
    ⟨ht.rip, loadedX64_of_same_mem_pkru hload6 (ht.mem.trans h6.mem.symm) (ht.pkru.trans h6.pkru.symm)⟩,
    ?_, ht.vec, hkeep⟩
  · have ea : a = Addr.add env.stack.base (a.toNat - env.stack.base.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [span_add_toNat hcs (by omega)]; omega)
    rw [ea]; exact hstack _ (by omega)
  · refine ⟨⟨ht.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩
    · rw [hkeep _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨X64IsaLemmas.hostReg_ne_rax i, X64IsaLemmas.hostReg_ne_rcx i⟩)]
      exact hrel.1.2.2 i
    · rw [hkeep x64Cu (by decide)]; exact hrel.2
  · show rd64 t.proc.mm.mem (Addr.add env.ctx 0xF8) = _
    rw [ht.mem]
    exact rd64_wr64_same henv.noalias (by
        have := span_add_toNat henv.ctx_canon (i := 0xF8) (by rw [hcl]; decide)
        change (Addr.add env.ctx 0xF8).toNat = env.ctx.toNat + 0xF8 at this
        have h2 := henv.ctx_canon
        unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at h2
        dsimp only at h2
        show (Addr.add env.ctx 0xF8).toNat + 8 ≤ _
        omega)
      (mapped_of_spanPerm henv.ctx_write (by rw [hcl]; decide))

end Exec

#trjitt_verify_axioms relDisp_add
#trjitt_verify_axioms codeK_img
#trjitt_verify_axioms x64BytesAt_split
#trjitt_verify_axioms addr_run
#trjitt_verify_axioms site_call
#trjitt_verify_axioms back_of_returned
#trjitt_verify_axioms Back.memInv
#trjitt_verify_axioms site_hit
#trjitt_verify_axioms site_miss

end Trjitt.Backend.X64SlowExec
