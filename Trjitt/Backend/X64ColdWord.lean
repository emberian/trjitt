import Trjitt.Backend.X64ColdPlace

/-!
# The remaining words of the cold stepper: dispatch, no-op, `lddw` and byte order

`mem_dispatch` takes the host to the body of a tag of the last group. The bodies that touch no guest memory
are run here.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- `mov r64, [base + disp]` of eight image bytes. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.loadImg64 {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat}
    {c : Bool} {s0 s : State} {k : Nat} {g : Gprs} {F : List Fact} (z : RunIn prof a img hi s0)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) (h : CS a lo hi c s0 k g F s) (dst base : X64Reg) (disp : Int32)
    (o : Nat) (v : BitVec 64) (hv : CodeBuf.SliceAt img o ((toBytesLE v 8).map byteToU8))
    (hea : g.get base + disp.toBitVec.signExtend 64 = a.codeBase.add o)
    (hc : CodeBuf.SliceAt img k ((mov64rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov64rm dst base disp).length) (g.set dst v) F) := by
  have hb := readBytes_image (h.env z) hv
  rw [zellicX86_toBytesLE_length] at hb
  have hin : o + 8 ≤ a.codeLen := by
    have := hv.1; have := z.env.imgFits
    rw [List.length_map, zellicX86_toBytesLE_length] at *; omega
  refine h.reg fun mem _ _ _ is => (K.mov64rm is dst base disp _ a.codeSpan o (h.code z hc)
    (codeR_run hR h) hin hea rfl).mono fun _ h' => ?_
  have e : X64HostOracle.rd64 mem (Addr.add a.codeSpan.base o) = v := by
    show ofBytesLE 64 (readBytes mem (a.codeBase.add o) 8) = v
    rw [is.mem] at hb
    rw [hb]; exact zellicX86_ofBytesLE_toBytesLE_64 v
  rw [e] at h'; exact ⟨_, _, _, h'⟩

/-- Try a table, then go on. -/
def look (tab : List (UInt8 × List Item)) (done : UInt32) (t : UInt8) (r : Option (List Item × UInt32)) :
    Option (List Item × UInt32) :=
  match tab.find? (fun x => x.1 == t) with
  | some x => some (x.2, done)
  | none => r

/-- The body of a tag of the last group, and where it goes on. -/
def memFind (loop store next avL avS tl ts : UInt32) (t : UInt8) : Option (List Item × UInt32) :=
  look tabMemA next t (look tabMemB loop t (look tabEnd1 store t (look [(coldOpcLe64, [])] next t
    (look tabEnd2 store t (look (tabLd avL tl) store t (look (tabSt avS ts) next t none))))))

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-- At the body of a case. -/
def AtBody (a : X64Abi) (img : ByteArray) (lo hi : Nat) (c : Bool) (s0 : State) (off : UInt32 → Nat) (g : Gprs)
    (F : List Fact) (x : List Item × UInt32) (s' : State) : Prop :=
  ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (x.1 ++ [jm x.2])

theorem look_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {t : UInt8} {done : UInt32}
    {tab : List (UInt8 × List Item)} {x : List Item × UInt32} {r : Option (List Item × UInt32)}
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hc : LAt img off n k (casesL n done m tab))
    (hend : k + codeLen (casesL n done m tab) < img.size) (hf : look tab done t r = some x)
    (rest : ∀ s1, CS a lo hi c s0 (k + codeLen (casesL n done m tab)) g F s1 → r = some x →
      ExecReach prof s1 (AtBody a img lo hi c s0 off g F x)) :
    ExecReach prof s (AtBody a img lo hi c s0 off g F x) := by
  unfold look at hf
  have := cases_run z hg tab m h hc hend
  cases ht : tab.find? (fun x => x.1 == t) with
  | some y =>
    rw [ht] at this hf
    cases hf
    exact this
  | none =>
    rw [ht] at this hf
    exact ExecReach.trans this fun s1 h1 => rest s1 h1 hf

theorem mem_dispatch (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat}
    {loop store next avL avS tl ts : UInt32} {t : UInt8} {x : List Item × UInt32}
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hc : LAt img off n k (memL n m loop store next avL avS tl ts))
    (hend : k + codeLen (memL n m loop store next avL avS tl ts) < img.size)
    (hf : memFind loop store next avL avS tl ts t = some x) :
    ExecReach prof s (AtBody a img lo hi c s0 off g F x) := by
  unfold memL at hc hend
  simp only [codeLen_append] at hend
  obtain ⟨hc, c7⟩ := lat_append.mp hc
  obtain ⟨hc, c6⟩ := lat_append.mp hc
  obtain ⟨hc, c5⟩ := lat_append.mp hc
  obtain ⟨hc, c4⟩ := lat_append.mp hc
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 c4 c5 c6 c7 hend
  unfold memFind at hf
  refine look_run z h hg c1 (by omega) hf fun s1 h1 hf => ?_
  refine look_run z h1 hg c2 (by omega) hf fun s2 h2 hf => ?_
  refine look_run z h2 hg c3 (by omega) hf fun s3 h3 hf => ?_
  refine look_run z h3 hg c4 (by omega) hf fun s4 h4 hf => ?_
  refine look_run z h4 hg c5 (by omega) hf fun s5 h5 hf => ?_
  refine look_run z h5 hg c6 (by omega) hf fun s6 h6 hf => ?_
  exact look_run z h6 hg c7 (by omega) hf fun s7 h7 hf => by cases hf

/-- **To the body of a word of the last group**, from behind the meter. -/
theorem mem_body (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    {n q pc k0 kD : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat}
    (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) {m rf cu rd : BitVec 64} {R : Nat → UInt64} {f : Fields}
    {w : Nat} (hW : WordAt img w f) (h : CS a lo hi c s0 (off (lid n 3)) g F s) (L : LoopRegs a q g pc m rf cu rd)
    (hF : RegFacts R F) (hrdx : g.rdx = a.codeBase.add w) (h10 : g.r10 = BitVec.ofNat 64 f.opc.toNat)
    (hd : f.dst.toNat < 11) (hs : (f.opc &&& coldFlagReg) ≠ 0 → f.src.toNat < 11)
    (htag : 48 < (f.opc &&& coldOpcMask).toNat ∨ f.opc &&& coldOpcMask = coldOpcNop) {x : List Item × UInt32}
    (hf : memFind (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts (f.opc &&& coldOpcMask) = some x) :
    ExecReach prof s (fun s' => AtBody a img lo hi c s0 off (decoded g R f) F x s' ∧
      LoopRegs a q (decoded g R f) pc m rf cu rd) := by
  have room := C.room
  have i6 := C.inside 6 (by decide) (by decide)
  have i7 := C.inside 7 (by decide) (by decide)
  have i11 := C.inside 11 (by decide) (by decide)
  have i12 := C.inside 12 (by decide) (by decide)
  refine ExecReach.trans (decode_run z hR C.decode h hW hF hrdx L.rbx h10 hd hs) fun s1 h1 => ?_
  rw [← C.start] at h1
  have hrax : (decoded g R f).get rax = BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat := rfl
  have t21 : 21 < (f.opc &&& coldOpcMask).toNat := by
    rcases htag with h | h
    · omega
    · rw [h]; decide
  have t48 : 48 < (f.opc &&& coldOpcMask).toNat ∨ (f.opc &&& coldOpcMask).toNat < 33 := by
    rcases htag with h | h
    · exact Or.inl h
    · rw [h]; exact Or.inr (by decide)
  refine ExecReach.trans (alu64_pass z h1 t21 (x := R f.dst.toNat) (y := rhsOf R f) rfl rfl hrax C.alu64 (by omega)
    i7 i11 i12) fun s2 h2 => ?_
  refine ExecReach.trans (alu32_pass z h2 t48 (x := R f.dst.toNat) (y := rhsOf R f) rfl rfl hrax C.alu32 (by omega)
    i6 i11 i12) fun s3 h3 => ?_
  exact (mem_dispatch z h3 hrax C.mem room hf).mono fun s4 h4 =>
    ⟨h4, L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, L.rdi⟩

#trjitt_verify_axioms mem_body

/-! ## Bodies without guest memory -/

/-- An empty body: on to the next slot. -/
theorem nop_run (z : RunIn prof a img hi s0) {n q pc : Nat} {mid : Bool} (N : NextCode img off n mid)
    {m rf cu rd : BitVec 64} {R : Nat → UInt64} (h8 : off (lid n 8) < img.size)
    (h : AtBody a img lo hi c s0 off g F ([], lid n 8) s) (L : LoopRegs a q g pc m rf cu rd) (hF : RegFacts R F) :
    ExecReach prof s (AtNext a lo hi c s0 off n q (pc + 1) m rf cu rd R F) := by
  obtain ⟨kb, h, hc⟩ := h
  refine ExecReach.trans (ExecReach.of_steps (h.goto z h8 hc)) fun s1 h1 => ?_
  refine ExecReach.mono (next_run z N h1) fun s2 h2 => ⟨_, _, h2, ⟨L.rbx, L.rsp, ?_, L.r8, L.r9, L.r15, L.rdi⟩, hF,
    fun _ hf _ => hf⟩
  show g.rsi + 1#64 = _
  rw [L.rsi, succ_pc]

def iMovzx16w (prof : Profile) (d r : X64Reg) : RegInsn prof :=
  .set1 (movzx16_64 d r) d (fun g => ((g.get r).setWidth 16).setWidth 64)
    (fun s htf hb => (step_movzx16_64 prof s d r htf hb).mono fun _ h => h.base)

def iBswap64 (prof : Profile) (d : X64Reg) : RegInsn prof :=
  .set1 (bswap64 d) d (fun g => ZellicX86.bswap (g.get d)) (fun s htf hb => step_bswap64 prof s d htf hb)

def iBswap32 (prof : Profile) (d : X64Reg) : RegInsn prof :=
  .set1 (bswap32 d) d (fun g => (ZellicX86.bswap ((g.get d).setWidth 32)).setWidth 64)
    (fun s htf hb => step_bswap32 prof s d htf hb)

def iRor16 (prof : Profile) (d : X64Reg) : RegInsn prof :=
  .set1 (ror16imm d 8) d (fun g => ((g.get d &&& BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
      (((g.get d).setWidth 16).rotateRight 8).setWidth 64))
    (fun s htf hb => step_ror16_8 prof s d htf hb)

/-- Rotating the low half word and zero-extending it swaps its bytes. -/
theorem ror_swap16 (x : UInt64) :
    ((((x.toBitVec &&& BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((x.toBitVec.setWidth 16).rotateRight 8).setWidth 64).setWidth 16).setWidth 64) =
      (Sbpf.bswap16 x).toBitVec := by
  rw [bswap16_toBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hmhi : ∀ k : Fin 64, k.val < 16 → (BitVec.ofNat 64 0xFFFFFFFFFFFF0000).getLsbD k.val = false := by decide
  have hmff : ∀ k : Fin 16, (BitVec.ofNat 32 0xFFFF).getLsbD k.val = true := by decide
  have hmff_hi : ∀ k : Fin 64, ¬ (k.val < 16) → (BitVec.ofNat 32 0xFFFF).getLsbD k.val = false := by decide
  have hsw : ((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64).setWidth 16 = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj32 : j < 32 := by omega
    have hj64 : j < 64 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hj, hj32, hj64,
               decide_true, Bool.true_and, hmff ⟨j, hj⟩, Bool.and_true]
  by_cases h16 : i < 16
  · have hhi0 := hmhi ⟨i, hi⟩ h16
    simp only [h16, decide_true, Bool.true_and, hhi0, Bool.and_false, Bool.false_or, hsw]
  · have h0 := hmff_hi ⟨i, hi⟩ h16
    simp only [h16, decide_false, Bool.false_and, h0, Bool.and_false, Bool.false_or]
    exact (BitVec.getLsbD_of_ge _ _ (show 16 ≤ i by omega)).symm

/-- The conversions that compute. -/
def endSeq (prof : Profile) : EndianKind → List (RegInsn prof)
  | .le16 => [iMovzx16w prof r12 r12]
  | .le32 => [iMov32rr prof r12 r12]
  | .le64 => []
  | .be16 => [iRor16 prof r12, iMovzx16w prof r12 r12]
  | .be32 => [iBswap32 prof r12]
  | .be64 => [iBswap64 prof r12]

theorem endSeq_val (kd : EndianKind) (x : UInt64) (g : Gprs) (hx : g.get r12 = x.toBitVec) :
    (run (endSeq prof kd) g).get r12 = (evalEndian kd x).toBitVec := by
  cases kd <;> simp only [endSeq, run_cons, run_nil, iMovzx16w, iMov32rr, iBswap32, iBswap64, iRor16, set1, gprs_get_set_self,
    hx, evalEndian]
  · rw [UInt64.toBitVec_and]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    rw [show (0xFFFF : UInt64).toBitVec.toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · exact (zext32_bv x).symm
  · exact ror_swap16 x
  · exact (bswap32_toBitVec x).symm
  · exact (bswap64_toBitVec x).symm

theorem endSeq_ok (kd : EndianKind) (g : Gprs) : Pre (endSeq prof kd) g ∧ Within caseMask (endSeq prof kd) := by
  cases kd <;> first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨trivial, trivial⟩, in_r12, trivial⟩
    | exact ⟨⟨trivial, trivial, trivial⟩, in_r12, in_r12, trivial⟩

theorem endian_run (z : RunIn prof a img hi s0) (hc : c = true) {n q pc : Nat} {mid : Bool} (N : NextCode img off n mid)
    {m rf cu rd : BitVec 64} {R : Nat → UInt64} {d : Nat} (kd : EndianKind) (hd : d < 11)
    (h : AtBody a img lo hi c s0 off g F (insItems (endSeq prof kd), lid n 7) s) (L : LoopRegs a q g pc m rf cu rd)
    (h11 : g.r11 = BitVec.ofNat 64 d) (hv : g.r12 = (R d).toBitVec) (hF : RegFacts R F) :
    ExecReach prof s (AtNext a lo hi c s0 off n q (pc + 1) m rf cu rd (upd R d (evalEndian kd (R d))) F) := by
  obtain ⟨kb, h, hb⟩ := h
  obtain ⟨p1, p2⟩ := endSeq_ok (prof := prof) kd g
  refine ExecReach.trans (seq_out (dz := 0) (dv := 0) z h _ rfl p1 p2 (endSeq_val kd (R d) g hv) hb N.in7) ?_
  rintro s1 ⟨g1, h1, r1, kp⟩
  exact finish_run z hc N hd h1 (L.keep kp) ((kp r11 (by decide)).trans h11) r1 hF

/-- `lddw`: the literal is the word behind. -/
theorem lddw_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) (hc : c = true)
    {n q pc : Nat} {m rf cu rd : BitVec 64} {R : Nat → UInt64} {d w : Nat} {v : UInt64} (hd : d < 11)
    (h28 : off (lid n 28) < img.size)
    (h : AtBody a img lo hi c s0 off g F ([.ins (mov64rm r12 rdx 8), .ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0),
      .ins (mov64mr rdx 0 r12), .ins (alu64ri32 .add rsi 2)], lid n 28) s) (L : LoopRegs a q g pc m rf cu rd)
    (h11 : g.r11 = BitVec.ofNat 64 d) (hrdx : g.rdx = a.codeBase.add w)
    (hl : CodeBuf.SliceAt img (w + 8) ((toBytesLE v.toBitVec 8).map byteToU8)) (hF : RegFacts R F) :
    ExecReach prof s (AtNext a lo hi c s0 off n q (pc + 2) m rf cu rd (upd R d v) F) := by
  obtain ⟨kb, h, c1, c2, c3, c4, c5⟩ := h
  have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide
  krun h.loadImg64 z hR r12 rdx 8 (w + 8) _ hl (by rw [e8]; exact (congrArg (· + _) hrdx).trans (addr_add_add _ _ _)) c1 => s1 h1
  krun h1.leaSib z rdx rbx r11 ⟨3, by decide⟩ 0 (by decide) c2 => s2 h2
  have e3 : a.ctx + BitVec.ofNat 64 d * BitVec.ofNat 64 (2 ^ 3) + (0 : Int32).toBitVec.signExtend 64 = a.ctx.add (8 * d) :=
    ctx_reg d
  rw [L.rbx, h11, e3] at h2
  have h2' := h2.cast (F' := Off d F) rfl rfl fun f hf => (List.mem_filter.mp hf).1
  krun h2'.store z rdx 0 r12 (.ctx (8 * d)) (by show _ ≤ 2328; omega) ⟨hc, Or.inl (by omega)⟩ (clear_off d F)
    (add0 _) c3 => s3 h3
  krun h3.addri z rsi 2 c4 => s4 h4
  rw [two64, L.rsi] at h4
  refine ExecReach.of_steps ((h4.goto z h28 c5).mono fun s5 h5 => ⟨_, _, h5, ⟨rfl, L.rsp, ?_, L.r8, L.r9, L.r15, L.rdi⟩,
    regFacts_store hF d v, stable_store hd _ F⟩)
  exact (BitVec.ofNat_add _ _).symm

#trjitt_verify_axioms endian_run
#trjitt_verify_axioms lddw_run

end

end Trjitt.Backend.X64ColdSim
