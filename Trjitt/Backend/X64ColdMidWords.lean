import Trjitt.Backend.X64ColdMidJump
import Trjitt.Backend.X64ColdAluAll

/-!
# The unconditional branch of a mid-block run

The words that end a block have cases of their own behind the arithmetic and memory cases of the stepper's dispatch. `ja_mid` runs
the unconditional branch, up to the jump label.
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
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract)
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The dispatch cases of a mid-block run, behind the decoder at `kD`. -/
structure MidCases (img : ByteArray) (off : UInt32 → Nat) (n bias : Nat) (mc : X64ColdMidConfig) (tl ts : UInt32) (kD : Nat) : Prop where
  lat  : LAt img off n (kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) + codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) +
    codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts))
    (midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24) (lid n 25))
  room : kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) + codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) +
    codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts) +
    codeLen (midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24) (lid n 25)) < img.size
  in18 : off (lid n 18) < img.size

attribute [local irreducible] LAt

theorem midCases_of {img : ByteArray} {off : UInt32 → Nat} {n k kD : Nat} {pool tl ts epi : UInt32} {mc : X64ColdMidConfig} {dict bias : Nat}
    (h : LAt img off n k (coreL n pool tl ts epi (some mc) dict bias)) (hend : EndsIn img k (coreL n pool tl ts epi (some mc) dict bias))
    (hkD : kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length) : MidCases img off n bias mc tl ts kD := by
  have h18 : off (lid n 18) < img.size := by
    refine lab_lt h hend ?_
    have e : labs (jumpL n (midEnd (some mc) + 2) bias pool mc) = [some 18, some 19, some 17, none, none,
      some (midEnd (some mc) + 2), some (midEnd (some mc) + 2 + 1)] := by kernel_rfl
    unfold coreL
    exact mem_r (mem_l (mem_l (by rw [e]; simp)))
  have hlt := hend.lt
  unfold coreL at h hlt
  dsimp only at h hlt
  simp only [codeLen_append] at hlt
  obtain ⟨h, -⟩ := lat_append.mp h
  obtain ⟨h, -⟩ := lat_append.mp h
  obtain ⟨h, -⟩ := lat_append.mp h
  obtain ⟨h0, hm⟩ := lat_append.mp h
  obtain ⟨h0, -⟩ := lat_append.mp h0
  obtain ⟨h0, -⟩ := lat_append.mp h0
  obtain ⟨h0, -⟩ := lat_append.mp h0
  have e5 : ∃ X, headL n pool dict (some mc).isSome = X ++ [.lab 5, .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))] :=
    ⟨_, by unfold headL; rw [show [L.lab 4, .i (.ins (movsxd r13 r14)), .lab 5, .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))] =
      [L.lab 4, .i (.ins (movsxd r13 r14))] ++ [.lab 5, .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))] from rfl, ← List.append_assoc]⟩
  obtain ⟨X, eX⟩ := e5
  rw [eX] at h0
  obtain ⟨-, h5⟩ := lat_append.mp h0
  have p5 := (segl h5).1
  have eD : kD = k + codeLen (headL n pool dict (some mc).isSome) := by
    rw [hkD, p5, eX, codeLen_append]
    have : codeLen [L.lab 5, .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))] =
        (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length := by simp [codeLen, code, itemsLen, Item.len]
    omega
  simp only [codeLen_append] at hm
  refine ⟨?_, by omega, h18⟩
  rw [eD]
  have e : k + codeLen (headL n pool dict (some mc).isSome) + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) +
      codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) + codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts) =
      k + (codeLen (headL n pool dict (some mc).isSome) + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) +
      codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) + codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts)) := by omega
  rw [e]
  exact hm

section
variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi kD : Nat} {c : Bool} {s0 s : State} {g : Gprs} {F : List Fact}
  {off : UInt32 → Nat} {n bias : Nat} {mc : X64ColdMidConfig} {tl ts : UInt32}

/-- A tag of a block-ending word passes the arithmetic and memory cases. -/
theorem pass_mem (z : RunIn prof a img hi s0) {k : Nat} (h : CS a lo hi c s0 k g F s) {t : UInt8} (h1 : 21 < t.toNat) (h2 : t.toNat < 30)
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) {x1 x2 x3 av1 av2 : UInt32} (hc : LAt img off n k (memL n 70 x1 x2 x3 av1 av2 tl ts))
    (hend : k + codeLen (memL n 70 x1 x2 x3 av1 av2 tl ts) < img.size) :
    ExecReach prof s (CS a lo hi c s0 (k + codeLen (memL n 70 x1 x2 x3 av1 av2 tl ts)) g F) := by
  unfold memL at hc hend ⊢
  simp only [codeLen_append] at hend ⊢
  obtain ⟨hc, c7⟩ := lat_append.mp hc
  obtain ⟨hc, c6⟩ := lat_append.mp hc
  obtain ⟨hc, c5⟩ := lat_append.mp hc
  obtain ⟨hc, c4⟩ := lat_append.mp hc
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 c4 c5 c6 c7 hend ⊢
  refine ExecReach.trans (cases_miss z h hg (find_none 30 30 rfl (.inl h2)) c1 (by omega)) fun s1 h => ?_
  refine ExecReach.trans (cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c2 (by omega)) fun s1 h => ?_
  refine ExecReach.trans (cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c3 (by omega)) fun s1 h => ?_
  refine ExecReach.trans (cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c4 (by omega)) fun s1 h => ?_
  refine ExecReach.trans (cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c5 (by omega)) fun s1 h => ?_
  refine ExecReach.trans (cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c6 (by omega)) fun s1 h => ?_
  exact cases_miss z h hg (find_none 49 63 rfl (.inl (by omega))) c7 (by omega)

end

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState}

/-- **From a block-ending word to its case**: behind the decoder and the cases in front. -/
theorem to_midCases (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {f : Fields} (hW : WordAt img w f) (h1 : 21 < (f.opc &&& coldOpcMask).toNat)
    (h2 : (f.opc &&& coldOpcMask).toNat < 30) (hd : f.dst.toNat < 11) (hsr : f.opc &&& coldFlagReg ≠ 0 → f.src.toNat < 11)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun s' => ∃ (E : State) (HL HL' : HostLayout) (q : Nat) (st0 : PackedIrState) (rd : BitVec 64) (g : Gprs) (kD : Nat),
      Start arch.profile ver cfg a img vmE bias ret thunk HL q st0 E ∧ 11 ≤ st0.vm.regs.size ∧ Kept st0 st ∧ HL'.flatPtr = HL.flatPtr ∧
      Cold ver cfg arch.profile a img (q + 16) (frameG a q 1#64 (wordAt a E q)) E HL' st.vm.mem (regOf st.vm) st.vm.pc 1#64 0#64
        st.vm.cu.toBitVec rd (off (lid n 26)) s ∧
      MidCases img off n bias mc tl ts kD ∧
      CS a 0 (q + 16 + 40) true s (kD + codeLen (alu64L n 29 (lid n 7) (lid n 11) (lid n 12)) +
        codeLen (alu32L n 52 (lid n 6) (lid n 11) (lid n 12)) + codeLen (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts))
        (decoded g (regOf st.vm) f) (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) s' ∧
      LoopRegs a (q + 16 - 8) (decoded g (regOf st.vm) f) st.vm.pc 1#64 0#64 (st.vm.cu.toBitVec - 1#64) rd ∧
      g.r10 = BitVec.ofNat 64 f.opc.toNat) := by
  obtain ⟨⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩, hrdx⟩ := h
  obtain ⟨kD, Rd⟩ := InMid.ready I S
  have P := Rd.place
  have L := h.regs
  have z := P.runIn h.env
  have C := Rd.core
  have MC := hMC kD C.start
  have hroom := MC.room
  have i6 := C.inside 6 (by decide) (by decide)
  have i7 := C.inside 7 (by decide) (by decide)
  have i11 := C.inside 11 (by decide) (by decide)
  have i12 := C.inside 12 (by decide) (by decide)
  have h0 : f.opc ≠ 0 := fun e => by rw [e] at h1; exact absurd h1 (by decide)
  refine ExecReach.trans (word_decode P C z h.codeR (h.run P) L (.inr ⟨st.vm.cu, rfl, hcu⟩)
    (fun e => absurd (e.symm.trans hm) (by decide)) hW h0 hrdx) fun s1 h1' => ?_
  obtain ⟨g, hc, L1, e2, e3⟩ := h1'
  refine ExecReach.trans (decode_run z h.codeR C.decode hc hW (coldF_regs HL' _ _) e2 L1.rbx e3 hd hsr) fun s2 h2' => ?_
  rw [← C.start] at h2'
  have hrax : (decoded g (regOf st.vm) f).get rax = BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat := rfl
  refine ExecReach.trans (alu64_pass z h2' h1 (x := regOf st.vm f.dst.toNat) (y := rhsOf (regOf st.vm) f) rfl rfl hrax C.alu64 (by omega)
    i7 i11 i12) fun s3 h3 => ?_
  refine ExecReach.trans (alu32_pass z h3 (.inr (by omega)) (x := regOf st.vm f.dst.toNat) (y := rhsOf (regOf st.vm) f) rfl rfl hrax C.alu32
    (by omega) i6 i11 i12) fun s4 h4 => ?_
  refine (pass_mem z h4 h1 h2 hrax C.mem (by omega)).mono fun s5 h5 => ?_
  exact ⟨E, HL, HL', q, st0, rd, g, kD, S, hsz, hk, hflat, h, MC, h5, ⟨L1.rbx, L1.rsp, L1.rsi, L1.r8, L1.r9, L1.r15, L1.rdi⟩, e3⟩

/-- A branch target in the host's arithmetic. -/
theorem branch_pc {pc : Nat} {d : Int16} (h : 0 ≤ (pc : Int) + 1 + d.toInt) :
    BitVec.ofNat 64 pc + 1#64 + d.toBitVec.signExtend 64 = BitVec.ofNat 64 (jumpTargetPc pc d) := by
  have e1 : d.toBitVec.signExtend 64 = BitVec.ofInt 64 d.toInt := rfl
  have e2 : (1#64 : BitVec 64) = BitVec.ofInt 64 1 := rfl
  rw [e1, e2, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast (w := 64) (jumpTargetPc pc d)]
  unfold jumpTargetPc
  rw [Int.toNat_of_nonneg h]

/-- **An unconditional branch**, up to the jump label. -/
theorem ja_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hm : mid.isSome = true) {prog : PackedIrProg} (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {d : Int16}
    (hW : WordAt img w ⟨coldOpcJa, 0, 0, d, 0⟩) (hin : 0 ≤ (st.vm.pc : Int) + 1 + d.toInt)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ∃ st', stepOpView prog sys (.ja d) st true = .cont st' ∧ st'.vm.pc = jumpTargetPc st.vm.pc d ∧ st'.vm.cu = st.vm.cu - 1 ∧
      st'.coldMidBlock = !prog.isLeader st'.vm.pc ∧
      ExecReach arch.profile s (fun s' => InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' s') := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  refine ExecReach.trans (to_midCases I hMC hm hcu hW (show 21 < (coldOpcJa &&& coldOpcMask).toNat by decide)
    (show (coldOpcJa &&& coldOpcMask).toNat < 30 by decide) (show (0 : UInt8).toNat < 11 by decide)
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, kD, S, hsz, hk, hflat, h, MC, hc, L, -⟩ := h1
  have P := S.place
  have z := P.runIn h.env
  have lat := MC.lat
  have room := MC.room
  unfold midL at lat room
  simp only [List.append_assoc, codeLen_append] at lat room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, -⟩ := lat_append.mp lat
  have hrax : (decoded g (regOf st.vm) ⟨coldOpcJa, 0, 0, d, 0⟩).get rax = BitVec.ofNat 64 coldOpcJa.toNat := by
    show BitVec.ofNat 64 (coldOpcJa &&& coldOpcMask).toNat = _
    rw [show coldOpcJa &&& coldOpcMask = coldOpcJa by decide]
  refine ExecReach.trans (cases_miss z hc hrax rfl l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (cases_hit z h2 hrax (x := (coldOpcJa, [])) rfl l2 (by omega)) fun s3 h3 => ?_
  obtain ⟨kb, h3, hb⟩ := h3
  obtain ⟨t1, t2, t3, -⟩ := M.taken
  krun h3.jmp z (off (lid n 18)) MC.in18 hb.1 => s4 h4
  krun h4.addri z rsi 1 t1 => s5 h5
  krun h5.addrr z rsi rbp t2 => s6 h6
  krun h6.jmp z (off (lid n 17)) M.in17 t3 => s7 h7
  have hrsi : (decoded g (regOf st.vm) ⟨coldOpcJa, 0, 0, d, 0⟩).rsi = BitVec.ofNat 64 st.vm.pc := L.rsi
  refine ExecReach.refl ⟨E, HL, HL', q, st0, rd, S, hsz, hk.trans ⟨rfl, rfl, extMemLayoutEq_refl _⟩, hflat,
    h.of_cs P (frameG_stack a q 1#64 _) h7 ⟨L.rbx, L.rsp, ?_, L.r8, L.r9, L.r15, L.rdi⟩ (coldF_regs HL' _ _) fun _ hf _ => hf⟩
  show (decoded g (regOf st.vm) ⟨coldOpcJa, 0, 0, d, 0⟩).rsi + 1#64 + d.toBitVec.signExtend 64 = _
  rw [hrsi]
  exact branch_pc hin

#trjitt_verify_axioms ja_mid
#trjitt_verify_axioms to_midCases

end

#trjitt_verify_axioms midCases_of

end Trjitt.Backend.X64ColdSim
