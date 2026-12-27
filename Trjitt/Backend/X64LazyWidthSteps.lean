import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyLinked

/-!
# One-instruction `ZellicX86` rules for 1-, 2- and 4-byte loads and stores

`emitMemLoadWidth` and `emitMemStoreWidth` pick `MOVZX r32, byte/word [m]`, `MOV r32, [m]`,
`MOV [m], r8/r16/r32` and `MOV dword [m], imm32` for the narrow guest accesses. This file gives
the byte layout the emitters produce for each, the decoder facts the encoder file does not
already have (`66`-prefixed stores, `C7 /0 id`), and the single-step rules, then one rule per
direction that is uniform in the `MemWidth`.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs

/-! ## Decoder facts -/


theorem prefixes_step_66_w (fuel : Nat) (p : Pfx) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (hb : fetch pos = some 0x66#8) :
    Decode.prefixes (fuel + 1) p fetch pos =
      Decode.prefixes fuel { p with osz := true, rex := 0 } fetch (pos + 1) := by
  rw [Decode.prefixes, D_bind_next _ fetch pos hpos 0x66#8 hb]
  rfl

theorem prefixes_step_opc_w (fuel : Nat) (p : Pfx) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (opc : Byte) (hb : fetch pos = some opc)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes (fuel + 1) p fetch pos = .ok ((p, opc.toNat), pos + 1) := by
  rw [Decode.prefixes, D_bind_next _ fetch pos hpos opc hb]
  have hmatch :
      (match opc.toNat with
       | 0x66 => Decode.prefixes fuel { p with osz := true, rex := 0 }
       | 0x67 => Decode.prefixes fuel { p with asz := true, rex := 0 }
       | 0xF0 => Decode.prefixes fuel { p with lock := true, rex := 0 }
       | 0xF2 => Decode.prefixes fuel { p with rep := 0xF2, rex := 0 }
       | 0xF3 => Decode.prefixes fuel { p with rep := 0xF3, rex := 0 }
       | 0x26 => Decode.prefixes fuel { p with rex := 0 }
       | 0x2E => Decode.prefixes fuel { p with rex := 0 }
       | 0x36 => Decode.prefixes fuel { p with rex := 0 }
       | 0x3E => Decode.prefixes fuel { p with rex := 0 }
       | 0x64 => Decode.prefixes fuel { p with seg := some .fs, rex := 0 }
       | 0x65 => Decode.prefixes fuel { p with seg := some .gs, rex := 0 }
       | _ => if 0x40 ≤ opc.toNat ∧ opc.toNat < 0x50 then Decode.prefixes fuel { p with rex := opc.toNat } else pure (p, opc.toNat)) =
      (pure (p, opc.toNat) : D (Pfx × Nat)) := by
    split
    all_goals first | omega | simp only [hopc.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
  exact congrFun (congrFun hmatch fetch) (pos + 1)

/-- `66` followed directly by a non-prefix opcode byte. -/
theorem prefixes_66_opc (fetch : Nat → Option Byte) (opc : Byte)
    (hb0 : fetch 0 = some 0x66#8) (hb1 : fetch 1 = some opc)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes 16 {} fetch 0 = .ok (({ osz := true, rex := 0 }, opc.toNat), 2) := by
  rw [prefixes_step_66_w 15 {} fetch 0 (by omega) hb0,
      prefixes_step_opc_w 14 { osz := true, rex := 0 } fetch 1 (by omega) opc hb1 hopc]

theorem decode_mov16mr (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (mov16mr base disp src)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 16,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 16⟩,
            .reg ⟨16, src.val, false⟩],
           (mov16mr base disp src).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le src.val base disp
  unfold mov16mr rexOpt at hf ⊢
  by_cases hr : (decide (src.val ≥ 8) || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hmlen : (0x66#8 :: rexByte false (src.val ≥ 8) false (base.val ≥ 8) :: 0x89#8 :: encodeMemRM src.val base disp).length =
        3 + (encodeMemRM src.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega); have hb2 := hf 2 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
        fetch (3 + i) = some (encodeMemRM src.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 3) (by omega); simpa [Nat.add_comm] using h2
    have hb3 := hrm_f 0 (by omega)
    have hp := prefixes_66_rex_opc fetch _ _ hb0 hb1 hb2 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { osz := true, rex := (rexByte false (src.val ≥ 8) false (base.val ≥ 8)).toNat }
      3 src.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, hmlen, reg_recombine_prop]; omega
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, _root_.not_or] at hr
    have hfalse : (decide (src.val ≥ 8) || false || decide (base.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hmlen : (0x66#8 :: 0x89#8 :: encodeMemRM src.val base disp).length =
        2 + (encodeMemRM src.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
        fetch (2 + i) = some (encodeMemRM src.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 2) (by omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { osz := true, rex := 0 } 2 src.val base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hr.2]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, hmlen, reg_mod8_of_lt8 hr.1]; omega


theorem fetchMatches_append_right {fetch : Nat → Option Byte} {xs ys : List Byte}
    (h : FetchMatches fetch (xs ++ ys)) (j : Nat) (hj : j < ys.length) :
    fetch (xs.length + j) = some ys[j] := by
  have h1 := h (xs.length + j) (by simp; omega)
  simpa [List.getElem_append_right] using h1

theorem decode_mov32mi (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32)
    (imm : UInt32) (hf : FetchMatches fetch (mov32mi base disp imm)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 32,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 32⟩,
            .imm 32 imm.toNat],
           (mov32mi base disp imm).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le 0 base disp
  unfold mov32mi rexOpt at hf ⊢
  by_cases hr : (false || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hf : FetchMatches fetch ((rexByte false false false (base.val ≥ 8) :: 0xC7#8 ::
        encodeMemRM 0 base disp) ++ le32 imm) := by simpa using hf
    have hfl := hf.append_left
    have hb0 := hfl 0 (by simp); have hb1 := hfl 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM 0 base disp).length),
        fetch (2 + i) = some (encodeMemRM 0 base disp)[i] := by
      intro i hi; have h2 := hfl (i + 2) (by simp; omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hi0 := fetchMatches_append_right hf 0 (by simp [le32])
    have hi1 := fetchMatches_append_right hf 1 (by simp [le32])
    have hi2 := fetchMatches_append_right hf 2 (by simp [le32])
    have hi3 := fetchMatches_append_right hf 3 (by simp [le32])
    simp only [le32, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_zero] at hi0 hi1 hi2 hi3
    have hle := readLE4_u32 fetch (2 + (encodeMemRM 0 base disp).length) (by omega) imm
      (by rw [← hi0]; congr 1; omega) (by rw [← hi1]; congr 1; omega)
      (by rw [← hi2]; congr 1; omega) (by rw [← hi3]; congr 1; omega)
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false false false (base.val ≥ 8)).toNat }
      2 0 base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, le32]
    trjitt_x86_decode
    first
      | rw [show 2 + (encodeMemRM 0 base disp).length + 4 =
          (encodeMemRM 0 base disp).length + 4 + 1 + 1 by omega]
      | rw [show 1 + (encodeMemRM 0 base disp).length + 4 =
          (encodeMemRM 0 base disp).length + 4 + 1 by omega]
  · have hb8 : ¬ (base.val ≥ 8) := by simpa using hr
    have hfalse : (false || false || decide (base.val ≥ 8)) = false := by simp [hb8]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hf : FetchMatches fetch ((0xC7#8 :: encodeMemRM 0 base disp) ++ le32 imm) := by
      simpa using hf
    have hfl := hf.append_left
    have hb0 := hfl 0 (by simp)
    simp only [List.getElem_cons_zero] at hb0
    have hrm_f : ∀ i (hi : i < (encodeMemRM 0 base disp).length),
        fetch (1 + i) = some (encodeMemRM 0 base disp)[i] := by
      intro i hi; have h2 := hfl (i + 1) (by simp; omega); simpa [Nat.add_comm] using h2
    have hb1 := hrm_f 0 (by omega)
    have hi0 := fetchMatches_append_right hf 0 (by simp [le32])
    have hi1 := fetchMatches_append_right hf 1 (by simp [le32])
    have hi2 := fetchMatches_append_right hf 2 (by simp [le32])
    have hi3 := fetchMatches_append_right hf 3 (by simp [le32])
    simp only [le32, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_zero] at hi0 hi1 hi2 hi3
    have hle := readLE4_u32 fetch (1 + (encodeMemRM 0 base disp).length) (by omega) imm
      (by rw [← hi0]; congr 1; omega) (by rw [← hi1]; congr 1; omega)
      (by rw [← hi2]; congr 1; omega) (by rw [← hi3]; congr 1; omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 1 0 base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hb8]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, le32]
    trjitt_x86_decode
    first
      | rw [show 2 + (encodeMemRM 0 base disp).length + 4 =
          (encodeMemRM 0 base disp).length + 4 + 1 + 1 by omega]
      | rw [show 1 + (encodeMemRM 0 base disp).length + 4 =
          (encodeMemRM 0 base disp).length + 4 + 1 by omega]

theorem decode_mov64mi (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32)
    (imm : Int32) (hf : FetchMatches fetch (mov64mi base disp imm)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩,
            .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)],
           (mov64mi base disp imm).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le 0 base disp
  unfold mov64mi at hf ⊢
  simp only [List.cons_append, List.nil_append] at hf ⊢
  have hf : FetchMatches fetch ((rexByte true false false (base.val ≥ 8) :: 0xC7#8 ::
      encodeMemRM 0 base disp) ++ le32 imm.toUInt32) := by simpa using hf
  have hfl := hf.append_left
  have hb0 := hfl 0 (by simp); have hb1 := hfl 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM 0 base disp).length),
      fetch (2 + i) = some (encodeMemRM 0 base disp)[i] := by
    intro i hi; have h2 := hfl (i + 2) (by simp; omega); simpa [Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hi0 := fetchMatches_append_right hf 0 (by simp [le32])
  have hi1 := fetchMatches_append_right hf 1 (by simp [le32])
  have hi2 := fetchMatches_append_right hf 2 (by simp [le32])
  have hi3 := fetchMatches_append_right hf 3 (by simp [le32])
  simp only [le32, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.add_zero] at hi0 hi1 hi2 hi3
  have hle := readLE4_u32 fetch (2 + (encodeMemRM 0 base disp).length) (by omega) imm.toUInt32
    (by rw [← hi0]; congr 1; omega) (by rw [← hi1]; congr 1; omega)
    (by rw [← hi2]; congr 1; omega) (by rw [← hi3]; congr 1; omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true false false (base.val ≥ 8)).toNat }
    2 0 base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [D_pure, hreg, le32]
  trjitt_x86_decode
  first
    | rw [show 2 + (encodeMemRM 0 base disp).length + 4 =
        (encodeMemRM 0 base disp).length + 4 + 1 + 1 by omega]
    | rw [show 1 + (encodeMemRM 0 base disp).length + 4 =
        (encodeMemRM 0 base disp).length + 4 + 1 by omega]

/-! ## Single-step rules -/


theorem x86_checkAccess_rip_rf_w (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

theorem step_mov32rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 4 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (mov32rm dst base disp).length)
        (s.cpu.gpr.set dst ((ZellicX86.ofBytesLE 32 (readBytes s.proc.mm.mem (Addr.add sp.base off) 4)).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .read _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

theorem step_movzx8rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 1 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx8rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (movzx8rm dst base disp).length)
        (s.cpu.gpr.set dst ((ZellicX86.ofBytesLE 8 (readBytes s.proc.mm.mem (Addr.add sp.base off) 1)).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx8rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (8 / 8 : Nat) = 1 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .read _ off 1 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

theorem step_mov32mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 4 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE ((s.cpu.gpr.get src).setWidth 32) 4))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov32mr base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by simp [State.withMem], rfl, rfl, htf, hac, rfl⟩⟩

theorem step_mov8mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 1 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov8mrCompact base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE ((s.cpu.gpr.get src).setWidth 8) 1))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov8mrCompact base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov8mrCompact prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (8 / 8 : Nat) = 1 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 1 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by simp [State.withMem], rfl, rfl, htf, hac, rfl⟩⟩


theorem step_movzx16rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 2 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx16rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (movzx16rm dst base disp).length)
        (s.cpu.gpr.set dst ((ZellicX86.ofBytesLE 16 (readBytes s.proc.mm.mem (Addr.add sp.base off) 2)).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx16rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .read _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

theorem step_mov16mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 2 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov16mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE ((s.cpu.gpr.get src).setWidth 16) 2))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov16mr base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov16mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by simp [State.withMem], rfl, rfl, htf, hac, rfl⟩⟩

theorem step_mov32mi (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (imm : UInt32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 4 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32mi base disp imm)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE imm.toBitVec 4))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov32mi base disp imm).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by simp [State.withMem], rfl, rfl, htf, hac, rfl⟩⟩

/-! ## Byte layout of the emitters -/

theorem emitMov32rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMov32rm b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((mov32rm dst base disp).map byteToU8) := by
  simp only [emitMov32rm, mov32rm, pushMemRM_eq, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMovzx8rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMovzx8rm b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((movzx8rm dst base disp).map byteToU8) := by
  simp only [emitMovzx8rm, movzx8rm, pushMemRM_eq, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMovzx16rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMovzx16rm b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((movzx16rm dst base disp).map byteToU8) := by
  simp only [emitMovzx16rm, movzx16rm, pushMemRM_eq, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov32mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov32mr b base disp src).bytes = CodeBuf.pushBytes b.bytes ((mov32mr base disp src).map byteToU8) := by
  simp only [emitMov32mr, mov32mr, pushMemRM_eq, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov16mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov16mr b base disp src).bytes = CodeBuf.pushBytes b.bytes ((mov16mr base disp src).map byteToU8) := by
  simp only [emitMov16mr, mov16mr, pushMemRM_eq, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov8mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov8mr b base disp src).bytes = CodeBuf.pushBytes b.bytes ((mov8mrCompact base disp src).map byteToU8) := by
  by_cases h : legacyByteOperands base src = true <;>
    simp only [emitMov8mr, mov8mrCompact, h, ↓reduceIte, mov8mr, pushMemRM_eq,
      ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8] <;> rfl

theorem emitMov32mi_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) :
    (emitMov32mi b base disp imm).bytes = CodeBuf.pushBytes b.bytes ((mov32mi base disp imm).map byteToU8) := by
  simp only [emitMov32mi, mov32mi, pushMemRM_eq, pushRexOpt_eq, pushLe32_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov64mi_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : Int32) :
    (emitMov64mi b base disp imm).bytes = CodeBuf.pushBytes b.bytes ((mov64mi base disp imm).map byteToU8) := by
  simp only [emitMov64mi, mov64mi, pushMemRM_eq, pushLe32_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

/-! ## One rule per direction, uniform in the access width -/

/-- The instruction `emitMemLoadWidth` emits for a `w`-byte load. -/
def memLoadWidth (w : MemWidth) (dst base : X64Reg) (disp : Int32) : List Byte :=
  match w with
  | .b1 => movzx8rm dst base disp
  | .b2 => movzx16rm dst base disp
  | .b4 => mov32rm dst base disp
  | .b8 => mov64rm dst base disp

/-- The instruction `emitMemStoreWidth` emits for a `w`-byte store. -/
def memStoreWidth (w : MemWidth) (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  match w with
  | .b1 => mov8mrCompact base disp src
  | .b2 => mov16mr base disp src
  | .b4 => mov32mr base disp src
  | .b8 => mov64mr base disp src

theorem emitMemLoadWidth_bytes (b : CodeBuf) (w : MemWidth) (dst base : X64Reg) (disp : Int32) :
    (X64EmitOps.emitMemLoadWidth b w dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((memLoadWidth w dst base disp).map byteToU8) := by
  cases w
  · exact emitMovzx8rm_bytes b dst base disp
  · exact emitMovzx16rm_bytes b dst base disp
  · exact emitMov32rm_bytes b dst base disp
  · exact emitMov64rm_bytes b dst base disp

theorem emitMemStoreWidth_bytes (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32)
    (src : X64Reg) :
    (X64EmitOps.emitMemStoreWidth b w base disp src).bytes =
      CodeBuf.pushBytes b.bytes ((memStoreWidth w base disp src).map byteToU8) := by
  cases w
  · exact emitMov8mr_bytes b base disp src
  · exact emitMov16mr_bytes b base disp src
  · exact emitMov32mr_bytes b base disp src
  · exact emitMov64mr_bytes b base disp src

/-- A `w`-byte load zero-extends the little-endian bytes at the effective address into `dst`
    and changes nothing else but `rip` and `RF`. -/
theorem step_memLoadWidth_ac (prof : Profile) (s : State) (w : MemWidth) (dst base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + w.bytes.toNat ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (memLoadWidth w dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (memLoadWidth w dst base disp).length)
        (s.cpu.gpr.set dst ((ZellicX86.ofBytesLE (8 * w.bytes.toNat)
          (readBytes s.proc.mm.mem (Addr.add sp.base off) w.bytes.toNat)).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  cases w
  · exact step_movzx8rm_ac prof s dst base disp sp off htf hac hperm hin hea hcode
  · exact step_movzx16rm_ac prof s dst base disp sp off htf hac hperm hin hea hcode
  · exact step_mov32rm_ac prof s dst base disp sp off htf hac hperm hin hea hcode
  · have h := step_mov64rm_ac prof s dst base disp sp off htf hac hperm hin hea hcode
    refine h.mono fun s' hs' => ?_
    simpa [memLoadWidth, setWidth_64_self] using hs'

/-- A `w`-byte store writes the low `w` bytes of `src` at the effective address and changes
    nothing else but `rip`. -/
theorem step_memStoreWidth (prof : Profile) (s : State) (w : MemWidth) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + w.bytes.toNat ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (memStoreWidth w base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE ((s.cpu.gpr.get src).setWidth (8 * w.bytes.toNat)) w.bytes.toNat))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (memStoreWidth w base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  cases w
  · exact step_mov8mr prof s base disp src sp off htf hac hperm hin hea hcode
  · exact step_mov16mr prof s base disp src sp off htf hac hperm hin hea hcode
  · exact step_mov32mr prof s base disp src sp off htf hac hperm hin hea hcode
  · have h := step_mov64mr prof s base disp src sp off htf hac hperm hin hea hcode
    refine h.mono fun s' hs' => ?_
    simpa [memStoreWidth, setWidth_64_self] using
      (⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2.1, hs'.2.2.2.2.2.1⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

/-! ## Host bytes against guest region bytes, any width -/

/-- The `w` host bytes at a synced region offset, zero-extended, are `readRegionBytes`. -/
theorem readBytesW_of_regionSynced (hostPtr : Addr) (r : Sbpf.MemRegion) (mem : ZellicX86.Memory)
    (w : MemWidth) (off : Nat) (hsync : X86RegionBytesSynced hostPtr r mem)
    (hin : off + w.bytes.toNat ≤ r.data.size) :
    (ZellicX86.ofBytesLE (8 * w.bytes.toNat)
        (readBytes mem (Addr.add hostPtr off) w.bytes.toNat)).setWidth 64 =
      (readRegionBytes r w off).toBitVec :=
  zellicX86_ofBytesLE_eq_readRegionBytes r w off (readBytes mem (Addr.add hostPtr off) w.bytes.toNat)
    (by simp [readBytes, byteAddrs])
    (fun k hk => by
      simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
      rw [addr_add_add]
      exact hsync (off + k) (by omega))

/-- Byte `k` of the low `n` bytes of a 64-bit value is `u64ByteLE val k`. -/
theorem zellicX86_toBytesLE_setWidth_eq_u64ByteLE (val : UInt64) (n k : Nat) (hn : n ≤ 8)
    (hk : k < n) :
    (ZellicX86.toBytesLE (val.toBitVec.setWidth (8 * n)) n)[k]'(by
        simp [ZellicX86.toBytesLE]; omega) = (u64ByteLE val k).toBitVec := by
  rw [u64ByteLE_toBitVec val k (by omega)]
  simp only [ZellicX86.toBytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
             hj, decide_true, Bool.true_and]
  have hlt : 8 * k + j < 8 * n := by omega
  have hcomm : 8 * k + j = k * 8 + j := by omega
  simp [hlt, hcomm]
  intro _
  omega

/-- Writing host bytes that are the little-endian low bytes of `val` keeps a region synced with
    the guest-side `writeBytesLE`. -/
theorem x86_regionBytesSynced_writeBytesW (hostPtr : Addr) (r : Sbpf.MemRegion)
    (mem : ZellicX86.Memory) (off : Nat) (w : MemWidth) (val : UInt64) (bs : List Byte)
    (hlen : bs.length = w.bytes.toNat)
    (hbs : ∀ k (hk : k < bs.length), bs[k] = (u64ByteLE val k).toBitVec)
    (hna : X86PrivNoAlias mem)
    (hcan : (HostSpan.mk hostPtr r.data.size).canonicalLa48)
    (hsync : X86RegionBytesSynced hostPtr r mem)
    (hbounds : off + w.bytes.toNat ≤ r.data.size)
    (hmapped : ∀ k, k < w.bytes.toNat →
      (mem.map (pageOf (Addr.add (Addr.add hostPtr off) k))).isSome = true) :
    X86RegionBytesSynced hostPtr { r with data := writeBytesLE r.data off w val }
      (writeBytes mem (Addr.add hostPtr off) bs) := by
  intro i hi
  have hw8 := (memWidth_bytes_pos w).2
  have hsz : (writeBytesLE r.data off w val).size = r.data.size := writeBytesLE_size r.data off w val
  rw [hsz] at hi
  rw [byteArray_get!_writeBytesLE r.data off w val hbounds i]
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  dsimp only at hcan
  have hbase_nat : (Addr.add hostPtr off).toNat = hostPtr.toNat + off := by
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnowrap : (Addr.add hostPtr off).toNat + bs.length ≤ 2 ^ 64 := by rw [hlen]; omega
  by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
  · have hltw : i - off < w.bytes.toNat := by omega
    simp only [hin, _root_.and_self, ↓reduceIte]
    have hsub : off + (i - off) = i := by omega
    have haddr : Addr.add hostPtr i = Addr.add (Addr.add hostPtr off) (i - off) := by
      rw [addr_add_add hostPtr off (i - off), hsub]
    rw [haddr, x86_readByte_writeBytes_hit mem (Addr.add hostPtr off) bs (i - off)
          (by rw [hlen]; exact hltw) hna hnowrap (hmapped (i - off) hltw)]
    exact hbs (i - off) (by rw [hlen]; exact hltw)
  · simp only [hin, ↓reduceIte]
    rw [x86_readByte_writeBytes_other mem (Addr.add hostPtr off) (Addr.add hostPtr i) bs hna]
    · exact hsync i hi
    · intro k hk heq
      rw [hlen] at hk
      rw [addr_add_add hostPtr off k] at heq
      have hnat := congrArg BitVec.toNat heq
      simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega

/-- A `w`-byte store into a writable guest region updates `X86GuestMemMapped` to the guest-side
    `writeRegionBytes` and leaves the other three regions alone. -/
theorem x86_guestMemMapped_writeRegionW (arena : NativeArena) (m : Sbpf.GuestMem)
    (mem : ZellicX86.Memory) (rid : MemRegionId) (hne : rid ≠ .rodata) (off : Nat) (w : MemWidth)
    (val : UInt64) (bs : List Byte)
    (hlen : bs.length = w.bytes.toNat)
    (hbs : ∀ k (hk : k < bs.length), bs[k] = (u64ByteLE val k).toBitVec)
    (hdisj : NativeArenaDisjoint arena)
    (hna : X86PrivNoAlias mem)
    (hmap : X86GuestMemMapped arena m mem)
    (hbounds : off + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hmapped : ∀ k, k < w.bytes.toNat →
      (mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) off) k))).isSome = true) :
    X86GuestMemMapped arena (writeRegionBytes m rid off w val)
      (writeBytes mem (Addr.add (arena.regionPtr rid) off) bs) := by
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  have hcanR := hdisj.region_canonical rid
  have hother : ∀ other : MemRegionId, rid ≠ other →
      X86RegionBytesSynced (arena.regionPtr other) (getRegion m other)
        (writeBytes mem (Addr.add (arena.regionPtr rid) off) bs) := by
    intro other hneO i hi
    have hsyncO : (getRegion m other).data.size = arena.regionLen other ∧
        X86RegionBytesSynced (arena.regionPtr other) (getRegion m other) mem := by
      cases other <;> exact ⟨‹_›, ‹_›⟩
    have hlenR : (getRegion m rid).data.size = arena.regionLen rid := by
      cases rid <;> assumption
    have hpres := x86_writeBytes_preserves_disjoint_span mem (arena.regionSpan rid) (arena.regionSpan other)
      off bs hna hcanR (hdisj.region_canonical other)
      (hdisj.region_disjoint_region hneO) (by rw [hlen]; dsimp only [NativeArena.regionSpan]; omega)
      i (by dsimp only [NativeArena.regionSpan]; omega)
    exact hpres.trans (hsyncO.2 i hi)
  cases rid with
  | rodata => exact absurd rfl hne
  | stack =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanS : (HostSpan.mk arena.stackPtr m.stack.data.size).canonicalLa48 := by
      rw [hstS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           by rw [writeBytesLE_size, hstS], hstW,
           x86_regionBytesSynced_writeBytesW arena.stackPtr m.stack mem off w val bs hlen hbs hna hcanS hstB hbounds hmapped,
           hhpS, hhpW, hother .heap (fun h => by cases h),
           hinS, hinW, hother .input (fun h => by cases h)⟩
  | heap =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanH : (HostSpan.mk arena.heapPtr m.heap.data.size).canonicalLa48 := by
      rw [hhpS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           hstS, hstW, hother .stack (fun h => by cases h),
           by rw [writeBytesLE_size, hhpS], hhpW,
           x86_regionBytesSynced_writeBytesW arena.heapPtr m.heap mem off w val bs hlen hbs hna hcanH hhpB hbounds hmapped,
           hinS, hinW, hother .input (fun h => by cases h)⟩
  | input =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanI : (HostSpan.mk arena.inputPtr m.input.data.size).canonicalLa48 := by
      rw [hinS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           hstS, hstW, hother .stack (fun h => by cases h),
           hhpS, hhpW, hother .heap (fun h => by cases h),
           by rw [writeBytesLE_size, hinS], hinW,
           x86_regionBytesSynced_writeBytesW arena.inputPtr m.input mem off w val bs hlen hbs hna hcanI hinB hbounds hmapped⟩

#trjitt_verify_axioms decode_mov16mr
#trjitt_verify_axioms decode_mov32mi
#trjitt_verify_axioms decode_mov64mi
#trjitt_verify_axioms step_memLoadWidth_ac
#trjitt_verify_axioms step_memStoreWidth
#trjitt_verify_axioms step_mov32mi
#trjitt_verify_axioms emitMemLoadWidth_bytes
#trjitt_verify_axioms emitMemStoreWidth_bytes
#trjitt_verify_axioms emitMov32mi_bytes
#trjitt_verify_axioms emitMov64mi_bytes
#trjitt_verify_axioms readBytesW_of_regionSynced
#trjitt_verify_axioms x86_guestMemMapped_writeRegionW

end Trjitt.Backend.X64Lazy
