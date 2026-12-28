-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemCall
import Trjitt.Backend.Arm64MemOps
import Trjitt.Backend.Arm64MemFront

/-!
# Routine-Level Execution of `Arm64MemCall` (`Trjitt.Backend.Arm64MemCallExec`)

Proves `memCallBody_exec`: executing `memCallBodyWords k` from `jStub` on `arm64HostMachine`
either refuses cleanly to `jStub + (memCallBodyWords k).length` (`MemCallExecOut.refused`, zero
memory writes and only scratch registers `{x13..x17}` touched), or answers `copy`/`move`, `set`,
or `cmp` in place and returns via `RET` to `x30` with exact `MemSyscalls` built-in semantics,
updated `GuestMapped` / `RegionTables` / `HostReady`, and untouched host stack and context bytes.
-/

namespace Trjitt.Backend.Arm64MemCallExec
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.BitVecBridges Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.Arm64Emit (encodeLoadWidth encodeStoreWidth)
open Trjitt.Backend.X64HostOracle (HostLayout Owner span owns_of_valid regionOf)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.Arm64MemRoutine (Ready Keeps Done bytesAt fresh stored_loaded stored_pair step_up
  no_offset no_offset7 up16 upOne Up up_keeps fill16 fillOne Fill fill_keeps spread_byte
  Cmp loads nexts stack_entry stack_limit byte_shift entry_win arenaFor arenaFor_ptr
  high32 low32 low8 low2 read_slice write_slice mapped_setSlice ownerOf setSlice_layout
  win_fits cc_of cs_of hi_of imm_toNat nat64 movz_zero clob wide wide_toNat width_le
  four exec_append pre_append body_append cmn2 strw byte_read write_in write_out)
open Trjitt.Backend.Arm64MemCall
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

/-! ## Locked Outcome Specification -/

inductive MemCallExecOut (ver : Version) (irCfg : AgaveConfig) (env : HostEnv) (L : HostLayout)
    (c : SyscallCfg) (st : PackedIrState) (fb : BitVec 64) (jStub : Nat) (k : X64MemCall.Key)
    (base : BitVec 64) (img : ByteArray) (u t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  | refused
      (atOut : AtWord base img (jStub + (memCallBodyWords k).length) t)
      (err   : r .ERR t = .None)
      (mem   : t.mem = u.mem)
      (gpr   : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
                 r (.GPR rn) t = r (.GPR rn) u)
  | copied
      (hk     : k.kind = .copy ∨ k.kind = .move)
      (pc     : r .PC t = r (.GPR 30#5) u)
      (err    : r .ERR t = .None)
      (loaded : CodeBuf.LoadedArm64 t base img)
      (leave  : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
      (cu     : 14 ≤ (st.vm.cu - 1).toUInt64.toNat)
      (m'     : GuestMem)
      (lay    : ExtMemLayoutEq st.vm.mem m')
      (ans    : ∀ vm2 : VmState,
                  vm2.getReg 1 = st.vm.getReg 1 →
                  vm2.getReg 2 = st.vm.getReg 2 →
                  vm2.getReg 3 = st.vm.getReg 3 →
                  vm2.mem = st.vm.mem →
                  0 ≤ vm2.cu.toInt →
                  10 ≤ vm2.cu.toUInt64.toNat →
                  solanaBuiltinSyscallHandler c
                    (if k.kind = .copy then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE) vm2 =
                    .cont (MemSyscalls.answer vm2 m'))
      (r0     : r (.GPR 1#5) t = r (.GPR 2#5) u)
      (rcu    : r (.GPR 12#5) t = r (.GPR 12#5) u - 14#64)
      (gpr    : ∀ rn, rn ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
                  r (.GPR rn) t = r (.GPR rn) u)
      (mapped : GuestMapped ver env L m' t policy)
      (tables : RegionTables ver L m' fb.toNat t)
      (ready  : HostReady env t)
      (stack  : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
                  a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a)
      (ctx    : ∀ d : Nat, d < 0x918 →
                  t.mem (env.ctx + BitVec.ofNat 64 d) = u.mem (env.ctx + BitVec.ofNat 64 d))
  | filled
      (hk     : k.kind = .set)
      (pc     : r .PC t = r (.GPR 30#5) u)
      (err    : r .ERR t = .None)
      (loaded : CodeBuf.LoadedArm64 t base img)
      (leave  : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
      (cu     : 15 ≤ (st.vm.cu - 1).toUInt64.toNat)
      (m'     : GuestMem)
      (lay    : ExtMemLayoutEq st.vm.mem m')
      (ans    : ∀ vm2 : VmState,
                  vm2.getReg 1 = st.vm.getReg 1 →
                  vm2.getReg 2 = (st.vm.getReg 2 &&& 255) →
                  vm2.getReg 3 = st.vm.getReg 3 →
                  vm2.mem = st.vm.mem →
                  0 ≤ vm2.cu.toInt →
                  10 ≤ vm2.cu.toUInt64.toNat →
                  solanaBuiltinSyscallHandler c SYS_SOL_MEMSET vm2 =
                    .cont (MemSyscalls.answer vm2 m'))
      (r0     : r (.GPR 1#5) t = r (.GPR 2#5) u)
      (r2     : r (.GPR 3#5) t = (st.vm.getReg 2 &&& 255).toBitVec)
      (rcu    : r (.GPR 12#5) t = r (.GPR 12#5) u - 15#64)
      (gpr    : ∀ rn, rn ∉ ([1#5, 3#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
                  r (.GPR rn) t = r (.GPR rn) u)
      (mapped : GuestMapped ver env L m' t policy)
      (tables : RegionTables ver L m' fb.toNat t)
      (ready  : HostReady env t)
      (stack  : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
                  a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a)
      (ctx    : ∀ d : Nat, d < 0x918 →
                  t.mem (env.ctx + BitVec.ofNat 64 d) = u.mem (env.ctx + BitVec.ofNat 64 d))
  | compared
      (hk     : k.kind = .cmp)
      (pc     : r .PC t = r (.GPR 30#5) u)
      (err    : r .ERR t = .None)
      (loaded : CodeBuf.LoadedArm64 t base img)
      (leave  : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
      (cu     : 18 ≤ (st.vm.cu - 1).toUInt64.toNat)
      (mem1 mem2 : GuestMem)
      (res    : Int32)
      (lay    : ExtMemLayoutEq st.vm.mem mem2)
      (hclear : st.vm.mem.storeWithCfg irCfg .b4 (st.vm.getReg 10 + 4092) 0 = some mem1)
      (hload  : mem2.loadWithCfg irCfg .b4 (st.vm.getReg 10 + 4092) = some res.toUInt32.toUInt64)
      (ans    : ∀ vm2 : VmState,
                  vm2.getReg 1 = st.vm.getReg 1 →
                  vm2.getReg 2 = st.vm.getReg 2 →
                  vm2.getReg 3 = st.vm.getReg 3 →
                  vm2.getReg 4 = st.vm.getReg 10 + 4092 →
                  vm2.mem = mem1 →
                  0 ≤ vm2.cu.toInt →
                  10 ≤ vm2.cu.toUInt64.toNat →
                  solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP vm2 =
                    .cont (MemSyscalls.answer vm2 mem2))
      (r0     : r (.GPR 1#5) t = (sext32To64 res).toBitVec)
      (r4     : r (.GPR 5#5) t = (st.vm.getReg 10 + 4092).toBitVec)
      (rcu    : r (.GPR 12#5) t = r (.GPR 12#5) u - 18#64)
      (gpr    : ∀ rn, rn ∉ ([1#5, 5#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) →
                  r (.GPR rn) t = r (.GPR rn) u)
      (mapped : GuestMapped ver env L mem2 t policy)
      (tables : RegionTables ver L mem2 fb.toNat t)
      (ready  : HostReady env t)
      (stack  : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
                  a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a)
      (ctx    : ∀ d : Nat, d < 0x918 →
                  t.mem (env.ctx + BitVec.ofNat 64 d) = u.mem (env.ctx + BitVec.ofNat 64 d))

/-! ## 1. Dual-Image Symbolic Runner (`On2` + `SubAt`) -/

/-- Packed little-endian byte image of a pure instruction word list. -/
private def bodyImg (ws : List (BitVec 32)) : ByteArray :=
  ((CodeBuf.emptyWithCapacity 0 0 0).emitArm64Words ws).bytes

private theorem bodyImg_size (ws : List (BitVec 32)) : (bodyImg ws).size = 4 * ws.length := by
  unfold bodyImg
  rw [Arm64Emit.emitArm64Words_size, CodeBuf.emptyWithCapacity_bytes_size, Nat.zero_add]

private theorem readU32LE_bodyImg (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length) :
    (Sbpf.readU32LE (bodyImg ws) (4 * i)).toBitVec = ws[i] := by
  have hs : CodeBuf.SliceAt (bodyImg ws) 0 (CodeBuf.wordsToLEBytes ws) :=
    CodeBuf.sliceAt_emitArm64Words (CodeBuf.emptyWithCapacity 0 0 0) ws
  have hlen : (CodeBuf.wordsToLEBytes ws).length = 4 * ws.length := CodeBuf.wordsToLEBytes_length ws
  have hwordSlice : CodeBuf.SliceAt (bodyImg ws) (4 * i) (CodeBuf.u32LEBytes (UInt32.ofBitVec ws[i])) := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [bodyImg_size]
      simp only [CodeBuf.u32LEBytes, List.length_cons, List.length_nil]
      omega
    · have hk4 : k < 4 := by simpa [CodeBuf.u32LEBytes] using hk
      have hg := hs.2 (4 * i + k) (by omega)
      rw [Nat.zero_add] at hg
      rw [hg]
      exact CodeBuf.wordsToLEBytes_word_slice ws i hi k hk4
  rw [CodeBuf.readU32LE_of_sliceAt hwordSlice]

private theorem loaded_bodyImg {base : BitVec 64} {jStub : Nat} {u : ArmState} {body : List (BitVec 32)}
    (h : HasWords base jStub u body) :
    CodeBuf.LoadedArm64 u (wordAddr base jStub) (bodyImg body) := by
  intro wIdx hb
  rw [bodyImg_size] at hb
  have hi : wIdx < body.length := by omega
  rw [wordAddr_add, readU32LE_bodyImg body hi]
  exact h wIdx hi

private theorem fetch_of_loaded_bodyImg {base : BitVec 64} {jStub : Nat} {t : ArmState}
    {body : List (BitVec 32)} (hl : CodeBuf.LoadedArm64 t (wordAddr base jStub) (bodyImg body))
    {m : Nat} (hm : m < body.length) :
    fetch_inst (wordAddr base (jStub + m)) t = some body[m] := by
  have hb : 4 * m + 4 ≤ (bodyImg body).size := by rw [bodyImg_size]; omega
  have hf := hl m hb
  rw [wordAddr_add, readU32LE_bodyImg body hm] at hf
  exact hf

private theorem wordAddr_wordAddr (b : BitVec 64) (j m : Nat) : wordAddr (wordAddr b j) m = wordAddr b (j + m) :=
  wordAddr_add b j m

/-- Symbolic host state at word `jStub + m` of `(base, img)` with `body` loaded at `jStub`. -/
private structure On2 (base : BitVec 64) (img : ByteArray) (jStub : Nat)
    (body : List (BitVec 32)) (m : Nat) (z : Sy) (t : ArmState) : Prop where
  onImg  : On base img (jStub + m) z t
  onBody : On (wordAddr base jStub) (bodyImg body) m z t

private theorem On2.start {base : BitVec 64} {img : ByteArray} {jStub : Nat}
    {body : List (BitVec 32)} {u : ArmState}
    (herr : r .ERR u = .None) (hat : AtWord base img jStub u) (hcode : HasWords base jStub u body) :
    On2 base img jStub body 0 (here u) u :=
  ⟨On.start herr (by simpa [Nat.add_zero] using hat),
   On.start herr ⟨loaded_bodyImg hcode, by rw [hat.2, wordAddr_wordAddr, Nat.add_zero]⟩⟩

private theorem On2.cast {base : BitVec 64} {img : ByteArray} {jStub m m' : Nat}
    {body : List (BitVec 32)} {z z' : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) (hm : m = m') (hz : z = z') :
    On2 base img jStub body m' z' t := hm ▸ hz ▸ o

private theorem On2.mem_eq {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) : t.mem = z.M := o.onImg.mem

/-- Slice `ws` occurs verbatim in `body` starting at word index `m`. -/
private def SubAt (body : List (BitVec 32)) (m : Nat) (ws : List (BitVec 32)) : Prop :=
  ∀ k (hk : k < ws.length), body[m + k]? = some ws[k]

private theorem SubAt.self (body : List (BitVec 32)) : SubAt body 0 body :=
  fun k hk => by rw [Nat.zero_add, List.getElem?_eq_getElem hk]

private theorem SubAt.append {body a b : List (BitVec 32)} {m : Nat}
    (h : SubAt body m (a ++ b)) : SubAt body m a ∧ SubAt body (m + a.length) b := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := h k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at h1
  · have h1 := h (a.length + k) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    rwa [← Nat.add_assoc] at h1

private theorem SubAt.cons {body ws : List (BitVec 32)} {w : BitVec 32} {m : Nat}
    (h : SubAt body m (w :: ws)) : body[m]? = some w ∧ SubAt body (m + 1) ws := by
  refine ⟨h 0 (Nat.zero_lt_succ _), fun k hk => ?_⟩
  have h1 := h (k + 1) (by simp <;> omega)
  simpa only [List.getElem_cons_succ, show m + (k + 1) = m + 1 + k by omega] using h1

private theorem SubAt.get {body ws : List (BitVec 32)} {m : Nat}
    (h : SubAt body m ws) (k : Nat) (hk : k < ws.length) : body[m + k]? = some ws[k] := h k hk

private theorem SubAt.cast {body ws : List (BitVec 32)} {m m' : Nat}
    (h : SubAt body m ws) (hm : m = m') : SubAt body m' ws := hm ▸ h

private theorem fetch_at {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {w : BitVec 32}
    (o : On2 base img jStub body m z t) (hw : body[m]? = some w) :
    fetch_inst (wordAddr base (jStub + m)) t = some w := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hw
  rw [← he]
  exact fetch_of_loaded_bodyImg o.onBody.at'.1 hl

private theorem On2.one {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) (x : Arm64Cold.I)
    (hw : body[m]? = some x.op) (hp : x.P z) :
    Go t (On2 base img jStub body (m + 1) (x.f z)) := by
  have hf1 := fetch_at o hw
  have hf2 : fetch_inst (wordAddr (wordAddr base jStub) m) t = some x.op := by
    rw [wordAddr_wordAddr]; exact hf1
  refine Go.one ⟨?_, x.ok o.onBody hf2 hp⟩
  have h1 := x.ok o.onImg hf1 hp
  rwa [Nat.add_assoc] at h1

private theorem On2.code {base : BitVec 64} {img : ByteArray} {jStub : Nat}
    {body : List (BitVec 32)} (l : List Arm64Cold.I) :
    ∀ {m : Nat} {z : Sy} {t : ArmState}, On2 base img jStub body m z t →
      SubAt body m (l.map Arm64Cold.I.op) → pre l z →
      Go t (On2 base img jStub body (m + l.length) (exec l z)) := by
  induction l with
  | nil => intro m z t o _ _; exact Go.refl o
  | cons x l ih =>
    intro m z t o hs hp
    obtain ⟨h1, h2⟩ := hs.cons
    refine Go.trans (o.one x h1 hp.1) fun t1 o1 => ?_
    exact (ih o1 h2 hp.2).mono fun v ov => ov.cast (by simp [List.length_cons] <;> omega) rfl

private theorem On2.jump {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) {j k : Nat} {P : ArmState → Prop} {f : ArmState → Nat}
    (h : Arm64StepSpec stepi_arm64_ext defaultZoneMap k 0 0 P
      (fun s v => r .PC v = wordAddr base (jStub + f s)))
    (hp : P t) (hj : f t = j) :
    Go t (On2 base img jStub body j z) := by
  subst hj
  obtain ⟨a, p⟩ := h.sound t o.onImg.err hp
  have hfl : ∀ c b, z.F c = some b → ConditionHolds c (runSteps stepi_arm64_ext k t) = b := fun c b hc => by
    obtain ⟨h1, h2, h3, h4⟩ := a.flags (by simp)
    exact (Arm64ProgramSim.conditionHolds_congr (fun fl => by cases fl <;> assumption) c).trans (o.onImg.flg c b hc)
  have hgpr : ∀ rn, r (.GPR rn) (runSteps stepi_arm64_ext k t) = z.G rn :=
    fun rn => (a.gpr rn (by simp)).trans (o.onImg.gpr rn)
  have hmem : (runSteps stepi_arm64_ext k t).mem = z.M :=
    a.mem_eq_of_pure.trans o.onImg.mem
  refine ⟨k, _, stepN_arm64HostMachine_of_runSteps k t,
    ⟨a.err, atWord_next o.onImg.at' a.prog p, hgpr, hfl, hmem⟩,
    ⟨a.err, atWord_next o.onBody.at' a.prog (p.trans (wordAddr_add base jStub (f t)).symm), hgpr, hfl, hmem⟩⟩

private theorem branch19_int (base : BitVec 64) (i d : Nat) (hd : d < 2 ^ 18) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 19 (Int.ofNat d) ++ 0b00#2) =
      wordAddr base (i + d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm19 base i (i + d) (by omega) (by omega)
  rwa [show ((i + d : Nat) : Int) - (i : Int) = Int.ofNat d by simp <;> omega] at h

private theorem branch26_bwd (base : BitVec 64) (i d : Nat) (hle : d ≤ i) (hd : d < 2 ^ 25) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 26 (-Int.ofNat d) ++ 0b00#2) =
      wordAddr base (i - d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm26 base i (i - d) (by omega) (by omega)
  rwa [show ((i - d : Nat) : Int) - (i : Int) = -Int.ofNat d by rw [Int.ofNat_eq_natCast]; omega] at h

private theorem On2.bc_fwd {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {c : BitVec 4} {b : Bool}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeBcond c (BitVec.ofInt 19 (Int.ofNat d))))
    (hb : z.F c = some b) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if b then m + d else m + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then m + d else m + 1)
    (stepSpec_bcond defaultZoneMap (wordAddr base (jStub + m)) c (BitVec.ofInt 19 (Int.ofNat d)) |>.conseq
      (fun _ h => h)
      (fun s _ _ _ _ hpc => by
        rw [hpc]
        by_cases hc : ConditionHolds c s <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
        · exact (branch19_int base (jStub + m) d hd).trans (by rw [Nat.add_assoc])
        · exact (wordAddr_succ base (jStub + m)).trans (by rw [Nat.add_assoc])))
    ⟨o.onImg.at'.2, fetch_at o hw⟩ (by rw [o.onImg.flg c b hb])

private theorem On2.bc_fwd_nat {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {c : BitVec 4} {b : Bool}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeBcond c (BitVec.ofNat 19 d)))
    (hb : z.F c = some b) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if b then m + d else m + 1) z) := by
  have heq : BitVec.ofNat 19 d = BitVec.ofInt 19 (Int.ofNat d) := (BitVec.ofInt_natCast (w := 19) d).symm
  rw [heq] at hw
  exact o.bc_fwd hw hb hd

private theorem On2.bz_fwd {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {rt : BitVec 5}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeCbz64 rt (BitVec.ofInt 19 (Int.ofNat d))))
    (hrt : rt ≠ 31#5 := by decide) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if z.G rt = 0#64 then m + d else m + 1) z) :=
  o.jump (f := fun s => if r (.GPR rt) s = 0#64 then m + d else m + 1)
    (stepSpec_cbz64 defaultZoneMap (wordAddr base (jStub + m)) rt (BitVec.ofInt 19 (Int.ofNat d)) hrt |>.conseq
      (fun _ h => h)
      (fun s _ _ _ _ hpc => by
        rw [hpc]
        by_cases hz : r (.GPR rt) s = 0#64 <;> simp only [hz, ↓reduceIte]
        · exact (branch19_int base (jStub + m) d hd).trans (by rw [Nat.add_assoc])
        · exact (wordAddr_succ base (jStub + m)).trans (by rw [Nat.add_assoc])))
    ⟨o.onImg.at'.2, fetch_at o hw⟩ (by rw [o.onImg.gpr])

private theorem On2.bz_fwd_nat {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {rt : BitVec 5}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeCbz64 rt (BitVec.ofNat 19 d)))
    (hrt : rt ≠ 31#5 := by decide) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if z.G rt = 0#64 then m + d else m + 1) z) := by
  have heq : BitVec.ofNat 19 d = BitVec.ofInt 19 (Int.ofNat d) := (BitVec.ofInt_natCast (w := 19) d).symm
  rw [heq] at hw
  exact o.bz_fwd hw hrt hd

private theorem On2.bnz_fwd {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {rt : BitVec 5}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeCbnz64 rt (BitVec.ofInt 19 (Int.ofNat d))))
    (hrt : rt ≠ 31#5 := by decide) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if z.G rt ≠ 0#64 then m + d else m + 1) z) :=
  o.jump (f := fun s => if r (.GPR rt) s ≠ 0#64 then m + d else m + 1)
    (stepSpec_cbnz64 defaultZoneMap (wordAddr base (jStub + m)) rt (BitVec.ofInt 19 (Int.ofNat d)) hrt |>.conseq
      (fun _ h => h)
      (fun s _ _ _ _ hpc => by
        rw [hpc]
        by_cases hz : r (.GPR rt) s = 0#64
        · have hn : ¬ (r (.GPR rt) s ≠ 0#64) := fun h => h hz
          rw [ite_eq_right hn, ite_eq_right hn]
          exact (wordAddr_succ base (jStub + m)).trans (by rw [Nat.add_assoc])
        · rw [ite_eq_left hz, ite_eq_left hz]
          exact (branch19_int base (jStub + m) d hd).trans (by rw [Nat.add_assoc])))
    ⟨o.onImg.at'.2, fetch_at o hw⟩ (by rw [o.onImg.gpr])

private theorem On2.bnz_fwd_nat {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState} {rt : BitVec 5}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeCbnz64 rt (BitVec.ofNat 19 d)))
    (hrt : rt ≠ 31#5 := by decide) (hd : d < 2 ^ 18) :
    Go t (On2 base img jStub body (if z.G rt ≠ 0#64 then m + d else m + 1) z) := by
  have heq : BitVec.ofNat 19 d = BitVec.ofInt 19 (Int.ofNat d) := (BitVec.ofInt_natCast (w := 19) d).symm
  rw [heq] at hw
  exact o.bnz_fwd hw hrt hd

private theorem On2.b_fwd {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeB (BitVec.ofInt 26 (Int.ofNat d))))
    (hd : d < 2 ^ 25) :
    Go t (On2 base img jStub body (m + d) z) :=
  o.jump (f := fun _ => m + d)
    (stepSpec_b defaultZoneMap (wordAddr base (jStub + m)) (BitVec.ofInt 26 (Int.ofNat d)) |>.conseq
      (fun _ h => h)
      (fun _ _ _ _ _ hpc => by
        rw [hpc]
        exact (branch26 base (jStub + m) d hd).trans (by rw [Nat.add_assoc])))
    ⟨o.onImg.at'.2, fetch_at o hw⟩ rfl

private theorem On2.b_bwd {base : BitVec 64} {img : ByteArray} {jStub m d : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hw : body[m]? = some (encodeB (BitVec.ofInt 26 (-Int.ofNat d))))
    (hle : d ≤ m) (hd : d < 2 ^ 25) :
    Go t (On2 base img jStub body (m - d) z) :=
  o.jump (f := fun _ => m - d)
    (stepSpec_b defaultZoneMap (wordAddr base (jStub + m)) (BitVec.ofInt 26 (-Int.ofNat d)) |>.conseq
      (fun _ h => h)
      (fun _ _ _ _ _ hpc => by
        rw [hpc]
        exact (branch26_bwd base (jStub + m) d (by omega) hd).trans (by congr 1; omega)))
    ⟨o.onImg.at'.2, fetch_at o hw⟩ rfl

private theorem On2.ret {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) (hw : body[m]? = some (encodeRet 30#5)) :
    Go t (fun v => r .PC v = z.G 30#5 ∧ r .ERR v = .None ∧ CodeBuf.LoadedArm64 v base img ∧
      (∀ rn, r (.GPR rn) v = z.G rn) ∧ v.mem = z.M) := by
  obtain ⟨a, p⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (jStub + m)) 30#5).sound t o.onImg.err
    ⟨o.onImg.at'.2, fetch_at o hw⟩
  exact ⟨1, _, stepN_arm64HostMachine_of_runSteps 1 t,
    p.trans (o.onImg.gpr _), a.err, loadedArm64_of_program_eq o.onImg.at'.1 a.prog,
    fun rn => (a.gpr rn (by simp)).trans (o.onImg.gpr rn), a.mem_eq_of_pure.trans o.onImg.mem⟩

/-! ## 2. Word-List Lengths & `ownLen` Arithmetic Bounds -/

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, h x, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem loopGe_length (n : BitVec 12) (b r : List (BitVec 32)) :
    (loopGe n b r).length = b.length + 4 + r.length := by
  unfold loopGe
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

private theorem stepGe_length (n : BitVec 12) (b r : List (BitVec 32)) :
    (stepGe n b r).length = b.length + 3 + r.length := by
  unfold stepGe
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

private theorem tryWay1Words_length (va out : BitVec 5) (wr : Bool) (rest : List (BitVec 32)) :
    (tryWay1Words va out wr rest).length = way1WordsLen wr + rest.length := by
  cases wr <;> simp [tryWay1Words, way1WordsLen, brOut, cbzOut] <;> omega

private theorem tryWay0Block_length (va out : BitVec 5) (wr : Bool) :
    (tryWay0Block va out wr).length = if wr then 25 else 21 := by
  cases wr <;> simp [tryWay0Block, brOut, cbzOut]

private theorem flatAnyBlock_length (va out : BitVec 5) (wr : Bool) (extLen : Nat) :
    (flatAnyBlock va out wr extLen).length = 11 := by
  simp [flatAnyBlock, brOut]

private theorem findSideWords_length_le (va out : BitVec 5) (side : X64MemCall.Side) (wr : Bool)
    (rest : List (BitVec 32)) :
    (findSideWords va out side wr rest).length ≤ 60 + rest.length := by
  unfold findSideWords
  dsimp only
  generalize sideTag side = tag
  split
  · simp [brOut]; omega
  · rw [List.length_append, List.length_append, flatAnyBlock_length, tryWay0Block_length, tryWay1Words_length]
    cases wr <;> simp [way1WordsLen] <;> omega

private theorem apartWords_length (rest : List (BitVec 32)) :
    (apartWords rest).length = 6 + rest.length := by
  simp [apartWords, brOut]; omega

private theorem copyUnrollWords_length_le {n : Nat} (hn : n ≤ 256) :
    (copyUnrollWords n).length ≤ 36 := by
  unfold copyUnrollWords
  split
  · simp
  · split
    · simp
    · rw [List.length_append]
      have hp : ((List.range (n / 16)).flatMap fun q =>
          [encodeLdp64Signed 14#5 15#5 13#5 (BitVec.ofNat 7 (2 * q)),
           encodeStp64Signed 14#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))]).length = (n / 16) * 2 := by
        rw [length_flatMap_const _ _ 2 (fun _ => rfl), List.length_range]
      rw [hp]
      split <;> simp <;> omega

private theorem copyLoopWords_length (rest : List (BitVec 32)) :
    (copyLoopWords rest).length = 51 + rest.length := by
  unfold copyLoopWords
  simp only [List.length_cons, loopGe_length, stepGe_length, List.length_append, List.length_nil]
  omega

private theorem setUnrollWords_length_le {n : Nat} (hn : n ≤ 256) :
    (setUnrollWords n).length ≤ 22 := by
  unfold setUnrollWords
  rw [List.length_append, List.length_append, List.length_map, List.length_range]
  have hs : spreadByteWords.length = 4 := rfl
  rw [hs]
  split <;> simp <;> omega

private theorem setLoopWords_length (rest : List (BitVec 32)) :
    (setLoopWords rest).length = 41 + rest.length := by
  unfold setLoopWords
  have hs : spreadByteWords.length = 4 := rfl
  simp only [List.length_append, hs, List.length_cons, List.length_nil, loopGe_length, stepGe_length]
  omega

private theorem cmpSlotGuardWords_length (rest : List (BitVec 32)) :
    (cmpSlotGuardWords rest).length = 11 + rest.length := by
  simp [cmpSlotGuardWords, brOut, cbnzOut]; omega

private theorem cmpFastEqChunks_length (c q : Nat) :
    (cmpFastEqChunks c q).length = 6 * c + 4 := by
  induction c generalizing q with
  | zero => rfl
  | succ c ih =>
    unfold cmpFastEqChunks
    simp only [List.length_append, cbnzOut, List.length_cons, List.length_nil, ih (q + 1)]
    omega

private theorem ownLen_bounds {kd : X64MemCall.Kind} {u32 : UInt32}
    (h : X64MemCall.ownLen kd u32.toUInt64 = true) :
    match (generalizing := false) kd with
    | .copy | .move => 8 ≤ u32.toNat ∧ u32.toNat < 2750
    | .set => 16 ≤ u32.toNat ∧ u32.toNat < 2750
    | .cmp => 16 ≤ u32.toNat ∧ u32.toNat ≤ 64 ∧ u32.toNat % 16 = 0 := by
  have heq : u32.toUInt64.toNat = u32.toNat := UInt32.toNat_toUInt64 u32
  cases kd with
  | copy | move =>
    simp only [X64MemCall.ownLen, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, heq] at h
    exact h
  | set =>
    simp only [X64MemCall.ownLen, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, heq] at h
    exact h
  | cmp =>
    simp only [X64MemCall.ownLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt64.le_iff_toNat_le, heq] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    have hm := congrArg UInt64.toNat h.2
    rw [UInt64.toNat_mod, heq] at hm
    exact hm

theorem memCallBodyWords_length_lt (k : X64MemCall.Key) : (memCallBodyWords k).length < 400 := by
  unfold memCallBodyWords
  dsimp only
  by_cases hbad : (k.len.toNat != 0 && !X64MemCall.ownLen k.kind k.len.toUInt64) = true
  · rw [ite_eq_left hbad]; decide
  · rw [ite_eq_right hbad]
    have hown : k.len.toNat ≠ 0 → X64MemCall.ownLen k.kind k.len.toUInt64 = true := by
      intro hne
      cases ho : X64MemCall.ownLen k.kind k.len.toUInt64
      · exfalso; apply hbad
        simp [bne_iff_ne, hne, ho]
      · rfl
    have hinner :
        (match k.kind with
         | .copy | .move =>
           let commitCopy : List (BitVec 32) :=
             let epilogue := [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
             encodeMovReg64 13#5 17#5 ::
             (if k.len.toNat != 0 && k.len.toNat ≤ 256 then copyUnrollWords k.len.toNat ++ epilogue
              else copyLoopWords epilogue)
           apartWords (findSideWords 2#5 16#5 k.dst true (findSideWords 3#5 17#5 k.src false commitCopy))
         | .set =>
           let epilogue := [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
           let commitSet : List (BitVec 32) :=
             if k.len.toNat != 0 && k.len.toNat ≤ 256 then setUnrollWords k.len.toNat ++ epilogue
             else setLoopWords epilogue
           findSideWords 2#5 16#5 k.dst true commitSet
         | .cmp =>
           let clearRes : List (BitVec 32) :=
             [encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
              encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12]
           let commitCmp : List (BitVec 32) :=
             clearRes ++
             (if k.len.toNat != 0 then cmpFastEqChunks (k.len.toNat / 16) 0 ++ cmpMismatchTailWords
              else cmpMismatchTailWords)
           cmpSlotGuardWords (findSideWords 2#5 16#5 k.dst false (findSideWords 3#5 17#5 k.src false commitCmp))).length ≤ 300 := by
      cases hk : k.kind with
      | copy | move =>
        dsimp only
        rw [apartWords_length]
        have h3 : (encodeMovReg64 13#5 17#5 ::
            (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
              copyUnrollWords k.len.toNat ++ [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
             else
              copyLoopWords [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5])).length ≤ 61 := by
          rw [List.length_cons]
          by_cases hu : (k.len.toNat != 0 && decide (k.len.toNat ≤ 256)) = true
          · rw [ite_eq_left hu, List.length_append]
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hu
            have hcu := copyUnrollWords_length_le hu.2
            simp only [List.length_cons, List.length_nil]
            omega
          · rw [ite_eq_right hu, copyLoopWords_length]
            simp only [List.length_cons, List.length_nil]
            omega
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (findSideWords_length_le _ _ _ _ _)
          (Nat.add_le_add_left (Nat.le_trans (findSideWords_length_le _ _ _ _ _) (Nat.add_le_add_left h3 _)) _)) _) (by decide)
      | set =>
        dsimp only
        have h2 : (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
            setUnrollWords k.len.toNat ++ [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
           else
            setLoopWords [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]).length ≤ 48 := by
          by_cases hu : (k.len.toNat != 0 && decide (k.len.toNat ≤ 256)) = true
          · rw [ite_eq_left hu, List.length_append]
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hu
            have hsu := setUnrollWords_length_le hu.2
            simp only [List.length_cons, List.length_nil]
            omega
          · rw [ite_eq_right hu, setLoopWords_length]
            simp only [List.length_cons, List.length_nil]
            omega
        exact Nat.le_trans (findSideWords_length_le _ _ _ _ _) (Nat.le_trans (Nat.add_le_add_left h2 _) (by decide))
      | cmp =>
        dsimp only
        rw [cmpSlotGuardWords_length]
        have htail : cmpMismatchTailWords.length = 29 := rfl
        have h3 : ([encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
            encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12] ++
            (if k.len.toNat != 0 then cmpFastEqChunks (k.len.toNat / 16) 0 ++ cmpMismatchTailWords
             else cmpMismatchTailWords)).length ≤ 61 := by
          rw [List.length_append]
          by_cases hne : (k.len.toNat != 0) = true
          · rw [ite_eq_left hne, List.length_append, cmpFastEqChunks_length, htail]
            have hne' : k.len.toNat ≠ 0 := bne_iff_ne.mp hne
            have hb := ownLen_bounds (hk ▸ hown hne')
            simp only [List.length_cons, List.length_nil]
            omega
          · rw [ite_eq_right hne, htail]
            simp only [List.length_cons, List.length_nil]
            omega
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (findSideWords_length_le _ _ _ _ _)
          (Nat.add_le_add_left (Nat.le_trans (findSideWords_length_le _ _ _ _ _) (Nat.add_le_add_left h3 _)) _)) _) (by decide)
    have key : ∀ I : List (BitVec 32), I.length ≤ 300 →
        ([encodeLoadWidth .b8 14#5 0#5 24#12, encodeAddsImm64 31#5 14#5 2#12] ++
          brOut Cond.ne (Arm64Emit.encodeCmpImm64 12#5 (BitVec.ofNat 12 k.kind.units) ::
            brOut Cond.cc (if k.len.toNat != 0 then
                Arm64Emit.encodeCmpImm64 4#5 (BitVec.ofNat 12 k.len.toNat) :: brOut Cond.ne I
              else [encodeSubImm64 14#5 4#5 1#12, Arm64Emit.encodeCmpImm64 14#5 2749#12] ++ brOut Cond.cs I))).length < 400 := by
      intro I hI
      split <;> simp only [brOut, List.length_append, List.length_cons, List.length_nil] <;> omega
    exact key _ hinner

/-! ## 3. Structured `loopGe` / `stepGe` Runners Over `Keeps` -/

private theorem run_stepGe {base : BitVec 64} {img : ByteArray} {jStub m r : Nat}
    {full rest : List (BitVec 32)} {Inv : Nat → Regs → Memory → Prop}
    {l : List Arm64Cold.I} {w : BitVec 12} {z : Sy} {t : ArmState}
    (hc : ∀ {r' G M} (v : BitVec 64), Inv r' G M → Inv r' (up G xTmp2 v) M)
    (hb : ∀ {r' z'}, Inv (r' + w.toNat) z'.G z'.M →
      pre l z' ∧ Inv r' (exec l z').G (exec l z').M ∧ (exec l z').G xTmp2 = z'.G xTmp2)
    (o : On2 base img jStub full m z t)
    (hs : SubAt full m (stepGe w (l.map Arm64Cold.I.op) rest))
    (hlen : l.length + 2 < 2 ^ 18)
    (hr : z.G 14#5 = BitVec.ofNat 64 r) (hr' : r < 4096) (h2w : r < 2 * w.toNat)
    (I0 : Inv r z.G z.M) :
    Go t (fun v => ∃ z' r', On2 base img jStub full (m + l.length + 3) z' v ∧
      SubAt full (m + l.length + 3) rest ∧
      r' < w.toNat ∧ z'.G 14#5 = BitVec.ofNat 64 r' ∧ Inv r' z'.G z'.M) := by
  unfold stepGe at hs
  obtain ⟨hc0, hs1⟩ := hs.cons
  obtain ⟨hbc, hs2⟩ := hs1.cons
  rw [List.length_map] at hbc
  obtain ⟨hs3, hsRest⟩ := hs2.append
  obtain ⟨hsBody, hsSub⟩ := hs3.append
  rw [List.length_map] at hsSub
  have hsRest' : SubAt full (m + l.length + 3) rest :=
    hsRest.cast (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega)
  refine Go.trans (o.one (cmpI 14#5 w) hc0 trivial) fun t1 o1 => ?_
  have hcc : ((cmpI 14#5 w).f z).F Cond.cc = some (decide (r < w.toNat)) := by
    refine (cc_of _ _).trans ?_
    rw [hr, nat64 hr', imm_toNat]
  refine Go.trans (o1.bc_fwd hbc hcc hlen) fun t2 o2 => ?_
  by_cases hlt : r < w.toNat
  · simp only [hlt, decide_true, ↓reduceIte] at o2
    exact Go.refl ⟨(cmpI 14#5 w).f z, r, o2.cast (by omega) rfl, hsRest', hlt, hr, I0⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
    obtain ⟨hp, hi, he⟩ := hb (r' := r - w.toNat) (z' := (cmpI 14#5 w).f z)
      (by rw [show r - w.toNat + w.toNat = r by omega]; exact I0)
    refine Go.trans (o2.code l hsBody hp) fun t3 o3 => ?_
    obtain ⟨hsub0, -⟩ := hsSub.cons
    refine Go.mono (o3.one (subI 14#5 14#5 w) hsub0 trivial) fun v ov => ?_
    refine ⟨_, r - w.toNat, ov.cast (by omega) rfl, hsRest', by omega, ?_, ?_⟩
    · show up (exec l ((cmpI 14#5 w).f z)).G 14#5 ((exec l ((cmpI 14#5 w).f z)).G 14#5 - zeroExtend 64 w) 14#5 = _
      rw [up_self, he, show ((cmpI 14#5 w).f z).G 14#5 = z.G 14#5 from rfl, hr]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := w.isLt
      omega
    · exact hc _ hi

private theorem run_loopGe {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {full rest : List (BitVec 32)} {Inv : Nat → Regs → Memory → Prop}
    {l : List Arm64Cold.I} {w : BitVec 12} (hw : 0 < w.toNat)
    (hc : ∀ {r' G M} (v : BitVec 64), Inv r' G M → Inv r' (up G xTmp2 v) M)
    (hb : ∀ {r' z'}, Inv (r' + w.toNat) z'.G z'.M →
      pre l z' ∧ Inv r' (exec l z').G (exec l z').M ∧ (exec l z').G xTmp2 = z'.G xTmp2)
    (hs : SubAt full m (loopGe w (l.map Arm64Cold.I.op) rest))
    (hlen : l.length + 3 < 2 ^ 18) :
    ∀ (r : Nat) {z : Sy} {t : ArmState}, On2 base img jStub full m z t →
      z.G 14#5 = BitVec.ofNat 64 r → r < 4096 → Inv r z.G z.M →
      Go t (fun v => ∃ z' r', On2 base img jStub full (m + l.length + 4) z' v ∧
        SubAt full (m + l.length + 4) rest ∧
        r' < w.toNat ∧ z'.G 14#5 = BitVec.ofNat 64 r' ∧ Inv r' z'.G z'.M) := by
  unfold loopGe at hs
  obtain ⟨hc0, hs1⟩ := hs.cons
  obtain ⟨hbc, hs2⟩ := hs1.cons
  rw [List.length_map] at hbc
  obtain ⟨hs3, hsRest⟩ := hs2.append
  obtain ⟨hsBody, hsTail⟩ := hs3.append
  rw [List.length_map] at hsTail
  obtain ⟨hsub0, hsB⟩ := hsTail.cons
  obtain ⟨hb0, -⟩ := hsB.cons
  have hsRest' : SubAt full (m + l.length + 4) rest :=
    hsRest.cast (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega)
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro z t o hr hr' I0
    refine Go.trans (o.one (cmpI 14#5 w) hc0 trivial) fun t1 o1 => ?_
    have hcc : ((cmpI 14#5 w).f z).F Cond.cc = some (decide (r < w.toNat)) := by
      refine (cc_of _ _).trans ?_
      rw [hr, nat64 hr', imm_toNat]
    refine Go.trans (o1.bc_fwd hbc hcc hlen) fun t2 o2 => ?_
    by_cases hlt : r < w.toNat
    · simp only [hlt, decide_true, ↓reduceIte] at o2
      exact Go.refl ⟨(cmpI 14#5 w).f z, r, o2.cast (by omega) rfl, hsRest', hlt, hr, I0⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
      obtain ⟨hp, hi, he⟩ := hb (r' := r - w.toNat) (z' := (cmpI 14#5 w).f z)
        (by rw [show r - w.toNat + w.toNat = r by omega]; exact I0)
      refine Go.trans (o2.code l hsBody hp) fun t3 o3 => ?_
      refine Go.trans (o3.one (subI 14#5 14#5 w) hsub0 trivial) fun t4 o4 => ?_
      refine Go.trans (o4.b_bwd hb0 (by omega) (by omega)) fun t5 o5 => ?_
      have hr1 : ((subI 14#5 14#5 w).f (exec l ((cmpI 14#5 w).f z))).G 14#5 = BitVec.ofNat 64 (r - w.toNat) := by
        show up (exec l ((cmpI 14#5 w).f z)).G 14#5 ((exec l ((cmpI 14#5 w).f z)).G 14#5 - zeroExtend 64 w) 14#5 = _
        rw [up_self, he, show ((cmpI 14#5 w).f z).G 14#5 = z.G 14#5 from rfl, hr]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have := w.isLt
        omega
      exact ih (r - w.toNat) (by omega) (o5.cast (by omega) rfl) hr1 (by omega) (hc _ hi)

/-- The pair offsets are scaled by eight. Keep the accesses in program order,
    moving only the base-register updates to the end of the round. -/
private def copy64 : List Arm64Cold.I :=
  [ldp 15#5 13#5 17#5 0#7, stp 15#5 16#5 17#5 0#7,
   ldp 15#5 13#5 17#5 2#7, stp 15#5 16#5 17#5 2#7,
   ldp 15#5 13#5 17#5 4#7, stp 15#5 16#5 17#5 4#7,
   ldp 15#5 13#5 17#5 6#7, stp 15#5 16#5 17#5 6#7,
   addI 13#5 13#5 64#12, addI 16#5 16#5 64#12]

private def fill64 : List Arm64Cold.I :=
  [stp 15#5 13#5 15#5 0#7, stp 15#5 13#5 15#5 2#7,
   stp 15#5 13#5 15#5 4#7, stp 15#5 13#5 15#5 6#7, addI 13#5 13#5 64#12]

private theorem fill64_eq (z : Sy) : exec fill64 z = exec (four fill16) z := by
  simp [fill64, four, fill16, exec, stp, addI, Arm64Cold.I.reg, up, BitVec.add_assoc]
  funext rn
  by_cases h : rn = 13#5 <;> simp [up, h]

private theorem copy64_eq (z : Sy) : exec copy64 z = exec (four up16) z := by
  simp [copy64, four, up16, exec, ldp, stp, addI, Arm64Cold.I.reg, up, BitVec.add_assoc]
  funext rn
  by_cases h : rn = 13#5 <;> by_cases k : rn = 16#5 <;> simp [up, h, k]

private theorem run_rounds64 {base : BitVec 64} {img : ByteArray} {jStub m r : Nat}
    {full rest : List (BitVec 32)} {Inv : Nat → Regs → Memory → Prop}
    {l16 l64 : List Arm64Cold.I} {one : MemWidth → List Arm64Cold.I} {z : Sy} {t : ArmState}
    (K : Keeps Inv l16 one)
    (eq64 : ∀ z, exec l64 z = exec (four l16) z) (pre64 : ∀ z, pre l64 z) (h64 : l64.length < 100)
    (h16 : l16.length < 100) (h1 : ∀ w, (one w).length < 100)
    (o : On2 base img jStub full m z t)
    (hs : SubAt full m
      (loopGe 64#12 (l64.map Arm64Cold.I.op)
        (loopGe 16#12 (l16.map Arm64Cold.I.op)
          (stepGe 8#12 ((one .b8).map Arm64Cold.I.op)
            (stepGe 4#12 ((one .b4).map Arm64Cold.I.op)
              (stepGe 2#12 ((one .b2).map Arm64Cold.I.op)
                (stepGe 1#12 ((one .b1).map Arm64Cold.I.op) rest)))))))
    (hr : z.G 14#5 = BitVec.ofNat 64 r) (hr' : r < 4096) (I0 : Inv r z.G z.M) :
    Go t (fun v => ∃ z' m', On2 base img jStub full m' z' v ∧ SubAt full m' rest ∧ Inv 0 z'.G z'.M) := by
  have round : ∀ {r z}, Inv (r + 64) z.G z.M →
      pre l64 z ∧ Inv r (exec l64 z).G (exec l64 z).M ∧ (exec l64 z).G xTmp2 = z.G xTmp2 := by
    intro r z h
    rw [eq64]
    refine ⟨pre64 z, ?_⟩
    exact (body_append (a := 16) (b := 48) K.pair
      (fun h => body_append (a := 16) (b := 32) K.pair
        (fun h => body_append (a := 16) (b := 16) K.pair K.pair h) h) h).2
  refine Go.trans (run_loopGe (Inv := Inv) (w := 64#12) (l := l64) (by decide) K.count round
    hs (by omega) r o hr hr' I0) fun t1 ⟨z1, r1, o1, hs1, hlt1, hr1, I1⟩ => ?_
  have hlt1' : r1 < 64 := hlt1
  refine Go.trans (run_loopGe (Inv := Inv) (w := 16#12) (l := l16) (by decide) K.count K.pair
    hs1 (by omega) r1 o1 hr1 (by omega) I1) fun t2 ⟨z2, r2, o2, hs2, hlt2, hr2, I2⟩ => ?_
  have hlt2' : r2 < 16 := hlt2
  refine Go.trans (run_stepGe (Inv := Inv) (w := 8#12) (l := one .b8) K.count (fun h => K.one .b8 h)
    o2 hs2 (by have := h1 .b8; omega) hr2 (by omega) (show r2 < 2 * 8 by omega) I2) fun t3 ⟨z3, r3, o3, hs3, hlt3, hr3, I3⟩ => ?_
  have hlt3' : r3 < 8 := hlt3
  refine Go.trans (run_stepGe (Inv := Inv) (w := 4#12) (l := one .b4) K.count (fun h => K.one .b4 h)
    o3 hs3 (by have := h1 .b4; omega) hr3 (by omega) (show r3 < 2 * 4 by omega) I3) fun t4 ⟨z4, r4, o4, hs4, hlt4, hr4, I4⟩ => ?_
  have hlt4' : r4 < 4 := hlt4
  refine Go.trans (run_stepGe (Inv := Inv) (w := 2#12) (l := one .b2) K.count (fun h => K.one .b2 h)
    o4 hs4 (by have := h1 .b2; omega) hr4 (by omega) (show r4 < 2 * 2 by omega) I4) fun t5 ⟨z5, r5, o5, hs5, hlt5, hr5, I5⟩ => ?_
  have hlt5' : r5 < 2 := hlt5
  refine Go.mono (run_stepGe (Inv := Inv) (w := 1#12) (l := one .b1) K.count (fun h => K.one .b1 h)
    o5 hs5 (by have := h1 .b1; omega) hr5 (by omega) (show r5 < 2 * 1 by omega) I5) fun v ⟨z6, r6, o6, hs6, hlt6, _, I6⟩ => ?_
  have hlt6' : r6 < 1 := hlt6
  obtain rfl : r6 = 0 := by omega
  exact ⟨z6, _, o6, hs6, I6⟩

/-! ## 4. Pre-Commit Operand Resolution (`findSideWords_exec`) -/

/-- Shared structure of `tryWay0Block` and `tryWay1Words`. -/
private def wayProbeBody (va : BitVec 5) (guessImm : BitVec 12) (wr : Bool)
    (hitWords : List (BitVec 32)) : List (BitVec 32) :=
  [encodeUbfx64 13#5 va 13 9,
   encodeAddReg64 13#5 0#5 13#5 0#2 2#6,
   encodeLoadWidth .b2 13#5 13#5 guessImm,
   encodeLoadWidth .b8 14#5 0#5 34#12,
   encodeCmpReg64 13#5 14#5] ++
  brOut Cond.cs (
    [encodeLoadWidth .b8 14#5 0#5 33#12] ++
    cbzOut 14#5 (
      [encodeAddReg64 13#5 14#5 13#5 0#2 5#6,
       encodeLdp64Signed 14#5 15#5 13#5 0#7,
       encodeCmpReg64 va 14#5] ++
      brOut Cond.cc (
        [encodeSubReg64 14#5 va 14#5,
         encodeCmpReg64 15#5 14#5] ++
        brOut Cond.cc (
          [encodeSubReg64 15#5 15#5 14#5,
           encodeCmpReg64 15#5 4#5] ++
          brOut Cond.cc (
            if wr then
              [encodeLoadWidth .b4 15#5 13#5 6#12,
               encodeUbfx64 15#5 15#5 0 2,
               Arm64Emit.encodeCmpImm64 15#5 1#12] ++
              brOut Cond.ne hitWords
            else
              hitWords)))))

private theorem wayProbeBody_length (va : BitVec 5) (guessImm : BitVec 12) (wr : Bool)
    (hitWords : List (BitVec 32)) :
    (wayProbeBody va guessImm wr hitWords).length = (if wr then 22 else 18) + hitWords.length := by
  cases wr <;> simp [wayProbeBody, brOut, cbzOut] <;> omega

private theorem tryWay1Words_suffix (body : List (BitVec 32)) (m : Nat)
    (va out : BitVec 5) (wr : Bool) (rest : List (BitVec 32))
    (h : SubAt body m (tryWay1Words va out wr rest)) :
    SubAt body (m + way1WordsLen wr) rest := by
  unfold tryWay1Words at h
  obtain ⟨-, h⟩ := h.append
  obtain ⟨-, h⟩ := h.cons
  obtain ⟨-, h⟩ := h.append
  obtain ⟨-, h⟩ := h.cons
  obtain ⟨-, h⟩ := h.append
  obtain ⟨-, h⟩ := h.cons
  obtain ⟨-, h⟩ := h.append
  obtain ⟨-, h⟩ := h.cons
  obtain ⟨-, h⟩ := h.append
  obtain ⟨-, h⟩ := h.cons
  cases wr with
  | false =>
    obtain ⟨-, h⟩ := h.append
    exact h.cast (by simp [way1WordsLen] <;> omega)
  | true =>
    obtain ⟨-, h⟩ := h.append
    obtain ⟨-, h⟩ := h.cons
    obtain ⟨-, h⟩ := h.append
    exact h.cast (by simp [way1WordsLen] <;> omega)

private theorem wayProbeBody_exec {ver : Version} {env : HostEnv} {L : HostLayout} {m_g : GuestMem}
    {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body hitWords : List (BitVec 32)} {va : BitVec 5} {guessImm : BitVec 12} {wr : Bool}
    {v : UInt64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hs : SubAt body m (wayProbeBody va guessImm wr hitWords))
    (hblt : (wayProbeBody va guessImm wr hitWords).length < 2 ^ 18)
    (hm : GuestMapped ver env L m_g t) (hctx : z.G 0#5 = env.ctx)
    (hva : z.G va = v.toBitVec) (hva31 : va ≠ 31#5)
    (hva_not : va ∉ ([13#5, 14#5, 15#5] : List (BitVec 5))) :
    Go t (fun w => ∃ z', z'.M = z.M ∧ Same [13#5, 14#5, 15#5] z.G z'.G ∧
      (On2 base img jStub body (m + (wayProbeBody va guessImm wr hitWords).length) z' w ∨
       ∃ mHit row, On2 base img jStub body mHit z' w ∧
         SubAt body mHit hitWords ∧
         mHit + hitWords.length = m + (wayProbeBody va guessImm wr hitWords).length ∧
         row < L.count ∧
         z'.G 13#5 = L.extPtr + BitVec.ofNat 64 (32 * row) ∧
         z'.G 14#5 = v.toBitVec - (L.ext row).vmAddr ∧
         Holding L wr v.toBitVec (z.G 4#5) row)) := by
  have hN : L.count < 2 ^ 64 := by
    have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h; omega
  have hLenTot := wayProbeBody_length va guessImm wr hitWords
  have hne13 : va ≠ 13#5 := fun e => hva_not (by rw [e]; decide)
  have hne14 : va ≠ 14#5 := fun e => hva_not (by rw [e]; decide)
  have hne15 : va ≠ 15#5 := fun e => hva_not (by rw [e]; decide)
  -- Block 1: load guess row and L.count, compare
  unfold wayProbeBody at hs
  obtain ⟨hs1, hsR1⟩ := hs.append
  obtain ⟨hbr1, hsR1'⟩ := hsR1.cons
  let l1 : List Arm64Cold.I :=
    [ubfx 13#5 va 13 9 ⟨⟨by decide, hva31⟩, by decide, by decide, by decide⟩,
     addLsl 13#5 0#5 13#5 2#6,
     ldr 13#5 13#5 .b2 guessImm,
     ldr 14#5 0#5 .b8 34#12,
     cmpR 13#5 14#5]
  refine Go.trans (o.code l1 hs1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hz1 : exec l1 z = z1 at o1
  have s1 : Same [13#5, 14#5, 15#5] z.G z1.G := by
    rw [← hz1]; same
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  let idx : BitVec 16 :=
    Memory.read_bytes 2
      (z.G 0#5 + ((evalUbfx64 (.ofBitVec (z.G va)) 13 9).toBitVec <<< (2#6 : BitVec 6).toNat) +
        zeroExtend 64 guessImm <<< 1) z.M
  have g13_1 : z1.G 13#5 = BitVec.setWidth 64 idx := by rw [← hz1]; rfl
  have g13_1_nat : (z1.G 13#5).toNat = idx.toNat := by
    rw [g13_1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  have g13_1_bv : z1.G 13#5 = BitVec.ofNat 64 idx.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [g13_1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  have g14_1 : z1.G 14#5 = BitVec.ofNat 64 L.count := by
    rw [← hz1]
    show setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + zeroExtend 64 34#12 <<< 3) z.M) = _
    rw [BitVec.setWidth_eq, hctx, show (zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide,
        ← o.mem_eq, ← Arm64Walk.read_state]
    exact hm.ext_count
  have f1 : z1.F Cond.cs = some (decide (L.count ≤ idx.toNat)) := by
    have : z1.F Cond.cs = some (decide ((z1.G 14#5).toNat ≤ (z1.G 13#5).toNat)) := by
      rw [← hz1]; exact cs_of _ _
    rw [this, g13_1_nat, g14_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  have hlen1_eq : ([encodeLoadWidth .b8 14#5 0#5 33#12] ++ cbzOut 14#5 ([encodeAddReg64 13#5 14#5 13#5 0#2 5#6,
      encodeLdp64Signed 14#5 15#5 13#5 0#7, encodeCmpReg64 va 14#5] ++
      brOut Cond.cc ([encodeSubReg64 14#5 va 14#5, encodeCmpReg64 15#5 14#5] ++
      brOut Cond.cc ([encodeSubReg64 15#5 15#5 14#5, encodeCmpReg64 15#5 4#5] ++
      brOut Cond.cc (if wr then [encodeLoadWidth .b4 15#5 13#5 6#12, encodeUbfx64 15#5 15#5 0 2,
        Arm64Emit.encodeCmpImm64 15#5 1#12] ++ brOut Cond.ne hitWords else hitWords))))).length + 1 =
      (if wr then 17 else 13) + hitWords.length := by
    cases wr <;> simp [brOut, cbzOut] <;> omega
  refine Go.trans (o1.bc_fwd hbr1 f1 (by rw [hlen1_eq]; cases wr <;> simp at hLenTot hblt ⊢ <;> omega)) fun t2 o2 => ?_
  by_cases hrow : L.count ≤ idx.toNat
  · simp only [hrow, decide_true, ↓reduceIte] at o2
    exact Go.refl ⟨z1, M1, s1, .inl (o2.cast (by rw [hLenTot, hlen1_eq]; cases wr <;> simp [l1] <;> omega) rfl)⟩
  simp only [hrow, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
  have hrow_lt : idx.toNat < L.count := by omega
  let row : Nat := idx.toNat
  -- Block 2: load L.extPtr, cbzOut
  obtain ⟨hs2, hsR2⟩ := hsR1'.append
  obtain ⟨hcbz2, hsR2'⟩ := hsR2.cons
  refine Go.trans (o2.code [ldr 14#5 0#5 .b8 33#12] hs2 ⟨trivial, trivial⟩) fun t3 o3 => ?_
  generalize hz2 : exec [ldr 14#5 0#5 .b8 33#12] z1 = z2 at o3
  have s2 : Same [13#5, 14#5, 15#5] z.G z2.G := by
    rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have g13_2 : z2.G 13#5 = BitVec.ofNat 64 row := by
    rw [← hz2]; exact g13_1_bv
  have g14_2 : z2.G 14#5 = L.extPtr := by
    rw [← hz2]
    show setWidth 64 (Memory.read_bytes 8 (z1.G 0#5 + zeroExtend 64 33#12 <<< 3) z1.M) = _
    rw [BitVec.setWidth_eq, s1 0#5 (by decide), hctx, M1,
        show (zeroExtend 64 33#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide,
        ← o.mem_eq, ← Arm64Walk.read_state]
    exact hm.ext_ptr
  have hlen2_eq : ([encodeAddReg64 13#5 14#5 13#5 0#2 5#6, encodeLdp64Signed 14#5 15#5 13#5 0#7,
      encodeCmpReg64 va 14#5] ++
      brOut Cond.cc ([encodeSubReg64 14#5 va 14#5, encodeCmpReg64 15#5 14#5] ++
      brOut Cond.cc ([encodeSubReg64 15#5 15#5 14#5, encodeCmpReg64 15#5 4#5] ++
      brOut Cond.cc (if wr then [encodeLoadWidth .b4 15#5 13#5 6#12, encodeUbfx64 15#5 15#5 0 2,
        Arm64Emit.encodeCmpImm64 15#5 1#12] ++ brOut Cond.ne hitWords else hitWords)))).length + 1 =
      (if wr then 15 else 11) + hitWords.length := by
    cases wr <;> simp [brOut] <;> omega
  refine Go.trans (o3.bz_fwd hcbz2 (by decide) (by rw [hlen2_eq]; cases wr <;> simp at hLenTot hblt ⊢ <;> omega)) fun t4 o4 => ?_
  by_cases hnull : z2.G 14#5 = 0#64
  · rw [ite_eq_left hnull] at o4
    exact Go.refl ⟨z2, M2, s2, .inl (o4.cast (by rw [hLenTot, hlen2_eq]; cases wr <;> simp [l1] <;> omega) rfl)⟩
  rw [ite_eq_right hnull] at o4
  -- Block 3: entry address, ldp (vmAddr, len), cmp va, vmAddr
  obtain ⟨hs3, hsR3⟩ := hsR2'.append
  obtain ⟨hbr3, hsR3'⟩ := hsR3.cons
  let l3 : List Arm64Cold.I :=
    [addLsl 13#5 14#5 13#5 5#6,
     ldp 14#5 13#5 15#5 0#7,
     cmpR va 14#5 ⟨hva31, by decide⟩]
  refine Go.trans (o4.code l3 hs3 ⟨trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz3 : exec l3 z2 = z3 at o5
  have s3 : Same [13#5, 14#5, 15#5] z.G z3.G := by
    rw [← hz3]; exact ((s2.up (rd := 13#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M3 : z3.M = z.M := by rw [← hz3]; exact M2
  have hptr3 : z2.G 14#5 + (z2.G 13#5 <<< (5#6 : BitVec 6).toNat) = L.extPtr + BitVec.ofNat 64 (32 * row) := by
    rw [g14_2, g13_2]; exact shl5 L.extPtr row
  obtain ⟨he, hfl⟩ := entry_of_mapped hm hrow_lt
  have hpair3 : Memory.read_bytes 16 (L.extPtr + BitVec.ofNat 64 (32 * row) + signExtend 64 0#7 <<< 3) z2.M =
      ((L.ext row).len ++ (L.ext row).vmAddr).cast (by decide) := by
    rw [no_offset7, M2, ← o.mem_eq, ← Arm64Walk.read_state]; exact he.pair
  have g13_3 : z3.G 13#5 = L.extPtr + BitVec.ofNat 64 (32 * row) := by
    rw [← hz3]; exact hptr3
  have g14_3 : z3.G 14#5 = (L.ext row).vmAddr := by
    rw [← hz3]
    show extractLsb' 0 64 (Memory.read_bytes 16 (z2.G 14#5 + (z2.G 13#5 <<< (5#6 : BitVec 6).toNat) + signExtend 64 0#7 <<< 3) z2.M) = _
    rw [hptr3, hpair3]
    exact pair_lo _ _
  have g15_3 : z3.G 15#5 = (L.ext row).len := by
    rw [← hz3]
    show extractLsb' 64 64 (Memory.read_bytes 16 (z2.G 14#5 + (z2.G 13#5 <<< (5#6 : BitVec 6).toNat) + signExtend 64 0#7 <<< 3) z2.M) = _
    rw [hptr3, hpair3]
    exact pair_hi _ _
  have f3 : z3.F Cond.cc = some (decide (v.toNat < (L.ext row).vmAddr.toNat)) := by
    have : z3.F Cond.cc = some (decide ((z3.G va).toNat < (z3.G 14#5).toNat)) := by
      rw [← hz3]; exact cc_of _ _
    rw [this, s3 va hva_not, hva, g14_3]; rfl
  have hlen3_eq : ([encodeSubReg64 14#5 va 14#5, encodeCmpReg64 15#5 14#5] ++
      brOut Cond.cc ([encodeSubReg64 15#5 15#5 14#5, encodeCmpReg64 15#5 4#5] ++
      brOut Cond.cc (if wr then [encodeLoadWidth .b4 15#5 13#5 6#12, encodeUbfx64 15#5 15#5 0 2,
        Arm64Emit.encodeCmpImm64 15#5 1#12] ++ brOut Cond.ne hitWords else hitWords))).length + 1 =
      (if wr then 11 else 7) + hitWords.length := by
    cases wr <;> simp [brOut] <;> omega
  refine Go.trans (o5.bc_fwd hbr3 f3 (by rw [hlen3_eq]; cases wr <;> simp at hLenTot hblt ⊢ <;> omega)) fun t6 o6 => ?_
  by_cases hc1 : v.toNat < (L.ext row).vmAddr.toNat
  · simp only [hc1, decide_true, ↓reduceIte] at o6
    exact Go.refl ⟨z3, M3, s3, .inl (o6.cast (by rw [hLenTot, hlen3_eq]; cases wr <;> simp [l1, l3] <;> omega) rfl)⟩
  simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte] at o6
  have h1 : (L.ext row).vmAddr.toNat ≤ v.toNat := Nat.not_lt.mp hc1
  -- Block 4: off := va - vmAddr, cmp len, off
  obtain ⟨hs4, hsR4⟩ := hsR3'.append
  obtain ⟨hbr4, hsR4'⟩ := hsR4.cons
  let l4 : List Arm64Cold.I := [subR 14#5 va 14#5 ⟨by decide, hva31, by decide⟩, cmpR 15#5 14#5]
  refine Go.trans (o6.code l4 hs4 ⟨trivial, trivial, trivial⟩) fun t7 o7 => ?_
  generalize hz4 : exec l4 z3 = z4 at o7
  have s4 : Same [13#5, 14#5, 15#5] z.G z4.G := by
    rw [← hz4]; exact s3.up (rd := 14#5) (by decide) _
  have M4 : z4.M = z.M := by rw [← hz4]; exact M3
  have g13_4 : z4.G 13#5 = L.extPtr + BitVec.ofNat 64 (32 * row) := by
    rw [← hz4]; exact g13_3
  have g14_4 : z4.G 14#5 = v.toBitVec - (L.ext row).vmAddr := by
    rw [← hz4]; show up z3.G 14#5 (z3.G va - z3.G 14#5) 14#5 = _
    rw [up_self, s3 va hva_not, hva, g14_3]
  have g15_4 : z4.G 15#5 = (L.ext row).len := by
    rw [← hz4]; exact g15_3
  have f4 : z4.F Cond.cc = some (decide ((L.ext row).len.toNat < (v.toBitVec - (L.ext row).vmAddr).toNat)) := by
    have : z4.F Cond.cc = some (decide ((z4.G 15#5).toNat < (z4.G 14#5).toNat)) := by
      rw [← hz4]; exact cc_of _ _
    rw [this, g15_4, g14_4]
  have hlen4_eq : ([encodeSubReg64 15#5 15#5 14#5, encodeCmpReg64 15#5 4#5] ++
      brOut Cond.cc (if wr then [encodeLoadWidth .b4 15#5 13#5 6#12, encodeUbfx64 15#5 15#5 0 2,
        Arm64Emit.encodeCmpImm64 15#5 1#12] ++ brOut Cond.ne hitWords else hitWords)).length + 1 =
      (if wr then 8 else 4) + hitWords.length := by
    cases wr <;> simp [brOut] <;> omega
  refine Go.trans (o7.bc_fwd hbr4 f4 (by rw [hlen4_eq]; cases wr <;> simp at hLenTot hblt ⊢ <;> omega)) fun t8 o8 => ?_
  by_cases hc2 : (L.ext row).len.toNat < (v.toBitVec - (L.ext row).vmAddr).toNat
  · simp only [hc2, decide_true, ↓reduceIte] at o8
    exact Go.refl ⟨z4, M4, s4, .inl (o8.cast (by rw [hLenTot, hlen4_eq]; cases wr <;> simp [l1, l3, l4] <;> omega) rfl)⟩
  simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte] at o8
  have h2 : (v.toBitVec - (L.ext row).vmAddr).toNat ≤ (L.ext row).len.toNat := Nat.not_lt.mp hc2
  -- Block 5: rem := len - off, cmp rem, x4
  obtain ⟨hs5, hsR5⟩ := hsR4'.append
  obtain ⟨hbr5, hsR5'⟩ := hsR5.cons
  let l5 : List Arm64Cold.I := [subR 15#5 15#5 14#5, cmpR 15#5 4#5]
  refine Go.trans (o8.code l5 hs5 ⟨trivial, trivial, trivial⟩) fun t9 o9 => ?_
  generalize hz5 : exec l5 z4 = z5 at o9
  have s5 : Same [13#5, 14#5, 15#5] z.G z5.G := by
    rw [← hz5]; exact s4.up (rd := 15#5) (by decide) _
  have M5 : z5.M = z.M := by rw [← hz5]; exact M4
  have g13_5 : z5.G 13#5 = L.extPtr + BitVec.ofNat 64 (32 * row) := by
    rw [← hz5]; exact g13_4
  have g14_5 : z5.G 14#5 = v.toBitVec - (L.ext row).vmAddr := by
    rw [← hz5]; exact g14_4
  have g15_5 : z5.G 15#5 = (L.ext row).len - (v.toBitVec - (L.ext row).vmAddr) := by
    rw [← hz5]; show up z4.G 15#5 (z4.G 15#5 - z4.G 14#5) 15#5 = _
    rw [up_self, g15_4, g14_4]
  have f5 : z5.F Cond.cc = some (decide (((L.ext row).len - (v.toBitVec - (L.ext row).vmAddr)).toNat < (z.G 4#5).toNat)) := by
    have : z5.F Cond.cc = some (decide ((z5.G 15#5).toNat < (z5.G 4#5).toNat)) := by
      rw [← hz5]; exact cc_of _ _
    rw [this, g15_5, s5 4#5 (by decide)]
  have hlen5_eq : (if wr then [encodeLoadWidth .b4 15#5 13#5 6#12, encodeUbfx64 15#5 15#5 0 2,
      Arm64Emit.encodeCmpImm64 15#5 1#12] ++ brOut Cond.ne hitWords else hitWords).length + 1 =
      (if wr then 5 else 1) + hitWords.length := by
    cases wr <;> simp [brOut] <;> omega
  refine Go.trans (o9.bc_fwd hbr5 f5 (by rw [hlen5_eq]; cases wr <;> simp at hLenTot hblt ⊢ <;> omega)) fun t10 o10 => ?_
  by_cases hc3 : ((L.ext row).len - (v.toBitVec - (L.ext row).vmAddr)).toNat < (z.G 4#5).toNat
  · simp only [hc3, decide_true, ↓reduceIte] at o10
    exact Go.refl ⟨z5, M5, s5, .inl (o10.cast (by rw [hLenTot, hlen5_eq]; cases wr <;> simp [l1, l3, l4, l5] <;> omega) rfl)⟩
  simp only [hc3, decide_false, Bool.false_eq_true, ↓reduceIte] at o10
  have h3 : (z.G 4#5).toNat ≤ ((L.ext row).len - (v.toBitVec - (L.ext row).vmAddr)).toNat := Nat.not_lt.mp hc3
  -- Block 6: optional writable permission check (`flags &&& 3 == 1`)
  cases wr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hsR5' hLenTot
    refine Go.refl ⟨z5, M5, s5, .inr ⟨_, row, o10, hsR5', ?_, hrow_lt, g13_5, g14_5, ⟨⟨h1, h2, h3⟩, fun h => absurd h (by decide)⟩⟩⟩
    rw [hLenTot]; simp [l1, l3, l4, l5]; omega
  | true =>
    simp only [↓reduceIte] at hsR5' hLenTot
    obtain ⟨hs6, hsR6⟩ := hsR5'.append
    obtain ⟨hbr6, hsHit⟩ := hsR6.cons
    let l6 : List Arm64Cold.I := [ldr 15#5 13#5 .b4 6#12, ubfx 15#5 15#5 0 2, cmpI 15#5 1#12]
    refine Go.trans (o10.code l6 hs6 ⟨trivial, trivial, trivial, trivial⟩) fun t11 o11 => ?_
    generalize hz6 : exec l6 z5 = z6 at o11
    have s6 : Same [13#5, 14#5, 15#5] z.G z6.G := by
      rw [← hz6]; exact (s5.up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _
    have M6 : z6.M = z.M := by rw [← hz6]; exact M5
    have g13_6 : z6.G 13#5 = L.extPtr + BitVec.ofNat 64 (32 * row) := by
      rw [← hz6]; exact g13_5
    have g14_6 : z6.G 14#5 = v.toBitVec - (L.ext row).vmAddr := by
      rw [← hz6]; exact g14_5
    have hflg6 : setWidth 64 (Memory.read_bytes 4 (z5.G 13#5 + zeroExtend 64 6#12 <<< 2) z5.M) =
        setWidth 64 (L.ext row).flags := by
      rw [g13_5, M5, show (zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide,
          ← o.mem_eq, ← Arm64Walk.read_state, hfl]
    have g15_6 : z6.G 15#5 = (evalUbfx64 (.ofBitVec (setWidth 64 (L.ext row).flags)) 0 2).toBitVec := by
      rw [← hz6]
      show (evalUbfx64 (.ofBitVec (setWidth 64 (Memory.read_bytes 4 (z5.G 13#5 + zeroExtend 64 6#12 <<< 2) z5.M))) 0 2).toBitVec = _
      rw [hflg6]
    have f6 : z6.F Cond.ne = some (z6.G 15#5 != BitVec.zeroExtend 64 1#12) := by
      rw [← hz6]; rfl
    refine Go.trans (o11.bc_fwd hbr6 f6 (by omega)) fun t12 o12 => ?_
    by_cases hperm : z6.G 15#5 = BitVec.zeroExtend 64 1#12
    · rw [bne_eq_false_iff_eq.mpr hperm] at o12
      simp only [Bool.false_eq_true, ↓reduceIte] at o12
      have hfl_ok : (L.ext row).flags &&& 3 = 1 :=
        (ubfx_low (L.ext row).flags 1 (by decide)).mp (g15_6.symm.trans (hperm.trans (by decide)))
      refine Go.refl ⟨z6, M6, s6, .inr ⟨_, row, o12, hsHit, ?_, hrow_lt, g13_6, g14_6, ⟨⟨h1, h2, h3⟩, fun _ => hfl_ok⟩⟩⟩
      rw [hLenTot]; simp [l1, l3, l4, l5, l6]; omega
    · rw [bne_iff_ne.mpr hperm] at o12
      simp only [↓reduceIte] at o12
      exact Go.refl ⟨z6, M6, s6, .inl (o12.cast (by rw [hLenTot]; simp [l1, l3, l4, l5, l6]; omega) rfl)⟩

/-- Resolve `[va, va + x4)` via `findSideWords`: either refuses to `body.length` or reaches `rest`
    with `WinPtr L m_g v.toNat n wr (z'.G out)` and only `{out, x13, x14, x15}` modified. -/
private theorem findSideWords_exec {ver : Version} {cfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {m_g : GuestMem} {F n : Nat}
    {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body rest : List (BitVec 32)} {va out : BitVec 5} {side : X64MemCall.Side} {wr : Bool}
    {v : UInt64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hs : SubAt body m (findSideWords va out side wr rest))
    (hend : m + (findSideWords va out side wr rest).length = body.length)
    (hblt : body.length < 400)
    (R : Ready ver env L m_g F z t) (hg : cfg.enableStackFrameGaps = false)
    (hva : z.G va = v.toBitVec) (hn : (z.G 4#5).toNat = n) (hpos : 0 < n) (hlt : n < 4096)
    (hva31 : va ≠ 31#5) (hout31 : out ≠ 31#5)
    (hva_not : va ∉ ([out, 13#5, 14#5, 15#5] : List (BitVec 5)))
    (hout_not : out ∉ ([0#5, 4#5, 13#5, 14#5, 15#5, 29#5] : List (BitVec 5))) :
    Go t (fun w => ∃ z', z'.M = z.M ∧ Same [out, 13#5, 14#5, 15#5] z.G z'.G ∧
      (On2 base img jStub body body.length z' w ∨
       ∃ m', On2 base img jStub body m' z' w ∧ SubAt body m' rest ∧
         m' + rest.length = body.length ∧ WinPtr L m_g v.toNat n wr (z'.G out))) := by
  have hv_lt := v.toNat_lt
  have eva : (z.G va).toNat = v.toNat := by rw [hva]; rfl
  have hout14 : out ≠ 14#5 := fun e => hout_not (by rw [e]; decide)
  have hout13 : out ≠ 13#5 := fun e => hout_not (by rw [e]; decide)
  have hout15 : out ≠ 15#5 := fun e => hout_not (by rw [e]; decide)
  have hout4 : 4#5 ≠ out := fun e => hout_not (by rw [← e]; decide)
  have hva_out : va ≠ out := fun e => hva_not (by rw [e]; simp)
  have hva14 : va ≠ 14#5 := fun e => hva_not (by rw [e]; simp)
  have hva15 : va ≠ 15#5 := fun e => hva_not (by rw [e]; simp)
  have h0_not : 0#5 ∉ ([out, 13#5, 14#5, 15#5] : List (BitVec 5)) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e
    · exact hout_not (by rw [← e]; decide)
    all_goals exact absurd e (by decide)
  have h4_not : 4#5 ∉ ([out, 13#5, 14#5, 15#5] : List (BitVec 5)) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e
    · exact hout_not (by rw [← e]; decide)
    all_goals exact absurd e (by decide)
  have h29_not : 29#5 ∉ ([out, 13#5, 14#5, 15#5] : List (BitVec 5)) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e
    · exact hout_not (by rw [← e]; decide)
    all_goals exact absurd e (by decide)
  have hva_1315 : va ∉ ([13#5, 14#5, 15#5] : List (BitVec 5)) := fun hm =>
    hva_not (List.mem_cons_of_mem _ hm)
  have hF_lt : (BitVec.ofNat 64 F).toNat = F := by
    have := R.room; have hsc := R.wf.stack_canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    rw [BitVec.toNat_ofNat]; omega
  -- Helper: flat region table lookup at `tag < 5`
  have flat_tbl : ∀ tag : Nat, tag < 5 →
      let entry := mkRegionTableEntry ver cfg (arenaFor default L) m_g wr tag
      let full := Memory.read_bytes 16 (z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + tag * 16)) z.M
      (entry.effLen ≠ 0 → extractLsb' 0 64 full = entry.adjBase) ∧
      (extractLsb' 64 64 full).toNat ≤ entry.effLen.toNat := fun tag htag => by
    have T := tables_loaded (arena := arenaFor default L) (cfg := cfg) R.mapped (by
      rw [o.onImg.gpr, R.fp, hF_lt]; exact R.tables) (arenaFor_ptr default L) hg wr tag (by omega)
    dsimp only at T ⊢
    rwa [o.onImg.gpr, Arm64Walk.read_state, o.mem_eq] at T
  unfold findSideWords at hs hend
  dsimp only at hs hend
  generalize sideTag side = tag at hs hend
  by_cases hfix : (decide (1 ≤ tag) && decide (tag ≤ 3)) = true
  · -- Fixed flat band (`1 ≤ tag ≤ 3`)
    rw [ite_eq_left hfix] at hs hend
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfix
    obtain ⟨hs1, hsR1⟩ := hs.append
    obtain ⟨hbr1, hsR1'⟩ := hsR1.cons
    let l1 : List Arm64Cold.I :=
      [ubfx 15#5 va 32 32 ⟨⟨by decide, hva31⟩, by decide, by decide, by decide⟩,
       cmpI 15#5 (BitVec.ofNat 12 tag)]
    refine Go.trans (o.code l1 hs1 ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
    generalize hz1 : exec l1 z = z1 at o1
    have s1 : Same [out, 13#5, 14#5, 15#5] z.G z1.G := by
      rw [← hz1]; exact (Same.refl _ _).up (rd := 15#5) (by simp) _
    have M1 : z1.M = z.M := by rw [← hz1]; rfl
    have f1 : z1.F Cond.ne = some (BitVec.ofNat 64 (v.toNat / 2 ^ 32) != zeroExtend 64 (BitVec.ofNat 12 tag)) := by
      rw [← hz1]; show some (up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G va)) 32 32).toBitVec 15#5 != _) = _
      rw [up_self, high32, eva]
    refine Go.trans (o1.bc_fwd hbr1 f1 (by simp [brOut] at hend ⊢; omega)) fun t2 o2 => ?_
    by_cases hband_eq : BitVec.ofNat 64 (v.toNat / 2 ^ 32) = zeroExtend 64 (BitVec.ofNat 12 tag)
    case neg =>
      rw [bne_iff_ne.mpr hband_eq] at o2
      simp only [↓reduceIte] at o2
      exact Go.refl ⟨z1, M1, s1, .inl (o2.cast (by simp [l1, brOut] at hend ⊢ <;> omega) rfl)⟩
    rw [bne_eq_false_iff_eq.mpr hband_eq] at o2
    simp only [Bool.false_eq_true, ↓reduceIte] at o2
    have hband : v.toNat / 2 ^ 32 = tag := by
      have := congrArg BitVec.toNat hband_eq
      rw [BitVec.toNat_ofNat, imm_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨hs2, hsR2⟩ := hsR1'.append
    obtain ⟨hbr2, hsR2'⟩ := hsR2.cons
    let entryOff : BitVec 7 := BitVec.ofNat 7 ((if wr then 10 else 0) + 2 * tag)
    let l2 : List Arm64Cold.I :=
      [ldp out 29#5 14#5 entryOff ⟨⟨hout31, by decide, by decide⟩, hout14⟩,
       ubfx 15#5 va 0 32 ⟨⟨by decide, hva31⟩, by decide, by decide, by decide⟩,
       addR 15#5 15#5 4#5,
       cmpR 14#5 15#5]
    refine Go.trans (o2.code l2 hs2 ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
    generalize hz2 : exec l2 z1 = z2 at o3
    have s2 : Same [out, 13#5, 14#5, 15#5] z.G z2.G := by
      rw [← hz2]
      exact (((s1.up (rd := out) (by simp) _).up (rd := 14#5) (by simp) _).up (rd := 15#5) (by simp) _).up (rd := 15#5) (by simp) _
    have M2 : z2.M = z.M := by rw [← hz2]; exact M1
    have hoff_eq : BitVec.signExtend 64 entryOff <<< 3 = BitVec.ofNat 64 ((if wr then 80 else 0) + tag * 16) := by
      have ht3 : tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
      rcases ht3 with rfl | rfl | rfl <;> cases wr <;> decide
    obtain ⟨T1, T2⟩ := flat_tbl tag (by omega)
    generalize hfull : Memory.read_bytes 16 (z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + tag * 16)) z.M = full at T1 T2
    have hrd : Memory.read_bytes 16 (z1.G 29#5 + signExtend 64 entryOff <<< 3) z1.M = full := by
      rw [s1 29#5 h29_not, M1, hoff_eq, hfull]
    have gOut : z2.G out = extractLsb' 0 64 full := by
      rw [← hz2]
      show up (up (up (up z1.G out _) 14#5 _) 15#5 _) 15#5 _ out = _
      rw [up_ne _ _ hout15, up_ne _ _ hout15, up_ne _ _ hout14, up_self, hrd]
    have g14 : z2.G 14#5 = extractLsb' 64 64 full := by
      rw [← hz2]
      exact congrArg (extractLsb' 64 64) hrd
    have g15_nat : (z2.G 15#5).toNat = v.toNat % 2 ^ 32 + n := by
      have e15 : z2.G 15#5 = (evalUbfx64 (.ofBitVec (z.G va)) 0 32).toBitVec + z.G 4#5 := by
        rw [← hz2]
        have h1 : up (up z1.G out (extractLsb' 0 64 (Memory.read_bytes 16 (z1.G 29#5 + signExtend 64 entryOff <<< 3) z1.M)))
            14#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z1.G 29#5 + signExtend 64 entryOff <<< 3) z1.M)) va = z.G va := by
          rw [up_ne _ _ hva14, up_ne _ _ hva_out, s1 va hva_not]
        have h2 : up (up (up z1.G out (extractLsb' 0 64 (Memory.read_bytes 16 (z1.G 29#5 + signExtend 64 entryOff <<< 3) z1.M)))
            14#5 (extractLsb' 64 64 (Memory.read_bytes 16 (z1.G 29#5 + signExtend 64 entryOff <<< 3) z1.M)))
            15#5 (evalUbfx64 (.ofBitVec (z.G va)) 0 32).toBitVec 4#5 = z.G 4#5 := by
          rw [up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ hout4, s1 4#5 h4_not]
        exact congr (congrArg (fun x : BitVec 64 => HAdd.hAdd (evalUbfx64 (.ofBitVec x) 0 32).toBitVec) h1) h2
      rw [e15, low32, eva, BitVec.toNat_add, BitVec.toNat_ofNat, hn]; omega
    have f2 : z2.F Cond.cc = some (decide ((z2.G 14#5).toNat < v.toNat % 2 ^ 32 + n)) := by
      have : z2.F Cond.cc = some (decide ((z2.G 14#5).toNat < (z2.G 15#5).toNat)) := by
        rw [← hz2]; exact cc_of _ _
      rw [this, g15_nat]
    refine Go.trans (o3.bc_fwd hbr2 f2 (by simp [brOut] at hend ⊢; omega)) fun t4 o4 => ?_
    by_cases hlim : (z2.G 14#5).toNat < v.toNat % 2 ^ 32 + n
    · simp only [hlim, decide_true, ↓reduceIte] at o4
      exact Go.refl ⟨z2, M2, s2, .inl (o4.cast (by simp [l1, l2, brOut] at hend ⊢ <;> omega) rfl)⟩
    simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte] at o4
    obtain ⟨hadd0, hsRest⟩ := hsR2'.cons
    refine Go.mono (o4.one (addR out out va ⟨hout31, hout31, hva31⟩) hadd0 trivial) fun w ow => ?_
    refine ⟨(addR out out va ⟨hout31, hout31, hva31⟩).f z2, M2, s2.up (rd := out) (by simp) _, .inr ⟨_, ow, hsRest, by simp [l1, l2, brOut] at hend ⊢ <;> omega, ?_⟩⟩
    show WinPtr L m_g v.toNat n wr (up z2.G out (z2.G out + z2.G va) out)
    rw [up_self, s2 va hva_not, hva,
        show v.toBitVec = BitVec.ofNat 64 v.toNat by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]; rfl]
    exact entry_win (arenaFor_ptr default L) (by omega) hpos
      (fun h => gOut.trans (hband ▸ T1 (hband ▸ h)))
      (lim := z2.G 14#5) (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat g14)) (hband ▸ T2)) (by omega)
  · -- `.any`: `flatAnyBlock ++ (tryWay0Block ++ tryWay1Words)`
    rw [ite_eq_right hfix] at hs hend
    obtain ⟨hsFlat, hsExt⟩ := hs.append
    obtain ⟨hsW0, hsW1⟩ := hsExt.append
    have hflat_len : (flatAnyBlock va out wr ((tryWay0Block va out wr).length + way1WordsLen wr)).length = 11 :=
      flatAnyBlock_length _ _ _ _
    have hw0_len := tryWay0Block_length va out wr
    have hw1_len := tryWay1Words_length va out wr rest
    have hsRest_at : SubAt body (m + 11 + (tryWay0Block va out wr).length + way1WordsLen wr) rest := by
      have hsW1' : SubAt body (m + 11 + (tryWay0Block va out wr).length) (tryWay1Words va out wr rest) := by
        rwa [hflat_len] at hsW1
      exact tryWay1Words_suffix body _ va out wr rest hsW1'
    have hRestEnd : m + 11 + (tryWay0Block va out wr).length + way1WordsLen wr + rest.length = body.length := by
      rw [List.length_append, List.length_append, hflat_len, hw1_len] at hend; omega
    -- Run `tryWay0Block ++ tryWay1Words` from `m + 11`
    have runExt : ∀ {z1 : Sy} {t1 : ArmState},
        On2 base img jStub body (m + 11) z1 t1 →
        z1.M = z.M → Same [out, 13#5, 14#5, 15#5] z.G z1.G →
        Go t1 (fun w => ∃ z', z'.M = z.M ∧ Same [out, 13#5, 14#5, 15#5] z.G z'.G ∧
          (On2 base img jStub body body.length z' w ∨
           ∃ m', On2 base img jStub body m' z' w ∧ SubAt body m' rest ∧
             m' + rest.length = body.length ∧ WinPtr L m_g v.toNat n wr (z'.G out))) := by
      intro z1 t1 o1 hM1 hs1
      have hm1 : GuestMapped ver env L m_g t1 :=
        R.mapped.frame (fun _ _ _ _ _ => congrFun (o1.mem_eq.trans (hM1.trans o.mem_eq.symm)) _)
          (fun _ _ => congrFun (o1.mem_eq.trans (hM1.trans o.mem_eq.symm)) _)
      have hsW0' : SubAt body (m + 11) (wayProbeBody va 140#12 wr
          [encodeLoadWidth .b8 out 13#5 2#12, encodeAddReg64 out out 14#5,
           encodeB (BitVec.ofInt 26 (Int.ofNat (way1WordsLen wr + 1)))]) := by
        rwa [hflat_len] at hsW0
      have hw0_eq : (wayProbeBody va 140#12 wr
          [encodeLoadWidth .b8 out 13#5 2#12, encodeAddReg64 out out 14#5,
           encodeB (BitVec.ofInt 26 (Int.ofNat (way1WordsLen wr + 1)))]).length = (tryWay0Block va out wr).length := rfl
      refine Go.trans (wayProbeBody_exec o1 hsW0' (by rw [hw0_eq, hw0_len]; cases wr <;> decide)
        hm1 ((hs1 0#5 h0_not).trans R.ctx) ((hs1 va hva_not).trans hva) hva31 hva_1315)
        fun t2 ⟨z2, hM2, hs2, hres2⟩ => ?_
      have s12 : Same [out, 13#5, 14#5, 15#5] z.G z2.G := hs1.trans (hs2.mono (fun _ h => List.mem_cons_of_mem _ h))
      have M12 : z2.M = z.M := hM2.trans hM1
      rcases hres2 with oMiss0 | ⟨mHit0, row0, oHit0, hsHit0, hmHit0, hrow0, g13_0, g14_0, hHold0⟩
      · -- Way0 missed -> run Way1 (`tryWay1Words`)
        have oMiss0' : On2 base img jStub body (m + 11 + (tryWay0Block va out wr).length) z2 t2 :=
          oMiss0.cast (by rw [hw0_eq]) rfl
        have hm2 : GuestMapped ver env L m_g t2 :=
          R.mapped.frame (fun _ _ _ _ _ => congrFun (oMiss0'.mem_eq.trans (M12.trans o.mem_eq.symm)) _)
            (fun _ _ => congrFun (oMiss0'.mem_eq.trans (M12.trans o.mem_eq.symm)) _)
        have hsW1' : SubAt body (m + 11 + (tryWay0Block va out wr).length)
            (wayProbeBody va 141#12 wr ([encodeLoadWidth .b8 out 13#5 2#12, encodeAddReg64 out out 14#5] ++ rest)) := by
          rwa [hflat_len] at hsW1
        have hw1_eq : (wayProbeBody va 141#12 wr
            ([encodeLoadWidth .b8 out 13#5 2#12, encodeAddReg64 out out 14#5] ++ rest)).length =
            (tryWay1Words va out wr rest).length := rfl
        refine Go.trans (wayProbeBody_exec oMiss0' hsW1' (by rw [hw1_eq]; rw [List.length_append, List.length_append, hflat_len] at hend; omega)
          hm2 ((s12 0#5 h0_not).trans R.ctx) ((s12 va hva_not).trans hva) hva31 hva_1315)
          fun t3 ⟨z3, hM3, hs3, hres3⟩ => ?_
        have s13 : Same [out, 13#5, 14#5, 15#5] z.G z3.G := s12.trans (hs3.mono (fun _ h => List.mem_cons_of_mem _ h))
        have M13 : z3.M = z.M := hM3.trans M12
        rcases hres3 with oMiss1 | ⟨mHit1, row1, oHit1, hsHit1, hmHit1, hrow1, g13_1, g14_1, hHold1⟩
        · exact Go.refl ⟨z3, M13, s13, .inl (oMiss1.cast (by rw [hw1_eq, hw1_len]; omega) rfl)⟩
        · obtain ⟨hsH1, hsRest1⟩ := hsHit1.append
          let lH1 : List Arm64Cold.I := [ldr out 13#5 .b8 2#12 ⟨hout31, by decide⟩, addR out out 14#5 ⟨hout31, hout31, by decide⟩]
          refine Go.mono (oHit1.code lH1 hsH1 ⟨trivial, trivial, trivial⟩) fun w ow => ?_
          refine ⟨exec lH1 z3, M13, (s13.up (rd := out) (by simp) _).up (rd := out) (by simp) _,
            .inr ⟨_, ow, hsRest1, by rw [List.length_append, hw1_eq, hw1_len] at hmHit1; simp only [lH1, List.length_cons, List.length_nil] at hmHit1 ⊢; omega, ?_⟩⟩
          have he1 := (entry_of_mapped R.mapped hrow1).1
          have hhost : setWidth 64 (Memory.read_bytes 8 (z3.G 13#5 + zeroExtend 64 2#12 <<< 3) z3.M) = (L.ext row1).hostPtr := by
            rw [BitVec.setWidth_eq, g13_1, M13, show (zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide,
                ← o.mem_eq, ← Arm64Walk.read_state]; exact he1.host
          have hHold1' : Holding L wr v.toBitVec (z.G 4#5) row1 := by
            rwa [s12 4#5 h4_not] at hHold1
          show WinPtr L m_g v.toNat n wr (up (up z3.G out _) out (up z3.G out _ out + up z3.G out _ 14#5) out)
          rw [up_self, up_self, up_ne _ _ hout14.symm]
          show WinPtr L m_g v.toNat n wr (setWidth 64 (Memory.read_bytes 8 (z3.G 13#5 + zeroExtend 64 2#12 <<< 3) z3.M) + z3.G 14#5)
          rw [hhost, g14_1, ← hn]
          exact winPtr_holding hrow1 hHold1'
      · -- Way0 hit -> load hostPtr, add offset, jump over Way1 onto `rest`
        obtain ⟨hL0, hsH0'⟩ := hsHit0.cons
        obtain ⟨hA0, hsB0⟩ := hsH0'.cons
        obtain ⟨hB0, -⟩ := hsB0.cons
        refine Go.trans (oHit0.one (ldr out 13#5 .b8 2#12 ⟨hout31, by decide⟩) hL0 trivial) fun t3 o3 => ?_
        refine Go.trans (o3.one (addR out out 14#5 ⟨hout31, hout31, by decide⟩) hA0 trivial) fun t4 o4 => ?_
        refine Go.mono (o4.b_fwd hB0 (by cases wr <;> simp [way1WordsLen])) fun w ow => ?_
        have hmEnd0 : mHit0 + 1 + 1 + (way1WordsLen wr + 1) = m + 11 + (tryWay0Block va out wr).length + way1WordsLen wr := by
          rw [hw0_eq] at hmHit0; simp only [List.length_cons, List.length_nil] at hmHit0; omega
        refine ⟨(addR out out 14#5 ⟨hout31, hout31, by decide⟩).f ((ldr out 13#5 .b8 2#12 ⟨hout31, by decide⟩).f z2), M12, (s12.up (rd := out) (by simp) _).up (rd := out) (by simp) _,
          .inr ⟨_, ow.cast hmEnd0 rfl, hsRest_at, hRestEnd, ?_⟩⟩
        have he0 := (entry_of_mapped R.mapped hrow0).1
        have hhost : setWidth 64 (Memory.read_bytes 8 (z2.G 13#5 + zeroExtend 64 2#12 <<< 3) z2.M) = (L.ext row0).hostPtr := by
          rw [BitVec.setWidth_eq, g13_0, M12, show (zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide,
              ← o.mem_eq, ← Arm64Walk.read_state]; exact he0.host
        have hHold0' : Holding L wr v.toBitVec (z.G 4#5) row0 := by
          rwa [hs1 4#5 h4_not] at hHold0
        show WinPtr L m_g v.toNat n wr (up (up z2.G out _) out (up z2.G out _ out + up z2.G out _ 14#5) out)
        rw [up_self, up_self, up_ne _ _ hout14.symm]
        show WinPtr L m_g v.toNat n wr (setWidth 64 (Memory.read_bytes 8 (z2.G 13#5 + zeroExtend 64 2#12 <<< 3) z2.M) + z2.G 14#5)
        rw [hhost, g14_0, ← hn]
        exact winPtr_holding hrow0 hHold0'
    -- Now run `flatAnyBlock`
    unfold flatAnyBlock at hsFlat
    obtain ⟨hsF1, hsFR1⟩ := hsFlat.append
    obtain ⟨hbrF1, hsFR1'⟩ := hsFR1.cons
    let lF1 : List Arm64Cold.I :=
      [ubfx 15#5 va 32 32 ⟨⟨by decide, hva31⟩, by decide, by decide, by decide⟩,
       cmpI 15#5 4#12]
    refine Go.trans (o.code lF1 hsF1 ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
    generalize hzF1 : exec lF1 z = zF1 at o1
    have sF1 : Same [out, 13#5, 14#5, 15#5] z.G zF1.G := by
      rw [← hzF1]; exact (Same.refl _ _).up (rd := 15#5) (by simp) _
    have MF1 : zF1.M = z.M := by rw [← hzF1]; rfl
    have g15_F1 : zF1.G 15#5 = BitVec.ofNat 64 (v.toNat / 2 ^ 32) := by
      rw [← hzF1]; show up z.G 15#5 (evalUbfx64 (.ofBitVec (z.G va)) 32 32).toBitVec 15#5 = _
      rw [up_self, high32, eva]
    have fF1 : zF1.F Cond.hi = some (decide (4 < v.toNat / 2 ^ 32)) := by
      have : zF1.F Cond.hi = some (decide ((zeroExtend 64 4#12).toNat < (zF1.G 15#5).toNat)) := by
        rw [← hzF1]; exact hi_of _ _
      have hw : (BitVec.ofNat 64 (v.toNat / 2 ^ 32)).toNat = v.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [this, g15_F1, imm_toNat, hw]; rfl
    have hF1_len : ([encodeAddReg64 15#5 29#5 15#5 0#2 4#6,
        encodeLdp64Signed out 14#5 15#5 (if wr then 10#7 else 0#7),
        encodeUbfx64 15#5 va 0 32, encodeAddReg64 15#5 15#5 4#5, encodeCmpReg64 14#5 15#5] ++
        brOut Cond.cc [encodeAddReg64 out out va,
          encodeB (BitVec.ofInt 26 (Int.ofNat ((tryWay0Block va out wr).length + way1WordsLen wr + 1)))]).length + 1 = 9 := by
      simp [brOut]
    refine Go.trans (o1.bc_fwd hbrF1 fF1 (by rw [hF1_len]; decide)) fun t2 o2 => ?_
    by_cases hhi : 4 < v.toNat / 2 ^ 32
    · simp only [hhi, decide_true, ↓reduceIte] at o2
      exact runExt (o2.cast (by simp [lF1, brOut] <;> omega) rfl) MF1 sF1
    simp only [hhi, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
    obtain ⟨hsF2, hsFR2⟩ := hsFR1'.append
    obtain ⟨hbrF2, hsHitF⟩ := hsFR2.cons
    let tblOff : BitVec 7 := if wr then 10#7 else 0#7
    let lF2 : List Arm64Cold.I :=
      [addLsl 15#5 29#5 15#5 4#6,
       ldp out 15#5 14#5 tblOff ⟨⟨hout31, by decide, by decide⟩, hout14⟩,
       ubfx 15#5 va 0 32 ⟨⟨by decide, hva31⟩, by decide, by decide, by decide⟩,
       addR 15#5 15#5 4#5,
       cmpR 14#5 15#5]
    refine Go.trans (o2.code lF2 hsF2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
    generalize hzF2 : exec lF2 zF1 = zF2 at o3
    have sF2 : Same [out, 13#5, 14#5, 15#5] z.G zF2.G := by
      rw [← hzF2]
      exact ((((sF1.up (rd := 15#5) (by simp) _).up (rd := out) (by simp) _).up (rd := 14#5) (by simp) _).up (rd := 15#5) (by simp) _).up (rd := 15#5) (by simp) _
    have MF2 : zF2.M = z.M := by rw [← hzF2]; exact MF1
    have hea : z.G 29#5 + (BitVec.ofNat 64 (v.toNat / 2 ^ 32) <<< (4#6 : BitVec 6).toNat) +
        BitVec.signExtend 64 tblOff <<< 3 =
        z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + v.toNat / 2 ^ 32 * 16) := by
      rw [BitVec.add_assoc]; congr 1
      have h5 : v.toNat / 2 ^ 32 = 0 ∨ v.toNat / 2 ^ 32 = 1 ∨ v.toNat / 2 ^ 32 = 2 ∨
          v.toNat / 2 ^ 32 = 3 ∨ v.toNat / 2 ^ 32 = 4 := by omega
      rcases h5 with h | h | h | h | h <;> rw [h] <;> cases wr <;> decide
    obtain ⟨T1, T2⟩ := flat_tbl (v.toNat / 2 ^ 32) (by omega)
    generalize hfull : Memory.read_bytes 16 (z.G 29#5 + BitVec.ofNat 64 ((if wr then 80 else 0) + v.toNat / 2 ^ 32 * 16)) z.M = full at T1 T2
    have hrd : Memory.read_bytes 16 (zF1.G 29#5 + (zF1.G 15#5 <<< (4#6 : BitVec 6).toNat) + signExtend 64 tblOff <<< 3) zF1.M = full := by
      rw [sF1 29#5 h29_not, g15_F1, MF1, hea, hfull]
    have gOut : zF2.G out = extractLsb' 0 64 full := by
      rw [← hzF2]
      show up (up (up (up (up zF1.G 15#5 _) out _) 14#5 _) 15#5 _) 15#5 _ out = _
      rw [up_ne _ _ hout15, up_ne _ _ hout15, up_ne _ _ hout14, up_self]
      exact congrArg (extractLsb' 0 64) hrd
    have g14 : zF2.G 14#5 = extractLsb' 64 64 full := by
      rw [← hzF2]
      exact congrArg (extractLsb' 64 64) hrd
    have g15_nat : (zF2.G 15#5).toNat = v.toNat % 2 ^ 32 + n := by
      have e15 : zF2.G 15#5 = (evalUbfx64 (.ofBitVec (z.G va)) 0 32).toBitVec + z.G 4#5 := by
        rw [← hzF2]
        let RD := Memory.read_bytes 16 (zF1.G 29#5 + (zF1.G 15#5 <<< (4#6 : BitVec 6).toNat) + signExtend 64 tblOff <<< 3) zF1.M
        have h1 : up (up (up zF1.G 15#5 (zF1.G 29#5 + (zF1.G 15#5 <<< (4#6 : BitVec 6).toNat))) out (extractLsb' 0 64 RD)) 14#5
            (extractLsb' 64 64 RD) va = z.G va := by
          rw [up_ne _ _ hva14, up_ne _ _ hva_out, up_ne _ _ hva15, sF1 va hva_not]
        have h2 : up (up (up (up zF1.G 15#5 (zF1.G 29#5 + (zF1.G 15#5 <<< (4#6 : BitVec 6).toNat))) out (extractLsb' 0 64 RD)) 14#5
            (extractLsb' 64 64 RD)) 15#5 (evalUbfx64 (.ofBitVec (z.G va)) 0 32).toBitVec 4#5 = z.G 4#5 := by
          rw [up_ne _ _ (by decide), up_ne _ _ (by decide), up_ne _ _ hout4, up_ne _ _ (by decide), sF1 4#5 h4_not]
        exact congr (congrArg (fun x : BitVec 64 => HAdd.hAdd (evalUbfx64 (.ofBitVec x) 0 32).toBitVec) h1) h2
      rw [e15, low32, eva, BitVec.toNat_add, BitVec.toNat_ofNat, hn]; omega
    have fF2 : zF2.F Cond.cc = some (decide ((zF2.G 14#5).toNat < v.toNat % 2 ^ 32 + n)) := by
      have : zF2.F Cond.cc = some (decide ((zF2.G 14#5).toNat < (zF2.G 15#5).toNat)) := by
        rw [← hzF2]; exact cc_of _ _
      rw [this, g15_nat]
    refine Go.trans (o3.bc_fwd hbrF2 fF2 (by simp)) fun t4 o4 => ?_
    by_cases hlim : (zF2.G 14#5).toNat < v.toNat % 2 ^ 32 + n
    · simp only [hlim, decide_true, ↓reduceIte] at o4
      exact runExt (o4.cast (by simp [lF1, lF2] <;> omega) rfl) MF2 sF2
    simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte] at o4
    obtain ⟨haddF, hsBF⟩ := hsHitF.cons
    obtain ⟨hbF, -⟩ := hsBF.cons
    refine Go.trans (o4.one (addR out out va ⟨hout31, hout31, hva31⟩) haddF trivial) fun t5 o5 => ?_
    refine Go.mono (o5.b_fwd hbF (by rw [hw0_len]; cases wr <;> simp [way1WordsLen])) fun w ow => ?_
    refine ⟨(addR out out va ⟨hout31, hout31, hva31⟩).f zF2, MF2, sF2.up (rd := out) (by simp) _,
      .inr ⟨_, ow.cast (by simp [lF1, lF2] <;> omega) rfl, hsRest_at, hRestEnd, ?_⟩⟩
    show WinPtr L m_g v.toNat n wr (up zF2.G out (zF2.G out + zF2.G va) out)
    rw [up_self, sF2 va hva_not, hva,
        show v.toBitVec = BitVec.ofNat 64 v.toNat by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]; rfl]
    exact entry_win (arenaFor_ptr default L) (by omega) hpos
      (fun h => gOut.trans (T1 h))
      (lim := zF2.G 14#5) (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat g14)) T2) (by omega)

/-! ## 5. Non-Overlap, Unrolled & Looped Copy/Set Bodies -/

private theorem apartWords_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body rest : List (BitVec 32)} {v1 v2 : UInt64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hs : SubAt body m (apartWords rest))
    (hend : m + (apartWords rest).length = body.length) (hblt : body.length < 400)
    (h1 : z.G 2#5 = v1.toBitVec) (h2 : z.G 3#5 = v2.toBitVec) (hn : (z.G 4#5).toNat = n) :
    Go t (fun w => ∃ z', z'.M = z.M ∧ Same [14#5] z.G z'.G ∧
      (On2 base img jStub body body.length z' w ∨
       (On2 base img jStub body (m + 6) z' w ∧ SubAt body (m + 6) rest ∧
        (m + 6) + rest.length = body.length ∧
        (v1.toNat + n ≤ v2.toNat ∨ v2.toNat + n ≤ v1.toNat) ∧
        ¬ absDiffU64 v1 v2 < UInt64.ofNat n))) := by
  have h1lt := v1.toNat_lt
  have h2lt := v2.toNat_lt
  unfold apartWords at hs hend
  obtain ⟨hs1, hsR1⟩ := hs.append
  obtain ⟨hbr1, hsR1'⟩ := hsR1.cons
  refine Go.trans (o.code [subR 14#5 2#5 3#5, cmpR 14#5 4#5] hs1 ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hz1 : exec [subR 14#5 2#5 3#5, cmpR 14#5 4#5] z = z1 at o1
  have s1 : Same [14#5] z.G z1.G := by rw [← hz1]; exact (Same.refl _ _).up (rd := 14#5) (by decide) _
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  have f1 : z1.F Cond.cc = some (decide ((v1 - v2).toNat < n)) := by
    have : z1.F Cond.cc = some (decide ((up z.G 14#5 (z.G 2#5 - z.G 3#5) 14#5).toNat < (z.G 4#5).toNat)) := by
      rw [← hz1]; exact cc_of _ _
    rw [this, up_self, h1, h2, hn]; rfl
  refine Go.trans (o1.bc_fwd hbr1 f1 (by simp [brOut] at hend ⊢; omega)) fun t2 o2 => ?_
  by_cases hd1 : (v1 - v2).toNat < n
  · simp only [hd1, decide_true, ↓reduceIte] at o2
    exact Go.refl ⟨z1, M1, s1, .inl (o2.cast (by simp [brOut] at hend ⊢ <;> omega) rfl)⟩
  simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
  have hd1' : n ≤ (v1 - v2).toNat := Nat.not_lt.mp hd1
  obtain ⟨hs2, hsR2⟩ := hsR1'.append
  obtain ⟨hbr2, hsRest⟩ := hsR2.cons
  refine Go.trans (o2.code [subR 14#5 3#5 2#5, cmpR 14#5 4#5] hs2 ⟨trivial, trivial, trivial⟩) fun t3 o3 => ?_
  generalize hz2 : exec [subR 14#5 3#5 2#5, cmpR 14#5 4#5] z1 = z2 at o3
  have s2 : Same [14#5] z.G z2.G := by rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have f2 : z2.F Cond.cc = some (decide ((v2 - v1).toNat < n)) := by
    have : z2.F Cond.cc = some (decide ((up z1.G 14#5 (z1.G 3#5 - z1.G 2#5) 14#5).toNat < (z1.G 4#5).toNat)) := by
      rw [← hz2]; exact cc_of _ _
    rw [this, up_self, s1 3#5 (by decide), s1 2#5 (by decide), s1 4#5 (by decide), h1, h2, hn]; rfl
  refine Go.trans (o3.bc_fwd hbr2 f2 (by simp [brOut] at hend ⊢; omega)) fun t4 o4 => ?_
  by_cases hd2 : (v2 - v1).toNat < n
  · simp only [hd2, decide_true, ↓reduceIte] at o4
    exact Go.refl ⟨z2, M2, s2, .inl (o4.cast (by simp [brOut] at hend ⊢ <;> omega) rfl)⟩
  simp only [hd2, decide_false, Bool.false_eq_true, ↓reduceIte] at o4
  have hd2' : n ≤ (v2 - v1).toNat := Nat.not_lt.mp hd2
  have hvdisj : v1.toNat + n ≤ v2.toNat ∨ v2.toNat + n ≤ v1.toNat := by
    by_cases hle : v1.toNat ≤ v2.toNat
    · have hsub : (v2 - v1).toNat = v2.toNat - v1.toNat :=
        UInt64.toNat_sub_of_le v2 v1 (UInt64.le_iff_toNat_le.mpr hle)
      exact .inl (by omega)
    · have hsub : (v1 - v2).toNat = v1.toNat - v2.toNat :=
        UInt64.toNat_sub_of_le v1 v2 (UInt64.le_iff_toNat_le.mpr (by omega))
      exact .inr (by omega)
  have habs : ¬ absDiffU64 v1 v2 < UInt64.ofNat n := by
    unfold absDiffU64
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
    have hmod : n % UInt64.size ≤ n := Nat.mod_le _ _
    split <;> omega
  exact Go.refl ⟨z2, M2, s2, .inr ⟨o4.cast (by simp <;> omega) rfl,
    hsRest.cast (by simp <;> omega),
    by simp [brOut] at hend <;> omega, hvdisj, habs⟩⟩

/-- Guest virtual disjointness of two mapped windows implies host physical disjointness. -/
private theorem host_disj_of_guest_disj {ver : Version} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {t : ArmState} {va vb n : Nat} {wa wb : Bool} {D S : BitVec 64}
    (hm : GuestMapped ver env L m t)
    (wD : WinPtr L m va n wa D) (wS : WinPtr L m vb n wb S)
    (hvd : va + n ≤ vb ∨ vb + n ≤ va) :
    D.toNat + n ≤ S.toNat ∨ S.toNat + n ≤ D.toNat := by
  haveI := hm.policy_ok
  obtain ⟨o1, hv1, hne1, lo1, hi1, -, he1⟩ := wD.region hm.ext_ok
  obtain ⟨o2, hv2, hne2, lo2, hi2, -, he2⟩ := wS.region hm.ext_ok
  have hc1 := hm.owned_canon _ (owns_of_valid hv1)
  have hc2 := hm.owned_canon _ (owns_of_valid hv2)
  rw [X64HostOracle.span_of_ne hne1] at hc1
  rw [X64HostOracle.span_of_ne hne2] at hc2
  unfold HostSpan.canonicalLa48 la48UserLimit at hc1 hc2
  dsimp only at hc1 hc2
  have hD : D.toNat = (L.base o1).toNat + (va - (regionOf m o1).vaddr.toNat) := by
    rw [he1]
    show (L.base o1 + BitVec.ofNat 64 (va - (regionOf m o1).vaddr.toNat)).toNat = _
    exact add_toNat (by omega)
  have hS : S.toNat = (L.base o2).toNat + (vb - (regionOf m o2).vaddr.toNat) := by
    rw [he2]
    show (L.base o2 + BitVec.ofNat 64 (vb - (regionOf m o2).vaddr.toNat)).toNat = _
    exact add_toNat (by omega)
  by_cases hEq : o1 = o2
  · subst hEq; omega
  · have hd := hm.apart o1 o2 hv1 hv2 hEq
    rw [X64HostOracle.span_of_ne hne1, X64HostOracle.span_of_ne hne2] at hd
    unfold HostSpan.disjoint at hd; dsimp only at hd
    omega

/-- Writing `w` bytes at `D + (n - w)` on top of `Done M0 M D V 0 k` (with `n - w ≤ k ≤ n`)
    completes `Done M0 M' D V 0 n`. -/
private theorem Done.overlap_tail {M0 M : Memory} {D : BitVec 64} {V : Nat → BitVec 8}
    {k w n : Nat} {v : BitVec (w * 8)}
    (h : Done M0 M D V 0 k) (h1 : n - w ≤ k) (h2 : k ≤ n) (hw : w ≤ n) (hw0 : 0 < w)
    (hf : D.toNat + n ≤ 2 ^ 64)
    (hv : ∀ i, i < w → v.extractLsByte i = V (n - w + i)) :
    Done M0 (Memory.write_bytes w (D + BitVec.ofNat 64 (n - w)) v M) D V 0 n := fun x => by
  have ha : (D + BitVec.ofNat 64 (n - w)).toNat = D.toNat + (n - w) := add_toNat (by omega)
  by_cases hx : D.toNat + (n - w) ≤ x.toNat ∧ x.toNat < D.toNat + n
  · rw [write_in (by omega) (by omega) (by omega), ite_eq_left (by omega), hv _ (by omega)]
    congr 1; omega
  · rw [write_out (by omega) (by omega), h x]
    by_cases h' : D.toNat + 0 ≤ x.toNat ∧ x.toNat < D.toNat + k
    · rw [ite_eq_left h', ite_eq_left (by omega)]
    · rw [ite_eq_right h', ite_eq_right (by omega)]

private theorem signExtend_2q_shl3 {q : Nat} (hq : q < 16) :
    BitVec.signExtend 64 (BitVec.ofNat 7 (2 * q)) <<< 3 = BitVec.ofNat 64 (16 * q) := by
  have h : ∀ k : Fin 16, BitVec.signExtend 64 (BitVec.ofNat 7 (2 * k.val)) <<< 3 = BitVec.ofNat 64 (16 * k.val) := by
    decide
  exact h ⟨q, hq⟩

private theorem zeroExtend_ofNat12 {d : Nat} (hd : d < 4096) :
    BitVec.zeroExtend 64 (BitVec.ofNat 12 d) = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]

private theorem two_extract_fill {x : BitVec 64} {b : BitVec 8}
    (h : ∀ i, i < 8 → x.extractLsByte i = b) {i : Nat} (hi : i < 16) :
    (two x x).extractLsByte i = b := by
  by_cases h8 : i < 8
  · rw [← h i h8]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    unfold two
    rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp [show i * 8 + j < 64 by omega]
  · rw [← h (i - 8) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    unfold two
    rw [BitVec.getLsbD_extractLsByte, BitVec.getLsbD_extractLsByte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp only [show ¬ i * 8 + j < 64 by omega, decide_false, Bool.cond_false]
    rw [show i * 8 + j - 64 = (i - 8) * 8 + j by omega]
    simp

private theorem copyPairs_exec {base : BitVec 64} {img : ByteArray} {jStub n : Nat}
    {body : List (BitVec 32)} {D S : BitVec 64}
    (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64)
    (hdisj : D.toNat + n ≤ S.toNat ∨ S.toNat + n ≤ D.toNat) :
    ∀ (c m : Nat) {z : Sy} {t : ArmState},
      c ≤ 16 → 16 * c ≤ n →
      On2 base img jStub body m z t →
      SubAt body m ((List.range c).flatMap fun q =>
        [encodeLdp64Signed 14#5 15#5 13#5 (BitVec.ofNat 7 (2 * q)),
         encodeStp64Signed 14#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))]) →
      z.G 13#5 = S → z.G 16#5 = D →
      Go t (fun v => ∃ z', On2 base img jStub body (m + 2 * c) z' v ∧
        z'.G 13#5 = S ∧ z'.G 16#5 = D ∧ Same [14#5, 15#5] z.G z'.G ∧
        Done z.M z'.M D (bytesAt z.M S) 0 (16 * c)) := by
  intro c
  induction c with
  | zero =>
    intro m z t _ _ o _ h13 h16
    exact Go.refl ⟨z, o.cast (by omega) rfl, h13, h16, Same.refl _ _, Done.none _ _ _ _⟩
  | succ c ih =>
    intro m z t hc hcn o hs h13 h16
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
    obtain ⟨hsPref, hsLast⟩ := hs.append
    have hlenP : ((List.range c).flatMap fun q =>
        [encodeLdp64Signed 14#5 15#5 13#5 (BitVec.ofNat 7 (2 * q)),
         encodeStp64Signed 14#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))]).length = 2 * c := by
      rw [length_flatMap_const _ _ 2 (fun _ => rfl), List.length_range]; omega
    rw [hlenP] at hsLast
    refine Go.trans (ih m (by omega) (by omega) o hsPref h13 h16) fun t1 ⟨z1, o1, g13, g16, s1, d1⟩ => ?_
    let imm : BitVec 7 := BitVec.ofNat 7 (2 * c)
    let lPair : List Arm64Cold.I := [ldp 14#5 13#5 15#5 imm, stp 14#5 16#5 15#5 imm]
    refine Go.mono (o1.code lPair hsLast ⟨trivial, trivial, trivial⟩) fun v ov => ?_
    refine ⟨_, ov.cast (by simp [lPair] <;> omega) rfl,
      g13,
      g16,
      (s1.up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _, ?_⟩
    show Done z.M (Memory.write_bytes 16 (z1.G 16#5 + signExtend 64 imm <<< 3)
      (two (extractLsb' 0 64 (Memory.read_bytes 16 (z1.G 13#5 + signExtend 64 imm <<< 3) z1.M))
           (extractLsb' 64 64 (Memory.read_bytes 16 (z1.G 13#5 + signExtend 64 imm <<< 3) z1.M))) z1.M)
      D (bytesAt z.M S) 0 (16 * (c + 1))
    rw [stored_pair, g13, g16, signExtend_2q_shl3 (by omega), show 16 * (c + 1) = 16 * c + 16 by omega]
    exact d1.above (by omega) (by omega) (by decide) (fresh d1 (by decide) (by omega) (by omega))

private theorem copyUnroll_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body : List (BitVec 32)} {D S : BitVec 64} {z : Sy} {t : ArmState}
    (hn8 : 8 ≤ n) (hn256 : n ≤ 256)
    (hS : S.toNat + n ≤ 2 ^ 64) (hD : D.toNat + n ≤ 2 ^ 64)
    (hdisj : D.toNat + n ≤ S.toNat ∨ S.toNat + n ≤ D.toNat)
    (o : On2 base img jStub body m z t)
    (hs : SubAt body m (copyUnrollWords n))
    (h13 : z.G 13#5 = S) (h16 : z.G 16#5 = D) :
    Go t (fun v => ∃ z', On2 base img jStub body (m + (copyUnrollWords n).length) z' v ∧
      Same clob z.G z'.G ∧ Done z.M z'.M D (bytesAt z.M S) 0 n) := by
  unfold copyUnrollWords at hs ⊢
  by_cases heq8 : (n == 8) = true
  · rw [ite_eq_left heq8] at hs ⊢
    obtain rfl : n = 8 := beq_iff_eq.mp heq8
    let l : List Arm64Cold.I := [ldr 14#5 13#5 .b8 0#12, str64I 14#5 16#5 0#12]
    refine Go.mono (o.code l hs ⟨trivial, trivial, trivial⟩) fun v ov =>
      ⟨_, ov, (Same.refl _ _).up (rd := 14#5) (by decide) _, ?_⟩
    show Done z.M (Memory.write_bytes 8 (z.G 16#5 + zeroExtend 64 0#12 <<< 3)
      (setWidth 64 (Memory.read_bytes 8 (z.G 13#5 + zeroExtend 64 0#12 <<< 3) z.M)) z.M)
      D (bytesAt z.M S) 0 8
    have hd : Done z.M (Memory.write_bytes 8 (D + BitVec.ofNat 64 0) (Memory.read_bytes 8 S z.M) z.M)
        D (bytesAt z.M S) 0 8 :=
      (Done.none z.M D (bytesAt z.M S) 0).above (Nat.le_refl _) (by omega) (by decide)
        (fun k hk => by rw [Nat.zero_add]; exact byte_read (by decide) hk)
    rw [show (D + BitVec.ofNat 64 0 : BitVec 64) = D by simp] at hd
    rw [BitVec.setWidth_eq, no_offset, no_offset, h13, h16]
    exact hd
  · rw [ite_eq_right heq8] at hs ⊢
    have hne8 : n ≠ 8 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq8)
    by_cases hlt16 : n < 16
    · rw [ite_eq_left hlt16] at hs ⊢
      let d : BitVec 12 := BitVec.ofNat 12 (n - 8)
      let l : List Arm64Cold.I :=
        [ldr 14#5 13#5 .b8 0#12, addI 15#5 13#5 d, ldr 17#5 15#5 .b8 0#12,
         str64I 14#5 16#5 0#12, addI 15#5 16#5 d, str64I 17#5 15#5 0#12]
      refine Go.mono (o.code l hs ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun v ov =>
        ⟨_, ov, by same, ?_⟩
      show Done z.M
        (Memory.write_bytes 8 (z.G 16#5 + zeroExtend 64 d + zeroExtend 64 0#12 <<< 3)
          (setWidth 64 (Memory.read_bytes 8 (z.G 13#5 + zeroExtend 64 d + zeroExtend 64 0#12 <<< 3) z.M))
          (Memory.write_bytes 8 (z.G 16#5 + zeroExtend 64 0#12 <<< 3)
            (setWidth 64 (Memory.read_bytes 8 (z.G 13#5 + zeroExtend 64 0#12 <<< 3) z.M)) z.M))
        D (bytesAt z.M S) 0 n
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, no_offset, no_offset, no_offset, no_offset,
          h13, h16, zeroExtend_ofNat12 (by omega)]
      have hd1 : Done z.M (Memory.write_bytes 8 (D + BitVec.ofNat 64 0) (Memory.read_bytes 8 S z.M) z.M)
          D (bytesAt z.M S) 0 8 :=
        (Done.none z.M D (bytesAt z.M S) 0).above (Nat.le_refl _) (by omega) (by decide)
          (fun k hk => by rw [Nat.zero_add]; exact byte_read (by decide) hk)
      rw [show (D + BitVec.ofNat 64 0 : BitVec 64) = D by simp] at hd1
      exact Done.overlap_tail hd1 (k := 8) (w := 8) (by omega) (by omega) (by omega) (by decide) hD
        (fun i hi => by rw [byte_read (by decide) hi, BitVec.add_assoc, ← BitVec.ofNat_add])
    · rw [ite_eq_right hlt16] at hs ⊢
      obtain ⟨hsP, hsT⟩ := hs.append
      have hlenP : ((List.range (n / 16)).flatMap fun q =>
          [encodeLdp64Signed 14#5 15#5 13#5 (BitVec.ofNat 7 (2 * q)),
           encodeStp64Signed 14#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))]).length = 2 * (n / 16) := by
        rw [length_flatMap_const _ _ 2 (fun _ => rfl), List.length_range]; omega
      refine Go.trans (copyPairs_exec hS hD hdisj (n / 16) m (by omega) (by omega) o hsP h13 h16)
        fun t1 ⟨z1, o1, g13, g16, s1, d1⟩ => ?_
      by_cases hmod : (n % 16 == 0) = true
      · rw [ite_eq_left hmod] at hsT ⊢
        have hrem0 : n % 16 = 0 := beq_iff_eq.mp hmod
        refine Go.refl ⟨z1, o1.cast (by rw [List.length_append, hlenP]; simp) rfl, s1.mono (by decide), ?_⟩
        rwa [show 16 * (n / 16) = n by omega] at d1
      · rw [ite_eq_right hmod] at hsT ⊢
        rw [hlenP] at hsT
        let d : BitVec 12 := BitVec.ofNat 12 (n - 16)
        let lT : List Arm64Cold.I :=
          [addI 17#5 13#5 d, ldp 14#5 17#5 15#5 0#7, addI 17#5 16#5 d, stp 14#5 17#5 15#5 0#7]
        refine Go.mono (o1.code lT hsT ⟨trivial, trivial, trivial, trivial, trivial⟩) fun v ov => ?_
        refine ⟨_, ov.cast (by rw [List.length_append, hlenP]; simp [lT]; omega) rfl,
          ((((s1.mono (by decide)).up (rd := 17#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _, ?_⟩
        show Done z.M
          (Memory.write_bytes 16 (z1.G 16#5 + zeroExtend 64 d + signExtend 64 0#7 <<< 3)
            (two (extractLsb' 0 64 (Memory.read_bytes 16 (z1.G 13#5 + zeroExtend 64 d + signExtend 64 0#7 <<< 3) z1.M))
                 (extractLsb' 64 64 (Memory.read_bytes 16 (z1.G 13#5 + zeroExtend 64 d + signExtend 64 0#7 <<< 3) z1.M))) z1.M)
          D (bytesAt z.M S) 0 n
        rw [stored_pair, no_offset7, no_offset7, g13, g16, zeroExtend_ofNat12 (by omega)]
        exact Done.overlap_tail d1 (k := 16 * (n / 16)) (w := 16) (by omega) (by omega) (by omega) (by decide) hD
          (fresh d1 (by decide) (by omega) (by omega))

private theorem setPairs_exec {base : BitVec 64} {img : ByteArray} {jStub n : Nat}
    {body : List (BitVec 32)} {D : BitVec 64} {b : BitVec 8} (hD : D.toNat + n ≤ 2 ^ 64) :
    ∀ (c m : Nat) {z : Sy} {t : ArmState},
      c ≤ 16 → 16 * c ≤ n →
      On2 base img jStub body m z t →
      SubAt body m ((List.range c).map fun q => encodeStp64Signed 15#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))) →
      z.G 16#5 = D → (∀ i, i < 8 → (z.G 15#5).extractLsByte i = b) →
      Go t (fun v => ∃ z', On2 base img jStub body (m + c) z' v ∧
        z'.G = z.G ∧ Done z.M z'.M D (fun _ => b) 0 (16 * c)) := by
  intro c
  induction c with
  | zero =>
    intro m z t _ _ o _ _ _
    exact Go.refl ⟨z, o.cast (by omega) rfl, rfl, Done.none _ _ _ _⟩
  | succ c ih =>
    intro m z t hc hcn o hs h16 h15
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil] at hs
    obtain ⟨hsPref, hsLast⟩ := hs.append
    have hlenP : ((List.range c).map fun q => encodeStp64Signed 15#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))).length = c := by
      rw [List.length_map, List.length_range]
    rw [hlenP] at hsLast
    refine Go.trans (ih m (by omega) (by omega) o hsPref h16 h15) fun t1 ⟨z1, o1, hG1, d1⟩ => ?_
    obtain ⟨hstp, -⟩ := hsLast.cons
    let imm : BitVec 7 := BitVec.ofNat 7 (2 * c)
    refine Go.mono (o1.one (stp 15#5 16#5 15#5 imm) hstp trivial) fun v ov => ?_
    refine ⟨_, ov, hG1, ?_⟩
    show Done z.M (Memory.write_bytes 16 (z1.G 16#5 + signExtend 64 imm <<< 3) (two (z1.G 15#5) (z1.G 15#5)) z1.M)
      D (fun _ => b) 0 (16 * (c + 1))
    rw [hG1, h16, signExtend_2q_shl3 (by omega), show 16 * (c + 1) = 16 * c + 16 by omega]
    exact d1.above (by omega) (by omega) (by decide) (fun i hi => two_extract_fill h15 hi)

private theorem spreadByte_exec {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body : List (BitVec 32)} {x : UInt64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) (hs : SubAt body m spreadByteWords)
    (h3 : z.G 3#5 = x.toBitVec) :
    Go t (fun v => ∃ z', On2 base img jStub body (m + 4) z' v ∧
      z'.M = z.M ∧ Same [15#5] z.G z'.G ∧
      ∀ i, i < 8 → (z'.G 15#5).extractLsByte i = x.toBitVec.setWidth 8) := by
  let l : List Arm64Cold.I :=
    [ubfx 15#5 3#5 0 8, addLsl 15#5 15#5 15#5 8#6, addLsl 15#5 15#5 15#5 16#6, addLsl 15#5 15#5 15#5 32#6]
  refine Go.mono (o.code l hs ⟨trivial, trivial, trivial, trivial, trivial⟩) fun v ov =>
    ⟨_, ov, rfl, by same, fun i hi => by rw [← spread_byte x.toBitVec hi, ← low8, ← h3]; rfl⟩

private theorem setUnroll_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body : List (BitVec 32)} {D : BitVec 64} {x : UInt64} {z : Sy} {t : ArmState}
    (hn16 : 16 ≤ n) (hn256 : n ≤ 256) (hD : D.toNat + n ≤ 2 ^ 64)
    (o : On2 base img jStub body m z t) (hs : SubAt body m (setUnrollWords n))
    (h3 : z.G 3#5 = x.toBitVec) (h16 : z.G 16#5 = D) :
    Go t (fun v => ∃ z', On2 base img jStub body (m + (setUnrollWords n).length) z' v ∧
      Same clob z.G z'.G ∧ Done z.M z'.M D (fun _ => x.toBitVec.setWidth 8) 0 n) := by
  unfold setUnrollWords at hs ⊢
  obtain ⟨hsSP, hsT⟩ := hs.append
  obtain ⟨hsS, hsP⟩ := hsSP.append
  have hSlen : spreadByteWords.length = 4 := rfl
  have hPlen : ((List.range (n / 16)).map fun q => encodeStp64Signed 15#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))).length = n / 16 := by
    rw [List.length_map, List.length_range]
  rw [hSlen] at hsP
  rw [List.length_append, hSlen, hPlen] at hsT
  refine Go.trans (spreadByte_exec o hsS h3) fun t1 ⟨z1, o1, hM1, s1, h15⟩ => ?_
  refine Go.trans (setPairs_exec hD (n / 16) (m + 4) (by omega) (by omega) o1 hsP
    ((s1 16#5 (by decide)).trans h16) h15) fun t2 ⟨z2, o2, hG2, d2⟩ => ?_
  rw [hM1] at d2
  by_cases hmod : (n % 16 == 0) = true
  · rw [ite_eq_left hmod] at hsT ⊢
    have hrem0 : n % 16 = 0 := beq_iff_eq.mp hmod
    refine Go.refl ⟨z2, o2.cast (by rw [List.length_append, List.length_append, hSlen, hPlen]; simp; omega) rfl,
      by rw [hG2]; exact s1.mono (by decide), ?_⟩
    rwa [show 16 * (n / 16) = n by omega] at d2
  · rw [ite_eq_right hmod] at hsT ⊢
    let d : BitVec 12 := BitVec.ofNat 12 (n - 16)
    let lT : List Arm64Cold.I := [addI 14#5 16#5 d, stp 15#5 14#5 15#5 0#7]
    refine Go.mono (o2.code lT (hsT.cast (by omega)) ⟨trivial, trivial, trivial⟩) fun v ov => ?_
    refine ⟨_, ov.cast (by rw [List.length_append, List.length_append, hSlen, hPlen]; simp [lT]; omega) rfl,
      (show Same clob z.G z2.G by rw [hG2]; exact s1.mono (by decide)).up (rd := 14#5) (by decide) _, ?_⟩
    show Done z.M (Memory.write_bytes 16 (z2.G 16#5 + zeroExtend 64 d + signExtend 64 0#7 <<< 3)
      (two (z2.G 15#5) (z2.G 15#5)) z2.M) D (fun _ => x.toBitVec.setWidth 8) 0 n
    rw [hG2, no_offset7, s1 16#5 (by decide), h16, zeroExtend_ofNat12 (by omega)]
    exact Done.overlap_tail d2 (k := 16 * (n / 16)) (w := 16) (by omega) (by omega) (by omega) (by decide) hD
      (fun i hi => two_extract_fill h15 hi)

/-! ## 6. Compare Guard, Byte-Diff Scan, Fast-Equal Unroll & Host/Guest Bridges -/

private theorem cmpSlotGuard_exec {base : BitVec 64} {img : ByteArray} {jStub m : Nat}
    {body rest : List (BitVec 32)} {r10 : UInt64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t)
    (hs : SubAt body m (cmpSlotGuardWords rest))
    (hend : m + (cmpSlotGuardWords rest).length = body.length) (hblt : body.length < 400)
    (h11 : z.G 11#5 = r10.toBitVec) :
    Go t (fun w => ∃ z', z'.M = z.M ∧ Same [14#5, 15#5] z.G z'.G ∧
      (On2 base img jStub body body.length z' w ∨
       (On2 base img jStub body (m + 11) z' w ∧ SubAt body (m + 11) rest ∧
        (m + 11) + rest.length = body.length ∧
        (r10 + 4092).toNat / 2 ^ 32 = 2 ∧
        (r10 + 4092).toNat % 4 = 0 ∧
        (r10 + 4092).toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat))) := by
  let vaRes : UInt64 := r10 + 4092
  have hltRes := vaRes.toNat_lt
  have h15_eq : z.G 11#5 + zeroExtend 64 4092#12 = vaRes.toBitVec := by
    rw [h11]; change r10.toBitVec + zeroExtend 64 4092#12 = (r10 + 4092).toBitVec
    rw [UInt64.toBitVec_add]; rfl
  unfold cmpSlotGuardWords at hs hend
  obtain ⟨hs1, hsR1⟩ := hs.append
  obtain ⟨hbr1, hsR1'⟩ := hsR1.cons
  let l1 : List Arm64Cold.I := [addI 15#5 11#5 4092#12, ubfx 14#5 15#5 32 32, cmpI 14#5 2#12]
  refine Go.trans (o.code l1 hs1 ⟨trivial, trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hz1 : exec l1 z = z1 at o1
  have s1 : Same [14#5, 15#5] z.G z1.G := by rw [← hz1]; same
  have M1 : z1.M = z.M := by rw [← hz1]; rfl
  have g15_1 : z1.G 15#5 = vaRes.toBitVec := by
    rw [← hz1]; exact h15_eq
  have f1 : z1.F Cond.ne = some (BitVec.ofNat 64 (vaRes.toNat / 2 ^ 32) != zeroExtend 64 2#12) := by
    rw [← hz1]
    show some (up (up z.G 15#5 (z.G 11#5 + zeroExtend 64 4092#12)) 14#5
      (evalUbfx64 (.ofBitVec (up z.G 15#5 (z.G 11#5 + zeroExtend 64 4092#12) 15#5)) 32 32).toBitVec 14#5 != _) = _
    rw [up_self, up_self, h15_eq, high32]; rfl
  refine Go.trans (o1.bc_fwd hbr1 f1 (by simp [brOut, cbnzOut] at hend ⊢; omega)) fun t2 o2 => ?_
  by_cases hband_eq : BitVec.ofNat 64 (vaRes.toNat / 2 ^ 32) = zeroExtend 64 2#12
  case neg =>
    rw [bne_iff_ne.mpr hband_eq] at o2
    simp only [↓reduceIte] at o2
    exact Go.refl ⟨z1, M1, s1, .inl (o2.cast (by simp [l1, brOut, cbnzOut] at hend ⊢ <;> omega) rfl)⟩
  rw [bne_eq_false_iff_eq.mpr hband_eq] at o2
  simp only [Bool.false_eq_true, ↓reduceIte] at o2
  have hband : vaRes.toNat / 2 ^ 32 = 2 := by
    have := congrArg BitVec.toNat hband_eq
    rw [BitVec.toNat_ofNat, imm_toNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  -- Alignment check
  obtain ⟨hs2, hsR2⟩ := hsR1'.append
  obtain ⟨hcbnz2, hsR2'⟩ := hsR2.cons
  refine Go.trans (o2.code [ubfx 14#5 15#5 0 2] hs2 ⟨trivial, trivial⟩) fun t3 o3 => ?_
  generalize hz2 : exec [ubfx 14#5 15#5 0 2] z1 = z2 at o3
  have s2 : Same [14#5, 15#5] z.G z2.G := by rw [← hz2]; exact s1.up (rd := 14#5) (by decide) _
  have M2 : z2.M = z.M := by rw [← hz2]; exact M1
  have g15_2 : z2.G 15#5 = vaRes.toBitVec := by
    rw [← hz2]; exact g15_1
  have g14_2 : z2.G 14#5 = BitVec.ofNat 64 (vaRes.toNat % 4) := by
    rw [← hz2]; show up z1.G 14#5 (evalUbfx64 (.ofBitVec (z1.G 15#5)) 0 2).toBitVec 14#5 = _
    rw [up_self, g15_1, low2]; rfl
  refine Go.trans (o3.bnz_fwd hcbnz2 (by decide) (by simp [brOut, cbnzOut] at hend ⊢; omega)) fun t4 o4 => ?_
  by_cases hmod4 : BitVec.ofNat 64 (vaRes.toNat % 4) = 0#64
  case neg =>
    rw [ite_eq_left (by rw [g14_2]; exact hmod4)] at o4
    exact Go.refl ⟨z2, M2, s2, .inl (o4.cast (by simp [l1, brOut, cbnzOut] at hend ⊢ <;> omega) rfl)⟩
  rw [ite_eq_right (by rw [g14_2]; exact fun h => h hmod4)] at o4
  have halign : vaRes.toNat % 4 = 0 := by
    have := congrArg BitVec.toNat hmod4
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  -- Stack write-window bound check
  obtain ⟨hs3, hsR3⟩ := hsR2'.append
  obtain ⟨hbr3, hsRest⟩ := hsR3.cons
  let l3 : List Arm64Cold.I := [ubfx 14#5 15#5 0 32, addI 14#5 14#5 4#12, ldr 15#5 29#5 .b8 15#12, cmpR 15#5 14#5]
  refine Go.trans (o4.code l3 hs3 ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
  generalize hz3 : exec l3 z2 = z3 at o5
  have s3 : Same [14#5, 15#5] z.G z3.G := by
    rw [← hz3]; exact ((s2.up (rd := 14#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M3 : z3.M = z.M := by rw [← hz3]; exact M2
  have g15_3 : z3.G 15#5 = Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M := by
    rw [← hz3]
    show setWidth 64 (Memory.read_bytes 8 (z2.G 29#5 + zeroExtend 64 15#12 <<< 3) z2.M) = _
    rw [BitVec.setWidth_eq, s2 29#5 (by decide), M2]
    rfl
  have g14_3_nat : (z3.G 14#5).toNat = vaRes.toNat % 2 ^ 32 + 4 := by
    have e14 : z3.G 14#5 = (evalUbfx64 (.ofBitVec (z2.G 15#5)) 0 32).toBitVec + zeroExtend 64 4#12 := by
      rw [← hz3]; rfl
    rw [e14, g15_2, low32, BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat]
    have h4 : (4#12 : BitVec 12).toNat = 4 := rfl
    have he : vaRes.toBitVec.toNat = vaRes.toNat := rfl
    rw [h4, he]; omega
  have f3 : z3.F Cond.cc = some (decide ((Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat < vaRes.toNat % 2 ^ 32 + 4)) := by
    have : z3.F Cond.cc = some (decide ((z3.G 15#5).toNat < (z3.G 14#5).toNat)) := by
      rw [← hz3]; exact cc_of _ _
    rw [this, g15_3, g14_3_nat]
  refine Go.trans (o5.bc_fwd hbr3 f3 (by simp [brOut, cbnzOut] at hend ⊢; omega)) fun t6 o6 => ?_
  by_cases hlim : (Memory.read_bytes 8 (z.G 29#5 + BitVec.ofNat 64 120) z.M).toNat < vaRes.toNat % 2 ^ 32 + 4
  · simp only [hlim, decide_true, ↓reduceIte] at o6
    exact Go.refl ⟨z3, M3, s3, .inl (o6.cast (by simp [l1, l3, brOut, cbnzOut] at hend ⊢ <;> omega) rfl)⟩
  simp only [hlim, decide_false, Bool.false_eq_true, ↓reduceIte] at o6
  exact Go.refl ⟨z3, M3, s3, .inr ⟨o6.cast (by simp [l1, l3] <;> omega) rfl,
    hsRest.cast (by simp <;> omega),
    by simp [brOut, cbnzOut] at hend <;> omega, hband, halign, Nat.not_lt.mp hlim⟩⟩

private theorem cmpScan_words_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body : List (BitVec 32)} {G0 : Regs} {M : Memory} {A B : BitVec 64}
    (hn : n < 4096) (hs : SubAt body m cmpScanWords) :
    ∀ (r : Nat) {z : Sy} {t : ArmState},
      On2 base img jStub body m z t → Cmp G0 M A B n r z →
      Go t (fun v => ∃ z' r', On2 base img jStub body (m + 10) z' v ∧ Cmp G0 M A B n r' z') := by
  have hs0 : body[m]? = some (cmpI 14#5 8#12).op := hs.get 0 (by decide)
  have hs1 : body[m + 1]? = some (encodeBcond Cond.cc 9#19) := hs.get 1 (by decide)
  have hs2 : SubAt body (m + 2) ((loads .b8 ++ [cmpR 15#5 17#5]).map Arm64Cold.I.op) := fun k hk => by
    have hk' : k < 3 := hk
    match k, hk' with
    | 0, _ => exact hs.get 2 (by decide)
    | 1, _ => rw [show m + 2 + 1 = m + 3 by omega]; exact hs.get 3 (by decide)
    | 2, _ => rw [show m + 2 + 2 = m + 4 by omega]; exact hs.get 4 (by decide)
    | k + 3, hk' => exact absurd hk' (by omega)
  have hs5 : body[m + 5]? = some (encodeBcond Cond.ne 5#19) := hs.get 5 (by decide)
  have hs6 : SubAt body (m + 6) ((nexts 8#12).map Arm64Cold.I.op) := fun k hk => by
    have hk' : k < 3 := hk
    match k, hk' with
    | 0, _ => exact hs.get 6 (by decide)
    | 1, _ => rw [show m + 6 + 1 = m + 7 by omega]; exact hs.get 7 (by decide)
    | 2, _ => rw [show m + 6 + 2 = m + 8 by omega]; exact hs.get 8 (by decide)
    | k + 3, hk' => exact absurd hk' (by omega)
  have hs9 : body[m + 9]? = some (encodeB (BitVec.ofInt 26 (-Int.ofNat 9))) := hs.get 9 (by decide)
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro z t o C
    have hr : r < 4096 := Nat.lt_of_le_of_lt C.le hn
    refine Go.trans (o.one (cmpI 14#5 8#12) hs0 trivial) fun t1 o1 => ?_
    have f1 : ((cmpI 14#5 8#12).f z).F Cond.cc = some (decide (r < 8)) := by
      refine (cc_of _ _).trans ?_
      rw [C.cnt, nat64 hr, imm_toNat]; rfl
    refine Go.trans (o1.bc_fwd_nat hs1 f1 (by decide)) fun t2 o2 => ?_
    have C1 : Cmp G0 M A B n r ((cmpI 14#5 8#12).f z) := ⟨C.le, C.a, C.b, C.cnt, C.mem, C.eq, C.same⟩
    by_cases h : r < 8
    · simp only [h, decide_true, ↓reduceIte] at o2
      exact Go.refl ⟨_, r, o2.cast (by omega) rfl, C1⟩
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
    refine Go.trans ((o2.cast (by omega) rfl).code (loads .b8 ++ [cmpR 15#5 17#5]) hs2 ⟨trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
    generalize hz3 : exec (loads .b8 ++ [cmpR 15#5 17#5]) ((cmpI 14#5 8#12).f z) = z3 at o3
    have e15 : z3.G 15#5 = Memory.read_bytes 8 (z.G 16#5) M := by
      rw [← hz3]
      show setWidth 64 (Memory.read_bytes 8 (z.G 16#5 + zeroExtend 64 0#12 <<< 3) z.M) = _
      rw [no_offset, C.mem]; exact BitVec.setWidth_eq _
    have e17 : z3.G 17#5 = Memory.read_bytes 8 (z.G 13#5) M := by
      rw [← hz3]
      show setWidth 64 (Memory.read_bytes 8 (z.G 13#5 + zeroExtend 64 0#12 <<< 3) z.M) = _
      rw [no_offset, C.mem]; exact BitVec.setWidth_eq _
    have s3 : Same clob z.G z3.G := by
      rw [← hz3]; exact ((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _
    have h13 : z3.G 13#5 = z.G 13#5 := by rw [← hz3]; rfl
    have h14 : z3.G 14#5 = z.G 14#5 := by rw [← hz3]; rfl
    have h16 : z3.G 16#5 = z.G 16#5 := by rw [← hz3]; rfl
    have hM : z3.M = z.M := by rw [← hz3]; rfl
    have f3 : z3.F Cond.ne = some (z3.G 15#5 != z3.G 17#5) := by rw [← hz3]; rfl
    refine Go.trans ((o3.cast (by simp [loads] <;> omega) rfl).bc_fwd_nat hs5 f3 (by decide)) fun t4 o4 => ?_
    by_cases hq : z3.G 15#5 = z3.G 17#5
    · rw [bne_eq_false_iff_eq.mpr hq] at o4
      simp only [Bool.false_eq_true, ↓reduceIte] at o4
      refine Go.trans ((o4.cast (by omega) rfl).code (nexts 8#12) hs6 ⟨trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
      refine Go.trans ((o5.cast (by simp [nexts] <;> omega) rfl).b_bwd hs9 (by omega) (by decide)) fun t6 o6 =>
        ih (r - 8) (by omega) (o6.cast (by omega) rfl) ?_
      refine C.step hn 8#12 (by show 8 ≤ r; omega) (fun k hk => ?_) ?_ ?_ ?_ ?_ ?_
      · have hk : k < 8 := hk
        rw [e15, e17] at hq
        have := congrArg (BitVec.extractLsByte · k) hq
        rwa [byte_read (by decide) hk, byte_read (by decide) hk] at this
      · show z3.G 16#5 + _ = _; rw [h16]
      · show z3.G 13#5 + _ = _; rw [h13]
      · show z3.G 14#5 - _ = _; rw [h14]
      · exact hM
      · exact ((s3.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 14#5) (by decide) _
    · rw [bne_iff_ne.mpr hq] at o4
      simp only [↓reduceIte] at o4
      exact Go.refl ⟨z3, r, o4.cast (by omega) rfl, C.le, h16.trans C.a, h13.trans C.b, h14.trans C.cnt, hM.trans C.mem, C.eq, C.same.trans s3⟩

private theorem cmpScan_bytes_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body : List (BitVec 32)} {G0 : Regs} {M : Memory} {A B : BitVec 64}
    (hn : n < 4096) (hs : SubAt body m cmpScanWords) :
    ∀ (r : Nat) {z : Sy} {t : ArmState},
      On2 base img jStub body (m + 11) z t → Cmp G0 M A B n r z → z.G 15#5 = 0#64 →
      Go t (fun v => ∃ z', On2 base img jStub body (m + 20) z' v ∧ z'.M = M ∧ Same clob G0 z'.G ∧
        Diff (fun i => M (A + BitVec.ofNat 64 i)) (fun i => M (B + BitVec.ofNat 64 i)) n (setWidth 32 (z'.G 15#5))) := by
  have hs11 : body[m + 11]? = some (encodeCbz64 14#5 9#19) := hs.get 11 (by decide)
  have hs12 : SubAt body (m + 12) ((loads .b1 ++ [subR 15#5 15#5 17#5]).map Arm64Cold.I.op) := fun k hk => by
    have hk' : k < 3 := hk
    match k, hk' with
    | 0, _ => exact hs.get 12 (by decide)
    | 1, _ => rw [show m + 12 + 1 = m + 13 by omega]; exact hs.get 13 (by decide)
    | 2, _ => rw [show m + 12 + 2 = m + 14 by omega]; exact hs.get 14 (by decide)
    | k + 3, hk' => exact absurd hk' (by omega)
  have hs15 : body[m + 15]? = some (encodeCbnz64 15#5 5#19) := hs.get 15 (by decide)
  have hs16 : SubAt body (m + 16) ((nexts 1#12).map Arm64Cold.I.op) := fun k hk => by
    have hk' : k < 3 := hk
    match k, hk' with
    | 0, _ => exact hs.get 16 (by decide)
    | 1, _ => rw [show m + 16 + 1 = m + 17 by omega]; exact hs.get 17 (by decide)
    | 2, _ => rw [show m + 16 + 2 = m + 18 by omega]; exact hs.get 18 (by decide)
    | k + 3, hk' => exact absurd hk' (by omega)
  have hs19 : body[m + 19]? = some (encodeB (BitVec.ofInt 26 (-Int.ofNat 8))) := hs.get 19 (by decide)
  have rd : ∀ a : BitVec 64, setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (a + zeroExtend 64 0#12 <<< 0) M) = setWidth 64 (M a) := by
    intro a
    rw [no_offset]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    show (decide (j < 64) && (Memory.read_bytes 1 a M).getLsbD j) = _
    rw [Memory.getLsbD_read_bytes (by decide)]
    by_cases h8 : j < 8
    · rw [show j / 8 = 0 by omega, show j % 8 = j by omega]; simp [h8]
    · rw [BitVec.getLsbD_of_ge (M a) j (by omega)]; simp [h8]
  intro r
  induction r with
  | zero =>
    intro z t o C h15
    refine Go.mono (o.bz_fwd_nat hs11 (by decide) (by decide)) fun v ov =>
      ⟨z, (by rwa [ite_eq_left C.cnt] at ov : On2 _ _ _ _ (m + 11 + 9) z v).cast (by omega) rfl,
       C.mem, C.same, .inl ⟨fun i hi => C.eq i (by omega), by rw [h15]; decide⟩⟩
  | succ r ih =>
    intro z t o C h15
    have hle := C.le
    refine Go.trans (o.bz_fwd_nat hs11 (by decide) (by decide)) fun t1 o1 => ?_
    rw [ite_eq_right (by
      rw [C.cnt]; intro h; have := congrArg BitVec.toNat h; rw [nat64 (by omega)] at this; exact absurd this (by simp))] at o1
    refine Go.trans ((o1.cast (by omega) rfl).code (loads .b1 ++ [subR 15#5 15#5 17#5]) hs12 ⟨trivial, trivial, trivial, trivial⟩) fun t2 o2 => ?_
    generalize hz2 : exec (loads .b1 ++ [subR 15#5 15#5 17#5]) z = z2 at o2
    have e15 : z2.G 15#5 = setWidth 64 (M (z.G 16#5)) - setWidth 64 (M (z.G 13#5)) := by
      rw [← hz2]
      show setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (z.G 16#5 + zeroExtend 64 0#12 <<< 0) z.M) -
        setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (z.G 13#5 + zeroExtend 64 0#12 <<< 0) z.M) = _
      rw [C.mem, rd, rd]
    have s2 : Same clob z.G z2.G := by
      rw [← hz2]; exact (((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _).up (rd := 15#5) (by decide) _
    have h13 : z2.G 13#5 = z.G 13#5 := by rw [← hz2]; rfl
    have h14 : z2.G 14#5 = z.G 14#5 := by rw [← hz2]; rfl
    have h16 : z2.G 16#5 = z.G 16#5 := by rw [← hz2]; rfl
    have hM : z2.M = z.M := by rw [← hz2]; rfl
    have hzero : z2.G 15#5 = 0#64 ↔ M (z.G 16#5) = M (z.G 13#5) := by
      rw [e15]
      have h1 := (M (z.G 16#5)).isLt
      have h2 := (M (z.G 13#5)).isLt
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h, BitVec.sub_self]
    refine Go.trans ((o2.cast (by simp [loads] <;> omega) rfl).bnz_fwd_nat hs15 (by decide) (by decide)) fun t3 o3 => ?_
    by_cases hq : z2.G 15#5 = 0#64
    · rw [ite_eq_right (fun h => h hq)] at o3
      refine Go.trans ((o3.cast (by omega) rfl).code (nexts 1#12) hs16 ⟨trivial, trivial, trivial, trivial⟩) fun t4 o4 => ?_
      refine Go.trans ((o4.cast (by simp [nexts] <;> omega) rfl).b_bwd hs19 (by omega) (by decide)) fun t5 o5 =>
        ih (o5.cast (by omega) rfl) ?_ hq
      refine C.step (r := r + 1) hn 1#12 (by show 1 ≤ r + 1; omega) (fun k hk => ?_) ?_ ?_ ?_ ?_ ?_
      · obtain rfl : k = 0 := by have hk : k < 1 := hk; omega
        rw [BitVec.add_zero, BitVec.add_zero]; exact hzero.mp hq
      · show z2.G 16#5 + _ = _; rw [h16]
      · show z2.G 13#5 + _ = _; rw [h13]
      · show z2.G 14#5 - _ = _; rw [h14]
      · exact hM
      · exact ((s2.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 14#5) (by decide) _
    · rw [ite_eq_left hq] at o3
      refine Go.refl ⟨z2, o3.cast (by omega) rfl, hM.trans C.mem, C.same.trans s2, .inr ⟨n - (r + 1), by omega, C.eq, ?_, ?_⟩⟩
      · intro h; dsimp only at h; rw [← C.a, ← C.b] at h; exact hq (hzero.mpr h)
      · dsimp only
        rw [← C.a, ← C.b, e15]
        have h1 := (M (z.G 16#5)).isLt
        have h2 := (M (z.G 13#5)).isLt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
        omega

private theorem cmpScan_exec {base : BitVec 64} {img : ByteArray} {jStub m n : Nat}
    {body : List (BitVec 32)} {A B : BitVec 64} {z : Sy} {t : ArmState}
    (o : On2 base img jStub body m z t) (hs : SubAt body m cmpScanWords)
    (h16 : z.G 16#5 = A) (h13 : z.G 13#5 = B) (h14 : z.G 14#5 = BitVec.ofNat 64 n) (hn : n < 4096) :
    Go t (fun v => ∃ z', On2 base img jStub body (m + 20) z' v ∧ z'.M = z.M ∧ Same clob z.G z'.G ∧
      Diff (fun i => z.M (A + BitVec.ofNat 64 i)) (fun i => z.M (B + BitVec.ofNat 64 i)) n (setWidth 32 (z'.G 15#5))) := by
  refine Go.trans (cmpScan_words_exec (G0 := z.G) (M := z.M) (A := A) (B := B) hn hs n o
    ⟨Nat.le_refl _, by rw [Nat.sub_self, BitVec.add_zero]; exact h16, by rw [Nat.sub_self, BitVec.add_zero]; exact h13,
     h14, rfl, fun i hi => by omega, Same.refl _ _⟩) fun t1 ⟨z1, r1, o1, C1⟩ => ?_
  have hs10 : body[m + 10]? = some (movz 15#5 0#16 0#2).op := hs.get 10 (by decide)
  refine Go.trans (o1.one (movz 15#5 0#16 0#2) hs10 trivial) fun t2 o2 => ?_
  exact cmpScan_bytes_exec hn hs r1 o2
    ⟨C1.le, C1.a, C1.b, C1.cnt, C1.mem, C1.eq, C1.same.up (rd := 15#5) (by decide) _⟩
    (movz_zero _ _ _)

private theorem or_xor_eq_zero {a b c d : BitVec 64}
    (h : (a ^^^ b) ||| (c ^^^ d) = 0#64) : a = b ∧ c = d := by
  have h1 : a ^^^ b = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
    rw [BitVec.getLsbD_zero]; exact hb.1
  have h2 : c ^^^ d = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
    rw [BitVec.getLsbD_zero]; exact hb.2
  exact ⟨BitVec.xor_eq_zero_iff.mp h1, BitVec.xor_eq_zero_iff.mp h2⟩

private theorem cmpFastEqChunks_exec {base : BitVec 64} {img : ByteArray} {jStub mTail : Nat}
    {body : List (BitVec 32)} {A B : BitVec 64} {M1 : Memory} :
    ∀ (c q m : Nat) {z : Sy} {t : ArmState},
      q + c ≤ 4 →
      On2 base img jStub body m z t →
      SubAt body m (cmpFastEqChunks c q) →
      m + (cmpFastEqChunks c q).length = mTail →
      z.G 16#5 = A → z.G 17#5 = B → z.M = M1 →
      (∀ i, i < 16 * q → M1 (A + BitVec.ofNat 64 i) = M1 (B + BitVec.ofNat 64 i)) →
      Go t (fun v =>
        (∃ z', On2 base img jStub body mTail z' v ∧ z'.M = M1 ∧
          Same [1#5, 13#5, 14#5, 15#5] z.G z'.G) ∨
        (r .PC v = z.G 30#5 ∧ r .ERR v = .None ∧ CodeBuf.LoadedArm64 v base img ∧ v.mem = M1 ∧
          r (.GPR 1#5) v = 0#64 ∧
          r (.GPR 5#5) v = z.G 11#5 + zeroExtend 64 4092#12 ∧
          r (.GPR 12#5) v = z.G 12#5 - 18#64 ∧
          (∀ rn, rn ∉ ([1#5, 5#5, 12#5, 13#5, 14#5, 15#5] : List (BitVec 5)) → r (.GPR rn) v = z.G rn) ∧
          (∀ i, i < 16 * (q + c) → M1 (A + BitVec.ofNat 64 i) = M1 (B + BitVec.ofNat 64 i)))) := by
  intro c
  induction c with
  | zero =>
    intro q m z t _ o hs _ _ _ hM heq
    unfold cmpFastEqChunks at hs
    obtain ⟨h0, hs1⟩ := hs.cons
    obtain ⟨h1, hs2⟩ := hs1.cons
    obtain ⟨h2, hs3⟩ := hs2.cons
    obtain ⟨h3, -⟩ := hs3.cons
    refine Go.trans (o.one (movz 1#5 0#16 0#2) h0 trivial) fun t1 o1 => ?_
    refine Go.trans (o1.one (addI 5#5 11#5 4092#12) h1 trivial) fun t2 o2 => ?_
    refine Go.trans (o2.one (subI 12#5 12#5 18#12) h2 trivial) fun t3 o3 => ?_
    refine Go.mono (o3.ret h3) fun v ⟨hpc, herr, hld, hg, hm⟩ => .inr ?_
    have hz0 : BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 := by decide
    have h18 : zeroExtend 64 18#12 = 18#64 := by decide
    refine ⟨hpc, herr, hld, hm.trans hM, ?_, ?_, ?_, fun rn hrn => ?_, by simpa using heq⟩
    · rw [hg]; exact hz0
    · rw [hg]; rfl
    · rw [hg]; show z.G 12#5 - zeroExtend 64 18#12 = _; rw [h18]
    · rw [hg]
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
      show up (up (up z.G 1#5 _) 5#5 _) 12#5 _ rn = z.G rn
      rw [up_ne _ _ hrn.2.2.1, up_ne _ _ hrn.2.1, up_ne _ _ hrn.1]
  | succ c ih =>
    intro q m z t hqc o hs hmend g16 g17 hM heq
    unfold cmpFastEqChunks at hs hmend
    obtain ⟨hsChunk, hsCbnz⟩ := hs.append
    obtain ⟨hcbnz, hsRem⟩ := hsCbnz.cons
    let imm : BitVec 7 := BitVec.ofNat 7 (2 * q)
    let lC : List Arm64Cold.I :=
      [ldp 13#5 16#5 14#5 imm, ldp 15#5 17#5 1#5 imm,
       eorR 13#5 13#5 15#5, eorR 14#5 14#5 1#5, orrR 13#5 13#5 14#5]
    refine Go.trans (o.code lC hsChunk ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t1 o1 => ?_
    generalize hz1 : exec lC z = z1 at o1
    have s1 : Same [1#5, 13#5, 14#5, 15#5] z.G z1.G := by rw [← hz1]; same
    have M1_eq : z1.M = M1 := by rw [← hz1]; exact hM
    have hrem_len : (cmpFastEqChunks c (q + 1)).length + 1 = 6 * c + 5 := by
      rw [cmpFastEqChunks_length]
    refine Go.trans (o1.bnz_fwd hcbnz (by decide) (by rw [hrem_len]; omega)) fun t2 o2 => ?_
    by_cases hnz : z1.G 13#5 ≠ 0#64
    · rw [ite_eq_left hnz] at o2
      refine Go.refl (.inl ⟨z1, o2.cast ?_ rfl, M1_eq, s1⟩)
      rw [List.length_append, cbnzOut, List.length_cons] at hmend
      simp only [lC, List.length_cons, List.length_nil] at hmend ⊢
      omega
    · rw [ite_eq_right hnz] at o2
      have h0 : z1.G 13#5 = 0#64 := Decidable.not_not.mp hnz
      let blkA := Memory.read_bytes 16 (A + BitVec.ofNat 64 (16 * q)) M1
      let blkB := Memory.read_bytes 16 (B + BitVec.ofNat 64 (16 * q)) M1
      have h13_eq : z1.G 13#5 = (extractLsb' 0 64 blkA ^^^ extractLsb' 0 64 blkB) |||
          (extractLsb' 64 64 blkA ^^^ extractLsb' 64 64 blkB) := by
        dsimp only [blkA, blkB]
        rw [← hz1, ← hM, ← g16, ← g17, ← signExtend_2q_shl3 (q := q) (by omega)]; rfl
      obtain ⟨hlo, hhi⟩ := or_xor_eq_zero (h13_eq.symm.trans h0)
      have hblk : blkA = blkB := by
        rw [← stored_pair blkA, ← stored_pair blkB, hlo, hhi]
      have heq' : ∀ i, i < 16 * (q + 1) → M1 (A + BitVec.ofNat 64 i) = M1 (B + BitVec.ofNat 64 i) := by
        intro i hi
        by_cases hlt : i < 16 * q
        · exact heq i hlt
        · have hk : i - 16 * q < 16 := by omega
          have hb := congrArg (BitVec.extractLsByte · (i - 16 * q)) hblk
          rw [byte_read (by decide) hk, byte_read (by decide) hk,
              BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
              show 16 * q + (i - 16 * q) = i by omega] at hb
          exact hb
      refine Go.mono (ih (q + 1) (m + 5 + 1) (by omega) (o2.cast (by simp [lC] <;> omega) rfl) hsRem
        (by rw [List.length_append, cbnzOut, List.length_cons] at hmend; simp only [List.length_cons, List.length_nil] at hmend ⊢; omega)
        ((s1 16#5 (by decide)).trans g16) ((s1 17#5 (by decide)).trans g17) M1_eq heq') fun v hv => ?_
      rcases hv with ⟨z', o', hM', s'⟩ | ⟨hpc, herr, hld, hm, hr1, hr5, hr12, hg, hall⟩
      · exact .inl ⟨z', o', hM', s1.trans s'⟩
      · refine .inr ⟨hpc.trans (s1 30#5 (by decide)), herr, hld, hm, hr1,
          hr5.trans (by rw [s1 11#5 (by decide)]), hr12.trans (by rw [s1 12#5 (by decide)]),
          fun rn hrn => (hg rn hrn).trans (s1 rn (fun hm' => hrn (by
            revert hm'; simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (rfl | rfl | rfl | rfl) <;> decide))),
          by rwa [show q + 1 + c = q + (c + 1) by omega] at hall⟩

/-! ### Guest/Host Memory Helpers -/

private theorem u8_toUInt32_toBitVec (x : UInt8) : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := rfl

private theorem readU32LE_getLsbD (b : ByteArray) (off i : Nat) (hi : i < 32) :
    (readU32LE b off).toBitVec.getLsbD i = (b.get! (off + i / 8)).toBitVec.getLsbD (i % 8) := by
  have hshl8 : ∀ x : UInt32, (x <<< 8).toBitVec = x.toBitVec <<< 8 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (8 : UInt32).toBitVec % 32 = 8#32 := (by decide); rw [h]; rfl
  have hshl16 : ∀ x : UInt32, (x <<< 16).toBitVec = x.toBitVec <<< 16 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (16 : UInt32).toBitVec % 32 = 16#32 := (by decide); rw [h]; rfl
  have hshl24 : ∀ x : UInt32, (x <<< 24).toBitVec = x.toBitVec <<< 24 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (24 : UInt32).toBitVec % 32 = 24#32 := (by decide); rw [h]; rfl
  unfold readU32LE
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      hshl8, hshl16, hshl24,
      u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hd : i / 8 = 0 := by omega
    have hm : i % 8 = i := by omega
    simp [h8, show i < 16 by omega, show i < 24 by omega,
          show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, hd, hm]
  · by_cases h16 : i < 16
    · have hd : i / 8 = 1 := by omega
      have hm : i % 8 = i - 8 := by omega
      have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [h8, h16, show i < 24 by omega,
            show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
            show i - 8 < 32 by omega, hd, hm, hf0]
    · by_cases h24 : i < 24
      · have hd : i / 8 = 2 := by omega
        have hm : i % 8 = i - 16 := by omega
        have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have hf1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24,
              show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
              show i - 16 < 32 by omega, hd, hm, hf0, hf1]
      · have hd : i / 8 = 3 := by omega
        have hm : i % 8 = i - 24 := by omega
        have hf0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have hf1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        have hf2 : (b.get! (off + 2)).toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h8, h16, h24,
              show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
              show i - 24 < 32 by omega, hd, hm, hf0, hf1, hf2]

private theorem readU32LE_of_le32Bytes {b : ByteArray} {off : Nat} {v : UInt32}
    (h : ∀ i, i < 4 → b.get! (off + i) = (le32Bytes v).get! i) :
    readU32LE b off = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readU32LE_getLsbD b off i hi, h (i / 8) (by omega), le32_get v (by omega),
      byte_shift, BitVec.getLsbD_extractLsByte]
  have h1 : i % 8 ≤ 7 := by omega
  have h1' : i % 8 < 8 := by omega
  have h2 : i / 8 * 8 + i % 8 = i := by omega
  simp [h1, h1', h2]

private theorem extMemLayoutEq_setSlice {m : GuestMem} {d : SliceDst} {data : ByteArray}
    (hsz : data.size = (d.region m).data.size) : ExtMemLayoutEq m (m.setSlice d data) := by
  cases d with
  | stack =>
    exact ⟨⟨rfl, hsz.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | input =>
    exact ⟨⟨rfl, rfl, rfl, rfl, hsz.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | heap =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsz.symm, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | ext idx =>
    exact ⟨memLayoutEq_refl m, extRegionsLayoutEq_set_data m.extRegions idx data hsz⟩

/-- Lift a single-owner slice write (`Done`) to `GuestMapped`, `RegionTables`, `HostReady`,
    and host stack / context preservation. -/
private theorem postWrite_host {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {F off n : Nat} {d : SliceDst} {data : ByteArray} {V : Nat → BitVec 8} {z0 : Sy} {u t : ArmState}
    (R : Ready ver env L m F z0 u)
    (hv : (ownerOf d).Valid m) (hf : off + n ≤ (span L m (ownerOf d)).len)
    (hsz : data.size = (d.region m).data.size)
    (hin : ∀ i, i < n → (data.get! (off + i)).toBitVec = V i)
    (hout : ∀ j, j < data.size → (j < off ∨ off + n ≤ j) → data.get! j = (d.region m).data.get! j)
    (hd : Done u.mem t.mem ((span L m (ownerOf d)).base + BitVec.ofNat 64 off) V 0 n) :
    GuestMapped ver env L (m.setSlice d data) t ∧
    RegionTables ver L (m.setSlice d data) F t ∧
    HostReady env t ∧
    (∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a) ∧
    (∀ i : Nat, i < 0x918 → t.mem (env.ctx + BitVec.ofNat 64 i) = u.mem (env.ctx + BitVec.ofNat 64 i)) := by
  have hown := owns_of_valid (L := L) hv
  have hcan := R.mapped.owned_canon _ hown
  have hsep := R.mapped.owned_sep _ hown
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hD : ((span L m (ownerOf d)).base + BitVec.ofNat 64 off).toNat = (span L m (ownerOf d)).base.toNat + off :=
    add_toNat (by omega)
  have hOut : ∀ x : BitVec 64,
      x.toNat < (span L m (ownerOf d)).base.toNat ∨
      (span L m (ownerOf d)).base.toNat + (span L m (ownerOf d)).len ≤ x.toNat →
      t.mem x = u.mem x := fun x hx => hd.other (by omega)
  have hstk : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = u.mem a := fun a h1 h2 => by
    have hs := hsep.2; unfold HostSpan.disjoint at hs
    exact hOut a (by omega)
  have hctx : ∀ i : Nat, i < 0x918 → t.mem (env.ctx + BitVec.ofNat 64 i) = u.mem (env.ctx + BitVec.ofNat 64 i) := fun i hi => by
    have hc := hsep.1; unfold HostSpan.disjoint HostEnv.ctxSpan at hc; dsimp only at hc
    have ha : (env.ctx + BitVec.ofNat 64 i).toNat = env.ctx.toNat + i := R.wf.ctx_add (by omega)
    exact hOut _ (by omega)
  have hroom := R.room
  exact ⟨mapped_setSlice R.mapped R.wf hv hf hsz hin hout hd,
    (R.tables.congr (fun x h1 h2 => hstk x (by omega) (by omega))).relayout rfl rfl (setSlice_layout hsz).1,
    R.hostReady.congr R.wf (fun x hx => hOut x (R.mapped.ready_apart hx hown)),
    hstk, hctx⟩

/-! ## 7. Top-Level Routine Execution (`memCallBody_exec`) -/

private theorem refused_of_on2 {ver : Version} {irCfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64}
    {img : ByteArray} {jStub : Nat} {k : X64MemCall.Key} {u t : ArmState} {z : Sy}
    (o : On2 base img jStub (memCallBodyWords k) (memCallBodyWords k).length z t)
    (hM : z.M = u.mem) (hs : Same clob (here u).G z.G) :
    MemCallExecOut ver irCfg env L c st fb jStub k base img u t :=
  .refused o.onImg.at' o.onImg.err (o.mem_eq.trans hM) (fun rn hrn => (o.onImg.gpr rn).trans (hs rn hrn))

/-- Shared `memcmp` finalization after `clearRes` (`mem1`) and either fast-equal (`r = 0`)
    or byte-diff scan + store (`r = setWidth 32 x15`). -/
private theorem cmp_finish {ver : Version} {irCfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64}
    {img : ByteArray} {jStub len : Nat} {k : X64MemCall.Key}
    {u t1 t : ArmState} {mem1 : GuestMem} {A B D_res : BitVec 64} {r_bv : BitVec 32}
    (hk : k.kind = .cmp)
    (hleave : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
    (hcu : 18 ≤ (st.vm.cu - 1).toUInt64.toNat)
    (hgaps : c.vm.enableStackFrameGaps = false) (hirg : irCfg.enableStackFrameGaps = false)
    (hn3 : (st.vm.getReg 3).toNat = len) (hpos : 0 < len) (hshort : len < 2750)
    (hband : (st.vm.getReg 10 + 4092).toNat / 2 ^ 32 = 2)
    (halign : (st.vm.getReg 10 + 4092).toNat % 4 = 0)
    (hin_stk : X64StoreFaultGuest.Within mem1.stack (st.vm.getReg 10 + 4092) 4)
    (hclear : st.vm.mem.storeWithCfg irCfg .b4 (st.vm.getReg 10 + 4092) 0 = some mem1)
    (hlay1 : ExtMemLayoutEq st.vm.mem mem1)
    (R1 : Ready ver env L mem1 fb.toNat (here t1) t1)
    (hstk1 : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t1.mem a = u.mem a)
    (hctx1 : ∀ d : Nat, d < 0x918 →
      t1.mem (env.ctx + BitVec.ofNat 64 d) = u.mem (env.ctx + BitVec.ofNat 64 d))
    (wA1 : WinPtr L mem1 (st.vm.getReg 1).toNat len false A)
    (wB1 : WinPtr L mem1 (st.vm.getReg 2).toNat len false B)
    (wRes1 : WinPtr L mem1 (st.vm.getReg 10 + 4092).toNat 4 true D_res)
    (hdiff : Diff (fun i => t1.mem (A + BitVec.ofNat 64 i)) (fun i => t1.mem (B + BitVec.ofNat 64 i)) len r_bv)
    (hd2 : Done t1.mem t.mem D_res (fun i => r_bv.extractLsByte i) 0 4)
    (hpc : r .PC t = r (.GPR 30#5) u) (herr : r .ERR t = .None) (hld : CodeBuf.LoadedArm64 t base img)
    (hr0 : r (.GPR 1#5) t = BitVec.signExtend 64 r_bv)
    (hr4 : r (.GPR 5#5) t = (st.vm.getReg 10 + 4092).toBitVec)
    (hrcu : r (.GPR 12#5) t = r (.GPR 12#5) u - 18#64)
    (hgpr : ∀ rn, rn ∉ ([1#5, 5#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) u) :
    MemCallExecOut ver irCfg env L c st fb jStub k base img u t := by
  let vaRes : UInt64 := st.vm.getReg 10 + 4092
  have hbandV : vaRes.toNat / 2 ^ 32 = 2 := hband
  obtain ⟨b1, o1, R1s, -, r1s⟩ := read_slice R1.mapped hgaps wA1 hpos hn3
  obtain ⟨b2, o2, R2s, -, r2s⟩ := read_slice R1.mapped hgaps wB1 hpos hn3
  obtain ⟨d_r, off_r, W_r, hwr_r, hoff_r, hv_r, hp_r, hfit_r⟩ := write_slice (len := 4) R1.mapped hgaps wRes1 (by decide) rfl
  let res : Int32 := compareBytesDiffAt b1 o1 b2 o2 len
  have hres_bv : res.toUInt32.toBitVec = r_bv := diff_is hdiff r1s r2s
  have hres_sext : (sext32To64 res).toBitVec = BitVec.signExtend 64 r_bv := by
    rw [sext32To64_toBitVec, ← hres_bv]; rfl
  have hs4 : (le32Bytes res.toUInt32).size = 4 := rfl
  let data2 := blitBytesSlice (d_r.region mem1).data off_r (le32Bytes res.toUInt32) 0 4
  let mem2 := mem1.setSlice d_r data2
  -- Show `d_r = .stack` and `mem2.loadWithCfg irCfg .b4 vaRes = some res.toUInt32.toUInt64`
  have hsv : mem1.stack.vaddr.toNat = 2 * 2 ^ 32 := by
    rw [show mem1.stack.vaddr = _ from R1.mapped.flat_vaddr .stack (by decide)]; rfl
  have hstk_eq : d_r = .stack ∧ off_r = vaRes.toNat - 2 * 2 ^ 32 ∧ vaRes.toNat - 2 * 2 ^ 32 + 4 ≤ mem1.stack.data.size := by
    have hoff_stk : mem1.stack.offsetOf vaRes 4 = some (vaRes.toNat - mem1.stack.vaddr.toNat) :=
      MemSyscalls.offset_hit hin_stk.1 hin_stk.2
    have hWr := W_r
    unfold locateWrite at hWr
    rw [MemSyscalls.slice_flat hgaps, hoff_stk] at hWr
    injection hWr with heq
    have hd_eq : d_r = .stack := congrArg Prod.fst heq.symm
    have ho_eq : off_r = vaRes.toNat - mem1.stack.vaddr.toNat := congrArg Prod.snd heq.symm
    exact ⟨hd_eq, by rw [← hsv]; exact ho_eq, by rw [← hsv]; exact hin_stk.2⟩
  obtain ⟨hd_stk, hoff_stk, hstk_fit⟩ := hstk_eq
  have hload2 : mem2.loadWithCfg irCfg .b4 vaRes = some res.toUInt32.toUInt64 := by
    unfold GuestMem.loadWithCfg
    rw [hirg]; simp only [Bool.not_false, ↓reduceIte]
    unfold GuestMem.load
    dsimp only
    have hm2_stk : mem2.stack = { mem1.stack with data := blitBytesSlice mem1.stack.data off_r (le32Bytes res.toUInt32) 0 4 } := by
      dsimp only [mem2, data2]; rw [hd_stk]; rfl
    have hoff2 : mem2.stack.offsetOf vaRes MemWidth.b4.bytes = some off_r := by
      rw [hm2_stk]
      have := MemSyscalls.offset_hit (r := { mem1.stack with data := blitBytesSlice mem1.stack.data off_r (le32Bytes res.toUInt32) 0 4 })
        (va := vaRes) (len := MemWidth.b4.bytes) (by show mem1.stack.vaddr.toNat ≤ vaRes.toNat; omega)
        (by show vaRes.toNat - mem1.stack.vaddr.toNat + 4 ≤ (blitBytesSlice _ _ _ _ _).size; rw [blit_size]; omega)
      simpa only [hsv, hoff_stk] using this
    rw [hoff2]
    dsimp only
    refine congrArg (fun x : UInt32 => some x.toUInt64) (?_ : readU32LE mem2.stack.data off_r = res.toUInt32)
    rw [hm2_stk]
    refine readU32LE_of_le32Bytes fun i hi => ?_
    rw [blit_in (n := 4) (so := 0) (src := le32Bytes res.toUInt32) (Nat.le_of_eq hs4.symm) (by rw [hd_stk] at hoff_r; exact hoff_r) hi, Nat.zero_add]
  obtain ⟨hm2, htab2, hready2, hstk2, hctx2⟩ :=
    postWrite_host R1 hv_r hfit_r blit_size
      (fun i hi => by rw [blit_in (n := 4) (so := 0) (src := le32Bytes res.toUInt32) (Nat.le_of_eq hs4.symm) hoff_r hi, Nat.zero_add, le32_get _ hi, hres_bv, byte_shift])
      (fun j hj ho => blit_out (n := 4) (so := 0) (src := le32Bytes res.toUInt32) (Nat.le_of_eq hs4.symm) hoff_r (by rw [blit_size] at hj; exact hj) ho)
      (hp_r ▸ hd2)
  refine .compared hk hpc herr hld hleave hcu mem1 mem2 res
    (extMemLayoutEq_trans hlay1 (extMemLayoutEq_setSlice blit_size))
    hclear hload2
    (fun vm2 hr1v hr2v hr3v hr4v hmv hcu0v hcu10v => ?_)
    (hr0.trans hres_sext.symm) hr4 hrcu hgpr hm2 htab2 hready2
    (fun a h1 h2 => (hstk2 a h1 h2).trans (hstk1 a h1 h2))
    (fun d hd => (hctx2 d hd).trans (hctx1 d hd))
  have hR1v : resolveReadSlice c.vm vm2.mem (vm2.getReg 1) (vm2.getReg 3) = some (b1, o1) := by
    rw [hmv, hr1v, hr3v]; exact R1s
  have hR2v : resolveReadSlice c.vm vm2.mem (vm2.getReg 2) (vm2.getReg 3) = some (b2, o2) := by
    rw [hmv, hr2v, hr3v]; exact R2s
  have hWv : locateWrite c.vm vm2.mem (vm2.getReg 4) 4 = some (d_r, off_r) := by
    rw [hmv, hr4v]; exact W_r
  have hca := compare_answer (vm := vm2) hgaps hcu0v hcu10v (by rw [hr3v]; exact hn3) hshort
    hR1v hR2v hWv (by rw [hmv]; exact hwr_r) (by rw [hmv]; exact hsv)
    (by rw [hr4v]; omega) (by rw [hmv, hr4v]; exact hstk_fit) (by rw [hr4v]; exact halign)
  simpa only [hmv, mem2, data2, res] using hca

/-- Execute the `.copy` / `.move` body after prefix guards pass. -/
private theorem memCall_copy_exec {ver : Version} {irCfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64}
    {img : ByteArray} {jStub mIn : Nat} {k : X64MemCall.Key} {u tIn : ArmState} {z3 : Sy}
    (hk_or : k.kind = .copy ∨ k.kind = .move)
    (hblt : (memCallBodyWords k).length < 400)
    (hleave : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
    (hcu14 : 14 ≤ (st.vm.cu - 1).toUInt64.toNat)
    (hown : k.len.toNat ≠ 0 → X64MemCall.ownLen k.kind k.len.toUInt64 = true)
    (R : Ready ver env L st.vm.mem fb.toNat (here u) u)
    (hgaps : c.vm.enableStackFrameGaps = false)
    (hr1 : r (.GPR 2#5) u = (st.vm.getReg 1).toBitVec)
    (hr2 : r (.GPR 3#5) u = (st.vm.getReg 2).toBitVec)
    (hr3 : r (.GPR 4#5) u = (st.vm.getReg 3).toBitVec)
    (oIn : On2 base img jStub (memCallBodyWords k) mIn z3 tIn)
    (hM3 : z3.M = u.mem) (s3 : Same clob (here u).G z3.G)
    (hpos : 0 < (st.vm.getReg 3).toNat) (hshort : (st.vm.getReg 3).toNat < 2750)
    (hn_eq : k.len.toNat ≠ 0 → (st.vm.getReg 3).toNat = k.len.toNat)
    (hsIn : SubAt (memCallBodyWords k) mIn
      (apartWords (findSideWords 2#5 16#5 k.dst true (findSideWords 3#5 17#5 k.src false
        (encodeMovReg64 13#5 17#5 ::
          (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
             copyUnrollWords k.len.toNat ++ [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
           else
             copyLoopWords [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]))))))
    (hEndIn : mIn +
      (apartWords (findSideWords 2#5 16#5 k.dst true (findSideWords 3#5 17#5 k.src false
        (encodeMovReg64 13#5 17#5 ::
          (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
             copyUnrollWords k.len.toNat ++ [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
           else
             copyLoopWords [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]))))).length =
      (memCallBodyWords k).length) :
    Go tIn (fun t => MemCallExecOut ver irCfg env L c st fb jStub k base img u t) := by
  let body := memCallBodyWords k
  let n : Nat := k.len.toNat
  let len : Nat := (st.vm.getReg 3).toNat
  let epilogue : List (BitVec 32) := [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
  have hlt4096 : len < 4096 := by omega
  have hn4_3 : (z3.G 4#5).toNat = len := congrArg BitVec.toNat ((s3 4#5 (by decide)).trans hr3)
  -- 4a. Non-overlap check
  refine Go.trans (apartWords_exec oIn hsIn hEndIn hblt
    ((s3 2#5 (by decide)).trans hr1) ((s3 3#5 (by decide)).trans hr2) hn4_3) fun tA ⟨zA, hMA, sA, hresA⟩ => ?_
  have s3A : Same clob (here u).G zA.G := s3.trans (sA.mono (by decide))
  have MA : zA.M = u.mem := hMA.trans hM3
  rcases hresA with oRefA | ⟨oA, hsD, hEndD, hvdisj, habs⟩
  · exact Go.refl (refused_of_on2 oRefA MA s3A)
  -- 4b. Resolve destination (`r1` -> `x16`, writable)
  have RA : Ready ver env L st.vm.mem fb.toNat zA tA :=
    R.keep (oA.mem_eq.trans MA) (s3A 0#5 (by decide)) (s3A 29#5 (by decide)) (s3A 31#5 (by decide))
  refine Go.trans (findSideWords_exec oA hsD hEndD hblt RA hgaps
    ((s3A 2#5 (by decide)).trans hr1) (congrArg BitVec.toNat ((s3A 4#5 (by decide)).trans hr3)) hpos hlt4096
    (by decide) (by decide) (by decide) (by decide)) fun tD ⟨zD, hMD, sD, hresD⟩ => ?_
  have s3D : Same clob (here u).G zD.G := s3A.trans (sD.mono (by decide))
  have MD : zD.M = u.mem := hMD.trans MA
  rcases hresD with oRefD | ⟨mS, oD, hsS, hEndS, wD⟩
  · exact Go.refl (refused_of_on2 oRefD MD s3D)
  -- 4c. Resolve source (`r2` -> `x17`, readable)
  have RD : Ready ver env L st.vm.mem fb.toNat zD tD :=
    R.keep (oD.mem_eq.trans MD) (s3D 0#5 (by decide)) (s3D 29#5 (by decide)) (s3D 31#5 (by decide))
  refine Go.trans (findSideWords_exec oD hsS hEndS hblt RD hgaps
    ((s3D 3#5 (by decide)).trans hr2) (congrArg BitVec.toNat ((s3D 4#5 (by decide)).trans hr3)) hpos hlt4096
    (by decide) (by decide) (by decide) (by decide)) fun tS ⟨zS, hMS, sS, hresS⟩ => ?_
  have s3S : Same clob (here u).G zS.G := s3D.trans (sS.mono (by decide))
  have MS : zS.M = u.mem := hMS.trans MD
  rcases hresS with oRefS | ⟨mC, oS, hsC, _, wS⟩
  · exact Go.refl (refused_of_on2 oRefS MS s3S)
  have g16S : zS.G 16#5 = zD.G 16#5 := sS 16#5 (by decide)
  rw [← g16S] at wD
  generalize hD : zS.G 16#5 = D at wD
  generalize hS : zS.G 17#5 = S at wS
  have fD : D.toNat + len ≤ 2 ^ 64 := win_fits wD R.mapped
  have fS : S.toNat + len ≤ 2 ^ 64 := win_fits wS R.mapped
  have hdisj : D.toNat + len ≤ S.toNat ∨ S.toNat + len ≤ D.toNat :=
    host_disj_of_guest_disj R.mapped wD wS hvdisj
  -- 4d. `mov x13, x17` followed by unrolled or looped copy
  obtain ⟨hmov13, hsBody⟩ := hsC.cons
  refine Go.trans (oS.one (movR 13#5 17#5) hmov13 trivial) fun tC0 oC0 => ?_
  generalize hzC0 : (movR 13#5 17#5).f zS = zC0 at oC0
  have sC0 : Same clob (here u).G zC0.G := by rw [← hzC0]; exact s3S.up (rd := 13#5) (by decide) _
  have MC0 : zC0.M = u.mem := by rw [← hzC0]; exact MS
  have g13_C0 : zC0.G 13#5 = S := by rw [← hzC0]; show up zS.G 13#5 (zS.G 17#5) 13#5 = S; rw [up_self, hS]
  have g16_C0 : zC0.G 16#5 = D := by rw [← hzC0]; exact hD
  have hCopy : Go tC0 (fun v => ∃ zF mE, On2 base img jStub body mE zF v ∧
      SubAt body mE epilogue ∧ Same clob (here u).G zF.G ∧ Done u.mem zF.M D (bytesAt u.mem S) 0 len) := by
    by_cases hunr : (n != 0 && decide (n ≤ 256)) = true
    · rw [ite_eq_left hunr] at hsBody
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hunr
      have hlen_n : len = n := hn_eq hunr.1
      have hn8 : 8 ≤ n := by
        have hb := ownLen_bounds (hown hunr.1)
        rcases hk_or with hk | hk <;> rw [hk] at hb <;> exact hb.1
      obtain ⟨hsU, hsE⟩ := hsBody.append
      refine Go.mono (copyUnroll_exec hn8 hunr.2 (hlen_n ▸ fS) (hlen_n ▸ fD) (hlen_n ▸ hdisj) oC0 hsU g13_C0 g16_C0)
        fun v ⟨zF, oF, sF, dF⟩ =>
          ⟨zF, _, oF, hsE, sC0.trans sF, by rw [MC0] at dF; rwa [hlen_n]⟩
    · rw [ite_eq_right hunr] at hsBody
      unfold copyLoopWords at hsBody
      obtain ⟨hmov14, hsLoop⟩ := hsBody.cons
      refine Go.trans (oC0.one (movR 14#5 4#5) hmov14 trivial) fun tC1 oC1 => ?_
      generalize hzC1 : (movR 14#5 4#5).f zC0 = zC1 at oC1
      have sC1 : Same clob (here u).G zC1.G := by rw [← hzC1]; exact sC0.up (rd := 14#5) (by decide) _
      have MC1 : zC1.M = u.mem := by rw [← hzC1]; exact MC0
      have g14_C1 : zC1.G 14#5 = BitVec.ofNat 64 len := by
        rw [← hzC1]; show up zC0.G 14#5 (zC0.G 4#5) 14#5 = _
        rw [up_self, sC0 4#5 (by decide), show (here u).G 4#5 = (st.vm.getReg 3).toBitVec from hr3]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
      have g13_C1 : zC1.G 13#5 = S := by rw [← hzC1]; exact g13_C0
      have g16_C1 : zC1.G 16#5 = D := by rw [← hzC1]; exact g16_C0
      have hI0 : Up zC1.G u.mem D S len len zC1.G zC1.M :=
        ⟨Nat.le_refl _, by rw [g13_C1, Nat.sub_self, BitVec.add_zero],
         by rw [g16_C1, Nat.sub_self, BitVec.add_zero],
         by rw [Nat.sub_self, MC1]; exact Done.none _ _ _ _, Same.refl _ _⟩
      refine Go.mono (run_rounds64 (up_keeps (G0 := zC1.G) (M0 := u.mem) fS fD (hdisj.imp (fun h => by omega) id))
        copy64_eq (fun _ => by repeat' constructor) (by decide)
        (by decide) (fun w => by cases w <;> decide) oC1 hsLoop g14_C1 hlt4096 hI0)
        fun v ⟨zF, mE, oF, hsE, IF⟩ =>
          ⟨zF, mE, oF, hsE, sC1.trans IF.same, by simpa using IF.mem⟩
  -- 4e. Epilogue (`mov x1, x2; sub x12, x12, #14; ret`)
  refine Go.trans hCopy fun tF ⟨zF, mE, oF, hsE, sF, dF⟩ => ?_
  obtain ⟨hE1, hsE1⟩ := hsE.cons
  obtain ⟨hE2, hsE2⟩ := hsE1.cons
  obtain ⟨hRet, -⟩ := hsE2.cons
  refine Go.trans (oF.one (movR 1#5 2#5) hE1 trivial) fun tE1 oE1 => ?_
  refine Go.trans (oE1.one (subI 12#5 12#5 14#12) hE2 trivial) fun tE2 oE2 => ?_
  refine Go.mono (oE2.ret hRet) fun v ⟨hpc, herr_v, hld_v, hg_v, hm_v⟩ => ?_
  obtain ⟨buf, so, Rsl, hso, hrd⟩ := read_slice R.mapped hgaps wS hpos rfl
  obtain ⟨d, off, Wsl, hwr_d, hoff_d, hv_d, hp_d, hfit_d⟩ := write_slice R.mapped hgaps wD hpos rfl
  let data' := blitBytesSlice (d.region st.vm.mem).data off buf so len
  let m' := st.vm.mem.setSlice d data'
  have h14 : zeroExtend 64 14#12 = 14#64 := by decide
  have hM_v : v.mem = zF.M := hm_v
  obtain ⟨hm', htab', hready', hstk', hctx'⟩ :=
    postWrite_host R hv_d hfit_d blit_size
      (fun i hi => by rw [blit_in hso hoff_d hi, ← hrd i hi])
      (fun j hj ho => blit_out hso hoff_d (by rw [blit_size] at hj; exact hj) ho)
      (by rw [hM_v, ← hp_d]; exact dF)
  refine .copied hk_or
    (hpc.trans (sF 30#5 (by decide)))
    herr_v hld_v hleave hcu14 m' (extMemLayoutEq_setSlice blit_size)
    (fun vm2 hr1v hr2v hr3v hmv hcu0v hcu10v => ?_)
    (by rw [hg_v]; exact sF 2#5 (by decide))
    (by rw [hg_v]; show zF.G 12#5 - zeroExtend 64 14#12 = _; rw [sF 12#5 (by decide), h14]; rfl)
    (fun rn hrn => by
      rw [hg_v]
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
      show up (up zF.G 1#5 _) 12#5 _ rn = _
      rw [up_ne _ _ hrn.2.1, up_ne _ _ hrn.1, sF rn (by
        simp only [clob, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
        exact hrn.2.2)]
      rfl)
    hm' htab' hready' hstk' hctx'
  have hhash_or : (if k.kind = .copy then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE) = SYS_SOL_MEMCPY ∨
      (if k.kind = .copy then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE) = SYS_SOL_MEMMOVE := by
    split
    · exact .inl rfl
    · exact .inr rfl
  have habs_vm2 : ¬ absDiffU64 (vm2.getReg 1) (vm2.getReg 2) < vm2.getReg 3 := by
    rw [hr1v, hr2v, hr3v]
    have hlen_u64 : UInt64.ofNat len = st.vm.getReg 3 := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (st.vm.getReg 3).toNat_lt]
    rwa [hlen_u64] at habs
  have hca := copy_answer (vm := vm2) hhash_or hcu0v hcu10v (by rw [hr3v]) hpos hshort (fun _ => habs_vm2)
    (by rw [hmv, hr2v, hr3v]; exact Rsl) (by rw [hmv, hr1v, hr3v]; exact Wsl) (by rw [hmv]; exact hwr_d)
  simpa only [hmv, m', data'] using hca

/-- Execute the `.set` body after prefix guards pass. -/
private theorem memCall_set_exec {ver : Version} {irCfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64}
    {img : ByteArray} {jStub mIn : Nat} {k : X64MemCall.Key} {u tIn : ArmState} {z3 : Sy}
    (hk : k.kind = .set)
    (hblt : (memCallBodyWords k).length < 400)
    (hleave : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
    (hcu15 : 15 ≤ (st.vm.cu - 1).toUInt64.toNat)
    (hown : k.len.toNat ≠ 0 → X64MemCall.ownLen k.kind k.len.toUInt64 = true)
    (R : Ready ver env L st.vm.mem fb.toNat (here u) u)
    (hgaps : c.vm.enableStackFrameGaps = false)
    (hr1 : r (.GPR 2#5) u = (st.vm.getReg 1).toBitVec)
    (hr2 : r (.GPR 3#5) u = (st.vm.getReg 2).toBitVec)
    (hr3 : r (.GPR 4#5) u = (st.vm.getReg 3).toBitVec)
    (oIn : On2 base img jStub (memCallBodyWords k) mIn z3 tIn)
    (hM3 : z3.M = u.mem) (s3 : Same clob (here u).G z3.G)
    (hpos : 0 < (st.vm.getReg 3).toNat) (hshort : (st.vm.getReg 3).toNat < 2750)
    (hn_eq : k.len.toNat ≠ 0 → (st.vm.getReg 3).toNat = k.len.toNat)
    (hsIn : SubAt (memCallBodyWords k) mIn
      (findSideWords 2#5 16#5 k.dst true
        (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
           setUnrollWords k.len.toNat ++
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
         else
           setLoopWords
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5])))
    (hEndIn : mIn +
      (findSideWords 2#5 16#5 k.dst true
        (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
           setUnrollWords k.len.toNat ++
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
         else
           setLoopWords
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5])).length =
      (memCallBodyWords k).length) :
    Go tIn (fun t => MemCallExecOut ver irCfg env L c st fb jStub k base img u t) := by
  let body := memCallBodyWords k
  let n : Nat := k.len.toNat
  let len : Nat := (st.vm.getReg 3).toNat
  let epilogue : List (BitVec 32) :=
    [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
  have hlt4096 : len < 4096 := by omega
  have hn4_3 : (z3.G 4#5).toNat = len := congrArg BitVec.toNat ((s3 4#5 (by decide)).trans hr3)
  have R3 : Ready ver env L st.vm.mem fb.toNat z3 tIn :=
    R.keep (oIn.mem_eq.trans hM3) (s3 0#5 (by decide)) (s3 29#5 (by decide)) (s3 31#5 (by decide))
  -- 4a. Resolve destination (`r1` -> `x16`, writable)
  refine Go.trans (findSideWords_exec oIn hsIn hEndIn hblt R3 hgaps
    ((s3 2#5 (by decide)).trans hr1) hn4_3 hpos hlt4096
    (by decide) (by decide) (by decide) (by decide)) fun tD ⟨zD, hMD, sD, hresD⟩ => ?_
  have s3D : Same clob (here u).G zD.G := s3.trans (sD.mono (by decide))
  have MD : zD.M = u.mem := hMD.trans hM3
  rcases hresD with oRefD | ⟨mC, oD, hsC, _, wD⟩
  · exact Go.refl (refused_of_on2 oRefD MD s3D)
  generalize hD : zD.G 16#5 = D at wD
  have fD : D.toNat + len ≤ 2 ^ 64 := win_fits wD R.mapped
  -- 4b. Unrolled or looped fill
  have hFill : Go tD (fun v => ∃ zF mE, On2 base img jStub body mE zF v ∧
      SubAt body mE epilogue ∧ Same clob (here u).G zF.G ∧
      Done u.mem zF.M D (fun _ => (st.vm.getReg 2).toBitVec.setWidth 8) 0 len) := by
    by_cases hunr : (n != 0 && decide (n ≤ 256)) = true
    · rw [ite_eq_left hunr] at hsC
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hunr
      have hlen_n : len = n := hn_eq hunr.1
      have hn16 : 16 ≤ n := by
        have hb := ownLen_bounds (hown hunr.1)
        rw [hk] at hb; exact hb.1
      obtain ⟨hsU, hsE⟩ := hsC.append
      refine Go.mono (setUnroll_exec hn16 hunr.2 (hlen_n ▸ fD) oD hsU ((s3D 3#5 (by decide)).trans hr2) hD)
        fun v ⟨zF, oF, sF, dF⟩ =>
          ⟨zF, _, oF, hsE, s3D.trans sF, by rw [MD] at dF; rwa [hlen_n]⟩
    · rw [ite_eq_right hunr] at hsC
      unfold setLoopWords at hsC
      obtain ⟨hsSpM, hsLoop⟩ := hsC.append
      obtain ⟨hsSp, hsMov⟩ := hsSpM.append
      refine Go.trans (spreadByte_exec oD hsSp ((s3D 3#5 (by decide)).trans hr2)) fun t1 ⟨zS1, oS1, hMS1, sS1, h15⟩ => ?_
      have hsSp_len : spreadByteWords.length = 4 := rfl
      rw [hsSp_len] at hsMov
      let lM : List Arm64Cold.I := [movR 13#5 16#5, movR 14#5 4#5]
      refine Go.trans (oS1.code lM hsMov ⟨trivial, trivial, trivial⟩) fun t2 oS2 => ?_
      generalize hzS2 : exec lM zS1 = zS2 at oS2
      have sS2 : Same clob (here u).G zS2.G := by
        rw [← hzS2]; exact ((s3D.trans (sS1.mono (by decide))).up (rd := 13#5) (by decide) _).up (rd := 14#5) (by decide) _
      have MS2 : zS2.M = u.mem := by rw [← hzS2]; exact hMS1.trans MD
      have g13_S2 : zS2.G 13#5 = D := by
        rw [← hzS2]; exact (sS1 16#5 (by decide)).trans hD
      have g14_S2 : zS2.G 14#5 = BitVec.ofNat 64 len := by
        rw [← hzS2]; show zS1.G 4#5 = _
        rw [sS1 4#5 (by decide), s3D 4#5 (by decide),
            show (here u).G 4#5 = (st.vm.getReg 3).toBitVec from hr3]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
      have g15_S2 : ∀ i, i < 8 → (zS2.G 15#5).extractLsByte i = (st.vm.getReg 2).toBitVec.setWidth 8 := fun i hi => by
        have : zS2.G 15#5 = zS1.G 15#5 := by
          rw [← hzS2]; rfl
        rw [this]; exact h15 i hi
      have hI0 : Fill zS2.G u.mem D ((st.vm.getReg 2).toBitVec.setWidth 8) len len zS2.G zS2.M :=
        ⟨Nat.le_refl _, by rw [g13_S2, Nat.sub_self, BitVec.add_zero], g15_S2,
         by rw [Nat.sub_self, MS2]; exact Done.none _ _ _ _, Same.refl _ _⟩
      have oS2' : On2 base img jStub body (mC + 6) zS2 t2 := oS2.cast (by simp [lM] <;> omega) rfl
      have hsLoop' := hsLoop.cast (m' := mC + 6) (by simp only [List.length_append, hsSp_len, List.length_cons, List.length_nil] <;> omega)
      refine Go.mono (run_rounds64 (fill_keeps (G0 := zS2.G) (M0 := u.mem) fD)
        fill64_eq (fun _ => by repeat' constructor) (by decide)
        (by decide) (fun w => by cases w <;> decide) oS2' hsLoop' g14_S2 hlt4096 hI0)
        fun v ⟨zF, mE, oF, hsE, IF⟩ =>
          ⟨zF, mE, oF, hsE, sS2.trans IF.same, by simpa using IF.mem⟩
  -- 4c. Epilogue (`ubfx x3, x3, #0, #8; mov x1, x2; sub x12, x12, #15; ret`)
  refine Go.trans hFill fun tF ⟨zF, mE, oF, hsE, sF, dF⟩ => ?_
  obtain ⟨hE0, hsE0⟩ := hsE.cons
  obtain ⟨hE1, hsE1⟩ := hsE0.cons
  obtain ⟨hE2, hsE2⟩ := hsE1.cons
  obtain ⟨hRet, -⟩ := hsE2.cons
  refine Go.trans (oF.one (ubfx 3#5 3#5 0 8) hE0 trivial) fun tE0 oE0 => ?_
  refine Go.trans (oE0.one (movR 1#5 2#5) hE1 trivial) fun tE1 oE1 => ?_
  refine Go.trans (oE1.one (subI 12#5 12#5 15#12) hE2 trivial) fun tE2 oE2 => ?_
  refine Go.mono (oE2.ret hRet) fun v ⟨hpc, herr_v, hld_v, hg_v, hm_v⟩ => ?_
  obtain ⟨d, off, Wsl, hwr_d, hoff_d, hv_d, hp_d, hfit_d⟩ := write_slice R.mapped hgaps wD hpos rfl
  let data' := fillBytes (d.region st.vm.mem).data off len (st.vm.getReg 2).toUInt8
  let m' := st.vm.mem.setSlice d data'
  have h15 : zeroExtend 64 15#12 = 15#64 := by decide
  have hr2_and : (evalUbfx64 (.ofBitVec (st.vm.getReg 2).toBitVec) 0 8).toBitVec = (st.vm.getReg 2 &&& 255).toBitVec := by
    rw [low8]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 ((st.vm.getReg 2).toNat % 2 ^ 8)).toNat = (st.vm.getReg 2 &&& 255).toNat
    rw [BitVec.toNat_ofNat, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hbyte_eq : (st.vm.getReg 2 &&& 255).toUInt8 = (st.vm.getReg 2).toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq
    show ((st.vm.getReg 2).toBitVec &&& (255 : UInt64).toBitVec).setWidth 8 = (st.vm.getReg 2).toBitVec.setWidth 8
    apply BitVec.eq_of_toNat_eq
    have h255 : (255 : UInt64).toBitVec.toNat = 2 ^ 8 - 1 := rfl
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  obtain ⟨hm', htab', hready', hstk', hctx'⟩ :=
    postWrite_host R hv_d hfit_d (fillBytes_size _ off len (st.vm.getReg 2).toUInt8)
      (fun i hi => by rw [fill_get hoff_d, ite_eq_left (by omega)])
      (fun j hj ho => by rw [fill_get hoff_d, ite_eq_right (by omega)])
      (by rw [hm_v, ← hp_d]; exact dF)
  refine .filled hk
    (hpc.trans (sF 30#5 (by decide)))
    herr_v hld_v hleave hcu15 m' (extMemLayoutEq_setSlice (fillBytes_size _ _ _ _))
    (fun vm2 hr1v hr2v hr3v hmv hcu0v hcu10v => ?_)
    (by rw [hg_v]; exact sF 2#5 (by decide))
    (by rw [hg_v]; show (evalUbfx64 (.ofBitVec (zF.G 3#5)) 0 8).toBitVec = _; rw [sF 3#5 (by decide), show (here u).G 3#5 = _ from hr2, hr2_and])
    (by rw [hg_v]; show zF.G 12#5 - zeroExtend 64 15#12 = _; rw [sF 12#5 (by decide), h15]; rfl)
    (fun rn hrn => by
      rw [hg_v]
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
      show up (up (up zF.G 3#5 _) 1#5 _) 12#5 _ rn = _
      rw [up_ne _ _ hrn.2.2.1, up_ne _ _ hrn.1, up_ne _ _ hrn.2.1, sF rn (by
        simp only [clob, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
        exact hrn.2.2.2)]
      rfl)
    hm' htab' hready' hstk' hctx'
  have hfa := fill_answer (vm := vm2) hcu0v hcu10v (by rw [hr3v]) hpos hshort
    (by rw [hmv, hr1v, hr3v]; exact Wsl) (by rw [hmv]; exact hwr_d)
  simpa only [hmv, hr2v, hbyte_eq, m', data'] using hfa

/-- Execute the `.cmp` body after prefix guards pass. -/
private theorem memCall_cmp_exec {ver : Version} {irCfg : AgaveConfig} {env : HostEnv}
    {L : HostLayout} {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64}
    {img : ByteArray} {jStub mIn : Nat} {k : X64MemCall.Key} {u tIn : ArmState} {z3 : Sy}
    (hk : k.kind = .cmp)
    (hblt : (memCallBodyWords k).length < 400)
    (hleave : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)
    (hcu18 : 18 ≤ (st.vm.cu - 1).toUInt64.toNat)
    (hown : k.len.toNat ≠ 0 → X64MemCall.ownLen k.kind k.len.toUInt64 = true)
    (R : Ready ver env L st.vm.mem fb.toNat (here u) u)
    (hgaps : c.vm.enableStackFrameGaps = false) (hirg : irCfg.enableStackFrameGaps = false)
    (hr1 : r (.GPR 2#5) u = (st.vm.getReg 1).toBitVec)
    (hr2 : r (.GPR 3#5) u = (st.vm.getReg 2).toBitVec)
    (hr3 : r (.GPR 4#5) u = (st.vm.getReg 3).toBitVec)
    (hr10 : r (.GPR 11#5) u = (st.vm.getReg 10).toBitVec)
    (oIn : On2 base img jStub (memCallBodyWords k) mIn z3 tIn)
    (hM3 : z3.M = u.mem) (s3 : Same clob (here u).G z3.G)
    (hpos : 0 < (st.vm.getReg 3).toNat) (hshort : (st.vm.getReg 3).toNat < 2750)
    (hn_eq : k.len.toNat ≠ 0 → (st.vm.getReg 3).toNat = k.len.toNat)
    (hsIn : SubAt (memCallBodyWords k) mIn
      (cmpSlotGuardWords (findSideWords 2#5 16#5 k.dst false (findSideWords 3#5 17#5 k.src false
        ([encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
          encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12] ++
         (if k.len.toNat != 0 then cmpFastEqChunks (k.len.toNat / 16) 0 ++ cmpMismatchTailWords
          else cmpMismatchTailWords))))))
    (hEndIn : mIn +
      (cmpSlotGuardWords (findSideWords 2#5 16#5 k.dst false (findSideWords 3#5 17#5 k.src false
        ([encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
          encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12] ++
         (if k.len.toNat != 0 then cmpFastEqChunks (k.len.toNat / 16) 0 ++ cmpMismatchTailWords
          else cmpMismatchTailWords))))).length =
      (memCallBodyWords k).length) :
    Go tIn (fun t => MemCallExecOut ver irCfg env L c st fb jStub k base img u t) := by
  let body := memCallBodyWords k
  let n : Nat := k.len.toNat
  let len : Nat := (st.vm.getReg 3).toNat
  have hlt4096 : len < 4096 := by omega
  -- 4a. Stack result slot guard (`[r10 + 4092]` in band 2, 4-byte aligned, in `wrWinTbl[2]`)
  refine Go.trans (cmpSlotGuard_exec oIn hsIn hEndIn hblt ((s3 11#5 (by decide)).trans hr10))
    fun tG ⟨zG, hMG, sG, hresG⟩ => ?_
  have s3G : Same clob (here u).G zG.G := s3.trans (sG.mono (by decide))
  have MG : zG.M = u.mem := hMG.trans hM3
  rcases hresG with oRefG | ⟨oG, hsA, hEndA, hband, halign, hfitRes⟩
  · exact Go.refl (refused_of_on2 oRefG MG s3G)
  -- 4b. Resolve operand 1 (`r1` -> `x16`, readable)
  have RG : Ready ver env L st.vm.mem fb.toNat zG tG :=
    R.keep (oG.mem_eq.trans MG) (s3G 0#5 (by decide)) (s3G 29#5 (by decide)) (s3G 31#5 (by decide))
  refine Go.trans (findSideWords_exec oG hsA hEndA hblt RG hgaps
    ((s3G 2#5 (by decide)).trans hr1) (congrArg BitVec.toNat ((s3G 4#5 (by decide)).trans hr3)) hpos hlt4096
    (by decide) (by decide) (by decide) (by decide)) fun tA ⟨zA, hMA, sA, hresA⟩ => ?_
  have s3A : Same clob (here u).G zA.G := s3G.trans (sA.mono (by decide))
  have MA : zA.M = u.mem := hMA.trans MG
  rcases hresA with oRefA | ⟨mB, oA, hsB, hEndB, wA⟩
  · exact Go.refl (refused_of_on2 oRefA MA s3A)
  -- 4c. Resolve operand 2 (`r2` -> `x17`, readable)
  have RA : Ready ver env L st.vm.mem fb.toNat zA tA :=
    R.keep (oA.mem_eq.trans MA) (s3A 0#5 (by decide)) (s3A 29#5 (by decide)) (s3A 31#5 (by decide))
  refine Go.trans (findSideWords_exec oA hsB hEndB hblt RA hgaps
    ((s3A 3#5 (by decide)).trans hr2) (congrArg BitVec.toNat ((s3A 4#5 (by decide)).trans hr3)) hpos hlt4096
    (by decide) (by decide) (by decide) (by decide)) fun tB ⟨zB, hMB, sB, hresB⟩ => ?_
  have s3B : Same clob (here u).G zB.G := s3A.trans (sB.mono (by decide))
  have MB : zB.M = u.mem := hMB.trans MA
  rcases hresB with oRefB | ⟨mC, oB, hsC, _, wB⟩
  · exact Go.refl (refused_of_on2 oRefB MB s3B)
  have g16B : zB.G 16#5 = zA.G 16#5 := sB 16#5 (by decide)
  rw [← g16B] at wA
  generalize hA : zB.G 16#5 = A at wA
  generalize hB : zB.G 17#5 = B at wB
  -- Derive `WinPtr` and `WritesTo` for `[r10 + 4092]` on stack from `cmpSlotGuardWords`
  let vaRes : UInt64 := st.vm.getReg 10 + 4092
  have hbandV : vaRes.toNat / 2 ^ 32 = 2 := hband
  have hltRes := vaRes.toNat_lt
  obtain ⟨hadj, hlim_stk⟩ := stack_entry R rfl c.vm hgaps
  let A_stk := Memory.read_bytes 8 ((here u).G 29#5 + BitVec.ofNat 64 112) u.mem
  let D_res : BitVec 64 := A_stk + vaRes.toBitVec
  have hfitRes' : vaRes.toNat % 2 ^ 32 + 4 ≤ (Memory.read_bytes 8 ((here u).G 29#5 + BitVec.ofNat 64 120) u.mem).toNat := by
    rwa [s3 29#5 (by decide), hM3] at hfitRes
  have wRes : WinPtr L st.vm.mem vaRes.toNat 4 true D_res := by
    have hbv : vaRes.toBitVec = BitVec.ofNat 64 vaRes.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltRes]; rfl
    show WinPtr L st.vm.mem vaRes.toNat 4 true (A_stk + vaRes.toBitVec)
    rw [hbv]
    exact entry_win (ver := ver) (cfg := c.vm) (a := arenaFor default L) (m := st.vm.mem)
      (arenaFor_ptr default L) (by omega) (by decide)
      (by rw [hband]; exact hadj) (lim := Memory.read_bytes 8 ((here u).G 29#5 + BitVec.ofNat 64 120) u.mem)
      (by rw [hband]; exact hlim_stk) hfitRes'
  have hsv0 : st.vm.mem.stack.vaddr.toNat = 2 * 2 ^ 32 := by
    rw [show st.vm.mem.stack.vaddr = _ from R.mapped.flat_vaddr .stack (by decide)]; rfl
  have hstk_lim := stack_limit (ver := ver) (m := st.vm.mem) (R.mapped.flat_size .stack (by decide)) c.vm (arenaFor default L)
  have hlim_u : (Memory.read_bytes 8 ((here u).G 29#5 + BitVec.ofNat 64 120) u.mem).toNat ≤
      (mkRegionTableEntry ver c.vm (arenaFor default L) st.vm.mem true 2).effLen.toNat := hlim_stk
  have hin_stk : X64StoreFaultGuest.Within st.vm.mem.stack vaRes 4 := ⟨by omega, by omega⟩
  obtain ⟨d0, off0, W0, hwr0, -, -, hp0, -⟩ := write_slice (len := 4) R.mapped hirg wRes (by decide) rfl
  have hd0_stk : d0 = .stack ∧ off0 = vaRes.toNat - st.vm.mem.stack.vaddr.toNat := by
    have hoff := MemSyscalls.offset_hit (len := 4) hin_stk.1 hin_stk.2
    unfold locateWrite at W0
    rw [MemSyscalls.slice_flat hirg, hoff] at W0
    injection W0 with heq
    exact ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
  have hstk_wr : st.vm.mem.stack.writable = true := by rw [hd0_stk.1] at hwr0; exact hwr0
  have hD_res_eq : D_res = L.flatPtr .stack + BitVec.ofNat 64 (vaRes.toNat - st.vm.mem.stack.vaddr.toNat) := by
    rw [hd0_stk.1, hd0_stk.2] at hp0; exact hp0
  have hWritesRes : WritesTo L st.vm.mem vaRes .b4 D_res :=
    .flat .stack (by decide) hstk_wr hin_stk hD_res_eq
      (fun cfg x hg => (GuestStore.store_flat (rid := .stack) (w := .b4) (GuestMapped.regions R.mapped) hg (by decide) x hin_stk).trans
        (ite_eq_left hstk_wr))
  -- 4d. Execute `clearRes` (`[r10 + 4092] := 0`)
  obtain ⟨hsClr, hsCmpBody⟩ := hsC.append
  let lClr : List Arm64Cold.I :=
    [ldr 15#5 29#5 .b8 14#12, addI 14#5 11#5 4092#12, addR 15#5 15#5 14#5, strZ 15#5 0#12]
  refine Go.trans (oB.code lClr hsClr ⟨trivial, trivial, trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hzC1 : exec lClr zB = zC1 at o1
  have sC1 : Same clob (here u).G zC1.G := by
    rw [← hzC1]; exact ((s3B.up (rd := 15#5) (by decide) _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have g16_C1 : zC1.G 16#5 = A := by
    rw [← hzC1]; exact hA
  have g17_C1 : zC1.G 17#5 = B := by
    rw [← hzC1]; exact hB
  have h11_res : zB.G 11#5 + zeroExtend 64 4092#12 = vaRes.toBitVec := by
    rw [s3B 11#5 (by decide), show (here u).G 11#5 = (st.vm.getReg 10).toBitVec from hr10]
    change (st.vm.getReg 10).toBitVec + zeroExtend 64 4092#12 = (st.vm.getReg 10 + 4092).toBitVec
    rw [UInt64.toBitVec_add]; rfl
  have hM_C1 : zC1.M = Memory.write_bytes 4 D_res 0#32 u.mem := by
    rw [← hzC1]
    show Memory.write_bytes 4 (setWidth 64 (Memory.read_bytes 8 (zB.G 29#5 + zeroExtend 64 14#12 <<< 3) zB.M) +
      (zB.G 11#5 + zeroExtend 64 4092#12) + zeroExtend 64 0#12 <<< 2) 0#32 zB.M = _
    rw [BitVec.setWidth_eq, no_offset, s3B 29#5 (by decide), MB, h11_res,
        show (zeroExtend 64 14#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 112 by decide]
  have ht1_mem : t1.mem = (write_mem_bytes MemWidth.b4.bytes.toNat D_res
      (BitVec.setWidth (MemWidth.b4.bytes.toNat * 8) (0 : UInt64).toBitVec) u).mem := by
    rw [o1.mem_eq, hM_C1, Memory.write_mem_bytes_eq_mem_write_bytes]; rfl
  obtain ⟨mem1, hclear, hStored1⟩ := mapped_store R.mapped R.wf hWritesRes 0 hirg ht1_mem
  have hin_stk1 : X64StoreFaultGuest.Within mem1.stack vaRes 4 := by
    obtain ⟨⟨hv_stk, hsz_stk, _⟩, _⟩ := hStored1.layout
    exact ⟨by rw [← hv_stk]; exact hin_stk.1, by rw [← hv_stk, ← hsz_stk]; exact hin_stk.2⟩
  have hstk1 : ∀ a : BitVec 64, env.stack.base.toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → t1.mem a = u.mem a := fun a h1 h2 =>
    hStored1.mem a fun sp hsp => by
      have hd := (R.mapped.owned_sep sp hsp).2; unfold HostSpan.disjoint at hd; omega
  have hctx1 : ∀ d : Nat, d < 0x918 → t1.mem (env.ctx + BitVec.ofNat 64 d) = u.mem (env.ctx + BitVec.ofNat 64 d) := fun d hd =>
    hStored1.mem _ fun sp hsp => by
      have hdj := (R.mapped.owned_sep sp hsp).1; unfold HostSpan.disjoint HostEnv.ctxSpan at hdj; dsimp only at hdj
      rw [R.wf.ctx_add (by omega)]; omega
  have hroom := R.room
  have htab1 : RegionTables ver L mem1 fb.toNat t1 :=
    (R.tables.congr (fun x h1 h2 => hstk1 x (by omega) (by omega))).relayout rfl rfl
      (fun rid => by
        obtain ⟨⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3⟩, _⟩ := hStored1.layout
        cases rid <;> simp [getRegion, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3])
  have hready1 : HostReady env t1 :=
    R.hostReady.congr R.wf (fun x hx => hStored1.mem x fun sp hsp => R.mapped.ready_apart hx hsp)
  have R1 : Ready ver env L mem1 fb.toNat (here t1) t1 :=
    ⟨hStored1.mapped, htab1, hready1, R.wf,
     by show r (.GPR 0#5) t1 = env.ctx; rw [o1.onImg.gpr, sC1 0#5 (by decide)]; exact R.ctx,
     by show r (.GPR 29#5) t1 = BitVec.ofNat 64 fb.toNat; rw [o1.onImg.gpr, sC1 29#5 (by decide)]; exact R.fp,
     by show Aligned (r (.GPR 31#5) t1) 4; rw [o1.onImg.gpr, sC1 31#5 (by decide)]; exact R.align,
     by show env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) t1).toNat ∧ (r (.GPR 31#5) t1).toNat ≤ fb.toNat ∧
          fb.toNat + 160 ≤ env.stack.base.toNat + env.stack.len
        rw [o1.onImg.gpr, sC1 31#5 (by decide)]; exact R.room⟩
  have wA1 : WinPtr L mem1 (st.vm.getReg 1).toNat len false A := wA.layout hStored1.layout
  have wB1 : WinPtr L mem1 (st.vm.getReg 2).toNat len false B := wB.layout hStored1.layout
  have wRes1 : WinPtr L mem1 vaRes.toNat 4 true D_res := wRes.layout hStored1.layout
  have fD_res : D_res.toNat + 4 ≤ 2 ^ 64 := win_fits wRes R.mapped
  -- Shared mismatch-tail runner (`cmpMismatchTailWords`)
  have runMismatch : ∀ {mT : Nat} {zT : Sy} {tT : ArmState},
      On2 base img jStub body mT zT tT → SubAt body mT cmpMismatchTailWords →
      zT.M = t1.mem → Same [1#5, 13#5, 14#5, 15#5, 16#5, 17#5] (here u).G zT.G →
      zT.G 16#5 = A → zT.G 17#5 = B →
      Go tT (fun t => MemCallExecOut ver irCfg env L c st fb jStub k base img u t) := by
    intro mT zT tT oT hsT hMT sT g16T g17T
    unfold cmpMismatchTailWords at hsT
    obtain ⟨hsHS, hsEpi⟩ := hsT.append
    obtain ⟨hsHead, hsScan⟩ := hsHS.append
    refine Go.trans (oT.code [movR 13#5 17#5, movR 14#5 4#5] hsHead ⟨trivial, trivial, trivial⟩) fun tM1 oM1 => ?_
    generalize hzM1 : exec [movR 13#5 17#5, movR 14#5 4#5] zT = zM1 at oM1
    have sM1 : Same [1#5, 13#5, 14#5, 15#5, 16#5, 17#5] (here u).G zM1.G := by
      rw [← hzM1]; exact (sT.up (rd := 13#5) (by decide) _).up (rd := 14#5) (by decide) _
    have MM1 : zM1.M = t1.mem := by rw [← hzM1]; exact hMT
    have g16M1 : zM1.G 16#5 = A := by rw [← hzM1]; exact g16T
    have g13M1 : zM1.G 13#5 = B := by rw [← hzM1]; exact g17T
    have g14M1 : zM1.G 14#5 = BitVec.ofNat 64 len := by
      rw [← hzM1]; show zT.G 4#5 = _
      rw [sT 4#5 (by decide), show (here u).G 4#5 = (st.vm.getReg 3).toBitVec from hr3]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    refine Go.trans (cmpScan_exec oM1 hsScan g16M1 g13M1 g14M1 hlt4096) fun tM2 ⟨zM2, oM2, hMM2, sM2, hDiff⟩ => ?_
    have sTot : Same [1#5, 13#5, 14#5, 15#5, 16#5, 17#5] (here u).G zM2.G :=
      sM1.trans (sM2.mono (by decide))
    have MM2 : zM2.M = t1.mem := hMM2.trans MM1
    rw [MM1] at hDiff
    let lTail : List Arm64Cold.I :=
      [ldr 17#5 29#5 .b8 14#12, addI 5#5 11#5 4092#12, addR 17#5 17#5 5#5,
       str32I 15#5 17#5 0#12, sxtwR 1#5 15#5, subI 12#5 12#5 18#12]
    have hsEpi' : SubAt body (mT + 2 + 20) (lTail.map Arm64Cold.I.op ++ [encodeRet 30#5]) :=
      hsEpi.cast (by simp [cmpScanWords] <;> omega)
    obtain ⟨hsTail, hsRet⟩ := hsEpi'.append
    rw [List.length_map] at hsRet
    obtain ⟨hRet, -⟩ := hsRet.cons
    refine Go.trans (oM2.code lTail hsTail ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun tM3 oM3 => ?_
    refine Go.mono (oM3.ret hRet) fun v ⟨hpc, herr_v, hld_v, hg_v, hm_v⟩ => ?_
    -- Compute `A_stk` from `t1.mem` (same as `u.mem` on `[fb, fb + 160)`)
    have hAstk1 : Memory.read_bytes 8 (zM2.G 29#5 + zeroExtend 64 14#12 <<< 3) zM2.M = A_stk := by
      have h112 : (zeroExtend 64 14#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 112 := by decide
      rw [sTot 29#5 (by decide), MM2, h112]
      refine Arm64MemRoutine.read_same (by decide) fun i hi => ?_
      have hsc := R.wf.stack_canon; unfold HostSpan.canonicalLa48 la48UserLimit at hsc
      have hfb_lt : ((here u).G 29#5).toNat = fb.toNat := by
        rw [R.fp, BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha : ((here u).G 29#5 + BitVec.ofNat 64 (112 + i)).toNat = fb.toNat + (112 + i) := by
        rw [← hfb_lt]; exact add_toNat (by omega)
      exact hstk1 _ (by omega) (by omega)
    have hva_M2 : zM2.G 11#5 + zeroExtend 64 4092#12 = vaRes.toBitVec := by
      rw [sTot 11#5 (by decide), show (here u).G 11#5 = (st.vm.getReg 10).toBitVec from hr10]
      change (st.vm.getReg 10).toBitVec + zeroExtend 64 4092#12 = (st.vm.getReg 10 + 4092).toBitVec
      rw [UInt64.toBitVec_add]; rfl
    have h18 : zeroExtend 64 18#12 = 18#64 := by decide
    have hM_v : v.mem = Memory.write_bytes 4 (D_res + BitVec.ofNat 64 0) (setWidth 32 (zM2.G 15#5)) t1.mem := by
      rw [hm_v]
      show Memory.write_bytes 4 (setWidth 64 (Memory.read_bytes 8 (zM2.G 29#5 + zeroExtend 64 14#12 <<< 3) zM2.M) +
        (zM2.G 11#5 + zeroExtend 64 4092#12) + zeroExtend 64 0#12 <<< 2) (setWidth 32 (zM2.G 15#5)) zM2.M = _
      rw [BitVec.setWidth_eq, hAstk1, hva_M2, MM2, no_offset]; simp [D_res]
    have hd2 : Done t1.mem v.mem D_res (fun i => (setWidth 32 (zM2.G 15#5)).extractLsByte i) 0 4 := by
      rw [hM_v]
      exact (Done.none t1.mem D_res _ 0).above (Nat.le_refl _) fD_res (by decide) (fun i _ => by rw [Nat.zero_add])
    refine cmp_finish hk hleave hcu18 hgaps hirg rfl hpos hshort hband halign hin_stk1 hclear hStored1.layout R1 hstk1 hctx1
      wA1 wB1 wRes1 hDiff hd2
      (hpc.trans (sTot 30#5 (by decide)))
      herr_v hld_v
      (by rw [hg_v]; rfl)
      (by rw [hg_v]; exact hva_M2)
      (by rw [hg_v]; show zM2.G 12#5 - zeroExtend 64 18#12 = _; rw [sTot 12#5 (by decide), h18]; rfl)
      (fun rn hrn => by
        rw [hg_v]
        simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
        show up (up (up (up (up zM2.G 17#5 _) 5#5 _) 17#5 _) 1#5 _) 12#5 _ rn = _
        rw [up_ne _ _ hrn.2.2.1, up_ne _ _ hrn.1, up_ne _ _ hrn.2.2.2.2.2.2.2, up_ne _ _ hrn.2.1, up_ne _ _ hrn.2.2.2.2.2.2.2,
            sTot rn (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨hrn.1, hrn.2.2.2⟩)]
        rfl)
  -- 4e. Dispatch `n ≠ 0` (fast 16B equality + mismatch tail) vs `n = 0` (mismatch tail directly)
  by_cases hn0 : (n != 0) = true
  · rw [ite_eq_left hn0] at hsCmpBody
    have hne0 : n ≠ 0 := bne_iff_ne.mp hn0
    have hlen_n : len = n := hn_eq hne0
    have hcmp_b := ownLen_bounds (hown hne0)
    rw [hk] at hcmp_b
    obtain ⟨hsFast, hsTail⟩ := hsCmpBody.append
    refine Go.trans (cmpFastEqChunks_exec (n / 16) 0 (mC + 4) (by omega) o1 hsFast rfl
      g16_C1 g17_C1 o1.mem_eq.symm (fun i hi => by omega)) fun t2 h2 => ?_
    rcases h2 with ⟨zF, oF, hMF, sF⟩ | ⟨hpc, herr_v, hld_v, hm_v, hr1_v, hr5_v, hr12_v, hg_v, hall⟩
    · exact runMismatch oF hsTail hMF ((sC1.mono (by decide)).trans (sF.mono (by decide)))
        ((sF 16#5 (by decide)).trans g16_C1) ((sF 17#5 (by decide)).trans g17_C1)
    · -- Fast-equal hit (`r = 0`): `t1.mem` already holds `0#32` at `D_res`!
      have hzero1 : ∀ i, i < 4 → t1.mem (D_res + BitVec.ofNat 64 i) = 0#8 := fun i hi => by
        rw [o1.mem_eq, hM_C1]
        have ha : (D_res + BitVec.ofNat 64 i).toNat = D_res.toNat + i := add_toNat (by omega)
        rw [write_in fD_res (by omega) (by omega), ha, Nat.add_sub_cancel_left]
        have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> decide
      have hd0 : Done t1.mem t2.mem D_res (fun i => (0#32 : BitVec 32).extractLsByte i) 0 4 := fun x => by
        rw [hm_v]
        by_cases hx : D_res.toNat + 0 ≤ x.toNat ∧ x.toNat < D_res.toNat + 4
        · rw [ite_eq_left hx]
          have h1 : t1.mem x = 0#8 := by
            have hxe : x = D_res + BitVec.ofNat 64 (x.toNat - D_res.toNat) := by
              apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
            rw [hxe]; exact hzero1 (x.toNat - D_res.toNat) (by omega)
          rw [h1]
          have h4 : x.toNat - D_res.toNat = 0 ∨ x.toNat - D_res.toNat = 1 ∨ x.toNat - D_res.toNat = 2 ∨ x.toNat - D_res.toNat = 3 := by omega
          rcases h4 with h | h | h | h <;> rw [h] <;> decide
        · rw [ite_eq_right hx]
      have hDiff0 : Diff (fun i => t1.mem (A + BitVec.ofNat 64 i)) (fun i => t1.mem (B + BitVec.ofNat 64 i)) len 0#32 :=
        .inl ⟨fun i hi => hall i (by omega), rfl⟩
      have hva_C1 : zC1.G 11#5 + zeroExtend 64 4092#12 = vaRes.toBitVec := by
        rw [sC1 11#5 (by decide), show (here u).G 11#5 = (st.vm.getReg 10).toBitVec from hr10]
        change (st.vm.getReg 10).toBitVec + zeroExtend 64 4092#12 = (st.vm.getReg 10 + 4092).toBitVec
        rw [UInt64.toBitVec_add]; rfl
      exact Go.refl (cmp_finish hk hleave hcu18 hgaps hirg rfl hpos hshort hband halign hin_stk1 hclear hStored1.layout R1 hstk1 hctx1
        wA1 wB1 wRes1 hDiff0 hd0
        (hpc.trans (sC1 30#5 (by decide))) herr_v hld_v
        (hr1_v.trans (by decide)) (hr5_v.trans hva_C1)
        (hr12_v.trans (by rw [sC1 12#5 (by decide)]; rfl))
        (fun rn hrn => (hg_v rn (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn ⊢
          exact ⟨hrn.1, hrn.2.1, hrn.2.2.1, hrn.2.2.2.1, hrn.2.2.2.2.1, hrn.2.2.2.2.2.1⟩)).trans
          (sC1 rn (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn
            simp only [clob, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
            exact hrn.2.2.2))))
  · rw [ite_eq_right hn0] at hsCmpBody
    exact runMismatch o1 hsCmpBody o1.mem_eq.symm (sC1.mono (by decide)) g16_C1 g17_C1

/-- **Top-level execution theorem for `memCallBodyWords k`.** -/
theorem memCallBody_exec {ver : Version} {irCfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
    {c : SyscallCfg} {st : PackedIrState} {fb base : BitVec 64} {img : ByteArray}
    {jStub : Nat} {k : X64MemCall.Key} {u : ArmState}
    (herr  : r .ERR u = .None)
    (hat   : AtWord base img jStub u)
    (hcode : HasWords base jStub u (memCallBodyWords k))
    (R     : Ready ver env L st.vm.mem fb.toNat (Arm64Cold.here u) u)
    (hgaps : c.vm.enableStackFrameGaps = false)
    (hirg  : irCfg.enableStackFrameGaps = false)
    (hr1   : r (.GPR 2#5) u = (st.vm.getReg 1).toBitVec)
    (hr2   : r (.GPR 3#5) u = (st.vm.getReg 2).toBitVec)
    (hr3   : r (.GPR 4#5) u = (st.vm.getReg 3).toBitVec)
    (hr10  : r (.GPR 11#5) u = (st.vm.getReg 10).toBitVec)
    (hrcu  : r (.GPR 12#5) u = (st.vm.cu - 1).toBitVec)
    (hcu0  : ¬ st.vm.cu ≤ 0) :
    ∃ steps t, StepN arm64HostMachine steps u t ∧
      MemCallExecOut ver irCfg env L c st fb jStub k base img u t := by
  let _ := hcu0
  let body := memCallBodyWords k
  have hblt : body.length < 400 := memCallBodyWords_length_lt k
  have hbl : (memCallBodyWords k).length = body.length := rfl
  have o0 : On2 base img jStub body 0 (here u) u := On2.start herr hat hcode
  have hs0 : SubAt body 0 body := SubAt.self body
  let n : Nat := k.len.toNat
  by_cases hbad : (n != 0 && !X64MemCall.ownLen k.kind k.len.toUInt64) = true
  · -- Out-of-policy constant key: single unconditional branch `bOut []` to `lOut`.
    have hbody_eq : body = bOut [] := by
      dsimp only [body, n]; unfold memCallBodyWords; dsimp only; rw [ite_eq_left hbad]
    have hs_b : SubAt body 0 (bOut []) := by rw [← hbody_eq]; exact hs0
    obtain ⟨hb0, -⟩ := hs_b.cons
    refine Go.mono (o0.b_fwd hb0 (by decide)) fun w ow => ?_
    exact refused_of_on2 (ow.cast (by rw [show memCallBodyWords k = bOut [] from hbody_eq]; rfl) rfl) rfl (Same.refl _ _)
  -- Normal body: prefix (leave + CU + length) followed by kind-specific body
  have hown : n ≠ 0 → X64MemCall.ownLen k.kind k.len.toUInt64 = true := by
    intro hne
    cases ho : X64MemCall.ownLen k.kind k.len.toUInt64
    · exfalso; apply hbad; simp [bne_iff_ne, hne, ho]
    · rfl
  let inner : List (BitVec 32) :=
    match k.kind with
    | .copy | .move =>
      let commitCopy : List (BitVec 32) :=
        let epilogue := [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
        encodeMovReg64 13#5 17#5 ::
        (if n != 0 && n ≤ 256 then copyUnrollWords n ++ epilogue else copyLoopWords epilogue)
      apartWords (findSideWords 2#5 16#5 k.dst true (findSideWords 3#5 17#5 k.src false commitCopy))
    | .set =>
      let epilogue := [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
      let commitSet : List (BitVec 32) :=
        if n != 0 && n ≤ 256 then setUnrollWords n ++ epilogue else setLoopWords epilogue
      findSideWords 2#5 16#5 k.dst true commitSet
    | .cmp =>
      let clearRes : List (BitVec 32) :=
        [encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
         encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12]
      let commitCmp : List (BitVec 32) :=
        clearRes ++
        (if n != 0 then cmpFastEqChunks (n / 16) 0 ++ cmpMismatchTailWords else cmpMismatchTailWords)
      cmpSlotGuardWords (findSideWords 2#5 16#5 k.dst false (findSideWords 3#5 17#5 k.src false commitCmp))
  let lenChecked : List (BitVec 32) :=
    if n != 0 then Arm64Emit.encodeCmpImm64 4#5 (BitVec.ofNat 12 n) :: brOut Cond.ne inner
    else [encodeSubImm64 14#5 4#5 1#12, Arm64Emit.encodeCmpImm64 14#5 2749#12] ++ brOut Cond.cs inner
  have hbody_eq : body =
      [encodeLoadWidth .b8 14#5 0#5 24#12, encodeAddsImm64 31#5 14#5 2#12] ++
      brOut Cond.ne (Arm64Emit.encodeCmpImm64 12#5 (BitVec.ofNat 12 k.kind.units) :: brOut Cond.cc lenChecked) := by
    dsimp only [body, n, lenChecked, inner]
    unfold memCallBodyWords; dsimp only; rw [ite_eq_right hbad]
    rfl
  have hs_top : SubAt body 0
      ([encodeLoadWidth .b8 14#5 0#5 24#12, encodeAddsImm64 31#5 14#5 2#12] ++
       brOut Cond.ne (Arm64Emit.encodeCmpImm64 12#5 (BitVec.ofNat 12 k.kind.units) :: brOut Cond.cc lenChecked)) := by
    rw [← hbody_eq]; exact hs0
  have hlen_body : body.length = 5 + lenChecked.length := by
    rw [hbody_eq]; simp [brOut]; omega
  -- 1. Leave check (`[ctx + 0xC0] == memLeaveWord`)
  obtain ⟨hsLv, hsR1⟩ := hs_top.append
  obtain ⟨hbrLv, hsR1'⟩ := hsR1.cons
  refine Go.trans (o0.code [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] hsLv ⟨trivial, trivial, trivial⟩) fun t1 o1 => ?_
  generalize hz1 : exec [ldr 14#5 0#5 .b8 24#12, cmn2 14#5] (here u) = z1 at o1
  have s1 : Same clob (here u).G z1.G := by rw [← hz1]; exact (Same.refl _ _).up (rd := 14#5) (by decide) _
  have M1 : z1.M = u.mem := by rw [← hz1]; rfl
  have f1 : z1.F Cond.ne = some (!decide (Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord)) := by
    rw [← hz1]
    show some (!decide (setWidth 64 (Memory.read_bytes 8 ((here u).G 0#5 + BitVec.ofNat 64 0xC0) u.mem) = 0xFFFFFFFFFFFFFFFE#64)) = _
    rw [BitVec.setWidth_eq, R.ctx]
  refine Go.trans (o1.bc_fwd hbrLv f1 (by simp [brOut] at hlen_body ⊢ <;> omega)) fun t2 o2 => ?_
  by_cases hleave : Memory.read_bytes 8 (env.ctx + BitVec.ofNat 64 0xC0) u.mem = memLeaveWord
  case neg =>
    rw [decide_eq_false hleave] at o2
    simp only [Bool.not_false, ↓reduceIte] at o2
    exact Go.refl (refused_of_on2 (o2.cast (by simp [brOut] at hlen_body ⊢ <;> omega) rfl) M1 s1)
  rw [decide_eq_true hleave] at o2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at o2
  -- 2. Compute budget check (`x12 ≥ k.kind.units`)
  obtain ⟨hcmpCu, hsR2⟩ := hsR1'.cons
  obtain ⟨hbrCu, hsLen⟩ := hsR2.cons
  have hunits_lt : k.kind.units < 4096 := by cases k.kind <;> decide
  refine Go.trans (o2.one (cmpI 12#5 (BitVec.ofNat 12 k.kind.units)) hcmpCu trivial) fun t3 o3 => ?_
  generalize hz2 : (cmpI 12#5 (BitVec.ofNat 12 k.kind.units)).f z1 = z2 at o3
  have s2 : Same clob (here u).G z2.G := by rw [← hz2]; exact s1
  have M2 : z2.M = u.mem := by rw [← hz2]; exact M1
  have f2 : z2.F Cond.cc = some (decide ((st.vm.cu - 1).toUInt64.toNat < k.kind.units)) := by
    rw [← hz2]
    refine (cc_of _ _).trans ?_
    rw [s1 12#5 (by decide), show (here u).G 12#5 = (st.vm.cu - 1).toBitVec from hrcu,
        imm_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hunits_lt]
    rfl
  refine Go.trans (o3.bc_fwd hbrCu f2 (by omega)) fun t4 o4 => ?_
  by_cases hcu_lt : (st.vm.cu - 1).toUInt64.toNat < k.kind.units
  · rw [decide_eq_true hcu_lt] at o4
    simp only [↓reduceIte] at o4
    exact Go.refl (refused_of_on2 (o4.cast (by simp <;> omega) rfl) M2 s2)
  rw [decide_eq_false hcu_lt] at o4
  simp only [Bool.false_eq_true, ↓reduceIte] at o4
  have hcu_ok : k.kind.units ≤ (st.vm.cu - 1).toUInt64.toNat := Nat.not_lt.mp hcu_lt
  -- 3. Length check (`lenChecked`)
  let len : Nat := (st.vm.getReg 3).toNat
  have hlen_step : Go t4 (fun v =>
      MemCallExecOut ver irCfg env L c st fb jStub k base img u v ∨
      ∃ mIn z3, On2 base img jStub body mIn z3 v ∧ SubAt body mIn inner ∧
        mIn + inner.length = body.length ∧ z3.M = u.mem ∧ Same clob (here u).G z3.G ∧
        0 < len ∧ len < 2750 ∧ (n ≠ 0 → len = n)) := by
    by_cases hn0 : (n != 0) = true
    · have hne0 : n ≠ 0 := bne_iff_ne.mp hn0
      have hn_bounds : 0 < n ∧ n < 2750 := by
        have hb := ownLen_bounds (hown hne0)
        cases hk' : k.kind <;> rw [hk'] at hb <;> omega
      have hlc_eq : lenChecked = Arm64Emit.encodeCmpImm64 4#5 (BitVec.ofNat 12 n) :: brOut Cond.ne inner := by
        dsimp only [lenChecked]; rw [ite_eq_left hn0]
      rw [hlc_eq] at hsLen hlen_body
      obtain ⟨hcmpL, hsRL⟩ := hsLen.cons
      obtain ⟨hbrL, hsIn⟩ := hsRL.cons
      refine Go.trans (o4.one (cmpI 4#5 (BitVec.ofNat 12 n)) hcmpL trivial) fun t5 o5 => ?_
      have fL : ((cmpI 4#5 (BitVec.ofNat 12 n)).f z2).F Cond.ne =
          some ((st.vm.getReg 3).toBitVec != zeroExtend 64 (BitVec.ofNat 12 n)) := by
        show some (z2.G 4#5 != _) = _
        rw [s2 4#5 (by decide), show (here u).G 4#5 = (st.vm.getReg 3).toBitVec from hr3]
      refine Go.trans (o5.bc_fwd hbrL fL (by simp [brOut] at hlen_body <;> omega)) fun t6 o6 => ?_
      by_cases heqL : (st.vm.getReg 3).toBitVec = zeroExtend 64 (BitVec.ofNat 12 n)
      case neg =>
        rw [bne_iff_ne.mpr heqL] at o6
        simp only [↓reduceIte] at o6
        exact Go.refl (.inl (refused_of_on2 (o6.cast (by simp [brOut] at hlen_body ⊢ <;> omega) rfl) M2 s2))
      rw [bne_eq_false_iff_eq.mpr heqL] at o6
      simp only [Bool.false_eq_true, ↓reduceIte] at o6
      have hlen_n : len = n := by
        have := congrArg BitVec.toNat heqL
        rw [imm_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      exact Go.refl (.inr ⟨_, _, o6, hsIn, by simp [brOut] at hlen_body ⊢ <;> omega, M2, s2, by omega, by omega, fun _ => hlen_n⟩)
    · have heq0 : n = 0 := by
        cases h : (n == 0)
        · exfalso; apply hn0; simp [bne, h]
        · exact beq_iff_eq.mp h
      have hlc_eq : lenChecked = [encodeSubImm64 14#5 4#5 1#12, Arm64Emit.encodeCmpImm64 14#5 2749#12] ++ brOut Cond.cs inner := by
        dsimp only [lenChecked]; rw [ite_eq_right hn0]
      rw [hlc_eq] at hsLen hlen_body
      obtain ⟨hsL1, hsRL⟩ := hsLen.append
      obtain ⟨hbrL, hsIn⟩ := hsRL.cons
      refine Go.trans (o4.code [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] hsL1 ⟨trivial, trivial, trivial⟩) fun t5 o5 => ?_
      generalize hz3 : exec [subI 14#5 4#5 1#12, cmpI 14#5 2749#12] z2 = z3 at o5
      have s3 : Same clob (here u).G z3.G := by rw [← hz3]; exact s2.up (rd := 14#5) (by decide) _
      have M3 : z3.M = u.mem := by rw [← hz3]; exact M2
      have fL : z3.F Cond.cs = some (decide (2749 ≤ ((st.vm.getReg 3).toBitVec - 1#64).toNat)) := by
        have : z3.F Cond.cs = some (decide ((zeroExtend 64 2749#12).toNat ≤ (z2.G 4#5 - zeroExtend 64 1#12).toNat)) := by
          rw [← hz3]; exact cs_of _ _
        rw [this, s2 4#5 (by decide), show (here u).G 4#5 = (st.vm.getReg 3).toBitVec from hr3, imm_toNat]; rfl
      refine Go.trans (o5.bc_fwd hbrL fL (by simp [brOut] at hlen_body <;> omega)) fun t6 o6 => ?_
      by_cases hbig : 2749 ≤ ((st.vm.getReg 3).toBitVec - 1#64).toNat
      · rw [decide_eq_true hbig] at o6
        simp only [↓reduceIte] at o6
        exact Go.refl (.inl (refused_of_on2 (o6.cast (by simp [brOut] at hlen_body ⊢ <;> omega) rfl) M3 s3))
      rw [decide_eq_false hbig] at o6
      simp only [Bool.false_eq_true, ↓reduceIte] at o6
      have hlen_ok : 0 < len ∧ len < 2750 := by
        have hlt3 := (st.vm.getReg 3).toNat_lt
        have e : ((st.vm.getReg 3).toBitVec - 1#64).toNat = (2 ^ 64 - 1 + len) % 2 ^ 64 := BitVec.toNat_sub _ _
        omega
      exact Go.refl (.inr ⟨_, _, o6, hsIn, by simp [brOut] at hlen_body ⊢ <;> omega, M3, s3,
        hlen_ok.1, hlen_ok.2, fun h => absurd heq0 h⟩)
  refine Go.trans hlen_step fun tIn hIn => ?_
  rcases hIn with hRef | ⟨mIn, z3, oIn, hsIn, hEndIn, hM3, s3, hpos, hshort, hn_eq⟩
  · exact Go.refl hRef
  -- 4. Dispatch on `k.kind`
  cases hk : k.kind with
  | copy | move =>
    have hk_or : k.kind = .copy ∨ k.kind = .move := by rw [hk]; first | exact .inl rfl | exact .inr rfl
    have hcu14 : 14 ≤ (st.vm.cu - 1).toUInt64.toNat := by
      have : k.kind.units = 14 := by rw [hk]; rfl
      omega
    have hIn_eq : inner = apartWords (findSideWords 2#5 16#5 k.dst true (findSideWords 3#5 17#5 k.src false
        (encodeMovReg64 13#5 17#5 ::
          (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
             copyUnrollWords k.len.toNat ++ [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5]
           else
             copyLoopWords [encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 14#12, encodeRet 30#5])))) := by
      dsimp only [inner, n]; rw [hk]
    rw [hIn_eq] at hsIn hEndIn
    exact memCall_copy_exec hk_or hblt hleave hcu14 hown R hgaps hr1 hr2 hr3 oIn hM3 s3 hpos hshort hn_eq hsIn hEndIn
  | set =>
    have hcu15 : 15 ≤ (st.vm.cu - 1).toUInt64.toNat := by
      have : k.kind.units = 15 := by rw [hk]; rfl
      omega
    have hIn_eq : inner = findSideWords 2#5 16#5 k.dst true
        (if k.len.toNat != 0 && k.len.toNat ≤ 256 then
           setUnrollWords k.len.toNat ++
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]
         else
           setLoopWords
             [encodeUbfx64 3#5 3#5 0 8, encodeMovReg64 1#5 2#5, encodeSubImm64 12#5 12#5 15#12, encodeRet 30#5]) := by
      dsimp only [inner, n]; rw [hk]
    rw [hIn_eq] at hsIn hEndIn
    exact memCall_set_exec hk hblt hleave hcu15 hown R hgaps hr1 hr2 hr3 oIn hM3 s3 hpos hshort hn_eq hsIn hEndIn
  | cmp =>
    have hcu18 : 18 ≤ (st.vm.cu - 1).toUInt64.toNat := by
      have : k.kind.units = 18 := by rw [hk]; rfl
      omega
    have hIn_eq : inner = cmpSlotGuardWords (findSideWords 2#5 16#5 k.dst false (findSideWords 3#5 17#5 k.src false
        ([encodeLoadWidth .b8 15#5 29#5 14#12, encodeAddImm64 14#5 11#5 4092#12,
          encodeAddReg64 15#5 15#5 14#5, encodeStr32 31#5 15#5 0#12] ++
         (if k.len.toNat != 0 then cmpFastEqChunks (k.len.toNat / 16) 0 ++ cmpMismatchTailWords
          else cmpMismatchTailWords)))) := by
      dsimp only [inner, n]; rw [hk]
    rw [hIn_eq] at hsIn hEndIn
    exact memCall_cmp_exec hk hblt hleave hcu18 hown R hgaps hirg hr1 hr2 hr3 hr10 oIn hM3 s3 hpos hshort hn_eq hsIn hEndIn

#trjitt_verify_axioms memCallBodyWords_length_lt
#trjitt_verify_axioms memCallBody_exec

end Trjitt.Backend.Arm64MemCallExec
