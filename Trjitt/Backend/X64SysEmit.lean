import Trjitt.Backend.X64CallEmit
import Trjitt.Backend.X64SyscallIn

/-!
# The syscall trampoline of the emitter, in the image

`emitX64SyscallTramp` patches three of its own branches after writing them. `trampoline_emits`
gives the finished bytes as an item list, `trampAt_of_items` reads the blocks and internal
branches of `TrampAt` off it.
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
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

/-! ## Patching a field already written -/

theorem pushBytes_data (b : ByteArray) (l : List UInt8) :
    (CodeBuf.pushBytes b l).data.toList = b.data.toList ++ l := by
  induction l generalizing b with
  | nil => simp [CodeBuf.pushBytes]
  | cons x l ih =>
    rw [CodeBuf.pushBytes, ih]
    simp [ByteArray.push]

theorem pushBytes_set (b : ByteArray) (xs ys : List UInt8) (z v : UInt8) :
    (CodeBuf.pushBytes b (xs ++ z :: ys)).set! (b.size + xs.length) v =
      CodeBuf.pushBytes b (xs ++ v :: ys) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [pushBytes_data]
  show ((CodeBuf.pushBytes b (xs ++ z :: ys)).data.set! (b.size + xs.length) v).toList = _
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, pushBytes_data]
  have hs : b.size = b.data.toList.length := Array.length_toList.symm
  rw [hs, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem pushBytes_patch32 (b : ByteArray) (xs ys : List UInt8) (d : Int32) :
    CodeBuf.patchI32LE (CodeBuf.pushBytes b (xs ++ [0, 0, 0, 0] ++ ys)) (b.size + xs.length) d =
      CodeBuf.pushBytes b (xs ++ CodeBuf.i32LEBytes d ++ ys) := by
  unfold CodeBuf.patchI32LE CodeBuf.patchU32LE CodeBuf.i32LEBytes CodeBuf.u32LEBytes
  have s0 := pushBytes_set b xs ([0, 0, 0] ++ ys) 0 d.toUInt32.toUInt8
  have s1 := pushBytes_set b (xs ++ [d.toUInt32.toUInt8]) ([0, 0] ++ ys) 0
    (d.toUInt32 >>> 8).toUInt8
  have s2 := pushBytes_set b (xs ++ [d.toUInt32.toUInt8, (d.toUInt32 >>> 8).toUInt8]) ([0] ++ ys) 0
    (d.toUInt32 >>> 16).toUInt8
  have s3 := pushBytes_set b (xs ++ [d.toUInt32.toUInt8, (d.toUInt32 >>> 8).toUInt8,
    (d.toUInt32 >>> 16).toUInt8]) ys 0 (d.toUInt32 >>> 24).toUInt8
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil] at s0 s1 s2 s3 ⊢
  rw [s0]
  rw [show b.size + xs.length + 1 = b.size + (xs.length + (0 + 1)) by omega, s1]
  rw [show b.size + xs.length + 2 = b.size + (xs.length + (0 + 1 + 1)) by omega, s2]
  rw [show b.size + xs.length + 3 = b.size + (xs.length + (0 + 1 + 1 + 1)) by omega, s3]

theorem rawItems_append (xs ys : List Item) : rawItems (xs ++ ys) = rawItems xs ++ rawItems ys := by
  simp [rawItems]

theorem relocs_ins_len (p : Nat) (xs ys : List Item) {bs bs' : List Byte}
    (h : bs'.length = bs.length) :
    relocs p (xs ++ .ins bs' :: ys) = relocs p (xs ++ .ins bs :: ys) := by
  rw [relocs_append, relocs_append]
  simp only [relocs, h]

/-- **Patching a `jcc rel32` written with a zero field.** `pos` is the byte after the opcode. -/
theorem Emits.patchJcc {b b' : CodeBuf} {xs ys : List Item} {cc : X64Cond} {pos : Nat} (d : Int32)
    (h : Emits b b' (xs ++ .ins (jccRel32 cc 0) :: ys)) (hpos : pos = b.bytes.size + itemsLen xs + 2) :
    Emits b (b'.withBytes fun bytes => CodeBuf.patchI32LE bytes pos d)
      (xs ++ .ins (jccRel32 cc d) :: ys) := by
  let op : List UInt8 := [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))]
  have e : ∀ d : Int32, (jccRel32 cc d).map byteToU8 = op ++ CodeBuf.i32LEBytes d := fun d => by
    rw [← le32i_map_byteToU8_eq]; rfl
  have er : ∀ d : Int32, rawItems (xs ++ .ins (jccRel32 cc d) :: ys) =
      (rawItems xs ++ op) ++ CodeBuf.i32LEBytes d ++ rawItems ys := fun d => by
    rw [rawItems_append]
    have : rawItems (Item.ins (jccRel32 cc d) :: ys) =
        (jccRel32 cc d).map byteToU8 ++ rawItems ys := by simp [rawItems, rawItem]
    rw [this, e]
    simp only [List.append_assoc]
  have z : CodeBuf.i32LEBytes 0 = [0, 0, 0, 0] := by decide
  refine ⟨?_, ?_⟩
  · show CodeBuf.patchI32LE b'.bytes pos d = _
    have hl : (rawItems xs ++ op).length = itemsLen xs + 2 := by
      rw [List.length_append, rawItems_length]; rfl
    rw [h.bytes, er, er, z, hpos, Nat.add_assoc, ← hl]
    exact pushBytes_patch32 _ _ _ _
  · exact h.fixups.trans (congrArg _ (relocs_ins_len _ xs ys (bs := jccRel32 cc 0)
      (bs' := jccRel32 cc d) rfl).symm)

/-! ## The emitter, block by block -/

instance em_movabs {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (i : UInt64) :
    Em b (emitMov64ri b1 r i) (xs ++ [.ins (Trjitt.Emit.X64Encoder.mov64ri r i)]) :=
  ⟨h.out.ins (emitMov64ri_bytes b1 r i) (by rcases b1 with ⟨_, _, _⟩; rfl)⟩

instance em_pinFrame {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (bias : Nat) :
    Em b (emitX64PinFrame b1 rcx bias) (xs ++ [.ins (pinFrameInsn bias)]) :=
  ⟨h.out.ins (emitX64PinFrame_bytes b1 bias) (by unfold emitX64PinFrame; split <;> rfl)⟩

def bEntry (b : CodeBuf) : CodeBuf :=
  (emitMov64rm (emitPush64 b rcx) rdx rsp (frameOffCtx + 16)).withBytes fun bs => bs |>.push 72 |>.push 131 |>.push 186 |>.push 8 |>.push 1 |>.push 0 |>.push 0 |>.push 255 |>.push 117 |>.push 20 |>.push 72 |>.push 131 |>.push 186 |>.push 16 |>.push 1 |>.push 0 |>.push 0 |>.push 0 |>.push 117 |>.push 10 |>.push 255 |>.push 146 |>.push 184 |>.push 0 |>.push 0 |>.push 0 |>.push 115 |>.push 2 |>.push 89 |>.push 195

def bSync (b : CodeBuf) : CodeBuf :=
  let b := emitMov32mr b rdx ctxOffSyscallId rax
  let b := emitMov32mi b rdx ctxOffExitCode 0
  let b := emitMov32mi b rdx ctxOffFaultKind 0
  let b := emitMov64mr b rdx 0 rbx
  let b := emitMov64mr b rdx 8 rdi
  let b := emitMov64mr b rdx 16 rsi
  let b := emitMov64mr b rdx 24 r8
  let b := emitMov64mr b rdx 32 r9
  let b := emitMov64mr b rdx 40 r10
  let b := emitMov64mr b rdx 48 r11
  let b := emitMov64mr b rdx 56 r12
  let b := emitMov64mr b rdx 64 r13
  let b := emitMov64mr b rdx 72 r14
  let b := emitMov64rm b rax rsp (frameOffGuestR10 + 16)
  let b := emitMov64mr b rdx 80 rax
  let b := emitMov64mr b rdx ctxOffCu r15
  let b := emitMov64rm b rax rdx ctxOffSyscallTramp
  emitTest64rr b rax rax

def bCallHint (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rr b rdi rdx
  let b := emitCallReg b rax
  let b := emitMov64rm b rdi rsp (frameOffCtx + 16)
  let b := emitMov32rm b rax rdi ctxOffFaultKind
  emitAlu32ri32 b .cmp rax (Int32.ofInt (-2147483648))

def bConsume (b : CodeBuf) : CodeBuf := emitMov32mi b rdi ctxOffFaultKind 0

def bResume (bias : Nat) (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rr b rdx rdi
  let b := emitMov64rm b rbx rdx 0
  let b := emitMov64rm b rdi rdx 8
  let b := emitMov64rm b rsi rdx 16
  let b := emitMov64rm b r8 rdx 24
  let b := emitMov64rm b r9 rdx 32
  let b := emitMov64rm b r10 rdx 40
  let b := emitMov64rm b r11 rdx 48
  let b := emitMov64rm b r12 rdx 56
  let b := emitMov64rm b r13 rdx 64
  let b := emitMov64rm b r14 rdx 72
  let b := emitMov64rm b r15 rdx ctxOffCu
  let b := emitMov64rm b rax rsp (frameOffGuestR10 + 16)
  let b := emitMov64ri b rbp 0xFFFFFFFE00000000
  let b := emitAlu64rr b .add rbp rax
  let b := emitMov64rm b rcx rdx ctxOffStackPtr
  let b := emitX64PinFrame b rcx bias
  let b := emitMov32rm b rax rdx ctxOffExitCode
  emitTest32rr b rax rax

def bReturn (b : CodeBuf) : CodeBuf := emitRet (emitAlu64ri32 b .add rsp 8)
def bRefresh (b : CodeBuf) : CodeBuf := emitTest32rr (emitMov32rm b rax rdi ctxOffExitCode) rax rax
def bRefill (t : UInt32) (b : CodeBuf) : CodeBuf :=
  emitCallFixup (emitMov64rm b rsi rsp (frameOffEntryRsp + 16)) t
def bNull (b : CodeBuf) : CodeBuf := emitMov32ri b rax ExitCode.syscallAbort.toUInt32
def bAbort (epi : UInt32) (b : CodeBuf) : CodeBuf :=
  emitJmpFixup (emitAlu64ri32 (emitPop64 b rcx) .add rsp 8) epi

/-- The trampoline as a composition of its blocks, with the three patches at the end. -/
theorem emitX64SyscallTramp_eq (b : CodeBuf) (t : FixedTargets) :
    emitX64SyscallTramp b t =
      (let b1 := bSync (bEntry b)
       let b2 := emitJccRel32 b1 .e 0
       let b3 := bCallHint b2
       let b4 := emitJccRel32 b3 .ne 0
       let b5 := bConsume b4
       let b6 := bResume t.frameBias b5
       let b7 := emitJccRel32 b6 .ne 0
       let b8 := bReturn b7
       let b9 := bRefresh b8
       let b10 := emitJccRel32 b9 .ne (Int32.ofInt ((b5.bytes.size : Int) - (b9.bytes.size + 6 : Nat)))
       let b11 := bRefill t.refreshWinTables b10
       let b12 := emitJmpRel32 b11 (Int32.ofInt ((b5.bytes.size : Int) - (b11.bytes.size + 5 : Nat)))
       let b13 := bNull b12
       let b14 := bAbort t.epilogueCommon b13
       ((b14.withBytes fun bytes => CodeBuf.patchI32LE bytes (b1.bytes.size + 2)
          (Int32.ofInt ((b12.bytes.size : Int) - ((b1.bytes.size + 2 + 4 : Nat) : Int)))).withBytes
        fun bytes => CodeBuf.patchI32LE bytes (b3.bytes.size + 2)
          (Int32.ofInt ((b8.bytes.size : Int) - ((b3.bytes.size + 2 + 4 : Nat) : Int)))).withBytes
        fun bytes => CodeBuf.patchI32LE bytes (b6.bytes.size + 2)
          (Int32.ofInt ((b13.bytes.size : Int) - ((b6.bytes.size + 2 + 4 : Nat) : Int)))) := rfl

theorem Emits.push {b c : CodeBuf} {xs : List Item} (h : Emits b c xs) (l : List Byte) :
    Emits b (c.withBytes fun bs => CodeBuf.pushBytes bs (l.map byteToU8)) (xs ++ [.ins l]) :=
  h.ins (by rcases c; rfl) (by rcases c; rfl)

/-- The 30 raw bytes of the entry, as three pieces. -/
theorem entryRaw_eq (c : CodeBuf) :
    (c.withBytes fun bs => bs |>.push 72 |>.push 131 |>.push 186 |>.push 8 |>.push 1 |>.push 0 |>.push 0 |>.push 255 |>.push 117 |>.push 20 |>.push 72 |>.push 131 |>.push 186 |>.push 16 |>.push 1 |>.push 0 |>.push 0 |>.push 0 |>.push 117 |>.push 10 |>.push 255 |>.push 146 |>.push 184 |>.push 0 |>.push 0 |>.push 0 |>.push 115 |>.push 2 |>.push 89 |>.push 195) =
      ((c.withBytes fun bs => CodeBuf.pushBytes bs (KY.probeBytes.map byteToU8)).withBytes
        fun bs => CodeBuf.pushBytes bs ((jccRel8 .ne (Int8.ofInt ((20 : Nat) : Int))).map
          byteToU8)).withBytes fun bs => CodeBuf.pushBytes bs (leafBytes.map byteToU8) := by
  have e1 : KY.probeBytes.map byteToU8 = [72, 131, 186, 8, 1, 0, 0, 255] := by decide
  have e2 : (jccRel8 .ne (Int8.ofInt ((20 : Nat) : Int))).map byteToU8 = [117, 20] := by decide
  have e3 : leafBytes.map byteToU8 = [72, 131, 186, 16, 1, 0, 0, 0, 117, 10, 255, 146, 184, 0, 0, 0, 115, 2, 89, 195] := by decide
  rw [e1, e2, e3]
  rfl

theorem bEntry_emits (b : CodeBuf) : Emits b (bEntry b) trEntry := by
  unfold bEntry
  rw [entryRaw_eq]
  have h0 : Emits b (emitMov64rm (emitPush64 b rcx) rdx rsp (frameOffCtx + 16)) _ :=
    (inferInstance : Em b (emitMov64rm (emitPush64 b rcx) rdx rsp (frameOffCtx + 16)) _).out
  exact ((h0.push _).push _).push _

theorem bSync_emits (b : CodeBuf) : Emits b (bSync b) trSync := by
  unfold bSync; dsimp only; apply Emits.via; unfold trSync; eitems

theorem bCallHint_emits (b : CodeBuf) : Emits b (bCallHint b) (trCall ++ trHint) := by
  unfold bCallHint; dsimp only; apply Emits.via; unfold trCall trHint; eitems
theorem bConsume_emits (b : CodeBuf) : Emits b (bConsume b) trConsume := by
  unfold bConsume; apply Emits.via; unfold trConsume; eitems
theorem bResume_emits (b : CodeBuf) (bias : Nat) : Emits b (bResume bias b) (trResume bias) := by
  unfold bResume; dsimp only; apply Emits.via; unfold trResume; eitems
theorem bReturn_emits (b : CodeBuf) : Emits b (bReturn b) trReturn := by
  unfold bReturn; apply Emits.via; unfold trReturn; eitems
theorem bRefresh_emits (b : CodeBuf) : Emits b (bRefresh b) trRefresh := by
  unfold bRefresh; apply Emits.via; unfold trRefresh; eitems
theorem bRefill_emits (b : CodeBuf) (t : UInt32) : Emits b (bRefill t b) (trRefill t) := by
  unfold bRefill; apply Emits.via; unfold trRefill; eitems
theorem bNull_emits (b : CodeBuf) : Emits b (bNull b) trNull := by
  unfold bNull; apply Emits.via; unfold trNull; eitems
theorem bAbort_emits (b : CodeBuf) (epi : UInt32) : Emits b (bAbort epi b) (trAbort epi) := by
  unfold bAbort; apply Emits.via; unfold trAbort; eitems

/-! ## The finished trampoline -/

/-- The displacement from the end of a branch at `from_` to `to_`. -/
def disp (from_ to_ : Nat) : Int32 := Int32.ofInt ((to_ : Int) - (from_ : Int))

/-- The items of a finished trampoline, branches resolved relative to its own start. -/
def trampItems (bias : Nat) (refresh epi : UInt32) : List Item :=
  trEntry ++ (trSync ++ (.ins (jccRel32 .e (disp (jNull 0 + 6) (oNull 0 bias refresh))) ::
    (trCall ++ (trHint ++ (.ins (jccRel32 .ne (disp (jMoved 0 + 6) (oRefresh 0 bias))) ::
      (trConsume ++ (trResume bias ++
        (.ins (jccRel32 .ne (disp (jAbort 0 bias + 6) (oAbort 0 bias refresh))) ::
          (trReturn ++ (trRefresh ++ (.ins (jccRel32 .ne (disp (jFailed 0 bias + 6) (oResume 0))) ::
            (trRefill refresh ++ (.ins (jmpRel32 (disp (jBack 0 bias refresh + 5) (oResume 0))) ::
              (trNull ++ trAbort epi))))))))))))))

/-- Every block offset is the trampoline's own start plus a constant. -/
theorem offsets_shift (K bias : Nat) (refresh : UInt32) :
    oSync K = K + oSync 0 ∧ jNull K = K + jNull 0 ∧ oCall K = K + oCall 0 ∧ oHint K = K + oHint 0 ∧
    jMoved K = K + jMoved 0 ∧ oConsume K = K + oConsume 0 ∧ oResume K = K + oResume 0 ∧
    jAbort K bias = K + jAbort 0 bias ∧ oReturn K bias = K + oReturn 0 bias ∧
    oRefresh K bias = K + oRefresh 0 bias ∧ jFailed K bias = K + jFailed 0 bias ∧
    oRefill K bias = K + oRefill 0 bias ∧ jBack K bias refresh = K + jBack 0 bias refresh ∧
    oNull K bias refresh = K + oNull 0 bias refresh ∧
    oAbort K bias refresh = K + oAbort 0 bias refresh := by
  have sh : ∀ {x y c : Nat}, x = K + y → x + c = K + (y + c) := fun h => by rw [h, Nat.add_assoc]
  have h1 : oSync K = K + oSync 0 := congrArg (K + ·) (Nat.zero_add _).symm
  have h2 : jNull K = K + jNull 0 := sh h1
  have h3 : oCall K = K + oCall 0 := sh h2
  have h4 : oHint K = K + oHint 0 := sh h3
  have h5 : jMoved K = K + jMoved 0 := sh h4
  have h6 : oConsume K = K + oConsume 0 := sh h5
  have h7 : oResume K = K + oResume 0 := sh h6
  have h8 : jAbort K bias = K + jAbort 0 bias := sh h7
  have h9 : oReturn K bias = K + oReturn 0 bias := sh h8
  have h10 : oRefresh K bias = K + oRefresh 0 bias := sh h9
  have h11 : jFailed K bias = K + jFailed 0 bias := sh h10
  have h12 : oRefill K bias = K + oRefill 0 bias := sh h11
  have h13 : jBack K bias refresh = K + jBack 0 bias refresh := sh h12
  have h14 : oNull K bias refresh = K + oNull 0 bias refresh := sh h13
  have h15 : oAbort K bias refresh = K + oAbort 0 bias refresh := sh h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem disp_shift (K f t : Nat) : disp f t = rel32Disp (K + f) (K + t) := by
  unfold disp rel32Disp
  exact congrArg Int32.ofInt (by omega)

/-- **The production trampoline appends `trampItems`**, its three patched branches included. -/
theorem trampoline_emits (b : CodeBuf) (t : FixedTargets) :
    Emits b (emitX64SyscallTramp b t)
      (trampItems t.frameBias t.refreshWinTables t.epilogueCommon) := by
  rw [emitX64SyscallTramp_eq]
  dsimp only
  generalize t.frameBias = bias
  generalize t.refreshWinTables = refresh
  generalize t.epilogueCommon = epi
  -- the blocks and the sizes they reach
  have e1 := (bEntry_emits b).trans (bSync_emits (bEntry b))
  have s1 := e1.size
  generalize bSync (bEntry b) = b1 at e1 s1 ⊢
  have e2 := e1.ins (emitJccRel32_bytes b1 .e 0) rfl
  have e3 := e2.trans (bCallHint_emits _)
  have s3 := e3.size
  generalize bCallHint (emitJccRel32 b1 .e 0) = b3 at e3 s3 ⊢
  have e4 := e3.ins (emitJccRel32_bytes b3 .ne 0) rfl
  have e5 := e4.trans (bConsume_emits _)
  have s5 := e5.size
  generalize bConsume (emitJccRel32 b3 .ne 0) = b5 at e5 s5 ⊢
  have e6 := e5.trans (bResume_emits _ bias)
  have s6 := e6.size
  generalize bResume bias b5 = b6 at e6 s6 ⊢
  have e7 := e6.ins (emitJccRel32_bytes b6 .ne 0) rfl
  have e8 := e7.trans (bReturn_emits _)
  have s8 := e8.size
  generalize bReturn (emitJccRel32 b6 .ne 0) = b8 at e8 s8 ⊢
  have e9 := e8.trans (bRefresh_emits _)
  have s9 := e9.size
  generalize bRefresh b8 = b9 at e9 s9 ⊢
  have e10 := e9.ins (emitJccRel32_bytes b9 .ne
    (Int32.ofInt ((b5.bytes.size : Int) - (b9.bytes.size + 6 : Nat)))) rfl
  have e11 := e10.trans (bRefill_emits _ refresh)
  have s11 := e11.size
  generalize bRefill refresh (emitJccRel32 b9 .ne
    (Int32.ofInt ((b5.bytes.size : Int) - (b9.bytes.size + 6 : Nat)))) = b11 at e11 s11 ⊢
  have e12 := e11.ins (emitJmpRel32_bytes b11
    (Int32.ofInt ((b5.bytes.size : Int) - (b11.bytes.size + 5 : Nat)))) rfl
  have s12 := e12.size
  generalize emitJmpRel32 b11
    (Int32.ofInt ((b5.bytes.size : Int) - (b11.bytes.size + 5 : Nat))) = b12 at e12 s12 ⊢
  have e13 := e12.trans (bNull_emits _)
  have s13 := e13.size
  generalize bNull b12 = b13 at e13 s13 ⊢
  have e14 := e13.trans (bAbort_emits _ epi)
  have jc : ∀ cc d, (jccRel32 cc d).length = 6 := fun _ _ => rfl
  have jm : ∀ d, (jmpRel32 d).length = 5 := fun _ => rfl
  have l := fun (xs ys : List Item) => (by simp [itemsLen] : itemsLen (xs ++ ys) = itemsLen xs + itemsLen ys)
  have l1 := fun (bs : List Byte) => (by simp [itemsLen, Item.len] : itemsLen [.ins bs] = bs.length)
  simp only [l, l1, jc, jm] at s1 s3 s5 s6 s8 s9 s11 s12 s13
  -- the offsets of `TrampAt` in the same terms
  have o1 : jNull 0 = itemsLen trEntry + itemsLen trSync := by unfold jNull oSync; omega
  have o3 : jMoved 0 = jNull 0 + 6 + itemsLen trCall + itemsLen trHint := by
    unfold jMoved oHint oCall; omega
  have o5 : oResume 0 = jMoved 0 + 6 + itemsLen trConsume := by unfold oResume oConsume; omega
  have o6 : jAbort 0 bias = oResume 0 + itemsLen (trResume bias) := by unfold jAbort; omega
  have o8 : oRefresh 0 bias = jAbort 0 bias + 6 + itemsLen trReturn := by
    unfold oRefresh oReturn; omega
  have o9 : jFailed 0 bias = oRefresh 0 bias + itemsLen trRefresh := by unfold jFailed; omega
  have o11 : jBack 0 bias refresh = jFailed 0 bias + 6 + itemsLen (trRefill refresh) := by
    unfold jBack oRefill; omega
  have o12 : oNull 0 bias refresh = jBack 0 bias refresh + 5 := by unfold oNull; omega
  have o13 : oAbort 0 bias refresh = oNull 0 bias refresh + itemsLen trNull := by unfold oAbort; omega
  have d1 : Int32.ofInt ((b12.bytes.size : Int) - ((b1.bytes.size + 2 + 4 : Nat) : Int)) =
      disp (jNull 0 + 6) (oNull 0 bias refresh) := congrArg Int32.ofInt (by omega)
  have d2 : Int32.ofInt ((b8.bytes.size : Int) - ((b3.bytes.size + 2 + 4 : Nat) : Int)) =
      disp (jMoved 0 + 6) (oRefresh 0 bias) := congrArg Int32.ofInt (by omega)
  have d3 : Int32.ofInt ((b13.bytes.size : Int) - ((b6.bytes.size + 2 + 4 : Nat) : Int)) =
      disp (jAbort 0 bias + 6) (oAbort 0 bias refresh) := congrArg Int32.ofInt (by omega)
  have d4 : Int32.ofInt ((b5.bytes.size : Int) - ((b9.bytes.size + 6 : Nat) : Int)) =
      disp (jFailed 0 bias + 6) (oResume 0) := congrArg Int32.ofInt (by omega)
  have d5 : Int32.ofInt ((b5.bytes.size : Int) - ((b11.bytes.size + 5 : Nat) : Int)) =
      disp (jBack 0 bias refresh + 5) (oResume 0) := congrArg Int32.ofInt (by omega)
  rw [d4, d5] at e14
  rw [d1, d2, d3]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e14
  have p1 := Emits.patchJcc (xs := trEntry ++ trSync) (pos := b1.bytes.size + 2)
    (disp (jNull 0 + 6) (oNull 0 bias refresh)) (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using e14)
    (by rw [l]; omega)
  have p2 := Emits.patchJcc (xs := trEntry ++ (trSync ++
      (.ins (jccRel32 .e (disp (jNull 0 + 6) (oNull 0 bias refresh))) :: (trCall ++ trHint))))
    (pos := b3.bytes.size + 2) (disp (jMoved 0 + 6) (oRefresh 0 bias)) (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using p1)
    (by rw [l, l]; simp only [itemsLen, List.map_cons, List.sum_cons, Item.len, jc, List.map_append,
          List.sum_append] at s3 ⊢; omega)
  have p3 := Emits.patchJcc (xs := trEntry ++ (trSync ++
      (.ins (jccRel32 .e (disp (jNull 0 + 6) (oNull 0 bias refresh))) :: (trCall ++ (trHint ++
        (.ins (jccRel32 .ne (disp (jMoved 0 + 6) (oRefresh 0 bias))) ::
          (trConsume ++ trResume bias)))))))
    (pos := b6.bytes.size + 2) (disp (jAbort 0 bias + 6) (oAbort 0 bias refresh)) (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using p2)
    (by rw [l, l]; simp only [itemsLen, List.map_cons, List.sum_cons, Item.len, jc, List.map_append,
          List.sum_append] at s6 ⊢; omega)
  unfold trampItems
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using p3

/-- **`TrampAt` for the emitted trampoline**: its items in the image give every block and every
    internal branch. -/
theorem trampAt_of_items {img : ByteArray} {off : UInt32 → Nat} {K bias : Nat} {refresh epi : UInt32}
    (h : ItemsAt img off K (trampItems bias refresh epi)) : TrampAt img off K bias refresh epi := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ :=
    offsets_shift K bias refresh
  have jc : ∀ cc d, (jccRel32 cc d).length = 6 := fun _ _ => rfl
  have jm : ∀ d, (jmpRel32 d).length = 5 := fun _ => rfl
  unfold trampItems at h
  obtain ⟨h1, h⟩ := itemsAt_append.mp h
  obtain ⟨h2, h3, h⟩ := itemsAt_append.mp h
  obtain ⟨h4, h⟩ := itemsAt_append.mp h
  obtain ⟨h5, h6, h⟩ := itemsAt_append.mp h
  obtain ⟨h7, h⟩ := itemsAt_append.mp h
  obtain ⟨h8, h9, h⟩ := itemsAt_append.mp h
  obtain ⟨h10, h⟩ := itemsAt_append.mp h
  obtain ⟨h11, h12, h⟩ := itemsAt_append.mp h
  obtain ⟨h13, h14, h⟩ := itemsAt_append.mp h
  obtain ⟨h15, h16⟩ := itemsAt_append.mp h
  have sh := fun f t => disp_shift K f t
  exact {
    entry := h1
    sync := h2
    null := by rw [o2, o14, Nat.add_assoc, ← sh]; rw [← o2]; exact h3
    call := h4
    hint := h5
    moved := by rw [o5, o10, Nat.add_assoc, ← sh]; rw [← o5]; exact h6
    consume := h7
    resume := h8
    abortJ := by rw [o8, o15, Nat.add_assoc, ← sh]; rw [← o8]; exact h9
    ret := h10
    refreshB := h11
    failed := by rw [o11, o7, Nat.add_assoc, ← sh]; rw [← o11]; exact h12
    refill := h13
    back := by rw [o13, o7, Nat.add_assoc, ← sh]; rw [← o13]; exact h14
    nullB := h15
    abort := h16 }

#trjitt_verify_axioms pushBytes_patch32
#trjitt_verify_axioms Emits.patchJcc
#trjitt_verify_axioms emitX64SyscallTramp_eq
#trjitt_verify_axioms bEntry_emits
#trjitt_verify_axioms bSync_emits
#trjitt_verify_axioms bResume_emits
#trjitt_verify_axioms trampoline_emits
#trjitt_verify_axioms trampAt_of_items

end Trjitt.Backend.X64OpSimCall
