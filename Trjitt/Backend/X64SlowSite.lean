import Trjitt.Backend.X64OpSimTrap
import Trjitt.Backend.X64StoreFaultLayout
import Trjitt.Backend.X64LazyWidthSteps

/-!
# The bytes of a slow memory access

`emitX64SlowLoad`, `emitX64SlowStoreReg` and `emitX64SlowStoreImm` share one shape: compute the
guest address in `rax`, put the width in `ecx`, save the address, call the translation helper,
branch over the fault path when the result is not null, and finish with the access itself.
`siteBytes` is that shape with the two `rel32` fields zero, and `slowLoad_eq`, `slowStoreReg_eq`,
`slowStoreImm_eq` say the emitters append it and record exactly two fixups, the call and the jump
to the fault stub.
-/

namespace Trjitt.Backend.X64SlowSite

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Stepper
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth emitMemLoadWidth_bytes
  emitMemStoreWidth_bytes)

/-- `rax := r[src] + disp`. -/
def addrInsns (src : Sbpf.Reg) (disp : Int32) : List (List Byte) :=
  if src.toNat < 10 then
    if disp == 0 then [mov64rr rax (hostRegOf src)] else [lea64Disp rax (hostRegOf src) disp]
  else if disp == 0 then [mov64rm rax rsp frameOffGuestR10]
  else [mov64rm rax rsp frameOffGuestR10, lea64Disp rax rax disp]

/-- Up to and including the save of the address: the call follows. -/
def headBytes (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) : List Byte :=
  (addrInsns src disp).flatten ++ (mov32ri rcx w.bytes.toUInt32 ++ Trjitt.Emit.X64Encoder.push64 rax)

/-- From the return of the helper to the jump to the fault stub. -/
def missBytes : List Byte :=
  test64rr rax rax ++ (jccRel8 .ne 18 ++ (Trjitt.Emit.X64Encoder.pop64 rax ++ (mov64rm rcx rsp frameOffCtx ++
    mov64mr rcx ctxOffFaultVaddr rax)))

/-- The landing of a translated access: drop the saved address, then the access. -/
def hitBytes (tail : List Byte) : List Byte := alu64ri32 .add rsp 8 ++ tail

/-- All bytes of the access, both `rel32` fields zero. -/
def siteBytes (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) (tail : List Byte) : List UInt8 :=
  (headBytes w src disp).map byteToU8 ++ ([0xE8, 0, 0, 0, 0] ++ (missBytes.map byteToU8 ++
    ([0xE9, 0, 0, 0, 0] ++ (hitBytes tail).map byteToU8)))

/-- The buffer after the access: the bytes, and the two fixups. -/
def siteBuf (b : CodeBuf) (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) (tail : List Byte)
    (tl av : UInt32) : CodeBuf :=
  ⟨CodeBuf.pushBytes b.bytes (siteBytes w src disp tail), b.pcOffs,
    CodeBuf.pushFixup (CodeBuf.pushFixup b.fixupData
      (b.bytes.size + ((headBytes w src disp).length + 1)).toUInt32 tl fixupKindRel32)
      (b.bytes.size + ((headBytes w src disp).length + 5 + missBytes.length + 1)).toUInt32 av
      fixupKindRel32⟩

theorem emitJmpFixup_eq (b : CodeBuf) (t : UInt32) :
    emitJmpFixup b t =
      ⟨CodeBuf.pushBytes b.bytes [0xE9, 0, 0, 0, 0], b.pcOffs,
        CodeBuf.pushFixup b.fixupData (b.bytes.size + 1).toUInt32 t fixupKindRel32⟩ := by
  cases b
  simp only [emitJmpFixup, CodeBuf.emitU8, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE,
    CodeBuf.appendWord_eq_pushWord, ByteArray.size_push]
  rfl

theorem emitMov32ri_eq (b : CodeBuf) (dst : X64Reg) (imm : UInt32) :
    emitMov32ri b dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((mov32ri dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov32ri_bytes b dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitMemLoadWidth_eq (b : CodeBuf) (w : MemWidth) (dst base : X64Reg) (disp : Int32) :
    emitMemLoadWidth b w dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((memLoadWidth w dst base disp).map byteToU8), b.pcOffs,
        b.fixupData⟩ :=
  mk_of_bytes (emitMemLoadWidth_bytes b w dst base disp) (by cases b; cases w <;> rfl)
    (by cases b; cases w <;> rfl)

theorem emitMemStoreWidth_eq (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32)
    (src : X64Reg) :
    emitMemStoreWidth b w base disp src =
      ⟨CodeBuf.pushBytes b.bytes ((memStoreWidth w base disp src).map byteToU8), b.pcOffs,
        b.fixupData⟩ :=
  mk_of_bytes (emitMemStoreWidth_bytes b w base disp src) (by cases b; cases w <;> rfl)
    (by cases b; cases w <;> rfl)

/-- The address computation as the emitters write it. -/
def emitAddr (b : CodeBuf) (src : Sbpf.Reg) (disp : Int32) : CodeBuf :=
  if src.toNat < 10 then
    if disp == 0 then emitMov64rr b rax (hostRegOf src)
    else emitLea64Disp b rax (hostRegOf src) disp
  else
    let b := emitMov64rm b rax rsp frameOffGuestR10
    if disp == 0 then b else emitLea64Disp b rax rax disp

theorem emitAddr_eq (b : CodeBuf) (src : Sbpf.Reg) (disp : Int32) :
    emitAddr b src disp = ⟨CodeBuf.pushBytes b.bytes
      ((addrInsns src disp).flatten.map byteToU8), b.pcOffs, b.fixupData⟩ := by
  unfold emitAddr addrInsns
  split <;> split <;>
    simp only [emitMov64rr_eq, emitLea64Disp_eq, emitMov64rm_eq, pushBytes_pushBytes,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]

theorem set!_mid (buf : ByteArray) (P Q : List UInt8) (x y v : UInt8) :
    (CodeBuf.pushBytes buf (P ++ (x :: y :: Q))).set! (buf.size + P.length + 1) v =
      CodeBuf.pushBytes buf (P ++ (x :: v :: Q)) := by
  rw [Nat.add_assoc, set!_pushBytes, List.set_append_right _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  rfl

theorem set!_congr {buf : ByteArray} {X Y : List UInt8} {i j : Nat} {u v : UInt8} (h1 : X = Y)
    (h2 : i = j) (h3 : u = v) :
    (CodeBuf.pushBytes buf X).set! i u = (CodeBuf.pushBytes buf Y).set! j v := by
  rw [h1, h2, h3]

theorem mk_congr {b1 b2 : ByteArray} {p1 p2 : Array UInt32} {f1 f2 : FixupSlab} (h1 : b1 = b2)
    (h2 : p1 = p2) (h3 : f1 = f2) : CodeBuf.mk b1 p1 f1 = CodeBuf.mk b2 p2 f2 := by
  rw [h1, h2, h3]

theorem pushFixup_congr {f1 f2 : FixupSlab} {x y t : UInt32} {k : UInt8} (h1 : f1 = f2)
    (h2 : x = y) : CodeBuf.pushFixup f1 x t k = CodeBuf.pushFixup f2 y t k := by rw [h1, h2]

theorem jcc_split (d : Int8) :
    (jccRel8 .ne d).map byteToU8 = [0x75, d.toUInt8] := by
  have h : ∀ x : UInt8, byteToU8 (BitVec.ofNat 8 x.toNat) = x := fun x => by
    apply UInt8.toBitVec_inj.mp
    show BitVec.ofNat 8 x.toNat = x.toBitVec
    exact BitVec.eq_of_toNat_eq (by simp)
  show [byteToU8 _, byteToU8 (BitVec.ofNat 8 d.toUInt8.toNat)] = _
  rw [h]
  rfl

/-- The three emitters up to the patched branch, over an arbitrary final access. -/
def emitSite (b : CodeBuf) (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) (tl av : UInt32)
    (tail : List Byte) : CodeBuf :=
  let b := emitAddr b src disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax
  let b := emitCallFixup b tl
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b av
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  ⟨(CodeBuf.pushBytes b.bytes (tail.map byteToU8)).set! (okOff + 1) (Int8.ofInt delta).toUInt8,
    b.pcOffs, b.fixupData⟩

theorem emitSite_eq (b : CodeBuf) (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) (tl av : UInt32)
    (tail : List Byte) : emitSite b w src disp tl av tail = siteBuf b w src disp tail tl av := by
  have hm : missBytes.length = 18 := by decide +kernel
  have ht : (test64rr rax rax).length = 3 := rfl
  let P : List UInt8 := (headBytes w src disp).map byteToU8 ++ ([0xE8, 0, 0, 0, 0] ++
    (test64rr rax rax).map byteToU8)
  let Q : List UInt8 := (Trjitt.Emit.X64Encoder.pop64 rax).map byteToU8 ++ ((mov64rm rcx rsp frameOffCtx).map byteToU8 ++
    ((mov64mr rcx ctxOffFaultVaddr rax).map byteToU8 ++ ([0xE9, 0, 0, 0, 0] ++
      ((alu64ri32 .add rsp 8).map byteToU8 ++ tail.map byteToU8))))
  have hP : P.length = (headBytes w src disp).length + 8 := by
    simp only [P, List.length_append, List.length_map, List.length_cons, List.length_nil, ht]
  have h1 := set!_mid b.bytes P Q 0x75 0 (Int8.ofInt 18).toUInt8
  have e1 : siteBytes w src disp tail = P ++ (0x75 :: (Int8.ofInt 18).toUInt8 :: Q) := by
    have := jcc_split 18
    simp only [siteBytes, missBytes, hitBytes, P, Q, List.map_append, List.append_assoc, this,
      List.cons_append, List.nil_append]
    rfl
  unfold emitSite siteBuf
  simp only [emitAddr_eq, emitMov32ri_eq, emitPush64_eq, emitCallFixup_eq, emitTest64rr_eq,
    emitJccRel8_eq, emitPop64_eq, emitMov64rm_eq, emitMov64mr_eq, emitJmpFixup_eq,
    emitAlu64ri32_eq, pushBytes_pushBytes, CodeBuf.pushBytes_size, jcc_split]
  rw [e1, ← h1]
  have z : Int8.toUInt8 0 = 0 := rfl
  have l1 : (Trjitt.Emit.X64Encoder.pop64 rax).length = 1 := by decide +kernel
  have l2 : (mov64rm rcx rsp frameOffCtx).length = 5 := by decide +kernel
  have l3 : (mov64mr rcx ctxOffFaultVaddr rax).length = 7 := by decide +kernel
  have hh : (headBytes w src disp).length = (addrInsns src disp).flatten.length +
      ((mov32ri rcx w.bytes.toUInt32).length + (Trjitt.Emit.X64Encoder.push64 rax).length) := by
    simp only [headBytes, List.length_append]
  refine mk_congr (set!_congr ?_ ?_ ?_) rfl (pushFixup_congr (pushFixup_congr rfl ?_) ?_)
  · simp only [P, Q, headBytes, z, List.map_append, List.append_assoc, List.cons_append,
      List.nil_append]
  · simp only [hP, hh, List.length_append, List.length_map, List.length_cons, List.length_nil, ht]
    omega
  · refine congrArg (fun x : Int => (Int8.ofInt x).toUInt8) ?_
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, ht, l1, l2, l3]
    omega
  · refine congrArg Nat.toUInt32 ?_
    simp only [hh, List.length_append, List.length_map]
    omega
  · refine congrArg Nat.toUInt32 ?_
    simp only [hh, hm, List.length_append, List.length_map, List.length_cons, List.length_nil, ht, l1,
      l2, l3]
    omega

/-! ## The three production emitters -/

/-- The final access of a load. -/
def loadTail (w : MemWidth) (dst : Sbpf.Reg) : List Byte := memLoadWidth w (hostRegOf dst) rax 0

/-- The final access of a register store: `r10` goes through `rcx`. -/
def storeRegTail (w : MemWidth) (src : Sbpf.Reg) : List Byte :=
  if src.toNat < 10 then memStoreWidth w rax 0 (hostRegOf src)
  else mov64rm rcx rsp frameOffGuestR10 ++ memStoreWidth w rax 0 rcx

/-- The one instruction of `emitSext32Compact`. -/
def sextInsn (dst : X64Reg) (imm : Int32) : List Byte :=
  if imm == 0 then alu32rr .xor dst dst
  else if imm.toInt ≥ 0 then mov32ri dst imm.toUInt32 else mov64ri32 dst imm

/-- The final access of an immediate store. -/
def storeImmTail (w : MemWidth) (imm : Int32) : List Byte :=
  match w with
  | .b4 => mov32mi rax 0 imm.toUInt32
  | _ => sextInsn rcx imm ++ memStoreWidth w rax 0 rcx

theorem emitMov64ri32_eq (b : CodeBuf) (dst : X64Reg) (imm : Int32) :
    emitMov64ri32 b dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((mov64ri32 dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov64ri32_bytes b dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitSext32Compact_eq (b : CodeBuf) (dst : X64Reg) (imm : Int32) :
    emitSext32Compact b dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((sextInsn dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ := by
  unfold emitSext32Compact sextInsn
  split
  · exact emitAlu32rr_eq _ _ _ _
  · split
    · exact emitMov32ri_eq _ _ _
    · exact emitMov64ri32_eq _ _ _

theorem checkedLoadPtr_eq (b : CodeBuf) (w : MemWidth) (src : Sbpf.Reg) (disp : Int32)
    (tl av : UInt32) : emitCheckedLoadPtr b w src disp tl av = siteBuf b w src disp [] tl av := by
  have h : ∀ x : ByteArray, CodeBuf.pushBytes x ([] : List UInt8) = x := fun _ => rfl
  rw [← emitSite_eq]
  unfold emitCheckedLoadPtr emitSite
  simp only [List.map_nil, h]
  rfl

/-- `emitX64SlowLoad` into `r0..r9`. -/
theorem slowLoad_eq (b : CodeBuf) (w : MemWidth) {dst : Sbpf.Reg} (hd : dst.toNat < 10)
    (src : Sbpf.Reg) (off : Int16) (tl av : UInt32) :
    emitX64SlowLoad b w dst src off tl av =
      siteBuf b w src (Int32.ofInt off.toInt) (loadTail w dst) tl av := by
  unfold emitX64SlowLoad
  simp only [checkedLoadPtr_eq, hd, ↓reduceIte, emitMemLoadWidth_eq]
  unfold siteBuf
  simp only [pushBytes_pushBytes]
  refine mk_congr (congrArg _ ?_) rfl rfl
  simp only [siteBytes, hitBytes, loadTail, List.append_nil, List.map_append, List.append_assoc]

/-- `emitX64SlowStoreReg`. -/
theorem slowStoreReg_eq (b : CodeBuf) (w : MemWidth) (dst src : Sbpf.Reg) (off : Int16)
    (tl av : UInt32) : emitX64SlowStoreReg b w dst src off tl av =
      siteBuf b w dst (Int32.ofInt off.toInt) (storeRegTail w src) tl av := by
  rw [← emitSite_eq]
  unfold emitX64SlowStoreReg emitSite storeRegTail
  by_cases h : src.toNat < 10
  · simp only [h, ↓reduceIte, emitMemStoreWidth_eq]
    rfl
  · simp only [h, ↓reduceIte, emitMemStoreWidth_eq, emitMov64rm_eq, pushBytes_pushBytes,
      List.map_append]
    rfl

/-- `emitX64SlowStoreImm`. -/
theorem slowStoreImm_eq (b : CodeBuf) (w : MemWidth) (dst : Sbpf.Reg) (off : Int16) (imm : Int32)
    (tl av : UInt32) : emitX64SlowStoreImm b w dst off imm tl av =
      siteBuf b w dst (Int32.ofInt off.toInt) (storeImmTail w imm) tl av := by
  rw [← emitSite_eq]
  unfold emitX64SlowStoreImm emitSite storeImmTail
  cases w <;>
    simp only [emitMemStoreWidth_eq, emitSext32Compact_eq, emitMov32mi_eq, pushBytes_pushBytes,
      List.map_append] <;> rfl

/-! ## In the relaxed image -/

open Trjitt.Backend.CodeSep Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
  Trjitt.Backend.X64OpSimTrap

theorem push_lt (a : Array Fixup) (x : Fixup) {k : Nat} (h : k < a.size) :
    (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by rw [Array.size_push]; omega), getElem!_pos a k h,
    Array.getElem_push_lt h]

theorem push_eq (a : Array Fixup) (x : Fixup) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

/-- `rel32` displacement from the end `src` of a branch to the image offset `tgt`. -/
def relDisp (src tgt : Nat) : Int32 := Int32.ofInt ((tgt : Int) - (src : Int))

/-- Where the pieces of a slow access stand in a final image: the head at `off`, the call to the
    helper at `T`, the miss path, the jump to the fault stub at `F`, and the hit landing. -/
structure SiteAt (img : ByteArray) (off H T F : Nat) (head tail : List Byte) : Prop where
  len  : head.length = H
  head : X64BytesAt img off (head.map byteToU8)
  call : X64BytesAt img (off + H) ([0xE8] ++ CodeBuf.i32LEBytes (relDisp (off + H + 5) T))
  miss : X64BytesAt img (off + H + 5) (missBytes.map byteToU8)
  jmp  : X64BytesAt img (off + H + 23) ([0xE9] ++ CodeBuf.i32LEBytes (relDisp (off + H + 28) F))
  hit  : X64BytesAt img (off + H + 28) ((hitBytes tail).map byteToU8)

/-- **A slow access in the relaxed image.** -/
theorem site_final (offs : Array UInt32) (ptid : UInt32) {b cb : CodeBuf} {w : MemWidth}
    {src : Sbpf.Reg} {disp : Int32} {tail : List Byte} {tl av : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (siteBuf b w src disp tail tl av) cb)
    (ht : tl.toNat < offs.size) (htb : offs[tl.toNat]!.toNat ≤ cb.bytes.size)
    (hv : av.toNat < offs.size) (hvb : offs[av.toNat]!.toNat ≤ cb.bytes.size) :
    SiteAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (headBytes w src disp).length (x64RemapOff cb offs offs[tl.toNat]!.toNat)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) (headBytes w src disp) tail ∧
    x64RemapOff cb offs (siteBuf b w src disp tail tl av).bytes.size =
      x64RemapOff cb offs b.bytes.size + ((headBytes w src disp).length + 28 +
        (hitBytes tail).length) := by
  have hm : missBytes.length = 18 := by decide +kernel
  have h32 := wf.sizeLt
  have hcb := ext.bytes.1
  generalize hH : headBytes w src disp = hd at *
  have hL : (siteBytes w src disp tail).length = hd.length + 28 + (hitBytes tail).length := by
    simp only [siteBytes, hH, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hm]
    omega
  have hsz : (siteBuf b w src disp tail tl av).bytes.size =
      b.bytes.size + (hd.length + 28 + (hitBytes tail).length) := by
    show (CodeBuf.pushBytes _ _).size = _
    rw [CodeBuf.pushBytes_size, hL]
  rw [hsz] at hcb
  -- the two fixups
  let p1 : Nat := b.bytes.size + (hd.length + 1)
  let p2 : Nat := b.bytes.size + (hd.length + 24)
  have hfx : (siteBuf b w src disp tail tl av).fixups =
      (b.fixups.push (p1.toUInt32, tl, fixupKindRel32)).push (p2.toUInt32, av, fixupKindRel32) := by
    show (CodeBuf.pushFixup (CodeBuf.pushFixup b.fixupData _ _ _) _ _ _).toArray = _
    rw [CodeBuf.toArray_pushFixup, CodeBuf.toArray_pushFixup, hH, hm]
    rfl
  have n1 : p1.toUInt32.toNat = p1 := toUInt32_toNat_of_lt (by omega)
  have n2 : p2.toUInt32.toNat = p2 := toUInt32_toNat_of_lt (by omega)
  have f1 : (siteBuf b w src disp tail tl av).fixups[b.fixups.size]! =
      (p1.toUInt32, tl, fixupKindRel32) := by
    rw [hfx, push_lt _ _ (by rw [Array.size_push]; omega), push_eq]
  have f2 : (siteBuf b w src disp tail tl av).fixups[b.fixups.size + 1]! =
      (p2.toUInt32, av, fixupKindRel32) := by
    have e : b.fixups.size + 1 = (b.fixups.push (p1.toUInt32, tl, fixupKindRel32)).size := by
      rw [Array.size_push]
    rw [hfx, e, push_eq]
  have hn : (siteBuf b w src disp tail tl av).fixups.size = b.fixups.size + 2 := by
    rw [hfx]; simp only [Array.size_push]
  have fs : FixedSpan b (siteBuf b w src disp tail tl av) := by
    refine ⟨by omega, by omega, fun i hi => ?_, fun k h1 h2 => ?_⟩
    · rw [hfx, push_lt _ _ (by rw [Array.size_push]; omega), push_lt _ _ hi]
      exact Pinned.refl _
    · have hk : k = b.fixups.size ∨ k = b.fixups.size + 1 := by omega
      rcases hk with rfl | rfl
      · rw [f1]; exact ⟨rfl, by rw [n1]; omega, by rw [n1]; omega⟩
      · rw [f2]; exact ⟨rfl, by rw [n2]; omega, by rw [n2]; omega⟩
  -- a run of the appended bytes that misses both fields
  have run : ∀ (P Q R : List UInt8), siteBytes w src disp tail = P ++ (Q ++ R) →
      (∀ p, p = p1 ∨ p = p2 → p + 4 ≤ b.bytes.size + P.length ∨
        b.bytes.size + P.length + Q.length ≤ p) →
      X64BytesAt (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs b.bytes.size + P.length) Q := by
    intro P Q R he hf
    have hs : X64BytesAt (siteBuf b w src disp tail tl av).bytes (b.bytes.size + P.length) Q := by
      have h := CodeBuf.sliceAt_pushBytes b.bytes (siteBytes w src disp tail)
      rw [he] at h
      have h' := ((x64BytesAt_append_iff _ _ _ _).mp h).2
      have h'' := ((x64BytesAt_append_iff _ _ _ _).mp h').1
      show X64BytesAt (CodeBuf.pushBytes b.bytes (siteBytes w src disp tail)) _ _
      rw [he]; exact h''
    have h := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size + P.length)
      (Nat.le_add_right _ _) hs (fun k h1 h2 => by
        have hk : k = b.fixups.size ∨ k = b.fixups.size + 1 := by omega
        rcases hk with rfl | rfl
        · rw [f1]; show p1.toUInt32.toNat + 4 ≤ _ ∨ _; rw [n1]; exact hf p1 (Or.inl rfl)
        · rw [f2]; show p2.toUInt32.toNat + 4 ≤ _ ∨ _; rw [n2]; exact hf p2 (Or.inr rfl))
    rwa [Nat.add_sub_cancel_left] at h
  have g1 := fixedSpan_field offs ptid hw fs ext wf (k := b.fixups.size) (pos := p1) (tid := tl)
    (Nat.le_refl _) (by omega) (by rw [f1]; exact n1) (by rw [f1]) ht htb
  have g2 := fixedSpan_field offs ptid hw fs ext wf (k := b.fixups.size + 1) (pos := p2) (tid := av)
    (by omega) (by omega) (by rw [f2]; exact n2) (by rw [f2]) hv hvb
  have a1 : p1 - b.bytes.size = hd.length + 1 := by omega
  have a2 : p1 + 4 - b.bytes.size = hd.length + 5 := by omega
  have a3 : p2 - b.bytes.size = hd.length + 24 := by omega
  have a4 : p2 + 4 - b.bytes.size = hd.length + 28 := by omega
  rw [a1, a2] at g1
  rw [a3, a4] at g2
  have eS : siteBytes w src disp tail = hd.map byteToU8 ++ ([0xE8, 0, 0, 0, 0] ++
      (missBytes.map byteToU8 ++ ([0xE9, 0, 0, 0, 0] ++ (hitBytes tail).map byteToU8))) := by
    rw [← hH]; rfl
  have r1 := run [] (hd.map byteToU8) _ eS (fun p hp => Or.inr (by
    simp only [List.length_nil, List.length_map]; rcases hp with rfl | rfl <;> omega))
  have r2 := run (hd.map byteToU8) [0xE8] ([0, 0, 0, 0] ++ (missBytes.map byteToU8 ++
      ([0xE9, 0, 0, 0, 0] ++ (hitBytes tail).map byteToU8))) (by rw [eS]; rfl) (fun p hp => Or.inr (by
    simp only [List.length_map, List.length_cons, List.length_nil]
    rcases hp with rfl | rfl <;> omega))
  have r3 := run (hd.map byteToU8 ++ [0xE8, 0, 0, 0, 0]) (missBytes.map byteToU8)
      ([0xE9, 0, 0, 0, 0] ++ (hitBytes tail).map byteToU8) (by rw [eS]; simp only [List.append_assoc])
      (fun p hp => by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hm]
    rcases hp with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr (by omega))
  have r4 := run (hd.map byteToU8 ++ [0xE8, 0, 0, 0, 0] ++ missBytes.map byteToU8) [0xE9]
      ([0, 0, 0, 0] ++ (hitBytes tail).map byteToU8)
      (by rw [eS]; simp only [List.append_assoc]; rfl) (fun p hp => by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hm]
    rcases hp with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inr (by omega))
  have r5 := run (hd.map byteToU8 ++ [0xE8, 0, 0, 0, 0] ++ missBytes.map byteToU8 ++
      [0xE9, 0, 0, 0, 0]) ((hitBytes tail).map byteToU8) []
      (by rw [eS]; simp only [List.append_assoc, List.append_nil]) (fun p hp => by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hm]
    rcases hp with rfl | rfl <;> exact Or.inl (by omega))
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hm,
    Nat.zero_add, Nat.add_zero] at r1 r2 r3 r4 r5
  refine ⟨⟨rfl, r1, (x64BytesAt_append_iff _ _ _ _).mpr ⟨r2, ?_⟩, ?_,
    (x64BytesAt_append_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact g1
  · rw [Nat.add_assoc]; exact r3
  · rw [Nat.add_assoc, show hd.length + 23 = hd.length + 5 + 18 by omega]; exact r4
  · exact g2
  · rw [Nat.add_assoc, show hd.length + 28 = hd.length + 5 + 18 + 5 by omega]; exact r5
  · rw [fixedSpan_rigid offs hw fs ext wf (o := (siteBuf b w src disp tail tl av).bytes.size)
      (by omega) (Nat.le_refl _), hsz]
    omega

/-- A slow access extends the cursor. -/
theorem site_ext (b : CodeBuf) (w : MemWidth) (src : Sbpf.Reg) (disp : Int32) (tail : List Byte)
    (tl av : UInt32) (h32 : (siteBuf b w src disp tail tl av).bytes.size < 2 ^ 32) :
    X64Ext b (siteBuf b w src disp tail tl av) := by
  have hm : missBytes.length = 18 := by decide +kernel
  have hsz : (siteBuf b w src disp tail tl av).bytes.size =
      b.bytes.size + ((headBytes w src disp).length + 28 + (hitBytes tail).length) := by
    show (CodeBuf.pushBytes _ _).size = _
    rw [CodeBuf.pushBytes_size]
    simp only [siteBytes, List.length_append, List.length_map, List.length_cons, List.length_nil, hm]
    omega
  rw [hsz] at h32
  have hfx : (siteBuf b w src disp tail tl av).fixups =
      (b.fixups.push ((b.bytes.size + ((headBytes w src disp).length + 1)).toUInt32, tl,
        fixupKindRel32)).push ((b.bytes.size + ((headBytes w src disp).length + 5 +
          missBytes.length + 1)).toUInt32, av, fixupKindRel32) := by
    show (CodeBuf.pushFixup (CodeBuf.pushFixup b.fixupData _ _ _) _ _ _).toArray = _
    rw [CodeBuf.toArray_pushFixup, CodeBuf.toArray_pushFixup]
    rfl
  let bm : CodeBuf := ⟨(siteBuf b w src disp tail tl av).bytes, b.pcOffs,
    CodeBuf.pushFixup b.fixupData
      (b.bytes.size + ((headBytes w src disp).length + 1)).toUInt32 tl fixupKindRel32⟩
  have hb : bm.fixups = b.fixups.push ((b.bytes.size + ((headBytes w src disp).length + 1)).toUInt32,
      tl, fixupKindRel32) := CodeBuf.toArray_pushFixup _ _ _ _
  refine ⟨CodeBuf.isPrefix_pushBytes _ _, by rw [hfx]; simp only [Array.size_push]; omega,
    fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [hfx, push_lt _ _ (by rw [Array.size_push]; omega), push_lt _ _ hi]; exact Pinned.refl _
  · rw [hfx] at h2 ⊢
    simp only [Array.size_push] at h2
    rcases (by omega : i = b.fixups.size ∨ i = b.fixups.size + 1) with h | h
    · subst h
      rw [push_lt _ _ (by rw [Array.size_push]; omega), push_eq, spanStart_fixed rfl]
      show _ ≤ (Nat.toUInt32 _).toNat
      rw [toUInt32_toNat_of_lt (by omega)]; omega
    · have e : i = (b.fixups.push ((b.bytes.size + ((headBytes w src disp).length + 1)).toUInt32,
          tl, fixupKindRel32)).size := by rw [Array.size_push]; exact h
      rw [e, push_eq, spanStart_fixed rfl]
      show _ ≤ (Nat.toUInt32 _).toNat
      rw [toUInt32_toNat_of_lt (by omega)]; omega

/-- The cursor after a slow access is well formed. -/
theorem site_wf {b : CodeBuf} {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {tl av : UInt32} (hw : CodeBufFixupsWf b)
    (h32 : (siteBuf b w src disp tail tl av).bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (siteBuf b w src disp tail tl av) ∧
      b.bytes.size ≤ (siteBuf b w src disp tail tl av).bytes.size := by
  have hm : missBytes.length = 18 := by decide +kernel
  have hsz : (siteBuf b w src disp tail tl av).bytes.size =
      b.bytes.size + ((headBytes w src disp).length + 28 + (hitBytes tail).length) := by
    show (CodeBuf.pushBytes _ _).size = _
    rw [CodeBuf.pushBytes_size]
    simp only [siteBytes, List.length_append, List.length_map, List.length_cons, List.length_nil, hm]
    omega
  rw [hsz] at h32
  let p1 : Nat := b.bytes.size + ((headBytes w src disp).length + 1)
  let p2 : Nat := b.bytes.size + ((headBytes w src disp).length + 24)
  have hfx : (siteBuf b w src disp tail tl av).fixups =
      (b.fixups.push (p1.toUInt32, tl, fixupKindRel32)).push (p2.toUInt32, av, fixupKindRel32) := by
    show (CodeBuf.pushFixup (CodeBuf.pushFixup b.fixupData _ _ _) _ _ _).toArray = _
    rw [CodeBuf.toArray_pushFixup, CodeBuf.toArray_pushFixup, hm]
    rfl
  have n1 : p1.toUInt32.toNat = p1 := toUInt32_toNat_of_lt (by omega)
  have n2 : p2.toUInt32.toNat = p2 := toUInt32_toNat_of_lt (by omega)
  have hn : (siteBuf b w src disp tail tl av).fixups.size = b.fixups.size + 2 := by
    rw [hfx]; simp only [Array.size_push]
  have g0 : ∀ i, i < b.fixups.size →
      (siteBuf b w src disp tail tl av).fixups[i]! = b.fixups[i]! := fun i hi => by
    rw [hfx, push_lt _ _ (by rw [Array.size_push]; omega), push_lt _ _ hi]
  have g1 : (siteBuf b w src disp tail tl av).fixups[b.fixups.size]! =
      (p1.toUInt32, tl, fixupKindRel32) := by
    rw [hfx, push_lt _ _ (by rw [Array.size_push]; omega), push_eq]
  have g2 : (siteBuf b w src disp tail tl av).fixups[b.fixups.size + 1]! =
      (p2.toUInt32, av, fixupKindRel32) := by
    have e : b.fixups.size + 1 = (b.fixups.push (p1.toUInt32, tl, fixupKindRel32)).size := by
      rw [Array.size_push]
    rw [hfx, e, push_eq]
  refine ⟨X64BranchSites.wf_of_idx (fun i hi => ?_) (fun i j hij hj => ?_), by omega⟩
  · rcases (by omega : i < b.fixups.size ∨ i = b.fixups.size ∨ i = b.fixups.size + 1) with h | h | h
    · rw [g0 i h]; have := X64BranchSites.wf_inBounds hw h; omega
    · subst h; rw [g1]; show p1.toUInt32.toNat + 4 ≤ _; omega
    · subst h; rw [g2]; show p2.toUInt32.toNat + 4 ≤ _; omega
  · rcases (by omega : j < b.fixups.size ∨ j = b.fixups.size ∨ j = b.fixups.size + 1) with h | h | h
    · rw [g0 i (by omega), g0 j h]; exact X64BranchSites.wf_sorted hw hij h
    · subst h; rw [g0 i hij, g1]
      have := X64BranchSites.wf_inBounds hw hij
      show _ ≤ p1.toUInt32.toNat; omega
    · subst h; rw [g2]
      rcases (by omega : i < b.fixups.size ∨ i = b.fixups.size) with h | h
      · rw [g0 i h]; have := X64BranchSites.wf_inBounds hw h
        show _ ≤ p2.toUInt32.toNat; omega
      · subst h; rw [g1]; show p1.toUInt32.toNat + 4 ≤ p2.toUInt32.toNat; omega

#trjitt_verify_axioms site_wf
#trjitt_verify_axioms slowLoad_eq
#trjitt_verify_axioms slowStoreReg_eq
#trjitt_verify_axioms slowStoreImm_eq
#trjitt_verify_axioms site_final

#trjitt_verify_axioms emitJmpFixup_eq
#trjitt_verify_axioms emitMov32ri_eq
#trjitt_verify_axioms emitMemLoadWidth_eq
#trjitt_verify_axioms emitMemStoreWidth_eq
#trjitt_verify_axioms emitAddr_eq
#trjitt_verify_axioms set!_mid
#trjitt_verify_axioms set!_congr
#trjitt_verify_axioms mk_congr
#trjitt_verify_axioms pushFixup_congr
#trjitt_verify_axioms jcc_split
#trjitt_verify_axioms emitSite_eq
#trjitt_verify_axioms emitMov64ri32_eq
#trjitt_verify_axioms emitSext32Compact_eq
#trjitt_verify_axioms checkedLoadPtr_eq
#trjitt_verify_axioms push_lt
#trjitt_verify_axioms push_eq
#trjitt_verify_axioms site_ext

end Trjitt.Backend.X64SlowSite
