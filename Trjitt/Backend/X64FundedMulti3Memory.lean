-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedMulti3
import Trjitt.Backend.X64MemBetween
import Trjitt.Ir.FrameBounds
import Trjitt.Ir.ByteFrame

/-! Stack effects shared by the packed call and the hardware multiply. -/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3.Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.FrameGuest

abbrev Words := List (Nat × UInt64)

def putWord (m : GuestMem) (i : Nat) (x : UInt64) :=
  { m with stack := { m.stack with data := writeBytesLE m.stack.data i .b8 x } }

def applyWords : GuestMem → Words → GuestMem
  | m, [] => m
  | m, (i,x) :: xs => applyWords (putWord m i x) xs

theorem put_size (m : GuestMem) (i : Nat) (x : UInt64) :
    (putWord m i x).stack.data.size = m.stack.data.size := writeBytesLE_size m.stack.data i .b8 x

private def getWord (m : GuestMem) (i : Nat) := readU64LE m.stack.data i

private theorem hit (m : GuestMem) (i : Nat) (x : UInt64) (hi : i + 8 ≤ m.stack.data.size) :
    getWord (putWord m i x) i = x :=
  readRegionBytes_writeBytesLE m.stack i .b8 x hi

private theorem miss (m : GuestMem) (i : Nat) (x : UInt64) (j : Nat)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) : getWord (putWord m i x) j = getWord m j :=
  readU64LE_writeBytesLE_disjoint _ _ _ .b8 _ h

private theorem byteExt {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext hsz
  intro i h1 h2
  have e1 : a.get! i = a.data[i] := getElem!_pos a.data i h1
  have e2 : b.get! i = b.data[i] := getElem!_pos b.data i h2
  rw [← e1, ← e2]; exact h i

private theorem overwrite (m : GuestMem) (i : Nat) (x y : UInt64) (hi : i + 8 ≤ m.stack.data.size) :
    putWord (putWord m i x) i y = putWord m i y := by
  suffices e : writeBytesLE (writeBytesLE m.stack.data i .b8 x) i .b8 y =
      writeBytesLE m.stack.data i .b8 y by
    simp only [putWord, e]
  refine byteExt (by simp only [writeBytesLE_size]) ?_
  intro j
  rw [byteArray_get!_writeBytesLE _ _ _ _ (by rw [writeBytesLE_size]; exact hi),
    byteArray_get!_writeBytesLE _ _ _ _ hi, byteArray_get!_writeBytesLE _ _ _ _ hi]
  split <;> rfl

private theorem offset {m : GuestMem} {a : UInt64} {i : Nat}
    (hv : m.stack.vaddr = stackBase) (ha : a.toNat = stackBase.toNat + i)
    (hi : i + 8 ≤ m.stack.data.size) : m.stack.offsetOf a MemWidth.b8.bytes = some i := by
  have h : m.stack.vaddr ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [hv, ha]; omega)
  have e : (a - m.stack.vaddr).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ h, hv, ha]; omega
  unfold MemRegion.offsetOf
  rw [ite_eq_left h]
  dsimp only
  rw [e, show MemWidth.b8.bytes.toNat = 8 from rfl, ite_eq_left hi]

private theorem save {cfg : AgaveConfig} {r : Regs} {m out : GuestMem} {a x : E}
    {o : Int16} {es : List Event} {i : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hv : m.stack.vaddr = stackBase)
    (hw : m.stack.writable = true) (ha : (ea (a.val r) o).toNat = stackBase.toNat + i)
    (hi : i + 8 ≤ m.stack.data.size)
    (h : MemoryOK cfg r es (putWord m i (x.val r)) out) :
    MemoryOK cfg r (.store a o x :: es) m out :=
  ⟨_,store_stack hg hw (offset hv ha hi),h⟩

private theorem reload {cfg : AgaveConfig} {r : Regs} {m out : GuestMem} {a x : E}
    {o : Int16} {es : List Event} {i : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hv : m.stack.vaddr = stackBase)
    (ha : (ea (a.val r) o).toNat = stackBase.toNat + i) (hi : i + 8 ≤ m.stack.data.size)
    (he : getWord m i = x.val r) (h : MemoryOK cfg r es m out) :
    MemoryOK cfg r (.load a o x :: es) m out :=
  ⟨(load_stack hg (offset hv ha hi)).trans (congrArg some he),h⟩

def words (q : Shape) (r : Regs) (i j k u : Nat) : Words :=
  let out := [(u, (route q r).lo.val r), (u+8, (route q r).hi.val r)]
  (i,argAH q r) :: (j,r.r1) :: match q with
    | .regs .. => []
    | .ptr .. => out
    | .spill => (k, if carryL r.r2 r.r4 then 1 else 0) :: out

theorem put_writable (m : GuestMem) (i : Nat) (x : UInt64) :
    (putWord m i x).stack.writable = m.stack.writable := by simp only [putWord]

theorem put_addr (m : GuestMem) (i : Nat) (x : UInt64) :
    (putWord m i x).stack.vaddr = m.stack.vaddr := by simp only [putWord]

attribute [local irreducible] putWord

theorem layout (m : GuestMem) (xs : Words) :
    (applyWords m xs).stack.data.size = m.stack.data.size ∧
    (applyWords m xs).stack.writable = m.stack.writable := by
  induction xs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨i,x⟩ := a
    rw [applyWords]
    exact ⟨(ih (putWord m i x)).1.trans (put_size m i x), (ih (putWord m i x)).2.trans (put_writable m i x)⟩

set_option maxHeartbeats 500000 in
/-- Replay both spills and all reloads. On the long path the guest first saves
    one, then overwrites it with zero when the low product did not carry.
    The hardware writes the final bit once. -/
theorem words_ok {cfg : AgaveConfig} {m : GuestMem} {r : Regs} {q : Shape} {i j k u : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hv : m.stack.vaddr = stackBase)
    (hw : m.stack.writable = true)
    (a : (ea r.r10 q.first).toNat = stackBase.toNat + i)
    (b : (ea r.r10 q.second).toNat = stackBase.toNat + j)
    (c : (ea r.r10 (-8)).toNat = stackBase.toNat + k)
    (d : q.byReg = false → (ea r.r1 0).toNat = stackBase.toNat + u ∧
      (ea r.r1 8).toNat = stackBase.toNat + (u+8) ∧ u + 16 ≤ i)
    (ij : i + 8 ≤ j ∨ j + 8 ≤ i) (ik : i + 8 ≤ k)
    (jk : q = .spill → j + 8 ≤ k) (hj : j + 8 ≤ m.stack.data.size)
    (hk : k + 8 ≤ m.stack.data.size) :
    MemoryOK cfg r (route q r).events m (applyWords m (words q r i j k u)) := by
  cases q with
  | regs z w =>
    refine save hg hv hw a (by omega)
      (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) b (by rw [put_size]; omega) ?_)
    refine reload hg (by simp only [put_addr,hv]) a (by simp only [put_size]; omega) ?_
      (reload hg (by simp only [put_addr,hv]) b
      (by simp only [put_size]; omega) ?_ rfl)
    · rw [miss _ _ _ _ (Or.symm ij), hit _ _ _ (by omega)]
    · rw [hit _ _ _ (by rw [put_size]; omega)]; rfl
  | ptr z t =>
    obtain ⟨d0,d8,du⟩ := d rfl
    refine save hg hv hw a (by omega)
      (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) b (by rw [put_size]; omega) ?_)
    refine reload hg (by simp only [put_addr,hv]) b (by simp only [put_size]; omega) ?_
      (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) d0 (by simp only [put_size]; omega)
      (reload hg (by simp only [put_addr,hv]) a (by simp only [put_size]; omega) ?_
      (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) d8 (by simp only [put_size]; omega) rfl)))
    · rw [hit _ _ _ (by rw [put_size]; omega)]
    · rw [miss _ _ _ _ (by omega), miss _ _ _ _ (Or.symm ij), hit _ _ _ (by omega)]
  | spill =>
    obtain ⟨d0,d8,du⟩ := d rfl
    specialize jk rfl
    unfold words route
    change MemoryOK cfg r (path .spill _ (carryL r.r2 r.r4)).events m _
    cases hd : carryL r.r2 r.r4
    all_goals
      refine save hg hv hw a (by omega)
        (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) b (by rw [put_size]; omega)
        (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) c (by simp only [put_size]; omega) ?_))
    case' false =>
      refine save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) c (by simp only [put_size]; omega) ?_
      rw [overwrite _ _ _ _ (by simp only [put_size]; omega)]
    all_goals
      refine reload hg (by simp only [put_addr,hv]) b (by simp only [put_size]; omega) ?_
        (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) d0 (by simp only [put_size]; omega)
        (reload hg (by simp only [put_addr,hv]) a (by simp only [put_size]; omega) ?_
        (reload hg (by simp only [put_addr,hv]) c (by simp only [put_size]; omega) ?_
        (save hg (by simp only [put_addr,hv]) (by simp only [put_writable,hw]) d8 (by simp only [put_size]; omega) ?_))))
      · rw [miss _ _ _ _ (by omega), hit _ _ _ (by rw [put_size]; omega)]
      · rw [miss _ _ _ _ (by omega), miss _ _ _ _ (by omega), miss _ _ _ _ (by omega),
          hit _ _ _ (by omega)]
      · rw [miss _ _ _ _ (by omega), hit _ _ _ (by simp only [put_size]; omega)]; rfl
      · simp only [argA, argB, Shape.byReg, Bool.false_eq_true, ↓reduceIte, hd]; rfl

open ZellicX86 Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64HostOracle Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64Rel Trjitt.Backend.X64StoreFaultGuest

def translate (base : Addr) (ws : Words) : List Write :=
  ws.map fun w => (Addr.add base w.1, w.2.toBitVec)

def Fits (m : GuestMem) (ws : Words) : Prop :=
  ∀ w ∈ ws, w.1 + 8 ≤ m.stack.data.size

private theorem separated {sp code : HostSpan} {k j : Nat}
    (hs : sp.canonicalLa48) (hc : code.canonicalLa48) (hd : sp.disjoint code)
    (hk : k < code.len) (hj : j < sp.len) : Addr.add code.base k ≠ Addr.add sp.base j := by
  intro h
  unfold HostSpan.canonicalLa48 la48UserLimit at hs hc
  have e := congrArg BitVec.toNat h
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  rcases hd with h | h <;> omega

variable {p : Profile} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {ver : Version} {cfg : AgaveConfig} {top : Nat} {st : PackedIrState} {s : State}
  {ws : Words} {img : ByteArray} {bs : List Byte}

theorem ready {off : Nat} (hI : MemInv ver cfg p.feat env HL L top st s)
    (hwr : st.vm.mem.stack.writable = true) (fit : Fits st.vm.mem ws)
    (ht : s.cpu.rflags.tf = false)
    (hc : BytesAt p.feat s s.cpu.rip bs) (hr : s.cpu.rip = Addr.add env.code.base off)
    (hl : off + bs.length ≤ env.code.len) :
    Block.Ready p s bs (translate (HL.flatPtr .stack) ws) := by
  refine ⟨ht,hI.inv.proc.ac,hI.env_ok.noalias,hc,?_,?_⟩
  · intro w hw
    obtain ⟨⟨i,x⟩,hi,rfl⟩ := List.mem_map.mp hw
    exact (StoreSite.flat (o := i) (w := .b8) (rid := .stack) hI.mapped hI.env_ok (by decide)
      hwr (fit _ hi) x).perm
  · intro w hw j hj k hk
    obtain ⟨⟨i,x⟩,hi,rfl⟩ := List.mem_map.mp hw
    have S := StoreSite.flat (o := i) (w := .b8) (rid := .stack) hI.mapped hI.env_ok
      (by decide) hwr (fit _ hi) x
    dsimp only
    rw [hr, addr_add_add, addr_add_add]
    have hb : i + 8 ≤ (getRegion st.vm.mem .stack).data.size := S.fits
    exact separated (hI.mapped.owned_canon _ S.owns) hI.env_ok.code_canon
      (hI.mapped.owned_sep _ S.owns).2.2 (by omega) (by dsimp only; omega)

private theorem replace_r10 (v : VmState) (m : GuestMem) :
    ({ v with mem := m } : VmState).getReg 10 = v.getReg 10 := rfl

set_option maxHeartbeats 750000 in
/-- Induct over the physical log. Each ordinary store preserves the loaded
    code image, the host stack header and the guest mapping. -/
theorem commit_inv (hI : MemInv ver cfg p.feat env HL L top st s)
    (hwr : st.vm.mem.stack.writable = true) (fit : Fits st.vm.mem ws)
    (hlen : img.size ≤ env.code.len) (code : CodeBuf.LoadedX64 p.feat s env.code.base img) :
    let t := s.withMem (commitWords (translate (HL.flatPtr .stack) ws) s.proc.mm.mem)
    MemInv ver cfg p.feat env HL L top
      { st with vm := { st.vm with mem := applyWords st.vm.mem ws } } t ∧
      CodeBuf.LoadedX64 p.feat t env.code.base img ∧
      ∀ j, j < env.stack.len → t.proc.mm.mem.readByte (Addr.add env.stack.base j) =
        s.proc.mm.mem.readByte (Addr.add env.stack.base j) := by
  induction ws generalizing s st with
  | nil => exact ⟨hI,code,fun _ _ => rfl⟩
  | cons w xs ih =>
    obtain ⟨i,x⟩ := w
    have S := StoreSite.flat (o := i) (w := .b8) (rid := .stack) hI.mapped hI.env_ok
      (by decide) hwr (fit _ List.mem_cons_self) x
    let t := s.withMem (writeBytes s.proc.mm.mem (Addr.add (HL.flatPtr .stack) i)
      (toBytesLE x.toBitVec 8))
    have hw : WroteIn s t ⟨HL.flatPtr .stack, (getRegion st.vm.mem .stack).data.size⟩ i
        (toBytesLE x.toBitVec 8) :=
      ⟨rfl,rfl,by rw [zellicX86_toBytesLE_length]; exact S.fits⟩
    let st' := { st with vm := { st.vm with mem := putWord st.vm.mem i x } }
    have hn : MemInv ver cfg p.feat env HL L top st' t := by
      unfold st' putWord
      exact hI.stored S.exts S.owns hw (S.done t rfl rfl) rfl rfl hI.inv.proc.ac hI.df
        hI.inv.proc.shstk rfl (replace_r10 _ _) S.lay
    have hf : Fits st'.vm.mem xs := by
      intro v hv
      dsimp only [st']
      rw [put_size]; exact fit v (List.mem_cons_of_mem _ hv)
    obtain ⟨hm,hc,hk⟩ := ih hn ((put_writable st.vm.mem i x).trans hwr) hf (loaded_of_wrote hI.mapped hI.env_ok
      S.owns hw hlen code)
    exact ⟨hm,hc,fun j hj => (hk j hj).trans (hw.other hI.env_ok.noalias
      (hI.mapped.owned_canon _ S.owns) hI.env_ok.stack_canon
      (hI.mapped.owned_sep _ S.owns).2.1 j hj)⟩

#trjitt_verify_axioms words_ok
#trjitt_verify_axioms ready
#trjitt_verify_axioms commit_inv

end Trjitt.Backend.X64FundedMulti3.Native
