-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedMulti3Memory
import Trjitt.Backend.X64FundedMulti3Guards

/-! Relate signed RBP displacements to the caller and callee stack windows. -/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3.Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.FrameGuest
open Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64Adequacy

variable {ir : PackedIrProg} {vm0 : VmState} {st : PackedIrState}

theorem frame_window (hbum : ir.version.manualStackFrameBump = false)
    (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096) (hm : ir.cfg.maxCallDepth = 64)
    (hcov : StackCovers ir.version ir.cfg stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hinv : FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size) (hd : st.vm.frames.size < 63) :
    callFrameBump ir.version ir.cfg = 4096 ∧
    ∃ o, (st.vm.getReg 10).toNat = stackBase.toNat + o ∧ 4096 ≤ o ∧
      o + 4096 ≤ st.vm.mem.stack.data.size ∧ stackBase.toNat + o + 4096 < 2^64 := by
  have hb : callFrameBump ir.version ir.cfg = 4096 := by
    simp [callFrameBump,hbum,hgap,hfs]
  have hf : maxFrameIdx ir.cfg = 63 := by rw [maxFrameIdx,hm]
  obtain ⟨lo,hi,adr⟩ := hcov
  rw [hfs] at lo
  rw [hb,hf,show (4096 : UInt64).toNat = 4096 from rfl] at hi
  have hx : (st.vm.getReg 10).toNat =
      (vm0.getReg 10).toNat + st.vm.frames.size * 4096 := by
    rw [hinv.r10,hb,UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_ofNat',Nat.mod_mul_mod,
      show (4096 : UInt64).toNat = 4096 from rfl, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hb, (st.vm.getReg 10).toNat - stackBase.toNat, by omega, by omega, by omega, by omega⟩

private theorem top_eq {arena : NativeArena} {bias o : Nat} {fp : UInt64}
    (hf : fp.toNat = stackBase.toNat + o) :
    x64HostFrameTop arena bias fp = arena.stackPtr + BitVec.ofNat 64 o - BitVec.ofNat 64 bias := by
  have e : fp.toBitVec = 0x200000000#64 + BitVec.ofNat 64 o := by
    rw [← BitVec.ofNat_add]
    change fp.toBitVec = BitVec.ofNat 64 (stackBase.toNat + o)
    rw [← hf]; change _ = BitVec.ofNat 64 fp.toBitVec.toNat; simp
  unfold x64HostFrameTop
  rw [e,BitVec.add_comm 0x200000000#64,BitVec.add_sub_cancel]

private theorem dst {base : Addr} {bias o : Nat} {g : Gprs}
    (hb : bias ≤ 3968) (ho : 4096 ≤ o)
    (ht : g.rbp = base + BitVec.ofNat 64 o - BitVec.ofNat 64 bias)
    (n : Int) (hn : -4096 ≤ n ∧ n ≤ 4088) :
    g.rbp + (Int32.ofInt bias + Int32.ofInt n).toBitVec.signExtend 64 =
      Addr.add base ((o : Int) + n).toNat := by
  rw [ht, ← Int32.ofInt_add, sext_ofInt _ (by omega), BitVec.ofInt_add,
    BitVec.ofInt_natCast, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]
  unfold Addr.add
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast,
    Int.toNat_of_nonneg (by omega)]

private theorem ea_eq {a : UInt64} {o : Int16} {i : Nat}
    (h : (a.toNat : Int) + o.toInt = (i : Int)) (hi : i < 2^64) :
    (ea a o).toNat = i := by
  change (a.toBitVec + BitVec.ofInt 64 o.toInt).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  change (a.toNat + _) % _ = _
  omega

private theorem ptr_eq {a fp : UInt64} {d : Int32} {o : Nat}
    (ha : a.toBitVec = fp.toBitVec + d.toBitVec.signExtend 64)
    (hf : fp.toNat = stackBase.toNat + o) (ho : 4096 ≤ o)
    (hd : -4096 ≤ d.toInt ∧ d.toInt ≤ -16) :
    a.toNat = stackBase.toNat + ((o : Int) + d.toInt).toNat := by
  have ht := fp.toNat_lt
  change a.toBitVec.toNat = _
  rw [ha, ← BitVec.ofInt_toInt (x := d.toBitVec.signExtend 64),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toNat_add, BitVec.toNat_ofInt]
  change (fp.toNat + (d.toInt % _).toNat) % _ = _
  omega

private theorem shape_range (q : Shape) :
    -4096 ≤ q.first.toInt ∧ q.first.toInt ≤ -16 ∧
    -4096 ≤ q.second.toInt ∧ q.second.toInt ≤ -8 ∧
    (q.first.toInt + 8 ≤ q.second.toInt ∨ q.second.toInt + 8 ≤ q.first.toInt) ∧
    (q = .spill → q.second.toInt ≤ -16) := by
  cases q with
  | regs b w => cases b <;> cases w <;> decide
  | ptr b t => cases b <;> cases t <;> decide
  | spill => decide

set_option maxHeartbeats 700000 in
/-- When the runtime guards have succeeded, every physical store is in the
    mapped stack. The two output words end before either callee spill. -/
theorem window {r : Regs} {q : Shape} {m : GuestMem} {cfg : AgaveConfig} {bias o : Nat}
    {d : Int32} {fp : UInt64} {g : Gprs} {arena : NativeArena}
    (hg : cfg.enableStackFrameGaps = false)
    (hv : m.stack.vaddr = stackBase) (hw : m.stack.writable = true)
    (hb : bias ≤ 3968) (hf : fp.toNat = stackBase.toNat + o) (ho : 4096 ≤ o)
    (hs : o + 4096 ≤ m.stack.data.size) (hl : stackBase.toNat + o + 4096 < 2^64)
    (h10 : r.r10 = fp + 4096) (ht : g.rbp = x64HostFrameTop arena bias fp)
    (hd : q.byReg = false → -4096 ≤ d.toInt ∧ d.toInt ≤ -16)
    (hp : q.byReg = false → r.r1.toBitVec = fp.toBitVec + d.toBitVec.signExtend 64) :
    ∃ ws, Fits m ws ∧ MemoryOK cfg r (route q r).events m (applyWords m ws) ∧
      log q (Int32.ofInt bias) d g r = translate arena.stackPtr ws := by
  let i := ((o : Int) + (4096 + q.first.toInt)).toNat
  let j := ((o : Int) + (4096 + q.second.toInt)).toNat
  let k := ((o : Int) + 4088).toNat
  let u := ((o : Int) + d.toInt).toNat
  obtain ⟨fa,fb,sa,sb,ij,jk⟩ := shape_range q
  have hi : i + 8 ≤ k := by unfold i k; omega
  have hj : j + 8 ≤ m.stack.data.size := by unfold j; omega
  have hk : k + 8 ≤ m.stack.data.size := by unfold k; omega
  have hu : q.byReg = false → u + 16 ≤ i := by
    intro h; specialize hd h; unfold i u; omega
  refine ⟨words q r i j k u, ?_, ?_, ?_⟩
  · intro w h
    cases q with
    | regs =>
      simp only [words, List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> dsimp only <;> omega
    | ptr =>
      specialize hu rfl
      simp only [words, List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    | spill =>
      specialize hu rfl
      simp only [words, List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · have h10n : r.r10.toNat = stackBase.toNat + o + 4096 := by
      rw [h10,UInt64.toNat_add,hf,show (4096 : UInt64).toNat = 4096 from rfl,
        Nat.mod_eq_of_lt hl]
    refine words_ok hg hv hw (ea_eq ?_ ?_) (ea_eq ?_ ?_) (ea_eq ?_ ?_) ?_ ?_ hi ?_ hj hk
    · unfold i; omega
    · unfold i; omega
    · unfold j; omega
    · unfold j; omega
    · rw [show (-8 : Int16).toInt = -8 from rfl]; unfold k; omega
    · unfold k; omega
    · intro h
      have he : r.r1.toNat = stackBase.toNat + u := ptr_eq (hp h) hf ho (hd h)
      specialize hu h
      refine ⟨ea_eq ?_ (by omega),ea_eq ?_ (by omega),hu⟩
      · rw [show (0 : Int16).toInt = 0 from rfl]; omega
      · rw [show (8 : Int16).toInt = 8 from rfl]; omega
    · unfold i j; omega
    · intro h; specialize jk h; unfold j k; omega
  · have dest := dst hb ho (ht.trans (top_eq hf))
    have da := dest (4096 + q.first.toInt) (by omega)
    have db := dest (4096 + q.second.toInt) (by omega)
    have dc := dest 4088 (by decide)
    have out (h : q.byReg = false) :
        g.rbp + (Int32.ofInt bias + d).toBitVec.signExtend 64 = Addr.add arena.stackPtr u ∧
        g.rbp + (Int32.ofInt bias + d + 8).toBitVec.signExtend 64 = Addr.add arena.stackPtr (u+8) := by
      specialize hd h
      have e1 := dest d.toInt (by omega)
      have e2 := dest (d.toInt + 8) (by omega)
      rw [Int32.ofInt_toInt] at e1
      rw [Int32.ofInt_add, Int32.ofInt_toInt, ← Int32.add_assoc,
        show ((o : Int) + (d.toInt + 8)).toNat = u + 8 by unfold u; omega] at e2
      exact ⟨e1,e2⟩
    obtain ⟨el,eh⟩ := path_words q r
    unfold log words
    dsimp only
    rw [da,db,el,eh]
    cases q with
    | regs => rfl
    | ptr => obtain ⟨e1,e2⟩ := out rfl; rw [e1,e2]; rfl
    | spill =>
      obtain ⟨e1,e2⟩ := out rfl
      change g.rbp + (Int32.ofInt bias + 4088).toBitVec.signExtend 64 = _ at dc
      rw [e1,e2,dc]; rfl

#trjitt_verify_axioms window
end Trjitt.Backend.X64FundedMulti3.Native
