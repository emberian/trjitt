-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedMulti3
import Trjitt.Backend.Arm64MemCallSim
import Trjitt.Backend.Arm64FrameSlot

/-!
# The shared `__multi3` routine of the ARM64 images

A direct call of a certified multiply body goes to a routine shared by all sites of an island with the same callee and result
displacement (`Arm64MemCall.multi3Words`). `Arm64FundedMulti3` proves the guards and the multiply over the symbolic machine. Here
they run in front of a `RET`, their stores are the stores of the guest's body, and `multi3_slot_linked` gives a site the same
three outcomes as a memory wrapper: answered with the guest behind its callee, refused with both at the callee, or too deep.
-/

set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedStub
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Arm64Cold hiding Regs
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64MemCall Trjitt.Backend.Arm64MemCallSim
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64BlockRun (Took GPath)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr)
open Trjitt.Backend.FrameGuest (stackBase store_stack)
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Decompile Trjitt.Decompile.Summary X64FundedMulti3 Arm64Funded Arm64FundedMulti3

/-! ## A block in front of `RET` -/

/-- The words of a block in a shared routine: a leaf returns, a failed test leaves for the word behind the block. -/
def routine (rest : Nat) : Block → List Word
  | .done => [encodeRet 30#5]
  | .seq xs k => xs.map I.op ++ routine rest k
  | .reject c k => encodeBcond c (BitVec.ofNat 19 (1 + k.size + rest)) :: routine rest k
  | .fork c l r => encodeBcond c (BitVec.ofNat 19 (1 + l.size)) :: (routine (r.size + rest) l ++ routine rest r)

theorem routine_length (p : Block) (rest : Nat) : (routine rest p).length = p.size := by
  induction p generalizing rest <;> simp only [routine, Block.size, List.length_append, List.length_cons,
    List.length_nil, List.length_map, *] <;> omega

variable {base : V} {img : ByteArray} {i : Nat} {z : Sy} {t : ArmState}

/-- **Running a routine.** A leaf stops in front of its `RET`. -/
theorem routine_run (p : Block) {rest : Nat} (range : p.size + rest < 2 ^ 18)
    (code : Placed base img i (routine rest p)) (o : On base img i z t) (v : p.valid z) :
    Go t (fun u => if (p.eval z).1 = true then ∃ j, On base img j (p.eval z).2 u ∧ WordIs base img j (encodeRet 30#5)
      else On base img (i + p.size + rest) (p.eval z).2 u) := by
  induction p generalizing i z t rest with
  | done =>
    simp only [Block.eval, ↓reduceIte]
    exact .refl ⟨i, o, code.1⟩
  | seq xs k ih =>
    have h := split_at (a := xs.map I.op) (b := routine rest k) code
    rw [List.length_map] at h
    have hw := h.1
    unfold Placed at hw
    rw [List.map_map] at hw
    simp only [Block.size, Block.eval, ← Nat.add_assoc] at range ⊢
    exact (o.run xs hw v.1).trans fun _ u => ih (by omega) h.2 u v.2
  | reject c k ih =>
    simp only [Block.size] at range
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp v.1
    have step := o.skip (c := c) (n := 1 + k.size + rest) (by omega) code.1 hb
    cases b <;> simp only [Block.eval, hb, Block.size, Bool.false_eq_true, Option.some.injEq, ↓reduceIte] at step ⊢
    · rw [← Nat.add_assoc i 1]
      exact step.trans fun _ u => ih (by omega) code.2 u (v.2 hb)
    · rw [show i + (1 + k.size) + rest = i + (1 + k.size + rest) by omega]
      exact step
  | fork c l r il ir =>
    simp only [Block.size] at range
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp v.1
    have step := o.skip (c := c) (n := 1 + l.size) (by omega) code.1 hb
    have h := split_at (i := i + 1) (a := routine (r.size + rest) l) (b := routine rest r) code.2
    rw [routine_length] at h
    have hv := v.2
    cases b <;> simp only [Block.eval, hb, Block.size, Bool.false_eq_true, Option.some.injEq, ↓reduceIte] at step hv ⊢
    · rw [show i + (1 + l.size + r.size) + rest = i + 1 + l.size + (r.size + rest) by omega]
      exact step.trans fun _ u => il (by omega) h.1 u hv
    · rw [← Nat.add_assoc] at step
      rw [show i + (1 + l.size + r.size) = i + 1 + l.size + r.size by omega]
      exact step.trans fun _ u => ir (by omega) h.2 u hv

/-- The emitted words are the routine of the proved block. -/
theorem multi3Words_eq (q : Shape) (off : Nat) : multi3Words q off = routine 0 (code q off) := by
  cases q with
  | ptr b t => cases t <;> rfl
  | regs b w => cases w <;> rfl
  | spill => rfl

theorem placed_words {b cb : CodeBuf} {offs : Array UInt32} (ws : List Word)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (he : CodeBufExtends (b.emitArm64Words ws) cb) :
    Placed base (applyArm64Fixups cb offs) i ws := by
  have e : ∀ (l : List Word) (a : CodeBuf), a.emitArm64Words l = l.foldl CodeBuf.emitArm64Word a := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih => intro a; exact ih _
  exact words_placed hw hz (e ws b ▸ he)

#trjitt_verify_axioms routine_run
#trjitt_verify_axioms multi3Words_eq

/-! ## The stores -/

/-- One store: eight bytes of the guest's stack, at their host address. The native stack is untouched. -/
theorem store_one {ver : Version} {env : HostEnv} {L : HostLayout} {T n : Nat} (hwf : EnvWf env) (hlo : env.stack.base.toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) {m : GuestMem} {t t1 : ArmState} (hM : HostMem ver env L m T t) (hw : m.stack.writable = true)
    (hn : n + 8 ≤ m.stack.data.size) (x : UInt64)
    (h1 : t1.mem = (write_mem_bytes MemWidth.b8.bytes.toNat (L.flatPtr .stack + BitVec.ofNat 64 n) (setWidth (MemWidth.b8.bytes.toNat * 8) x.toBitVec) t).mem) :
    HostMem ver env L (Native.putWord m n x) T t1 ∧ ExtMemLayoutEq m (Native.putWord m n x) ∧
      ∀ a : V, env.stack.base.toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len → t1.mem a = t.mem a := by
  have hv : m.stack.vaddr = stackBase := hM.mapped.flat_vaddr .stack (by decide)
  have hc := hM.mapped.owned_canon _ (.flat .stack)
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  dsimp only [getRegion] at hc
  have hsb : stackBase.toNat = 0x200000000 := rfl
  obtain ⟨v, hvn⟩ : ∃ v : UInt64, v.toNat = m.stack.vaddr.toNat + n := by
    refine ⟨UInt64.ofNat (m.stack.vaddr.toNat + n), ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    rw [hv, hsb]
    omega
  have ho : m.stack.offsetOf v MemWidth.b8.bytes = some n := by
    refine X64StoreFaultGuest.offsetOf_eq_some_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · rw [hvn, Nat.add_sub_cancel_left]; exact hn
    · rw [hvn, Nat.add_sub_cancel_left]
  have hin := X64StoreFaultGuest.offsetOf_eq_some_iff.mp ho
  have to : WritesTo L m v .b8 (L.flatPtr .stack + BitVec.ofNat 64 n) := by
    refine .flat .stack (by decide) hw hin.1 ?_ fun cfg y hg => ?_
    · rw [hin.2]; rfl
    · rw [store_stack hg hw ho, hin.2]; rfl
  have hg : ({ (default : AgaveConfig) with enableStackFrameGaps := false } : AgaveConfig).enableStackFrameGaps = false := rfl
  obtain ⟨m1, hst, S⟩ := mapped_store (t := t1) hM.mapped hwf to x hg h1
  rw [store_stack hg hw ho] at hst
  have e : m1 = Native.putWord m n x := (Option.some.inj hst).symm
  rw [e] at S
  refine ⟨hM.stored hwf hlo hhi S, S.layout, fun a h1 h2 => S.mem a fun sp hsp => ?_⟩
  have hd := (hM.mapped.owned_sep sp hsp).2
  unfold HostSpan.disjoint at hd
  omega

attribute [local irreducible] Native.putWord

/-- **The routine's stores are the guest's.** `P` is the host address of byte `k` of the guest's stack. -/
theorem commit_host {ver : Version} {env : HostEnv} {L : HostLayout} {T k : Nat} {P : V} (hwf : EnvWf env) (hlo : env.stack.base.toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) (hP : P = L.flatPtr .stack + BitVec.ofNat 64 k) (xs : Native.Words) :
    ∀ (m : GuestMem) (t : ArmState), HostMem ver env L m T t → m.stack.writable = true →
      (∀ x ∈ xs, k + x.1 + 8 ≤ m.stack.data.size) → ∀ u : ArmState, u.mem = commit P t.mem xs →
      HostMem ver env L (Native.applyWords m (xs.map fun w => (k + w.1, w.2))) T u ∧
        ExtMemLayoutEq m (Native.applyWords m (xs.map fun w => (k + w.1, w.2))) ∧
        ∀ a : V, env.stack.base.toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len → u.mem a = t.mem a := by
  induction xs with
  | nil => exact fun m t hM _ _ u hu => ⟨hM.congr hwf hu, extMemLayoutEq_refl _, fun a _ _ => congrFun hu a⟩
  | cons w xs ih =>
    obtain ⟨n, x⟩ := w
    intro m t hM hw hs u hu
    obtain ⟨t1, h1⟩ : ∃ t1, t1 = write_mem_bytes MemWidth.b8.bytes.toNat (L.flatPtr .stack + BitVec.ofNat 64 (k + n))
      (setWidth (MemWidth.b8.bytes.toNat * 8) x.toBitVec) t := ⟨_, rfl⟩
    obtain ⟨M1, l1, a1⟩ := store_one (t1 := t1) hwf hlo hhi hM hw (hs (n, x) (List.mem_cons_self ..)) x (by rw [h1])
    have e1 : t1.mem = Memory.write_bytes 8 (P + BitVec.ofNat 64 n) x.toBitVec t.mem := by
      rw [h1, hP, BitVec.add_assoc, ← BitVec.ofNat_add, Memory.write_mem_bytes_eq_mem_write_bytes]
      show Memory.write_bytes 8 _ (setWidth 64 x.toBitVec) _ = _
      rw [BitVec.setWidth_eq]
    have hu' : u.mem = commit P (Memory.write_bytes 8 (P + BitVec.ofNat 64 n) x.toBitVec t.mem) xs := hu
    rw [← e1] at hu'
    obtain ⟨b1, b2, b3⟩ := ih _ t1 M1 ((Native.put_writable m (k + n) x).trans hw)
      (fun y hy => by rw [Native.put_size]; exact hs y (List.mem_cons_of_mem _ hy)) u hu'
    have ea : Native.applyWords m (((n, x) :: xs).map fun w => (k + w.1, w.2)) = Native.applyWords (Native.putWord m (k + n) x) (xs.map fun w => (k + w.1, w.2)) := by
      rw [List.map_cons, Native.applyWords]
    rw [ea]
    exact ⟨b1, extMemLayoutEq_trans l1 b2, fun a h1 h2 => (b3 a h1 h2).trans (a1 a h1 h2)⟩

/-- What the final registers and memory say, one field at a time. -/
theorem view_facts {q : Shape} {off : Nat} {z y : Sy} {R0 : Regs} (h : view y = result q off z R0) :
    y.M = commit (z.G 20#5) z.M (log q off R0) ∧ y.G 12#5 = z.G 12#5 - BitVec.ofNat 64 (debit q (argA q R0) (argB q R0)) ∧
      y.G 1#5 = ((route q R0).result.regs R0).r0.toBitVec ∧ y.G 2#5 = ((route q R0).result.regs R0).r1.toBitVec ∧
      y.G 3#5 = ((route q R0).result.regs R0).r2.toBitVec ∧ y.G 4#5 = ((route q R0).result.regs R0).r3.toBitVec ∧
      y.G 5#5 = ((route q R0).result.regs R0).r4.toBitVec ∧ y.G 6#5 = ((route q R0).result.regs R0).r5.toBitVec := by
  unfold result tuple view at h
  injection h with a0 a1 a2 a3 a4 a5 a6 a7
  exact ⟨a7, a6, a0, a1, a2, a3, a4, a5⟩

#trjitt_verify_axioms store_one
#trjitt_verify_axioms commit_host

theorem stackLog_eq (o : Nat) (q : Shape) (off : Nat) (r : Regs) : stackLog o q off r = (log q off r).map fun w => (o + w.1, w.2) := by
  cases q <;> rfl

/-- Every store of the routine lies in the two frames at its base. -/
theorem log_bound (q : Shape) {off : Nat} (r : Regs) (ho : off ≤ 510) : ∀ x ∈ log q off r, x.1 + 8 ≤ 8192 := by
  obtain ⟨-, g2, g3, -, -, -, -⟩ := geometry q
  intro x hx
  cases q <;> simp only [log, Native.words, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    (rcases hx with rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> omega

/-! ## The guest behind its callee -/

section Resume
variable {ir : PackedIrProg} {st : PackedIrState}

/-- The guest behind the call: the callee has popped its frame. -/
theorem back_facts (tgt n : Nat) (R : Regs) (m : GuestMem) (hsize : 11 ≤ st.vm.regs.size) :
    let v := backToCaller (called ir st tgt).vm n R m
    v.pc = st.vm.pc + 1 ∧ v.frames = st.vm.frames ∧ v.regs.size = st.vm.regs.size ∧ v.mem = m ∧
      v.cu = st.vm.cu - 1 - Int64.ofInt n ∧ HostSide.of v = HostSide.of st.vm ∧
      (∀ j : Fin 11, v.getReg j.val.toUInt8 = match j.val with
        | 0 => R.r0 | 1 => R.r1 | 2 => R.r2 | 3 => R.r3 | 4 => R.r4 | 5 => R.r5 | 6 => st.vm.getReg 6 | 7 => st.vm.getReg 7
        | 8 => st.vm.getReg 8 | 9 => st.vm.getReg 9 | _ => st.vm.getReg 10) := by
  have fr : (called ir st tgt).vm.frames.back! = callerFrame st (st.vm.pc + 1) := by
    show (st.vm.frames.push _).back! = _
    exact Array.back!_push ..
  have fp : (called ir st tgt).vm.frames.pop = st.vm.frames := by
    show (st.vm.frames.push _).pop = _
    exact Array.pop_push ..
  refine ⟨?_, fp, ?_, rfl, rfl, rfl, fun j => ?_⟩
  · show ((called ir st tgt).vm.frames.back!).returnPc = _
    rw [fr]; rfl
  · have hs : (called ir st tgt).vm.regs.size = st.vm.regs.size := called_size _ _
    show (Regs.arr _ ++ (called ir st tgt).vm.regs.extract 11 (called ir st tgt).vm.regs.size).size = _
    rw [Array.size_append, Array.size_extract, hs, Nat.min_self]
    show 11 + _ = _
    omega
  · have hj : ∀ j : Fin 11, j.val.toUInt8.toNat = j.val := by decide
    have e : (backToCaller (called ir st tgt).vm n R m).regs = withTail (((((R.set 6 (st.vm.getReg 6)).set 7 (st.vm.getReg 7)).set 8
        (st.vm.getReg 8)).set 9 (st.vm.getReg 9)).set 10 (st.vm.getReg 10)) (called ir st tgt).vm := by
      show Regs.arr ((((((R.set 6 ((called ir st tgt).vm.frames.back!).savedR6).set 7 _).set 8 _).set 9 _).set 10 _)) ++ _ = _
      rw [fr]
      rfl
    show (backToCaller (called ir st tgt).vm n R m).regs[j.val.toUInt8.toNat]! = _
    rw [e, hj j, withTail_get _ _ j.isLt]
    clear e hj fr fp
    generalize st.vm.getReg 6 = a6
    generalize st.vm.getReg 7 = a7
    generalize st.vm.getReg 8 = a8
    generalize st.vm.getReg 9 = a9
    generalize st.vm.getReg 10 = a10
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => rfl

end Resume

/-! ## The site -/

set_option maxHeartbeats 1000000 in
/-- **A direct call of a certified multiply body in the relocated image**, with the callee's frame inside the guest's stack. -/
theorem multi3_slot_linked {ir : PackedIrProg} {arena : NativeArena}
    {env : HostEnv} {sys : SyscallHandler} {fixed : Bool}
    {base fb : BitVec 64} {ret : Stk} {st : PackedIrState} {s : ArmState}
    {b bStub cb : CodeBuf} {offs : Array UInt32}
    {i jStub : Nat} {tgt depthStub stubId calleeBlk : UInt32} {q : Shape} {off : Nat}
    (R : relocOk cb offs = true) (hwf : OperandWf ir) (hfix : fixedFrame4K ir.version ir.cfg = fixed)
    (cert : packedCert ir tgt.toNat q = true) (hcfg : multi3Cfg ir.version ir.cfg = true) (hoff : off ≤ 510)
    (hvalid : (decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) = false)
    (hop : ir.getSlot st.vm.pc = .callImm tgt)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st 1)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (memCallSiteBuf b ir.cfg depthStub stubId) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (wStub : CodeBufFixupsWf bStub) (pStub : bStub.bytes.size = 4 * jStub)
    (oStub : wordOf offs stubId = jStub)
    (xStub : CodeBufExtends (emitArm64MemCallStub bStub calleeBlk (.multi3 tgt q off)) cb)
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (ho : ret.out st.vm.frames.size = false)
    (deep : env.stack.base.toNat + 192 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + depthWords ir.cfg + 2))
    (P : FramePos 4096 st) (Pc : stepPackedIr ir sys st = .cont (called ir st tgt.toNat) → FramePos 4096 (called ir st tgt.toNat)) :
    SiteOutcome base (applyArm64Fixups cb offs) offs ir sys arena env fixed fb ret i tgt depthStub calleeBlk st s := by
  simp only [multi3Cfg, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcfg
  obtain ⟨⟨⟨hbum, hgap⟩, hfs⟩, hmd⟩ := hcfg
  obtain rfl : fixed = true := by rw [← hfix]; unfold fixedFrame4K; rw [hbum, hfs]; rfl
  rcases stub_site (sys := sys) R hvalid hop (by omega) hcu hpc hcold hrel hw hsz ext hat oStub I with T | ⟨hdepth, hg, hwBl, hszBl, u, U⟩
  · exact .inr (.inr T)
  obtain ⟨⟨_, runToU⟩, errU, hatU, spU, lrU, regU, memU⟩ := id U
  obtain ⟨L, hL, hM⟩ := I.mapped
  have hv : st.vm.mem.stack.vaddr = stackBase := hM.mapped.flat_vaddr .stack (by decide)
  have hsr := I.stackRoom
  have htop := I.site.top
  have hfb := fb.isLt
  have hwr := P.writable
  have lo := P.lo
  -- the callee's registers
  have get : ∀ j : UInt8, j ≠ 10 → (called ir st tgt.toNat).vm.getReg j = st.vm.getReg j := fun j hj => vmState_getReg_setReg_ne st.vm 10 j _ hj
  have get10 : (called ir st tgt.toNat).vm.getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg :=
    vmState_getReg_setReg_self st.vm 10 _ (show 10 < st.vm.regs.size by omega)
  have bump : callFrameBump ir.version ir.cfg = 4096 := by unfold callFrameBump; rw [hbum, hgap, hfs]; rfl
  have hi : (st.vm.getReg 10).toNat + 4096 ≤ stackBase.toNat + st.vm.mem.stack.data.size := by
    have h1 : ((called ir st tgt.toNat).vm.getReg 10).toNat ≤ stackBase.toNat + st.vm.mem.stack.data.size := (Pc hg).hi
    have h2 := P.hi
    have hc := hM.mapped.owned_canon _ (.flat .stack)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only [getRegion] at hc
    rw [get10, bump, UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl] at h1
    rw [show stackBase.toNat = 0x200000000 from rfl] at h1 h2 ⊢
    omega
  obtain ⟨rg, erg⟩ : ∃ rg, rg = Regs.ofArray (called ir st tgt.toNat).vm.regs := ⟨_, rfl⟩
  have gu : ∀ j : Fin 11, (here u).G (sbpfGpr j.val) = (st.vm.getReg j.val.toUInt8).toBitVec := fun j => by
    have ne : ∀ k : Fin 11, sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ xTmp2 := by decide
    obtain ⟨n1, n2, n3⟩ := ne j
    exact (regU _ n1 n2 n3).trans (hrel.2.2 j)
  have args : matchesArgs (here u) rg := by
    subst erg
    exact ⟨(gu 1).trans (congrArg _ (get 1 (by decide)).symm), (gu 2).trans (congrArg _ (get 2 (by decide)).symm),
      (gu 3).trans (congrArg _ (get 3 (by decide)).symm), (gu 4).trans (congrArg _ (get 4 (by decide)).symm),
      (gu 5).trans (congrArg _ (get 5 (by decide)).symm)⟩
  have G12 : (here u).G 12#5 = (st.vm.cu - 1).toBitVec :=
    (regU 12#5 (by decide) (by decide) (by decide)).trans (hrel.2.1.trans rfl)
  have G20 : (here u).G 20#5 = r (.GPR xFrameTop) s := regU 20#5 (by decide) (by decide) (by decide)
  -- the routine
  have eBody : CodeBufExtends (bStub.emitArm64Words (multi3Words q off)) cb := body_of_stub R xStub
  have hlen : (multi3Words q off).length = (code q off).size := by rw [multi3Words_eq, routine_length]
  have hrange : (code q off).size + 0 < 2 ^ 18 := by
    rw [← hlen]
    cases q with
    | ptr b t => cases t <;> (show _ < _; simp [multi3Words, multi3Hot, rejectOver, Shape.byReg])
    | regs b w => cases w <;> (show _ < _; simp [multi3Words, multi3Hot, rejectOver, Shape.byReg])
    | spill => show _ < _; simp [multi3Words, multi3Hot, rejectOver, Shape.byReg]
  have M := correct q hoff args
  have run := routine_run (code q off) hrange (multi3Words_eq q off ▸ placed_words (base := base) (offs := offs) _ wStub pStub eBody) (On.start errU hatU) M.1
  obtain ⟨k1, t1, run1, fin⟩ := run
  have post := M.2
  cases hok : ((code q off).eval (here u)).1 with
  | false =>
    simp only [hok, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at fin
    rw [hok] at post
    obtain ⟨-, same, mem⟩ := (show ¬ Good q off (here u) ∧ Preserves (here u) _ from post)
    obtain ⟨_, uEnd, rRef, h1, h2, h3, h4⟩ := stub_refused (tgt := tgt) R hbum hgap hfs hsize hrel hdepth I ho deep hret U
      (Arm64Call.emitWords_wf wStub (multi3Words q off)) (by rw [emitArm64Words_size, pStub, hlen]; omega) xStub fin.at' fin.err
      (fin.mem.trans mem) (fun rn hrn => (fin.gpr rn).trans (same rn fun h => hrn (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h <;> simp [h])))
    exact .inr (.inl ⟨hg, _, uEnd, (runToU.trans run1).trans rRef, h1, h2, h3, h4⟩)
  | true =>
    simp only [hok, ↓reduceIte] at fin
    rw [hok] at post
    obtain ⟨good, seen, same⟩ := (show Good q off (here u) ∧ view _ = result q off (here u) rg ∧
      Same [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16] (here u).G _ from post)
    obtain ⟨j1, on1, ret1⟩ := fin
    obtain ⟨k2, t2, run2, on2⟩ := on1.ret ret1 ((same 30#5 (by decide)).trans lrU)
    generalize ((code q off).eval (here u)).2 = y at seen same on2
    clear on1 ret1
    -- where the frame lies
    obtain ⟨o, hor⟩ : ∃ o, (st.vm.getReg 10).toNat = stackBase.toNat + o + 4096 := ⟨(st.vm.getReg 10).toNat - stackBase.toNat - 4096, by omega⟩
    have hsb : stackBase.toNat = 0x200000000 := rfl
    have r10 : rg.r10 = st.vm.getReg 10 + 4096 := by rw [erg, ← bump]; exact get10
    have hr10 : rg.r10.toNat = stackBase.toNat + o + 8192 := by
      have hc := hM.mapped.owned_canon _ (.flat .stack)
      unfold HostSpan.canonicalLa48 la48UserLimit at hc
      dsimp only [getRegion] at hc
      rw [r10, UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl]
      omega
    have hP : (here u).G 20#5 = L.flatPtr .stack + BitVec.ofNat 64 o := by
      rw [G20, I.inv.top, hL .stack]
      unfold hostFrameTop
      simp only [↓reduceIte]
      show arena.stackPtr + _ - _ = arena.stackPtr + _
      have assoc : ∀ p a c : V, p + a - c = p + (a - c) := fun p a c => by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have h10 : (st.vm.getReg 10).toBitVec.toNat = 0x200000000 + o + 4096 := by rw [← hsb]; exact hor
      have := (st.vm.getReg 10).toNat_lt
      have hlt : 0x200000000 + o + 4096 < 2 ^ 64 := by omega
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, h10, show (0x200000000#64 : V).toNat = 0x200000000 from rfl, BitVec.toNat_ofNat]
      omega
    -- the guest's run
    obtain ⟨paid, -, aim⟩ := good
    have hb : Budget (called ir st tgt.toNat).vm q.bound := by
      show (q.bound : Int) ≤ (st.vm.cu - 1).toInt
      have h : (q.bound : Int) ≤ ((here u).G 12#5).toInt := paid
      rw [G12] at h
      exact h
    have hptr : q.byReg = false → rg.r1.toNat = stackBase.toNat + o + 8 * off := by
      intro hr
      have h : (here u).G 11#5 - (here u).G 2#5 = distance off := aim (by rw [hr]; rfl)
      have a2 : (here u).G 2#5 = rg.r1.toBitVec := args.1
      rw [show (here u).G 11#5 = _ from gu 10, a2] at h
      have h' := congrArg BitVec.toNat h
      unfold distance at h'
      have h10 : (st.vm.getReg 10).toBitVec.toNat = stackBase.toNat + o + 4096 := hor
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show ((10 : Fin 11).val.toUInt8) = 10 from rfl, h10] at h'
      have l1 := rg.r1.toNat_lt
      have e1 : rg.r1.toBitVec.toNat = rg.r1.toNat := rfl
      have l2 := (st.vm.getReg 10).toNat_lt
      rw [e1] at h'
      omega
    have hm := memory (q := q) (cfg := ir.cfg) (m := st.vm.mem) hgap hv hwr hoff (by omega) hr10 hptr
    obtain ⟨seenM, seenC, s0, s1, s2, s3, s4, s5⟩ := view_facts seen
    have path := packedCert_sound hwf cert sys (called ir st tgt.toNat).vm rfl (by show 0 < (st.vm.frames.push _).size; rw [Array.size_push]; omega)
      (Nat.le_trans hsize (Nat.le_of_eq (called_size _ _).symm)) hb (Native.applyWords st.vm.mem (stackLog o q off rg)) (by rw [← erg]; exact hm)
    rw [← erg] at path
    dsimp only at path
    generalize hN : debit q (argA q rg) (argB q rg) = n at path seenC
    generalize (route q rg).result.regs rg = Rr at path s0 s1 s2 s3 s4 s5
    obtain ⟨m', em⟩ : ∃ m', m' = Native.applyWords st.vm.mem (stackLog o q off rg) := ⟨_, rfl⟩
    rw [← em] at path
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := back_facts (ir := ir) (st := st) tgt.toNat n Rr m' hsize
    generalize backToCaller (called ir st tgt.toNat).vm n Rr m' = v at path f1 f2 f3 f4 f5 f6 f7
    let stF := PackedIrState.clearWins v
    have path : GPath ir sys n (called ir st tgt.toNat) stF := path
    -- the host's memory
    have hMu : HostMem ir.version env L st.vm.mem fb.toNat u := by
      have key : ∀ a : V, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → u.mem a = s.mem a := by
        intro a ha
        have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
          have := (r (.GPR 31#5) s).isLt
          rw [BitVec.toNat_sub, show (16#64 : V).toNat = 16 from rfl]; omega
        rw [memU, Memory.write_bytes_eq (by have := (r (.GPR 31#5) s).isLt; omega)]
        by_cases hc : a < r (.GPR 31#5) s - 16#64
        · simp only [hc, ↓reduceIte]
        · have hge : a.toNat ≥ (r (.GPR 31#5) s - 16#64).toNat + 16 := by rw [BitVec.lt_def] at hc; omega
          simp only [hc, ge_iff_le, hge, ↓reduceIte]
      have hcs := I.site.wf.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
      dsimp only at hcs
      refine ⟨hM.mapped.frame (fun sp hsp a h1 h2 => key a ?_) (fun d hd => key _ ?_), hM.tables.congr (fun a h1 _ => key a (.inr (by omega))),
        hM.ready.congr I.site.wf (fun a hx => key a (by have := I.site.wf.ready_apart hx; omega))⟩
      · have hdj := (hM.mapped.owned_sep sp hsp).2
        unfold HostSpan.disjoint at hdj; omega
      · rw [I.site.wf.ctx_add (by omega)]; omega
    obtain ⟨c1, c2, c3⟩ := commit_host (k := o) I.site.wf (Nat.le_trans hsr.1 hsr.2 |> Nat.le_trans (Nat.le_add_right _ _)) htop hP (log q off rg) st.vm.mem u hMu hwr
      (fun x hx => by have := log_bound q rg hoff x hx; omega) t2 (on2.mem.trans seenM)
    rw [← stackLog_eq, ← em] at c1 c2
    -- the pop behind the call
    obtain ⟨t3, stPop, err3, at3, mem3, sp3, lr3, oth3, above3⟩ :=
      memCall_pop_ret hwBl hszBl ext I.spAligned hsr htop memU on2.at'.2 on2.err on2.at'.1
        ((on2.gpr 31#5).trans ((same 31#5 (by decide)).trans spU)) c3
    have g3 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t3 = y.G rn := fun rn h1 h2 => (oth3 rn h1 h2).trans (on2.gpr rn)
    have keep : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → rn ≠ xTmp2 → rn ∉ ([1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16] : List (BitVec 5)) →
        r (.GPR rn) t3 = r (.GPR rn) s := fun rn h1 h2 h3 h4 => (g3 rn h1 h2).trans ((same rn h4).trans (regU rn h2 h1 h3))
    have hbF : Boundary t3 stF 0 := by
      refine ⟨err3, ?_, fun j => ?_⟩
      · have e : BitVec.ofNat 64 n = (Int64.ofInt (n : Int)).toBitVec := (BitVec.ofInt_natCast 64 n).symm
        show _ = v.cu.toBitVec - 0#64
        rw [g3 12#5 (by decide) (by decide), seenC, G12, f5, e]
        exact (BitVec.sub_zero _).symm
      · show _ = (v.getReg j.val.toUInt8).toBitVec
        rw [f7 j]
        match j with
        | ⟨0, _⟩ => exact (g3 1#5 (by decide) (by decide)).trans s0
        | ⟨1, _⟩ => exact (g3 2#5 (by decide) (by decide)).trans s1
        | ⟨2, _⟩ => exact (g3 3#5 (by decide) (by decide)).trans s2
        | ⟨3, _⟩ => exact (g3 4#5 (by decide) (by decide)).trans s3
        | ⟨4, _⟩ => exact (g3 5#5 (by decide) (by decide)).trans s4
        | ⟨5, _⟩ => exact (g3 6#5 (by decide) (by decide)).trans s5
        | ⟨6, _⟩ => exact (keep 7#5 (by decide) (by decide) (by decide) (by decide)).trans (hrel.2.2 6)
        | ⟨7, _⟩ => exact (keep 8#5 (by decide) (by decide) (by decide) (by decide)).trans (hrel.2.2 7)
        | ⟨8, _⟩ => exact (keep 9#5 (by decide) (by decide) (by decide) (by decide)).trans (hrel.2.2 8)
        | ⟨9, _⟩ => exact (keep 10#5 (by decide) (by decide) (by decide) (by decide)).trans (hrel.2.2 9)
        | ⟨10, _⟩ => exact (keep 11#5 (by decide) (by decide) (by decide) (by decide)).trans (hrel.2.2 10)
    have hIF : MemInv ir.version arena env true true fb ret stF t3 :=
      memCall_answered_inv I hL f2 (f7 10) (by show ExtMemLayoutEq _ v.mem; rw [f4]; exact c2)
        (by show HostMem _ _ _ v.mem _ _; rw [f4]; exact c1.congr I.site.wf mem3)
        (fun rn hrn => by
          have cases6 : ∀ x ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)),
              x = 31#5 ∨ x = 30#5 ∨ (x ≠ 31#5 ∧ x ≠ 30#5 ∧ x ≠ xTmp2 ∧
                x ∉ ([1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16] : List (BitVec 5))) := by decide
          rcases cases6 rn hrn with rfl | rfl | ⟨n1, n2, n3, n4⟩
          · exact sp3
          · exact lr3
          · exact keep rn n1 n2 n3 n4) above3
    refine .inl ⟨n, _, called ir st tgt.toNat, stF, t3, .inl ⟨hg, rfl⟩, path, ((runToU.trans run1).trans run2).trans (.succ stPop (.zero _)), f6, ?_,
      f1, f2, f3, rfl, hbF, at3, hIF, above3⟩
    show ExtMemLayoutEq _ v.mem
    rw [f4]; exact c2

#trjitt_verify_axioms back_facts
#trjitt_verify_axioms multi3_slot_linked

end Trjitt.Backend.Arm64FundedStub
