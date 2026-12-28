import Trjitt.Backend.X64CallImage
import Trjitt.Backend.X64RunSlots
import Trjitt.Backend.X64LoadHelperProofs

/-!
# The translation helpers of a compiled program

`compiled_loadsAt` and `compiled_storesAt` require `DriverFits`, disabled frame gaps
and the image bounds. Each helper has its own entry and mapping requirements.
The store result also assumes a host that serves store faults. The driver says where the emitted code lies
(`compiled_translateLoad`, `compiled_translateStore`, `compiled_refresh`). The store helper has one
relocated field, the call of the window-table refresh; `storeTarget_emits` writes the helper as an
item list, so `Emits.at_label` resolves that call. `compiled_imageOk` is everything `run_slots` asks
of the image.
-/

set_option maxRecDepth 100000

namespace Trjitt.Backend.X64CompiledHelpers
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault Trjitt.Backend.X64StoreFaultLayout
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64CallKit Trjitt.Backend.X64ColdOoc
open Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimCall (rawItem rawItems relocs)

/-! ## The store helper as items -/

/-- Encoder bytes of raw buffer bytes. -/
def asBytes (bs : List UInt8) : List Byte := bs.map UInt8.toBitVec

theorem asBytes_map (bs : List UInt8) : (asBytes bs).map byteToU8 = bs := by
  unfold asBytes
  rw [List.map_map]
  conv => rhs; rw [← List.map_id bs]
  exact List.map_congr_left fun x _ => by cases x; rfl

theorem asBytes_length (bs : List UInt8) : (asBytes bs).length = bs.length := by
  unfold asBytes; rw [List.length_map]

/-- The `translateStore` label: the fast path, then the helper up to its refresh call, the call, and
    the rest of the helper. -/
def storeItems (refTgt : UInt32) : List Item :=
  [.ins (asBytes (extFastBytes true)), .ins (asBytes (storeHelperBytes.take 574)), .rel [0xE8#8] refTgt,
    .ins (asBytes (storeHelperBytes.drop 579))]

theorem storeHelperBytes_split :
    storeHelperBytes = storeHelperBytes.take 574 ++ ([0xE8, 0, 0, 0, 0] ++ storeHelperBytes.drop 579) := by
  decide +kernel

theorem storeTarget_emits (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : cfg.enableStackFrameGaps = false) :
    X64OpSimCall.Emits b (emitX64TranslateHelper ver cfg true (emitX64ExtFast true b (frameOffCtx + 16)) (some refTgt))
      (storeItems refTgt) := by
  have hg : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false := by rw [hgap]; rfl
  have he : emitX64ExtFast true b (frameOffCtx + 16) = _ := extFast_eq true b
  have h1 : (emitX64ExtFast true b (frameOffCtx + 16)).bytes = CodeBuf.pushBytes b.bytes (extFastBytes true) := by rw [he]
  have h2 : (emitX64ExtFast true b (frameOffCtx + 16)).fixups = b.fixups := by
    rw [he]; generalize CodeBuf.pushBytes b.bytes (extFastBytes true) = x; rfl
  constructor
  · rw [storeHelper_bytes ver cfg _ refTgt hg, h1, ← CodeBuf.pushBytes_append]
    refine congrArg _ ?_
    show extFastBytes true ++ storeHelperBytes = _
    simp only [rawItems, storeItems, List.flatMap_cons, List.flatMap_nil, rawItem, asBytes_map, List.append_nil]
    conv => lhs; rw [storeHelperBytes_split]
    rfl
  · rw [storeHelper_fixups ver cfg _ refTgt hg, h2, h1, CodeBuf.pushBytes_size, Array.toList_push]
    have l : (storeHelperBytes.take 574).length = 574 := by decide +kernel
    simp only [storeItems, relocs, asBytes_length, l, List.length_cons, List.length_nil, storeHelperCallSlot]

/-- The items in an image place the fast path and the helper, the refresh call resolved. -/
theorem storeAt_of_items {img : ByteArray} {land : UInt32 → Nat} {off : Nat} {refTgt : UInt32}
    (h : ItemsAt img land off (storeItems refTgt)) :
    ExtFastAt true img off ∧
      StoreHelperAt img (off + (extFastBytes true).length)
        (rel32Disp (off + (extFastBytes true).length + 579) (land refTgt)) := by
  have l1 : (storeHelperBytes.take 574).length = 574 := by decide +kernel
  have l2 : (storeHelperBytes.drop 579).length = 57 := by decide +kernel
  simp only [storeItems, ItemsAt, asBytes_map, asBytes_length, l1, List.length_cons, List.length_nil,
    and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_⟩
  generalize off + (extFastBytes true).length = o at h2 h3 h4 ⊢
  have e3 : (([0xE8#8] ++ le32i (rel32Disp (o + 574 + (0 + 1) + 4) (land refTgt))) : List Byte).map byteToU8 =
      [0xE8] ++ CodeBuf.i32LEBytes (rel32Disp (o + 579) (land refTgt)) := by
    rw [List.map_append, le32i_map_byteToU8_eq]; rfl
  rw [e3] at h3
  obtain ⟨c1, c2⟩ := X64StoreFault.sliceAt_append h3
  have hl := storeHelperBytes_length
  have b4 := h4.1
  rw [l2] at b4
  refine ⟨by rw [hl]; omega, fun k hk hs => ?_, c2⟩
  rw [hl] at hk
  unfold storeHelperCallSlot at hs
  rcases Nat.lt_or_ge k 574 with h | h
  · rw [h2.2 k (by rw [l1]; exact h), List.getElem_take]
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · have := c1.2 0 (by decide)
      rw [Nat.add_zero] at this
      rw [this]
      exact (by decide +kernel : (0xE8 : UInt8) = storeHelperBytes[574]'(by decide +kernel))
    · obtain ⟨j, rfl⟩ : ∃ j, k = 579 + j := ⟨k - 579, by omega⟩
      have := h4.2 j (by rw [l2]; omega)
      rw [show o + (579 + j) = o + 574 + (0 + 1) + 4 + j by omega, this, List.getElem_drop]

/-- The `translateLoad` label: the fast path, then the helper up to its refresh call, the call, and
    the rest of the helper. -/
def loadItems (lower : Bool) (refTgt : UInt32) : List Item :=
  let cOff := loadExtOff lower + 480
  [.ins (asBytes (extFastBytes false)), .ins (asBytes ((loadHelperBytes lower).take cOff)),
    .rel [0xE8#8] refTgt, .ins (asBytes ((loadHelperBytes lower).drop (cOff + 5)))]

theorem loadHelperBytes_split (lower : Bool) :
    loadHelperBytes lower =
      (loadHelperBytes lower).take (loadExtOff lower + 480) ++
        ([0xE8, 0, 0, 0, 0] ++ (loadHelperBytes lower).drop (loadExtOff lower + 485)) := by
  cases lower <;> decide +kernel

theorem loadTarget_emits (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : cfg.enableStackFrameGaps = false) :
    X64OpSimCall.Emits b
      (emitX64TranslateHelper ver cfg false (emitX64ExtFast false b (frameOffCtx + 16)) (some refTgt))
      (loadItems ver.lowerRodataVaddr refTgt) := by
  have he : emitX64ExtFast false b (frameOffCtx + 16) = _ := extFast_eq false b
  have h1 : (emitX64ExtFast false b (frameOffCtx + 16)).bytes =
      CodeBuf.pushBytes b.bytes (extFastBytes false) := by rw [he]
  have h2 : (emitX64ExtFast false b (frameOffCtx + 16)).fixups = b.fixups := by
    rw [he]; generalize CodeBuf.pushBytes b.bytes (extFastBytes false) = x; rfl
  constructor
  · rw [loadHelper_bytes ver cfg _ refTgt hgap, h1, ← CodeBuf.pushBytes_append]
    refine congrArg _ ?_
    show extFastBytes false ++ loadHelperBytes ver.lowerRodataVaddr = _
    simp only [rawItems, loadItems, List.flatMap_cons, List.flatMap_nil, rawItem, asBytes_map,
      List.append_nil]
    conv => lhs; rw [loadHelperBytes_split ver.lowerRodataVaddr]
    rfl
  · rw [loadHelper_fixups ver cfg _ refTgt hgap, h2, h1, CodeBuf.pushBytes_size, Array.toList_push]
    have l : ((loadHelperBytes ver.lowerRodataVaddr).take
        (loadExtOff ver.lowerRodataVaddr + 480)).length =
        loadExtOff ver.lowerRodataVaddr + 480 := by
      cases ver.lowerRodataVaddr <;> decide +kernel
    simp only [loadItems, relocs, asBytes_length, l, List.length_cons, List.length_nil,
      loadHelperCallSlot]
    rw [show b.bytes.size + (extFastBytes false).length +
        (loadExtOff ver.lowerRodataVaddr + 480) + (0 + 1) =
      b.bytes.size + (extFastBytes false).length +
        (loadExtOff ver.lowerRodataVaddr + 481) by omega]

/-- The items in an image place the fast path and the load helper, the refresh call resolved. -/
theorem loadAt_of_items {lower : Bool} {img : ByteArray} {land : UInt32 → Nat} {off : Nat}
    {refTgt : UInt32} (h : ItemsAt img land off (loadItems lower refTgt)) :
    LoadTargetAt lower img off
      (rel32Disp (off + (extFastBytes false).length + (loadExtOff lower + 485)) (land refTgt)) := by
  have l1 : ((loadHelperBytes lower).take (loadExtOff lower + 480)).length =
      loadExtOff lower + 480 := by cases lower <;> decide +kernel
  have l2 : ((loadHelperBytes lower).drop (loadExtOff lower + 485)).length = 57 := by
    cases lower <;> decide +kernel
  simp only [loadItems, ItemsAt, asBytes_map, asBytes_length, l1, List.length_cons,
    List.length_nil, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_⟩
  generalize off + (extFastBytes false).length = o at h2 h3 h4 ⊢
  have e3 : (([0xE8#8] ++ le32i
      (rel32Disp (o + (loadExtOff lower + 480) + (0 + 1) + 4) (land refTgt))) : List Byte).map
      byteToU8 =
      [0xE8] ++ CodeBuf.i32LEBytes (rel32Disp (o + (loadExtOff lower + 485)) (land refTgt)) := by
    rw [List.map_append, le32i_map_byteToU8_eq]
    rw [show o + (loadExtOff lower + 480) + (0 + 1) + 4 = o + (loadExtOff lower + 485) by omega]
    rfl
  rw [e3] at h3
  obtain ⟨c1, c2⟩ := X64StoreFault.sliceAt_append h3
  have hl := loadHelperBytes_length lower
  have b4 := h4.1
  rw [l2] at b4
  refine ⟨by rw [hl]; omega, fun k hk hs => ?_, c2⟩
  rw [hl] at hk
  unfold loadHelperCallSlot at hs
  rcases Nat.lt_or_ge k (loadExtOff lower + 480) with h | h
  · rw [h2.2 k (by rw [l1]; exact h), List.getElem_take]
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · have := c1.2 0 (by decide)
      rw [Nat.add_zero] at this
      rw [this]
      cases lower
      · exact (by decide +kernel : (0xE8 : UInt8) = (loadHelperBytes false)[loadExtOff false + 480]'(by decide +kernel))
      · exact (by decide +kernel : (0xE8 : UInt8) = (loadHelperBytes true)[loadExtOff true + 480]'(by decide +kernel))
    · obtain ⟨j, rfl⟩ : ∃ j, k = loadExtOff lower + 485 + j := ⟨k - (loadExtOff lower + 485), by omega⟩
      have := h4.2 j (by rw [l2]; omega)
      rw [show o + (loadExtOff lower + 485 + j) =
        o + (loadExtOff lower + 480) + (0 + 1) + 4 + j by omega, this, List.getElem_drop]

/-! ## Both labels, for every entry state -/

/-- A call that returns after the fast path fell through returns to the caller of the label. -/
theorem returned_of_fall {feat : Features} {env : HostEnv} {hi top off' : Nat} {width : Nat} {s s1 s' : State}
    {res : BitVec 64} (h : FastFall env hi off' s s1) (hE : Entry feat env s hi width)
    (hR : Returned feat env hi top s1 res s') : Returned feat env hi top s res s' := by
  have henv := hE.env
  have htop := hE.top
  have hret : rd64 s1.proc.mm.mem (Addr.add env.stack.base hi) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base hi) :=
    h.frame.rd64 (fastW_above henv (Nat.le_refl _) (by omega))
  have hc := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hc
  dsimp only at hc
  have htr : env.tramp s1.proc.mm.mem = env.tramp s.proc.mm.mem := by
    refine h.frame.rd64 fun i hi' => ?_
    have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
      span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 0xB0 + i ≤ 0x918; omega)
    rw [addr_add_add]
    unfold FastW StackBelow
    omega
  exact
    { rip := hR.rip.trans hret
      rax := hR.rax
      rsp := hR.rsp
      keep := by have := hR.keep; rwa [h.gpr] at this
      xmm5 := hR.xmm5.trans (xmmLo_of_vec h.vec 5)
      xmm6 := hR.xmm6.trans (xmmLo_of_vec h.vec 6)
      tf := hR.tf
      ac := hR.ac
      df := hR.df
      pkru := hR.pkru.trans h.pkru
      shstk := hR.shstk
      env_ok := hR.env_ok
      tramp := fun ht => hR.tramp (TrampOk.of_eq htr ht)
      regs := (regsKept_of_read henv fun a h1 h2 => h.frame.read a (by unfold FastW StackBelow; omega)).trans hR.regs
      code := fun i hi' => by
        have hn := fastW_other (hi := hi) henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
          (HostSpan.disjoint_symm henv.ctx_code) (o := i) (n := 1) (by omega) (by omega) 0 (by omega)
        rw [addr_add_zero] at hn
        obtain ⟨k1, k2⟩ := hR.code i hi'
        exact ⟨k1.trans (h.frame.read _ hn), fun f p c => (k2 f p c).trans (h.frame.check f p c _)⟩
      frames := fun a h1 h2 h3 => (hR.frames a h1 h2 h3).trans (h.frame.read a (by
        unfold FastW StackBelow; omega)) }

/-- The callback conditions survive the fast path. -/
theorem callbackReady_of_fall {feat : Features} {env : HostEnv} {hi top off' width : Nat} {s s1 : State}
    (h : FastFall env hi off' s s1) (hE : Entry feat env s hi width) (hR : CallbackReady feat env hi top s) :
    CallbackReady feat env hi top s1 := by
  have henv := hE.env
  have h1 := hR.below
  have h2 := hR.room
  have hc := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hc
  dsimp only at hc
  refine ⟨hR.align, h1, h2, ?_, TrampOk.of_eq (h.frame.rd64 fun i hi' => ?_) hR.tramp⟩
  · rw [← hR.entryRsp]
    exact h.frame.rd64 (fastW_above henv (by omega) (by have := hE.top; omega))
  · have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
      span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 0xB0 + i ≤ 0x918; omega)
    rw [addr_add_add]
    unfold FastW StackBelow
    omega

/-- **The `translateLoad` label** wherever its code and the refresh helper lie. -/
theorem loadsAt_of_placed {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop}
    {H : HostCallContract ver a.profile env sys P} {cfg : AgaveConfig} {img : ByteArray} {T R : Nat}
    {bRef : CodeBuf} (hcfg : cfg.enableStackFrameGaps = false) (hlen : img.size ≤ env.code.len)
    (hsz : img.size < 2 ^ 31)
    (hat : LoadTargetAt ver.lowerRodataVaddr img T
      (rel32Disp (T + (extFastBytes false).length + (loadExtOff ver.lowerRodataVaddr + 485)) R))
    (hR : R < img.size)
    (hem : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi frameOffRoWinTbl
      frameOffWrWinTbl rsi)) img R) : LoadsAt a H cfg img T := by
  refine ⟨hcfg, ?_, ?_⟩
  · intro HL m s hi top w addr v hl hE _ hrip hrax hload hm
    refine (load_target_translate_hit a.profile ver cfg env HL m s img T hi _ w addr hl hcfg hload
      hlen hat hE hrip hrax hm).mono ?_
    rintro s' ⟨res, h1, h2, h3, h4⟩
    exact ⟨res, h1 top, h2, h3, h4⟩
  · intro HL m s hi top width addr h232 hE hC hrip hrax hload hm hserv
    haveI := hm.policy_ok.toReadableTable
    unfold HelperRun
    refine ExecReach.trans (load_prefix a.profile ver env HL m s img T hi
      width addr hload hlen hat.1 hE hrip hrax hm) ?_
    rintro s1 (⟨res, h1, hvec, hchk, hm', ⟨i, hlt, lo, bound, rfl⟩⟩ | ⟨hf, hE1, hm1, hload1, hpk, hchk⟩)
    · have hret := h1 top
      refine ExecReach.refl (.inl ⟨.inl (.inl ⟨i, hlt, lo, bound⟩), ?_⟩)
      refine ⟨HL, _, hret, fun x => xmmLo_of_vec hvec x, HostLayout.Wider.refl HL, rfl,
        hserv.frame hret.pkru hchk (fun _ => rfl) rfl, hm', fun htab =>
          TablesHold.of_bytes hE.env hC.room hm hm' rfl rfl (fun x hx => ?_) htab, ⟨.inr (.inl ⟨i, hlt, lo, bound, rfl⟩),
            fun w e => by subst width; exact loadTranslated_ext hm' hcfg hlt lo bound⟩⟩
      have h1' := (h1 env.stack.len).frames x
      have := hC.below
      have := hC.room
      unfold TableBytes at hx h1'
      exact h1' (by omega) (by omega) (by omega)
    · have hb := hat.2.bound
      rw [loadHelperBytes_length] at hb
      have hserv1 : HL.Servable a.profile.feat env m s1 :=
        hserv.frame hpk hchk (fun _ => rfl) rfl
      have htab1 : TablesHold ver cfg env top s.proc.mm.mem →
          TablesHold ver cfg env top s1.proc.mm.mem := fun htab =>
        TablesHold.of_bytes hE.env hC.room hm hm1 rfl rfl (fun x hx => hf.frame.read x (by
          have := hC.below
          have := hC.room
          have hc := hE.env.ctx_stack
          unfold HostSpan.disjoint HostEnv.ctxSpan at hc
          dsimp only at hc
          unfold TableBytes at hx
          unfold FastW StackBelow
          omega)) htab
      have helper := load_helper_host a H cfg HL m s1 img bRef _ R hi top width _ addr
        hload1 hlen hat.2 hem (X64SlowExec.relDisp_add _ (by omega) (by omega)) h232 hE1
        (callbackReady_of_fall hf hE hC) hf.rip (by rw [hf.gpr]; exact hrax) hm1 hserv1
      rw [hf.gpr] at helper
      refine HelperRun.afterPrefix helper _ ?_
      rintro s' ⟨HL', res, r1, rxmm, rwid, rflat, rserv, rm, rtab, rout⟩
      exact ⟨HL', res, returned_of_fall hf hE r1,
        fun x => (rxmm x).trans (xmmLo_of_vec hf.vec x), rwid, rflat, rserv, rm,
        fun htab => rtab (htab1 htab), by
          obtain ⟨hout, quiet⟩ := rout
          exact ⟨hout, fun w e => by
            subst width
            exact loadTranslated_of_settled rm hcfg quiet hout⟩⟩

/-- **The `translateStore` label** wherever its code and the refresh helper lie. -/
theorem storesAt_of_placed {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {cfg : AgaveConfig} {img : ByteArray} {T R : Nat} {bRef : CodeBuf}
    (hS : ServesFaults H) (hcfg : cfg.enableStackFrameGaps = false) (hlen : img.size ≤ env.code.len)
    (hsz : img.size < 2 ^ 31) (hfast : ExtFastAt true img T)
    (hat : StoreHelperAt img (T + (extFastBytes true).length)
      (rel32Disp (T + (extFastBytes true).length + 579) R))
    (hR : R < img.size)
    (hem : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi frameOffRoWinTbl frameOffWrWinTbl rsi))
      img R) : StoresAt a H cfg img T := by
  intro HL m s hi top w addr v hE hC hrip hrax hload hm hserv htab
  refine X64Arch.OReach.trans (oreach_of_exec (store_prefix a.profile ver cfg env HL m s img T hi w addr v hcfg hload
    hlen hfast hE hrip hrax hm)) ?_
  rintro s1 (⟨res, h1, -, h3⟩ | ⟨hf, hE1, hm1, hload1, hpk, hchk⟩)
  · have hret := h1 top
    refine X64Arch.OReach.refl ⟨HL, res, hret, .inl h3, TablesHold.of_bytes hE.env hC.room hm h3.trans.mapped rfl rfl
      (fun x hx => ?_) htab⟩
    have h1' := (h1 env.stack.len).frames x
    have := hC.below
    have := hC.room
    unfold TableBytes at hx h1'
    exact h1' (by omega) (by omega) (by omega)
  · have hb := hat.bound
    rw [storeHelperBytes_length] at hb
    have hserv1 : HL.Servable a.profile.feat env m s1 := hserv.frame hpk hchk (fun _ => rfl) rfl
    have htab1 : TablesHold ver cfg env top s1.proc.mm.mem :=
      TablesHold.of_bytes hE.env hC.room hm hm1 rfl rfl (fun x hx => hf.frame.read x (by
        have := hC.below
        have := hC.room
        have hc := hE.env.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hc
        dsimp only at hc
        unfold TableBytes at hx
        unfold FastW StackBelow
        omega)) htab
    refine X64Arch.OReach.mono (store_translate_host a H cfg HL m s1 img bRef _ R hi top _ w addr v hcfg hload1 hlen
      hat hem (X64SlowExec.relDisp_add _ (by omega) (by omega)) hE1 (callbackReady_of_fall hf hE hC) hf.rip
      (by rw [hf.gpr]; exact hrax) hm1 hserv1 hS).reach ?_
    rintro s' ⟨HL', res, r1, r2, r3⟩
    refine ⟨HL', res, returned_of_fall hf hE r1, ?_, r3 htab1⟩
    rcases r2 with r2 | r2
    · exact .inl ⟨r2.flat, fun _ => r2.serv hserv1, r2.trans⟩
    · exact .inr ⟨by have h := r2.low; rwa [hf.gpr] at h, r2.zero, r2.layout, fun _ => r2.serv hserv1, r2.mapped⟩

/-! ## In a compiled program -/

/-- The window-table refresh records no fixup. -/
theorem refresh_fixups (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (c t : X64Reg) (ro wr : Int32) :
    (emitRet (emitX64InitRegionTables ver cfg b c ro wr t)).fixups = b.fixups := by
  have f1 : ∀ (b : CodeBuf) d s k, (emitMov64rm b d s k).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f2 : ∀ (b : CodeBuf) d k s, (emitMov64mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f3 : ∀ (b : CodeBuf) d i, (emitMov64ri b d i).fixups = b.fixups := by
    intro b _ _; rcases b with ⟨_, _, _⟩; rfl
  have f4 : ∀ (b : CodeBuf) o d s, (emitAlu64rr b o d s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f5 : ∀ (b : CodeBuf) d i, (emitMov32ri b d i).fixups = b.fixups := by
    intro b _ _; rcases b with ⟨_, _, _⟩; rfl
  have f6 : ∀ (b : CodeBuf) k d s, (emitCmovcc64rr b k d s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f7 : ∀ (b : CodeBuf) d s, (emitTest64rr b d s).fixups = b.fixups := by
    intro b _ _; rcases b with ⟨_, _, _⟩; rfl
  have f8 : ∀ (b : CodeBuf) d s k, (emitXor64rm b d s k).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f9 : ∀ (b : CodeBuf) o d s, (emitAlu32rr b o d s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have fr : ∀ b : CodeBuf, (emitRet b).fixups = b.fixups := by
    intro b; rcases b with ⟨_, _, _⟩; rfl
  have fs : ∀ (b : CodeBuf) o g x p l ck y, (emitX64InitRegionSlot b o g x p l ck y).fixups = b.fixups := by
    intro b o g x p l ck y
    unfold emitX64InitRegionSlot
    dsimp only
    split <;> split <;> (try split) <;> simp only [f1, f2, f3, f4, f5, f6, f7, f8]
  unfold emitX64InitRegionTables
  dsimp only [List.foldl]
  rw [fr, fs, fs]
  cases cfg.enableStackFrameGaps <;> simp only [Bool.false_eq_true, ↓reduceIte, fs, f2, f9]

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv}

/-- The window-table refresh of a compiled program. -/
theorem compiled_refresh_emitted (h : DriverFits ir plan) :
    EmittedAt (sFaultShared ir (drvInp plan)).cb
      (emitRet (emitX64InitRegionTables ir.version plan.cfg (sFaultShared ir (drvInp plan)).cb rdi frameOffRoWinTbl
        frameOffWrWinTbl rsi)) (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 18)) := by
  have L := compiled_refresh h
  generalize (sFaultShared ir (drvInp plan)).cb = b at L ⊢
  have hb := X64Adequacy.refreshHelper_bytes ir.version plan.cfg b
  unfold finalAt
  rw [L.offset]
  exact (emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable L.wf (refresh_fixups _ _ _ _ _ _ _)
    (by rw [hb, CodeBuf.pushBytes_size]; omega) L.ext (wf_compiled h)).1

/-- With frame gaps disabled, the image must fit the code span and have
    size below `2^31`. At a mapped, servable entry with callback space, a lazy
    miss without a fast hit gives the call in `LoadsAt.miss` even for negative
    `r15`. A successful retry has valid tables and a load hit. The retry
    predicate leaves the instruction sequence used to refresh the tables open. -/
theorem compiled_loadsAt (h : DriverFits ir plan) {a : X64Arch} {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop}
    {H : HostCallContract ir.version a.profile env sys P}
    (hgap : plan.cfg.enableStackFrameGaps = false)
    (hlen : (compileX64 ir plan).code.size ≤ env.code.len)
    (hsz : (compileX64 ir plan).code.size < 2 ^ 31) :
    LoadsAt a H plan.cfg (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 1)) := by
  have hitems := X64OpSimCall.Emits.at_label h (compiled_translateLoad h)
    (loadTarget_emits _ _ _ _ hgap) fun opc t hm => by
      simp only [loadItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Item.rel.injEq] at hm
      rw [hm.2]
      exact (X64OpSimCall.fixedId_lt h (by decide)).2
  have hat := loadAt_of_items hitems
  have e : land ir plan (drvTargets ir (drvInp plan)).refreshWinTables =
      finalAt ir plan (ir.numSlots + 18) :=
    land_fixed h (k := 18) (by decide)
  rw [e] at hat
  exact loadsAt_of_placed hgap hlen hsz hat (compiled_refresh h).inside (compiled_refresh_emitted h)

/-- **Every compiled program translates its stores**, the copy-on-write callback and the relocated call of the
    window-table refresh included, on every host that serves store faults. -/
theorem compiled_storesAt (h : DriverFits ir plan) {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ir.version a.profile env sys} (hS : ServesFaults H)
    (hgap : plan.cfg.enableStackFrameGaps = false) (hlen : (compileX64 ir plan).code.size ≤ env.code.len)
    (hsz : (compileX64 ir plan).code.size < 2 ^ 31) :
    StoresAt a H plan.cfg (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 2)) := by
  have hitems := X64OpSimCall.Emits.at_label h (compiled_translateStore h) (storeTarget_emits _ _ _ _ hgap)
    fun opc t hm => by
      simp only [storeItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Item.rel.injEq] at hm
      rw [hm.2]
      exact (X64OpSimCall.fixedId_lt h (by decide)).2
  obtain ⟨h1, h2⟩ := storeAt_of_items hitems
  have e : land ir plan (drvTargets ir (drvInp plan)).refreshWinTables = finalAt ir plan (ir.numSlots + 18) :=
    land_fixed h (k := 18) (by decide)
  rw [e] at h2
  exact storesAt_of_placed hS hgap hlen hsz h1 h2 (compiled_refresh h).inside (compiled_refresh_emitted h)

/-- **The image of a compiled program is what the slots ask for**, for the ids `[fixedIds, N)` its blocks
    allocate, on every host that serves store faults. -/
theorem compiled_imageOk (h : DriverFits ir plan) {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ir.version a.profile env sys} (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg)
    (hgap : ir.cfg.enableStackFrameGaps = false) (hlen : (compileX64 ir plan).code.size ≤ env.code.len) {N : Nat}
    (hN : N ≤ (sOocPure ir (drvInp plan)).targetOffs.size) :
    X64RunSlots.ImageOk a H ir.cfg (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) N := by
  have hsz : (compileX64 ir plan).code.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (finalize_size_le (wf_compiled h) _ _) h.bytes
  have hN' : N ≤ (compileX64CodeBuf ir plan).2.size := by
    rw [final_size]
    exact Nat.le_trans hN (t_oocPure ir (drvInp plan) (fixedIds_lt h) (skip_fault ir _) h.small).reach.tab.size
  have fixed : ∀ {k : Nat} {b b' : CodeBuf}, k < 21 → LabelAt ir plan (ir.numSlots + k) b b' →
      (ir.numSlots + k).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size ∧
      (compileX64CodeBuf ir plan).2[(ir.numSlots + k).toUInt32.toNat]!.toNat ≤
        (compileX64CodeBuf ir plan).1.bytes.size ∧
      x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (compileX64CodeBuf ir plan).2[(ir.numSlots + k).toUInt32.toNat]!.toNat < (compileX64 ir plan).code.size :=
    fun hk L => by
      rw [fixed_toNat ir (drvInp plan) (fixedIds_lt h) hk]
      exact ⟨L.lt, L.valid.1, L.inside⟩
  have hl := compiled_loadsAt (H := H) h (hcfg ▸ hgap) hlen hsz
  have hs := compiled_storesAt h hS (hcfg ▸ hgap) hlen hsz
  rw [hcfg, ← land_fixed h (k := 1) (by decide)] at hl
  rw [hcfg, ← land_fixed h (k := 2) (by decide)] at hs
  exact
    { wf := wf_compiled h
      ids := hN'
      id32 := Nat.le_trans hN' (Nat.le_of_lt h.ids)
      bound := fun i h1 h2 =>
        have hFtoFS : (sOocPure ir (drvInp plan)).targetOffs.size ≤ (sFaultShared ir (drvInp plan)).targetOffs.size := by
          have hf := fixedIds_lt h; have hk := skip_fault ir (drvInp plan)
          exact Nat.le_trans (r_epilogue ir _ hf hk).tab.size (r_faultShared ir _ hf hk).tab.size
        ⟨(compiled_valid h i (Nat.lt_of_lt_of_le h2 hN')).1,
          inside_early h (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2 hN) hFtoFS) (not_at_ge (by decide) (by unfold fixedIds at h1; omega))⟩
      buf := h.bytes
      len := hlen
      size := hsz
      loadId := fixed (by decide) (compiled_translateLoad h)
      storeId := fixed (by decide) (compiled_translateStore h)
      loads := hl
      stores := hs }

end Compiled

#trjitt_verify_axioms storeTarget_emits
#trjitt_verify_axioms storeAt_of_items
#trjitt_verify_axioms loadsAt_of_placed
#trjitt_verify_axioms storesAt_of_placed
#trjitt_verify_axioms compiled_loadsAt
#trjitt_verify_axioms compiled_storesAt
#trjitt_verify_axioms compiled_imageOk

end Trjitt.Backend.X64CompiledHelpers
