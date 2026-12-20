import Trjitt.Decompile.V3Image

/-! Monotonicity for certified runs without syscalls. Extending the topmost
input region cannot shadow a successful lower address. -/
namespace Trjitt.Decompile.V3
open Sbpf Sym SvmSyscalls
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


def withInputSize (cx : Ctx) (sz : Nat) : Ctx :=
  { cx with input := ⟨cx.input.vaddr, sz⟩ }

structure V3MonoCtx (cx : Ctx) : Prop where
  nogap  : cx.cfg.enableStackFrameGaps = false
  inBase : cx.input.vaddr = 0x400000000
  hpBase : cx.heap.vaddr = 0x300000000
  hpSize : cx.heap.size < 0x100000000
  roBase : cx.rodata.vaddr = 0
  roSize : cx.rodata.size < 0x400000000
  noExt  : cx.ext = #[]

theorem mkV3Ctx_mono (code : Code) (ro : List (Nat × UInt8)) (roSize : Nat)
    (internalCalls : Bool) (known : List (Nat × UInt8)) (inputSize : Nat)
    (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (height : Nat := 1) (crypto : Crypto := {})
    (hro : roSize < 0x400000000) :
    V3MonoCtx (mkV3Ctx code ro roSize internalCalls known inputSize keys sysvars height crypto) :=
  ⟨rfl, rfl, rfl, show (32768 : Nat) < 0x100000000 by decide, rfl, hro, rfl⟩

private theorem shape_below_input {sh : Shape} {a len : UInt64} {o : Nat}
    (hfit : sh.vaddr.toNat + sh.size < 0x400000000)
    (hoff : sh.offsetOf a len = some o) : ¬(a ≥ (0x400000000 : UInt64)) := by
  unfold Shape.offsetOf at hoff
  split at hoff
  · rename_i hge
    dsimp only at hoff
    split at hoff
    · rename_i hle
      cases hoff
      have hsub : (a - sh.vaddr).toNat = a.toNat - sh.vaddr.toNat :=
        UInt64.toNat_sub_of_le a sh.vaddr hge
      have ha_ge : sh.vaddr.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp hge
      rw [hsub] at hle
      intro hin
      have hin' : (0x400000000 : Nat) ≤ a.toNat := UInt64.le_iff_toNat_le.mp hin
      omega
    · cases hoff
  · cases hoff

private theorem readRegion_mono {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hle : cx.input.size ≤ sz) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : readRegion cx a len = some (r, o)) :
    readRegion (withInputSize cx sz) a len = some (r, o) := by
  unfold readRegion at h ⊢
  unfold withInputSize
  dsimp only
  cases hs : cx.stack.sliceOffset cx.cfg a len with
  | some _ => rw [hs] at h; exact h
  | none =>
    rw [hs] at h
    cases hi : cx.input.offsetOf a len with
    | some oi =>
      rw [hi] at h
      have hi' : (Shape.mk cx.input.vaddr sz).offsetOf a len = some oi := by
        unfold Shape.offsetOf at hi ⊢
        split at hi
        · rename_i hg
          rw [ite_eq_left hg]; dsimp only at hi ⊢
          split at hi
          · cases hi; rw [ite_eq_left (by omega)]
          · cases hi
        · cases hi
      rw [hi']; exact h
    | none =>
      rw [hi] at h
      cases hh : cx.heap.offsetOf a len with
      | some _ =>
        rw [hh] at h
        have hlt : ¬(a ≥ cx.input.vaddr) := by
          rw [hm.inBase]
          refine shape_below_input (sh := cx.heap) ?_ hh
          rw [hm.hpBase]; have := hm.hpSize; change 0x300000000 + cx.heap.size < 0x400000000; omega
        have hi' : (Shape.mk cx.input.vaddr sz).offsetOf a len = none := by
          unfold Shape.offsetOf; rw [ite_eq_right hlt]
        rw [hi']; exact h
      | none =>
        rw [hh] at h
        cases hro : cx.rodata.offsetOf a len with
        | some _ =>
          rw [hro] at h
          have hlt : ¬(a ≥ cx.input.vaddr) := by
            rw [hm.inBase]
            refine shape_below_input (sh := cx.rodata) ?_ hro
            rw [hm.roBase]; have := hm.roSize; change 0 + cx.rodata.size < 0x400000000; omega
          have hi' : (Shape.mk cx.input.vaddr sz).offsetOf a len = none := by
            unfold Shape.offsetOf; rw [ite_eq_right hlt]
          rw [hi']; exact h
        | none =>
          rw [hro] at h
          simp [extLoad, Ctx.extFind, hm.noExt, extFindGo] at h

private theorem writeRegion_mono {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hle : cx.input.size ≤ sz) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : writeRegion cx a len = some (r, o)) :
    writeRegion (withInputSize cx sz) a len = some (r, o) := by
  unfold writeRegion at h ⊢
  unfold withInputSize
  dsimp only
  cases hs : cx.stack.sliceOffset cx.cfg a len with
  | some _ => rw [hs] at h; exact h
  | none =>
    rw [hs] at h
    cases hi : cx.input.offsetOf a len with
    | some oi =>
      rw [hi] at h
      have hi' : (Shape.mk cx.input.vaddr sz).offsetOf a len = some oi := by
        unfold Shape.offsetOf at hi ⊢
        split at hi
        · rename_i hg
          rw [ite_eq_left hg]; dsimp only at hi ⊢
          split at hi
          · cases hi; rw [ite_eq_left (by omega)]
          · cases hi
        · cases hi
      rw [hi']; exact h
    | none =>
      rw [hi] at h
      cases hh : cx.heap.offsetOf a len with
      | some _ =>
        rw [hh] at h
        have hlt : ¬(a ≥ cx.input.vaddr) := by
          rw [hm.inBase]
          refine shape_below_input (sh := cx.heap) ?_ hh
          rw [hm.hpBase]; have := hm.hpSize; change 0x300000000 + cx.heap.size < 0x400000000; omega
        have hi' : (Shape.mk cx.input.vaddr sz).offsetOf a len = none := by
          unfold Shape.offsetOf; rw [ite_eq_right hlt]
        rw [hi']; exact h
      | none =>
        rw [hh] at h
        unfold extStore at h
        cases hro : cx.rodata.offsetOf a len with
        | some _ => rw [hro] at h; cases h
        | none => simp [hro, Ctx.extFind, hm.noExt, extFindGo] at h

private theorem loadRegion_mono {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hle : cx.input.size ≤ sz) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : loadRegion cx a len = some (r, o)) :
    loadRegion (withInputSize cx sz) a len = some (r, o) := by
  unfold loadRegion at h ⊢
  have hng' : (withInputSize cx sz).cfg.enableStackFrameGaps = false := hm.nogap
  simp only [hm.nogap, hng', Bool.not_false, ↓reduceIte] at h ⊢
  exact readRegion_mono hm hle h

private theorem storeRegion_mono {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hle : cx.input.size ≤ sz) {a len : UInt64} {r : Rgn} {o : Nat}
    (h : storeRegion cx a len = some (r, o)) :
    storeRegion (withInputSize cx sz) a len = some (r, o) := by
  unfold storeRegion at h ⊢
  have hng' : (withInputSize cx sz).cfg.enableStackFrameGaps = false := hm.nogap
  simp only [hm.nogap, hng', Bool.not_false, ↓reduceIte] at h ⊢
  exact writeRegion_mono hm hle h

@[simp] private theorem byte_withInputSize (cx : Ctx) (sz : Nat) (σ : St) (r : Rgn) (j : Nat) :
    σ.byte (withInputSize cx sz) r j = σ.byte cx r j := by
  cases r <;> rfl

@[simp] private theorem load_withInputSize (cx : Ctx) (sz : Nat) (σ : St) (r : Rgn)
    (o : Nat) (w : MemWidth) :
    σ.load (withInputSize cx sz) r o w = σ.load cx r o w := by
  unfold St.load; simp

private theorem step_mono_inputSize {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hkeys : cx.keys = [])
    (hle : cx.input.size ≤ sz) {oracle : Option Env} {σ : St} {hints : List Bool}
    {res : Out × List Bool × List Cond}
    (h : Sym.step cx oracle σ hints = .ok res) :
    Sym.step (withInputSize cx sz) oracle σ hints = .ok res := by
  unfold Sym.step at h ⊢
  have hcode : (withInputSize cx sz).code = cx.code := rfl
  have hver : (withInputSize cx sz).ver = cx.ver := rfl
  have hcfg : (withInputSize cx sz).cfg = cx.cfg := rfl
  rw [hcode, hver, hcfg]
  cases hf : cx.code.fetch σ.pc with
  | none => rw [hf] at h; exact h
  | some i =>
    rw [hf] at h
    cases i with
    | ldx w d s off =>
      cases hg : regOk d && regOk s <;>
        simp only [hg, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h ⊢
      · cases h
      cases ha : addrOf oracle σ (σ.reg s) with
      | error _ => rw [ha] at h; cases h
      | ok z =>
        obtain ⟨a, gs, cs⟩ := z
        rw [ha] at h; dsimp only at h ⊢
        cases hl : loadRegion cx (a + offU off) w.bytes with
        | none => rw [hl] at h; cases h
        | some pair =>
          obtain ⟨r, o⟩ := pair
          rw [hl] at h
          rw [loadRegion_mono hm hle hl]
          simpa only [load_withInputSize] using h
    | stx w d s off =>
      cases hg : regOk d && regOk s <;>
        simp only [hg, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h ⊢
      · cases h
      cases ha : addrOf oracle σ (σ.reg d) with
      | error _ => rw [ha] at h; cases h
      | ok z =>
        obtain ⟨a, gs, cs⟩ := z
        rw [ha] at h; dsimp only at h ⊢
        cases hl : storeRegion cx (a + offU off) w.bytes with
        | none => rw [hl] at h; cases h
        | some pair =>
          obtain ⟨r, o⟩ := pair
          rw [hl] at h
          rw [storeRegion_mono hm hle hl]
          exact h
    | stImm w d off imm =>
      cases hg : regOk d <;>
        simp only [hg, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h ⊢
      · cases h
      cases ha : addrOf oracle σ (σ.reg d) with
      | error _ => rw [ha] at h; cases h
      | ok z =>
        obtain ⟨a, gs, cs⟩ := z
        rw [ha] at h; dsimp only at h ⊢
        cases hl : storeRegion cx (a + offU off) w.bytes with
        | none => rw [hl] at h; cases h
        | some pair =>
          obtain ⟨r, o⟩ := pair
          rw [hl] at h
          rw [storeRegion_mono hm hle hl]
          exact h
    | callSyscall key =>
      cases hp : pinArgs oracle (sysArgs key) σ with
      | error _ => simp only [hp, bind, Except.bind] at h; cases h
      | ok z =>
        obtain ⟨u, cs⟩ := z
        simp only [hp, bind, Except.bind, sysStep, hkeys, List.not_mem_nil] at h
        cases h
    | _ => exact h

/-- Lifting `runExact` from `cx.input.size` to any larger input buffer `sz ≥ cx.input.size`. -/
theorem runExact_mono_inputSize {cx : Ctx} {sz : Nat} (hm : V3MonoCtx cx)
    (hkeys : cx.keys = [])
    (hle : cx.input.size ≤ sz) {stop : Nat → Bool} {budget : Nat} :
    ∀ (k : Nat) (σ : St) (hints : List Bool) (acc : List Cond)
      (res : Out × List Bool × List Cond),
      runExact cx stop budget k σ hints acc = .ok res →
      runExact (withInputSize cx sz) stop budget k σ hints acc = .ok res
  | 0, _, _, _, _, h => h
  | k + 1, σ, hints, acc, res, h => by
    rw [runExact] at h ⊢
    by_cases hs : stop σ.pc
    · rw [ite_eq_left hs] at h; cases h
    rw [ite_eq_right hs] at h ⊢
    cases hst : Sym.step cx none σ hints with
    | error _ => rw [hst] at h; cases h
    | ok r =>
      obtain ⟨o, h1, c1⟩ := r
      rw [hst] at h
      rw [step_mono_inputSize hm hkeys hle hst]
      cases o with
      | exit _ => exact h
      | next t =>
        dsimp only at h ⊢
        by_cases ht : t.used ≤ budget
        · rw [ite_eq_left ht] at h ⊢
          exact runExact_mono_inputSize hm hkeys hle k t h1 (c1 ++ acc) res h
        · rw [ite_eq_right ht] at h; cases h

#trjitt_verify_axioms runExact_mono_inputSize
end Trjitt.Decompile.V3
