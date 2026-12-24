import Trjitt.AxiomGate
import Trjitt.SvmSyscalls
import Lean.Elab.Term

/-!
# SHA-256 reads only the bytes it is given

`update_congr`: feeding a slice to `sha256UpdateSlice` depends on the bytes of the slice alone, not on
the buffer it lies in. `sha256Final_size`: a digest has 32 bytes.
-/

namespace Trjitt.SvmSyscalls

/-! Private definitions of `SvmSyscalls.lean`. -/
local elab "pushBytes%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushSliceBytes)
local elab "feedBlocks%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.sha256FeedBlocks)
local elab "pushWord%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pushU32BE)
local elab "wordAt32%" : term => return Lean.mkConst (Lean.mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.readU32BE)

theorem pushBytes_congr {a b : ByteArray} : ∀ (n : Nat) (dst : ByteArray) (i j : Nat), (∀ k, k < n → a.get! (i + k) = b.get! (j + k)) →
    pushBytes% dst a i n = pushBytes% dst b j n
  | 0, _, _, _, _ => rfl
  | n + 1, dst, i, j, h => by
    show pushBytes% (dst.push (a.get! i)) a (i + 1) n = pushBytes% (dst.push (b.get! j)) b (j + 1) n
    rw [show a.get! i = b.get! j from h 0 (by omega)]
    exact pushBytes_congr n _ _ _ fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega, show j + (k + 1) = j + 1 + k by omega] at this

theorem loadW_congr {a b : ByteArray} {i j : Nat} (h : ∀ k, k < 64 → a.get! (i + k) = b.get! (j + k)) : ∀ (n m : Nat) (acc : Array UInt32), n + m = 16 →
    sha256Compress.loadW a i n m acc = sha256Compress.loadW b j n m acc
  | 0, _, _, _ => rfl
  | n + 1, m, acc, hm => by
    unfold sha256Compress.loadW
    have : wordAt32% a (i + m * 4) = wordAt32% b (j + m * 4) := by
      show ((a.get! _).toUInt32 <<< 24) ||| ((a.get! _).toUInt32 <<< 16) ||| ((a.get! _).toUInt32 <<< 8) ||| (a.get! _).toUInt32 =
        ((b.get! _).toUInt32 <<< 24) ||| ((b.get! _).toUInt32 <<< 16) ||| ((b.get! _).toUInt32 <<< 8) ||| (b.get! _).toUInt32
      have h0 := h (m * 4) (by omega); have h1 := h (m * 4 + 1) (by omega); have h2 := h (m * 4 + 2) (by omega); have h3 := h (m * 4 + 3) (by omega)
      simp only [Nat.add_assoc, h0, h1, h2, h3]
    rw [this]
    exact loadW_congr h n (m + 1) _ (by omega)

theorem compress_congr {a b : ByteArray} {i j : Nat} (h : ∀ k, k < 64 → a.get! (i + k) = b.get! (j + k)) (st : Sha256Words) :
    sha256Compress st a i = sha256Compress st b j := by
  unfold sha256Compress
  rw [loadW_congr h 16 0 _ rfl]

theorem feedBlocks_congr {a b : ByteArray} : ∀ (n : Nat) (st : Sha256Words) (i j : Nat), (∀ k, k < 64 * n → a.get! (i + k) = b.get! (j + k)) →
    feedBlocks% st a i n = feedBlocks% st b j n
  | 0, _, _, _, _ => rfl
  | n + 1, st, i, j, h => by
    show feedBlocks% (sha256Compress st a i) a (i + 64) n = feedBlocks% (sha256Compress st b j) b (j + 64) n
    rw [compress_congr fun k hk => h k (by omega)]
    exact feedBlocks_congr n _ _ _ fun k hk => by
      have := h (64 + k) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

theorem update_congr {a b : ByteArray} {i j n : Nat} (h : ∀ k, k < n → a.get! (i + k) = b.get! (j + k)) (st : Sha256State) :
    sha256UpdateSlice st a i n = sha256UpdateSlice st b j n := by
  have at' : ∀ o k, o + k < n → a.get! (i + o + k) = b.get! (j + o + k) := fun o k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ hk
  unfold sha256UpdateSlice
  dsimp only
  split
  · rw [pushBytes_congr n _ i j h]
  · rename_i h64
    split
    · rw [pushBytes_congr (64 - st.buf.size) _ i j fun k hk => h k (by omega),
        feedBlocks_congr _ _ (i + (64 - st.buf.size)) (j + (64 - st.buf.size)) fun k hk => at' _ _ (by omega),
        pushBytes_congr ((n - (64 - st.buf.size)) % 64) _ (i + (64 - st.buf.size) + (n - (64 - st.buf.size)) / 64 * 64) (j + (64 - st.buf.size) + (n - (64 - st.buf.size)) / 64 * 64)
          fun k hk => by rw [Nat.add_assoc i, Nat.add_assoc j]; exact at' _ _ (by omega)]
    · rw [feedBlocks_congr _ _ i j fun k hk => h k (by omega),
        pushBytes_congr (n % 64) _ (i + n / 64 * 64) (j + n / 64 * 64) fun k hk => at' _ _ (by omega)]

theorem pushWord_size (d : ByteArray) (w : UInt32) : (pushWord% d w).size = d.size + 4 := by
  show ((((d.push _).push _).push _).push _).size = _
  simp only [ByteArray.size_push]

theorem sha256Final_size (st : Sha256State) : (sha256Final st).size = 32 := by
  unfold sha256Final
  dsimp only
  generalize (feedBlocks% _ _ _ _) = w
  simp only [pushWord_size]
  rfl

theorem sha256_size (m : ByteArray) : (sha256 m).size = 32 := sha256Final_size _

#trjitt_verify_axioms update_congr
#trjitt_verify_axioms sha256Final_size

end Trjitt.SvmSyscalls
