-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate

/-!
# The bytes after a copy inside a buffer

`ByteArray.copySlice` within bounds changes the bytes it covers and no others.
-/

namespace Trjitt.ByteCopy

theorem copySlice_inPlace_get!_left (src dest : ByteArray) (srcOff destOff len j : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) (hj : j < destOff) :
    (src.copySlice srcOff dest destOff len exact).get! j = dest.get! j := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[j]! = dest.data[j]!
  rw [hmin]
  have h1 : j < (dest.data.extract 0 destOff).size := by simp only [Array.size_extract]; omega
  have h12 : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size := by
    simp only [Array.size_append]; omega
  have hall : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    simp only [Array.size_append]; omega
  rw [getElem!_pos _ j hall, getElem!_pos dest.data j (by omega),
      Array.getElem_append_left h12, Array.getElem_append_left h1, Array.getElem_extract]
  simp

theorem copySlice_inPlace_get!_mid (src dest : ByteArray) (srcOff destOff len i : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size) (hi : i < len) :
    (src.copySlice srcOff dest destOff len exact).get! (destOff + i) = src.get! (srcOff + i) := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[destOff + i]! =
          src.data[srcOff + i]!
  rw [hmin]
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by simp only [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by simp only [Array.size_extract]; omega
  have h12 : destOff + i < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size := by
    simp only [Array.size_append, hsz1, hsz2]; omega
  have hall : destOff + i < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    simp only [Array.size_append]; omega
  rw [getElem!_pos _ (destOff + i) hall, getElem!_pos src.data (srcOff + i) (by omega),
      Array.getElem_append_left h12, Array.getElem_append_right (by rw [hsz1]; omega)]
  simp only [hsz1, Nat.add_sub_cancel_left, Array.getElem_extract]

theorem copySlice_inPlace_get!_right (src dest : ByteArray) (srcOff destOff len j : Nat) (exact : Bool)
    (hsrc : srcOff + len ≤ src.size) (hdst : destOff + len ≤ dest.size)
    (hjlo : destOff + len ≤ j) (hjhi : j < dest.size) :
    (src.copySlice srcOff dest destOff len exact).get! j = dest.get! j := by
  unfold ByteArray.copySlice
  have hsd : srcOff + len ≤ src.data.size := hsrc
  have hdd : destOff + len ≤ dest.data.size := hdst
  have hmin : min len (src.data.size - srcOff) = len := by omega
  change (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff)))[j]! = dest.data[j]!
  rw [hmin]
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by simp only [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by simp only [Array.size_extract]; omega
  have hsz12 : (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len)).size = destOff + len := by
    simp only [Array.size_append, hsz1, hsz2]
  have hjhiD : j < dest.data.size := hjhi
  have hall : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
      dest.data.extract (destOff + len)).size := by
    rw [Array.size_append, hsz12, Array.size_extract, Nat.min_self]
    omega
  rw [getElem!_pos _ j hall, getElem!_pos dest.data j hjhi,
      Array.getElem_append_right (by rw [hsz12]; exact hjlo)]
  simp only [hsz12, Array.getElem_extract]
  congr 1
  omega
end Trjitt.ByteCopy
