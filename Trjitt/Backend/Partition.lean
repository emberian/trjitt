/- SPDX-License-Identifier: Apache-2.0 -/

/-!
# Joining classes of numbers

One array holds the partition: every number points to itself or to a smaller one of its class, so the smallest of a class is its root.
Nothing is proved about it. What is made with it is a proposal, and a check decides about it.
-/

namespace Trjitt.Backend.Partition

/-- Joins the classes of `a` and `b`, and shortens both ways while it climbs (Rem's algorithm). -/
def link : Nat → Array Nat → Nat → Nat → Array Nat
  | 0, up, _, _ => up
  | fuel + 1, up, a, b =>
    let pa := up[a]!
    let pb := up[b]!
    if pa == pb then up
    else if pa < pb then
      if pb == b then up.set! b pa else link fuel (up.set! b pa) a pb
    else
      if pa == a then up.set! a pb else link fuel (up.set! a pb) pa b

/-- Lets each of the `n` numbers from `k` on point to its root. The smaller ones do already. -/
def flatten : Nat → Nat → Array Nat → Array Nat
  | 0, _, up => up
  | n + 1, k, up =>
    let q := up[k]!
    let r := up[q]!
    flatten n (k + 1) (if r == q then up else up.set! k r)

end Trjitt.Backend.Partition
