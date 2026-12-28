/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.SlotWord

/-!
# Joining classes of numbers

One table holds the partition: every number points to itself or to a smaller one of its class, so the smallest of a class is its root.
Nothing is proved about it. What is made with it is a proposal, and a check decides about it.
-/

namespace Trjitt.Backend.Partition

open Trjitt.Backend.SlotWord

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

/-! The same in a table of 32-bit words. -/

def linkU : Nat → ByteArray → UInt32 → UInt32 → ByteArray
  | 0, up, _, _ => up
  | fuel + 1, up, a, b =>
    let pa := get up a
    let pb := get up b
    if pa == pb then up
    else if pa < pb then
      if pb == b then put up b pa else linkU fuel (put up b pa) a pb
    else
      if pa == a then put up a pb else linkU fuel (put up a pb) pa b

def flattenU : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, up => up
  | n + 1, k, up =>
    let q := get up k
    let r := get up q
    flattenU n (k + 1) (if r == q then up else put up k r)

/-- The numbers from `k` on, each its own class. -/
def singles : Nat → UInt32 → ByteArray → ByteArray
  | 0, _, up => up
  | n + 1, k, up => singles n (k + 1) (put up k k)

end Trjitt.Backend.Partition
