/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The loops of the plat closure of a word of capcups

A state of a plat closure replaces every crossing by one of two pictures without a crossing: two
vertical strands, or a capcup, a cup above a cap.  What is left is a word in the capcups, drawn from
top to bottom and closed above by caps and below by cups, and this is a system of closed loops.

## Main definitions

* `Published3.PlatLoops.Piece w`: two points of the picture are the ends of one piece of curve.
* `Published3.PlatLoops.numLoops w`: the number of closed loops.
-/

namespace Published3

namespace PlatLoops

variable {n : ℕ} (w : List (Fin (2 * n - 1)))

/-- The picture of a word of `m` letters has `m + 1` horizontal lines with `2n` points each, one
line between two letters, one above the word and one below it.  Two points are the ends of one piece
of curve, the first to the left of or above the second, in the following cases: on the first line
and on the last one, the points `2j` and `2j + 1` are joined by the cap or the cup that closes the
word; at a letter `i`, the points `i` and `i + 1` of the line above it are joined by the cup of the
capcup, and the points `i` and `i + 1` of the line below it by its cap; every other point of the
line above a letter is joined to the point below it by a vertical strand. -/
def Piece (x y : Fin (w.length + 1) × Fin (2 * n)) : Prop :=
  (x.1 = y.1 ∧ (x.1 = 0 ∨ x.1 = Fin.last w.length) ∧ (x.2 : ℕ) % 2 = 0 ∧ (y.2 : ℕ) = x.2 + 1) ∨
    ∃ l : Fin w.length,
      (x.1 = y.1 ∧ (x.1 = l.castSucc ∨ x.1 = l.succ) ∧ (x.2 : ℕ) = w[l] ∧ (y.2 : ℕ) = x.2 + 1) ∨
        (x.1 = l.castSucc ∧ y.1 = l.succ ∧ x.2 = y.2 ∧ (x.2 : ℕ) ≠ w[l] ∧ (x.2 : ℕ) ≠ w[l] + 1)

/-- The number of closed loops of the plat closure of a word in the capcups `E_0, …, E_{2n-2}` on
`2n` strands: the letter `i` joins the strands `i` and `i + 1` above it and below it, and the ends
of the strands are joined in pairs of neighbours, `2j` with `2j + 1`, both at the top and at the
bottom.  A loop is a class of points joined by pieces of curve.

See more: aharonov-jones-landau p.8
Convention: strands and generators are numbered from 0, and a crossing that a state replaces by two vertical strands is left out of the word. -/
noncomputable def numLoops : ℕ :=
  Nat.card (Quot (Piece w))

end PlatLoops

end Published3
