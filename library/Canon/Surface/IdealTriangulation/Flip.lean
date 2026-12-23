/-
The diagonal exchange of a labelling of the sides of triangles.
-/
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Basic

/-!
# Diagonal exchange of a side labelling

Let triangles indexed by `F` have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, the sides `0, 1, 2` of each triangle being read counterclockwise (the
convention of `Surface.IdealTriangulation`).  When an edge `i` is a side of two different
triangles, the two triangles form a square with diagonal `i`, and the diagonal exchange replaces
`i` by the other diagonal of the square.  This file gives the labelling of the two new triangles.

## Main definitions

* `Surface.flipSide side f₁ k₁ f₂ k₂`: the labelling after the diagonal exchange in the square
  formed by the faces `f₁` and `f₂`, whose common diagonal is the side `k₁` of `f₁` and the side
  `k₂` of `f₂`.
-/

namespace Surface

variable {F E : Type*}

/-- The labelling obtained from `side : F → Fin 3 → E` by the *diagonal exchange* in the square
formed by two faces `f₁ ≠ f₂` glued along `i = side f₁ k₁ = side f₂ k₂`.

Read counterclockwise from the diagonal, the face `f₁` has the sides `i, a, b` and the face `f₂`
has the sides `i, c, d`, so that `a, b, c, d` are the sides of the square in counterclockwise
order.  The diagonal `i` is replaced by the other diagonal of the square, which keeps the label
`i`: read counterclockwise from the new diagonal, the face `f₁` now has the sides `i, b, c` and
the face `f₂` the sides `i, d, a`.  The new diagonal is the side `k₁` of `f₁` and the side `k₂`
of `f₂`; the sides of all other faces are unchanged.  Sides of the square may carry equal labels.

When `f₁ = f₂` the two sides of the edge belong to the same triangle, there is no square, and the
labelling is returned unchanged.  The labels of the two sides `k₁` of `f₁` and `k₂` of `f₂` are
not compared: if they differ, the result is the same rearrangement of the six side labels of the
two faces.

This is the combinatorial part of the diagonal exchange of ideal triangulations,
`Surface.IdealTriangulation.IsDiagonalExchange`, stated for any labelling of the sides of
triangles. -/
def flipSide [DecidableEq F] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) :
    F → Fin 3 → E :=
  fun f k =>
    if f₁ = f₂ then side f k
    else if f = f₁ ∧ k = k₁ + 1 then side f₁ (k₁ + 2)
    else if f = f₁ ∧ k = k₁ + 2 then side f₂ (k₂ + 1)
    else if f = f₂ ∧ k = k₂ + 1 then side f₂ (k₂ + 2)
    else if f = f₂ ∧ k = k₂ + 2 then side f₁ (k₁ + 1)
    else side f k

end Surface
