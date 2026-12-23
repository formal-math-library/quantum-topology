/-
Returning arcs of a curve on a triangulated surface.
-/
import Canon.Surface.IdealTriangulation

/-!
# Returning arcs

The edges of an ideal triangulation cut a curve on the surface into arcs inside the faces. An arc
that leaves a side of a triangle and comes back to the same side is a returning arc. A multicurve in
normal position has none.

## Main definitions

* `Published2.NormalCurve.IsReturningArc T γ f k a b η`: the piece `η` of the curve `γ` between the
  times `a` and `b` is a returning arc at the side `k` of the face `f`.
-/

open Set

namespace Published2.NormalCurve

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The piece `η` of the curve `γ` between the times `a < b` is a **returning arc**, or U-turn, at
the side `k` of the face `f` of the ideal triangulation `T`: it starts on this side, runs inside the
face and ends on the same side. The piece is given in the ideal triangle, and the characteristic map
of the face carries it to `γ`.

See more: le-triangular p.24
See more: bonahon-wong-quantum-traces p.5
See more: le-triangular p.17
See more: standard textbooks
Convention: the sides are those of the triangle before gluing, so an arc between two sides that are glued to one edge does not return; the arc need not be simple. -/
def IsReturningArc (T : Surface.IdealTriangulation S F E) (γ : ℝ → S) (f : F) (k : Fin 3) (a b : ℝ)
    (η : ℝ → Surface.idealTriangle) : Prop :=
  a < b ∧ ContinuousOn η (Icc a b) ∧ (∀ t ∈ Icc a b, T.faceMap f (η t) = γ t) ∧
    (∀ t ∈ Ioo a b, ∀ i, 0 < (η t : Fin 3 → ℝ) i) ∧
    (η a : Fin 3 → ℝ) (k + 2) = 0 ∧ (η b : Fin 3 → ℝ) (k + 2) = 0

end Published2.NormalCurve
