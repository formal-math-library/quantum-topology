/-
Innermost returning arcs of a multicurve on a triangulated surface.
-/
import Canon.Published2.NormalCurve.ReturningArc

/-!
# Innermost returning arcs

A multicurve on a surface with an ideal triangulation is made normal by removing its returning arcs,
the arcs that enter a face and leave it through the same side.  Such an arc cuts a disc off the
face.  If the multicurve does not meet the rest of this disc, then the arc can be pushed across the
side.

## Main definitions

* `Published2.NormalCurve.IsInnermostReturn T γ i f k a b η`: the piece `η` of the curve `γ i`
  between the times `a` and `b` is an innermost returning arc at the side `k` of the face `f`.
-/

open Set

namespace Published2.NormalCurve

variable {S : Type*} [TopologicalSpace S] {F E ι : Type*}

/-- Let `γ` be a family of curves on a surface with the ideal triangulation `T`, and let the piece
`η` of the curve `γ i` between the times `a < b` be a simple returning arc at the side `k` of the
face `f`.  Together with the part of this side between its ends the arc bounds a disc in the face.
The arc is **innermost** if no curve of the family meets this disc outside the arc.

The disc without the arc is the connected component, in the complement of the arc in the ideal
triangle, of the points of the side strictly between the two ends.

See more: purcell-hyperbolic-knot-theory p.170
See more: schleimer-sphere-recognition-lies p.12
Convention: such an arc is called outermost in the sources, where a surface meets the faces of a triangulated three-manifold in arcs; here the faces are those of a surface, and the arcs are pieces of curves on it. -/
def IsInnermostReturn (T : Surface.IdealTriangulation S F E) (γ : ι → ℝ → S) (i : ι) (f : F)
    (k : Fin 3) (a b : ℝ) (η : ℝ → Surface.idealTriangle) : Prop :=
  IsReturningArc T (γ i) f k a b η ∧ InjOn η (Icc a b) ∧
    ∀ x : Surface.idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
      (x : Fin 3 → ℝ) k ∈ uIoo ((η a : Fin 3 → ℝ) k) ((η b : Fin 3 → ℝ) k) →
      ∀ y ∈ connectedComponentIn (η '' Icc a b)ᶜ x, ∀ j t, γ j t ≠ T.faceMap f y

end Published2.NormalCurve
