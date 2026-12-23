/-
The extension of an isometry of hyperbolic space to the sphere at infinity.
-/
import Canon.Lemmas.Links.Hyperbolic.BoundaryLimit

/-!
# The extension of isometries to the sphere at infinity

An isometry of hyperbolic space extends continuously to the sphere at infinity. In the upper
half-space model this sphere is `ℝⁿ ∪ {∞}`.

## Main definitions

* `Published.Hyperbolic.boundaryMap g`: the map of the sphere at infinity that extends the isometry
  `g`.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The extension of an isometry `g` of hyperbolic space to the sphere at infinity `ℝⁿ ∪ {∞}` of the
upper half-space model. It sends the point `p` at infinity to the limit of `g x` as the point `x`
of hyperbolic space tends to `p`; this limit exists and is unique.

See more: purcell-hyperbolic-knot-theory p.49 ; thurston-gt3m-notes p.118 -/
def boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) : OnePoint (EuclideanSpace ℝ (Fin n)) :=
  (exists_tendsto_nhdsAtInfinity g p).choose

end Published.Hyperbolic

end
