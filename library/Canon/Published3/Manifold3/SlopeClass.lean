/-
The class of a slope in the first homology of a 3-manifold.
-/
import Canon.Manifold3.BoundarySlope
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The class of a slope in the first homology

A slope on a boundary torus of a 3-manifold `M` is a class `p m + q l` in the first homology of the
torus, where `m` and `l` are the meridian and the longitude. The inclusion of the torus makes it a
class in the first homology of `M`.

## Main definition

* `Published3.slopeClass T i p q`: the class in `H₁(M; ℤ)` of the slope `p m + q l` on the `i`-th
  boundary torus.
-/

namespace Published3

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The closed curve `Manifold3.BoundaryTori.curve` of the slope `(p, q)`, as a loop based at the
point with the parameters `(1, 1)`. -/
noncomputable def slopeLoop (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Path (T.torus i (1, 1)) (T.torus i (1, 1)) where
  toFun t := T.curve i p q (Circle.exp (2 * Real.pi * t))
  continuous_toFun := (T.isEmbedding i).continuous.comp (by fun_prop)
  source' := by simp [BoundaryTori.curve]
  target' := by simp [BoundaryTori.curve]

/-- The **class of a slope in the first homology of the manifold**: the class in `H₁(M; ℤ)` of the
slope `p m + q l` on the `i`-th boundary torus of the 3-manifold `M`, where `m` is the meridian and
`l` the longitude of the torus. It is the class of the closed curve that runs `p` times around the
meridian and `q` times around the longitude.

See more: boyer-clay-foliations-orders-representations p.7
Convention: first homology is the abelianised fundamental group of `M`, with its base point on the torus, written additively. -/
noncomputable def slopeClass (T : BoundaryTori M k) (i : Fin k) (p q : ℤ) :
    Additive (Abelianization (FundamentalGroup M (T.torus i (1, 1)))) :=
  Additive.ofMul (Abelianization.of
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (slopeLoop T i p q))))

end Published3
