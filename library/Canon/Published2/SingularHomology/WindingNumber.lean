/-
The winding number of a singular cycle about a point, and the degree of a map on a cycle.
-/
import Canon.Published2.SingularHomology.LocalDegree

/-!
# Winding numbers of cycles

A singular `n`-cycle of `ℝⁿ⁺¹` which misses the point `a` winds around `a` a number of times: it is
the boundary of a chain of `ℝⁿ⁺¹`, and the winding number is the number of times that this chain
covers `a`.  A map to `ℝⁿ⁺¹` without zeros on a cycle, such as a vector field, has on this cycle a
degree, the winding number of the image of the cycle about the origin.

## Main definitions

* `Published2.SingularHomology.windingNumber a z`: the winding number of the cycle `z` about `a`.
* `Published2.SingularHomology.mapDegree v z`: the degree of the map `v` on the cycle `z`.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory AlgebraicTopology

variable {n : ℕ}

open Classical in
/-- The **winding number**, or Kronecker index, about the point `a` of `ℝⁿ⁺¹` of a singular
`n`-cycle `z` of `ℝⁿ⁺¹` with integer coefficients which misses `a`: the local degree at `a` of any
`(n + 1)`-chain of `ℝⁿ⁺¹` with the boundary `z`. For `n > 0` every cycle is a boundary; for `n = 0`
the boundaries are the chains whose coefficients have the sum zero.

See more: standard textbooks
Convention: `ℝⁿ⁺¹` has its standard orientation and the boundary of a simplex that of singular homology, so the boundary of a positively oriented simplex winds once around its interior points. The value is zero for a chain which meets `a` or is not a boundary. -/
def windingNumber (a : EuclideanSpace ℝ (Fin (n + 1)))
    (z : singularChain (EuclideanSpace ℝ (Fin (n + 1))) n) : ℤ :=
  if h : ∃ c : relativeCycles ℤ {a}ᶜ (n + 1), singularChainBoundary _ (n + 1) c.1 = z then
    localDegree a h.choose
  else 0

/-- The **degree** of a continuous map `v : X → ℝⁿ⁺¹` on a singular `n`-cycle `z` of the space `X`
on which `v` has no zeros: the winding number about the origin of the image of `z` under `v`. In
other words, it is the degree of the map `v / ‖v‖` from the cycle to the sphere `Sⁿ`. When `X` is a
subset of `ℝⁿ⁺¹` the map `v` is a vector field on `X`.

See more: standard textbooks
Convention: the image of `z` has to miss the origin and to be a boundary, as it is for every cycle `z` on which `v` has no zeros when `n > 0`; otherwise the value is zero. -/
def mapDegree {X : Type} [TopologicalSpace X] (v : C(X, EuclideanSpace ℝ (Fin (n + 1))))
    (z : singularChain X n) : ℤ :=
  windingNumber 0 ((((TopCat.singularChainComplexOver ℤ).map (TopCat.ofHom v)).f n).hom z)

end Published2.SingularHomology

end
