/-
The fundamental cycle of the sphere given by a simplex around the origin.
-/
import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Published2.ClosedManifold.Sphere

/-!
# The boundary of a simplex as a fundamental cycle of the sphere

## Main definition

* `Published2.ClosedManifold.sphereCycle v hv hdet`: the fundamental cycle of the sphere `Sⁿ` given
  by a simplex of `ℝⁿ⁺¹` with the vertices `v`, which has the origin in its interior.
-/

noncomputable section

namespace Published2.ClosedManifold

open AlgebraicTopology BordismB

/-- The **fundamental cycle of the sphere** `Sⁿ` given by a simplex of `ℝⁿ⁺¹`, with the vertices
`v₀, …, vₙ₊₁`, whose interior contains the origin: the boundary of the simplex, in which the facet
opposite the vertex `vⱼ` has the sign `(-1)ʲ`, projected to the sphere along the rays from the
origin.

See more: standard textbooks
Convention: the vertices are numbered so that `v₁, …, vₙ₊₁` is a positive basis of `ℝⁿ⁺¹`; for the other numberings the boundary represents the opposite class. -/
def sphereCycle {n : ℕ} (v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (hv : Manifold.Surrounds v)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)) :
    FundamentalCycle (sphere n) where
  chain := sphereBoundaryChain v
  isFundamentalCycle := Manifold.isFundamentalCycle_sphereBoundaryChain n hv hdet

end Published2.ClosedManifold
