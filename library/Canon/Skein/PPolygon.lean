import Canon.Skein.GeneralizedMarkedSurfacePLink
import Canon.Skein.RegularPolygon

/-!
# Ideal polygons in a generalized marked surface

A `P`-`n`-gon in a generalized marked surface `(Σ, P)` is a smooth map of a regular `n`-gon of
the plane into `Σ` which is a diffeomorphism from the interior of the polygon onto its image and
whose restriction to each edge of the polygon is a `P`-arc.

## Main definition

* `Skein.PointedSurface.IsPPolygon S n γ`: the map `γ` is a `P`-`n`-gon in the
  generalized marked surface `S`. The regular `n`-gon is `Skein.regularPolygon n`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- A **`P`-`n`-gon**, or ideal `n`-gon, in the generalized marked surface `(Σ, P)`, for `n ≥ 3`:
a smooth map `γ` of the regular `n`-gon `σ` of the plane, a closed region, into `Σ` such that
the restriction of `γ` to the interior of `σ` is a diffeomorphism onto its image, and the
restriction of `γ` to each edge of `σ` is a `P`-arc, an edge of the `P`-`n`-gon. The vertices of
`σ` are thus sent to marked points. Two edges may have the same image, and the image of the
interior of `σ` may contain marked points.

The map is given on the whole plane and only its values on `σ` matter. It is a diffeomorphism
from the interior of `σ` onto its image when some map `g`, smooth on the image, sends `γ z` back
to `z` for every interior point `z`.

See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.8
Convention: the plane is `ℂ` and `σ` is the convex hull of the `n`-th roots of unity, its edge `k` running from `exp (2πik/n)` to `exp (2πi(k+1)/n)`; `γ` is a map of the whole plane of which only the restriction to `σ` matters. -/
def IsPPolygon (S : PointedSurface F) (n : ℕ) (γ : ℂ → F) : Prop :=
  3 ≤ n ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ γ (regularPolygon n) ∧
    (∃ g : F → ℂ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g (γ '' interior (regularPolygon n)) ∧
      Set.LeftInvOn g γ (interior (regularPolygon n))) ∧
    ∀ k : Fin n, S.IsPLink (𝓡∂ 1) fun t => γ (regularPolygonEdge n k t)

end Skein.PointedSurface
