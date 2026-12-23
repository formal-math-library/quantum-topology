/-
Thickened Seifert surfaces of knots in oriented 3-manifolds.
-/
import Canon.Knot.Seifert
import Canon.Manifold3.MappingTorus

/-!
# Thickened Seifert surfaces

A Seifert surface of a knot in an oriented 3-manifold has two sides.  So it has a product
neighbourhood, the thickened surface.  For a surface `F` with one boundary circle this is a
handlebody `F × [-1, 1]`.

## Main definition

* `Published2.IsThickSeifertSurface oF oM K c`: the map `c : F × ℝ → M` is a thickened Seifert
  surface of the knot `K`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `c` of `F × ℝ` into the oriented 3-manifold `M`, where `F` is an oriented surface with
boundary, is a **thickened Seifert surface** of the knot `K`: it is a smooth embedding that
preserves orientation, and its core, the image of `F × {0}`, is a Seifert surface of `K`.

So `F` is a compact connected surface of some genus with one boundary circle, which `c` carries onto
the knot.

See more: standard notion (H. Seifert, Über das Geschlecht von Knoten)
Convention: the thickness is the real line instead of the interval from `-1` to `1`; `F × ℝ` has the product orientation, `F` first; the direction of the knot plays no role. -/
structure IsThickSeifertSurface (oF : Manifold.Orientation (𝓡∂ 2) F)
    (oM : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (c : F × ℝ → M) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c
  isEmbedding : IsEmbedding c
  preserves : (oF.prod Manifold3.realLine).Preserves oM c
  isSeifertSurface : Knot.IsSeifertSurface K (range fun x => c (x, 0))

end Published2
