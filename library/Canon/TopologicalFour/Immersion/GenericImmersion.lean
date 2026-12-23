/-
Generic immersions of surfaces in 4-manifolds.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Generic immersions of surfaces in 4-manifolds

A generic immersion of a surface `A` in a smooth 4-manifold `M` with boundary is a smooth
immersion that takes the boundary of `A` to the boundary of `M`, meeting it transversely, and the
interior to the interior, and whose only singularities are transverse double points in the
interior.  These are the immersions in which the intersection and self-intersection numbers of
Wall are counted.

## Main definitions

* `TopologicalFour.IsGenericImmersion I f`: `f` is a generic immersion of a surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The map `f` is a **generic immersion** of the surface `A`, with or without boundary, in the
4-manifold `M` with boundary: it is proper and smooth and its differential is injective at every
point; it takes exactly the boundary points of `A` to boundary points of `M` and is transverse to
`∂M` there; it is injective on the boundary of `A`; two different points of `A` with the same image
are points where the two sheets of `f` are transverse; and no three different points have the
same image.

See more: fnop-foundations-four-manifolds p.14; fnop-foundations-four-manifolds p.13
Convention: the smooth case: an injective differential for local flatness, boundary charts become transversality to `∂M` (`df` has a vector with nonzero coordinate 0 in the preferred chart, which cuts out Mathlib's half-space); any charted spaces, smooth manifolds meant; `M` may be disconnected. -/
structure IsGenericImmersion (f : A → M) : Prop where
  /-- The map is proper. -/
  isProperMap : IsProperMap f
  /-- The map is smooth. -/
  contMDiff : ContMDiff I (𝓡∂ 4) ∞ f
  /-- The differential is injective at every point. -/
  injective_mfderiv : ∀ a, Function.Injective (mfderiv I (𝓡∂ 4) f a)
  /-- Exactly the boundary points of the surface go to the boundary of `M`. -/
  isBoundaryPoint_iff : ∀ a, (𝓡∂ 4).IsBoundaryPoint (f a) ↔ I.IsBoundaryPoint a
  /-- At the boundary the map is transverse to the boundary of `M`. -/
  transverse_boundary : ∀ a, I.IsBoundaryPoint a →
    ∃ u, (show EuclideanSpace ℝ (Fin 4) from mfderiv I (𝓡∂ 4) f a u) 0 ≠ 0
  /-- The map is injective on the boundary. -/
  boundary_injective : ∀ a b, I.IsBoundaryPoint a → f a = f b → a = b
  /-- At a double point the two sheets are transverse. -/
  transverse_of_eq : ∀ a b, a ≠ b → f a = f b →
    Function.Surjective (Manifold.sumDeriv I I (𝓡∂ 4) f f a b)
  /-- There are no triple points. -/
  no_triple : ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c

end TopologicalFour
