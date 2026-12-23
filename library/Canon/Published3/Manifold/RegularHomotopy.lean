/-
Regular homotopies of immersions.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Regular homotopies

A regular homotopy of a manifold `X` in a manifold `M` is a smooth family of immersions of `X` in
`M`.  In the moves of surfaces in a 4-manifold one needs regular homotopies of a part of `X`, such
as a disc in the plane.

## Main definition

* `Published3.IsRegularHomotopyOn J I s F`: the maps `F t`, `0 ≤ t ≤ 1`, are a regular homotopy of
  the part `s` of a manifold.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The maps `F t : X → M`, for the times `0 ≤ t ≤ 1`, form a **regular homotopy** of the part `s`
of the manifold `X` in the manifold `M`: on `s` the point `F t x` is a smooth function of the time
and the point together, and every `F t` is an immersion of `s`, its differential being injective at
every point.

Original citation: Smale, Classification of immersions of spheres.
See more: standard notion (Hirsch, Immersions of manifolds; Benedetti, Lectures on Differential Topology,
arXiv:1907.10297, Section 7.8 (after Smale, 1959); Singh, Distances between surfaces in 4-manifolds,
arXiv:1905.00763)
Convention: smooth in the time too, where the sources ask that the differentials depend continuously on it; the differential at a point of `s` is that along `s`, which is meant to be open or a region with smooth boundary. -/
structure IsRegularHomotopyOn (s : Set X) (F : ℝ → X → M) : Prop where
  /-- The family is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ (uncurry F) (Icc 0 1 ×ˢ s)
  /-- Every map of the family is an immersion. -/
  injective_mfderivWithin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, Injective (mfderivWithin J I (F t) s x)

end Published3
