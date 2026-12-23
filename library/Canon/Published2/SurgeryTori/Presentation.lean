/-
Presentations of an oriented 3-manifold by surgery on solid tori of Euclidean 3-space.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.SurgeryTori.Cores
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Presentations by surgery on solid tori

A closed oriented 3-manifold is obtained from the 3-sphere by removing disjoint solid tori and
sewing them back in with meridians and longitudes exchanged.  Seen from the manifold, it contains
disjoint solid tori such that what remains outside them is what remains of the 3-sphere outside
other disjoint solid tori.  In the presentations of this file the 3-sphere is Euclidean 3-space with
a point at infinity, so one point of the manifold has no counterpart in space.

## Main definitions

* `Published2.SurgeryTori.Presentation`: these data.
-/

open scoped Manifold ContDiff

namespace Published2.SurgeryTori

/-- A **presentation of the oriented 3-manifold** `(M, o)` **by surgery on** `n` **solid tori of
Euclidean 3-space**: disjoint solid tori in `M` and in `ℝ³` and a diffeomorphism that preserves
orientation between the complements of their cores and of finitely many points.  On each solid torus
without its core the diffeomorphism exchanges the two circle factors, so that meridians of the solid
torus in `M` correspond to longitudes of the solid torus in `ℝ³`.

See more: standard textbooks
Convention: the 3-sphere is `ℝ³` with a point at infinity, which does not lie on the surgery link; in a compact manifold the counterpart of this point is one of the removed points. Finitely many further points may be removed on both sides. -/
structure Presentation {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (n : ℕ) where
  /-- The solid tori in the manifold. -/
  torus : Fin n → ℝ × ℂ → M
  /-- The solid tori in the manifold are embedded and disjoint. -/
  isSolidTori_torus : IsSolidTori torus
  /-- The solid tori in space. -/
  spaceTorus : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The solid tori in space are embedded and disjoint. -/
  isSolidTori_spaceTorus : IsSolidTori spaceTorus
  /-- The removed points of the manifold. -/
  points : Finset M
  /-- The removed points lie outside the solid tori. -/
  torus_notMem_points : ∀ (i : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → torus i (t, w) ∉ points
  /-- The removed points of space. -/
  spacePoints : Finset (EuclideanSpace ℝ (Fin 3))
  /-- The diffeomorphism between the complements. -/
  toSpace : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞
  /-- The diffeomorphism is defined off the cores and the removed points of the manifold. -/
  source_toSpace : toSpace.source = ((coreLink isSolidTori_torus).carrier ∪ points)ᶜ
  /-- The diffeomorphism maps onto the complement of the cores and the removed points of space. -/
  target_toSpace : toSpace.target = ((coreLink isSolidTori_spaceTorus).carrier ∪ spacePoints)ᶜ
  /-- The diffeomorphism preserves orientation. -/
  preservesAt_toSpace : ∀ x ∈ toSpace.source,
    o.PreservesAt (Manifold.Orientation.euclidean 3) toSpace x
  /-- The diffeomorphism exchanges the angle along the core and the angle of the meridian disc. -/
  toSpace_torus : ∀ (i : Fin n) (t θ r : ℝ), r ∈ Set.Ioc 0 1 →
    toSpace (torus i (t, r * Complex.exp (θ * Complex.I))) =
      spaceTorus i (θ, r * Complex.exp (t * Complex.I))

end Published2.SurgeryTori
