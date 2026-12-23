/-
Compact domains with smooth boundary, given with a collar of the boundary.
-/
import Canon.Manifold.BicollarSide
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Compact domains with collared boundary

A compact domain with smooth boundary in a manifold without boundary, such as a disc with holes in
the plane, has a boundary hypersurface with a collar.  The collar extends to the other side of the
boundary, and the domain and the extended collar together are the data that one glues along.

## Main definitions

* `Published2.CollaredDomain J T I M`: a compact domain in `M` whose smooth boundary is
  parametrised by `T`, with a collar of the boundary.
-/

open scoped Manifold ContDiff

namespace Published2

variable {ET HT EM HM : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]

/-- A **compact domain with smooth boundary** in a smooth manifold `M` without boundary, for
example in the plane, together with a **collar** of its boundary: a compact subset `D` of `M`, a
smooth manifold `T` and an injective local diffeomorphism `C : T × ℝ → M` such that

* the topological boundary of `D` is the hypersurface `C (T × {0})`;
* the point `C (p, t)` lies in `D` exactly when `0 ≤ t`.

So `T` parametrises the boundary of `D` by `p ↦ C (p, 0)`, the levels `t ≥ 0` are a collar of this
boundary in `D`, and the negative levels extend the collar to the outside.

See more: standard textbooks
Convention: a domain need not be connected and may be empty; its collar is parametrised by the whole line, with the levels `t ≥ 0` on the side of the domain. -/
structure CollaredDomain (J : ModelWithCorners ℝ ET HT) (T : Type*) [TopologicalSpace T]
    [ChartedSpace HT T] [IsManifold J ∞ T] (I : ModelWithCorners ℝ EM HM) (M : Type*)
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [BoundarylessManifold I M] where
  /-- The domain. -/
  carrier : Set M
  /-- The collar of the boundary, extended to both sides. -/
  collar : T × ℝ → M
  /-- The domain is compact. -/
  isCompact_carrier : IsCompact carrier
  /-- The collar is an injective local diffeomorphism which bounds the complement of the domain on
  the side of the negative levels. -/
  isBicollarBounding_compl : Manifold.IsBicollarBounding J I collar carrierᶜ

end Published2
