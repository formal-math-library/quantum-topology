/-
Bordered surfaces with marked points.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bordered surfaces with marked points

A surface with marked points is a pair `(S, M)`: an oriented surface `S`, with or without
boundary, and a finite set `M` of points of `S`, the marked points. Those in the interior of `S` are the
punctures. A disk with `m` marked points on its boundary circle is an `m`-gon: a monogon, a digon
or a triangle for `m = 1, 2, 3`; it is unpunctured or once-punctured when it has no puncture or
exactly one.

A bordered surface with marked points, in the sense of Fomin, Shapiro and Thurston, is such a
pair in which some point is marked, every boundary circle carries a marked point, and which is
none of: a sphere with at most three punctures, a monogon with at most one puncture, an
unpunctured digon, an unpunctured triangle.

## Main definition

* `MarkedSurface.IsBordered o M`: the pair `(S, M)` of the surface `S`, oriented by `o`, and the
  finite set `M` is a bordered surface with marked points.
-/

open Set Metric

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The pair `(S, M)`, a surface `S` oriented by `o` with a finite set `M` of marked points, is a **bordered
surface with marked points**:

1. some point is marked;
2. every connected component of the boundary of `S` contains a marked point;
3. `(S, M)` is not a sphere with one, two or three marked points (on a sphere, which has no
   boundary, every marked point is a puncture);
4. `(S, M)` is not a monogon, a disk with one marked point on its boundary, having at most one
   puncture;
5. `(S, M)` is not a digon, a disk with two marked points on its boundary, without punctures;
6. `(S, M)` is not a triangle, a disk with three marked points on its boundary, without
   punctures.

The space `S` is a compact connected Hausdorff oriented surface with boundary: a manifold with compatible charts
of class `C^1` in a model `𝓜` on a real vector space of dimension two, so that its boundary and its
interior do not depend on the charts. The punctures are the marked points in the interior, and the
other marked points lie on the boundary.

See more: fomin-shapiro-thurston-triangulated-surfaces p.5
See more: fomin-shapiro-thurston-triangulated-surfaces p.6
See more: fomin-shapiro-thurston-triangulated-surfaces p.5
Convention: `S` contains its boundary and is oriented by `o`; a sphere, a disk is a space homeomorphic to the unit sphere of `ℝ³`, to the closed unit disc; the complex structure of the Riemann surface is forgotten, the conditions using only the topology of the oriented differentiable surface. -/
structure IsBordered {𝓜 : ModelWithCorners ℝ E H} [Fact (Module.finrank ℝ E = 2)]
    [IsManifold 𝓜 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (o : Manifold.Orientation 𝓜 S) (M : Finset S) : Prop where
  /-- Some point is marked. -/
  nonempty : M.Nonempty
  /-- Every connected component of the boundary contains a marked point. -/
  exists_mem_connectedComponentIn : ∀ x ∈ 𝓜.boundary S,
    ∃ p ∈ M, p ∈ connectedComponentIn (𝓜.boundary S) x
  /-- A sphere does not have exactly one, two or three marked points. -/
  card_notMem_of_sphere : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    M.card ∉ ({1, 2, 3} : Set ℕ)
  /-- A monogon has at least two punctures. -/
  one_lt_ncard_of_monogon : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) →
    ((M : Set S) ∩ 𝓜.boundary S).ncard = 1 → 1 < ((M : Set S) ∩ 𝓜.interior S).ncard
  /-- A digon has a puncture. -/
  ncard_ne_zero_of_digon : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) →
    ((M : Set S) ∩ 𝓜.boundary S).ncard = 2 → ((M : Set S) ∩ 𝓜.interior S).ncard ≠ 0
  /-- A triangle has a puncture. -/
  ncard_ne_zero_of_triangle : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) →
    ((M : Set S) ∩ 𝓜.boundary S).ncard = 3 → ((M : Set S) ∩ 𝓜.interior S).ncard ≠ 0

end MarkedSurface
