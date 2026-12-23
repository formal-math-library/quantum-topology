/-
Bordered surfaces with at least two marked points.
-/
import Canon.Manifold.PuncturedSurface

/-!
# Bordered surfaces with at least two marked points

Cluster algebras of surfaces behave best for connected surfaces whose marked points all lie on the
boundary, provided that there are at least two of them.

## Main definitions

* `Published3.HasTwoMarkedPoints X`: the surface with marked points `X` is of this kind.
-/

open scoped Manifold

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [CompactSpace S] [T2Space S]

/-- The surface `S` with the marked points `X.punctures` is a connected **bordered surface with at
least two marked points**: it is connected, every marked point lies on its boundary, so that there
are no punctures inside, and two marked points are different.  Each boundary component contains a
marked point, as in every `Manifold.PuncturedSurface`.

See more: msw-bases-cluster-algebras p.10
See more: msw-bases-cluster-algebras p.4
See more: muller-skein-cluster-marked-surfaces p.5
Convention: the surface is compact and of class C¹, as for `Manifold.PuncturedSurface`; the discs with two or three marked points, which msw-bases-cluster-algebras p.10 excludes, are included. -/
def HasTwoMarkedPoints (X : Manifold.PuncturedSurface I S) : Prop :=
  ConnectedSpace S ∧ (∀ p ∈ X.punctures, p ∈ I.boundary S) ∧ X.punctures.Nontrivial

end Published3
