import Canon.Skein.GeneralizedMarkedSurface
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Ideal arcs in a punctured surface

Let `F̄` be a compact oriented surface and `V` a finite set of points of `F̄`, the punctures, with
a puncture on every component of the boundary of `F̄`, so that `F = F̄ \ V` is a punctured
surface. An ideal arc in `F` is the image of the open interval `(0, 1)` under a smooth map
`[0, 1] → F̄` which sends `0` and `1` to punctures and embeds `(0, 1)` into `F`. An ideal arc is
a subset of `F`: the map is not part of it, so an arc and the same arc run backwards are one
ideal arc.

## Main definition

* `Skein.PointedSurface.IsIdealArc S A`: the subset `A` of `F̄` is an ideal arc in the
  punctured surface `F̄ \ V`, where `S` is the generalized marked surface `(F̄, V)`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An **ideal arc** in the punctured surface `F = F̄ \ V`, where `F̄` is a compact oriented
surface and `V` is a finite set of points of `F̄`, the punctures, such that every connected
component of the boundary of `F̄` contains a puncture: a subset `A` of `F̄` which is the image
`a((0, 1))` of the open interval under a smooth map `a : [0, 1] → F̄` such that `a(0)` and `a(1)`
are in `V` and the restriction of `a` to `(0, 1)` is an embedding into `F`.

The closed interval `[0, 1]` is a manifold with boundary: its boundary points are `0` and `1`,
and its interior is the open interval `(0, 1)`. The restriction of `a` to `(0, 1)` is an embedding
when it takes no value in `V`, its differential is injective at every point of `(0, 1)`, and it
is a topological embedding. At `0` and `1` the map is smooth and nothing is asked of its
differential. The two ends may be at the same puncture. The ideal arc is the set `A`, which
contains no puncture; the map `a` is not part of it.

See more: fkl-dimension-trace p.7
See more: costantino-le-stated-skein p.10
See more: fkl-dimension-trace p.7
See more: costantino-le-stated-skein p.10
Convention: the surface `F̄` with its set `V` of punctures is a `Skein.PointedSurface`, whose marked points are the punctures; when `F̄` is not compact, or a component of its boundary contains no puncture, no subset is an ideal arc. -/
def IsIdealArc (S : PointedSurface F) (A : Set F) : Prop :=
  CompactSpace F ∧
    (∀ x ∈ (𝓡∂ 2).boundary F,
      ∃ v ∈ S.marked, v ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x) ∧
    ∃ a : Set.Icc (0 : ℝ) 1 → F, ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ a ∧
      (∀ t ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1), a t ∈ S.marked) ∧
      (∀ t ∈ (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1),
        a t ∉ S.marked ∧ Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) a t)) ∧
      Topology.IsEmbedding (fun t : (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1) => a t) ∧
      A = a '' (𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1)

end Skein.PointedSurface
