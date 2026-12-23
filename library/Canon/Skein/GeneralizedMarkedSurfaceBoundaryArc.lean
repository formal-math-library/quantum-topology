import Canon.Skein.GeneralizedMarkedSurfacePLink
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Boundary arcs and inner arcs of a generalized marked surface

Let `(Σ, P)` be a generalized marked surface. Two `P`-links are `P`-isotopic when they are
isotopic in the class of `P`-links. A `P`-arc is a boundary arc when it is `P`-isotopic to an arc
in the boundary `∂Σ`, and an inner arc otherwise. An edge of a `P`-triangulation, which is a
`P`-arc, is accordingly a boundary edge or an inner edge.

## Main definition

* `Skein.PointedSurface.IsBoundaryArc S α`: the map `α : [0, 1] → Σ` is a `P`-arc of
  the generalized marked surface `S` which is `P`-isotopic to an arc in the boundary of `Σ`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- A **boundary arc** of the generalized marked surface `(Σ, P)`: a `P`-arc `α : [0, 1] → Σ`
which is `P`-isotopic to an arc in the boundary `∂Σ`.

A `P`-isotopy is an isotopy in the class of `P`-links: a smooth map `h : [0, 1] × [0, 1] → Σ`
such that for every `s` the map `t ↦ h (s, t)` is a `P`-arc. The condition asks for a `P`-isotopy
`h` which starts at `α`, that is `h (0, t) = α t` for all `t`, and which ends at an arc in the
boundary, that is `h (1, t) ∈ ∂Σ` for all `t`. In particular `α` itself is a `P`-arc. The square
`[0, 1] × [0, 1]` is a manifold with corners, the product of two copies of the interval.

A `P`-arc which is not a boundary arc is an **inner arc**. The edges of a `P`-triangulation are
`P`-arcs: an edge is a boundary edge when it is a boundary arc and an inner edge when it is not.

See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.8
Convention: the surface is a `Skein.PointedSurface`, which need not be compact or connected; the source asks for a compact connected surface. -/
def IsBoundaryArc (S : PointedSurface F) (α : Set.Icc (0 : ℝ) 1 → F) : Prop :=
  ∃ h : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → F,
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h ∧
    (∀ s, S.IsPLink (𝓡∂ 1) fun t => h (s, t)) ∧
    (∀ t, h (0, t) = α t) ∧ ∀ t, h (1, t) ∈ (𝓡∂ 2).boundary F

end Skein.PointedSurface
