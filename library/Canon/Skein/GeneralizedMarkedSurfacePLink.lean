import Canon.Skein.GeneralizedMarkedSurface
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# P-links in a generalized marked surface

A `P`-link in a generalized marked surface `(Σ, P)` is an immersion of a compact one-dimensional
manifold into `Σ` which sends the boundary points of the source into `P`, and which away from
them is an embedding into the complement of `P`. Its components are arcs with ends in `P`, the
`P`-arcs, and closed curves, the `P`-knots.

## Main definition

* `Skein.PointedSurface.IsPLink S J α`: the map `α : C → F` is a `P`-link in the
  generalized marked surface `S` on `F`, where `C` is a compact manifold over the
  one-dimensional model `J`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- A **`P`-link** in the generalized marked surface `(Σ, P)`: an immersion `α : C → Σ` of a
compact one-dimensional manifold `C`, with or without boundary, such that the restriction of `α`
to the interior of `C` is an embedding, so in particular injective, with values outside `P`, and
such that `α` sends every boundary point of `C` into `P`.

Here `C` is a compact Hausdorff smooth manifold over a model `J` whose vector space has dimension
one; it need not be connected and it may be empty, and no orientation of `C` is chosen. An
immersion is a smooth map whose differential is injective at every point, and the restriction to
the interior is asked to be a topological embedding. When `C` is the circle the `P`-link is a
**`P`-knot**, and when `C` is the interval `[0, 1]` it is a **`P`-arc**; the two ends of a `P`-arc
may be at the same point of `P`.

See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.7
Convention: the surface is a `Skein.PointedSurface`, which need not be compact or connected; the source asks for a compact connected surface. The condition does not depend on the orientation of the surface. -/
def IsPLink (S : PointedSurface F) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {C : Type*}
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ChartedSpace H C] [IsManifold J ∞ C]
    (α : C → F) : Prop :=
  Module.finrank ℝ E = 1 ∧ ContMDiff J (𝓡∂ 2) ∞ α ∧
    (∀ c, Function.Injective (mfderiv J (𝓡∂ 2) α c)) ∧
    Topology.IsEmbedding (fun c : J.interior C => α c) ∧
    (∀ c ∈ J.interior C, α c ∉ S.marked) ∧ ∀ c ∈ J.boundary C, α c ∈ S.marked

end Skein.PointedSurface
