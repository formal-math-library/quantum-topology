import Canon.Skein.MarkedSurfaceCurve
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Contractible arcs in a marked surface

An arc in a marked surface `(Σ, M)` is contractible when it cuts out a disc: it does not cross
itself, both of its ends are at one marked point `p`, and it is the boundary of an embedded
disc which contains no marked point other than `p`.

## Main definition

* `Skein.MarkedSurface.IsContractibleArc S J x`: the map `x : C → F` is a contractible arc in
  the marked surface `S` on `(F, B)`.
-/

open scoped Manifold ContDiff

namespace Skein.MarkedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- A **contractible arc** in the marked surface `(F, B)`: an arc `x : C → F` which cuts out a
disc. This means that `x` is a curve in `(F, B)` whose source `C` has boundary points, its ends,
that `x` is injective on the interior of `C`, that all the ends of `C` go to one marked point
`p`, and that the image of `x` is the boundary circle of a disc embedded in `F` which contains
no marked point other than `p`.

The disc is the image of a topological embedding `e` of the closed unit disc of the complex
plane, and its boundary circle is the image under `e` of the unit circle. The embedding is only
asked to be topological because the arc may have a corner at `p`.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the marked surface is a `Skein.MarkedSurface`, which need not be compact or connected; the source asks for a compact surface. The condition does not depend on the orientation of the surface. -/
def IsContractibleArc (S : MarkedSurface F B) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {C : Type*}
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H C]
    [IsManifold J ∞ C] (x : C → F) : Prop :=
  S.IsCurve J x ∧ (J.boundary C).Nonempty ∧ Set.InjOn x (J.interior C) ∧
    ∃ p ∈ B, (∀ c ∈ J.boundary C, x c = p) ∧
      ∃ e : Metric.closedBall (0 : ℂ) 1 → F, Topology.IsEmbedding e ∧
        e '' {z | ‖(z : ℂ)‖ = 1} = Set.range x ∧ ∀ z, e z ∈ B → e z = p

end Skein.MarkedSurface
