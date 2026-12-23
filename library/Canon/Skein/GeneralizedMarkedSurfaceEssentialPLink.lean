import Canon.Skein.GeneralizedMarkedSurfacePLink
import Mathlib.Analysis.Complex.Basic

/-!
# Essential P-links in a generalized marked surface

A `P`-link in a generalized marked surface `(Σ, P)` is essential when none of its components
bounds a disc in `Σ` whose interior contains no point of `P`. The components which do bound such
a disc are the trivial knots in `Σ \ P` and the `P`-arcs with both ends at one point of `P` which
cut out a disc with no point of `P` inside.

## Main definition

* `Skein.PointedSurface.IsEssentialPLink S J α`: the map `α : C → F` is an essential
  `P`-link in the generalized marked surface `S` on `F`.
-/

open scoped Manifold ContDiff

namespace Skein.PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- An **essential `P`-link** in the generalized marked surface `(Σ, P)`: a `P`-link
`α : C → Σ` no component of which is the boundary of a disc in `Σ` whose interior lies in
`Σ \ P`.

A component of `α` is the image under `α` of a connected component of the source `C`. A disc is
the image of a topological embedding `e` of the closed unit disc of the complex plane into `Σ`;
its boundary is the image under `e` of the unit circle and its interior is the image of the open
unit disc. Marked points are allowed on the boundary of the disc: a `P`-arc whose two ends are at
one point `p` of `P` and which bounds a disc with no point of `P` in its interior is not
essential, although `p` is on that disc. The embedding is only asked to be topological because
such an arc may have a corner at `p`. The empty `P`-link has no component and is essential.

See more: le-quantum-teichmuller-trace-map p.8
See more: le-quantum-teichmuller-trace-map p.7
See more: le-quantum-teichmuller-trace-map p.8
Convention: the surface is a `Skein.PointedSurface`, which need not be compact or connected; the source asks for a compact connected surface. The condition does not depend on the orientation of the surface. -/
def IsEssentialPLink (S : PointedSurface F) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {C : Type*}
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ChartedSpace H C] [IsManifold J ∞ C]
    (α : C → F) : Prop :=
  S.IsPLink J α ∧ ∀ c : C, ¬ ∃ e : Metric.closedBall (0 : ℂ) 1 → F, Topology.IsEmbedding e ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = α '' connectedComponent c ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → e z ∉ S.marked

end Skein.PointedSurface
