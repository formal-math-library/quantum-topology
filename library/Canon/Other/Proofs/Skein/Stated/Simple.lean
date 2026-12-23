import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Other.Proofs.Manifold.Surface.Marked
import Mathlib.Analysis.Complex.Basic

/-!
# Simple diagrams of stated tangles

A tangle represents a simple diagram when its framing is vertical, its projection to the surface
has no double point and no component is trivial. On a punctured bordered surface a diagram is
taken with positive order: along each boundary edge the heights of the ends increase in the
direction induced by the surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- An arc is trivial if its projection can be pushed into the boundary with fixed ends, avoiding
the other components: it is homotopic relative to its ends, in the complement of the projections
of the other components, to a path in the boundary of the surface.
-/
def IsTrivialArc (T : Tangle F) (i : Fin T.numArcs) : Prop :=
  ∃ H : ℝ × ℝ → F, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = (T.arc i t).proj.1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (H (1, t))) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = (T.arc i 0).proj.1 ∧ H (s, 1) = (T.arc i 1).proj.1) ∧
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (∀ j u, H q ≠ (T.loop j u).proj.1) ∧
      ∀ j, j ≠ i → ∀ u ∈ Icc (0 : ℝ) 1, H q ≠ (T.arc j u).proj.1

/-- A loop is trivial if its projection is the boundary of an embedded closed disc in the
surface.
-/
def IsTrivialLoop (T : Tangle F) (i : Fin T.numLoops) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → F, Topology.IsEmbedding f ∧
    f '' {z | ‖(z : ℂ)‖ = 1} = range fun t => (T.loop i t).proj.1

/-- The framing points vertically upwards everywhere and the projection to the surface has no
double point. -/
def IsEmbeddedDiagram (T : Tangle F) : Prop :=
  (∀ i t, ∃ c > (0 : ℝ), (T.loop i t).vector = (0, c)) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (T.arc i t).vector = (0, c)) ∧
  (∀ i j s t, (T.loop i s).proj.1 = (T.loop j t).proj.1 → i = j ∧ ∃ k : ℤ, t = s + k) ∧
  (∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (T.loop i s).proj.1 ≠ (T.arc j t).proj.1) ∧
  ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (T.arc i s).proj.1 = (T.arc j t).proj.1 → i = j ∧ s = t

/-- The tangle represents a simple diagram: vertical framing, no double point and no trivial
component. The empty tangle does.
-/
def IsSimple (T : Tangle F) : Prop :=
  T.IsEmbeddedDiagram ∧ (∀ i, ¬T.IsTrivialLoop i) ∧ ∀ i, ¬T.IsTrivialArc i

end Tangle

/-- The tangle has positive order: of two ends on one boundary edge the one further along the
induced orientation is higher.

-/
def Tangle.IsPositivelyOrdered {S : MarkedSurface} (T : Tangle S.punctured) : Prop :=
  ∀ p q : T.End,
    S.BoundaryPrecedes ((T.endPoint p).proj.1 : S.carrier) ((T.endPoint q).proj.1 : S.carrier) →
      (T.endPoint p).height < (T.endPoint q).height

end Canon.Skein
