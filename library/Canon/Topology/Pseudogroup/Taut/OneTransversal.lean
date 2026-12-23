/-
Foliations of codimension one with one closed transversal through all leaves.
-/
import Canon.Topology.Pseudogroup.Taut

/-!
# Taut foliations with one transversal

A foliation of codimension one is taut in the strong sense when a single closed curve, everywhere
transverse to the leaves, meets every leaf.  Every leaf then meets such a curve, so the foliation
is taut; on a disconnected space the converse fails.

## Main definitions

* `Topology.Pseudogroup.IsTautWithOneTransversal I F`: one closed transversal meets every leaf.
-/

namespace Topology.Pseudogroup

open scoped _root_.Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] (I : ModelWithCorners ℝ V H) [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The foliation `F` of codimension one is **taut with one transversal**: some continuously
differentiable closed curve, everywhere transverse to the leaves, meets every leaf.

See more: standard textbooks
See more: kitayama-survey-thurston-norm p.9
Convention: asks C¹ leaves with continuous tangent planes, which transversality needs; the curve is a periodic C¹ map of the line and need not be embedded; no transverse orientation is asked, the source's foliations having one: elsewhere this is the default, and `IsCoorientable` adds it. -/
def IsTautWithOneTransversal (F : CodimensionFoliation n 1 M) : Prop :=
  ∃ γ, IsC1ClosedTransversal I F γ ∧ ∀ y, ∃ t, γ t ∈ leaf F y

end Topology.Pseudogroup
