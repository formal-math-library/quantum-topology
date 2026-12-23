import Canon.Topology.Pseudogroup.Leaf
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Co-orientable and taut foliations of codimension one

A foliation of codimension one is co-orientable when its leaves have a consistent transverse
direction, and taut when every leaf meets a closed curve that is everywhere transverse to the
leaves.  For a foliation that is only continuous, transverse is read topologically; for a
foliation with differentiable leaves and a continuous field of tangent planes, the curve is
differentiable and its velocity never lies in the tangent plane.

## Main definitions

* `Topology.Pseudogroup.IsCoorientable F`: the foliation `F` has a transverse orientation.
* `Topology.Pseudogroup.IsClosedTransversal F γ`: `γ` is a closed curve topologically transverse
  to `F`.
* `Topology.Pseudogroup.IsTopologicallyTaut F`: every leaf meets such a curve.
* `Topology.Pseudogroup.HasContinuousTangentField I F`: the leaves are `C¹` immersed and their
  tangent planes vary continuously.
* `Topology.Pseudogroup.IsC1ClosedTransversal I F γ`: `γ` is a `C¹` closed curve whose velocity
  is nowhere tangent to the leaves.
* `Topology.Pseudogroup.IsTaut I F`: the leaves are `C¹` with continuous tangent planes and every
  leaf meets such a curve.
* `Topology.Pseudogroup.IsSmoothFoliation I F`: the foliation has smooth charts.
-/

namespace Topology.Pseudogroup

open scoped _root_.Manifold _root_.Topology ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The transition from the chart `φ` to the chart `ψ` keeps the transverse direction: near each
point where it is defined, a larger transverse coordinate in `φ` gives a larger one in `ψ`. -/
def PreservesTransverseDirection
    (φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))) :
    Prop :=
  ∀ z ∈ (φ.symm.trans ψ).source, ∃ U ∈ 𝓝 z, ∀ p ∈ U, ∀ q ∈ U,
    p.2 0 < q.2 0 → ((φ.symm.trans ψ) p).2 0 < ((φ.symm.trans ψ) q).2 0

/-- The foliation `F` of codimension one is **co-orientable**: some of its charts cover the
space and all transition maps between them keep the transverse direction, so that the lines
transverse to the leaves carry an orientation.

See more: standard textbooks
Convention: a transverse orientation is read in the charts, as the transverse coordinate increasing under every change of chart; this is defined for continuous foliations, and where the leaves have a continuous tangent plane field it is an orientation of the line bundle TM/TF. -/
def IsCoorientable (F : CodimensionFoliation n 1 M) : Prop :=
  ∃ S ⊆ F.charts, (∀ x, ∃ φ ∈ S, x ∈ φ.source) ∧
    ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ

/-- The curve `γ` is a **closed transversal** of the foliation `F` of codimension one: it is
continuous, of period `1`, and everywhere topologically transverse to `F`: in every chart, the
transverse coordinate along `γ` is strictly monotone near each parameter.

See more: standard textbooks
Convention: a closed curve is a periodic map of the line, of period 1, and need not be injective; transverse is topological: the transverse coordinate is locally strictly increasing or locally strictly decreasing along the curve. -/
def IsClosedTransversal (F : CodimensionFoliation n 1 M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧ Function.Periodic γ 1 ∧
    ∀ t, ∀ φ ∈ F.charts, γ t ∈ φ.source → ∃ δ > 0,
      StrictMonoOn (fun s => (φ (γ s)).2 0) (Set.Ioo (t - δ) (t + δ)) ∨
        StrictAntiOn (fun s => (φ (γ s)).2 0) (Set.Ioo (t - δ) (t + δ))

/-- The foliation `F` of codimension one is **taut** in the topological sense: every leaf meets
a closed transversal.  This is tautness for foliations of class `C⁰`.

See more: standard textbooks
Convention: leaf by leaf, where some authors ask one curve for all leaves; on a compact connected space, as a closed connected manifold is, the two are equivalent, which the tests prove; elsewhere, outside the setting of tautness, the leafwise condition is the default. -/
def IsTopologicallyTaut (F : CodimensionFoliation n 1 M) : Prop :=
  ∀ x, ∃ γ, IsClosedTransversal F γ ∧ ∃ t, γ t ∈ leaf F x

section Differentiable

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) [ChartedSpace H M] [IsManifold I 1 M]
  {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The chart `φ` is `C¹` along the leaves: each of its plaques `u ↦ φ.symm (u, y)` is a
differentiable immersion, and the derivative in `u` depends continuously on `(u, y)`. -/
def IsLeafwiseC1Chart (φ : OpenPartialHomeomorph M (E × N)) : Prop :=
  (∀ p ∈ φ.target, MDifferentiableAt 𝓘(ℝ, E) I (fun u => φ.symm (u, p.2)) p.1 ∧
      Function.Injective (mfderiv 𝓘(ℝ, E) I (fun u => φ.symm (u, p.2)) p.1)) ∧
    ContinuousOn
      (fun q : (E × N) × E =>
        tangentMap 𝓘(ℝ, E) I (fun u => φ.symm (u, q.1.2)) ⟨q.1.1, q.2⟩)
      (φ.target ×ˢ Set.univ)

/-- The foliation `F` of a manifold has **`C¹` leaves and a continuous tangent plane field**:
around every point it has a chart whose plaques are `C¹` immersions with derivative continuous
on the chart.  The tangent plane of the leaf at a point is then the image of this derivative,
and it varies continuously with the point.

See more: standard textbooks
Convention: foliations of class C^(1,0): charts continuous, C¹ along the plaques with derivative continuous in all variables; every foliation with C¹ charts is one. -/
def HasContinuousTangentField (F : (horizontal E N).Manifold M) : Prop :=
  ∀ x, ∃ φ ∈ F.charts, x ∈ φ.source ∧ IsLeafwiseC1Chart I φ

/-- The curve `γ` is a **`C¹` closed transversal** of the foliation `F`: `F` has `C¹` leaves with
a continuous tangent plane field, and `γ` is continuously differentiable, of period `1`, and at
each parameter its velocity does not lie in the tangent plane of the leaf, the image of the
derivative of a plaque of a chart that is `C¹` along the leaves.

See more: standard textbooks
Convention: only a foliation with C¹ leaves and continuous tangent planes has such transversals; a closed curve is a periodic map of the line, of period 1. -/
def IsC1ClosedTransversal (F : (horizontal E N).Manifold M) (γ : ℝ → M) : Prop :=
  HasContinuousTangentField I F ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ Function.Periodic γ 1 ∧
    ∀ t, ∀ φ ∈ F.charts, IsLeafwiseC1Chart I φ → γ t ∈ φ.source →
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : V) ∉
        Set.range fun v : E =>
          (mfderiv 𝓘(ℝ, E) I (fun u => φ.symm (u, (φ (γ t)).2)) (φ (γ t)).1 v : V)

/-- The foliation `F` of codimension one is **taut**: it has `C¹` leaves with a continuous
tangent plane field and for every leaf there is a closed curve that meets it and is everywhere
transverse to the leaves.  On a compact connected space with `C¹` charts there is then one such curve
that meets all leaves, embedded from dimension three on.

See more: standard textbooks
Convention: for foliations with C¹ leaves and continuous tangent planes; leaf by leaf, where some authors ask one curve, which on a compact connected space then exists as a topological transversal (tested); a transverse orientation is not part of tautness and is `IsCoorientable`. -/
def IsTaut (F : CodimensionFoliation n 1 M) : Prop :=
  HasContinuousTangentField I F ∧
    ∀ x, ∃ γ, IsC1ClosedTransversal I F γ ∧ ∃ t, γ t ∈ leaf F x

/-- The foliation `F` of a smooth manifold is **smooth**: around every point it has a chart
that is a diffeomorphism onto an open subset of the model.

See more: standard textbooks
Convention: the foliation is given as a structure of charts up to compatibility; it is smooth when smooth charts of the structure cover the manifold. -/
def IsSmoothFoliation [IsManifold I ∞ M] (F : (horizontal E N).Manifold M) : Prop :=
  ∀ x, ∃ φ ∈ F.charts, x ∈ φ.source ∧
    ContMDiffOn I 𝓘(ℝ, E × N) ∞ φ φ.source ∧ ContMDiffOn 𝓘(ℝ, E × N) I ∞ φ.symm φ.target

end Differentiable

end Topology.Pseudogroup
