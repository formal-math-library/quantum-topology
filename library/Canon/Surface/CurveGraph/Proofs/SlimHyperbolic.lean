import Canon.Surface.CurveGraph.Statements
import Canon.Bridge.Proofs.Surface.CurveGraph.AxisCurveGraph
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Bridge.Proofs.Surface.FlatCover.Loxodromic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredIso
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredOfSlim
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim
import Canon.Lemmas.Geometry.Hyperbolic.Graph.TranslationLength
import Canon.Lemmas.Surface.CurveGraph.AxisGraphPunctured
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Surface.CurveGraph.Proofs.UniformlyHyperbolic

/-!
# The proof of `Surface.curveGraph_isSlimHyperbolic_proved`

## Main results

* `Surface.curveGraph_isSlimHyperbolic_proved`
-/

open Filter
open scoped MatrixGroups UpperHalfPlane Manifold Topology
open FareySet FareySet.Modular

namespace Surface

/-- Hyperbolicity of the curve graph.

Route: departure from Masur and Minsky. They show that a coarsely transitive family of contracting
paths makes a space hyperbolic, and that Teichmüller geodesics give such a family, by nested train
tracks. None of this is used: the proof here is the uniform argument of Hensel, Przytycki and Webb
by unicorn paths (`IsPuncturedSurface.curveGraph_isCentredHyperbolic`), with
`SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic` for the realisation. -/
theorem curveGraph_isSlimHyperbolic_proved {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] (ι : S → Sbar) (g n : ℕ) (hS : IsPuncturedSurface ι g n)
    (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).Connected ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ :=
  ⟨(hS.curveGraph_isCentredHyperbolic hgn).1, _, Nat.cast_nonneg _,
    SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic
      (hS.curveGraph_isCentredHyperbolic hgn)⟩

end Surface
