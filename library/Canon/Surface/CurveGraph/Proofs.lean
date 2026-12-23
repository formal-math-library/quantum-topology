/-
Proofs of the hyperbolicity of curve graphs and of the loxodromy of pseudo-Anosov classes.
-/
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
import Canon.Surface.CurveGraph.Proofs.SlimHyperbolic

/-!
# Hyperbolicity of curve graphs: proofs

* `Surface.curveGraph_isSlimHyperbolic_proved`, `Surface.curveGraph_uniformly_hyperbolic_proved`.
* `Surface.isLoxodromic_curveGraphAction_of_isPseudoAnosovClass_proved`.
-/

open Filter
open scoped MatrixGroups UpperHalfPlane Manifold Topology
open FareySet FareySet.Modular

namespace Surface

/-- Pseudo-Anosov mapping classes act loxodromically on the curve graph.

Route: the curve graph is connected and hyperbolic by `Surface.curveGraph_isSlimHyperbolic_proved`,
and its automorphisms keep distances by `SimpleGraph.Iso.dist_map`. Departure: Masur and Minsky nest
the train tracks around the stable lamination, with Penner's transition matrices and their lemmas on
diagonal extensions. Here the pair of measured foliations is lifted to a flat universal cover
(`IsPuncturedSurface.exists_flatCover_stretch`) and the classes whose deck transformations separate
the leaves through the ends of a long horizontal segment are nested by a power of the map
(`IsPseudoAnosovClass.exists_linear_le_dist`); the translation length is that of a graph
automorphism (`SimpleGraph.exists_translationLength`). -/
theorem isLoxodromic_curveGraphAction_of_isPseudoAnosovClass_proved {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).Connected ∧
      (∃ δ : ℝ, 0 ≤ δ ∧ EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ) ∧
      (∀ (f : HomeoMod o (∅ : Set S)) (α β : EssentialCurveClass S),
        (curveGraph S).dist (curveGraphAction o f α) (curveGraphAction o f β) =
          (curveGraph S).dist α β) ∧
      ∀ f : HomeoMod o (∅ : Set S), ∃ τ : ℝ,
        (∀ α : EssentialCurveClass S,
          Tendsto (fun k : ℕ => ((curveGraph S).dist α (curveGraphAction o (f ^ k) α) : ℝ) / k)
            atTop (𝓝 τ)) ∧
        (IsPseudoAnosovClass ι f →
          0 < τ ∧
          (∀ (α : EssentialCurveClass S) (k : ℤ),
            τ * |(k : ℝ)| ≤ (curveGraph S).dist α (curveGraphAction o (f ^ k) α)) ∧
          SimpleGraph.IsLoxodromic (curveGraphAction o f)) := by
  obtain ⟨hG, hslim⟩ := curveGraph_isSlimHyperbolic_proved ι g n hS hgn
  refine ⟨hG, hslim, fun f α β => SimpleGraph.Iso.dist_map _ hG α β, fun f => ?_⟩
  obtain ⟨τ, hlim, hle, hlox⟩ := SimpleGraph.exists_translationLength (curveGraphAction o f) hG
  refine ⟨τ, fun α => by simpa only [map_pow] using hlim α, fun hf => ?_⟩
  have hpos : 0 < τ := by
    obtain ⟨α, a, b, ha, hk⟩ :=
      hf.exists_linear_le_dist hS hgn hG
    have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k two_pos) tendsto_id
    refine (half_pos ha).trans_le (le_of_tendsto_of_tendsto
      (f := fun k : ℕ => (a - b / k) / 2) ?_ ((hlim α).comp h2) ?_)
    · simpa using (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat b)).div_const 2
    · filter_upwards [eventually_gt_atTop 0] with k hk0
      have := hk k
      rw [map_pow] at this
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
      simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      linarith
  exact ⟨hpos, fun α k => by simpa only [map_zpow] using hle α k, hG, hlox hpos⟩

end Surface
