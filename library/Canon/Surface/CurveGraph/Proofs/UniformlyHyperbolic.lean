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

/-!
# The proof of `Surface.curveGraph_uniformly_hyperbolic_proved`

## Main results

* `Surface.curveGraph_uniformly_hyperbolic_proved`
-/

open Filter
open scoped MatrixGroups UpperHalfPlane Manifold Topology
open FareySet FareySet.Modular

namespace Surface

/-- The curve graph of a punctured surface is seventeen-hyperbolic. -/
theorem IsPuncturedSurface.curveGraph_isCentredHyperbolic_of_pos {S Sbar : Type}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).IsCentredHyperbolic (17 : ℝ) := by
  obtain ⟨Γ, p, hp, hi, hc⟩ := exists_isModularUniformization hS hn (by omega)
  obtain ⟨e⟩ := hS.nonempty_axisGraph_iso_curveGraph hp
  exact (hp.isSurfaceGroup.axisGraph_isCentredHyperbolic_of_index hi hc hn hgn).of_iso e

/-- The curve graph of a surface with `3 g - 3 + n ≥ 2` is seventeen-hyperbolic. -/
theorem IsPuncturedSurface.curveGraph_isCentredHyperbolic {S Sbar : Type}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).IsCentredHyperbolic (17 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hS.curveGraph_isCentredHyperbolic_of_punctured fun _ _ _ hκ =>
      hκ.curveGraph_isCentredHyperbolic_of_pos one_pos (by omega)
  · exact hS.curveGraph_isCentredHyperbolic_of_pos hn hgn

/-- Uniform hyperbolicity of curve graphs.

Route: Hatcher's surgery gives the unicorn paths `FareySet.Placement.unicornSet`; their triangles
are slim and centred (`FareySet.Placement.exists_compatible_mem_unicornSet`,
`FareySet.Placement.exists_centre_mem_unicornSet`), and they are stable under subpaths
(`FareySet.Placement.exists_subpath`). Hamenstädt's argument is
`SimpleGraph.exists_centre_le_seventeen`. The retraction of Masur and Minsky from arcs to curves is
made in `IsModularSurfaceGroup.axisGraph_isCentredHyperbolic`, where
`IsModularSurfaceGroup.exists_chain_or_arc` makes it Lipschitz; it also makes the curve graph
connected, which the source assumes (`FareySet.connected_of_arc_retraction`). That closed surfaces
are retracts of once punctured ones (Harer; Rafi and Schleimer) is
`IsPuncturedSurface.curveGraph_isCentredHyperbolic_of_punctured`. The comparison with slim triangles
(Short) is `SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic` and
`SimpleGraph.MetricGraph.isCentredHyperbolic_of_isSlimHyperbolic`.

Departures: surfaces with punctures are uniformised by subgroups of the modular group
(`exists_isModularUniformization`), and curves are handled as axes
(`IsPuncturedSurface.nonempty_axisGraph_iso_curveGraph`). Arcs are orbits of pairs of cusps, so the
bigon criterion for minimal position of arcs is not needed. The puncture lies outside finitely many
curves without needless crossings (`exists_disjoint_members`) instead of all closed geodesics. -/
theorem curveGraph_uniformly_hyperbolic_proved :
    (∀ (g n : ℕ), 5 ≤ 3 * g + n → ∀ (S Sbar : Type) [TopologicalSpace S] [TopologicalSpace Sbar]
        (ι : S → Sbar), IsPuncturedSurface ι g n →
          Nonempty (EssentialCurveClass S) ∧ (curveGraph S).Connected ∧
            (curveGraph S).IsCentredHyperbolic (17 : ℝ)) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (V : Type) (G : SimpleGraph V), G.Connected →
        ∀ k : ℝ, 0 ≤ k →
          (G.IsCentredHyperbolic k →
              EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph G) (A * k + B)) ∧
            (EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph G) k →
              G.IsCentredHyperbolic (A * k + B))) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ ∀ (g n : ℕ), 5 ≤ 3 * g + n →
        ∀ (S Sbar : Type) [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar),
          IsPuncturedSurface ι g n →
            EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ := by
  refine ⟨fun _ _ hgn _ _ _ _ _ hS => ⟨(hS.curveGraph_isCentredHyperbolic hgn).1.nonempty,
      (hS.curveGraph_isCentredHyperbolic hgn).1, hS.curveGraph_isCentredHyperbolic hgn⟩,
    ⟨19, 15, by norm_num, by norm_num, fun V G hG k hk => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩⟩,
    _, Nat.cast_nonneg _, fun _ _ hgn _ _ _ _ _ hS =>
      SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic
        (hS.curveGraph_isCentredHyperbolic hgn)⟩
  · exact (SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic h).1
  · intro x y z α β γ a b c hα hβ hγ s hs
    obtain ⟨q, hq, hd⟩ := (SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic h).2
      x y z α β γ a b c hα hβ hγ s hs
    refine ⟨q, hq, hd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    push_cast
    linarith [Nat.floor_le hk]
  · obtain ⟨hc, h⟩ := SimpleGraph.MetricGraph.isCentredHyperbolic_of_isSlimHyperbolic hG hk h
    refine ⟨hc, fun x y z p q r hp hq hr => ?_⟩
    obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, w, hw, hcw⟩ := h x y z p q r hp hq hr
    exact ⟨c, ⟨u, hu, by linarith⟩, ⟨v, hv, by linarith⟩, w, hw, by linarith⟩

end Surface
