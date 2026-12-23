/-
Proof of short-time existence, uniqueness and blow-up of Ricci flow on closed manifolds.
-/
import Canon.Lemmas.RicciFlow.Gluing
import Canon.Lemmas.RicciFlow.Continuation.Bounded
import Canon.Lemmas.RicciFlow.DeTurck.Existence
import Canon.Lemmas.RicciFlow.Uniqueness.Flows
import Canon.Riemannian.RicciFlow.Statements

/-!
# Ricci flow for short times: the proof

* `Riemannian.ricciFlow_shortTime_proved`: existence from every metric, uniqueness, and blow-up of
  the curvature at a finite maximal time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

/-- The proof of `Riemannian.ricciFlow_shortTime`.

Route: existence for a time depending only on the bounds of the initial metric
(`exists_uniform_time_isRicciFlowOn`) by DeTurck's trick: the Ricci–DeTurck flow exists
(`DeTurck.exists_isFlowOn`, by `Parabolic.QuasilinearSystem.exists_solution`) and is pulled back to
a Ricci flow (`DeTurck.IsFlowOn.exists_isRicciFlowOn`). Uniqueness is
`IsRicciFlowOn.eq_of_eq_zero`, from the evolution of the curvature in divergence form
(`RicciFlowUniqueness.exists_hasDivergenceEvolution`) by an energy inequality
(`RicciFlowUniqueness.eq_of_hasDivergenceEvolution`). Blow-up: a curvature bound at times close to
`T` holds on `[0, T)` (`IsRicciFlowOn.exists_curvatureNorm_le_of_frequently`), bounds the
derivatives of the curvature (`IsRicciFlowOn.exists_derivSq_le`), so the metrics form a bounded
family (`IsRicciFlowOn.isBoundedFamily_of_frequently`) and the flow continues
(`IsRicciFlowOn.exists_extension`).
Departures: the Ricci–DeTurck equation is solved as a system on a torus around an embedded copy of
`M` (`Ambient.exists_ambient`), and uniqueness uses Kotschwar's energy of the differences of two
metrics, their derivatives and curvatures in finitely many charts, not the harmonic map flow. -/
theorem ricciFlow_shortTime_proved (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    (∀ g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      ∃ T > 0, ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn g (Ico 0 T) ∧ g 0 = g₀) ∧
    (∀ (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn g₁ (Ico 0 T₁) → IsRicciFlowOn g₂ (Ico 0 T₂) → g₁ 0 = g₂ 0 →
        ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t) ∧
    (∀ (T : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x)),
      IsMaximalRicciFlow g T → ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : M, C < curvatureNorm (g t) x) := by
  have huniq : ∀ (T : ℝ) (h₁ h₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn h₁ (Ico 0 T) → IsRicciFlowOn h₂ (Ico 0 T) → h₁ 0 = h₂ 0 →
        ∀ t ∈ Ico 0 T, h₁ t = h₂ t := fun T h₁ h₂ H₁ H₂ h0 => H₁.eq_of_eq_zero H₂ h0
  have hex : ∀ G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)), IsBoundedFamily G → ∃ T > 0, ∀ g₀ ∈ G,
      ∃ h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn h (Ico 0 T) ∧ h 0 = g₀ := fun G hG => exists_uniform_time_isRicciFlowOn hG
  refine ⟨fun g₀ => ?_, fun T₁ T₂ g₁ g₂ h₁ h₂ h0 => h₁.eqOn_of_unique huniq h₂ h0, ?_⟩
  · obtain ⟨T, hT, hG⟩ := hex _ (isBoundedFamily_singleton g₀)
    exact ⟨T, hT, hG g₀ rfl⟩
  · intro T g hg C
    by_contra hC
    obtain ⟨T', hT', g', hg', heq⟩ := hg.1.exists_extension hex huniq
      (hg.1.isBoundedFamily_of_frequently hg.1.zero_lt ⟨C, (not_eventually.1 hC).mono
        fun t ht x => le_of_not_gt fun h => ht ⟨x, h⟩⟩)
    obtain ⟨t, ht, hne⟩ := hg.2 T' hT' g' hg'
    exact hne (heq t ht)

end Riemannian
