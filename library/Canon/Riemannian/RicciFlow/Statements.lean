/-
Short-time existence, uniqueness and blow-up of Ricci flow on closed manifolds.
-/
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.RicciFlow

/-!
# Ricci flow for short times

On a closed manifold every smooth metric starts a Ricci flow, two flows from the same metric
agree, and the curvature of a maximal flow with finite end time becomes unbounded at that time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

/-- **Short-time Ricci flow.** On a closed smooth manifold: from every smooth Riemannian metric
`g₀` there is a Ricci flow on some `[0, T)`, `T > 0`, equal to `g₀` at time `0`; two Ricci flows
on `[0, T₁)` and `[0, T₂)` that agree at time `0` agree at all common times; and for a maximal
flow on `[0, T)` with `T` finite the supremum over the manifold of `|Rm|` tends to infinity as
`t → T`.

Catalogue: qt-thm-w-step-short-time-ricci-flow -/
theorem ricciFlow_shortTime (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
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
      IsMaximalRicciFlow g T → ∀ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : M, C < curvatureNorm (g t) x) :=
  sorry

end Riemannian
