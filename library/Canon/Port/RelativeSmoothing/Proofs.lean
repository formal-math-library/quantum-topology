import Canon.Lemmas.Port.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Port.RelativeSmoothing.Statements

/-!
# Smoothing a homeomorphism of 3-manifolds in one chart, relative to a closed set: proof
-/

open Metric Set
open scoped Manifold ContDiff

namespace Port

/-- Relative local smoothing of a homeomorphism of 3-manifolds.

Route: `Port.Smoothing.exists_regular_union`: the cells of a fine grid are straightened by
dimension (`Port.Smoothing.exists_regular_near_rel`), handles by `Port.Smoothing.handleStraightens`,
with Hamilton's torus trick for zero-handles, Alexander's theorem for three-handles and the loop
theorem for two-handles. -/
theorem exists_homeomorph_regular_on_union_ball_proved {M N : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPF : ∀ p ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F p)
    {ι : EuclideanSpace ℝ (Fin 3) → M} (hι : Topology.IsOpenEmbedding ι)
    (hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) {R : ℝ} (hR : R < 1) :
    ∃ (T : M ≃ₜ M) (τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      (∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → τ y = y) ∧
      (∀ y, T (ι y) = ι (τ y)) ∧
      (∀ p ∉ ι '' closedBall 0 1, T p = p) ∧
      (∀ p ∈ P, T p = p) ∧
      ∀ p ∈ P ∪ ι '' closedBall 0 R, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (F ∘ T) p := by
  obtain ⟨T, τ, hτ, hT, hout, hfix, hreg⟩ :=
    Smoothing.exists_regular_union hι hιd F hP hPF hR
  exact ⟨T, τ, fun y hy => hτ y (by simpa [mem_ball_zero_iff] using hy), hT, hout,
    fun p hp => hfix hp, fun p hp => hreg hp⟩

end Port
