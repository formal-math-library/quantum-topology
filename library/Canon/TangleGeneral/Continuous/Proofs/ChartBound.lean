import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace

/-!
# Coordinates sufficient for a family of bordisms

If the points of a family of bordisms have no coordinates beyond the first `e`, then the family
and each of its parts are fibrewise submanifolds in these coordinates: no further condition is
needed for the bound.

## Main results

* `TangleGeneral.Continuous.isFibrewiseSubmanifold_preimage_inclPoint`
* `TangleGeneral.Continuous.isChartBound_of_zero`
-/

open Set Canon Canon.Bordism
open CobordismLow.Generic (IsChartBound)

namespace TangleGeneral.Continuous

variable {D n l e : ℕ} {M : Set (Point n l)}

/-- A fibrewise submanifold in many coordinates without coordinates beyond the first `e` is one in
these. -/
theorem isFibrewiseSubmanifold_preimage_inclPoint {N : ℕ} (hle : e ≤ N)
    (hzero : ∀ p ∈ M, ∀ j, e ≤ j → p.1.1 j = 0)
    (hM : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M)) :
    IsFibrewiseSubmanifold D (inclPoint e ⁻¹' M) := by
  let ι : (Fin e → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (projLinear n N).comp (inclLinear n e)
  have hincl : ∀ q, inclPoint (l := l) N (Prod.map ι id q) = inclPoint e q := fun q ↦ by
    rw [inclPoint_eq (N := e),
      show Prod.map ι id q = (projLinear n N (inclLinear n e q.1), q.2) from rfl]
    refine inclPoint_projLinear (p := (inclLinear n e q.1, q.2)) fun j hj ↦ ?_
    simp [inclLinear, show ¬ j < e by omega]
  refine isFibrewiseSubmanifold_of_image ι ((projLinear n e).comp (inclLinear n N))
    (fun v ↦ ?_) ?_
  · refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [ι, projLinear, inclLinear, j.isLt.trans_le hle]
  · convert hM using 1
    ext q
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, hincl]
    · obtain ⟨x, hx⟩ := exists_inclPoint (hzero _ hq)
      refine ⟨x, show inclPoint e x ∈ M from hx ▸ hq, inclPoint_injective ?_⟩
      rw [hincl, hx]

section ChartBound

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Coordinates beyond which all points vanish are sufficient. -/
theorem isChartBound_of_zero (σ : BordismFamily n m k a.len)
    (h : ∀ p ∈ σ.total, ∀ j, e ≤ j → p.1.1 j = 0) : IsChartBound σ e where
  zero := h
  part β := by
    obtain ⟨N, hN⟩ := (σ.isBordismFamily β).exists_chart_le
    exact isFibrewiseSubmanifold_preimage_inclPoint (Nat.le_add_right e N)
      (fun p hp ↦ h p (mem_iUnion.2 ⟨β, hp⟩)) (hN _ (Nat.le_add_left N e)).2
  total := by
    obtain ⟨N, hN⟩ := σ.isBordismFamily_total.exists_chart_le
    exact isFibrewiseSubmanifold_preimage_inclPoint (Nat.le_add_right e N) h
      (hN _ (Nat.le_add_left N e)).2

end ChartBound

end TangleGeneral.Continuous
