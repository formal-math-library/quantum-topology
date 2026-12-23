import Canon.CobordismGeneral.FramedFunctions.Proofs.OpenAdapted
import Canon.TangleGeneral.FramedFunctions.Proofs.LineJets
import Canon.TangleGeneral.Smoothing.Proofs.PointsOpen

/-!
# Adapted data in one variable as framed heights

In one variable the flag has one pivot level and every vector is a pivot, so data are adapted
when a nonpositive second derivative has a label that does not vanish and a vanishing one has a
label with the sign of the third derivative.  A chart thus gives framed height data exactly when
its data are adapted if it is critical.

## Main results

* `TangleGeneral.FramedFunctions.isAdapted_one_iff`: adapted jets in one variable.
* `TangleGeneral.FramedFunctions.lineData_mem_iff_isAdaptedData`: the statement for charts.
-/

open Canon.Bordism CobordismGeneral CobordismGeneral.FramedFunctions
open TangleGeneral.Generation (framedHeightData)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace TangleGeneral.FramedFunctions

/-- **Adapted jets of one variable.** -/
theorem isAdapted_one_iff {H : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ}
    {T : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ}
    {ℓ : (Fin 1 → ℝ) →L[ℝ] ℝ} :
    IsAdapted H T ℓ ↔ (H 1 1 ≤ 0 → ℓ 1 ≠ 0) ∧ (H 1 1 = 0 → 0 < T 1 1 1 * ℓ 1) := by
  have hpivot : ∀ u : Fin 1 → ℝ, IsPivot H 0 u := fun u ↦
    ⟨mem_flag_of_le le_rfl u, fun v hv ↦ by simp [eq_zero_of_mem_flag_zero hv]⟩
  refine ⟨fun h ↦ ⟨fun hH ↦ h.1 0 one_pos 1 one_ne_zero (hpivot 1) hH, fun hH ↦
    h.2 1 one_ne_zero (ContinuousLinearMap.ext fun v ↦ ?_)⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [eq_apply_zero_smul_one v, map_smul, hH]
    simp
  · intro j hj u hu _ hle
    rw [eq_apply_zero_smul_one u] at hu hle ⊢
    have hu0 : u 0 ≠ 0 := (smul_ne_zero_iff.1 hu).1
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at hle ⊢
    exact mul_ne_zero hu0 (h1 (nonpos_of_mul_nonpos_right hle (mul_self_pos.2 hu0)))
  · intro u hu hker
    rw [eq_apply_zero_smul_one u] at hu hker ⊢
    have hu0 : u 0 ≠ 0 := (smul_ne_zero_iff.1 hu).1
    have hH : H 1 1 = 0 := by simpa [hu0] using DFunLike.congr_fun hker 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show u 0 * (u 0 * (u 0 * T 1 1 1)) * (u 0 * ℓ 1) = (u 0 ^ 2) ^ 2 * (T 1 1 1 * ℓ 1) by ring]
    exact mul_pos (by positivity) (h2 hH)

variable {c : (Fin 1 → ℝ) → Ambient 1} {L : Type} {π : L → (Fin 1 → ℝ) →L[ℝ] ℝ}

/-- **Adapted data as framed heights.** The first three derivatives of the time of a chart along
its line and the value of the covector of the label on the vector of ones are framed height data
exactly when the data of the chart are adapted if it is critical. -/
theorem lineData_mem_iff_isAdaptedData (hc : ContDiffAt ℝ 3 (fun ξ ↦ (c ξ).2 0) 0) (a : L) :
    (timeDeriv c 1, timeDeriv c 2, timeDeriv c 3, π a 1) ∈ framedHeightData ↔
      (fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last 0)) 0 = 0 →
        IsAdaptedData π (criticalData (n := 0) c a)) := by
  rw [fderiv_time_one_eq_zero_iff (hc.differentiableAt (by simp))]
  by_cases h1 : timeDeriv c 1 = 0
  swap
  · exact iff_of_true (Or.inl h1) fun h ↦ absurd h h1
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  constructor
  · intro h _
    refine ⟨p.smulRight (timeDeriv c 2 • p), p.smulRight (p.smulRight (timeDeriv c 3 • p)),
      fun v w ↦ ?_, fun v ↦ ?_, isAdapted_one_iff.2 ?_, trivial⟩
    · rw [hessian_criticalData_one hc]
      simp [p]
      ring
    · rw [cubic_criticalData_one hc h1]
      simp [p]
      ring
    · suffices (timeDeriv c 2 ≤ 0 → π a 1 ≠ 0) ∧
          (timeDeriv c 2 = 0 → 0 < timeDeriv c 3 * π a 1) by
        simpa [p, criticalData] using this
      rcases h with h | h | ⟨h, hl⟩ | h
      · exact absurd h1 h
      · exact ⟨fun hle ↦ absurd hle h.not_ge, fun h0 ↦ absurd h0 h.ne'⟩
      · exact ⟨fun _ ↦ hl, fun h0 ↦ absurd h0 h.ne⟩
      · exact ⟨fun _ ↦ right_ne_zero_of_mul h.ne', fun _ ↦ h⟩
  · intro h
    obtain ⟨H, T, hH, hT, ha, -⟩ := h h1
    have hH1 : H 1 1 = timeDeriv c 2 := by simp [hH, hessian_criticalData_one hc]
    have hT1 : T 1 1 1 = timeDeriv c 3 := by simp [hT, cubic_criticalData_one hc h1]
    obtain ⟨hl, h3⟩ := isAdapted_one_iff.1 ha
    rw [hH1] at hl h3
    rw [hT1] at h3
    rcases lt_trichotomy (timeDeriv c 2) 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h2, hl h2.le⟩))
    · exact Or.inr (Or.inr (Or.inr (h3 h2)))
    · exact Or.inr (Or.inl h2)

end TangleGeneral.FramedFunctions
