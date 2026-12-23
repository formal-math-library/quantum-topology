import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeCone

/-!
# The slope at Morse points of lower index

Morse points of lower index have the slope of the step, as nothing is asked of them.

## Main results

* `TangleGeneral.Higher.hasSlope_of_isMorse_of_lt`: Morse points of lower index.
-/

open Matrix CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {n i : ℕ} {J : CriticalData (n + 1)}

/-- **Morse points of lower index have the slope**: nothing is asked of them. -/
theorem hasSlope_of_isMorse_of_lt (hJ : J.IsRegular) {j : ℕ} (hm : J.IsMorse i) (hij : i < j) :
    HasSlope j J := by
  obtain ⟨-, M, hM, -, hoff, -⟩ := (CriticalData.isMorse_iff hJ).1 hm
  have key : ∀ {r : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      IsNegativeProjection J.hessianMatrix r Q → r ≤ i := fun {r Q} hQ ↦ by
    obtain ⟨hE, hE'⟩ := hM.transpose_and_mul_self_sub hQ hoff
    have h0 : 0 ≤ ((M - Q)ᵀ * (M - Q)).trace :=
      Finset.sum_nonneg fun a _ ↦ by
        simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
        exact Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
    rw [hE, hE', trace_sub, hM.trace_eq, hQ.trace_eq, sub_nonneg] at h0
    exact_mod_cast h0
  refine ⟨fun _ P hP ↦ absurd (key hP) hij.not_ge, fun i' hi' _ _ P hP ↦ ?_⟩
  exact absurd (hi' ▸ key hP) hij.not_ge

end TangleGeneral.Higher
