import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMember

/-!
# The critical points of birth members

The differential of the height of a birth member vanishes exactly at the points of the axis over
the critical points of the profile, and these lie over the axis of the plane at the value of the
profile.

## Main results

* `TangleGeneral.Higher.Member.slope_eq_zero_iff_axis`: the critical points.
-/

open Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {M : Member k n l} {p : Fin (n + 1)}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The critical points of a birth member**: the points of the axis over those of the profile. -/
theorem Member.slope_eq_zero_iff_axis (hμ : ContDiff ℝ ∞ μ)
    (hheight : M.height = birthHeight p μ) (τ : Fin (n + 1) → ℝ) (s : Fin (l + 1) → ℝ) :
    M.slope (τ, s) = 0 ↔ τ = Pi.single p (τ p) ∧ deriv (fun X ↦ μ (X, s)) (τ p) = 0 := by
  rw [← fderiv_birthHeight_eq_zero_iff hμ τ s]
  have h : ∀ v, M.slope (τ, s) v = fderiv ℝ (birthHeight p μ) (τ, s) (v, 0) := fun v ↦ by
    simp [Member.slope, hheight]
  exact ⟨fun e v ↦ by rw [← h, e]; rfl, fun e ↦ ContinuousLinearMap.ext fun v ↦ (h v).trans (e v)⟩

/-- The point of a birth member over a point of the axis lies at the value of the profile. -/
theorem Member.sheet_path_axis_last (hheight : M.height = birthHeight p μ) (X : ℝ)
    (s : Fin (l + 1) → ℝ) :
    M.sheet.path (Pi.single p X, s) (Fin.last (k + n)) = μ (X, s) :=
  (M.sheet_path_last _).trans (by rw [hheight]; exact birthHeight_single X s)

variable {kk kk' : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

end TangleGeneral.Higher
