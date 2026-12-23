import Canon.TangleGeneral.Higher.Proofs.Birth.ShearFollowData

/-!
# Data along an axis after magnifying the last time

Let a change of the coordinates keep all but the last time, magnify at a point of the axis the
Hessian across the axis by `1 + a` and keep the sign of the third derivative along it, and let
velocity and mark follow its differential.  The frames orthonormal for the two marks correspond
with the same labels, and the data for a second derivative `c` along the axis are a positive
multiple of those for `c / (1 + a)` before, up to a positive factor of the cubic term.  So data
which lie in the class of births for all second derivatives between zero and the one of the height
still do, when the new second derivative is between zero and `1 + a` times the old one.

## Main results

* `TangleGeneral.Higher.HasAxisDataAt.of_scaled_le`: the data stay in the class.
* `TangleGeneral.Higher.HasAxisDataAt.of_scaled`: so they do when the profile is kept.
-/

open Set Matrix Canon.Bordism CobordismGeneral CobordismGeneral.Generation
open scoped ContDiff Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {μ : Mark k n}
  {V V' : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f f' : Coord (n + 1) → ℝ} {X a : ℝ}

/-- **The data stay in the class of births** when the height is magnified across the axis, the
second derivative along it grows no more and the third keeps its sign. -/
theorem HasAxisDataAt.of_scaled_le {c₂ r : ℝ} (h : HasAxisDataAt p (IsPairClass g j) μ V f X)
    (ha : 0 ≤ a) (hc₂ : c₂ ∈ uIcc 0 ((1 + a) * deriv (deriv (axisRestriction f p)) X))
    {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hD : IsUnit D)
    (hkeep : ∀ z i, i ≠ Fin.last (k + n) → (D *ᵥ z) i = z i) (hV : ∀ u, V' u = D *ᵥ V u)
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ f') (Pi.single p X) u v =
      (1 + a) * fderiv ℝ (fderiv ℝ f) (Pi.single p X) u v -
        ((1 + a) * deriv (deriv (axisRestriction f p)) X - c₂) * (u p * v p))
    (h₂ : deriv (deriv (axisRestriction f' p)) X = c₂) (hr : 0 < r)
    (h₃ : iteratedDeriv 3 (axisRestriction f' p) X = r * iteratedDeriv 3 (axisRestriction f p) X) :
    HasAxisDataAt p (IsPairClass g j) (μ.pushMatrix D) V' f' X := by
  refine hasAxisDataAt_iff.2 fun c hc ↦ ?_
  have hpos : 0 < 1 + a := add_pos_of_pos_of_nonneg one_pos ha
  rw [h₂] at hc
  have hc' : c / (1 + a) ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) X) := by
    have hcu := uIcc_subset_uIcc left_mem_uIcc hc₂ hc
    rcases mem_uIcc.1 hcu with ⟨l₁, l₂⟩ | ⟨l₁, l₂⟩
    · exact mem_uIcc.2 (Or.inl ⟨div_nonneg l₁ hpos.le, (div_le_iff₀' hpos).2 l₂⟩)
    · exact mem_uIcc.2 (Or.inr ⟨(le_div_iff₀' hpos).2 l₁,
        div_nonpos_of_nonpos_of_nonneg l₂ hpos.le⟩)
  refine (hasAxisDataAt_iff.1 h _ hc').of_pushed hD hkeep hV hpos (fun u v ↦ ?_) fun b hb ↦ ?_
  · rw [hH, h₂]
    field_simp
    ring
  · rw [h₃, mul_left_comm]
    exact mul_pos hr hb

/-- **The data stay in the class of births** when the height is magnified across the axis. -/
theorem HasAxisDataAt.of_scaled (h : HasAxisDataAt p (IsPairClass g j) μ V f X) (ha : 0 ≤ a)
    {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hD : IsUnit D)
    (hkeep : ∀ z i, i ≠ Fin.last (k + n) → (D *ᵥ z) i = z i) (hV : ∀ u, V' u = D *ᵥ V u)
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ f') (Pi.single p X) u v =
      (1 + a) * fderiv ℝ (fderiv ℝ f) (Pi.single p X) u v -
        a * deriv (deriv (axisRestriction f p)) X * (u p * v p))
    (h₂ : deriv (deriv (axisRestriction f' p)) X = deriv (deriv (axisRestriction f p)) X)
    (h₃ : iteratedDeriv 3 (axisRestriction f' p) X = iteratedDeriv 3 (axisRestriction f p) X) :
    HasAxisDataAt p (IsPairClass g j) (μ.pushMatrix D) V' f' X := by
  refine h.of_scaled_le ha ?_ hD hkeep hV (fun u v ↦ (hH u v).trans (by ring)) h₂ one_pos
    (h₃.trans (one_mul _).symm)
  rcases le_total 0 (deriv (deriv (axisRestriction f p)) X) with h0 | h0
  · exact mem_uIcc.2 (Or.inl ⟨h0, le_mul_of_one_le_left h0 (le_add_of_nonneg_right ha)⟩)
  · exact mem_uIcc.2 (Or.inr ⟨mul_le_of_one_le_left h0 (le_add_of_nonneg_right ha), h0⟩)

end TangleGeneral.Higher
