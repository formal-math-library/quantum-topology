/-
The field of the stabilised ball runs through the ball with one suture.
-/
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Models.Stabilised.Saddles

/-!
# The stabilised field is gradient-like

Near the boundary the field and the level are those of the ball with one suture, so with the two
cancelling zeros it is gradient-like for it.

## Main results

* `Sutured.Stabilised.isGradientLike_field`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (ballSutured band)

theorem field_eq_zero_iff (q : ClosedBall 3) :
    field q = 0 ↔ q = lowerPoint ∨ q = upperPoint := by
  have h1 : field q = 0 ↔ ambientField q.val = 0 := by
    rw [← (ClosedBall.bijective_mvfderiv_val q).1.eq_iff, mvfderiv_val_field, map_zero]
  rw [h1, ambientField_eq_zero_iff q.norm_val_le]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · left; ext i; fin_cases i <;> simp [lowerPoint, axisPoint, h0, h1, h]
    · right; ext i; fin_cases i <;> simp [upperPoint, axisPoint, h0, h1, h]
  · rintro (rfl | rfl) <;> simp [lowerPoint, upperPoint, axisPoint]

theorem lowerPoint_ne_upperPoint : lowerPoint ≠ upperPoint := fun h => by
  have := congrArg (fun p : ClosedBall 3 => p.val 2) h
  simp [lowerPoint, upperPoint, axisPoint] at this
  linarith [scale_pos]

theorem plateau_one : plateau 1 = 0 := by
  rw [plateau_of_ge (by norm_num), sub_self]

theorem isBoundaryVector_field (q : ClosedBall 3) : ballSutured.IsBoundaryVector q (field q) := by
  by_cases hn : ‖q.val‖ = 1
  · have h : field q = Sutured.Test.ballFlow q := by
      rw [field, Sutured.Test.ballFlow, ambientField_eq_ambientFlow (by rw [hn]; norm_num)]
    rw [h]
    exact Sutured.Test.isBoundaryVector_ballFlow q
  · refine ⟨fun ⟨hP, _⟩ => absurd hP.1 hn, fun ⟨hP, _⟩ => absurd hP.1 hn, fun i z t _ h => ?_⟩
    refine absurd ?_ hn
    rw [← h]
    exact Sutured.Test.norm_bandPoint _

/-- The field with its height is gradient-like for the ball with one suture. -/
theorem isGradientLike_field :
    IsGradientLike ballSutured field height (fun _ : Fin 1 => lowerPoint)
      (fun _ : Fin 1 => upperPoint) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  refine ⟨contMDiff_field, contMDiff_height,
    ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, by
      simpa [Set.range_const] using lowerPoint_ne_upperPoint⟩, fun q => ?_,
    fun _ => isLowerSaddle_lowerPoint, fun _ => isUpperSaddle_upperPoint,
    ⟨height_mem_Icc, ?_, ?_, ?_⟩, ?_, isBoundaryVector_field⟩
  · rw [field_eq_zero_iff]
    simp [Set.range_const, or_comm]
  · rintro q ⟨hn, hz⟩
    have hA : lowerDefect q.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ + q.val 2) = 0 :=
        expNegInvGlue.zero_of_nonpos (by
          linarith [show (Real.sqrt 2)⁻¹ ≤ -q.val 2 by simpa using hz])
      simp [lowerDefect, hn, plateau_one, level_of_ge (show 1 / 8 ≤ ‖q.val‖ ^ 2 by
        rw [hn]; norm_num), this]
    have := defects_pos q.norm_val_le
    rw [hA, zero_add] at this
    rw [height, ambientHeight, hA, zero_sub, zero_add, neg_div, div_self this.ne']
  · rintro q ⟨hn, hz⟩
    have hB : upperDefect q.val = 0 := by
      have : expNegInvGlue ((Real.sqrt 2)⁻¹ - q.val 2) = 0 :=
        expNegInvGlue.zero_of_nonpos (by
          linarith [show (Real.sqrt 2)⁻¹ ≤ q.val 2 by simpa using hz])
      simp [upperDefect, hn, plateau_one, level_of_ge (show 1 / 8 ≤ ‖q.val‖ ^ 2 by
        rw [hn]; norm_num), this]
    have := defects_pos q.norm_val_le
    rw [hB, add_zero] at this
    rw [height, ambientHeight, hB, sub_zero, add_zero, div_self this.ne']
  · intro i z
    have hn : ‖(ballSutured.suture i z).val‖ = 1 := Sutured.Test.norm_bandPoint (z, 0)
    rw [height_eq_zero_iff, level_of_ge (by rw [hn]; norm_num)]
    simp [SuturedManifold.suture, ballSutured, band, Sutured.Test.bandPoint]
  · intro q hedge h0
    refine mfderiv_height_field_pos q (fun hn h2 => ?_) h0
    have hA : q ∈ ballSutured.annuli := by
      rw [Sutured.Test.annuli_ballSutured]
      refine ⟨hn, abs_le_of_sq_le_sq ?_ hc.le⟩
      linarith [Sutured.Test.two_mul_inv_sqrt_two_sq]
    obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hA
    change (band (z, t)).val 2 ^ 2 = 1 / 2 at h2
    rw [Sutured.Test.sq_band_two, div_eq_iff (by positivity)] at h2
    rcases sq_eq_one_iff.1 (show t ^ 2 = 1 by linarith) with rfl | rfl
    exacts [hedge ⟨i, z, Or.inr rfl⟩, hedge ⟨i, z, Or.inl rfl⟩]

end Sutured.Stabilised
