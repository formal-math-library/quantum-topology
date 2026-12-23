import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SaddleValue
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.VolumeBounds

/-!
# The volume of the double twist knots

The volume of a hyperbolic double twist knot is the value of its potential at the saddle.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.IsCritical.toReal_volume_eq`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure KashaevVolumeConjecture.TwistKnots
open scoped Manifold Real

namespace KashaevVolumeConjecture.DoubleTwist

variable {k n : ℤ} {w₁ w₂ : ℂ}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The volume of a double twist knot is the value of the potential at the saddle.** -/
theorem IsCritical.toReal_volume_eq (hw : IsCritical k (2 * n : ℤ) 1 1 w₁ w₂)
    (hv : π * (3 / 4) ≤ shapeValue w₁ + shapeValue w₂) (hk : 3 ≤ |k|) (hn : 2 ≤ |n|)
    (h : Knot.IsDoubleTwist k (2 * n) K) (hK : K.IsHyperbolic) :
    (Hyperbolic.volume ↥K.complement).toReal = 2 * (shapeValue w₁ + shapeValue w₂) := by
  obtain ⟨S, hΓ, hS⟩ := hK
  rw [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, t, hst, hV⟩ := exists_isShapePair hk hn h hΓ hS
    have h0 : shapeValue 0 ≤ shapeValue w₁ + shapeValue w₂ := by
      have h1 := shapeValue_eq (z := 0) (by simp)
      rw [Complex.zero_re, Complex.zero_im, zero_mul, add_zero] at h1
      exact h1.trans_le ((mul_le_mul_of_nonneg_left rateLevel_zero_lt.le Real.pi_pos.le).trans hv)
    rw [hV]
    exact mul_le_mul_of_nonneg_left ((hw.abs_octahedronValue_add_le hw.im_add_neg.le
      hw.re_innerSlope_lt.le (fun e => hst.mul_sq_ne_one (by rw [e]; norm_num)) hst.ne hst.first
      hst.second).trans_eq (max_eq_left h0)) zero_le_two
  · obtain ⟨s, t, hs, ht, hmul, hne, e₁, e₂, hV⟩ := IsCritical.exists_shapes (m := 1) (n := 1)
      (by exact_mod_cast hw) one_ne_zero one_ne_zero
    have h1 : ∀ {z : ℂ}, 0 < z.im → z ^ 2 ≠ 1 := fun hz e => by
      rw [sq, mul_self_eq_one_iff] at e
      rcases e with rfl | rfl <;> simp at hz
    have hst : IsShapePair k (2 * n) s t :=
      { left_ne_zero := fun e => by simp [e] at hs
        right_ne_zero := fun e => by simp [e] at ht
        left_sq_ne_one := h1 hs
        right_sq_ne_one := h1 ht
        mul_sq_ne_one := fun e => by
          rw [sq, mul_self_eq_one_iff, or_iff_left hmul] at e
          rw [eq_inv_of_mul_eq_one_left e, Complex.inv_im, div_pos_iff] at hs
          have := Complex.normSq_nonneg t
          rcases hs with hs | hs <;> linarith
        ne := hne
        first := e₁
        second := e₂ }
    rw [← hV]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
      (hst.le_volume hk hn h hΓ hS)

end KashaevVolumeConjecture.DoubleTwist

end
