import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.SaddleValue
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BlochWigner
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# The real part of the critical value as a sum of two Bloch–Wigner values

At a critical point the linear and quadratic terms of the potential cancel the part of the real
part of the dilogarithms that is linear in the imaginary parts, so that what remains are the
Bloch–Wigner values at `exp (2 i α)` and `exp (2 i β)`; these are those of the two shapes at the
parameter of the filling.

## Main results

* `WRT.FigureEightAsymptotics.IsSaddle.re_potential_eq_blochWigner`
* `WRT.FigureEightAsymptotics.IsSaddle.exists_re_potential_eq_shapes`
-/

noncomputable section

open Complex Canon
open Canon.UpperHalfSpace3.FigureEight.Surgery
open scoped Real

namespace WRT.FigureEightAsymptotics

variable {p : ℤ} {α β : ℂ}

/-- The real part of a rate over `(0, π/2)` by the Bloch–Wigner function and the imaginary part of
its derivative. -/
theorem re_lob_eq_blochWigner (hα : α.re ∈ Set.Ioo 0 (π / 2)) :
    (lob α).re = blochWigner (cexp (2 * I * α)) - α.im * (lobDeriv α).im := by
  have hre : (α / π).re = α.re / π := div_ofReal_re α π
  have ht : α / π ∈ FiveTwo.strip := by
    refine ⟨?_, ?_⟩ <;> rw [hre]
    · exact div_pos hα.1 Real.pi_pos
    · rw [div_lt_one Real.pi_pos]; linarith [hα.2, Real.pi_pos]
  have hne : (α / π).re ≠ 1 / 2 := by
    rw [hre, ne_eq, div_eq_iff Real.pi_ne_zero]
    linarith [hα.2]
  have hd := SixOne.two_pi_mul_re_dilog ht hne
  rw [show 2 * (π : ℂ) * I * (α / π) = 2 * I * α by field_simp, div_ofReal_im, FiveTwo.logTerm,
    show 2 * (π : ℂ) * I * (α / π) = 2 * I * α by field_simp,
    show 2 * π * (α.im / π) = 2 * α.im by field_simp] at hd
  simp only [lob, lobDeriv, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im,
    I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im] at hd ⊢
  linear_combination hd

/-- The Bloch–Wigner function takes one value at `z` and at `1 - 1/z`. -/
theorem blochWigner_one_sub_inv {z : ℂ} (hz : 0 < z.im) :
    blochWigner (1 - z⁻¹) = blochWigner z := by
  have h0 : z ≠ 0 := fun e => by simp [e] at hz
  have h1 : z ≠ 1 := fun e => by simp [e] at hz
  rw [blochWigner_one_sub, blochWigner_inv h0 h1, neg_neg]

/-- The real part of the critical value. -/
theorem IsSaddle.re_potential_eq_blochWigner (h : IsSaddle p α β) :
    (potential p α β).re = blochWigner (cexp (2 * I * α)) + blochWigner (cexp (2 * I * β)) := by
  have e1 := congrArg im h.deriv_left
  have e2 := congrArg im h.deriv_right
  simp only [potential, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re,
    ofReal_im, intCast_re, intCast_im, div_ofNat_re, div_ofNat_im, zero_im] at e1 e2 ⊢
  rw [re_lob_eq_blochWigner h.re_mem_left, re_lob_eq_blochWigner h.re_mem_right]
  linear_combination (-α.im) * e1 - β.im * e2

/-- The real part of the critical value of slope `p` is the sum of the Bloch–Wigner values of the
shapes with `-p u + 2 v = 2πi`. -/
theorem IsSaddle.exists_re_potential_eq_shapes (h : IsSaddle p α β) (hp : 5 ≤ |p|) :
    ∃ v ∈ strip, -(p : ℂ) * meridian v + 2 * v = 2 * π * I ∧
      (potential p α β).re = blochWigner (shape v) + blochWigner (shape (-v)) := by
  have hc := h.mirror
  obtain ⟨v, hv, he, -, -, ha, hb⟩ := hc.exists_mem_strip (by rwa [abs_neg])
  refine ⟨v, hv, by push_cast at he; exact he, ?_⟩
  obtain ⟨hα, hα'⟩ := h.re_mem_left
  obtain ⟨hβ, hβ'⟩ := h.re_mem_right
  have e := hc.re_potential_eq_blochWigner
  rw [potential_conj hα (by linarith [Real.pi_pos]) hβ (by linarith [Real.pi_pos]), conj_re] at e
  have k : ∀ {x z : ℂ}, (1 - x)⁻¹ = z → x = 1 - z⁻¹ := fun hx => by
    rw [← hx, inv_inv, sub_sub_cancel]
  rw [e, k ha, k hb, blochWigner_one_sub_inv (shape_im_pos hv),
    blochWigner_one_sub_inv (shape_im_pos (neg_mem_strip hv))]

end WRT.FigureEightAsymptotics

end
