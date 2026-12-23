import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.GluingCurve
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Saddle

/-!
# The critical value as a value of the primitive on the gluing curve

The saddle of slope `p` has, after complex conjugation, the shapes at the parameter of the
filling equation with slope `-p`, where the primitive `gluingValue` has imaginary part the real
part of the critical value and real part its imaginary part.

## Main results

* `WRT.FigureEightAsymptotics.IsSaddle.gluingValue_eq`
-/

noncomputable section

open Complex
open Canon.UpperHalfSpace3.FigureEight.Surgery
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The filling of slope `-p` on the gluing curve has `i` times the conjugate critical value of
slope `p` as value of the primitive. -/
theorem IsSaddle.gluingValue_eq {p : ℤ} {α β v : ℂ} (h : IsSaddle p α β) (hv : v ∈ strip)
    (he : -(p : ℂ) * meridian v + 2 * v = 2 * π * I) :
    gluingValue v = I * starRingEnd ℂ (potential p α β) := by
  have he' : ((-p : ℤ) : ℂ) * meridian v + 2 * v = 2 * π * I := by push_cast; exact he
  obtain ⟨hs, -, -⟩ := isSaddle_shapeCoordinate hv he'
  obtain ⟨e₁, e₂⟩ := h.mirror.unique hs
  have key : ∀ {z : ℂ}, 0 < z.im → cexp (2 * I * shapeCoordinate z) = 1 - z⁻¹ := fun {z} hz => by
    conv_rhs => rw [← inv_one_sub_exp_shapeCoordinate hz, inv_inv, sub_sub_cancel]
  obtain ⟨hα, hα'⟩ := h.re_mem_left
  obtain ⟨hβ, hβ'⟩ := h.re_mem_right
  rw [← I_mul_potential hv he' hs.re_mem_left (key (shape_im_pos hv)) hs.re_mem_right
      (key (shape_im_pos (neg_mem_strip hv))), e₁, e₂,
    potential_conj hα (by linarith [Real.pi_pos]) hβ (by linarith [Real.pi_pos])]

end WRT.FigureEightAsymptotics
