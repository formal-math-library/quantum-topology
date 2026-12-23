import Canon.Lemmas.Hyperbolic.Lobachevsky.AngleConcavity
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexSaddle

/-!
# The angles at the saddle of a double twist knot

Two octahedra of a double twist knot consist of four tetrahedra round one axis, whose angles may be
obtuse, and of four positive tetrahedra round another axis.  As the volume of a tetrahedron is
concave in its angles, the rate of the invariants at the real part of a saddle is at least the value
of the saddle.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.shapeValue_add_le_sum`: the inequality.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.lt_sum_lobachevsky`: the rate at the real part of
  the saddle.
-/

noncomputable section

open Complex Set KashaevVolumeConjecture.TwistKnots Hyperbolic
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

variable {z₁ z₂ β : ℂ}

/-- The volume of an ideal tetrahedron by its angles. -/
theorem blochWigner_exp (h₀ : 0 < β.re) (h₁ : β.re < π / 2) : blochWigner (cexp (2 * I * β)) =
    lobachevsky (2 * β.re) + lobachevsky (π / 2 - β.re - arg (2 * sin β)) +
      lobachevsky (π / 2 - β.re + arg (2 * sin β)) := by
  have hs := abs_lt.1 (abs_arg_sin_lt h₀ h₁)
  have hn : 2 * sin β ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h₀ (by linarith)
    simp [h] at this
  have him : (2 * I * β).im = 2 * β.re := by simp
  have ha : arg (cexp (2 * I * β)) = 2 * β.re := by
    rw [arg_exp, him, toIocMod_eq_self]
    constructor <;> linarith
  have hx : 0 < (cexp (2 * I * β)).im := by
    rw [exp_im, him]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hb : arg (1 - cexp (2 * I * β)) = arg (2 * sin β) + β.re - π / 2 := by
    have e : 1 - cexp (2 * I * β) = cexp (log (2 * sin β) + (β * I - π / 2 * I)) := by
      rw [exp_add, exp_log hn, exp_sub, exp_pi_div_two_mul_I, sin, neg_mul, exp_neg,
        show 2 * I * β = β * I + β * I by ring, exp_add]
      have := exp_ne_zero (β * I)
      field_simp
    have hi : (log (2 * sin β) + (β * I - π / 2 * I)).im = arg (2 * sin β) + β.re - π / 2 := by
      rw [add_im, log_im, sub_im, mul_I_im, mul_I_im, div_ofNat_re, ofReal_re]
      ring
    rw [e, arg_exp, hi, toIocMod_eq_self]
    constructor <;> linarith
  obtain ⟨-, -, -, e₁, e₂⟩ := Canon.IdealTetrahedron.arg_triangle hx
  have h := Canon.IdealTetrahedron.blochWigner_eq_sum_lobachevsky hx
  rw [Published2.Links.BlochWigner.blochWigner_eq] at h
  refine h.trans ?_
  rw [ha, e₁, hb] at e₂
  rw [ha, e₁, hb, show arg (1 - 1 / cexp (2 * I * β)) = π / 2 - β.re + arg (2 * sin β) by linarith,
    show -(arg (2 * sin β) + β.re - π / 2) = π / 2 - β.re - arg (2 * sin β) by ring]
  rfl

section Strip

variable (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
include h₁ h₂

/-- One tetrahedron of each octahedron. -/
theorem blochWigner_add_le :
    blochWigner (I * cexp (-(π * I * z₁))) + blochWigner (I * cexp (-(π * I * z₂))) ≤
      2 * (lobachevsky (π / 2 - π * (z₁.re + z₂.re) / 2) +
        lobachevsky (π * (tetrahedronAngle z₁ z₂).re) +
          lobachevsky (π * (tetrahedronAngle z₂ z₁).re)) := by
  have e : ∀ z : ℂ, I * cexp (-(π * I * z)) = cexp (2 * I * (π / 4 - π * z / 2)) := fun z => by
    rw [show 2 * I * (π / 4 - π * z / 2) = π / 2 * I + -(π * I * z) by ring, exp_add,
      exp_pi_div_two_mul_I]
  obtain ⟨-, b₁⟩ := re_angle_mem h₁
  obtain ⟨-, b₂⟩ := re_angle_mem h₂
  have a₁ := abs_lt.1 (abs_arg_sin_lt b₁.1 b₁.2)
  have a₂ := abs_lt.1 (abs_arg_sin_lt b₂.1 b₂.2)
  rw [e, e, blochWigner_exp b₁.1 b₁.2, blochWigner_exp b₂.1 b₂.2, re_tetrahedronAngle,
    re_tetrahedronAngle]
  rw [re_angle_sub] at b₁ b₂ a₁ a₂ ⊢
  rw [re_angle_sub]
  generalize arg (2 * sin (π / 4 - π * z₁ / 2)) = p at *
  generalize arg (2 * sin (π / 4 - π * z₂ / 2)) = q at *
  rw [show π / 2 - π * (z₁.re + z₂.re) / 2 =
    π / 4 - π * z₁.re / 2 + (π / 4 - π * z₂.re / 2) by ring]
  generalize π / 4 - π * z₁.re / 2 = x at *
  generalize π / 4 - π * z₂.re / 2 = y at *
  have h := sum_lobachevsky_add_le (a := ![2 * x, π / 2 - x - p, π / 2 - x + p])
    (b := ![2 * y, π / 2 - y + q, π / 2 - y - q])
    (fun i => by fin_cases i <;> simp <;> linarith [b₁.1]) (fun i => by
      fin_cases i <;> simp <;> linarith [b₂.1]) (by simp [Fin.sum_univ_three]; ring)
      (by simp [Fin.sum_univ_three]; ring)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h
  ring_nf at h ⊢
  linarith

/-- **The angles of the four tetrahedra** have at least the value of the two octahedra. -/
theorem shapeValue_add_le_sum : shapeValue z₁ + shapeValue z₂ ≤
    2 * ∑ i, lobachevsky (π * (corner (simplexPoint z₁ z₂) i).re) := by
  have h := blochWigner_add_le h₁ h₂
  have h' := blochWigner_add_le (neg_re_mem h₁) (neg_re_mem h₂)
  have hp := lobachevsky_pi_sub (π / 2 - π * (z₁.re + z₂.re) / 2)
  rw [corner_simplexPoint h₁ h₂, shapeValue, shapeValue]
  simp only [Fin.sum_univ_four, Matrix.cons_val, mul_neg, neg_neg, neg_re] at h' ⊢
  ring_nf at h h' hp ⊢
  linarith

end Strip

/-- The real part of the saddle has a large value. -/
theorem IsCritical.lt_sum_lobachevsky {k l : ℝ} {w₁ w₂ : ℂ} (hw : IsCritical k l 1 1 w₁ w₂)
    (hv : π * (3 / 4) ≤ shapeValue w₁ + shapeValue w₂) :
    47 / 40 < ∑ i, lobachevsky (π * (corner (simplexPoint w₁ w₂) i).re) := by
  linarith [shapeValue_add_le_sum hw.re_mem_fst hw.re_mem_snd, Real.pi_gt_d2]

end KashaevVolumeConjecture.DoubleTwist

end
