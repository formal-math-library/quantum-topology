/-
The weight of a handle near the rim of its hole.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleCurves

/-!
# Round the rim of a hole

Outside the rim of a hole the weight is the excess of the squared distance from the centre times
a positive smooth factor.  So round the rim the square root of the weight has a smooth sign.

## Main definitions and results

* `HandleCalculus.Flat.tubeFactor`, `HandleCalculus.Flat.weight_quarter_add`: the factor.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram

/-- The excess of the squared distance divides the weight with a positive smooth quotient. -/
theorem exists_tubeFactor : ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < G t) ∧
    ∀ t ∈ Icc (0 : ℝ) 4, weight (1 / 4 + t) = t * G t := by
  set q : ℝ → ℝ := fun t => hadamardSlope weight (1 / 4) (t, 1)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_hadamardSlope contDiff_weight _).comp (by fun_prop)
  have he : ∀ t, weight (1 / 4 + t) = t * q t := fun t => by
    have h := smul_hadamardSlope contDiff_weight (1 / 4) t 1
    rw [weight_rim, sub_zero, smul_eq_mul, smul_eq_mul, mul_one] at h
    exact h.symm
  have hpos : ∀ t ∈ Icc (0 : ℝ) 4, 0 < q t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | ht'
    · simp only [q, hadamardSlope_zero, fderiv_apply_one_eq_deriv, hasDerivAt_weight_rim.deriv]
      norm_num
    · exact pos_of_mul_pos_right (he t ▸ weight_pos (by linarith)) ht'.le
  obtain ⟨G, hG, hGpos, heq⟩ := exists_contDiff_pos_eqOn_Icc hq (by norm_num) hpos
  exact ⟨G, hG, hGpos, fun t ht => by rw [heq ht, he]⟩

/-- A positive smooth function giving the weight outside the rim of the hole. -/
def tubeFactor : ℝ → ℝ := exists_tubeFactor.choose

theorem contDiff_tubeFactor : ContDiff ℝ ∞ tubeFactor := exists_tubeFactor.choose_spec.1

theorem tubeFactor_pos (t : ℝ) : 0 < tubeFactor t := exists_tubeFactor.choose_spec.2.1 t

/-- The weight outside the rim. -/
theorem weight_quarter_add {t : ℝ} (h : t ∈ Icc (0 : ℝ) 4) :
    weight (1 / 4 + t) = t * tubeFactor t :=
  exists_tubeFactor.choose_spec.2.2 t h

end HandleCalculus.Flat

end
