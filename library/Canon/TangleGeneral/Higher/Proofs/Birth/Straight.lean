import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthAxis
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Normed

/-!
# Straight heights at a birth

On a plane a straight height is a profile of the row `r` of the axis plus half the square of a
form.  Its differential is the derivative of the profile along the row plus the form, and its
second differential is the form plus the second derivative of the profile along the row.  The
kernel of an aligned birth form is its axis.

## Main definitions

* `TangleGeneral.Higher.straightHeight μ r H`: the height.

## Main results

* `TangleGeneral.Higher.fderiv_straightHeight`, `fderiv_fderiv_straightHeight`: its derivatives.
* `TangleGeneral.Higher.IsAlignedBirthForm.eq_smul_axis`: the kernel is the axis.
-/

open Matrix Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The height with the profile `μ` of the row `r` and the form `H`. -/
def straightHeight (μ : ℝ → ℝ) (r : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) : ℝ :=
  μ (r ⬝ᵥ u) + 1 / 2 * (u ⬝ᵥ H *ᵥ u)

section Derivatives

variable {μ : ℝ → ℝ} {r : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- It is smooth in the point. -/
theorem contDiff_straightHeight {m : WithTop ℕ∞} (hμ : ContDiff ℝ m μ) :
    ContDiff ℝ m (straightHeight μ r H) := by
  refine (hμ.comp ?_).add (contDiff_const.mul ?_)
  · exact ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ a)
  · simp only [dotProduct, mulVec]
    exact ContDiff.sum fun a _ ↦ (contDiff_apply ℝ ℝ a).mul
      (ContDiff.sum fun b _ ↦ contDiff_const.mul (contDiff_apply ℝ ℝ b))

/-- Along a line it is the profile of the row plus a quadratic function. -/
theorem straightHeight_line (hH : Hᵀ = H) (x v : Fin d → ℝ) (t : ℝ) :
    straightHeight μ r H (x + t • v) = μ (r ⬝ᵥ x + t * (r ⬝ᵥ v)) +
      (1 / 2 * (x ⬝ᵥ H *ᵥ x) + (t * (v ⬝ᵥ H *ᵥ x) + t ^ 2 * (1 / 2 * (v ⬝ᵥ H *ᵥ v)))) := by
  have hcomm : x ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  simp only [straightHeight, dotProduct_add, dotProduct_smul, mulVec_add, mulVec_smul,
    add_dotProduct, smul_dotProduct, smul_eq_mul, hcomm]
  ring

variable (hμ : ContDiff ℝ 3 μ) (hH : Hᵀ = H)
include hμ hH

/-- Its derivatives along a line. -/
theorem deriv_straightHeight_line (x v : Fin d → ℝ) (t : ℝ) :
    deriv (fun t : ℝ ↦ straightHeight μ r H (x + t • v)) t =
      deriv μ (r ⬝ᵥ x + t * (r ⬝ᵥ v)) * (r ⬝ᵥ v) + (v ⬝ᵥ H *ᵥ x + t * (v ⬝ᵥ H *ᵥ v)) := by
  simp only [straightHeight_line hH]
  have h₁ : HasDerivAt (fun t : ℝ ↦ μ (r ⬝ᵥ x + t * (r ⬝ᵥ v)))
      (deriv μ (r ⬝ᵥ x + t * (r ⬝ᵥ v)) * (r ⬝ᵥ v)) t :=
    ((hμ.differentiable (by simp)) _).hasDerivAt.comp t (by
      simpa using ((hasDerivAt_id t).mul_const (r ⬝ᵥ v)).const_add (r ⬝ᵥ x))
  have h₂ := (((hasDerivAt_id t).mul_const (v ⬝ᵥ H *ᵥ x)).add
    ((hasDerivAt_pow 2 t).mul_const (1 / 2 * (v ⬝ᵥ H *ᵥ v)))).const_add (1 / 2 * (x ⬝ᵥ H *ᵥ x))
  refine (h₁.add h₂).deriv.trans ?_
  simp
  ring

/-- **The differential.** -/
theorem fderiv_straightHeight (x v : Fin d → ℝ) :
    fderiv ℝ (straightHeight μ r H) x v =
      deriv μ (r ⬝ᵥ x) * (r ⬝ᵥ v) + v ⬝ᵥ H *ᵥ x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h : HasDerivAt (fun t : ℝ ↦ straightHeight μ r H (x + t • v))
      (fderiv ℝ (straightHeight μ r H) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := straightHeight μ r H) 0 (by simpa using
      ((contDiff_straightHeight hμ).differentiable (by simp) x).hasFDerivAt) hline
  rw [← h.deriv, deriv_straightHeight_line hμ hH]
  simp

/-- **The second differential**: the form plus that of the profile along the row. -/
theorem fderiv_fderiv_straightHeight (x v w : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (straightHeight μ r H)) x v w =
      deriv (deriv μ) (r ⬝ᵥ x) * (r ⬝ᵥ v) * (r ⬝ᵥ w) + v ⬝ᵥ H *ᵥ w := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : Differentiable ℝ (fderiv ℝ (straightHeight μ r H)) :=
    ((contDiff_straightHeight hμ).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (straightHeight μ r H) (x + t • v) w)
      (fderiv ℝ (fderiv ℝ (straightHeight μ r H)) x v w) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (straightHeight μ r H)) 0
        (by simpa using (hd x).hasFDerivAt) hline)
  have hμ' : Differentiable ℝ (deriv μ) :=
    (ContDiff.deriv' (n := 2) (by simpa [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hμ)
      ).differentiable two_ne_zero
  have hcomm : w ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  refine h.unique ?_
  simp only [fderiv_straightHeight hμ hH, dotProduct_add, dotProduct_smul, mulVec_add,
    mulVec_smul, smul_eq_mul, hcomm]
  have h₁ : HasDerivAt (fun t : ℝ ↦ r ⬝ᵥ x + t * (r ⬝ᵥ v)) (r ⬝ᵥ v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r ⬝ᵥ v)).const_add (r ⬝ᵥ x)
  have h₂ := ((hμ' (r ⬝ᵥ x)).hasDerivAt.comp_of_eq (0 : ℝ) h₁ (by simp)).mul_const (r ⬝ᵥ w)
  have h₃ : HasDerivAt (fun t : ℝ ↦ w ⬝ᵥ H *ᵥ x + t * (v ⬝ᵥ H *ᵥ w)) (v ⬝ᵥ H *ᵥ w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ H *ᵥ w)).const_add (w ⬝ᵥ H *ᵥ x)
  exact h₂.add h₃

end Derivatives

variable {B : Matrix (Fin j) (Fin d) ℝ} {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- **The kernel of an aligned birth form is its axis.** -/
theorem IsAlignedBirthForm.eq_smul_axis (hH : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) {u : Fin d → ℝ}
    (hu : H *ᵥ u = 0) : u = ((u ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
  set c := (B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u) with hc
  have hP : Bᵀ *ᵥ c = rowProjection B *ᵥ u := by
    simp [hc, rowProjection, mulVec_mulVec, Matrix.mul_assoc]
  set w := u - rowProjection B *ᵥ u with hw
  have hBw : B *ᵥ w = 0 := by
    rw [hw, mulVec_sub, mulVec_mulVec, mul_rowProjection hB, sub_self]
  have hw0 : w = 0 := by
    by_contra h0
    refine (hH.pos w hBw h0).ne' ?_
    have e : H *ᵥ w = -(H *ᵥ (Bᵀ *ᵥ c)) := by rw [hP, hw, mulVec_sub, hu, zero_sub]
    rw [e, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, hH.symm, dotProduct_comm,
      hH.orth c w hBw, neg_zero]
  have hfix : rowProjection B *ᵥ u = u := (sub_eq_zero.1 hw0).symm
  set m := u - ((u ⬝ᵥ v) / (v ⬝ᵥ v)) • v with hm
  refine sub_eq_zero.1 (by_contra fun h0 ↦ ?_)
  have hfixm : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) = m := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hm, mulVec_sub, mulVec_smul, hfix, hv]
  have hmv : m ⬝ᵥ v = 0 := by
    rw [hm, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_pos hv0).ne', sub_self]
  have hneg := hH.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) (by rwa [hfixm]) (by rwa [hfixm])
  rw [hfixm, hm, mulVec_sub, mulVec_smul, hu, hH.kernel, smul_zero, sub_zero, dotProduct_zero]
    at hneg
  exact lt_irrefl _ hneg

end TangleGeneral.Higher
