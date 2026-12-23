/-
The potential on a plane through a saddle from its expansion to fourth order there.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ExponentTaylor

/-!
# The decay of the potential on a plane through a saddle

At a saddle `z₀` the potential is its Hessian form, a cubic form, a quartic form and remainders of
the dilogarithms.  On a ball `|w|² ≤ R` of the plane `w ↦ z₀ + M w` the real part of the cubic form
is at most `ρ / 2 |w|² + R / (2 ρ)` times the squared Frobenius norm of its contraction with `w`,
that of the quartic form at most a constant times `R |w|²`, and a remainder at most a constant
times `R |d|²`.  So one inequality between quadratic forms gives the decay of the potential on the
whole ball, with no cover of it.

## Main definitions

* `VolumeConjecture.ModularityAux.cubicTensorRe`: the tensor of the real part of the cubic form.

## Main results

* `VolumeConjecture.ModularityAux.re_potential_le_of_taylor`: the decay on the ball.
-/

noncomputable section

open Complex Finset Matrix Canon Canon.QuantumDilog VolumeConjecture.Expansion
open Canon.FiveTwo (logTerm logTermDeriv)
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} (D : DilogData n)

/-- The tensor of the real part of the cubic form of the potential. -/
def cubicTensorRe (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (a b c : Fin n) : ℝ :=
  -(∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2)) *
    (planeDir D M j a * planeDir D M j b * planeDir D M j c)).re

variable {z₀ : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}

theorem sum_cubicTensorRe (w : Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, cubicTensorRe D z₀ M a b c * w a * w b * w c =
      -(cubicForm D z₀ M w).re := by
  have e : cubicForm D z₀ M w = ∑ x, ∑ y, ∑ z,
      (∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2)) *
        (planeDir D M j x * planeDir D M j y * planeDir D M j z)) *
        ((w x * w y * w z : ℝ) : ℂ) := by
    simp only [cubicForm, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e, re_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [re_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [re_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [re_mul_ofReal, cubicTensorRe]
  ring

/-- A cubic form against the norm of its contraction, on the ball `|w|² ≤ R`. -/
theorem cubic_le (T : Fin n → Fin n → Fin n → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) {w : Fin n → ℝ}
    (hw : sqSum w ≤ R) :
    ∑ a, ∑ b, ∑ c, T a b c * w a * w b * w c ≤
      ρ / 2 * sqSum w + R / (2 * ρ) * ∑ b, ∑ c, (∑ a, T a b c * w a) ^ 2 := by
  set F := ∑ b, ∑ c, (∑ a, T a b c * w a) ^ 2
  have hF : 0 ≤ F := sum_nonneg fun b _ => sum_nonneg fun c _ => sq_nonneg _
  have hflat : ∑ a, ∑ b, ∑ c, T a b c * w a * w b * w c =
      ∑ p : Fin n × Fin n, (∑ a, T a p.1 p.2 * w a) * (w p.1 * w p.2) := by
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  have hsq : ∑ p : Fin n × Fin n, (w p.1 * w p.2) ^ 2 = sqSum w ^ 2 := by
    rw [Fintype.sum_prod_type, sq (sqSum w), sqSum, sum_mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin n × Fin n => ∑ a, T a p.1 p.2 * w a)
    (fun p => w p.1 * w p.2)
  rw [← hflat, hsq, Fintype.sum_prod_type] at hcs
  have hq := sqSum_nonneg w
  have hR : 0 ≤ R := hq.trans hw
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  have h2 : F * sqSum w ^ 2 ≤ F * (R * sqSum w) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hq) hF
  have e : (ρ / 2 * sqSum w + R / (2 * ρ) * F) ^ 2 =
      (ρ / 2 * sqSum w - R / (2 * ρ) * F) ^ 2 + F * (R * sqSum w) := by
    field_simp
    ring
  nlinarith [sq_nonneg (ρ / 2 * sqSum w - R / (2 * ρ) * F)]

/-- **The decay on the ball** from the coefficients `q j` of the fourth powers, a bound `α` of the
real part of their form, bounds `K j` of the remainders beyond them and `P j` of the squared lengths
of the directions. -/
theorem re_potential_le_of_taylor {R decay ρ α : ℝ} {q : Fin D.numTerms → ℂ}
    {K P : Fin D.numTerms → ℝ} (hρ : 0 < ρ) (hα : 0 ≤ α)
    (hcrit : ∀ u, D.lineDeriv z₀ u = 0) (hK : ∀ j, 0 ≤ K j)
    (hP : ∀ j, ∑ a, ‖planeDir D M j a‖ ^ 2 ≤ P j)
    (hrem : ∀ j w, sqSum w ≤ R → ‖dilog ((D.term j).arg z₀ + ∑ a, planeDir D M j a * w a) -
        (dilog ((D.term j).arg z₀) - logTerm ((D.term j).arg z₀) * (∑ a, planeDir D M j a * w a) -
          logTermDeriv ((D.term j).arg z₀) * (∑ a, planeDir D M j a * w a) ^ 2 / 2 +
          (π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2) *
            (∑ a, planeDir D M j a * w a) ^ 3 - q j * (∑ a, planeDir D M j a * w a) ^ 4)‖ ≤
      K j * ‖∑ a, planeDir D M j a * w a‖ ^ 4)
    (hquartic : ∀ w : Fin n → ℝ,
      (∑ j, ((D.term j).sign : ℂ) * q j * (∑ a, planeDir D M j a * w a) ^ 4).re ≤
        α * sqSum w ^ 2)
    (hquad : ∀ w : Fin n → ℝ, (D.lineDeriv2 z₀ (planeVec M w)).re + (ρ + 2 * R * α) * sqSum w +
        R / ρ * ∑ b, ∑ c, (∑ a, cubicTensorRe D z₀ M a b c * w a) ^ 2 +
        2 * R * ∑ j, |((D.term j).sign : ℝ)| * K j * P j * ‖∑ a, planeDir D M j a * w a‖ ^ 2 ≤
      -decay * sqSum w)
    {w : Fin n → ℝ} (hw : sqSum w ≤ R) :
    (D.potential (z₀ + planeVec M w)).re ≤ (D.potential z₀).re - decay / 2 * sqSum w := by
  set d := fun j => ∑ a, planeDir D M j a * (w a : ℂ)
  set a := fun j => (D.term j).arg z₀
  set Rm := fun j => dilog (a j + d j) - (dilog (a j) - logTerm (a j) * d j -
    logTermDeriv (a j) * d j ^ 2 / 2 + (π : ℂ) ^ 2 / (6 * sin (π * a j) ^ 2) * d j ^ 3 - q j * d j ^ 4)
  have key : D.potential (z₀ + planeVec M w) - D.potential z₀ =
      D.lineDeriv2 z₀ (planeVec M w) / 2 - cubicForm D z₀ M w +
        ∑ j, ((D.term j).sign : ℂ) * q j * d j ^ 4 - ∑ j, ((D.term j).sign : ℂ) * Rm j := by
    rw [potential_add_sub, hcrit, cubicForm, zero_add, sub_add, ← sum_sub_distrib, sub_sub,
      ← sum_add_distrib]
    simp only [sum_coeff_mul_planeVec]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    simp only [Rm, a, d]
    ring
  have hRm : |(∑ j, ((D.term j).sign : ℂ) * Rm j).re| ≤
      R * ∑ j, |((D.term j).sign : ℝ)| * K j * P j * ‖d j‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [mul_sum]
    refine norm_sum_le_of_le univ fun j _ => ?_
    rw [norm_mul, Complex.norm_intCast]
    refine (mul_le_mul_of_nonneg_left (hrem j w hw) (abs_nonneg _)).trans ?_
    have hd : ‖d j‖ ^ 2 ≤ P j * R :=
      (norm_sum_sq_le _ w).trans (mul_le_mul (hP j) hw (sqSum_nonneg w)
        ((sum_nonneg fun a _ => sq_nonneg _).trans (hP j)))
    calc |((D.term j).sign : ℝ)| * (K j * ‖d j‖ ^ 4)
        = |((D.term j).sign : ℝ)| * K j * ‖d j‖ ^ 2 * ‖d j‖ ^ 2 := by ring
      _ ≤ |((D.term j).sign : ℝ)| * K j * ‖d j‖ ^ 2 * (P j * R) :=
          mul_le_mul_of_nonneg_left hd
            (mul_nonneg (mul_nonneg (abs_nonneg _) (hK j)) (sq_nonneg _))
      _ = _ := by ring
  have h := congrArg Complex.re key
  simp only [sub_re, add_re, Complex.div_ofNat_re] at h
  have hc := cubic_le (cubicTensorRe D z₀ M) hρ hw
  rw [sum_cubicTensorRe] at hc
  have hq := hquad w
  have h4 := (hquartic w).trans (mul_le_mul_of_nonneg_left
    (show sqSum w ^ 2 ≤ R * sqSum w by
      rw [sq]; exact mul_le_mul_of_nonneg_right hw (sqSum_nonneg w)) hα)
  set F := ∑ b, ∑ c, (∑ a, cubicTensorRe D z₀ M a b c * w a) ^ 2
  rw [show R / (2 * ρ) * F = R / ρ * F / 2 by ring] at hc
  linarith [(abs_le.1 hRm).1]

end VolumeConjecture.ModularityAux

end
