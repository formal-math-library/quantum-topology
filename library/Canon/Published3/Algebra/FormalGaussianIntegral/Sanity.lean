/-
Tests of the formal Gaussian integral of a polynomial.
-/
import Canon.Published3.Algebra.FormalGaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tests of the formal Gaussian integral

* It is the only linear functional with value `1` at `1` that satisfies Wick's recursion
  `⟨x_a p⟩ = ∑ b, P a b ⟨∂_b p⟩`; this gives its second and fourth moments.
* In one variable it is the quotient of two Gaussian integrals over the real line.
-/

namespace Published3.FormalGaussianIntegralSanity

open MvPolynomial

variable {ι R : Type*} [Fintype ι] [Field R] (P : Matrix ι ι R)

/-- Value: the integral of `1` is `1`. -/
theorem formalGaussianIntegral_one : formalGaussianIntegral P 1 = 1 := by
  have h := Links.FormalGaussian.gaussianAverage_eq_sum P (p := 1) (N := 1) (by simp)
  exact h.trans (by simp)

/-- Property: Wick's recursion, the formal analogue of integration by parts. -/
theorem formalGaussianIntegral_X_mul [CharZero R] (hP : P.IsSymm) (a : ι) (p : MvPolynomial ι R) :
    formalGaussianIntegral P (X a * p) = ∑ b, P a b * formalGaussianIntegral P (pderiv b p) := by
  refine (Links.FormalGaussian.gaussianAverage_X_mul P hP a p).trans ?_
  change formalGaussianIntegral P _ = _
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Property: Wick's recursion determines the functional. -/
theorem eq_formalGaussianIntegral [CharZero R] (hP : P.IsSymm) {φ : MvPolynomial ι R →ₗ[R] R}
    (h1 : φ 1 = 1) (hX : ∀ a p, φ (X a * p) = ∑ b, P a b * φ (pderiv b p)) :
    φ = formalGaussianIntegral P := by
  have key : ∀ (n : ℕ) (m : ι →₀ ℕ), m.degree = n →
      φ (monomial m 1) = formalGaussianIntegral P (monomial m 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hm
      by_cases h0 : m = 0
      · rw [h0, monomial_zero', C_1, h1, formalGaussianIntegral_one]
      · obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp h0
        have hma : Finsupp.single a 1 + (m - Finsupp.single a 1) = m :=
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ha))
        have hX' : (monomial m (1 : R)) = X a * monomial (m - Finsupp.single a 1) 1 := by
          rw [X, monomial_mul, one_mul, hma]
        rw [hX', hX, formalGaussianIntegral_X_mul P hP]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hd : (m - Finsupp.single a 1 - Finsupp.single b 1).degree < n := by
          have h2 := congrArg Finsupp.degree hma
          rw [map_add, Finsupp.degree_single] at h2
          have h3 := Finsupp.degree_mono (tsub_le_self (a := m - Finsupp.single a 1)
            (b := Finsupp.single b 1))
          omega
        have h4 : ∀ (s : ι →₀ ℕ) (r : R), monomial s r = r • monomial s 1 := fun s r => by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [pderiv_monomial, h4, map_smul, map_smul, ih _ hd _ rfl]
  refine linearMap_ext fun m => LinearMap.ext_ring ?_
  exact key _ m rfl

/-- Value: the variables have mean zero and covariance `P`. -/
theorem formalGaussianIntegral_X_mul_X [CharZero R] (hP : P.IsSymm) (a b : ι) :
    formalGaussianIntegral P (X a) = 0 ∧ formalGaussianIntegral P (X a * X b) = P a b := by
  classical
  constructor
  · rw [← mul_one (X a), formalGaussianIntegral_X_mul P hP]
    simp
  · rw [formalGaussianIntegral_X_mul P hP]
    simp [pderiv_X, Pi.single_apply, apply_ite, formalGaussianIntegral_one]

/-- Value: the fourth moments, a sum over the three pairings of four points. -/
theorem formalGaussianIntegral_four [CharZero R] (hP : P.IsSymm) (a b c d : ι) :
    formalGaussianIntegral P (X a * (X b * (X c * X d))) =
      P a b * P c d + P a c * P b d + P a d * P b c := by
  classical
  have h2 := fun a b => (formalGaussianIntegral_X_mul_X P hP a b).2
  have h3 : ∀ e, pderiv e (X b * (X c * X d) : MvPolynomial ι R) =
      (if e = b then X c * X d else 0) + (if e = c then X b * X d else 0) +
        if e = d then X b * X c else 0 := by
    intro e
    have h4 : pderiv e (X d : MvPolynomial ι R) = if e = d then 1 else 0 := by
      rw [pderiv_X, Pi.single_apply]
      simp only [eq_comm]
    rw [Links.FormalGaussian.pderiv_X_mul, Links.FormalGaussian.pderiv_X_mul, h4]
    split_ifs <;> ring
  rw [formalGaussianIntegral_X_mul P hP]
  simp only [h3, map_add, apply_ite (formalGaussianIntegral P), map_zero, h2, mul_add, mul_ite,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Property: only the symmetric part of `P` matters: the transposed matrix gives the same
functional. -/
theorem formalGaussianIntegral_transpose :
    formalGaussianIntegral P.transpose = formalGaussianIntegral P := by
  have h : Links.FormalGaussian.contraction P.transpose = Links.FormalGaussian.contraction P :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [(Links.FormalGaussian.commute_pderiv a b).eq, Matrix.transpose_apply])
  refine LinearMap.ext fun p => ?_
  have h1 := Links.FormalGaussian.gaussianAverage_eq_sum P p.totalDegree.lt_succ_self
  have h2 := Links.FormalGaussian.gaussianAverage_eq_sum P.transpose p.totalDegree.lt_succ_self
  rw [h] at h2
  exact h2.trans h1.symm

/-- The values of a polynomial in one variable times a Gaussian are integrable. -/
theorem integrable_eval_mul_exp {β : ℝ} (hβ : 0 < β) (p : MvPolynomial (Fin 1) ℝ) :
    MeasureTheory.Integrable fun x : ℝ => eval (fun _ => x) p * Real.exp (-β * x ^ 2) := by
  have key : ∀ n : ℕ, MeasureTheory.Integrable fun x : ℝ =>
      x ^ n * eval (fun _ => x) p * Real.exp (-β * x ^ 2) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro n
      have h := (integrable_rpow_mul_exp_neg_mul_sq hβ (s := n)
        (lt_of_lt_of_le neg_one_lt_zero n.cast_nonneg)).const_mul a
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Real.rpow_natCast, eval_C]
      ring
    | add p q hp hq =>
      intro n
      refine ((hp n).add (hq n)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, map_add]
      ring
    | mul_X p i hp =>
      intro n
      refine (hp (n + 1)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_mul, eval_X]
      ring
  simpa using key 0

/-- The derivative of the values of a polynomial in one variable. -/
theorem hasDerivAt_eval (p : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => eval (fun _ => x) p) (eval (fun _ => x) (pderiv 0 p)) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const x a
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i 0
    have h := hp.fun_mul (hasDerivAt_id' x)
    rw [Derivation.leibniz, pderiv_X_self]
    simpa [mul_comm, add_comm] using h

/-- Link: in one variable the formal integral for `P = (1 / (2 β))` is the quotient of two Gaussian
integrals over the real line. -/
theorem integral_eval_mul_exp {β : ℝ} (hβ : 0 < β) (p : MvPolynomial (Fin 1) ℝ) :
    ∫ x : ℝ, eval (fun _ => x) p * Real.exp (-β * x ^ 2) =
      formalGaussianIntegral (Matrix.of fun _ _ => (2 * β)⁻¹) p *
        ∫ x : ℝ, Real.exp (-β * x ^ 2) := by
  have h0 : ∫ x : ℝ, Real.exp (-β * x ^ 2) ≠ 0 := by
    rw [integral_gaussian]
    positivity
  let φ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => (∫ x : ℝ, eval (fun _ => x) p * Real.exp (-β * x ^ 2)) /
        ∫ x : ℝ, Real.exp (-β * x ^ 2)
      map_add' := fun p q => by
        rw [← add_div, ← MeasureTheory.integral_add (integrable_eval_mul_exp hβ p)
          (integrable_eval_mul_exp hβ q)]
        simp only [map_add, add_mul]
      map_smul' := fun c p => by
        simp only [smul_eval, mul_assoc, MeasureTheory.integral_const_mul, mul_div_assoc,
          RingHom.id_apply, smul_eq_mul] }
  have hφ : φ = formalGaussianIntegral (Matrix.of fun _ _ => (2 * β)⁻¹) := by
    refine eq_formalGaussianIntegral _ (Matrix.IsSymm.ext fun _ _ => rfl) ?_ fun a p => ?_
    · change (∫ x : ℝ, eval (fun _ => x) (1 : MvPolynomial (Fin 1) ℝ) * Real.exp (-β * x ^ 2)) / _ =
        1
      simp only [map_one, one_mul]
      exact div_self h0
    · obtain rfl := Subsingleton.elim a 0
      have hd : ∀ x : ℝ, HasDerivAt (fun x => eval (fun _ => x) p * Real.exp (-β * x ^ 2))
          (eval (fun _ => x) (pderiv 0 p) * Real.exp (-β * x ^ 2) -
            2 * β * (eval (fun _ => x) (X 0 * p) * Real.exp (-β * x ^ 2))) x := by
        intro x
        refine ((hasDerivAt_eval p x).fun_mul
          ((hasDerivAt_pow 2 x).const_mul (-β)).exp).congr_deriv ?_
        rw [map_mul, eval_X]
        push_cast
        ring
      have hi := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hd
        ((integrable_eval_mul_exp hβ _).sub ((integrable_eval_mul_exp hβ _).const_mul _))
        (integrable_eval_mul_exp hβ p)
      rw [MeasureTheory.integral_sub (integrable_eval_mul_exp hβ _)
        ((integrable_eval_mul_exp hβ _).const_mul _), MeasureTheory.integral_const_mul] at hi
      change (∫ x : ℝ, eval (fun _ => x) (X 0 * p) * Real.exp (-β * x ^ 2)) / _ =
        ∑ b, (2 * β)⁻¹ * ((∫ x : ℝ, eval (fun _ => x) (pderiv b p) * Real.exp (-β * x ^ 2)) / _)
      rw [Fin.sum_univ_one, sub_eq_zero.mp hi]
      field_simp
  rw [← hφ]
  exact (div_mul_cancel₀ _ h0).symm

end Published3.FormalGaussianIntegralSanity
