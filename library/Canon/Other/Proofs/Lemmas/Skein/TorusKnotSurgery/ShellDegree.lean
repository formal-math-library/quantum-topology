import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.Skein.Slide.ShellAlgebra
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.WeightReduction

/-!
# Curves beside powers of the core of a filled shell

Where the inner side of a shell is filled, a curve on the shell with `a` turns along the core,
united with a power of the core inside it, is a polynomial in the core. Its degree exceeds the
exponent by at most `|a|`, and the coefficient in that degree is a unit if `a ≠ 0`.

## Main results

* `Canon.ProductToSum.Filling.apply_aeval_mul`
* `Canon.ProductToSum.raisesBy_curveOperator`
-/

noncomputable section

open Polynomial

namespace Canon.ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {A : Rˣ} {T : ℤ × ℤ → S}
  {N : Type*} [AddCommGroup N] [Module R N] {f : S →ₗ[R] N} {U : N →ₗ[R] N}

/-- The degree and the top coefficient of the rescaled Chebyshev polynomials over any ring. -/
lemma natDegree_chebyshevS_le (n : ℕ) :
    (Chebyshev.S R n).natDegree ≤ n ∧ (Chebyshev.S R n).coeff n = 1 := by
  obtain ⟨hm, hd⟩ := Canon.chebyshevS_monic_and_natDegree ℤ n
  have hc : (Chebyshev.S ℤ n).coeff n = 1 := by simpa [hd] using hm.coeff_natDegree
  rw [← Chebyshev.map_S (Int.castRingHom R) n, coeff_map, hc, map_one]
  exact ⟨natDegree_map_le.trans hd.le, rfl⟩

/-- The polynomial of the curve `(a, b)` for `a ≥ 0`. -/
def curvePolynomialNat (A : Rˣ) (a : ℕ) (b : ℤ) : R[X] :=
  (((-A ^ ((a : ℤ) + 2)) ^ b : Rˣ) : R) • Chebyshev.S R a -
    (((-A ^ ((a : ℤ) - 2)) ^ b : Rˣ) : R) • Chebyshev.S R ((a : ℤ) - 2)

/-- The polynomial in the core of the curve `v`. -/
def curvePolynomial (A : Rˣ) (v : ℤ × ℤ) : R[X] :=
  if 0 ≤ v.1 then curvePolynomialNat A v.1.natAbs v.2 else curvePolynomialNat A v.1.natAbs (-v.2)

/-- The polynomial of a curve has the number of turns as degree. -/
lemma natDegree_curvePolynomialNat (a : ℕ) (b : ℤ) :
    (curvePolynomialNat A a b).natDegree ≤ a ∧
      (0 < a → IsUnit ((curvePolynomialNat A a b).coeff a)) := by
  obtain ⟨hd, hc⟩ := natDegree_chebyshevS_le (R := R) a
  rcases lt_trichotomy a 1 with h | rfl | h
  · obtain rfl : a = 0 := by omega
    simp only [curvePolynomialNat, Nat.cast_zero, zero_sub, Chebyshev.S_neg_two, Chebyshev.S_zero,
      lt_self_iff_false, IsEmpty.forall_iff, and_true]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_smul_le _ _).trans natDegree_one.le)
      ((natDegree_smul_le _ _).trans (by rw [natDegree_neg, natDegree_one])))
  · rw [curvePolynomialNat, show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, Chebyshev.S_neg_one,
      smul_zero, sub_zero]
    refine ⟨(natDegree_smul_le _ _).trans hd, fun _ => ?_⟩
    rw [coeff_smul, hc, smul_eq_mul, mul_one]
    exact Units.isUnit _
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    obtain ⟨hd', -⟩ := natDegree_chebyshevS_le (R := R) m
    rw [curvePolynomialNat, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by push_cast; ring]
    refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hd)
      ((natDegree_smul_le _ _).trans (hd'.trans (by omega)))), fun _ => ?_⟩
    rw [coeff_sub, coeff_smul, coeff_smul, hc, coeff_eq_zero_of_natDegree_lt (by omega),
      smul_zero, sub_zero, smul_eq_mul, mul_one]
    exact Units.isUnit _

/-- The polynomial of a curve has the number of turns as degree. -/
lemma natDegree_curvePolynomial (v : ℤ × ℤ) :
    (curvePolynomial A v).natDegree ≤ v.1.natAbs ∧
      (0 < v.1.natAbs → IsUnit ((curvePolynomial A v).coeff v.1.natAbs)) := by
  unfold curvePolynomial
  split <;> exact natDegree_curvePolynomialNat _ _

/-- The value at a curve is that of its polynomial in the core. -/
lemma Filling.apply_curve (h : Filling A T f U) (v : ℤ × ℤ) :
    f (T v) = f (aeval (T (1, 0)) (curvePolynomial A v)) := by
  obtain ⟨a, b⟩ := v
  unfold curvePolynomial
  split_ifs with ha
  · simp only [curvePolynomialNat, map_sub, map_smul,
      show ((Int.natAbs a : ℕ) : ℤ) = a by simpa using ha]
    exact h.apply a b
  · rw [← apply_neg h.threaded]
    simp only [curvePolynomialNat, map_sub, map_smul, Prod.neg_mk,
      show ((Int.natAbs a : ℕ) : ℤ) = -a by simp at ha; omega]
    exact h.apply (-a) (-b)

/-- The polynomial in the core of the curve `v` beside the power `r` of the core. -/
def powerCurvePolynomial (A : Rˣ) : ℕ → ℤ × ℤ → R[X]
  | 0, v => curvePolynomial A v
  | r + 1, v => ((A ^ det (1, 0) v : Rˣ) : R) • powerCurvePolynomial A r ((1, 0) + v) +
      ((A ^ (-det (1, 0) v) : Rˣ) : R) • powerCurvePolynomial A r ((1, 0) - v)

/-- The polynomial of a curve beside a power has the exponent and the turns as degree. -/
lemma natDegree_powerCurvePolynomial (r : ℕ) (v : ℤ × ℤ) :
    (powerCurvePolynomial A r v).natDegree ≤ r + v.1.natAbs ∧
      (0 < v.1.natAbs → IsUnit ((powerCurvePolynomial A r v).coeff (r + v.1.natAbs))) := by
  induction r generalizing v with
  | zero => simpa [powerCurvePolynomial] using natDegree_curvePolynomial v
  | succ r ih =>
    obtain ⟨a, b⟩ := v
    obtain ⟨hd, hu⟩ := ih ((1, 0) + (a, b))
    obtain ⟨hd', hu'⟩ := ih ((1, 0) - (a, b))
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at hd hu hd' hu'
    simp only [powerCurvePolynomial, Prod.mk_add_mk, Prod.mk_sub_mk]
    refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (hd.trans ?_))
      ((natDegree_smul_le _ _).trans (hd'.trans ?_))), fun ha => ?_⟩
    · omega
    · omega
    rw [coeff_add, coeff_smul, coeff_smul]
    rcases lt_or_gt_of_ne (Int.natAbs_pos.1 ha) with hneg | hpos
    · rw [show r + 1 + a.natAbs = r + (1 - a).natAbs by omega,
        coeff_eq_zero_of_natDegree_lt (p := powerCurvePolynomial A r (1 + a, 0 + b))
          (by omega), smul_zero, zero_add, smul_eq_mul]
      exact (Units.isUnit _).mul (hu' (by omega))
    · rw [show r + 1 + a.natAbs = r + (1 + a).natAbs by omega,
        coeff_eq_zero_of_natDegree_lt (p := powerCurvePolynomial A r (1 - a, 0 - b))
          (by omega), smul_zero, add_zero, smul_eq_mul]
      exact (Units.isUnit _).mul (hu (by omega))

/-- The value at a power of the core beside a curve is that of a polynomial in the core. -/
lemma Filling.apply_pow_mul (h : Filling A T f U) (r : ℕ) (v : ℤ × ℤ) :
    f (T (1, 0) ^ r * T v) = f (aeval (T (1, 0)) (powerCurvePolynomial A r v)) := by
  induction r generalizing v with
  | zero => simpa [powerCurvePolynomial] using h.apply_curve v
  | succ r ih =>
    rw [pow_succ, mul_assoc, h.holds (1, 0) v, mul_add, mul_smul_comm, mul_smul_comm, map_add,
      map_smul, map_smul, ih, ih, powerCurvePolynomial, map_add, map_smul, map_smul, map_add,
      map_smul, map_smul]

/-- The operator on polynomials in the core that puts the curve `v` outside. -/
def curveOperator (A : Rˣ) (v : ℤ × ℤ) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun r => LinearMap.toSpanSingleton R R[X] (powerCurvePolynomial A r v)

/-- The operator on a power. -/
lemma curveOperator_X_pow (v : ℤ × ℤ) (r : ℕ) :
    curveOperator A v (X ^ r) = powerCurvePolynomial A r v := by
  rw [curveOperator, lsum_apply, ← monomial_one_right_eq_X_pow,
    sum_monomial_index _ _ (by simp), LinearMap.toSpanSingleton_apply_one]

/-- The operator of a curve raises degrees by its number of turns along the core. -/
lemma raisesBy_curveOperator (v : ℤ × ℤ) :
    WeightReduction.RaisesBy (curveOperator A v) v.1.natAbs where
  natDegree_le r := by
    rw [curveOperator_X_pow]
    exact (natDegree_powerCurvePolynomial r v).1
  isUnit_coeff h r := by
    rw [curveOperator_X_pow]
    exact (natDegree_powerCurvePolynomial r v).2 h

/-- The value at a polynomial in the core beside a curve is given by the operator of the curve. -/
theorem Filling.apply_aeval_mul (h : Filling A T f U) (v : ℤ × ℤ) (g : R[X]) :
    f (aeval (T (1, 0)) g * T v) = f (aeval (T (1, 0)) (curveOperator A v g)) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | monomial r c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, map_pow, aeval_X,
      smul_mul_assoc, map_smul, h.apply_pow_mul, curveOperator_X_pow, map_smul, map_smul]

end Canon.ProductToSum

end
