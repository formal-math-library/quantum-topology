/-
Tests for the two q-exponential series.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Links3.QuantumGroup.QExponentialSeries
import Canon.Published3.QuantumGroup.QExponentialSeries
import Canon.QuantumGroup.QExponential
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum

/-!
# Tests for the two `q`-exponential series

* At `q = 1` both are the exponential series; the coefficients of `x^3` at `q = 2` are `1/21` and
  `8/21`.
* `e_q(x) E_q(-x) = 1` when the `q`-integers are units.
* `QuantumGroup.qExponential` is the value of `e_q` at an element of a topological algebra, and
  `Hadic.qExp` that at a nilpotent element.
* The coefficients in terms of the `q`-factorials `(m)_q!` and, at the base `v⁻²`, of the quantum
  factorials `[m]_v!`.
-/

namespace Published3.QExponentialSeriesSanity

open Finset PowerSeries

/-- Value: at `q = 1` both series are the exponential series. -/
theorem at_one : qExpSeries (1 : ℚ) = exp ℚ ∧ secondQExpSeries (1 : ℚ) = exp ℚ := by
  have h : qExpSeries (1 : ℚ) = exp ℚ := by
    ext m
    have hm : ∏ j ∈ range m, ∑ l ∈ range (j + 1), (1 : ℚ) ^ l = m.factorial := by
      rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
      exact prod_congr rfl fun j _ => by simp
    rw [qExpSeries, coeff_mk, coeff_exp, hm, Ring.inverse_eq_inv']
    simp
  refine ⟨h, ?_⟩
  ext m
  rw [secondQExpSeries, coeff_mk, one_pow, one_mul, h]

/-- Value: the coefficients of `x^3` at `q = 2`, where `(3)_q! = 1 · 3 · 7`. -/
theorem coeff_three_at_two :
    coeff 3 (qExpSeries (2 : ℚ)) = 1 / 21 ∧ coeff 3 (secondQExpSeries (2 : ℚ)) = 8 / 21 := by
  have h : coeff 3 (qExpSeries (2 : ℚ)) = 1 / 21 := by
    rw [qExpSeries, coeff_mk, Ring.inverse_eq_inv']
    norm_num [prod_range_succ, sum_range_succ]
  refine ⟨h, ?_⟩
  rw [secondQExpSeries, coeff_mk, h]
  norm_num [Nat.choose]

variable {R : Type*} [CommRing R]

/-- Property: `e_q(x)` and `E_q(-x)` are inverse to each other when the `q`-integers are units. -/
theorem mul_eq_one {q : R} (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) :
    qExpSeries q * evalNegHom (secondQExpSeries q) = 1 :=
  qExpSeries_mul_secondQExpSeries hq

/-- Link: the `q`-exponential of an element of a topological algebra is the value of the series. -/
theorem qExponential_eq {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A] {q : R}
    (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) (x : A) :
    QuantumGroup.qExponential q x = ∑' m, coeff m (qExpSeries q) • x ^ m := by
  refine tsum_congr fun m => ?_
  have h : IsUnit (∏ j ∈ range m, ∑ l ∈ range (j + 1), q ^ l) := IsUnit.prod_iff.2 fun j _ => hq j
  obtain ⟨u, hu⟩ := h
  rw [qExpSeries, coeff_mk, Algebra.smul_def, ← hu, Ring.inverse_unit]
  exact congrArg (· * x ^ m) (Ring.inverse_unit (Units.map (algebraMap R A : R →* A) u))

/-- Link: the `h`-adic `q`-exponential of a nilpotent element is the value of the series. -/
theorem hadic_qExp_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A] {p : k⟦X⟧}
    (hp : ∀ j, IsUnit (∑ l ∈ range (j + 1), p ^ l)) {x : A} {N : ℕ} (hx : x ^ N = 0) :
    Hadic.qExp k p x = ∑ m ∈ range N, coeff m (qExpSeries p) • x ^ m := by
  rw [Hadic.qExp_eq_sum_range k p N fun _ hm => Hadic.qExpTerm_eq_zero_of_pow_eq_zero k p hx hm]
  refine sum_congr rfl fun m _ => ?_
  obtain ⟨u, hu⟩ := IsUnit.prod_iff.2 fun j (_ : j ∈ range m) => hp j
  rw [Hadic.qExpTerm, qExpSeries, coeff_mk, Algebra.smul_def, ← hu, Ring.inverse_unit]
  exact congrArg (· * x ^ m) (Ring.inverse_unit (Units.map (algebraMap k⟦X⟧ A : k⟦X⟧ →* A) u))

/-- Link: the coefficients are the inverses of the `q`-factorials. -/
theorem coeff_eq_inverse_qFactorial (q : Rˣ) (m : ℕ) :
    coeff m (qExpSeries (q : R)) = Ring.inverse (qFactorial q m) := by
  rw [qExpSeries, coeff_mk, qFactorial]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have h1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
  have h2 : (-((j : ℤ) + 1)).toNat = 0 := by omega
  rw [qInt, h1, h2, range_zero, sum_empty, sub_zero]
  exact sum_congr rfl fun l _ => (Units.val_pow_eq_pow_val q l).symm

/-- Link: the coefficients at the base `v⁻²` in terms of the quantum factorials `[m]_v!`. -/
theorem coeff_mul_qFactorial (v : Rˣ) (m : ℕ) (h : IsUnit (QuantumGroup.qFactorial v m)) :
    coeff m (qExpSeries (((v ^ 2)⁻¹ : Rˣ) : R)) * QuantumGroup.qFactorial v m =
      (v : R) ^ m.choose 2 :=
  coeff_qExpSeries_mul_qFactorial v m h

end Published3.QExponentialSeriesSanity
