import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The binomials of a square of a Cartan element over `ℤ[v, v⁻¹]`

Multiplied by `(q; q)_n`, for `q = v ^ (2 d)`, the binomial of the `n`-th Cartan basis element is a
Laurent polynomial `P_n(x)` in the square `x` of the Cartan element, with exponents from `-⌊n/2⌋`
to `⌈n/2⌉`. For the pairing `(x ^ a, x ^ b) ↦ q ^ (-a b)` these polynomials are orthogonal.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 5.16.

## Main definitions

* `Canon.FormalQuantumGroup.binomialPoly`: the polynomial `x ^ ⌊n/2⌋ P_n(x)`.
* `Canon.FormalQuantumGroup.binomialValue`: the value `P_n(q ^ (-a))`.

## Main results

* `Canon.FormalQuantumGroup.sum_coeff_mul_binomialValue`: orthogonality.
* `Canon.FormalQuantumGroup.pochhammer_smul_evenCartanSeries`: the series of the binomial.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

/-- The polynomial `∏ (1 - q ^ (j - ⌊(n-1)/2⌋) x)` over `j < n`, with `q = v ^ (2 d)`. -/
def binomialPoly (d n : ℕ) : Polynomial ℤ[T;T⁻¹] :=
  ∏ j ∈ Finset.range n,
    (1 - Polynomial.C (T (2 * d * ((j : ℤ) - ((n - 1) / 2 : ℕ)))) * Polynomial.X)

/-- The value at `x = q ^ (-a)` of `x ^ (-⌊n/2⌋)` times the polynomial. -/
def binomialValue (d n : ℕ) (a : ℤ) : ℤ[T;T⁻¹] :=
  T (2 * d * a * (n / 2 : ℕ)) * (binomialPoly d n).eval (T (-(2 * d * a)))

/-- The polynomial has degree at most `n`. -/
theorem natDegree_binomialPoly_le (d n : ℕ) : (binomialPoly d n).natDegree ≤ n := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp)
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_C_mul_X_pow_le _ 1 |>.trans' (by rw [pow_one])

/-- The value is the pairing of `x ^ a` with the Laurent polynomial. -/
theorem binomialValue_eq_sum (d n : ℕ) (a : ℤ) :
    binomialValue d n a = ∑ b ∈ Finset.range (n + 1),
      (binomialPoly d n).coeff b * T (-(2 * d * a * ((b : ℤ) - (n / 2 : ℕ)))) := by
  rw [binomialValue, Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_binomialPoly_le d n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [LaurentPolynomial.T_pow, mul_left_comm, ← LaurentPolynomial.T_add]
  congr 2
  ring

/-- The value as a product. -/
theorem binomialValue_eq_prod (d n : ℕ) (a : ℤ) :
    binomialValue d n a = T (2 * d * a * (n / 2 : ℕ)) *
      ∏ j ∈ Finset.range n, (1 - T (2 * d * ((j : ℤ) - ((n - 1) / 2 : ℕ) - a))) := by
  rw [binomialValue, binomialPoly, Polynomial.eval_prod]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, ← LaurentPolynomial.T_add]
  congr 2
  ring

/-- The value vanishes on the exponents of the smaller binomials. -/
theorem binomialValue_eq_zero (d : ℕ) {n : ℕ} {a : ℤ} (h1 : -(((n - 1) / 2 : ℕ) : ℤ) ≤ a)
    (h2 : a + ((n - 1) / 2 : ℕ) < n) : binomialValue d n a = 0 := by
  rw [binomialValue_eq_prod, Finset.prod_eq_zero
    (i := (a + ((n - 1) / 2 : ℕ)).toNat) (by simp; omega), mul_zero]
  rw [Int.toNat_of_nonneg (by omega), show a + ((n - 1) / 2 : ℕ) - ((n - 1) / 2 : ℕ) - a = 0 by
    ring,
    mul_zero, LaurentPolynomial.T_zero, sub_self]

/-- The pairing of two binomials is symmetric. -/
theorem sum_coeff_mul_binomialValue_comm (d m n : ℕ) :
    ∑ b ∈ Finset.range (m + 1),
        (binomialPoly d m).coeff b * binomialValue d n ((b : ℤ) - (m / 2 : ℕ)) =
      ∑ b ∈ Finset.range (n + 1),
        (binomialPoly d n).coeff b * binomialValue d m ((b : ℤ) - (n / 2 : ℕ)) := by
  simp only [binomialValue_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_left_comm]
  congr 3
  ring

/-- Binomials of different index are orthogonal: the smaller one. -/
theorem sum_coeff_mul_binomialValue_of_lt (d : ℕ) {m n : ℕ} (h : m < n) :
    ∑ b ∈ Finset.range (m + 1),
      (binomialPoly d m).coeff b * binomialValue d n ((b : ℤ) - (m / 2 : ℕ)) = 0 := by
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [Finset.mem_range] at hb
  rw [binomialValue_eq_zero d (by omega) (by omega), mul_zero]

/-- The product `∏ (1 - q ^ (-i))` over `1 ≤ i ≤ n`. -/
theorem prod_one_sub_T_neg (d n : ℕ) :
    ∏ i ∈ Finset.range n, (1 - T (-(2 * d * ((i : ℤ) + 1)))) =
      (-1 : ℤ[T;T⁻¹]) ^ n * T (-(d * (n * (n + 1) : ℤ))) * qPochhammer (T (2 * d : ℤ)) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, qPochhammer, qPochhammer, Finset.prod_range_succ,
      LaurentPolynomial.T_pow,
      show -((d : ℤ) * (((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 1))) =
        -(d * (n * (n + 1) : ℤ)) + -(2 * d * ((n : ℤ) + 1)) by push_cast; ring,
      LaurentPolynomial.T_add,
      show (((n + 1 : ℕ) : ℤ)) * (2 * d) = 2 * d * ((n : ℤ) + 1) by push_cast; ring]
    have h : T (-(2 * d * ((n : ℤ) + 1))) * T (2 * d * ((n : ℤ) + 1)) = (1 : ℤ[T;T⁻¹]) := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    linear_combination (-((-1 : ℤ[T;T⁻¹]) ^ n * T (-(d * (n * (n + 1) : ℤ))) *
      ∏ i ∈ Finset.range n, (1 - T (2 * d : ℤ) ^ (i + 1)))) * h

/-- The pairing of a binomial with itself. -/
theorem sum_coeff_mul_binomialValue_self (d n : ℕ) :
    ∑ b ∈ Finset.range (n + 1),
        (binomialPoly d n).coeff b * binomialValue d n ((b : ℤ) - (n / 2 : ℕ)) =
      T (-(2 * d * (((n + 1) / 2 : ℕ) : ℤ) ^ 2)) * qPochhammer (T (2 * d : ℤ)) n := by
  rcases Nat.even_or_odd' n with ⟨l, rfl | rfl⟩
  · rw [Finset.sum_eq_single 0]
    · have h0 : (binomialPoly d (2 * l)).coeff 0 = 1 := by
        simp [binomialPoly, Polynomial.coeff_zero_prod]
      rw [h0, one_mul, binomialValue_eq_prod, show (2 * l) / 2 = l by omega,
        show (2 * l + 1) / 2 = l by omega, qPochhammer]
      congr 1
      · congr 1
        push_cast
        ring
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [LaurentPolynomial.T_pow, show (2 * l - 1) / 2 = l - 1 by omega]
        congr 2
        rw [Nat.cast_sub (by omega : 1 ≤ l)]
        push_cast
        ring
    · intro b hb hb0
      rw [Finset.mem_range] at hb
      rw [binomialValue_eq_zero d (by omega) (by omega), mul_zero]
    · simp
  · rw [Finset.sum_eq_single (2 * l + 1)]
    · have h0 : (binomialPoly d (2 * l + 1)).coeff (2 * l + 1) = -1 := by
        have hT : ∏ j ∈ Finset.range (2 * l + 1), T (2 * d * ((j : ℤ) - l)) = (1 : ℤ[T;T⁻¹]) := by
          have hinv : ∏ j ∈ Finset.range (2 * l + 1), (T (2 * d * ((j : ℤ) - l)) : ℤ[T;T⁻¹]) =
              T (∑ j ∈ Finset.range (2 * l + 1), 2 * d * ((j : ℤ) - l)) := by
            induction Finset.range (2 * l + 1) using Finset.induction with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.prod_insert hj, Finset.sum_insert hj, LaurentPolynomial.T_add, ih]
          rw [hinv, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            show ∑ j ∈ Finset.range (2 * l + 1), (j : ℤ) = (2 * l + 1) * l by
              rw [← Nat.cast_sum, Finset.sum_range_id, show (2 * l + 1) * (2 * l + 1 - 1) / 2 =
                (2 * l + 1) * l by rw [show 2 * l + 1 - 1 = l * 2 by omega, ← mul_assoc,
                  Nat.mul_div_cancel _ two_pos]]
              push_cast; ring]
          simp
        have hl : ((2 * l + 1 : ℕ) - 1) / 2 = l := by omega
        have hc : ∀ j : ℕ, ((1 - Polynomial.C (T (2 * d * ((j : ℤ) - l))) * Polynomial.X :
            Polynomial ℤ[T;T⁻¹]).coeff 1) = -T (2 * d * ((j : ℤ) - l)) := fun j ↦ by
          simp [Polynomial.coeff_one]
        have h := Polynomial.coeff_prod_of_natDegree_le
          (fun j ↦ (1 - Polynomial.C (T (2 * d * ((j : ℤ) - l))) * Polynomial.X :
            Polynomial ℤ[T;T⁻¹])) 1 (s := Finset.range (2 * l + 1)) fun j _ ↦
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) (Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)))
        rw [Finset.card_range, mul_one] at h
        rw [binomialPoly, hl, h]
        simp only [hc, Finset.prod_neg, Finset.card_range, hT, mul_one]
        rw [pow_succ, pow_mul]
        simp
      rw [h0, binomialValue_eq_prod, show (2 * l + 1) / 2 = l by omega,
        show (2 * l + 1 + 1) / 2 = l + 1 by omega, show (2 * l + 1 - 1) / 2 = l by omega]
      rw [← Finset.prod_range_reflect]
      rw [Finset.prod_congr (s₁ := Finset.range (2 * l + 1)) rfl (g := fun i ↦ (1 : ℤ[T;T⁻¹]) - T
        (-(2 * d * ((i : ℤ) + 1))))
        fun i hi ↦ by
          rw [Finset.mem_range] at hi
          congr 2
          rw [show ((2 * l + 1 - 1 - i : ℕ) : ℤ) = 2 * l - i by omega]
          push_cast
          ring, prod_one_sub_T_neg, pow_succ, pow_mul]
      simp only [even_two, Even.neg_pow, one_pow, one_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc,
        ← LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
    · intro b hb hb0
      rw [Finset.mem_range] at hb
      rw [binomialValue_eq_zero d (by omega) (by omega), mul_zero]
    · simp

/-- The orthogonality of the binomials. -/
theorem sum_coeff_mul_binomialValue (d m n : ℕ) :
    ∑ b ∈ Finset.range (m + 1),
        (binomialPoly d m).coeff b * binomialValue d n ((b : ℤ) - (m / 2 : ℕ)) =
      if m = n then T (-(2 * d * (((n + 1) / 2 : ℕ) : ℤ) ^ 2)) * qPochhammer (T (2 * d : ℤ)) n
      else 0 := by
  split_ifs with h
  · rw [h, sum_coeff_mul_binomialValue_self]
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact sum_coeff_mul_binomialValue_of_lt d h
    · rw [sum_coeff_mul_binomialValue_comm, sum_coeff_mul_binomialValue_of_lt d h]

/-- The monomials of `ℤ[v, v⁻¹]` are exponentials in `ℏ`. -/
theorem formalParameterHom_T (z : ℤ) :
    formalParameterHom (T z) =
      (QuantumGroup.formalExp ((z : ℂ) * algebraMap ℚ ℂ (1 / 2)) : PowerSeries ℂ) := by
  rw [formalParameterHom, LaurentPolynomial.eval₂_T, QuantumGroup.formalExp_intCast_mul]

/-- The symbol `(q; q)_n` as a series in `ℏ` is the quotient series times `(-ℏ) ^ n`. -/
theorem formalParameterHom_qPochhammer (d n : ℕ) :
    formalParameterHom (qPochhammer (T (2 * d : ℤ)) n) =
      (-PowerSeries.X : PowerSeries ℂ) ^ n * pochhammerQuotient (d : ℂ) n := by
  rw [pochhammerQuotient, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib, map_qPochhammer, qPochhammer]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [formalParameterHom_T, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← QuantumGroup.formalExp_intCast_mul, neg_mul,
    show ((((j + 1 : ℕ) : ℤ) : ℂ) * ((((2 * d : ℤ)) : ℂ) * algebraMap ℚ ℂ (1 / 2))) =
      (d : ℂ) * ((j : ℂ) + 1) by push_cast; simp [map_ofNat]; ring]
  ext m
  rcases m with _ | m
  · simp [QuantumGroup.formalExp, PowerSeries.coeff_rescale, PowerSeries.coeff_zero_X_mul,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_succ_X_mul, divX]

/-- `(q; q)_n` times the series of the binomial is the sum of the exponentials of the Laurent
polynomial. -/
theorem pochhammer_smul_evenCartanSeries_X (d n : ℕ) (hd : d ≠ 0) :
    scalarSeries (formalParameterHom (qPochhammer (T (2 * d : ℤ)) n)) *
        evenCartanSeries (d : ℂ) (Polynomial.X : Polynomial ℂ) n =
      ∑ b ∈ Finset.range (n + 1), scalarSeries (formalParameterHom ((binomialPoly d n).coeff b)) *
        expSeries (k := ℂ) (((((b : ℤ) - (n / 2 : ℕ)) : ℤ) : ℂ) •
          (Polynomial.X : Polynomial ℂ)) := by
  set e := expSeries (k := ℂ) (Polynomial.X : Polynomial ℂ) with he
  set φ := (scalarSeries (A := Polynomial ℂ)).comp formalParameterHom with hφ
  have hadd : ∀ x y : Polynomial ℂ,
      expSeries (k := ℂ) (x + y) = expSeries (k := ℂ) x * expSeries (k := ℂ) y :=
    fun x y ↦ expSeries_add_of_commute (Commute.all x y)
  have hpow : ∀ b : ℕ, e ^ b = expSeries (k := ℂ) ((b : ℂ) • (Polynomial.X : Polynomial ℂ)) := by
    intro b
    induction b with
    | zero => simp [expSeries_zero_eq_one]
    | succ b ih => rw [pow_succ, ih, he, ← hadd, Nat.cast_succ, add_smul, one_smul]
  have hrhs : ∀ b : ℕ, expSeries (k := ℂ)
      (((((b : ℤ) - (n / 2 : ℕ)) : ℤ) : ℂ) • (Polynomial.X : Polynomial ℂ)) =
      expSeries (k := ℂ) (-((n / 2 : ℕ) : ℂ) • (Polynomial.X : Polynomial ℂ)) * e ^ b := fun b ↦ by
    rw [hpow, ← hadd, ← add_smul]
    congr 2
    generalize n / 2 = l
    push_cast
    ring
  simp_rw [hrhs, mul_left_comm (scalarSeries _) (expSeries (k := ℂ) (-((n / 2 : ℕ) : ℂ) •
    (Polynomial.X : Polynomial ℂ))), ← Finset.mul_sum]
  rw [show ∑ b ∈ Finset.range (n + 1), scalarSeries (formalParameterHom
      ((binomialPoly d n).coeff b)) * e ^ b = (binomialPoly d n).eval₂ φ e from
    (Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le (natDegree_binomialPoly_le d n)) e).symm,
    binomialPoly, Polynomial.eval₂_finsetProd]
  rw [formalParameterHom_qPochhammer, map_mul, evenCartanSeries, ← mul_assoc, ← mul_assoc,
    mul_assoc (scalarSeries ((-PowerSeries.X) ^ n)), ← map_mul,
    PowerSeries.mul_inv_cancel _
      (constantCoeff_pochhammerQuotient_ne_zero (Nat.cast_ne_zero.2 hd) n),
    map_one, mul_one, mul_comm (scalarSeries _) (expSeries (k := ℂ) _), mul_assoc,
    List.prod_ofFn, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range, map_prod,
    ← Finset.prod_range fun j ↦ divX (expSeries (k := ℂ) ((Polynomial.X : Polynomial ℂ) +
      ((d : ℂ) * ((j : ℂ) - ((n - 1) / 2 : ℕ))) • (1 : Polynomial ℂ))),
    ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, hadd, expSeries_smul_one, mul_comm e, hφ, RingHom.comp_apply,
    formalParameterHom_T,
    show (((2 * d * ((j : ℤ) - ((n - 1) / 2 : ℕ)) : ℤ)) : ℂ) * algebraMap ℚ ℂ (1 / 2) =
      (d : ℂ) * ((j : ℂ) - ((n - 1) / 2 : ℕ)) by
        generalize (n - 1) / 2 = l; push_cast; simp [map_ofNat]; ring]
  ext m
  rcases m with _ | m
  · simp [he, expSeries, scalarSeries, QuantumGroup.formalExp, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [scalarSeries, divX, PowerSeries.coeff_succ_X_mul, neg_mul]

/-- The same identity at any element of an algebra. -/
theorem pochhammer_smul_evenCartanSeries {A : Type*} [Ring A] [Algebra ℂ A] (d n : ℕ) (hd : d ≠ 0)
    (y : A) :
    scalarSeries (formalParameterHom (qPochhammer (T (2 * d : ℤ)) n)) *
        evenCartanSeries (d : ℂ) y n =
      ∑ b ∈ Finset.range (n + 1), scalarSeries (formalParameterHom ((binomialPoly d n).coeff b)) *
        expSeries (k := ℂ) (((((b : ℤ) - (n / 2 : ℕ)) : ℤ) : ℂ) • y) := by
  simpa [map_mul, map_sum, mapAlgHom_evenCartanSeries, mapAlgHom_scalarSeries,
    mapAlgHom_expSeries_apply] using congrArg (PowerSeries.mapAlgHom (Polynomial.aeval y))
      (pochhammer_smul_evenCartanSeries_X d n hd)

end Canon.FormalQuantumGroup

end
