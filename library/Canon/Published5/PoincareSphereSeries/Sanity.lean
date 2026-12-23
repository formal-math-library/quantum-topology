/-
Tests of the series of the Poincaré homology sphere in the Habiro ring.
-/
import Canon.Published5.PoincareSphereSeries
import Canon.WRT.CassonInvariant
import Canon.WRT.UnifiedSurgery.Sanity

/-!
# The series of the Poincaré sphere: tests

* `proj_poincareSphereSeries`, `eq_poincareSphereSeries_iff`: for the polynomials `aₙ` with
  `(1 - q) aₙ = qⁿ (1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁺¹)`, the series is the one element of the Habiro ring
  whose class modulo `(q)_N` is that of `∑_{n < N} aₙ` for every `N`.
* `proj_one_add_mul_poincareSphereSeries`: the second formula of the source,
  `1 + q (1 - q) J = ∑ₙ qⁿ (1 - qⁿ) (1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁻¹)`.
* Values at roots of unity: `1` at those of order `1`, `2`, `3` and `6`, `-1` at those of order `4`,
  and `ζ + ζ² - ζ⁴` at a root `ζ` of order `5`.  The last one is not the value at `ζ⁻¹`, so that the
  series is not invariant under `q ↦ q⁻¹`, which reverses the orientation of the manifold.
* `coeff_taylor_poincareSphereSeries`: the expansion at `q = 1`, the Ohtsuki series of the manifold,
  begins `1 - 6 (q - 1) + 45 (q - 1)² - 464 (q - 1)³`.
* `exists_isUnifiedSurgeryValue_poincareSphereSeries`: the series is a value of the formula for the
  unified invariant on the manifold obtained by surgery with framing `-1` on a left-handed trefoil,
  and `-1` is then a value of the Casson invariant.
-/

namespace Published5

open Polynomial
open scoped Manifold ContDiff

/-- The polynomial `HabiroRingB.shiftedPochhammer n` times `1 - q` is the product of the factors
`1 - qⁱ` over `n + 1 ≤ i ≤ 2n + 1`. -/
theorem one_sub_X_mul_shiftedPochhammer_eq (n : ℕ) :
    (1 - X) * HabiroRingB.shiftedPochhammer n =
      ∏ i ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - X ^ i) := by
  have h : Finset.Icc (n + 1) (2 * n + 1) = Finset.Ico (n + 1) (2 * n + 2) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [HabiroRingB.one_sub_X_mul_shiftedPochhammer, h, Finset.prod_Ico_eq_prod_range,
    show 2 * n + 2 - (n + 1) = n + 1 by omega]

/-- **Formula (16.1)**: the class of the series modulo `(q)_N` is that of its first `N` terms,
`aₙ = qⁿ (1 - qⁿ⁺¹) (1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)`. -/
theorem proj_poincareSphereSeries (a : ℕ → ℤ[X])
    (ha : ∀ n, (1 - X) * a n = X ^ n * ∏ i ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - X ^ i)) (N : ℕ) :
    HabiroRingB.proj N poincareSphereSeries =
      Ideal.Quotient.mk _ (∑ n ∈ Finset.range N, a n) := by
  have h0 : (1 - X : ℤ[X]) ≠ 0 := fun h => by simpa using congrArg (coeff · 0) h
  have h : ∀ n, a n = X ^ n * HabiroRingB.shiftedPochhammer n := fun n =>
    mul_left_cancel₀ h0 (by rw [ha, mul_left_comm, one_sub_X_mul_shiftedPochhammer_eq])
  rw [poincareSphereSeries, HabiroRingB.proj_seriesSum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [h, HabiroRingB.proj_ofPolynomial]

/-- Formula (16.1) determines the series: it is the only element of the Habiro ring whose class
modulo `(q)_N` is that of the first `N` terms, for every `N`. -/
theorem eq_poincareSphereSeries_iff (a : ℕ → ℤ[X])
    (ha : ∀ n, (1 - X) * a n = X ^ n * ∏ i ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - X ^ i))
    (x : HabiroRingB) :
    x = poincareSphereSeries ↔
      ∀ N, HabiroRingB.proj N x = Ideal.Quotient.mk _ (∑ n ∈ Finset.range N, a n) :=
  ⟨fun h N => h ▸ proj_poincareSphereSeries a ha N,
    fun h => HabiroRingB.ext fun N => (h N).trans (proj_poincareSphereSeries a ha N).symm⟩

/-- The class of the series modulo `(q)_N`, with the polynomials of the definition. -/
theorem proj_poincareSphereSeries_eq (N : ℕ) :
    HabiroRingB.proj N poincareSphereSeries =
      Ideal.Quotient.mk _ (∑ n ∈ Finset.range N, X ^ n * HabiroRingB.shiftedPochhammer n) :=
  proj_poincareSphereSeries _
    (fun n => by rw [mul_left_comm, one_sub_X_mul_shiftedPochhammer_eq]) N

/-- **Formula (16.2)**: `1 + q (1 - q) J = ∑ₙ qⁿ (qⁿ; q)_n`, where
`(qⁿ; q)_n = (1 - qⁿ) (1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁻¹)`. -/
theorem proj_one_add_mul_poincareSphereSeries (N : ℕ) :
    HabiroRingB.proj N
        (1 + HabiroRingB.ofPolynomial (X * (1 - X)) * poincareSphereSeries) =
      Ideal.Quotient.mk _
        (∑ n ∈ Finset.range (N + 1), X ^ n * ∏ i ∈ Finset.Ico n (2 * n), (1 - X ^ i)) := by
  have hn : ∀ n : ℕ, X * (1 - X) * (X ^ n * HabiroRingB.shiftedPochhammer n) =
      X ^ (n + 1) * ∏ i ∈ Finset.Ico (n + 1) (2 * (n + 1)), (1 - X ^ i) := fun n => by
    rw [Finset.prod_Ico_eq_prod_range, show 2 * (n + 1) - (n + 1) = n + 1 by omega,
      ← HabiroRingB.one_sub_X_mul_shiftedPochhammer]
    ring
  rw [map_add, map_one, map_mul, HabiroRingB.proj_ofPolynomial, proj_poincareSphereSeries_eq,
    ← map_mul, Finset.mul_sum, Finset.sum_range_succ', ← map_one (Ideal.Quotient.mk _), ← map_add]
  simp only [hn]
  simp [add_comm]

/-! ### Values at roots of unity -/

section Values

variable {A : Type*} [CommRing A] {ζ : A}

/-- The value at a root of unity of order at most `N` is the sum of the values of the first `N`
terms. -/
theorem eval_poincareSphereSeries (hζ : IsOfFinOrder ζ) {N : ℕ} (hN : orderOf ζ ≤ N) :
    HabiroRingB.eval ζ hζ poincareSphereSeries =
      ∑ n ∈ Finset.range N, ζ ^ n * aeval ζ (HabiroRingB.shiftedPochhammer n) := by
  rw [HabiroRingB.eval_eq_aeval hζ hN (proj_poincareSphereSeries_eq N), map_sum]
  simp

/-- The value at `q = 1` is `1`. -/
theorem eval_one_poincareSphereSeries :
    HabiroRingB.eval (1 : A) IsOfFinOrder.one poincareSphereSeries = 1 := by
  rw [eval_poincareSphereSeries IsOfFinOrder.one (N := 1) (by simp)]
  simp [HabiroRingB.shiftedPochhammer]

/-- The value at `q = -1` is `1`. -/
theorem eval_neg_one_poincareSphereSeries (h : IsOfFinOrder (-1 : A)) :
    HabiroRingB.eval (-1 : A) h poincareSphereSeries = 1 := by
  rw [eval_poincareSphereSeries h (N := 2) (orderOf_le_of_pow_eq_one two_pos (by norm_num))]
  simp [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ]

/-- The value at a primitive cube root of unity is `1`. -/
theorem eval_poincareSphereSeries_of_order_three (hζ : IsOfFinOrder ζ)
    (h : 1 + ζ + ζ ^ 2 = 0) : HabiroRingB.eval ζ hζ poincareSphereSeries = 1 := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * h
  rw [eval_poincareSphereSeries hζ (N := 3) (orderOf_le_of_pow_eq_one three_pos h3)]
  simp [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ, h3, h]

/-- The value at a primitive fourth root of unity is `-1`. -/
theorem eval_poincareSphereSeries_of_order_four (hζ : IsOfFinOrder ζ) (h : ζ ^ 2 = -1) :
    HabiroRingB.eval ζ hζ poincareSphereSeries = -1 := by
  have h4 : ζ ^ 4 = 1 := by linear_combination (ζ ^ 2 - 1) * h
  rw [eval_poincareSphereSeries hζ (N := 4) (orderOf_le_of_pow_eq_one four_pos h4)]
  simp only [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.range_zero, Finset.sum_empty, Finset.prod_empty, map_mul, map_add, map_sub, map_pow,
    map_one, map_zero, aeval_X]
  linear_combination (-ζ ^ 3 - ζ ^ 2 + ζ + 2 +
      ζ ^ 3 * (1 + ζ) * ((1 - ζ ^ 5) * (1 - ζ ^ 6) * (1 - ζ ^ 7))) * h -
    ζ ^ 2 * (1 + ζ + ζ ^ 2) * (1 - ζ ^ 5) * h4

/-- The value at a primitive fifth root of unity `ζ` is `ζ + ζ² - ζ⁴`. -/
theorem eval_poincareSphereSeries_of_order_five (hζ : IsOfFinOrder ζ)
    (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    HabiroRingB.eval ζ hζ poincareSphereSeries = ζ + ζ ^ 2 - ζ ^ 4 := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * h
  rw [eval_poincareSphereSeries hζ (N := 5) (orderOf_le_of_pow_eq_one (by norm_num) h5)]
  simp only [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.range_zero, Finset.sum_empty, Finset.prod_empty, map_mul, map_add, map_sub, map_pow,
    map_one, map_zero, aeval_X, h5, zero_add, pow_zero, sub_self, mul_zero, zero_mul, one_mul,
    mul_one, add_zero, pow_one, h]
  linear_combination -h5

/-- The value at a primitive sixth root of unity is `1`: the terms of index `1` and `2` cancel. -/
theorem eval_poincareSphereSeries_of_order_six (hζ : IsOfFinOrder ζ) (h : ζ ^ 2 = ζ - 1) :
    HabiroRingB.eval ζ hζ poincareSphereSeries = 1 := by
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * h
  have h6 : ζ ^ 6 = 1 := by linear_combination (ζ ^ 3 - 1) * h3
  have hg : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 = 0 := by
    linear_combination (1 + ζ + ζ ^ 2) * h3
  rw [eval_poincareSphereSeries hζ (N := 6) (orderOf_le_of_pow_eq_one (by norm_num) h6)]
  simp only [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.range_zero, Finset.sum_empty, Finset.prod_empty, map_mul, map_add, map_sub, map_pow,
    map_one, map_zero, aeval_X, h6, hg, zero_add, pow_zero, sub_self, mul_zero, zero_mul, one_mul,
    mul_one, add_zero, pow_one]
  linear_combination (ζ + 3 * ζ ^ 2 + 3 * ζ ^ 3 - 4 * ζ ^ 5 - 5 * ζ ^ 6 - 3 * ζ ^ 7 + 2 * ζ ^ 9 +
    2 * ζ ^ 10 + ζ ^ 11) * h

/-- The values at a primitive fifth root of unity `ζ` and at its inverse `ζ⁴` differ, so that the
series is not fixed by `q ↦ q⁻¹`. -/
theorem eval_poincareSphereSeries_ne (hζ : IsOfFinOrder ζ) (hζ' : IsOfFinOrder (ζ ^ 4))
    (h1 : ζ ≠ 1) (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    HabiroRingB.eval ζ hζ poincareSphereSeries ≠
      HabiroRingB.eval (ζ ^ 4) hζ' poincareSphereSeries := by
  have h5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * h
  have h' : 1 + ζ ^ 4 + (ζ ^ 4) ^ 2 + (ζ ^ 4) ^ 3 + (ζ ^ 4) ^ 4 = 0 := by
    linear_combination h + (ζ ^ 3 + ζ ^ 7 + ζ ^ 2 + ζ ^ 11 + ζ ^ 6 + ζ) * h5
  rw [eval_poincareSphereSeries_of_order_five hζ h, eval_poincareSphereSeries_of_order_five hζ' h']
  intro h0
  refine h1 ?_
  have h2 : 2 * ζ + ζ ^ 2 - ζ ^ 3 - 2 * ζ ^ 4 = 0 := by
    linear_combination h0 + (ζ ^ 3 - ζ ^ 11 - ζ ^ 6 - ζ) * h5
  linear_combination (2 + 2 * ζ + 3 * ζ ^ 3) * h2 + (-1 - 2 * ζ - 3 * ζ ^ 2 + 6 * ζ ^ 3) * h

end Values

/-- **The Ohtsuki series of the Poincaré sphere** begins
`1 - 6 (q - 1) + 45 (q - 1)² - 464 (q - 1)³`. -/
theorem coeff_taylor_poincareSphereSeries (k : Fin 4) :
    PowerSeries.coeff (k : ℕ) (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSphereSeries) =
      ![1, -6, 45, -464] k := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ[X],
      ∑ n ∈ Finset.range 4, X ^ n * HabiroRingB.shiftedPochhammer n =
        1 - 6 * (X - 1) + 45 * (X - 1) ^ 2 - 464 * (X - 1) ^ 3 + (X - 1) ^ 4 * r := by
    refine ⟨-(X ^ 20 + 5 * X ^ 19 + 15 * X ^ 18 + 35 * X ^ 17 + 69 * X ^ 16 + 120 * X ^ 15 +
      189 * X ^ 14 + 274 * X ^ 13 + 370 * X ^ 12 + 470 * X ^ 11 + 566 * X ^ 10 + 650 * X ^ 9 +
      715 * X ^ 8 + 756 * X ^ 7 + 771 * X ^ 6 + 761 * X ^ 5 + 730 * X ^ 4 + 684 * X ^ 3 +
      629 * X ^ 2 + 571 * X + 515), ?_⟩
    simp only [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ, Finset.prod_range_succ,
      Finset.range_zero, Finset.sum_empty, Finset.prod_empty]
    ring
  have h1 : Polynomial.taylor (1 : ℤ) (X - 1) = X := by simp
  have h2 : ∀ n : ℕ, [n.AtLeastTwo] →
      Polynomial.taylor (1 : ℤ) (OfNat.ofNat n) = C (OfNat.ofNat n) := fun n _ =>
    Polynomial.taylor_C 1 _
  rw [HabiroRingB.coeff_taylor_eq IsOfFinOrder.one (n := 4) (by have := k.2; simp)
    (proj_poincareSphereSeries_eq 4), hr, RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ),
    Polynomial.map_id, map_add, map_sub, map_add, map_sub, Polynomial.taylor_mul,
    Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_pow,
    Polynomial.taylor_pow, Polynomial.taylor_pow, h1, Polynomial.taylor_one, h2, h2, h2]
  fin_cases k <;> simp [coeff_X_pow_mul', coeff_X, coeff_X_pow, coeff_one]

/-- The Casson invariant that the series gives, one sixth of the coefficient of `q - 1`, is
`-1`. -/
theorem cassonCoeff_poincareSphereSeries : WRT.IsCassonValue.coeff poincareSphereSeries = -1 := by
  have h := coeff_taylor_poincareSphereSeries 1
  rw [WRT.IsCassonValue.coeff, show (1 : ℕ) = ((1 : Fin 4) : ℕ) from rfl, h]
  norm_num

/-- The series is the one that Habiro's formula gives on the left-handed trefoil with framing
`-1`. -/
theorem poincareSphereSeries_eq_poincareSeries : poincareSphereSeries = WRT.poincareSeries :=
  rfl

/-- **The Poincaré sphere.**  Surgery with framing `-1` on a left-handed trefoil `K`, the closed
braid of the word `σ₀⁻³ σ₁ σ₂ σ₃`, gives an oriented 3-manifold `(M, o)` on which the series is a
value of the formula for the unified invariant; the Casson invariant of `(M, o)` then has the value
`-1`. -/
theorem exists_isUnifiedSurgeryValue_poincareSphereSeries :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        WRT.IsUnifiedSurgeryValue M o poincareSphereSeries ∧ WRT.IsCassonValue M o (-1) := by
  obtain ⟨K, M, _, _, _, o, hK, -, hs, hJ, -⟩ := WRT.exists_isUnifiedSurgeryValue_poincareSeries
  rw [← poincareSphereSeries_eq_poincareSeries] at hJ
  exact ⟨K, M, _, _, _, o, hK, hs, hJ, poincareSphereSeries, hJ,
    cassonCoeff_poincareSphereSeries.symm⟩

end Published5
