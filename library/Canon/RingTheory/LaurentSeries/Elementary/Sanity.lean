import Canon.RingTheory.LaurentSeries.Elementary
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open scoped Polynomial

open OrderDual (toDual ofDual)

/-- In `R((X))`, `X⁻¹ · X = 1`, where `X` is the image of the power-series
variable and `X⁻¹` the series with the single coefficient `1` at `-1`.
Catalogue: nt-def-ring-of-formal-laurent-series. -/
theorem LaurentSeries.single_neg_one_mul_ofPowerSeries_X (R : Type*) [Semiring R] :
    (HahnSeries.single (-1 : ℤ) (1 : R) : LaurentSeries R) *
      HahnSeries.ofPowerSeries ℤ R PowerSeries.X = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

/-- The series `1 + X + X² + ⋯` (coefficient `1` at every `i ≥ 0`) is a formal Laurent series:
infinitely many positive-power terms are allowed.
Catalogue: nt-def-ring-of-formal-laurent-series. -/
theorem LaurentSeries.exists_coeff_eq_ite_nonneg (R : Type*) [Zero R] [One R] :
    ∃ g : LaurentSeries R, ∀ i : ℤ, g.coeff i = if 0 ≤ i then 1 else 0 := by
  refine ⟨HahnSeries.ofSuppBddBelow (fun j : ℤ => if 0 ≤ j then (1 : R) else 0) ⟨0, ?_⟩,
    fun i => rfl⟩
  intro j hj
  rw [Function.mem_support] at hj
  exact by_contra fun h => hj (if_neg h)

/-- Every formal Laurent series has only finitely many negative-power terms: its coefficients
vanish below some `m ∈ ℤ`.
Catalogue: nt-def-ring-of-formal-laurent-series. -/
theorem LaurentSeries.exists_coeff_eq_zero_of_lt {R : Type*} [Zero R] (g : LaurentSeries R) :
    ∃ m : ℤ, ∀ i : ℤ, i < m → g.coeff i = 0 :=
  ⟨HahnSeries.order g, fun _ hi => HahnSeries.coeff_eq_zero_of_lt_order hi⟩

namespace ReversedLaurentSeries

/-- The series `1 + X⁻¹ + X⁻² + ⋯` (coefficient `1` at every `i ≤ 0`) is a reversed Laurent
series: infinitely many negative-power terms are allowed.
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
theorem exists_coeff_eq_ite_nonpos (R : Type*) [Zero R] [One R] :
    ∃ g : ReversedLaurentSeries R, ∀ i : ℤ, g.coeff i = if i ≤ 0 then 1 else 0 := by
  refine ⟨HahnSeries.ofSuppBddBelow
      (fun j : ℤᵒᵈ => if ofDual j ≤ 0 then (1 : R) else 0) ⟨toDual 0, ?_⟩, fun i => rfl⟩
  intro j hj
  rw [Function.mem_support] at hj
  exact OrderDual.toDual_le.mpr (by_contra fun h => hj (if_neg h))

/-- Every reversed Laurent series has only finitely many positive-power terms: its coefficients
vanish above some `m ∈ ℤ`.
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
theorem exists_coeff_eq_zero_of_lt {R : Type*} [Zero R] (g : ReversedLaurentSeries R) :
    ∃ m : ℤ, ∀ i : ℤ, m < i → g.coeff i = 0 := by
  refine ⟨ofDual (HahnSeries.order g), fun i hi => ?_⟩
  by_contra h
  exact absurd (OrderDual.le_toDual.mp (HahnSeries.order_le_of_coeff_ne_zero h)) (not_le.mpr hi)

/-- Over a field, `X` is invertible in `K((X⁻¹))`, `X · X⁻¹ = 1`, and its inverse is the series
whose single coefficient `1` sits at `X^{-1}`.
Catalogue: nt-def-reversed-laurent-series-laurent-series-in-powers-of-1-x. -/
theorem inv_X (K : Type*) [Field K] :
    X * (X⁻¹ : ReversedLaurentSeries K) = 1 ∧
      ∀ i : ℤ, coeff (X⁻¹ : ReversedLaurentSeries K) i = if i = -1 then 1 else 0 := by
  have h : (X⁻¹ : ReversedLaurentSeries K) = HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [X, HahnSeries.single_mul_single, mul_one]
    exact HahnSeries.single_zero_one
  refine ⟨?_, fun i => ?_⟩
  · rw [h, X, HahnSeries.single_mul_single, mul_one]
    exact HahnSeries.single_zero_one
  · rw [h, coeff_def, HahnSeries.coeff_single]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (OrderDual.toDual_inj.mp h1) h2
    · exact absurd (congrArg toDual h2) h1
    · rfl

/-- The degenerate case fixed by Shoup: `deg 0 = -∞` (`⊥`) and `lc 0 = 0`.
Catalogue: nt-def-degree-and-leading-coefficient-of-a-reversed-laurent-series. -/
theorem degree_zero_and_leadingCoeff_zero (R : Type*) [Zero R] :
    (0 : ReversedLaurentSeries R).degree = ⊥ ∧
      HahnSeries.leadingCoeff (0 : ReversedLaurentSeries R) = 0 := by
  simp [degree]

/-- For `g = 3X² + X⁻¹` over `ℚ`, `deg g = 2` and `lc g = 3`: the degree is the *largest*
exponent, and the leading coefficient is its coefficient.
Catalogue: nt-def-degree-and-leading-coefficient-of-a-reversed-laurent-series. -/
theorem degree_leadingCoeff_three_X_sq_add_X_inv :
    let g : ReversedLaurentSeries ℚ := 3 * X ^ 2 + X⁻¹
    g.degree = 2 ∧ HahnSeries.leadingCoeff g = 3 := by
  intro g
  have hinv : (X⁻¹ : ReversedLaurentSeries ℚ) = HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [X, HahnSeries.single_mul_single, mul_one]
    exact HahnSeries.single_zero_one
  have hg : g = HahnSeries.single (toDual (2 : ℤ)) 3 + HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    rw [show g = 3 * X ^ 2 + X⁻¹ from rfl, hinv, X, HahnSeries.single_pow, one_pow,
      ← HahnSeries.single_zero_ofNat, HahnSeries.single_mul_single, zero_add, mul_one]
    rfl
  have h : (HahnSeries.single (toDual (2 : ℤ)) (3 : ℚ)).orderTop <
      (HahnSeries.single (toDual (-1 : ℤ)) (1 : ℚ)).orderTop := by
    rw [HahnSeries.orderTop_single (by norm_num), HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (by norm_num))
  rw [hg]
  refine ⟨?_, ?_⟩
  · rw [degree, HahnSeries.orderTop_add_eq_left h, HahnSeries.orderTop_single (by norm_num)]
    rfl
  · rw [HahnSeries.leadingCoeff_add_eq_left h, HahnSeries.leadingCoeff_of_single]

/-- Degrees may be negative: over any nontrivial semiring, the series `X⁻¹` (the single
coefficient `1` at `X^{-1}`) has `deg X⁻¹ = -1`.
Catalogue: nt-def-degree-and-leading-coefficient-of-a-reversed-laurent-series. -/
theorem degree_single_neg_one (R : Type*) [Semiring R] [Nontrivial R]
    (g : ReversedLaurentSeries R) (hg : ∀ i : ℤ, g.coeff i = if i = -1 then 1 else 0) :
    g.degree = ((-1 : ℤ) : WithBot ℤ) := by
  have hs : g = HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    ext j
    rw [HahnSeries.coeff_single, show HahnSeries.coeff g j = g.coeff (ofDual j) from rfl, hg]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg ofDual h1) h2
    · exact absurd (congrArg toDual h2) h1
    · rfl
  rw [hs, degree, HahnSeries.orderTop_single one_ne_zero]
  rfl

/-- The image of the polynomial `X² + 1 ∈ ℚ[X]` in `ℚ((X⁻¹))` has degree `2`, its polynomial
degree.
Catalogue: nt-def-degree-and-leading-coefficient-of-a-reversed-laurent-series. -/
theorem degree_ofPolynomial_X_sq_add_one :
    (ofPolynomial (Polynomial.X ^ 2 + 1 : ℚ[X])).degree = 2 := by
  have hX : ofPolynomial (Polynomial.X ^ 2 + 1 : ℚ[X]) =
      HahnSeries.single (toDual (2 : ℤ)) 1 + HahnSeries.single (toDual (0 : ℤ)) 1 := by
    rw [map_add, map_pow, map_one, ofPolynomial, Polynomial.aeval_X, X,
      HahnSeries.single_pow, one_pow]
    rfl
  have h : (HahnSeries.single (toDual (2 : ℤ)) (1 : ℚ)).orderTop <
      (HahnSeries.single (toDual (0 : ℤ)) (1 : ℚ)).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero, HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (by norm_num))
  rw [hX, degree, HahnSeries.orderTop_add_eq_left h, HahnSeries.orderTop_single one_ne_zero]
  rfl

/-- `⌊3X² + 5 + X⁻¹⌋ = 3X² + 5` over `ℚ`: the negative-power term is discarded, the constant
term and the top term are kept.
Catalogue: nt-def-floor-function-for-reversed-laurent-series. -/
theorem floor_three_X_sq_add_five_add_X_inv :
    floor (3 * X ^ 2 + 5 + X⁻¹ : ReversedLaurentSeries ℚ) =
      Polynomial.monomial 2 3 + Polynomial.monomial 0 5 := by
  have hinv : (X⁻¹ : ReversedLaurentSeries ℚ) = HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [X, HahnSeries.single_mul_single, mul_one]
    exact HahnSeries.single_zero_one
  have hg : (3 * X ^ 2 + 5 + X⁻¹ : ReversedLaurentSeries ℚ) =
      HahnSeries.single (toDual (2 : ℤ)) 3 + HahnSeries.single (toDual (0 : ℤ)) 5 +
        HahnSeries.single (toDual (-1 : ℤ)) 1 := by
    rw [hinv, X, HahnSeries.single_pow, one_pow, ← HahnSeries.single_zero_ofNat,
      HahnSeries.single_mul_single, zero_add, mul_one, ← HahnSeries.single_zero_ofNat]
    rfl
  have h1 : (HahnSeries.single (toDual (2 : ℤ)) (3 : ℚ)).orderTop <
      (HahnSeries.single (toDual (0 : ℤ)) (5 : ℚ)).orderTop := by
    rw [HahnSeries.orderTop_single (by norm_num), HahnSeries.orderTop_single (by norm_num)]
    exact WithTop.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (by norm_num))
  have h2 : (HahnSeries.single (toDual (2 : ℤ)) (3 : ℚ) +
      HahnSeries.single (toDual (0 : ℤ)) 5).orderTop <
      (HahnSeries.single (toDual (-1 : ℤ)) (1 : ℚ)).orderTop := by
    rw [HahnSeries.orderTop_add_eq_left h1, HahnSeries.orderTop_single (by norm_num),
      HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (by norm_num))
  have hd : degree (HahnSeries.single (toDual (2 : ℤ)) 3 + HahnSeries.single (toDual (0 : ℤ)) 5 +
      HahnSeries.single (toDual (-1 : ℤ)) (1 : ℚ) : ReversedLaurentSeries ℚ) = 2 := by
    rw [degree, HahnSeries.orderTop_add_eq_left h2, HahnSeries.orderTop_add_eq_left h1,
      HahnSeries.orderTop_single (by norm_num)]
    rfl
  rw [hg, floor, hd]
  simp +decide [Finset.sum_range_succ, HahnSeries.coeff_single, add_comm]

/-- The floor of the image of a polynomial is the polynomial: `⌊X² + 1⌋ = X² + 1` over `ℚ`.
Catalogue: nt-def-floor-function-for-reversed-laurent-series. -/
theorem floor_ofPolynomial_X_sq_add_one :
    floor (ofPolynomial (Polynomial.X ^ 2 + 1 : ℚ[X])) = Polynomial.X ^ 2 + 1 := by
  have hX : ofPolynomial (Polynomial.X ^ 2 + 1 : ℚ[X]) =
      HahnSeries.single (toDual (2 : ℤ)) 1 + HahnSeries.single (toDual (0 : ℤ)) 1 := by
    rw [map_add, map_pow, map_one, ofPolynomial, Polynomial.aeval_X, X,
      HahnSeries.single_pow, one_pow]
    rfl
  rw [floor, degree_ofPolynomial_X_sq_add_one, hX]
  simp +decide [Finset.sum_range_succ, HahnSeries.coeff_single, Polynomial.X_pow_eq_monomial,
    add_comm]

/-- The degenerate case `deg g < 0`: over any nontrivial semiring, `⌊X⁻¹⌋ = 0` for the series
`X⁻¹` (the single coefficient `1` at `X^{-1}`).
Catalogue: nt-def-floor-function-for-reversed-laurent-series. -/
theorem floor_single_neg_one (R : Type*) [Semiring R] [Nontrivial R]
    (g : ReversedLaurentSeries R) (hg : ∀ i : ℤ, g.coeff i = if i = -1 then 1 else 0) :
    floor g = 0 := by
  have h0 : g.coeff 0 = 0 := by
    rw [hg]
    norm_num
  rw [floor, degree_single_neg_one R g hg,
    show (WithBot.unbotD 0 ((-1 : ℤ) : WithBot ℤ)).toNat + 1 = 1 from rfl, Finset.sum_range_one,
    Nat.cast_zero, h0, map_zero]

end ReversedLaurentSeries

end
