import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.Lemmas.QuantumSl2.AdicQuotient
import Canon.Lemmas.QuantumSl2.ExpSeries
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the `q`-integers

For a unit `q` of a commutative ring the definitions under test are `{i}_{q,n}` (`qFallingProd`),
`[n]_q!` (`qFactorial`) and the Gaussian binomial coefficient (`qBinomial`), given by formulas
without division, and their balanced versions in `v` with `v² = q`.  The tests

* compute them at `q = 2` and `v = 3` in the field with `101` elements, where the values are the
  residues of the integers that the formulas give;
* prove the relations that define them in the source as quotients: `[i]_q (q - 1) = qⁱ - 1`,
  `[n]_q! {1}_qⁿ = {n}_{q,n}` and `[i choose n]_q {n}_{q,n} = {i}_{q,n}`;
* recover the quotients themselves in a field, and in `ℚ⟦X⟧` at `q = exp X`, where `{n}_{q,n}`
  is not a zero divisor;
* recover the factorial and the binomial coefficients at `q = 1`;
* identify the balanced versions with `QuantumGroup.qInt`, `QuantumGroup.qFactorial` and, for
  natural entries, `QuantumGroup.qBinomial`.

# Tests for the quantized enveloping algebra

`QuantumSl2.Uh` is the `h`-adically complete algebra over `ℚ⟦h⟧` on `H`, `E`, `F`, and
`QuantumSl2.TensorPower n` its completed `n`-fold tensor power, both given as a quotient of the
power series on words in the generators by the closure of the ideal of relations.  The tests

* prove the relations in the quotient, with the third one in the form
  `(v - v⁻¹)(EF - FE) = K - K⁻¹`, the commutation of different tensor factors, and
  `K K⁻¹ = 1`;
* construct the two-dimensional representation, with `H`, `E`, `F` acting by the matrices of
  `sl₂` and `K` by `exp (hH/2)`, and show that rescaling the matrix of `F` destroys it;
* deduce that the generators are nonzero and distinct, that `E` and `F` do not commute, that
  `ℚ⟦h⟧` embeds and that `K ≠ 1`;
* identify the carrier as the quotient set and prove that it is `h`-adically separated;
* show that `U_h` has one copy of the generators: an element commuting with `H`, `E` and `F`
  is central, which fails for two commuting copies.
-/

namespace SlTwoBasicSanity

open PowerSeries

/-- The unit `2` of the field with `101` elements; its inverse is `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The unit `3` of the field with `101` elements; its inverse is `34`. -/
def three : (ZMod 101)ˣ := ⟨3, 34, by decide, by decide⟩

section QVersion

open Finset

variable {R : Type*} [CommRing R]

/-! ### Integer powers of a unit -/

/-- `v^(a+b) = v^a v^b` for the value of an integer power of a unit. -/
theorem val_zpow_add (v : Rˣ) (a b : ℤ) :
    ((v ^ (a + b) : Rˣ) : R) = ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) := by
  rw [zpow_add, Units.val_mul]

/-- `v^0 = 1` for the value of an integer power of a unit. -/
theorem val_zpow_zero (v : Rˣ) : ((v ^ (0 : ℤ) : Rˣ) : R) = 1 := by
  rw [zpow_zero, Units.val_one]

/-- A natural power of a unit, read as an integer power. -/
theorem val_pow_eq_val_zpow (v : Rˣ) (k : ℕ) :
    ((v ^ k : Rˣ) : R) = ((v ^ (k : ℤ) : Rˣ) : R) := by
  rw [zpow_natCast]

/-- `v^a v^(-a) = 1`. -/
theorem val_zpow_mul_val_zpow_neg (v : Rˣ) (a : ℤ) :
    ((v ^ a : Rˣ) : R) * ((v ^ (-a) : Rˣ) : R) = 1 := by
  rw [← val_zpow_add, add_neg_cancel, val_zpow_zero]

/-! ### The product `{i}_{q,n}` of `n` consecutive factors `{i}_q = qⁱ - 1` -/

/-- The product of no factors is `1`. -/
theorem qFallingProd_zero (q : Rˣ) (i : ℤ) : qFallingProd q i 0 = 1 := by
  simp [qFallingProd]

/-- With one factor it is `{i}_q = qⁱ - 1`. -/
theorem qFallingProd_one (q : Rˣ) (i : ℤ) : qFallingProd q i 1 = ((q ^ i : Rˣ) : R) - 1 := by
  simp [qFallingProd, qNum]

/-- Each further factor is `{i - k}_q = qⁱ⁻ᵏ - 1`. -/
theorem qFallingProd_succ (q : Rˣ) (i : ℤ) (k : ℕ) :
    qFallingProd q i (k + 1) = qFallingProd q i k * (((q ^ (i - k) : Rˣ) : R) - 1) :=
  prod_range_succ _ _

/-- Splitting off the first factor: `{i + 1}_{q,k+1} = {i + 1}_q {i}_{q,k}`. -/
theorem qFallingProd_succ_succ (q : Rˣ) (i : ℤ) (k : ℕ) :
    qFallingProd q (i + 1) (k + 1) = qNum q (i + 1) * qFallingProd q i k := by
  unfold qFallingProd
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp only [CharP.cast_eq_zero, sub_zero]
  · refine prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

/-- At `q = 2`: `{3}_{q,2} = (2³ - 1) (2² - 1) = 21`. -/
theorem qFallingProd_two_three_two : qFallingProd two 3 2 = 21 := by
  decide

/-- At `q = 2`: `{5}_{q,3} = 31 · 15 · 7 = 3255`, which is `23` modulo `101`. -/
theorem qFallingProd_two_five_three : qFallingProd two 5 3 = 23 := by
  decide

/-- At `q = 2`: `{-1}_{q,2} = (2⁻¹ - 1) (2⁻² - 1) = 3/8`, which is `13` modulo `101`. -/
theorem qFallingProd_two_neg_one_two : qFallingProd two (-1) 2 = 13 ∧ (13 : ZMod 101) * 8 = 3 := by
  decide

/-- At `q = 3`: `{2}_{q,2} = (3² - 1) (3 - 1) = 16`. -/
theorem qFallingProd_three_two_two : qFallingProd three 2 2 = 16 := by
  decide

/-- For natural numbers `i < n` the product `{i}_{q,n}` contains the factor `{0}_q = 0`. -/
theorem qFallingProd_eq_zero_of_lt (q : Rˣ) {i n : ℕ} (h : i < n) : qFallingProd q i n = 0 := by
  rw [qFallingProd]
  refine Finset.prod_eq_zero (Finset.mem_range.2 h) ?_
  simp [qNum]

/-! ### The `q`-integer `[i]_q` and the factorial `[n]_q!` -/

/-- For a natural number `m`, `{1}_q [m]_q = {m}_q`: a geometric sum. -/
theorem qNum_one_mul_qInt_ofNat (q : Rˣ) (m : ℕ) :
    qNum q 1 * qInt q m = qNum q m := by
  unfold qNum qInt
  have h0 : (-(m : ℤ)).toNat = 0 := by omega
  rw [h0, Int.toNat_natCast, range_zero, sum_empty, sub_zero, zpow_one, zpow_natCast,
    Units.val_pow_eq_pow_val]
  simp only [Units.val_pow_eq_pow_val]
  exact mul_geom_sum _ _

/-- `{1}_q (q⁻¹ + ⋯ + q⁻ᵐ) = 1 - q⁻ᵐ`, the sum in `[-m]_q`. -/
theorem qNum_one_mul_sum_neg (q : Rˣ) (m : ℕ) :
    qNum q 1 * ∑ k ∈ range m, ((q ^ (-(k + 1 : ℤ)) : Rˣ) : R) =
      1 - ((q ^ (-(m : ℤ)) : Rˣ) : R) := by
  induction m with
  | zero =>
    simp only [range_zero, neg_add_rev, Int.reduceNeg, sum_empty, mul_zero, CharP.cast_eq_zero,
      neg_zero, zpow_ofNat, pow_zero, Units.val_one, sub_self]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : ((q ^ (1 : ℤ) : Rˣ) : R) * ((q ^ (-((m : ℕ) + 1 : ℤ)) : Rˣ) : R) =
        ((q ^ (-(m : ℤ)) : Rˣ) : R) := by
      rw [← val_zpow_add]; congr 2; ring
    unfold qNum
    push_cast
    linear_combination h1

/-- `{1}_q [i]_q = {i}_q` for every unit `q` of a commutative ring and every integer `i`,
negative `i` included: the quotient `[i]_q = {i}_q / {1}_q` with the division cleared. -/
theorem qNum_one_mul_qInt (q : Rˣ) (i : ℤ) : qNum q 1 * qInt q i = qNum q i := by
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
  · exact qNum_one_mul_qInt_ofNat q m
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa only [CharP.cast_eq_zero, neg_zero] using qNum_one_mul_qInt_ofNat q 0
    have h0 : (-(m : ℤ)).toNat = 0 := by omega
    have h1 : (-(-(m : ℤ))).toNat = m := by simp only [neg_neg, Int.toNat_natCast]
    unfold qInt
    rw [h0, h1, range_zero, sum_empty, zero_sub, mul_neg, qNum_one_mul_sum_neg]
    unfold qNum
    ring

/-- The `q`-integer satisfies `[i]_q (q - 1) = qⁱ - 1`, for negative `i` too. -/
theorem qInt_mul_sub_one (q : Rˣ) (i : ℤ) : qInt q i * ((q : R) - 1) = ((q ^ i : Rˣ) : R) - 1 := by
  have h := qNum_one_mul_qInt q i
  unfold qNum at h
  rw [zpow_one] at h
  rw [mul_comm, h]

/-- At `q = 2`: `[3]_q = 1 + 2 + 4 = 7` and `[-2]_q = -(2⁻¹ + 2⁻²) = -3/4`, which is `75` modulo
`101`. -/
theorem qInt_two : qInt two 3 = 7 ∧ qInt two (-2) = 75 ∧ (75 : ZMod 101) * 4 = -3 := by
  decide

/-- In a field, for `q ≠ 1`, the `q`-integer is the quotient `{i}_q / {1}_q`. -/
theorem qInt_eq_div {K : Type*} [Field K] (q : Kˣ) (hq : (q : K) ≠ 1) (i : ℤ) :
    qInt q i = (((q ^ i : Kˣ) : K) - 1) / ((q : K) - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq), qInt_mul_sub_one]

/-- For every integer `i` the product `{i}_{q,n}` is `{1}_qⁿ [i]_q [i - 1]_q ⋯ [i - n + 1]_q`. -/
theorem qFallingProd_eq_pow_mul_prod_qInt (q : Rˣ) (i : ℤ) (n : ℕ) :
    qFallingProd q i n = ((q : R) - 1) ^ n * ∏ k ∈ range n, qInt q (i - k) := by
  have h : ((q : R) - 1) ^ n = ∏ _k ∈ range n, ((q : R) - 1) := by rw [prod_const, card_range]
  rw [qFallingProd, h, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [← qNum_one_mul_qInt q (i - k), qNum, zpow_one]

/-- At `q = 3` with negative entries: `{-1}_{q,2} = {1}_q² [-1]_q [-2]_q`, where `{1}_q = 2`,
`[-1]_q = -3⁻¹` and `[-2]_q = -(3⁻¹ + 3⁻²)`; both sides are `38` modulo `101`. -/
theorem qFallingProd_three_neg_one_two :
    qFallingProd three (-1) 2 = 2 ^ 2 * (qInt three (-1) * qInt three (-2)) ∧
      qFallingProd three (-1) 2 = 38 := by
  decide

/-- The empty factorial is `1`. -/
theorem qFactorial_zero (q : Rˣ) : qFactorial q 0 = 1 := by
  simp [qFactorial]

/-- The factorial `[n + 1]_q!` is `[n]_q! [n + 1]_q`. -/
theorem qFactorial_succ (q : Rˣ) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * qInt q (n + 1) := by
  rw [qFactorial, Finset.prod_range_succ, ← qFactorial]

/-- At `q = 2`: `[3]_q! = 1 · 3 · 7 = 21` and `[4]_q! = 21 · 15 = 315`, which is `12` modulo
`101`. -/
theorem qFactorial_two : qFactorial two 3 = 21 ∧ qFactorial two 4 = 12 := by
  decide

/-- At `q = 3`: `[3]_q = 1 + 3 + 9 = 13` and `[3]_q! = 1 · 4 · 13 = 52`, while
`{3}_{q,3} = 26 · 8 · 2 = 52 · 2³`. -/
theorem qFactorial_three :
    qInt three 3 = 13 ∧ qFactorial three 3 = 52 ∧ qFallingProd three 3 3 = 52 * 2 ^ 3 := by
  decide

/-- In terms of `{1}_q`: `[n]_q! {1}_qⁿ = {n}_{q,n}`. -/
theorem qFactorial_mul_qNum_one_pow (q : Rˣ) (n : ℕ) :
    qFactorial q n * qNum q 1 ^ n = qFallingProd q n n := by
  induction n with
  | zero =>
    simp only [qFactorial, range_zero, prod_empty, pow_zero, mul_one, qFallingProd,
      CharP.cast_eq_zero, zero_sub]
  | succ n ih =>
    have h := qFallingProd_succ_succ q n n
    have h2 := qNum_one_mul_qInt q ((n : ℤ) + 1)
    push_cast
    rw [h, ← ih, qFactorial, prod_range_succ, ← qFactorial, pow_succ, ← h2]
    ring

/-- The factorial is `{n}_{q,n}` divided by `{1}_qⁿ`: `[n]_q! (q - 1)ⁿ = {n}_{q,n}`. -/
theorem qFactorial_mul_sub_one_pow (q : Rˣ) (n : ℕ) :
    qFactorial q n * ((q : R) - 1) ^ n = qFallingProd q n n := by
  have h := qFactorial_mul_qNum_one_pow q n
  rwa [qNum, zpow_one] at h

/-- At `q = 1` the `q`-integer `[i]_q` is `i`. -/
theorem qInt_one (i : ℤ) : qInt (1 : ℚˣ) i = i := by
  have h : ((i.toNat : ℤ) - ((-i).toNat : ℤ)) = i := by omega
  simp only [qInt, one_pow, one_zpow, Units.val_one, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast h

/-- At `q = 1` the `q`-factorial is the factorial. -/
theorem qFactorial_one (n : ℕ) : qFactorial (1 : ℚˣ) n = n.factorial := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    rw [qFactorial_succ, ih, qInt_one, Nat.factorial_succ]
    push_cast
    ring

/-- The unit `exp (s X) = ∑ₖ sᵏ Xᵏ / k!` of `ℚ⟦X⟧`. -/
noncomputable def expUnit (s : ℚ) : ℚ⟦X⟧ˣ :=
  Units.mkOfMulEqOne (mk fun k => s ^ k / k.factorial) _
    (PowerSeries.mul_inv_cancel _ (by
      simp only [← coeff_zero_eq_constantCoeff_apply, coeff_mk, pow_zero, Nat.factorial_zero,
        Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self]))

/-- The unit `expUnit 1` is the exponential series. -/
theorem val_expUnit_one : ((expUnit 1 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.exp ℚ := by
  ext k
  simp [expUnit, PowerSeries.coeff_exp]

/-- The constant coefficient of `exp (s X)` is `1`. -/
theorem map_expUnit (s : ℚ) :
    Units.map (constantCoeff : ℚ⟦X⟧ →+* ℚ).toMonoidHom (expUnit s) = 1 := by
  ext
  simp only [RingHom.toMonoidHom_eq_coe, expUnit, Units.coe_map, Units.val_mkOfMulEqOne,
    MonoidHom.coe_coe, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, pow_zero, Nat.factorial_zero,
    Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, Units.val_one]

/-- A ring map applied to an integer power of a unit. -/
theorem map_val_zpow {S : Type*} [CommRing S] (f : ℚ⟦X⟧ →+* S) (q : ℚ⟦X⟧ˣ) (z : ℤ) :
    f ((q ^ z : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = ((Units.map f.toMonoidHom q ^ z : Sˣ) : S) := by
  rw [← map_zpow, Units.coe_map]
  rfl

/-- `qInt` commutes with ring maps. -/
theorem map_qInt {S : Type*} [CommRing S] (f : ℚ⟦X⟧ →+* S) (q : ℚ⟦X⟧ˣ) (i : ℤ) :
    f (qInt q i) = qInt (Units.map f.toMonoidHom q) i := by
  simp only [qInt, Units.val_pow_eq_pow_val, neg_add_rev, Int.reduceNeg, map_sub, map_sum, map_pow,
    map_val_zpow, RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe]

/-- At `q = exp X` in `ℚ⟦X⟧` the factorial `[n]_q!` is invertible: its constant coefficient is
that of the factorial at `q = 1`. -/
theorem isUnit_qFactorial (n : ℕ) : IsUnit (qFactorial (expUnit 1) n) := by
  rw [isUnit_iff_constantCoeff, qFactorial, map_prod]
  simp only [map_qInt, map_expUnit, qInt_one]
  exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun k _ => by positivity)

/-- At `q = exp X` in `ℚ⟦X⟧` the factorial `[n]_q!` is invertible. -/
theorem isUnit_qFactorial_exp (n : ℕ) (q : ℚ⟦X⟧ˣ) (hq : (q : ℚ⟦X⟧) = PowerSeries.exp ℚ) :
    IsUnit (qFactorial q n) := by
  obtain rfl : q = expUnit 1 := Units.ext (hq.trans val_expUnit_one.symm)
  exact isUnit_qFactorial n

/-! ### The Gaussian binomial coefficient -/

/-- For natural upper entries, `[m choose n]_q {n}_{q,n} = {m}_{q,n}`: the `q`-Pascal rule. -/
theorem qBinomialNat_mul_qFallingProd (q : Rˣ) (m n : ℕ) :
    qBinomialNat q m n * qFallingProd q n n = qFallingProd q m n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [qBinomialNat, qFallingProd, range_zero, CharP.cast_eq_zero, zero_sub, prod_empty,
        mul_one]
    | succ k =>
      have h : qFallingProd q 0 (k + 1) = 0 := by
        rw [qFallingProd, prod_range_succ']
        simp only [qNum, Nat.cast_add, Nat.cast_one, zero_sub, neg_add_rev, Int.reduceNeg,
          CharP.cast_eq_zero, sub_self, zpow_ofNat, pow_zero, Units.val_one, mul_zero]
      simp only [qBinomialNat, Nat.cast_add, Nat.cast_one, zero_mul, CharP.cast_eq_zero, h]
  | succ m ih =>
    cases n with
    | zero =>
      simp only [qBinomialNat, qFallingProd, range_zero, CharP.cast_eq_zero, zero_sub, prod_empty,
        mul_one, Nat.cast_add, Nat.cast_one]
    | succ k =>
      have hk := qFallingProd_succ_succ q k k
      have hm := qFallingProd_succ_succ q m k
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 := qFallingProd_succ q m k
      push_cast at hk hm h2 h3 ⊢
      rw [hk, h3] at h2
      rw [hk, hm, qBinomialNat]
      have hq : ((q ^ (k + 1) : Rˣ) : R) * ((q ^ ((m : ℤ) - k) : Rˣ) : R) =
          ((q ^ ((m : ℤ) + 1) : Rˣ) : R) := by
        rw [val_pow_eq_val_zpow, ← val_zpow_add]; congr 2; push_cast; ring
      unfold qNum at h2 ⊢
      have hk1 : ((q ^ ((k : ℤ) + 1) : Rˣ) : R) = ((q ^ (k + 1) : Rˣ) : R) := by
        rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
      rw [hk1] at h2 ⊢
      linear_combination (((q ^ (k + 1) : Rˣ) : R) - 1) * h1 +
        ((q ^ (k + 1) : Rˣ) : R) * h2 + qFallingProd q m k * hq

/-- `{-(m+1)}_{q,n} = (-1)^n q^{-(n(m+1) + C(n,2))} {m+n}_{q,n}`. -/
theorem qFallingProd_negSucc (q : Rˣ) (m n : ℕ) :
    qFallingProd q (Int.negSucc m) n = (-1) ^ n *
      ((q ^ (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) : Rˣ) : R) * qFallingProd q (m + n : ℕ) n := by
  induction n with
  | zero =>
    simp only [qFallingProd, range_zero, prod_empty, pow_zero, zero_mul, Nat.choose_zero_succ,
      add_zero, CharP.cast_eq_zero, neg_zero, zpow_ofNat, Units.val_one, mul_one]
  | succ n ih =>
    rw [qFallingProd_succ, ih]
    have hs := qFallingProd_succ_succ q ((m + n : ℕ) : ℤ) n
    have hc : ((m + (n + 1) : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hc, hs]
    have hN : (-(((n + 1) * (m + 1) + (n + 1).choose 2 : ℕ) : ℤ)) =
        (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) + (Int.negSucc m - n) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Int.negSucc_eq]; push_cast; ring
    have ha : Int.negSucc m - n = -(((m + n : ℕ) : ℤ) + 1) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hN, val_zpow_add, ha]
    have hinv := val_zpow_mul_val_zpow_neg q (((m + n : ℕ) : ℤ) + 1)
    unfold qNum
    linear_combination (-1) ^ n * ((q ^ (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
      qFallingProd q (m + n : ℕ) n * hinv

/-- The Gaussian binomial coefficient times `{n}_{q,n}` is `{i}_{q,n}`, for every integer `i`. -/
theorem qBinomial_mul_qFallingProd (q : Rˣ) (i : ℤ) (n : ℕ) :
    qBinomial q i n * qFallingProd q n n = qFallingProd q i n := by
  cases i with
  | ofNat m => exact qBinomialNat_mul_qFallingProd q m n
  | negSucc m =>
    rw [qBinomial, qFallingProd_negSucc, mul_assoc, qBinomialNat_mul_qFallingProd]

/-- In a field in which `{n}_{q,n}` does not vanish, the Gaussian binomial coefficient is the
quotient `{i}_{q,n} / {n}_{q,n}`. -/
theorem qBinomial_eq_div {K : Type*} [Field K] (q : Kˣ) (i : ℤ) (n : ℕ)
    (h : qFallingProd q n n ≠ 0) : qBinomial q i n = qFallingProd q i n / qFallingProd q n n := by
  rw [eq_div_iff h, qBinomial_mul_qFallingProd]

/-- At `q = exp X` in `ℚ⟦X⟧`, `{1}_q = q - 1` is not a zero divisor. -/
theorem qNum_one_mem_nonZeroDivisors : qNum (expUnit 1) 1 ∈ nonZeroDivisors ℚ⟦X⟧ := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have h1 := congrArg (coeff 1) h
  simp only [qNum, expUnit, one_pow, one_div, zpow_ofNat, pow_one, Units.val_mkOfMulEqOne, map_sub,
    coeff_mk, Nat.factorial_one, Nat.cast_one, inv_one, coeff_one, one_ne_zero, ↓reduceIte,
    sub_zero, map_zero] at h1

/-- At `q = exp X` in `ℚ⟦X⟧`, `{n}_{q,n}` is not a zero divisor. -/
theorem qFallingProd_self_mem_nonZeroDivisors (n : ℕ) :
    qFallingProd (expUnit 1) n n ∈ nonZeroDivisors ℚ⟦X⟧ := by
  rw [← qFactorial_mul_qNum_one_pow]
  exact Submonoid.mul_mem _ ((isUnit_qFactorial n).mem_nonZeroDivisors)
    (Submonoid.pow_mem _ qNum_one_mem_nonZeroDivisors n)

/-- At `q = exp X` in `ℚ⟦X⟧` the Gaussian binomial coefficient is the only solution `x` of
`x {n}_{q,n} = {i}_{q,n}`: it is the quotient formed in that integral domain. -/
theorem eq_qBinomial_exp (q : ℚ⟦X⟧ˣ) (hq : (q : ℚ⟦X⟧) = PowerSeries.exp ℚ) (i : ℤ) (n : ℕ)
    (x : ℚ⟦X⟧) (hx : x * qFallingProd q n n = qFallingProd q i n) : x = qBinomial q i n := by
  obtain rfl : q = expUnit 1 := Units.ext (hq.trans val_expUnit_one.symm)
  have h := mem_nonZeroDivisors_iff_ne_zero.1 (qFallingProd_self_mem_nonZeroDivisors n)
  exact mul_right_cancel₀ h (hx.trans (qBinomial_mul_qFallingProd _ i n).symm)

/-- At `q = 2`: `[4 choose 2]_q = 35`, and `[6 choose 3]_q = 1395`, which is `82` modulo `101`. -/
theorem qBinomial_two : qBinomial two 4 2 = 35 ∧ qBinomial two 6 3 = 82 := by
  decide

/-- At `q = 2` with a negative upper entry: `[-3 choose 2]_q = {-3}_q {-4}_q / ({2}_q {1}_q) =
35/128`, which is `20` modulo `101`; and `[-1 choose 1]_q = -1/2`. -/
theorem qBinomial_two_neg :
    qBinomial two (-3) 2 = 20 ∧ (20 : ZMod 101) * 128 = 35 ∧
      qBinomial two (-1) 1 * 2 = -1 := by
  decide

/-- At `q = 3`: `[3 choose 1]_q = [3]_q = 13` and `[4 choose 2]_q = 130`, which is `29` modulo
`101`. -/
theorem qBinomial_three : qBinomial three 3 1 = 13 ∧ qBinomial three 4 2 = 29 := by
  decide

/-- Choosing nothing gives `1`. -/
theorem qBinomial_zero_right (q : Rˣ) (i : ℤ) : qBinomial q i 0 = 1 := by
  cases i <;> simp [qBinomial, qBinomialNat]

/-- For natural numbers `m < n` the Gaussian binomial coefficient `[m choose n]_q` vanishes. -/
theorem qBinomial_eq_zero_of_lt (q : Rˣ) {m n : ℕ} (h : m < n) : qBinomial q (m : ℤ) n = 0 := by
  change qBinomialNat q m n = 0
  induction m generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h)
    rfl
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (by omega : 0 < n))
    rw [qBinomialNat, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- At `q = 1` the Gaussian binomial coefficients are the binomial coefficients. -/
theorem qBinomial_one (m n : ℕ) : qBinomial (1 : ℚˣ) (m : ℤ) n = m.choose n := by
  change qBinomialNat (1 : ℚˣ) m n = m.choose n
  induction m generalizing n with
  | zero => cases n <;> simp [qBinomialNat]
  | succ m ih =>
    cases n with
    | zero => simp [qBinomialNat]
    | succ n =>
      rw [qBinomialNat, ih, ih, Nat.choose_succ_succ]
      simp

end QVersion

section Balanced

open Finset

variable {R : Type*} [CommRing R]

/-! ### The balanced versions in `v` -/

/-- `∑_{k<n+1} v^{n-2k} = v^n + v^{-1} ∑_{k<n} v^{n-1-2k}`, the recursion of the sum in
`balancedInt`. -/
theorem balancedSum_succ (v : Rˣ) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((v ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * k) : Rˣ) : R) =
      ((v ^ (n : ℤ) : Rˣ) : R) +
        ((v ^ (-1 : ℤ) : Rˣ) : R) * ∑ k ∈ range n, ((v ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) := by
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · congr 2; push_cast; ring
  · refine sum_congr rfl fun k _ => ?_
    rw [← val_zpow_add]; congr 2; push_cast; ring

/-- `{1} ∑_{k<n} v^{n-1-2k} = {n}`. -/
theorem balancedNum_one_mul_sum (v : Rˣ) (n : ℕ) :
    balancedNum v 1 * ∑ k ∈ range n, ((v ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) = balancedNum v n := by
  induction n with
  | zero =>
    simp only [balancedNum, zpow_ofNat, pow_one, Int.reduceNeg, zpow_neg, range_zero,
      CharP.cast_eq_zero, zero_sub, sum_empty, mul_zero, pow_zero, Units.val_one, neg_zero,
      sub_self]
  | succ n ih =>
    rw [balancedSum_succ, mul_add, mul_left_comm, ih]
    unfold balancedNum
    have e1 : ((v ^ (1 : ℤ) : Rˣ) : R) * ((v ^ (n : ℤ) : Rˣ) : R) =
        ((v ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) := by rw [← val_zpow_add]; congr 2; push_cast; ring
    have e3 : ((v ^ (-1 : ℤ) : Rˣ) : R) * ((v ^ (-(n : ℤ)) : Rˣ) : R) =
        ((v ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [← val_zpow_add]; congr 2; push_cast; ring
    linear_combination e1 - e3

/-- `{1} [i] = {i}` for every unit `v` of a commutative ring and every integer `i`, negative `i`
included: the quotient `[i] = {i} / {1}` with the division cleared. -/
theorem balancedNum_one_mul_balancedInt (v : Rˣ) (i : ℤ) :
    balancedNum v 1 * balancedInt v i = balancedNum v i := by
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [balancedNum, zpow_ofNat, pow_one, Int.reduceNeg, zpow_neg, balancedInt,
        CharP.cast_eq_zero, Int.sign_zero, Int.cast_zero, Int.natAbs_zero, range_zero, zero_sub,
        sum_empty, mul_zero, pow_zero, Units.val_one, neg_zero, sub_self]
    rw [balancedInt, Int.natAbs_natCast, Int.sign_natCast_of_ne_zero (by omega), Int.cast_one,
      one_mul, balancedNum_one_mul_sum]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [balancedNum, zpow_ofNat, pow_one, Int.reduceNeg, zpow_neg, balancedInt,
        CharP.cast_eq_zero, neg_zero, Int.sign_zero, Int.cast_zero, Int.natAbs_zero, range_zero,
        zero_sub, sum_empty, mul_zero, pow_zero, Units.val_one, sub_self]
    rw [balancedInt, Int.natAbs_neg, Int.natAbs_natCast, Int.sign_neg,
      Int.sign_natCast_of_ne_zero (by omega), Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg,
      balancedNum_one_mul_sum]
    unfold balancedNum
    rw [neg_neg]
    ring

/-- The balanced integer satisfies `[i] (v - v⁻¹) = vⁱ - v⁻ⁱ`. -/
theorem balancedInt_mul (v : Rˣ) (i : ℤ) :
    (((v : Rˣ) : R) - ((v⁻¹ : Rˣ) : R)) * balancedInt v i =
      ((v ^ i : Rˣ) : R) - ((v ^ (-i) : Rˣ) : R) := by
  have h := balancedNum_one_mul_balancedInt v i
  rwa [balancedNum, balancedNum, zpow_one, zpow_neg, zpow_one] at h

/-- At `v = 3`: `[3] = v² + 1 + v⁻²`, which is `55` modulo `101`, and `[-2] = -(v + v⁻¹)`. -/
theorem balancedInt_three :
    balancedInt three 3 = 55 ∧ (9 + 1 + 34 * 34 : ZMod 101) = 55 ∧
      balancedInt three (-2) = -(3 + 34) := by
  decide

/-- At `v = 3`: `[3]! = (v + v⁻¹) (v² + 1 + v⁻²)`, which is `15` modulo `101`, and
`[1]! = [0]! = 1`. -/
theorem balancedFactorial_three :
    balancedFactorial three 3 = 15 ∧ ((3 + 34) * (9 + 1 + 34 * 34) : ZMod 101) = 15 ∧
      balancedFactorial three 1 = 1 ∧ balancedFactorial three 0 = 1 := by
  decide

/-- With one factor the balanced product is `vⁱ - v⁻ⁱ`. -/
theorem balancedFallingProd_one (v : Rˣ) (i : ℤ) :
    balancedFallingProd v i 1 = ((v ^ i : Rˣ) : R) - ((v ^ (-i) : Rˣ) : R) := by
  simp [balancedFallingProd, balancedNum]

/-- At `v = 3`: `{3}_2 = (v³ - v⁻³) (v² - v⁻²)`, which is `73` modulo `101`. -/
theorem balancedFallingProd_three :
    balancedFallingProd three 3 2 = 73 ∧
      ((27 - 34 * 34 * 34) * (9 - 34 * 34) : ZMod 101) = 73 := by
  decide

/-- `{j} = v^{-j} {j}_{v²}`. -/
theorem balancedNum_eq (v : Rˣ) (j : ℤ) :
    balancedNum v j = ((v ^ (-j) : Rˣ) : R) * qNum (v ^ 2) j := by
  unfold balancedNum qNum
  rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_mul, ← val_zpow_add]
  congr 3
  push_cast
  ring

/-- The balanced product is a power of `v` times the product in `q = v²`. -/
theorem balancedFallingProd_eq (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedFallingProd v i n =
      ((v ^ (-∑ k ∈ Finset.range n, (i - k)) : Rˣ) : R) * qFallingProd (v ^ 2) i n := by
  induction n with
  | zero =>
    simp only [balancedFallingProd, range_zero, prod_empty, sum_sub_distrib, sum_const, card_empty,
      zero_nsmul, sum_empty, sub_self, neg_zero, zpow_ofNat, pow_zero, Units.val_one, qFallingProd,
      mul_one]
  | succ n ih =>
    rw [balancedFallingProd, prod_range_succ, ← balancedFallingProd, ih, qFallingProd_succ,
      balancedNum_eq, qNum, sum_range_succ, neg_add, val_zpow_add]
    ring

/-- The balanced binomial coefficient times `{n}_n` is `{i}_n`. -/
theorem balancedBinomial_mul_balancedFallingProd (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedBinomial v i n * balancedFallingProd v n n = balancedFallingProd v i n := by
  rw [balancedBinomial, balancedFallingProd_eq, balancedFallingProd_eq,
    ← qBinomial_mul_qFallingProd (v ^ 2) i n]
  have he : -((n : ℤ) * (i - n)) + -∑ k ∈ range n, ((n : ℤ) - k) = -∑ k ∈ range n, (i - k) := by
    have : ∑ k ∈ range n, (i - k) - ∑ k ∈ range n, ((n : ℤ) - k) = n * (i - n) := by
      rw [← sum_sub_distrib]
      simp only [sub_sub_sub_cancel_right, sum_const, card_range, nsmul_eq_mul]
    linarith
  rw [← he, val_zpow_add]
  ring

/-- At `v = 3`: `[4 choose 2] = v⁴ + v² + 2 + v⁻² + v⁻⁴`, which is `41` modulo `101`. -/
theorem balancedBinomial_three :
    balancedBinomial three 4 2 = 41 ∧
      (81 + 9 + 2 + 34 * 34 + 34 * 34 * 34 * 34 : ZMod 101) = 41 := by
  decide

/-- The balanced product with no factors is `1`, so `{0}! = 1`. -/
theorem balancedFallingProd_zero (v : Rˣ) (i : ℤ) : balancedFallingProd v i 0 = 1 := by
  simp [balancedFallingProd]

/-- Splitting off the first and the last factor:
`{i}_{n+1} = {i} {i-1}_n = {i}_n {i-n}`. -/
theorem balancedFallingProd_succ (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedFallingProd v i (n + 1) =
        balancedFallingProd v i 1 * balancedFallingProd v (i - 1) n ∧
      balancedFallingProd v i (n + 1) =
        balancedFallingProd v i n * balancedFallingProd v (i - n) 1 := by
  constructor
  · simp only [balancedFallingProd]
    rw [prod_range_succ', prod_range_one, mul_comm]
    congr 1
    refine prod_congr rfl fun k _ => congrArg _ ?_
    push_cast
    ring
  · simp [balancedFallingProd, prod_range_succ]

/-- In terms of `{1}`: `{1}ⁿ [n]! = {n}_n`. -/
theorem balancedNum_one_pow_mul_balancedFactorial (v : Rˣ) (n : ℕ) :
    balancedNum v 1 ^ n * balancedFactorial v n = balancedFallingProd v n n := by
  induction n with
  | zero => simp [balancedFactorial, balancedFallingProd]
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [(balancedFallingProd_succ v _ n).1, h, ← ih, balancedFallingProd_one, ← balancedNum,
      ← balancedNum_one_mul_balancedInt v ((n + 1 : ℕ) : ℤ), balancedFactorial, prod_range_succ,
      ← balancedFactorial, pow_succ]
    push_cast
    ring

/-- In a field with `v² ≠ 1`, for `j ≤ m` and non-vanishing factorials, the balanced binomial
coefficient is the quotient `[m]! / ([j]! [m - j]!)`. -/
theorem balancedBinomial_eq_div_balancedFactorial {K : Type*} [Field K] (v : Kˣ) {j m : ℕ}
    (hjm : j ≤ m) (h1 : balancedNum v 1 ≠ 0) (hj : balancedFactorial v j ≠ 0)
    (hmj : balancedFactorial v (m - j) ≠ 0) :
    balancedBinomial v m j =
      balancedFactorial v m / (balancedFactorial v j * balancedFactorial v (m - j)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjm
  rw [Nat.add_sub_cancel_left] at hmj ⊢
  rw [eq_div_iff (mul_ne_zero hj hmj)]
  refine mul_left_cancel₀ (pow_ne_zero (j + l) h1) ?_
  have hs : balancedFallingProd v ((j + l : ℕ) : ℤ) (j + l) =
      balancedFallingProd v ((j + l : ℕ) : ℤ) j * balancedFallingProd v l l := by
    simp only [balancedFallingProd, prod_range_add]
    congr 1
    refine prod_congr rfl fun k _ => congrArg _ ?_
    push_cast
    ring
  rw [balancedNum_one_pow_mul_balancedFactorial, hs,
    ← balancedBinomial_mul_balancedFallingProd v ((j + l : ℕ) : ℤ) j,
    ← balancedNum_one_pow_mul_balancedFactorial v j,
    ← balancedNum_one_pow_mul_balancedFactorial v l, pow_add]
  ring

/-- The balanced integer is the quantum integer `QuantumGroup.qInt`. -/
theorem balancedInt_eq_qInt (v : Rˣ) (i : ℤ) : balancedInt v i = QuantumGroup.qInt v i := rfl

/-- The balanced factorial is the quantum factorial `QuantumGroup.qFactorial`. -/
theorem balancedFactorial_eq_qFactorial (v : Rˣ) (n : ℕ) :
    balancedFactorial v n = QuantumGroup.qFactorial v n := rfl

/-- How `[n]!` sits among the other balanced quantities at a unit `v`, with divisions cleared:
`{i} = {1} [i]`, `{n}_n = {1} {2} ⋯ {n}`, which is `{1}ⁿ [n]!`, and
`{i}_n = [i choose n] {1}ⁿ [n]!`.  So the quotient forms of all six agree with this factorial,
which is also `QuantumGroup.qFactorial`. -/
theorem balancedFactorial_system (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedNum v i = balancedNum v 1 * balancedInt v i ∧
      balancedFallingProd v n n = ∏ k ∈ Icc 1 n, balancedNum v k ∧
      balancedFallingProd v n n = balancedNum v 1 ^ n * balancedFactorial v n ∧
      balancedFallingProd v i n =
        balancedBinomial v i n * (balancedNum v 1 ^ n * balancedFactorial v n) ∧
      balancedFactorial v n = QuantumGroup.qFactorial v n := by
  refine ⟨(balancedNum_one_mul_balancedInt v i).symm, ?_,
    (balancedNum_one_pow_mul_balancedFactorial v n).symm, ?_, rfl⟩
  · induction n with
    | zero => simp [balancedFallingProd]
    | succ n ih =>
      rw [(balancedFallingProd_succ v _ n).1, balancedFallingProd_one, ← balancedNum,
        prod_Icc_succ_top (by omega), ← ih, mul_comm]
      push_cast
      ring_nf
  · rw [balancedNum_one_pow_mul_balancedFactorial, balancedBinomial_mul_balancedFallingProd]

/-- The second `q`-Pascal rule:
`[m + 1 choose n + 1]_q = q^(m - n) [m choose n]_q + [m choose n + 1]_q`. -/
theorem qBinomialNat_succ_succ' (q : Rˣ) (m n : ℕ) :
    qBinomialNat q (m + 1) (n + 1) =
      ((q ^ ((m : ℤ) - n) : Rˣ) : R) * qBinomialNat q m n + qBinomialNat q m (n + 1) := by
  induction m generalizing n with
  | zero => cases n <;> simp [qBinomialNat]
  | succ m ih =>
    cases n with
    | zero =>
      have h := ih 0
      have e : ((q ^ ((m + 1 : ℕ) : ℤ) : Rˣ) : R) = (q : R) * ((q ^ (m : ℤ) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_one_add]
        congr 2
        push_cast
        ring
      simp only [qBinomialNat, Nat.cast_zero, sub_zero, zero_add, pow_one, mul_one] at h ⊢
      rw [e]
      linear_combination (q : R) * h
    | succ n =>
      have h₁ := ih n
      have h₂ := ih (n + 1)
      have e₁ : ((m + 1 : ℕ) : ℤ) - (n + 1 : ℕ) = m - n := by push_cast; ring
      have e₂ : ((q ^ (n + 2) : Rˣ) : R) * ((q ^ ((m : ℤ) - (n + 1 : ℕ)) : Rˣ) : R) =
          ((q ^ ((m : ℤ) - n) : Rˣ) : R) * ((q ^ (n + 1) : Rˣ) : R) := by
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
          ← zpow_add]
        congr 2
        push_cast
        ring
      have d₁ : qBinomialNat q (m + 1) (n + 1) =
          qBinomialNat q m n + ((q ^ (n + 1) : Rˣ) : R) * qBinomialNat q m (n + 1) := rfl
      have d₂ : qBinomialNat q (m + 1) (n + 2) =
          qBinomialNat q m (n + 1) + ((q ^ (n + 2) : Rˣ) : R) * qBinomialNat q m (n + 2) := rfl
      show qBinomialNat q (m + 1) (n + 1) +
          ((q ^ (n + 2) : Rˣ) : R) * qBinomialNat q (m + 1) (n + 2) = _
      rw [e₁]
      linear_combination h₁ + ((q ^ (n + 2) : Rˣ) : R) * h₂ +
        qBinomialNat q m (n + 1) * e₂ - ((q ^ ((m : ℤ) - n) : Rˣ) : R) * d₁ - d₂

/-- For natural entries the balanced binomial coefficient is `QuantumGroup.qBinomial`. -/
theorem balancedBinomial_eq_qBinomial (v : Rˣ) (m n : ℕ) :
    balancedBinomial v m n = QuantumGroup.qBinomial v m n := by
  induction m generalizing n with
  | zero => cases n <;> simp [balancedBinomial, qBinomial, qBinomialNat, QuantumGroup.qBinomial]
  | succ m ih =>
    cases n with
    | zero => simp [balancedBinomial, qBinomial, qBinomialNat, QuantumGroup.qBinomial]
    | succ n =>
      rw [QuantumGroup.qBinomial, ← ih, ← ih]
      simp only [balancedBinomial, qBinomial]
      rw [qBinomialNat_succ_succ', ← zpow_natCast v 2, ← zpow_mul, mul_add, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
        ← zpow_add, ← zpow_add, add_comm]
      congr 4 <;> push_cast <;> ring

/-- In `ℤ[v, v⁻¹]` the balanced product lies in `ℤ[q, q⁻¹]` or in `v ℤ[q, q⁻¹]`, for `q = v²`:
it is an element of the subring generated by `v²` and `v⁻²`, times `1` or times `v`. -/
theorem balancedFallingProd_mem (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedFallingProd v i n ∈ Subring.closure
        {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)} ∨
      ∃ x ∈ Subring.closure {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)},
        balancedFallingProd v i n = (v : R) * x := by
  set C := Subring.closure {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)} with hC
  have hpow : ∀ m : ℤ, (((v ^ 2) ^ m : Rˣ) : R) ∈ C := by
    intro m
    rw [hC]
    generalize v ^ 2 = q
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (Subring.subset_closure
        (show (q : R) ∈ ({(q : R), ((q⁻¹ : Rˣ) : R)} : Set R) by simp)) j
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem (Subring.subset_closure
        (show ((q⁻¹ : Rˣ) : R) ∈ ({(q : R), ((q⁻¹ : Rˣ) : R)} : Set R) by simp)) j
  have hq : qFallingProd (v ^ 2) i n ∈ C :=
    prod_mem fun k _ => sub_mem (hpow (i - k)) (one_mem _)
  have hv : ∀ m : ℤ, ((v ^ (2 * m) : Rˣ) : R) ∈ C := fun m => by
    have h := hpow m
    rwa [← zpow_natCast, ← zpow_mul] at h
  rw [balancedFallingProd_eq]
  set S := -∑ k ∈ Finset.range n, (i - k) with hS
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' S
  · exact Or.inl (hm ▸ mul_mem (hv m) hq)
  · refine Or.inr ⟨_, mul_mem (hv m) hq, ?_⟩
    rw [hm, val_zpow_add, zpow_one]
    ring

/-- The exponentials of `s X` and of `t X` multiply to the exponential of `(s + t) X`. -/
theorem expUnit_mul (s t : ℚ) : expUnit s * expUnit t = expUnit (s + t) := by
  have h : ∀ u : ℚ, ((expUnit u : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = rescale u (PowerSeries.exp ℚ) := by
    intro u
    ext k
    simp [expUnit, PowerSeries.coeff_exp, PowerSeries.coeff_rescale, div_eq_mul_inv]
  ext1
  rw [Units.val_mul, h, h, h, PowerSeries.exp_mul_exp_eq_exp_add]

/-- In the setting of the source, `ℚ⟦X⟧` with `v = exp (X / 2)`: `v²` is `exp X`, and `{i}_n` is
the product over `k < n` of `exp ((i - k) X / 2) - exp (-(i - k) X / 2)`. -/
theorem balancedFallingProd_exp (v : ℚ⟦X⟧ˣ)
    (hv : (v : ℚ⟦X⟧) = mk fun m => (1 / 2 : ℚ) ^ m / m.factorial) (i : ℤ) (n : ℕ) :
    ((v ^ 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.exp ℚ ∧
      balancedFallingProd v i n = ∏ k ∈ Finset.range n,
        (mk (fun m => (((i - k : ℤ) : ℚ) / 2) ^ m / m.factorial) -
          mk fun m => (-(((i - k : ℤ) : ℚ) / 2)) ^ m / m.factorial) := by
  obtain rfl : v = expUnit (1 / 2) := Units.ext (by simpa [expUnit] using hv)
  have h0 : expUnit 0 = 1 := by
    have h := expUnit_mul 0 0
    rw [add_zero] at h
    exact mul_eq_left.1 h
  have hz : ∀ z : ℤ, expUnit (1 / 2) ^ z = expUnit ((z : ℚ) / 2) := by
    intro z
    induction z with
    | zero => simp [h0]
    | succ z ih => rw [zpow_add_one, ih, expUnit_mul]; congr 1; push_cast; ring
    | pred z ih =>
      rw [zpow_sub_one, mul_inv_eq_iff_eq_mul, expUnit_mul, ih]
      congr 1
      push_cast
      ring
  refine ⟨?_, prod_congr rfl fun k _ => ?_⟩
  · rw [← val_expUnit_one, sq, expUnit_mul]
    norm_num
  · unfold balancedNum
    rw [hz, hz]
    simp only [expUnit, Units.val_mkOfMulEqOne, Int.cast_neg, Int.cast_sub, Int.cast_natCast]
    ring_nf

/-! ### The balanced factorial -/

/-- `[n + 1]! = [n + 1] [n]!`. -/
theorem balancedFactorial_succ (v : Rˣ) (n : ℕ) :
    balancedFactorial v (n + 1) = balancedInt v (n + 1 : ℕ) * balancedFactorial v n := by
  rw [balancedFactorial, prod_range_succ, ← balancedFactorial, mul_comm]
  push_cast
  rfl

/-- `[n]!` is the descending product `[n] [n - 1] ⋯ [1]`. -/
theorem balancedFactorial_eq_prod_descending (v : Rˣ) (n : ℕ) :
    balancedFactorial v n = ∏ k ∈ range n, balancedInt v ((n : ℤ) - k) := by
  rw [balancedFactorial, ← prod_range_reflect]
  refine prod_congr rfl fun k hk => ?_
  congr 1
  have := mem_range.1 hk
  omega

/-- The balanced integer of a natural number is the `q`-integer at `q = v²`, shifted:
`[m + 1] = v⁻ᵐ [m + 1]_q`. -/
theorem balancedInt_succ_eq_qInt (v : Rˣ) (m : ℕ) :
    balancedInt v ((m : ℤ) + 1) = ((v ^ (-(m : ℤ)) : Rˣ) : R) * qInt (v ^ 2) ((m : ℤ) + 1) := by
  have h₁ : ((m : ℤ) + 1).toNat = m + 1 := by omega
  have h₂ : (-((m : ℤ) + 1)).toNat = 0 := by omega
  have h₃ : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  have h₄ : ((m : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [balancedInt, qInt, h₁, h₂, h₃, h₄, range_zero, sum_empty, sub_zero, Int.cast_one, one_mul,
    mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [← pow_mul, val_pow_eq_val_zpow, ← val_zpow_add]
  congr 2
  have := mem_range.1 hk
  push_cast
  omega

/-- The two systems agree up to a power of `v`: `[n]! = v^(-n(n-1)/2) [n]_q!` at `q = v²`. -/
theorem balancedFactorial_eq_mul_qFactorial (v : Rˣ) (n : ℕ) :
    balancedFactorial v n =
      ((v ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) * qFactorial (v ^ 2) n := by
  induction n with
  | zero => simp [balancedFactorial, qFactorial]
  | succ n ih =>
    rw [balancedFactorial, prod_range_succ, ← balancedFactorial, ih, qFactorial_succ,
      balancedInt_succ_eq_qInt, Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    rw [neg_add, val_zpow_add]
    ring

/-- `[n]!` is a Laurent polynomial in `q = v²`, times `1` or times `v`. -/
theorem balancedFactorial_mem (v : Rˣ) (n : ℕ) :
    balancedFactorial v n ∈ Subring.closure
        {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)} ∨
      ∃ x ∈ Subring.closure {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)},
        balancedFactorial v n = (v : R) * x := by
  set C := Subring.closure {((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R)} with hC
  have hv : ∀ m : ℤ, ((v ^ (2 * m) : Rˣ) : R) ∈ C := by
    intro m
    rw [hC, zpow_mul, show (v ^ (2 : ℤ)) = v ^ 2 from zpow_natCast v 2]
    generalize v ^ 2 = q
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (Subring.subset_closure (Set.mem_insert _ _)) j
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) j
  have hq : qFactorial (v ^ 2) n ∈ C := by
    refine prod_mem fun k _ => sub_mem (sum_mem fun j _ => ?_) (sum_mem fun j _ => ?_)
    · have h := hv j
      rwa [zpow_mul, zpow_natCast, show (v ^ (2 : ℤ)) = v ^ 2 from zpow_natCast v 2] at h
    · have h := hv (-(j + 1 : ℤ))
      rwa [zpow_mul, show (v ^ (2 : ℤ)) = v ^ 2 from zpow_natCast v 2] at h
  rw [balancedFactorial_eq_mul_qFactorial]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (-(n.choose 2 : ℤ))
  · exact Or.inl (hm ▸ mul_mem (hv m) hq)
  · refine Or.inr ⟨_, mul_mem (hv m) hq, ?_⟩
    rw [hm, val_zpow_add, zpow_one]
    ring

/-- `[n]!` is symmetric under `v ↦ v⁻¹`. -/
theorem balancedFactorial_inv (v : Rˣ) (n : ℕ) :
    balancedFactorial v⁻¹ n = balancedFactorial v n := by
  refine prod_congr rfl fun k _ => ?_
  have h : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  simp only [balancedInt, h]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [inv_zpow, ← zpow_neg]
  congr 2
  have := mem_range.1 hj
  push_cast
  omega

/-- At `v = 1`, where the quotients of the source are not defined, `[n]!` is `n!`. -/
theorem balancedFactorial_one (n : ℕ) : balancedFactorial (1 : Rˣ) n = (n.factorial : R) := by
  induction n with
  | zero => simp [balancedFactorial]
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ).sign = 1 := Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero n)
    rw [balancedFactorial_succ, ih, Nat.factorial_succ]
    simp only [balancedInt, h, Int.natAbs_natCast, Int.cast_one, one_mul, one_zpow, Units.val_one,
      sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_mul]

open LaurentPolynomial in
/-- In `ℤ[v, v⁻¹]`: `[4]! = v⁶ + 3v⁴ + 5v² + 6 + 5v⁻² + 3v⁻⁴ + v⁻⁶`. -/
theorem balancedFactorial_four_laurent (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = T 1) :
    balancedFactorial v 4 =
      T 6 + 3 * T 4 + 5 * T 2 + 6 + 5 * T (-2) + 3 * T (-4) + T (-6) := by
  have hi : ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    refine left_inv_eq_right_inv (a := T 1) (by rw [← hv, Units.inv_mul]) ?_
    rw [← T_add, add_neg_cancel, T_zero]
  have hz : ∀ i : ℤ, ((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, hv, ← T_add]
    | pred i ih => rw [zpow_sub_one, Units.val_mul, ih, hi, ← T_add]; rfl
  have h : balancedFactorial v 4 = T 0 * (T 1 + T (-1)) * (T 2 + T 0 + T (-2)) *
      (T 3 + T 1 + T (-1) + T (-3)) := by
    have h₂ : balancedInt v 2 = T 1 + T (-1) := by
      norm_num [balancedInt, sum_range_succ, hz, Int.sign_eq_one_of_pos]
    have h₃ : balancedInt v 3 = T 2 + T 0 + T (-2) := by
      norm_num [balancedInt, sum_range_succ, hz, Int.sign_eq_one_of_pos]
    have h₄ : balancedInt v 4 = T 3 + T 1 + T (-1) + T (-3) := by
      norm_num [balancedInt, sum_range_succ, hz, Int.sign_eq_one_of_pos]
    have h₁ : balancedInt v 1 = T 0 := by norm_num [balancedInt, hz]
    simp only [balancedFactorial, prod_range_succ, prod_range_zero, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, zero_add, Int.reduceAdd, one_mul, h₁, h₂, h₃, h₄]
  rw [h]
  simp only [mul_add, add_mul]
  simp only [mul_assoc]
  simp only [← LaurentPolynomial.T_add]
  norm_num
  ring

/-- In the setting of the source, `ℚ⟦X⟧` with `v = exp (X / 2)`, the factorial `[n]!` has constant
coefficient `n!` and is the only solution `x` of `{1}ⁿ x = {n}!`: it is the product of the quotients
`{k} / {1}` formed in that integral domain. -/
theorem eq_balancedFactorial_exp (v : ℚ⟦X⟧ˣ)
    (hv : (v : ℚ⟦X⟧) = mk fun m => (1 / 2 : ℚ) ^ m / m.factorial) (n : ℕ) :
    constantCoeff (balancedFactorial v n) = (n.factorial : ℚ) ∧ ∀ x : ℚ⟦X⟧,
      balancedNum v 1 ^ n * x = balancedFallingProd v n n → x = balancedFactorial v n := by
  obtain rfl : v = expUnit (1 / 2) := Units.ext (by simpa [expUnit] using hv)
  constructor
  · rw [← balancedFactorial_one (R := ℚ), balancedFactorial, balancedFactorial, map_prod]
    refine prod_congr rfl fun k _ => ?_
    simp only [balancedInt, map_mul, map_intCast, map_sum, map_val_zpow, map_expUnit]
  · intro x hx
    refine mul_left_cancel₀ (pow_ne_zero n ?_)
      (hx.trans (balancedNum_one_pow_mul_balancedFactorial _ n).symm)
    intro h
    have h1 := congrArg (coeff 1) h
    have hw : (expUnit (1 / 2))⁻¹ = expUnit (-1 / 2) := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      rw [expUnit_mul, Units.val_one]
      norm_num [expUnit]
      ext k
      cases k <;> simp
    rw [balancedNum, zpow_one, zpow_neg, zpow_one, hw, map_sub, map_zero] at h1
    norm_num [expUnit] at h1

/-- Costantino's normalisation: for a complex number `w = q^(1/2)` with `q ≠ 1`, his
`{i} = -√-1 (q^(i/2) - q^(-i/2))` gives `[n]! = ∏ {i} / {1}` over `1 ≤ i ≤ n`. -/
theorem balancedFactorial_eq_prod_costantino (w : ℂˣ) (hw : (w : ℂ) ^ 2 ≠ 1) (n : ℕ) :
    balancedFactorial w n = ∏ i ∈ Icc 1 n,
      -Complex.I * ((w : ℂ) ^ (i : ℤ) - (w : ℂ) ^ (-(i : ℤ))) /
        (-Complex.I * ((w : ℂ) - (w : ℂ)⁻¹)) := by
  have h1 : (w : ℂ) - (w : ℂ)⁻¹ ≠ 0 := fun h => hw (by
    have := congrArg (· * (w : ℂ)) h
    simpa [sub_mul, sub_eq_zero, sq] using this)
  induction n with
  | zero => simp [balancedFactorial]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), ← ih, balancedFactorial_succ, mul_comm]
    congr 1
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero), eq_div_iff h1, mul_comm]
    simpa using balancedInt_mul w ((n + 1 : ℕ) : ℤ)

/-- At the root of unity `v = exp (π √-1 / r)`, so `q = exp (2π √-1 / r)` for `r ≥ 2`, the
factorial `[n]!` is the real number `∏ sin (i π / r) / sin (π / r)` over `1 ≤ i ≤ n`. -/
theorem balancedFactorial_exp_pi_div (r : ℕ) (hr : 2 ≤ r) (v : ℂˣ)
    (hv : (v : ℂ) = Complex.exp (Real.pi * Complex.I / r)) (n : ℕ) :
    balancedFactorial v n =
      ((∏ i ∈ Icc 1 n, Real.sin (i * Real.pi / r) / Real.sin (Real.pi / r) : ℝ) : ℂ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Real.sin (Real.pi / r) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hp : ∀ i : ℤ, (v : ℂ) ^ i - (v : ℂ) ^ (-i) =
      2 * Complex.I * (Real.sin (i * Real.pi / r) : ℂ) := by
    intro i
    rw [hv, ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.ofReal_sin, Complex.sin]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : 2 * Complex.I * (Real.sin (Real.pi / r) : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, -Complex.ofReal_sin, h1]
  induction n with
  | zero => simp [balancedFactorial]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), Complex.ofReal_mul, ← ih, balancedFactorial_succ, mul_comm,
      Complex.ofReal_div]
    congr 1
    have h := balancedInt_mul v ((n + 1 : ℕ) : ℤ)
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] at h
    have hd := hp 1
    simp only [zpow_one, zpow_neg, Int.cast_one, one_mul] at hd
    rw [hp, hd, Int.cast_natCast] at h
    rw [← mul_div_mul_left _ _ (show 2 * Complex.I ≠ 0 by simp [Complex.I_ne_zero]),
      eq_div_iff h2, mul_comm, h]

/-- In a field in which `v²` is a primitive `r`-th root of unity, `r ≥ 2`, the factorial `[n]!`
vanishes exactly from `n = r` on. -/
theorem balancedFactorial_eq_zero_iff {K : Type*} [Field K] (v : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hv : IsPrimitiveRoot ((v : K) ^ 2) r) (n : ℕ) :
    balancedFactorial v n = 0 ↔ r ≤ n := by
  have hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
    intro h
    refine hv.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) ?_
    have h' := congrArg (· * (v : K)) h
    simpa [sub_mul, sub_eq_zero, sq] using h'
  have hk : ∀ k : ℕ, balancedInt v k = 0 ↔ r ∣ k := by
    intro k
    have hk0 : (v : K) ^ k ≠ 0 := pow_ne_zero k v.ne_zero
    rw [← hv.pow_eq_one_iff_dvd, ← mul_right_inj' hd, mul_zero, balancedInt_mul, sub_eq_zero]
    simp only [zpow_natCast, zpow_neg, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      ← pow_mul, two_mul, pow_add]
    exact (mul_eq_one_iff_eq_inv₀ hk0).symm
  induction n with
  | zero => simp [balancedFactorial]; omega
  | succ n ih =>
    simp only [balancedFactorial_succ, mul_eq_zero, hk, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos n) h
      · omega
    · intro h
      rcases Nat.lt_or_ge n r with h' | h'
      · exact Or.inl (by rw [show n + 1 = r by omega])
      · exact Or.inr h'

/-- For odd `r ≥ 3` and `v = q = exp (2π √-1 / r)`: the factorial `{n}!` of the products of
`qⁱ - q⁻ⁱ` is `{1}ⁿ [n]!`, and is non-zero exactly for `n < r`. -/
theorem balancedFactorial_odd_level (r : ℕ) (hr : 3 ≤ r) (hodd : Odd r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r)) (n : ℕ) :
    (∏ i ∈ Icc 1 n, ((q : ℂ) ^ i - (q : ℂ)⁻¹ ^ i)) =
        ((q : ℂ) - (q : ℂ)⁻¹) ^ n * balancedFactorial q n ∧
      (balancedFactorial q n ≠ 0 ↔ n < r) := by
  constructor
  · induction n with
    | zero => simp [balancedFactorial]
    | succ n ih =>
      have h := balancedInt_mul q ((n + 1 : ℕ) : ℤ)
      simp only [zpow_natCast, zpow_neg, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        ← inv_pow] at h
      rw [prod_Icc_succ_top (by omega), ih, balancedFactorial_succ, ← h, pow_succ]
      ring
  · have h : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
      rw [hq]
      exact (Complex.isPrimitiveRoot_exp r (by omega)).pow_of_coprime 2
        (Nat.coprime_two_left.2 hodd)
    rw [ne_eq, balancedFactorial_eq_zero_iff q (by omega) h, not_le]

end Balanced

section Enveloping

open QuantumSl2

/-! ### The generators -/

/-- There are exactly the three generators `H`, `E`, `F`. -/
theorem generator_cases (g : Generator) : g = .H ∨ g = .E ∨ g = .F := by
  cases g <;> simp

/-- The three generators are different. -/
theorem generator_ne : Generator.H ≠ Generator.E ∧ Generator.H ≠ Generator.F ∧
    Generator.E ≠ Generator.F := by
  decide

/-! ### The matrices of the two-dimensional representation -/

/-- The matrices of `H`, `E`, `F` in the two-dimensional representation of `sl₂`, with the
matrix of `F` rescaled by `c`. -/
def fundMat (c : ℚ) : Generator → Matrix (Fin 2) (Fin 2) ℚ
  | .H => !![1, 0; 0, -1]
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; c, 0]

/-- The algebra map on words in the generators of `n` commuting copies: the copy `i₀` acts by
the matrices `fundMat c` and the other copies act by zero. -/
noncomputable def fundRep (n : ℕ) (i₀ : Fin n) (c : ℚ) :
    Words n →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  FreeAlgebra.lift ℚ fun p : Fin n × Generator => if p.1 = i₀ then fundMat c p.2 else 0

/-- The matrix of `H` squares to the identity. -/
theorem fundMat_H_mul_H (c : ℚ) : fundMat c .H * fundMat c .H = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fundMat]

/-- On the matrices, `HE - EH = 2E`. -/
theorem fundMat_H_E (c : ℚ) :
    fundMat c .H * fundMat c .E - fundMat c .E * fundMat c .H = fundMat c .E + fundMat c .E := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fundMat]

/-- On the matrices, `HF - FH = -2F`. -/
theorem fundMat_H_F (c : ℚ) :
    fundMat c .H * fundMat c .F - fundMat c .F * fundMat c .H =
      -(fundMat c .F + fundMat c .F) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fundMat]; ring

/-- On the matrices, `EF - FE = cH`. -/
theorem fundMat_E_F (c : ℚ) :
    fundMat c .E * fundMat c .F - fundMat c .F * fundMat c .E = c • fundMat c .H := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fundMat]

/-- Every odd power of the matrix of `H` is that matrix. -/
theorem fundMat_H_pow (c : ℚ) (k : ℕ) : fundMat c .H ^ (2 * k + 1) = fundMat c .H := by
  rw [pow_succ, pow_mul, pow_two, fundMat_H_mul_H, one_pow, one_mul]

/-- None of the standard matrices is zero. -/
theorem fundMat_one_ne_zero (g : Generator) : fundMat 1 g ≠ 0 := by
  intro h
  cases g
  · exact one_ne_zero (congrFun (congrFun h 0) 0)
  · exact one_ne_zero (congrFun (congrFun h 0) 1)
  · exact one_ne_zero (congrFun (congrFun h 1) 0)

/-- The generators index a basis of `sl₂(ℚ)`: some family of `2 × 2` matrices indexed by them
is linearly independent and spans the matrices of trace zero (here the standard matrices of
`H`, `E`, `F`). So there are as many generators as the dimension of `sl₂`; the presentation of
the quantum group with a fourth generator `K` has one label too many for this. -/
theorem generator_basis_sl_two :
    ∃ b : Generator → Matrix (Fin 2) (Fin 2) ℚ, LinearIndependent ℚ b ∧
      (Submodule.span ℚ (Set.range b) : Set (Matrix (Fin 2) (Fin 2) ℚ)) =
        {A | A 0 0 + A 1 1 = 0} := by
  let _ : Fintype Generator := ⟨{.H, .E, .F}, fun g => by cases g <;> simp⟩
  have huniv : (Finset.univ : Finset Generator) = {.H, .E, .F} := rfl
  refine ⟨fundMat 1, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hc
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp [fundMat] at h00 h01 h10
    intro g
    cases g
    · exact h00
    · exact h01
    · exact h10
  · intro A hA
    refine Submodule.span_induction (p := fun A _ => A 0 0 + A 1 1 = 0) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨g, rfl⟩
      cases g <;> simp [fundMat]
    · simp
    · intro x y _ _ hx hy
      simp only [Matrix.add_apply]
      linarith
    · intro a x _ hx
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← mul_add, hx, mul_zero]
  · intro A hA
    have hA0 : A 0 0 + A 1 1 = 0 := hA
    have hA' : A = A 0 0 • fundMat 1 .H + A 0 1 • fundMat 1 .E + A 1 0 • fundMat 1 .F := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fundMat]
      linarith
    rw [hA']
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.H, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.E, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.F, rfl⟩))

/-! ### Exponentials of `H` -/

/-- The exponentials of multiples of `hH` multiply by adding the multiples. -/
theorem wordExpH_mul {n : ℕ} (i : Fin n) (s t : ℚ) :
    wordExpH i s * wordExpH i t = wordExpH i (s + t) :=
  mk_exp_mul_mk_exp _ s t

/-- The exponential of `0` is `1`. -/
theorem wordExpH_zero {n : ℕ} (i : Fin n) : wordExpH i 0 = 1 :=
  mk_exp_zero _

/-! ### The two-dimensional representation on power series -/

/-- The value of `fundRep` on a generator. -/
theorem fundRep_ι (n : ℕ) (i₀ i : Fin n) (c : ℚ) (g : Generator) :
    fundRep n i₀ c (FreeAlgebra.ι ℚ (i, g)) = if i = i₀ then fundMat c g else 0 := by
  simp [fundRep]

/-- The coefficientwise image of a generator is a constant series. -/
theorem map_wordGen (n : ℕ) (i₀ i : Fin n) (c : ℚ) (g : Generator) :
    map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) (wordGen i g) =
      C (if i = i₀ then fundMat c g else 0) := by
  rw [wordGen, map_C, RingHom.coe_coe, fundRep_ι]

/-- The coefficientwise map is linear over the scalar power series. -/
theorem map_smul_words (n : ℕ) (i₀ : Fin n) (c : ℚ) (f : ℚ⟦X⟧) (a : (Words n)⟦X⟧) :
    map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) (f • a) =
      map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f *
        map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) a :=
  map_map_algebraMap_mul (fundRep n i₀ c) f a

/-- The series `(v - v⁻¹) / h` has constant coefficient `1`. -/
theorem constantCoeff_shift_vDiff : constantCoeff (mk fun k => coeff (k + 1) vDiff) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, vDiff, coeff_mk]
  norm_num

/-- On the matrices the right side `(K - K⁻¹) / (v - v⁻¹)` of the third relation is `H`. -/
theorem map_cartanQuotient (n : ℕ) (i₀ i : Fin n) (c : ℚ) :
    map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) (cartanQuotient i) =
      C (if i = i₀ then fundMat c .H else 0) := by
  have hM : ∀ j : ℕ, (if i = i₀ then fundMat c .H else 0) ^ (2 * j + 1) =
      (if i = i₀ then fundMat c .H else 0) := fun j => by
    split_ifs
    · exact fundMat_H_pow c j
    · exact zero_pow (Nat.succ_ne_zero _)
  have hv : (mk fun k => coeff (k + 1) vDiff) =
      mk fun k : ℕ => (((1 / 2 : ℚ) ^ (k + 1) - (-1 / 2) ^ (k + 1)) / (k + 1).factorial : ℚ) := by
    ext k
    rw [coeff_mk, coeff_mk, vDiff, coeff_mk]
  have key := mk_coeff_succ_exp_sub_exp _ hM (1 / 2) (-1 / 2) (by norm_num)
  have hs : map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ)
      (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2))) =
      map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (mk fun k => coeff (k + 1) vDiff) *
        C (if i = i₀ then fundMat c .H else 0) := by
    rw [hv, ← key]
    ext k : 1
    rw [coeff_map, coeff_mk, coeff_mk, map_sub, map_sub, ← coeff_map, ← coeff_map, wordExpH,
      wordExpH, map_mk_exp, map_mk_exp, fundRep_ι, map_sub]
  rw [cartanQuotient, map_smul_words, hs, ← mul_assoc, ← map_mul,
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_shift_vDiff]; exact one_ne_zero), map_one,
    one_mul]

/-- The representation with the standard matrices kills every defining relation. -/
theorem map_fundRep_relations (n : ℕ) (i₀ : Fin n) :
    ∀ r ∈ relations n, map (fundRep n i₀ 1 : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) r = 0 := by
  rintro r (⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩)
  · rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_wordGen, map_wordGen]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi, ← map_mul, ← map_mul, ← map_sub, fundMat_H_E, two_mul, map_add,
        sub_self]
    · rw [if_neg hi, if_neg hi, map_zero, mul_zero, mul_zero, sub_self, sub_self]
  · rw [map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_wordGen, map_wordGen]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi, ← map_mul, ← map_mul, ← map_sub, fundMat_H_F, two_mul, map_neg,
        map_add, neg_add_cancel]
    · rw [if_neg hi, if_neg hi, map_zero, mul_zero, mul_zero, sub_self, zero_add]
  · rw [map_sub, map_sub, map_mul, map_mul, map_wordGen, map_wordGen, map_cartanQuotient]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi, if_pos hi, ← map_mul, ← map_mul, ← map_sub, fundMat_E_F,
        one_smul, sub_self]
    · rw [if_neg hi, if_neg hi, if_neg hi, map_zero, mul_zero, sub_self, sub_self]
  · rw [map_sub, map_mul, map_mul, map_wordGen, map_wordGen]
    by_cases hi : i = i₀
    · rw [if_neg (show ¬ j = i₀ from fun h => hij (hi.trans h.symm)), map_zero, mul_zero,
        zero_mul, sub_self]
    · rw [if_neg hi, map_zero, mul_zero, zero_mul, sub_self]


/-! ### Relations in the completed algebra -/

/-- The class of a relation is zero. -/
theorem mkAlgHom_eq_zero_of_mem_relations {n : ℕ} {r : (Words n)⟦X⟧} (hr : r ∈ relations n) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ r : TensorPower n) = 0 := by
  have h : r - 0 ∈ relationIdeal n := TwoSidedIdeal.sub_zero_mem_iInf_of_mem hr
  rw [RingQuot.mkAlgHom_rel ℚ⟦X⟧ h, map_zero]

/-- `HE - EH = 2E` in each tensor factor. -/
theorem gen_H_mul_gen_E {n : ℕ} (i : Fin n) :
    (gen i .H * gen i .E - gen i .E * gen i .H : TensorPower n) = 2 * gen i .E := by
  have h := mkAlgHom_eq_zero_of_mem_relations (n := n) (Or.inl ⟨i, Or.inl rfl⟩)
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat, sub_eq_zero] at h
  exact h

/-- `E` raises the weight by `2`: `H Eᵏ = Eᵏ H + 2k Eᵏ`. -/
theorem gen_H_mul_gen_E_pow {n : ℕ} (i : Fin n) (k : ℕ) :
    (gen i .H * gen i .E ^ k : TensorPower n) =
      gen i .E ^ k * gen i .H + (2 * k) • gen i .E ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := gen_H_mul_gen_E i
    rw [sub_eq_iff_eq_add] at h
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h, mul_add, smul_mul_assoc, two_mul,
      mul_add, mul_add, add_smul, mul_one, two_nsmul, ← mul_assoc]
    abel

/-- `HF - FH = -2F` in each tensor factor. -/
theorem gen_H_mul_gen_F {n : ℕ} (i : Fin n) :
    (gen i .H * gen i .F - gen i .F * gen i .H : TensorPower n) = -(2 * gen i .F) := by
  have h := mkAlgHom_eq_zero_of_mem_relations (n := n) (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩)
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat, ← eq_neg_iff_add_eq_zero] at h
  exact h

/-- Generators of different tensor factors commute. -/
theorem gen_mul_gen_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (g g' : Generator) :
    (gen i g * gen j g' : TensorPower n) = gen j g' * gen i g := by
  have h := mkAlgHom_eq_zero_of_mem_relations (n := n) (Or.inr ⟨i, j, g, g', hij, rfl⟩)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
  exact h

/-- `K` and its inverse: `exp (hH/2) exp (-hH/2) = 1`. -/
theorem K_mul_Kinv {n : ℕ} (i : Fin n) : (K i * Kinv i : TensorPower n) = 1 := by
  rw [K, Kinv, ← map_mul, wordExpH_mul]
  norm_num [wordExpH_zero]

/-- `exp (-hH/2) exp (hH/2) = 1`. -/
theorem Kinv_mul_K {n : ℕ} (i : Fin n) : (Kinv i * K i : TensorPower n) = 1 := by
  rw [K, Kinv, ← map_mul, wordExpH_mul]
  norm_num [wordExpH_zero]

/-- The series `v - v⁻¹` is `exp (h/2) - exp (-h/2)`. -/
theorem vDiff_eq : vDiff = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) := by
  ext k
  rw [vDiff, coeff_mk, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The third relation with the denominator cleared: `(v - v⁻¹)(EF - FE) = K - K⁻¹`. -/
theorem vDiff_smul_commutator {n : ℕ} (i : Fin n) :
    vDiff • (gen i .E * gen i .F - gen i .F * gen i .E : TensorPower n) = K i - Kinv i := by
  have h := mkAlgHom_eq_zero_of_mem_relations (n := n) (Or.inl ⟨i, Or.inr (Or.inr rfl)⟩)
  rw [map_sub, map_sub (RingQuot.mkAlgHom ℚ⟦X⟧ _), map_mul, map_mul, sub_eq_zero] at h
  have hv : vDiff = X * mk fun k => coeff (k + 1) vDiff := by
    have h0 := eq_X_mul_shift_add_const vDiff
    have h1 : constantCoeff vDiff = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, vDiff, coeff_mk]; norm_num
    rwa [h1, map_zero, add_zero] at h0
  have hd : (X : ℚ⟦X⟧) • (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2)) :
      (Words n)⟦X⟧) = wordExpH i (1 / 2) - wordExpH i (-1 / 2) := by
    have h0 := eq_X_mul_shift_add_const (wordExpH i (1 / 2) - wordExpH i (-1 / 2))
    have h1 : constantCoeff (wordExpH i (1 / 2) - wordExpH i (-1 / 2)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, map_sub, wordExpH, wordExpH, coeff_mk, coeff_mk]
      norm_num
    rw [h1, map_zero, add_zero] at h0
    rw [Algebra.smul_def]
    show map (algebraMap ℚ (Words n)) X * _ = _
    rw [map_X]
    exact h0.symm
  show vDiff • (RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordGen i .E) * RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordGen i .F) -
    RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordGen i .F) * RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordGen i .E)) = _
  have hu : vDiff * (mk fun k => coeff (k + 1) vDiff)⁻¹ = X := by
    nth_rewrite 1 [hv]
    rw [mul_assoc, PowerSeries.mul_inv_cancel _
      (by rw [constantCoeff_shift_vDiff]; exact one_ne_zero), mul_one]
  rw [h, ← map_smul, cartanQuotient, smul_smul, hu, hd, map_sub]
  rfl


/-! ### The two-dimensional representation of the completed algebra -/

/-- The class of the third relation is sent by `fundRep n i₀ c` to `(c - 1) H`. -/
theorem map_fundRep_commutator (n : ℕ) (i₀ : Fin n) (c : ℚ) :
    map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ)
      (wordGen i₀ .E * wordGen i₀ .F - wordGen i₀ .F * wordGen i₀ .E - cartanQuotient i₀) =
      C ((c - 1) • fundMat c .H) := by
  rw [map_sub, map_sub, map_mul, map_mul, map_wordGen, map_wordGen, map_cartanQuotient,
    if_pos rfl, if_pos rfl, if_pos rfl, ← map_mul, ← map_mul, ← map_sub, ← map_sub, fundMat_E_F,
    sub_smul, one_smul]

/-- The two-dimensional representation: the completed algebra maps to the `2 × 2` matrices
with power series entries, by the matrices `fundMat c` on the copy `i₀` and coefficient by
coefficient, exactly when the matrix of `F` has its standard normalisation `c = 1`. -/
theorem exists_ringHom_fundRep_iff (n : ℕ) (i₀ : Fin n) (c : ℚ) :
    (∃ ρ : TensorPower n →+* (Matrix (Fin 2) (Fin 2) ℚ)⟦X⟧, ∀ a : (Words n)⟦X⟧,
      ρ (RingQuot.mkAlgHom ℚ⟦X⟧ _ a) =
        map (fundRep n i₀ c : Words n →+* Matrix (Fin 2) (Fin 2) ℚ) a) ↔ c = 1 := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have h := hρ (wordGen i₀ .E * wordGen i₀ .F - wordGen i₀ .F * wordGen i₀ .E -
      cartanQuotient i₀)
    rw [mkAlgHom_eq_zero_of_mem_relations (Or.inl ⟨i₀, Or.inr (Or.inr rfl)⟩), map_zero,
      map_fundRep_commutator] at h
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℚ) = (c - 1) • fundMat c .H := by
      have h' := congrArg (coeff 0) h
      rwa [map_zero, coeff_zero_C] at h'
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply, fundMat, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] at h00
    linarith
  · rintro rfl
    obtain ⟨ρ, hρ⟩ := TwoSidedIdeal.exists_ringHom_of_forall_eq_zero
      (map (fundRep n i₀ 1 : Words n →+* Matrix (Fin 2) (Fin 2) ℚ)) (map_X _)
      (map_fundRep_relations n i₀)
    exact ⟨ρ, fun a => (congrArg ρ (RingQuot.mkAlgHom_apply_eq ℚ⟦X⟧ _ a)).trans (hρ a)⟩


/-- The values of the two-dimensional representation: the generators of the copy `i₀` go to
their matrices and those of the other copies to zero, the scalars act coefficientwise, and `K`
goes to the exponential `exp (hH/2)` of the matrix of `H`. -/
theorem exists_ringHom_gen (n : ℕ) (i₀ : Fin n) :
    ∃ ρ : TensorPower n →+* (Matrix (Fin 2) (Fin 2) ℚ)⟦X⟧,
      (∀ i g, ρ (gen i g) = C (if i = i₀ then fundMat 1 g else 0)) ∧
      (∀ (f : ℚ⟦X⟧) (x : TensorPower n),
        ρ (f • x) = map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f * ρ x) ∧
      ρ (K i₀) = mk fun k => ((1 / 2 : ℚ) ^ k / k.factorial : ℚ) • fundMat 1 .H ^ k := by
  obtain ⟨ρ, hρ⟩ := (exists_ringHom_fundRep_iff n i₀ 1).2 rfl
  refine ⟨ρ, fun i g => (hρ _).trans (map_wordGen n i₀ i 1 g), fun f x => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
    rw [← map_smul, hρ, hρ, map_smul_words]
  · refine (hρ _).trans ?_
    rw [wordExpH, map_mk_exp, fundRep_ι, if_pos rfl]

/-- No generator vanishes in the completed algebra. -/
theorem gen_ne_zero {n : ℕ} (i : Fin n) (g : Generator) : (gen i g : TensorPower n) ≠ 0 := by
  obtain ⟨ρ, hρ, -, -⟩ := exists_ringHom_gen n i
  intro h
  have h' := congrArg ρ h
  rw [hρ, if_pos rfl, map_zero] at h'
  exact fundMat_one_ne_zero g (C_injective (h'.trans (map_zero C).symm))

/-- The copies of a generator in different tensor factors are different elements. -/
theorem gen_ne_gen {n : ℕ} {i j : Fin n} (hij : i ≠ j) (g : Generator) :
    (gen i g : TensorPower n) ≠ gen j g := by
  obtain ⟨ρ, hρ, -, -⟩ := exists_ringHom_gen n i
  intro h
  have h' := congrArg ρ h
  rw [hρ, hρ, if_pos rfl, if_neg (Ne.symm hij)] at h'
  exact fundMat_one_ne_zero g (C_injective h')

/-- `E` and `F` of one tensor factor do not commute. -/
theorem gen_E_mul_gen_F_ne {n : ℕ} (i : Fin n) :
    (gen i .E * gen i .F : TensorPower n) ≠ gen i .F * gen i .E := by
  obtain ⟨ρ, hρ, -, -⟩ := exists_ringHom_gen n i
  intro h
  have h' := congrArg ρ h
  rw [map_mul, map_mul, hρ, hρ, if_pos rfl, if_pos rfl, ← map_mul, ← map_mul] at h'
  have h'' := sub_eq_zero.2 (C_injective h')
  rw [fundMat_E_F, one_smul] at h''
  exact fundMat_one_ne_zero .H h''

/-- `U_h` is not commutative. -/
theorem exists_mul_ne_mul : ∃ a b : Uh, a * b ≠ b * a :=
  ⟨gen 0 .E, gen 0 .F, gen_E_mul_gen_F_ne 0⟩

/-- The scalars `ℚ⟦h⟧` embed in `U_h`: in particular no power of `h` is zero there. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℚ⟦X⟧ Uh) := by
  obtain ⟨ρ, -, hρ, -⟩ := exists_ringHom_gen 1 0
  intro f f' h
  have h' := congrArg ρ h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hρ, hρ, map_one, mul_one,
    mul_one] at h'
  ext k
  have hk := congrArg (coeff k) h'
  rw [coeff_map, coeff_map] at hk
  have hk' := congrFun (congrFun hk 0) 0
  simpa [Matrix.algebraMap_matrix_apply] using hk'

/-- `K` is not `1` in `U_h`: its image in the two-dimensional representation has the linear
term `(h/2) H`. -/
theorem K_ne_one : (K 0 : Uh) ≠ 1 := by
  obtain ⟨ρ, -, -, hρ⟩ := exists_ringHom_gen 1 0
  intro h
  have h' := congrArg ρ h
  rw [hρ, map_one] at h'
  have h1 := congrArg (coeff 1) h'
  rw [coeff_mk, coeff_one, if_neg one_ne_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [fundMat] at h2

/-! ### The carrier: a separated quotient of the power series on words -/

/-- The completed algebra is the quotient of the power series on words by the closed ideal of
relations: two series have the same class exactly when their difference is in that ideal. -/
theorem exists_surjective_eq_iff (n : ℕ) :
    ∃ f : (Words n)⟦X⟧ → TensorPower n, Function.Surjective f ∧
      ∀ a b, f a = f b ↔ a - b ∈ relationIdeal n :=
  ⟨RingQuot.mkRingHom _, RingQuot.mkRingHom_surjective _,
    fun a b => TwoSidedIdeal.mkRingHom_eq_iff _ a b⟩

/-- `U_h` is the case of one tensor factor. -/
theorem exists_surjective_eq_iff_uh :
    ∃ f : (Words 1)⟦X⟧ → Uh, Function.Surjective f ∧
      ∀ a b, f a = f b ↔ a - b ∈ relationIdeal 1 :=
  exists_surjective_eq_iff 1

/-- The completed algebra is `h`-adically separated: an element divisible by every power of
`h` is zero. -/
theorem eq_zero_of_forall_X_pow_smul {n : ℕ} (x : TensorPower n)
    (h : ∀ m : ℕ, ∃ y : TensorPower n, x = (X : ℚ⟦X⟧) ^ m • y) : x = 0 := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ x
  have ha : a - 0 ∈ relationIdeal n := by
    rw [sub_zero]
    refine (TwoSidedIdeal.mem_iInf _).2 fun m => ?_
    obtain ⟨y, hy⟩ := h m
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ y
    rw [← map_smul, RingQuot.mkAlgHom_apply_eq, RingQuot.mkAlgHom_apply_eq,
      TwoSidedIdeal.mkRingHom_eq_iff] at hy
    have h1 := (TwoSidedIdeal.mem_iInf _).1 hy m
    have h2 : (X : ℚ⟦X⟧) ^ m • b ∈
        TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ m} := by
      refine TwoSidedIdeal.le_iff.1 le_sup_right ?_
      rw [Algebra.smul_def]
      show map (algebraMap ℚ (Words n)) (X ^ m) * b ∈ _
      rw [map_pow, map_X]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    have h3 := add_mem h1 h2
    rwa [sub_add_cancel] at h3
  rw [RingQuot.mkAlgHom_rel ℚ⟦X⟧ ha, map_zero]

/-! ### One copy of the generators -/

/-- With one copy of the generators, an element that commutes with `H`, `E` and `F` commutes
with the class of every constant series, that is, with every noncommutative polynomial in `H`,
`E`, `F`. -/
theorem mul_mkAlgHom_C_comm (x : TensorPower 1) (h : ∀ g, x * gen 0 g = gen 0 g * x)
    (w : Words 1) :
    x * RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w) = RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w) * x := by
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    have hr : (C (algebraMap ℚ (Words 1) r) : (Words 1)⟦X⟧) =
        algebraMap ℚ⟦X⟧ (Words 1)⟦X⟧ (C r) := by
      show _ = map (algebraMap ℚ (Words 1)) (C r)
      rw [map_C]
    rw [hr, AlgHom.commutes]
    exact (Algebra.commutes _ _).symm
  | grade1 p =>
    obtain ⟨i, g⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h g
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, mul_add, add_mul, ha, hb]

/-- With one copy of the generators, the commutator of an element that commutes with `H`, `E`
and `F` with any class is divisible by every power of `h`. -/
theorem exists_commutator_eq_X_pow_smul (x : TensorPower 1)
    (h : ∀ g, x * gen 0 g = gen 0 g * x) (m : ℕ) (a : (Words 1)⟦X⟧) :
    ∃ y : TensorPower 1, x * RingQuot.mkAlgHom ℚ⟦X⟧ _ a - RingQuot.mkAlgHom ℚ⟦X⟧ _ a * x =
      (X : ℚ⟦X⟧) ^ m • y := by
  induction m generalizing a with
  | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih (mk fun p => coeff (p + 1) a)
    refine ⟨y, ?_⟩
    have ha : a = (X : ℚ⟦X⟧) • (mk fun p => coeff (p + 1) a) + C (constantCoeff a) := by
      conv_lhs => rw [eq_X_mul_shift_add_const a]
      rw [Algebra.smul_def]
      show _ = map (algebraMap ℚ (Words 1)) X * _ + _
      rw [map_X]
    have e : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1) a =
        (X : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun p => coeff (p + 1) a) +
          RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (constantCoeff a)) := by
      conv_lhs => rw [ha]
      rw [map_add, map_smul]
    rw [e, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_mkAlgHom_C_comm x h,
      add_sub_add_right_eq_sub, pow_succ', mul_smul, ← hy, smul_sub]

/-- With one copy of the generators, an element that commutes with `H`, `E` and `F` is
central: the three generate the algebra topologically, and the algebra is `h`-adically
separated. -/
theorem mul_comm_of_forall_gen_mul_comm_of_one (x : TensorPower 1)
    (h : ∀ g, x * gen 0 g = gen 0 g * x) (y : TensorPower 1) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _ y
  exact sub_eq_zero.1
    (eq_zero_of_forall_X_pow_smul _ fun m => exists_commutator_eq_X_pow_smul x h m a)

/-- With two or more copies of the generators, `E` of the second copy commutes with `H`, `E`
and `F` of the first copy, and not with `F` of the second copy. -/
theorem exists_forall_gen_mul_comm_and_mul_ne (m : ℕ) :
    ∃ x y : TensorPower (m + 2), (∀ g, x * gen 0 g = gen 0 g * x) ∧ x * y ≠ y * x :=
  ⟨gen 1 .E, gen 1 .F, fun g => gen_mul_gen_comm Fin.zero_ne_one.symm .E g,
    gen_E_mul_gen_F_ne 1⟩

/-- The elements that commute with `H`, `E` and `F` of the first copy are all central exactly
when there is one copy of the generators. -/
theorem forall_mul_comm_iff (n : ℕ) [NeZero n] :
    (∀ x : TensorPower n, (∀ g, x * gen 0 g = gen 0 g * x) → ∀ y : TensorPower n,
      x * y = y * x) ↔ n = 1 := by
  constructor
  · intro H
    obtain _ | _ | m := n
    · exact absurd rfl (NeZero.ne 0)
    · rfl
    · obtain ⟨x, y, hx, hxy⟩ := exists_forall_gen_mul_comm_and_mul_ne m
      exact absurd (H x hx y) hxy
  · rintro rfl
    exact mul_comm_of_forall_gen_mul_comm_of_one

/-- Whether the elements commuting with the first copy of the generators are all central is
decided by the number of copies. -/
instance decidableForallMulComm (n : ℕ) [NeZero n] :
    Decidable (∀ x : TensorPower n, (∀ g, x * gen 0 g = gen 0 g * x) → ∀ y : TensorPower n,
      x * y = y * x) :=
  if h : n = 1 then isTrue ((forall_mul_comm_iff n).2 h)
  else isFalse fun H => h ((forall_mul_comm_iff n).1 H)

/-- `U_h` has one copy of the generators and no more: an element that commutes with `H`, `E`
and `F` commutes with every element. In the algebra of two commuting copies the generators of
the second copy commute with those of the first and not with each other. -/
theorem mul_comm_of_forall_gen_mul_comm (x : Uh) (h : ∀ g, x * gen 0 g = gen 0 g * x)
    (y : Uh) : x * y = y * x :=
  mul_comm_of_forall_gen_mul_comm_of_one x h y

end Enveloping

end SlTwoBasicSanity
