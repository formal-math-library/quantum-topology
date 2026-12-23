import Canon.RingTheory.WittVector.Big.StructurePolynomial
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open MvPolynomial

/-- The `p`-typical Witt polynomial `w_{p^0}` is `X_0` (here `p = 2`, over `ℤ`).
See more: Hazewinkel, Formal Groups and Applications, Introduction, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.25.
Catalogue: ht-def-witt-polynomials. -/
theorem wittPolynomial_two_zero : wittPolynomial 2 ℤ 0 = X 0 := by
  simp

/-- `w_1(X) = X_1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.1).
Catalogue: ht-def-witt-polynomials-2. -/
theorem bigWittPolynomial_one : bigWittPolynomial ℤ 1 = X 1 := by
  show ∑ d ∈ Nat.divisors 1, C (d : ℤ) * X d.toPNat' ^ (1 / d) = X 1
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp [h1]

/-- `w_2(X) = X_1^2 + 2 X_2`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.1).
Catalogue: ht-def-witt-polynomials-2. -/
theorem bigWittPolynomial_two : bigWittPolynomial ℤ 2 = X 1 ^ 2 + 2 * X 2 := by
  show ∑ d ∈ Nat.divisors 2, C (d : ℤ) * X d.toPNat' ^ (2 / d) = X 1 ^ 2 + 2 * X 2
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  rw [Nat.prime_two.divisors, Finset.sum_pair (by decide)]
  simp [h1, h2]

/-- Test (classical big Witt addition): for `Φ = X + Y` the second polynomial is
`φ_2 = X_2 + Y_2 − X_1 Y_1`, which takes the value `1` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.2).
Catalogue: ht-con-ghost-component-construction-of-operations-on-witt-vectors. -/
theorem bigWittStructureRat_add_eval_two :
    eval (fun _ ↦ (1 : ℚ))
      (bigWittStructureRat (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 2) = 1 := by
  have key (Φ : MvPolynomial (Fin 2) ℚ) (m : ℕ+) : bigWittStructureRat Φ m =
      C (((m : ℕ) : ℚ)⁻¹) *
        (bind₁ (fun i ↦ rename (Prod.mk i) (bigWittPolynomial ℚ m)) Φ -
          ∑ d ∈ (m : ℕ).properDivisors,
            C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d)) := by
    conv_lhs => rw [bigWittStructureRat]
    congr 2
    exact Finset.sum_attach _
      (fun d : ℕ ↦ C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [bigWittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe, eval_rename,
    Function.comp_def]

/-- Test (classical big Witt multiplication): for `Φ = X Y` the second polynomial is
`φ_2 = X_1^2 Y_2 + X_2 Y_1^2 + 2 X_2 Y_2`, which takes the value `4` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.2).
Catalogue: ht-con-ghost-component-construction-of-operations-on-witt-vectors. -/
theorem bigWittStructureRat_mul_eval_two :
    eval (fun _ ↦ (1 : ℚ))
      (bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 2) = 4 := by
  have key (Φ : MvPolynomial (Fin 2) ℚ) (m : ℕ+) : bigWittStructureRat Φ m =
      C (((m : ℕ) : ℚ)⁻¹) *
        (bind₁ (fun i ↦ rename (Prod.mk i) (bigWittPolynomial ℚ m)) Φ -
          ∑ d ∈ (m : ℕ).properDivisors,
            C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d)) := by
    conv_lhs => rw [bigWittStructureRat]
    congr 2
    exact Finset.sum_attach _
      (fun d : ℕ ↦ C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [bigWittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe, eval_rename,
    Function.comp_def]

/-- For `G_m(X, Y) = X + Y − XY`, with logarithm `∑ X^n / n`, the Witt polynomials
`w_n^{G_m}` are the big Witt polynomials `w_n` (Hazewinkel (25.1.14)).
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.1)-(25.1.2).
Catalogue: ht-not-witt-polynomials. -/
theorem wittPolynomial_logGm (n : ℕ+) :
    (PowerSeries.mk fun i : ℕ ↦ (i : ℚ)⁻¹).wittPolynomial n = bigWittPolynomial ℚ n := by
  unfold PowerSeries.wittPolynomial bigWittPolynomial
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : ((n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
  simp only [PowerSeries.coeff_mk]
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,
    show ((n : ℕ) : ℚ) * (((n : ℕ) : ℚ) / d)⁻¹ = d by field_simp]

/-- Degenerate case: for the additive formal group law `X + Y`, with logarithm `X`, the Witt
polynomials are `w_n^F = n Z_n`.
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.1)-(25.1.2).
Catalogue: ht-not-witt-polynomials. -/
theorem wittPolynomial_logGa (n : ℕ+) :
    (PowerSeries.X : PowerSeries ℚ).wittPolynomial n = C ((n : ℕ) : ℚ) * X n := by
  unfold PowerSeries.wittPolynomial
  rw [Finset.sum_eq_single (n : ℕ)]
  · simp [PowerSeries.coeff_X, Nat.div_self n.pos, PNat.coe_toPNat']
  · intro d hd hne
    have h : (n : ℕ) / d ≠ 1 := fun h ↦
      hne (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hd) h)
    simp [PowerSeries.coeff_X, h]
  · intro h
    exact absurd (Nat.mem_divisors_self _ n.ne_zero) h

/-- Characterisation: `n · w_n^F` (the §15.3 normalisation) is the §25.1 Witt polynomial.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.1)-(15.3.2).
Catalogue: ht-def-generalized-witt-polynomials-associated-to-a-formal-group-la. -/
theorem C_mul_unscaledWittPolynomial {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ+) :
    C ((n : ℕ) : K) * f.unscaledWittPolynomial n = f.wittPolynomial n := by
  unfold PowerSeries.unscaledWittPolynomial PowerSeries.wittPolynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← mul_assoc, ← C_mul]

/-- For `G_m(X, Y) = X + Y − XY`, `n · w_n^{G_m}` is the big Witt polynomial `w_n`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.1)-(15.3.2).
Catalogue: ht-def-generalized-witt-polynomials-associated-to-a-formal-group-la. -/
theorem C_mul_unscaledWittPolynomial_logGm (n : ℕ+) :
    C ((n : ℕ) : ℚ) * (PowerSeries.mk fun i : ℕ ↦ (i : ℚ)⁻¹).unscaledWittPolynomial n =
      bigWittPolynomial ℚ n := by
  rw [C_mul_unscaledWittPolynomial, wittPolynomial_logGm]

/-- For `G_m(X, Y) = X + Y − XY` the second addition polynomial is the classical
`L_2 = x_2 + y_2 − x_1 y_1`, with value `1` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.4).
Catalogue: ht-def-witt-vector-addition-polynomials-associated-to-a-formal-grou. -/
theorem unscaledWittAdd_logGm_eval_two :
    eval (fun _ ↦ (1 : ℚ))
      ((PowerSeries.mk fun i : ℕ ↦ (i : ℚ)⁻¹).unscaledWittAdd 2) = 1 := by
  have key (f : PowerSeries ℚ) (m : ℕ+) : f.unscaledWittAdd m =
      rename (Prod.mk (0 : Fin 2)) (f.unscaledWittPolynomial m) +
        rename (Prod.mk (1 : Fin 2)) (f.unscaledWittPolynomial m) -
        ∑ d ∈ (m : ℕ).properDivisors,
          C (PowerSeries.coeff ((m : ℕ) / d) f) *
            f.unscaledWittAdd d.toPNat' ^ ((m : ℕ) / d) := by
    conv_lhs => rw [PowerSeries.unscaledWittAdd]
    congr 1
    exact Finset.sum_attach _ (fun d : ℕ ↦
      C (PowerSeries.coeff ((m : ℕ) / d) f) * f.unscaledWittAdd d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [PowerSeries.unscaledWittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe,
    eval_rename, Function.comp_def]

/-- Degenerate case: for the additive formal group law (logarithm `X`) Witt addition is
componentwise, `L_2 = x_2 + y_2`, with value `2` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.4).
Catalogue: ht-def-witt-vector-addition-polynomials-associated-to-a-formal-grou. -/
theorem unscaledWittAdd_logGa_eval_two :
    eval (fun _ ↦ (1 : ℚ)) ((PowerSeries.X : PowerSeries ℚ).unscaledWittAdd 2) = 2 := by
  have key (f : PowerSeries ℚ) (m : ℕ+) : f.unscaledWittAdd m =
      rename (Prod.mk (0 : Fin 2)) (f.unscaledWittPolynomial m) +
        rename (Prod.mk (1 : Fin 2)) (f.unscaledWittPolynomial m) -
        ∑ d ∈ (m : ℕ).properDivisors,
          C (PowerSeries.coeff ((m : ℕ) / d) f) *
            f.unscaledWittAdd d.toPNat' ^ ((m : ℕ) / d) := by
    conv_lhs => rw [PowerSeries.unscaledWittAdd]
    congr 1
    exact Finset.sum_attach _ (fun d : ℕ ↦
      C (PowerSeries.coeff ((m : ℕ) / d) f) * f.unscaledWittAdd d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [PowerSeries.unscaledWittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe,
    eval_rename, Function.comp_def, PowerSeries.coeff_X]

/-- For `G_m(X, Y) = X + Y − XY` the second `F`-typical addition polynomial is the
classical `Σ^2 = X_2 + Y_2 − X_1 Y_1`, with value `1` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.3).
Catalogue: ht-con-f-typical-witt-addition-polynomials. -/
theorem wittAdd_logGm_eval_two :
    eval (fun _ ↦ (1 : ℚ)) ((PowerSeries.mk fun i : ℕ ↦ (i : ℚ)⁻¹).wittAdd 2) = 1 := by
  have key (f : PowerSeries ℚ) (m : ℕ+) : f.wittAdd m =
      C (algebraMap ℚ ℚ ((m : ℕ) : ℚ)⁻¹) *
        (rename (Prod.mk (0 : Fin 2)) (f.wittPolynomial m) +
          rename (Prod.mk (1 : Fin 2)) (f.wittPolynomial m) -
          ∑ d ∈ (m : ℕ).properDivisors,
            C (((m : ℕ) : ℚ) * PowerSeries.coeff ((m : ℕ) / d) f) *
              f.wittAdd d.toPNat' ^ ((m : ℕ) / d)) := by
    conv_lhs => rw [PowerSeries.wittAdd]
    congr 2
    exact Finset.sum_attach _ (fun d : ℕ ↦
      C (((m : ℕ) : ℚ) * PowerSeries.coeff ((m : ℕ) / d) f) *
        f.wittAdd d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [PowerSeries.wittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe,
    eval_rename, Function.comp_def]

/-- Degenerate case: for the additive formal group law (logarithm `X`) the `F`-typical addition is
componentwise, `Σ^2 = X_2 + Y_2`, with value `2` at all-ones.
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.3).
Catalogue: ht-con-f-typical-witt-addition-polynomials. -/
theorem wittAdd_logGa_eval_two :
    eval (fun _ ↦ (1 : ℚ)) ((PowerSeries.X : PowerSeries ℚ).wittAdd 2) = 2 := by
  have key (f : PowerSeries ℚ) (m : ℕ+) : f.wittAdd m =
      C (algebraMap ℚ ℚ ((m : ℕ) : ℚ)⁻¹) *
        (rename (Prod.mk (0 : Fin 2)) (f.wittPolynomial m) +
          rename (Prod.mk (1 : Fin 2)) (f.wittPolynomial m) -
          ∑ d ∈ (m : ℕ).properDivisors,
            C (((m : ℕ) : ℚ) * PowerSeries.coeff ((m : ℕ) / d) f) *
              f.wittAdd d.toPNat' ^ ((m : ℕ) / d)) := by
    conv_lhs => rw [PowerSeries.wittAdd]
    congr 2
    exact Finset.sum_attach _ (fun d : ℕ ↦
      C (((m : ℕ) : ℚ) * PowerSeries.coeff ((m : ℕ) / d) f) *
        f.wittAdd d.toPNat' ^ ((m : ℕ) / d))
  rw [key]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton]
  rw [key]
  norm_num [PowerSeries.wittPolynomial, Nat.prime_two.divisors, Nat.toPNat'_coe,
    eval_rename, Function.comp_def, PowerSeries.coeff_X]
