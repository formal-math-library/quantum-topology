import Canon.RingTheory.UniqueFactorizationDomain.Elementary
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

variable {α : Type*}

section IsCommonMultiple

/-- `X(X - 1)(X + 1)` is a common multiple of `X² - 1` and `X² - X` in `ℚ[X]`.
Catalogue: nt-def-common-multiple-2. -/
theorem isCommonMultiple_X_sq_sub_one_X_sq_sub_X :
    IsCommonMultiple (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X) (X * (X - 1) * (X + 1)) :=
  ⟨⟨X, by ring⟩, ⟨X + 1, by ring⟩⟩

/-- `X² - 1` is not a common multiple of `X² - 1` and `X² - X` in `ℚ[X]` (`X² - X` vanishes at `0`,
`X² - 1` does not).
Catalogue: nt-def-common-multiple-2. -/
theorem not_isCommonMultiple_X_sq_sub_one :
    ¬ IsCommonMultiple (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X) (X ^ 2 - 1) := by
  rintro ⟨-, c, hc⟩
  have h := congrArg (eval 0) hc
  simp at h

/-- Zero is a common multiple of any two elements.
Catalogue: nt-def-common-multiple-2. -/
theorem isCommonMultiple_zero [CommMonoidWithZero α] (a b : α) : IsCommonMultiple a b 0 :=
  ⟨dvd_zero a, dvd_zero b⟩

end IsCommonMultiple

section IsLeastCommonMultiple

/-- In a `GCDMonoid`, Mathlib's `lcm a b` is a least common multiple of the family `(a, b)`.
Catalogue: nt-def-least-common-multiple-2. -/
theorem isLeastCommonMultiple_lcm [CommMonoidWithZero α] [GCDMonoid α] (a b : α) :
    IsLeastCommonMultiple ![a, b] (lcm a b) := by
  refine ⟨fun i => ?_, fun n h => lcm_dvd (h 0) (h 1)⟩
  fin_cases i
  · exact dvd_lcm_left a b
  · exact dvd_lcm_right a b

/-- `-12` is a least common multiple of `4` and `6` in `ℤ`: least common multiples are determined
only up to associates, not normalised.
Catalogue: nt-def-least-common-multiple-2. -/
theorem isLeastCommonMultiple_four_six_neg_twelve :
    IsLeastCommonMultiple ![(4 : ℤ), 6] (-12) := by
  refine ⟨fun i => ?_, fun n h => ?_⟩
  · fin_cases i
    · exact ⟨-3, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
  · have h0 : (4 : ℤ) ∣ n := h 0
    have h1 : (6 : ℤ) ∣ n := h 1
    rw [Int.neg_dvd]
    omega

/-- `24` is a common multiple of `4` and `6` in `ℤ` but not a least one (it does not divide `12`).
Catalogue: nt-def-least-common-multiple-2. -/
theorem not_isLeastCommonMultiple_four_six_twentyFour :
    ¬ IsLeastCommonMultiple ![(4 : ℤ), 6] 24 := by
  intro h
  have h12 : (24 : ℤ) ∣ 12 := h.2 12 fun i => by
    fin_cases i
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  omega

/-- The least common multiples of the empty family are exactly the units.
Catalogue: nt-def-least-common-multiple-2. -/
theorem isLeastCommonMultiple_elim0_iff [CommMonoid α] (m : α) :
    IsLeastCommonMultiple (Fin.elim0 : Fin 0 → α) m ↔ IsUnit m :=
  ⟨fun h => isUnit_iff_dvd_one.mpr (h.2 1 fun i => i.elim0),
    fun hu => ⟨fun i => i.elim0, fun _ _ => hu.dvd⟩⟩

end IsLeastCommonMultiple

section RungOne

/-- In `ℤ`, `2` and `-2` are associates, and so are `3` and `-3` (via the unit `-1`).
Catalogue: nt-def-associated-elements. -/
theorem associated_two_neg_two_and_three_neg_three :
    Associated (2 : ℤ) (-2) ∧ Associated (3 : ℤ) (-3) :=
  ⟨⟨-1, by simp⟩, ⟨-1, by simp⟩⟩

/-- No element of `ℤ[√-3]` has norm `2`: `a² + 3b² = 2` has no integer solution.
Catalogue: nt-def-unique-factorization-domain. -/
theorem zsqrtd_neg_three_norm_ne_two (x : ℤ√(-3)) : x.norm ≠ 2 := by
  obtain ⟨a, b⟩ := x
  intro hx
  rw [Zsqrtd.norm_def] at hx
  simp only at hx
  have h1 : b ≤ 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b - 1)]
  have h2 : 0 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b + 1)]
  have h3 : b = 0 := le_antisymm h1 h2
  subst h3
  have h4 : a ≤ 1 := by nlinarith [mul_self_nonneg (a - 2)]
  have h5 : -1 ≤ a := by nlinarith [mul_self_nonneg (a + 2)]
  interval_cases a <;> norm_num at hx

/-- `ℤ` is a unique factorization domain and `ℤ[√-3]` is not: `2` is irreducible in `ℤ[√-3]` but
not prime, since it divides `(1 + √-3)(1 - √-3) = 4` and neither factor.
Catalogue: nt-def-unique-factorization-domain. -/
theorem uniqueFactorizationMonoid_int_and_not_zsqrtd_neg_three :
    UniqueFactorizationMonoid ℤ ∧ ¬ UniqueFactorizationMonoid (ℤ√(-3)) := by
  refine ⟨inferInstance, fun _ => ?_⟩
  have hd : (-3 : ℤ) ≤ 0 := by norm_num
  have hirr : Irreducible (2 : ℤ√(-3)) := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h := (Zsqrtd.norm_eq_one_iff' hd 2).mpr hu
      rw [Zsqrtd.norm_def] at h
      norm_num at h
    · have hn := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_def] at hn
      norm_num at hn
      rw [← Zsqrtd.norm_eq_one_iff' hd a, ← Zsqrtd.norm_eq_one_iff' hd b]
      have ha := Zsqrtd.norm_nonneg hd a
      have hb := Zsqrtd.norm_nonneg hd b
      have hna := zsqrtd_neg_three_norm_ne_two a
      have hnb := zsqrtd_neg_three_norm_ne_two b
      generalize a.norm = x at *
      generalize b.norm = y at *
      have hy : 0 < y := by
        rcases hb.lt_or_eq with hy | hy
        · exact hy
        · subst hy; norm_num at hn
      have hx : x ≤ 4 := by nlinarith
      interval_cases x <;> omega
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : (2 : ℤ√(-3)) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ := ⟨2, by ext <;> norm_num⟩
  rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h := congrArg Zsqrtd.re hc
    simp at h
    omega
  · have h := congrArg Zsqrtd.re hc
    simp at h
    omega

/-- `ℤ` and `F[X]` (`F` a field) are principal ideal domains, as Euclidean domains.
Catalogue: nt-def-principal-ideal-domain. -/
theorem isPrincipalIdealDomain_int_and_polynomial (F : Type*) [Field F] :
    (IsDomain ℤ ∧ IsPrincipalIdealRing ℤ) ∧ (IsDomain F[X] ∧ IsPrincipalIdealRing F[X]) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- `lcm(X² - 1, X² - X) = X(X - 1)(X + 1)` in `ℚ[X]` (Mathlib's normalised, i.e. monic, `lcm`).
Catalogue: nt-def-least-common-multiple-3. -/
theorem lcm_X_sq_sub_one_X_sq_sub_X :
    lcm (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X) = X * (X - 1) * (X + 1) := by
  have hm : (X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
  have hg : gcd (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X) = X - 1 := by
    refine dvd_antisymm_of_normalize_eq (normalize_gcd _ _) hm.normalize_eq_self ?_ ?_
    · have h := dvd_sub (gcd_dvd_left (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X)) (gcd_dvd_right _ _)
      rwa [show (X ^ 2 - 1 : ℚ[X]) - (X ^ 2 - X) = X - 1 by ring] at h
    · exact dvd_gcd ⟨X + 1, by ring⟩ ⟨X, by ring⟩
  have hmon : (X * (X - 1) * (X + 1) : ℚ[X]).Monic := by
    simpa using (monic_X.mul (monic_X_sub_C (1 : ℚ))).mul (monic_X_add_C (1 : ℚ))
  have h := gcd_mul_lcm (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - X)
  rw [hg, show (X ^ 2 - 1 : ℚ[X]) * (X ^ 2 - X) = (X - 1) * (X * (X - 1) * (X + 1)) by ring] at h
  exact (h.of_mul_left (Associated.refl _) hm.ne_zero).eq_of_normalized (normalize_lcm _ _)
    hmon.normalize_eq_self

/-- `gcd(X(X - 1), X(X - 2), X(X - 3)) = X` in `ℚ[X]`.
Catalogue: nt-def-greatest-common-divisor-and-least-common-multiple-of-several. -/
theorem finsetGcd_X_mul_X_sub_one_two_three :
    (Finset.univ : Finset (Fin 3)).gcd
      (![X * (X - 1), X * (X - 2), X * (X - 3)] : Fin 3 → ℚ[X]) = X := by
  refine dvd_antisymm_of_normalize_eq Finset.normalize_gcd X_eq_normalize.symm ?_ ?_
  · have h0 := Finset.gcd_dvd
      (f := (![X * (X - 1), X * (X - 2), X * (X - 3)] : Fin 3 → ℚ[X])) (Finset.mem_univ 0)
    have h1 := Finset.gcd_dvd
      (f := (![X * (X - 1), X * (X - 2), X * (X - 3)] : Fin 3 → ℚ[X])) (Finset.mem_univ 1)
    have h := dvd_sub h0 h1
    rwa [show (![X * (X - 1), X * (X - 2), X * (X - 3)] : Fin 3 → ℚ[X]) 0 -
      (![X * (X - 1), X * (X - 2), X * (X - 3)] : Fin 3 → ℚ[X]) 1 = X by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring] at h
  · exact Finset.dvd_gcd fun i _ => by fin_cases i <;> exact dvd_mul_right _ _

end RungOne

/-- In `ℤ`, `2` divides `4`, but `2` and `4` are not associates: no unit `u` of `ℤ` (that is,
`u = 1` or `u = -1`) has `2 * u = 4`.
Catalogue: nt-def-associated-elements. -/
theorem two_dvd_four_and_not_associated_two_four :
    (2 : ℤ) ∣ 4 ∧ ¬ Associated (2 : ℤ) 4 := by
  refine ⟨⟨2, by norm_num⟩, ?_⟩
  rintro ⟨u, hu⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at hu

/-- In a principal ideal domain `D`, any two elements `a, b` have a common divisor of the form
`a x + b y`: a generator `d` of the ideal `(a, b)`.
Catalogue: nt-def-principal-ideal-domain. -/
theorem exists_dvd_dvd_eq_mul_add_mul_of_isPrincipalIdealRing (D : Type*) [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] (a b : D) :
    ∃ d x y : D, d ∣ a ∧ d ∣ b ∧ a * x + b * y = d := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set D))).principal
  have hd' : Ideal.span ({a, b} : Set D) = Ideal.span {d} := hd
  have ha : a ∈ Ideal.span ({d} : Set D) := by
    rw [← hd']
    exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({d} : Set D) := by
    rw [← hd']
    exact Ideal.subset_span (by simp)
  have hdm : d ∈ Ideal.span ({a, b} : Set D) := by
    rw [hd']
    exact Ideal.mem_span_singleton_self d
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hdm
  refine ⟨d, x, y, Ideal.mem_span_singleton.mp ha, Ideal.mem_span_singleton.mp hb, ?_⟩
  rw [← hxy]
  ring

/-- `ℤ[X]` is a Noetherian unique factorization domain but not a principal ideal domain: were it
one, `ℤ` would be a field, and `2` has no inverse in `ℤ`.
Catalogue: nt-def-principal-ideal-domain. -/
theorem int_polynomial_noetherian_ufd_not_isPrincipalIdealRing :
    IsNoetherianRing ℤ[X] ∧ UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X] := by
  refine ⟨Polynomial.isNoetherianRing, inferInstance, fun _ => ?_⟩
  obtain ⟨b, hb⟩ := (Ideal.IsField.of_isPrincipalIdealRing_polynomial (R := ℤ)).mul_inv_cancel
    (two_ne_zero : (2 : ℤ) ≠ 0)
  omega

/-- `lcm(2X², 3X) = X²` in `ℚ[X]`: Mathlib's `lcm` of two polynomials is the monic one, not an
associate such as `2X²` or `6X²`.
Catalogue: nt-def-least-common-multiple-3. -/
theorem lcm_C_two_mul_X_sq_C_three_mul_X :
    lcm (C 2 * X ^ 2 : ℚ[X]) (C 3 * X) = X ^ 2 := by
  have hu2 : IsUnit (C 2 : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hu3 : IsUnit (C 3 : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr three_ne_zero)
  have hX : (X : ℚ[X]) ∣ X ^ 2 := dvd_pow_self X two_ne_zero
  refine dvd_antisymm_of_normalize_eq (normalize_lcm _ _) (monic_X_pow 2).normalize_eq_self ?_ ?_
  · exact lcm_dvd (hu2.mul_left_dvd.mpr dvd_rfl) (hu3.mul_left_dvd.mpr hX)
  · exact (dvd_mul_left (X ^ 2) (C 2)).trans (dvd_lcm_left _ _)

/-- `lcm(2X, X², 3X) = X²` in `ℚ[X]` (`Finset.lcm` over `Fin 3`): the monic least common multiple;
it is neither the product `6X⁴` nor the `gcd` `X`.
Catalogue: nt-def-greatest-common-divisor-and-least-common-multiple-of-several. -/
theorem finsetLcm_C_two_mul_X_X_sq_C_three_mul_X :
    (Finset.univ : Finset (Fin 3)).lcm (![C 2 * X, X ^ 2, C 3 * X] : Fin 3 → ℚ[X]) = X ^ 2 := by
  have hu2 : IsUnit (C 2 : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hu3 : IsUnit (C 3 : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr three_ne_zero)
  have hX : (X : ℚ[X]) ∣ X ^ 2 := dvd_pow_self X two_ne_zero
  refine dvd_antisymm_of_normalize_eq Finset.normalize_lcm (monic_X_pow 2).normalize_eq_self ?_ ?_
  · exact Finset.lcm_dvd fun i _ => by
      fin_cases i
      · exact hu2.mul_left_dvd.mpr hX
      · exact dvd_rfl
      · exact hu3.mul_left_dvd.mpr hX
  · have h1 := Finset.dvd_lcm
      (f := (![C 2 * X, X ^ 2, C 3 * X] : Fin 3 → ℚ[X])) (Finset.mem_univ 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact h1

/-- `ℤ[X]` is a unique factorization domain (Mathlib's `Polynomial.uniqueFactorizationMonoid`) but
not a principal ideal domain: a domain whose polynomial ring is principal is a field, and `ℤ` is
not. So a unique factorization domain need not be a principal ideal domain.
Catalogue: nt-def-unique-factorization-domain. -/
theorem uniqueFactorizationMonoid_int_polynomial_and_not_isPrincipalIdealRing :
    UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X] := by
  refine ⟨inferInstance, fun h => ?_⟩
  exact Int.not_isField (Ideal.IsField.of_isPrincipalIdealRing_polynomial (R := ℤ))
