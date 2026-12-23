/-
Tests for the relation of the AJ conjecture.
-/
import Canon.Lemmas.Links3.QHolonomic.PowerRecurrence
import Canon.Lemmas.QHolonomic.AJChoices
import Canon.Lemmas.QHolonomic.IntegralRecurrence
import Canon.Published3.QHolonomic.AJPair
import Canon.QHolonomic.AJProperty

/-!
# Tests for `Canon.Published3.QHolonomic.AJPair`

The relation does not depend on the recurrence polynomial, and a factor in `M` alone does not change
it.  The function of the unknot forms an AJ pair with `L - 1`, and that of the right-handed trefoil
with `(L - 1) (L M⁶ + 1)`, but not with `L - 1` or with the polynomial of the left-handed trefoil. 
The right-handed trefoil satisfies the conjecture with its A-polynomial, and so does every knot that
has the AJ property `QHolonomic.HasAJProperty`. -/

namespace Published3.AJPairSanity

open Polynomial QHolonomic
open scoped LaurentPolynomial Manifold

/-- Property. Every recurrence polynomial of the function decides the relation. -/
theorem isAJPair_iff {J : ℤ → ℤ[T;T⁻¹]} {A : ℂ[X][X]} {α : ℤ[T;T⁻¹][X][X]}
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) :
    IsAJPair J A ↔ IsMEssentiallyEqual
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)))) A := by
  refine ⟨?_, fun h => ⟨α, hα, h⟩⟩
  rintro ⟨β, hβ, a, b, ha, hb, h⟩
  obtain ⟨u, rfl⟩ := hα.exists_unit_mul_int hβ
  refine ⟨a * C (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) (u : ℤ[T;T⁻¹])), b,
    mul_ne_zero ha (C_ne_zero.2 (u.isUnit.map _).ne_zero), hb, ?_⟩
  rw [← h, C_mul, mul_assoc, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C]

/-- Property. A factor that depends on `M` only does not change the relation. -/
theorem isAJPair_C_mul {J : ℤ → ℤ[T;T⁻¹]} {A : ℂ[X][X]} {c : ℂ[X]} (hc : c ≠ 0) :
    IsAJPair J (C c * A) ↔ IsAJPair J A := by
  constructor
  · rintro ⟨α, hα, a, b, ha, hb, h⟩
    exact ⟨α, hα, a, b * c, ha, mul_ne_zero hb hc, by rw [h, C_mul, mul_assoc]⟩
  · rintro ⟨α, hα, a, b, ha, hb, h⟩
    exact ⟨α, hα, c * a, b, mul_ne_zero hc ha, hb, by rw [C_mul, mul_assoc, h]; ring⟩

/-- Example. The function `n ↦ tⁿ` has the recurrence polynomial `L - t`, and it forms an AJ pair
with `L + 1`. -/
theorem isAJPair_T : IsAJPair LaurentPolynomial.T (X + 1) := by
  have hs := IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := ℤ) 1)
  have h := isRecurrencePolynomial_zpow _ fun k => laurent_zpow_eq_one (k := k) _ hs
  rw [funext (laurent_val_zpow _ hs), hs] at h
  refine ⟨_, h, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
  simp [LaurentPolynomial.eval₂_T]

/-- Example. The coloured Jones function of the unknot, `n ↦ [n]`, forms an AJ pair with `L - 1`. -/
theorem isAJPair_unknot :
    IsAJPair (QuantumGroup.qInt ((LaurentPolynomial.isUnit_T 1).unit ^ 2)) (X - 1) := by
  have hs := IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := ℤ) 1)
  have ht := fun k => laurent_zpow_eq_one (k := k) _ hs
  have hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (unknotSeq _)
      (unknotPoly _) :=
    (isRecurrencePolynomial_iff_generatesRecurrence _ _ _).2
      ⟨(generatesRecurrence_iff_span_ofPolynomial _ _ _).2 (span_unknotPoly _ ht),
        unknotPoly_isPrimitive _ (fun h => by have := ht 4 (by exact_mod_cast h); omega),
        fun β hβ => natDegree_le_of_span_eq _ (unknotPoly_coeff_zero_ne_zero _)
          ((span_unknotPoly _ ht).trans
            ((generatesRecurrence_iff_span_ofPolynomial _ _ β).1 hβ).symm)⟩
  refine ⟨_, hα, 1, X ^ 2 - 1, one_ne_zero, ?_, ?_⟩
  · simpa using X_pow_sub_C_ne_zero (R := ℂ) two_pos 1
  · rw [C_1, one_mul, unknotPoly_map_of_mul_self_eq_one]
    rw [hs, LaurentPolynomial.eval₂_T, zpow_one]
    simp

/-- Example. The coloured Jones function of the closed braid of `σ₀³`, the right-handed trefoil,
forms an AJ pair with `(L - 1) (L M⁶ + 1)`. -/
theorem isAJPair_trefoil :
    IsAJPair (ColoredJones.wordFunction ℤ 2 [(0, true), (0, true), (0, true)])
      ((X - 1) * (C (X ^ 6) * X + 1)) := by
  rw [ColoredJones.wordFunction_rightTrefoil _ (IsUnit.unit_spec (LaurentPolynomial.isUnit_T 1))]
  exact ⟨_, isRecurrencePolynomial_trefoilSeq _ (IsUnit.unit_spec _),
    isMEssentiallyEqual_map_trefoilPoly _ _ (by
      rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]; simp)⟩

/-- Property. Two polynomials that form an AJ pair with the same function are equal up to factors in
`M`. -/
theorem exists_C_mul_eq_C_mul {J : ℤ → ℤ[T;T⁻¹]} {A B : ℂ[X][X]} (hA : IsAJPair J A)
    (hB : IsAJPair J B) : ∃ a b : ℂ[X], a ≠ 0 ∧ b ≠ 0 ∧ C a * A = C b * B := by
  obtain ⟨α, hα, a, b, ha, hb, h⟩ := hA
  obtain ⟨c, d, hc, hd, h'⟩ := (isAJPair_iff hα).1 hB
  refine ⟨c * b, a * d, mul_ne_zero hc hb, mul_ne_zero ha hd, ?_⟩
  rw [C_mul, C_mul, mul_assoc, mul_assoc, ← h, ← h']
  ring

/-- Failure. The function of the right-handed trefoil does not form an AJ pair with `L - 1`, nor
with the polynomial `(L - 1) (L + M⁶)` of the left-handed trefoil. -/
theorem not_isAJPair_trefoil :
    ¬ IsAJPair (ColoredJones.wordFunction ℤ 2 [(0, true), (0, true), (0, true)]) (X - 1) ∧
    ¬ IsAJPair (ColoredJones.wordFunction ℤ 2 [(0, true), (0, true), (0, true)])
      ((X - 1) * (X + C (X ^ 6))) := by
  have h1 : (X - 1 : ℂ[X][X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ[X])
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, h⟩ := exists_C_mul_eq_C_mul isAJPair_trefoil h
    have h2 : C a * (C (X ^ 6) * X + 1) = C b := mul_left_cancel₀ h1 (by linear_combination h)
    have h3 := congrArg (fun p => coeff p 1) h2
    simp only [mul_add, mul_one, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, add_zero] at h3
    exact mul_ne_zero ha (pow_ne_zero 6 X_ne_zero) h3
  · intro h
    obtain ⟨a, b, ha, hb, h⟩ := exists_C_mul_eq_C_mul isAJPair_trefoil h
    have h2 : C a * (C (X ^ 6) * X + 1) = C b * (X + C (X ^ 6)) :=
      mul_left_cancel₀ h1 (by linear_combination h)
    have h3 := congrArg (fun p => coeff p 1) h2
    have h4 := congrArg (fun p => coeff p 0) h2
    simp only [mul_add, mul_one, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, coeff_X_zero,
      coeff_C_zero, mul_zero, add_zero, zero_add] at h3 h4
    have h5 : a * (X ^ 12 - 1) = 0 := by linear_combination X ^ 6 * h3 - h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact ha h6
    · exact X_pow_sub_C_ne_zero (R := ℂ) (n := 12) (by norm_num) 1 (by simpa using h6)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Example. A right-handed trefoil satisfies the AJ conjecture with the A-polynomial
`(L - 1) (L M⁶ + 1)`. -/
theorem hasAJPropertyWith_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere) :
    HasAJPropertyWith K
      ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1)) := by
  refine ⟨isAPolynomial_of_isotopicB_rightTrefoil hK, _,
    ColoredJones.isJonesFunction_wordFunction hK isClosure_rightTrefoil_word, ?_⟩
  rw [aeval_rightTrefoil]
  exact isAJPair_trefoil

/-- Failure. It does not satisfy the conjecture with `L - 1`, the A-polynomial of the unknot. -/
theorem not_hasAJPropertyWith_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere) :
    ¬ HasAJPropertyWith K (MvPolynomial.X 0 - 1) := by
  rintro ⟨-, J, hJ, h⟩
  obtain rfl := hJ.eq (ColoredJones.isJonesFunction_wordFunction hK isClosure_rightTrefoil_word)
  exact not_isAJPair_trefoil.1 (by simpa using h)

/-- Property. The polynomial is determined by the knot up to its sign. -/
theorem eq_or_eq_neg {A B : MvPolynomial (Fin 2) ℤ} (hA : HasAJPropertyWith K A)
    (hB : HasAJPropertyWith K B) : B = A ∨ B = -A :=
  hA.1.eq_or_eq_neg hB.1

/-- The value at `-1` of an integer Laurent polynomial, as a complex number. -/
theorem eval₂_complex (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1) p =
      algebraMap ℚ ℂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, map_mul]
    congr 1
    rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]

/-- A knot with the AJ property satisfies the AJ conjecture with each of its A-polynomials. -/
theorem hasAJPropertyWith_of_hasAJProperty (h : HasAJProperty K) {A : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial K A) : HasAJPropertyWith K A := by
  obtain ⟨J, α, A₀, f, hJ, hα, hA', hf, e⟩ := h
  have h1 := congrArg (Polynomial.map (mapRingHom (algebraMap ℚ ℂ))) e
  have h2 : (mapRingHom (algebraMap ℚ ℂ)).comp
      (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
      mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)) := by
    rw [mapRingHom_comp]
    exact congrArg _ (RingHom.ext fun p => (eval₂_complex p).symm)
  have h3 : (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]).map (mapRingHom (algebraMap ℚ ℂ)) =
      (MvPolynomial.aeval ![X, C X] A₀ : ℂ[X][X]) := by
    clear e hA' h1
    induction A₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, hp, map_mul]
      congr 1
      fin_cases i <;> simp
  rw [Polynomial.map_map, h2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, h3] at h1
  have hf' : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf
  have h4 : IsAJPair J (MvPolynomial.aeval ![X, C X] ((MvPolynomial.X 0 - 1) * A₀)) :=
    ⟨α, hα, 1, _, one_ne_zero, hf', by
      rw [h1, aeval_X_sub_one_mul]
      simp [mul_assoc]⟩
  refine ⟨hA, J, hJ, ?_⟩
  rcases hA'.eq_or_eq_neg hA with rfl | rfl
  · exact h4
  · rw [map_neg]
    refine (isAJPair_C_mul (c := -1) (neg_ne_zero.2 one_ne_zero)).1 ?_
    convert h4 using 1
    rw [C_neg, C_1]
    ring

end Published3.AJPairSanity
