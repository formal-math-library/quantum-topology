/-
Tests for torsion coefficients.
-/
import Canon.Alexander.Normalized
import Canon.Published2.LensSpaceCorrection.Torsion
import Mathlib.Tactic.LinearCombination

/-!
# Tests for torsion coefficients

The torsion coefficients of the trefoil are `1` at zero and `0` elsewhere. They are even in the
index and vanish from the degree of the polynomial on. Those of any knot determine its Alexander
polynomial.
-/

namespace Published2.LensSpaceCorrection.TorsionSanity

open LaurentPolynomial

variable (Δ : ℤ[T;T⁻¹]) (i : ℤ)

/-- Value. The sum over all degrees `x`, with the weight `max (x - |i|) 0`. -/
theorem torsionCoefficient_eq_sum :
    torsionCoefficient Δ i = Δ.coeff.sum fun x a => max (x - |i|) 0 * a := by
  let f : ℤ → ℤ := fun x => max (x - |i|) 0 * Δ.coeff x
  have hg : Function.Injective fun j : ℕ => |i| + (j : ℤ) := fun a b h => by simpa using h
  calc torsionCoefficient Δ i = ∑ᶠ j : ℕ, f (|i| + j) := finsum_congr fun j => by simp [f]
    _ = ∑ᶠ x ∈ Set.range fun j : ℕ => |i| + (j : ℤ), f x := (finsum_mem_range hg).symm
    _ = ∑ x ∈ Δ.coeff.support, f x := by
      refine finsum_mem_eq_sum_of_inter_support_eq f (Set.ext fun x => and_congr_left fun hx => ?_)
      have h1 := right_ne_zero_of_mul hx
      have h2 : |i| < x := by
        by_contra h
        exact left_ne_zero_of_mul hx (max_eq_right (by omega))
      exact ⟨fun _ => by simpa using h1, fun _ => ⟨(x - |i|).toNat, by simp; omega⟩⟩

/-- Property. The torsion coefficients are even in the index. -/
theorem torsionCoefficient_neg : torsionCoefficient Δ (-i) = torsionCoefficient Δ i := by
  rw [torsionCoefficient, torsionCoefficient, abs_neg]

/-- Property. The torsion coefficients vanish from the degree of the polynomial on. -/
theorem torsionCoefficient_eq_zero (h : ∀ j, |i| < j → Δ.coeff j = 0) :
    torsionCoefficient Δ i = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rcases j.eq_zero_or_pos with rfl | hj
  · simp
  · rw [h _ (by omega), mul_zero]

/-- Property. The torsion coefficients are additive. -/
theorem torsionCoefficient_add (Δ' : ℤ[T;T⁻¹]) :
    torsionCoefficient (Δ + Δ') i = torsionCoefficient Δ i + torsionCoefficient Δ' i := by
  simp only [torsionCoefficient_eq_sum]
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

/-- Value. A monomial. -/
theorem torsionCoefficient_C_mul_T (a n : ℤ) :
    torsionCoefficient (C a * T n) i = max (n - |i|) 0 * a := by
  rw [torsionCoefficient_eq_sum, ← single_eq_C_mul_T]
  exact Finsupp.sum_single_index (by simp)

/-- Value. The unknot, with Alexander polynomial `1`. -/
theorem torsionCoefficient_one : torsionCoefficient 1 i = 0 := by
  have := torsionCoefficient_C_mul_T i 1 0
  simpa using this

/-- Example. The trefoil, with Alexander polynomial `T - 1 + T⁻¹`. -/
theorem torsionCoefficient_trefoil :
    torsionCoefficient (T 1 - 1 + T (-1)) i = if i = 0 then 1 else 0 := by
  have e : (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = C 1 * T 1 + C (-1) * T 0 + C 1 * T (-1) := by
    simp [sub_eq_add_neg]
  rw [e]
  simp only [torsionCoefficient_add, torsionCoefficient_C_mul_T]
  have := abs_nonneg i
  split_ifs with h
  · simp [h]
  · have := abs_pos.2 h
    omega

/-- Example. The torus knot `T(3, 4)`, with Alexander polynomial `T³ - T² + 1 - T⁻² + T⁻³`. -/
theorem torsionCoefficient_torusKnot :
    torsionCoefficient (T 3 - T 2 + 1 - T (-2) + T (-3)) i = if |i| ≤ 2 then 1 else 0 := by
  have e : (T 3 - T 2 + 1 - T (-2) + T (-3) : ℤ[T;T⁻¹]) =
      C 1 * T 3 + C (-1) * T 2 + C 1 * T 0 + C (-1) * T (-2) + C 1 * T (-3) := by
    simp [sub_eq_add_neg]
  rw [e]
  simp only [torsionCoefficient_add, torsionCoefficient_C_mul_T]
  have := abs_nonneg i
  split_ifs with h <;> omega

/-- Property. The second differences of the torsion coefficients are the coefficients of the
polynomial in positive degrees. -/
theorem torsionCoefficient_second_difference {i : ℤ} (hi : 0 < i) :
    torsionCoefficient Δ (i - 1) - 2 * torsionCoefficient Δ i + torsionCoefficient Δ (i + 1) =
      Δ.coeff i := by
  induction Δ using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [torsionCoefficient_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    linarith
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, single_eq_C_mul_T]
    simp only [torsionCoefficient_C_mul_T, abs_of_pos hi, abs_of_nonneg (by omega : 0 ≤ i - 1),
      abs_of_pos (by omega : 0 < i + 1)]
    split_ifs with h
    · have : max (n - (i - 1)) 0 - 2 * max (n - i) 0 + max (n - (i + 1)) 0 = 1 := by omega
      linear_combination a * this
    · have : max (n - (i - 1)) 0 - 2 * max (n - i) 0 + max (n - (i + 1)) 0 = 0 := by omega
      linear_combination a * this

/-- Property. The coefficient in degree zero of a normalised Alexander polynomial. -/
theorem torsionCoefficient_zero_sub_one (h : Alexander.IsConwayNormalized Δ) :
    2 * (torsionCoefficient Δ 1 - torsionCoefficient Δ 0) = Δ.coeff 0 - 1 := by
  have key : ∀ Δ : ℤ[T;T⁻¹], torsionCoefficient Δ 1 - torsionCoefficient Δ 0 +
      (torsionCoefficient (invert Δ) 1 - torsionCoefficient (invert Δ) 0) =
        Δ.coeff 0 - eval₂ (RingHom.id ℤ) 1 Δ := fun Δ => by
    induction Δ using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [torsionCoefficient_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      linarith
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, map_mul, invert_C, invert_T, ← single_eq_C_mul_T a n,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, single_eq_C_mul_T]
      simp only [torsionCoefficient_C_mul_T, abs_one, abs_zero, one_zpow, Units.val_one, mul_one,
        RingHom.id_apply]
      split_ifs with h
      · simp [h]
      · have : max (n - 1) 0 - max (n - 0) 0 + (max (-n - 1) 0 - max (-n - 0) 0) = -1 := by omega
        linear_combination a * this
  have := key Δ
  rw [h.1, h.2] at this
  linarith

/-- Property. The torsion coefficients determine a normalised Alexander polynomial. -/
theorem eq_of_torsionCoefficient_eq {Δ Δ' : ℤ[T;T⁻¹]} (h : Alexander.IsConwayNormalized Δ)
    (h' : Alexander.IsConwayNormalized Δ')
    (ht : ∀ i, torsionCoefficient Δ i = torsionCoefficient Δ' i) : Δ = Δ' := by
  have hpos : ∀ i, 0 < i → Δ.coeff i = Δ'.coeff i := fun i hi => by
    rw [← torsionCoefficient_second_difference Δ hi, ← torsionCoefficient_second_difference Δ' hi,
      ht, ht, ht]
  ext i
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [← h.1, ← h'.1, invert_apply, invert_apply, hpos _ (neg_pos.2 hi)]
  · have h1 := torsionCoefficient_zero_sub_one Δ h
    have h2 := torsionCoefficient_zero_sub_one Δ' h'
    rw [ht, ht] at h1
    omega
  · exact hpos i hi

end Published2.LensSpaceCorrection.TorsionSanity
