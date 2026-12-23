/-
Tests for the groups, longitudes and Riley polynomials of the twist knots.
-/
import Canon.Lemmas.Links3.CharacterVariety.TwistKnot
import Canon.Published2.FigureEightGroup
import Canon.Published3.CharacterVariety.RileyPolynomial.Sanity
import Canon.Published3.CharacterVariety.TwistKnot

/-!
# Tests for the twist knots

* Without twists the group is infinite cyclic; for `n = -1` it has the relation `a b a = b a b` of
  the trefoil.
* The longitude commutes with the meridian `a` and is trivial in every commutative quotient. For the
  trefoil it is `(a b a)² a⁻⁶`; for the figure-eight knot its eigenvalues are those of the source.
* The Riley polynomial vanishes exactly when Riley's matrices satisfy the relation, and is that of
  the word `wⁿ`. Its values for the unknot, the trefoil, the figure-eight knot and the knot `5_2`.
-/

namespace Published3.TwistKnot

open Matrix Published2.RileyForm

variable {R : Type*} [CommRing R]

/-- Value. The twist knot without twists is the unknot, with the group `ℤ`. -/
theorem knotGroup_zero : Nonempty (KnotGroup 0 ≃* Multiplicative ℤ) := by
  obtain ⟨f, hfa, hfb⟩ :=
    (exists_hom_iff (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)) 0).2 (by simp [word])
  have hab : a 0 = b 0 := by
    simpa using knotGroup_relation 0
  refine ⟨MonoidHom.toMulEquiv f (zpowersHom _ (a 0)) (hom_ext ?_ ?_) (MonoidHom.ext_mint ?_)⟩
  · simp [hfa]
  · simp [hfb, hab]
  · simp [hfa]

/-- Value. The group for `n = -1` has the relation of the trefoil. -/
theorem trefoil_relation : a (-1) * b (-1) * a (-1) = b (-1) * a (-1) * b (-1) := by
  have h := knotGroup_relation (-1)
  generalize a (-1) = a at h ⊢
  generalize b (-1) = b at h ⊢
  have h1 : b⁻¹ * a * b = a * b * a⁻¹ := by simpa [mul_assoc] using h
  calc a * b * a = b * (b⁻¹ * a * b) * a := by group
    _ = b * (a * b * a⁻¹) * a := by rw [h1]
    _ = b * a * b := by group

/-- Property. The longitude commutes with the meridian `a`. -/
theorem commute_longitude (n : ℤ) : Commute (longitude n) (a n) := by
  rw [longitude_eq]
  exact commute_mul_zpow (knotGroup_relation n)

/-- Property. The longitude is trivial in homology. -/
theorem map_longitude (n : ℤ) {A : Type} [CommGroup A] (f : KnotGroup n →* A) :
    f (longitude n) = 1 := by
  rw [longitude_eq]
  simp [mul_comm, mul_left_comm]

/-- Value. The longitude of the trefoil. -/
theorem trefoil_longitude :
    longitude (-1) = (a (-1) * b (-1) * a (-1)) ^ 2 * a (-1) ^ (-6 : ℤ) := by
  rw [longitude_eq]
  exact zpow_neg_one_mul_zpow_neg_one trefoil_relation

/-- Property. Riley's matrices represent the two meridians exactly when the Riley polynomial
vanishes. -/
theorem exists_representation_iff (n : ℤ) (μ : Rˣ) (τ : R) :
    (∃ ρ : KnotGroup n →* SpecialLinearGroup (Fin 2) R,
      ρ (a n) = wordMatrix μ τ (.of 0) ∧ ρ (b n) = wordMatrix μ τ (.of 1)) ↔
      rileyPolynomial n ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) τ = 0 :=
  (exists_hom_iff _ n).trans (wordMatrix_relation_iff n μ τ)

open Polynomial in
/-- Link. It is the Riley polynomial of the word `wⁿ`. -/
theorem eval_rileyPolynomial_zpow (n : ℤ) (μ : Rˣ) (τ : R) :
    (Published3.rileyPolynomial (word ^ n) μ).eval τ =
      rileyPolynomial n ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) τ := by
  have h : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have ht : Matrix.trace (wordMatrix μ τ word : Matrix (Fin 2) (Fin 2) R) =
      2 + τ * (τ + ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) - 2) := by
    rw [coe_wordMatrix_word, trace_fin_two_of]
    ring
  rw [RileyPolynomialSanity.eval_rileyPolynomial, map_zpow, coe_zpow, ht, coe_wordMatrix_word,
    rileyPolynomial, Chebyshev.S_eq R n, eval_sub, eval_mul, eval_X]
  simp
  linear_combination eval (2 + τ * (τ + ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) - 2))
    (Chebyshev.S R (n - 1)) * (2 - τ) * h

/-- Value. For the figure-eight knot it is the Riley polynomial of the source. -/
theorem rileyPolynomial_one (μ : Rˣ) (τ : R) :
    rileyPolynomial 1 ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) τ =
      (Published2.FigureEightGroup.rileyPolynomial μ).eval τ := by
  simp [rileyPolynomial, Published2.FigureEightGroup.rileyPolynomial]
  ring

/-- Value. The unknot has no such representation. -/
theorem rileyPolynomial_zero (s z : R) : rileyPolynomial 0 s z = 1 := by
  simp [rileyPolynomial]

/-- Value. The trefoil. -/
theorem rileyPolynomial_neg_one (s z : R) : rileyPolynomial (-1) s z = z + s - 1 := by
  simp [rileyPolynomial, Polynomial.Chebyshev.S_neg_two]
  ring

/-- Value. The parabolic representations of the figure-eight knot and of the knot `5_2`. -/
theorem rileyPolynomial_parabolic (z : ℤ) : rileyPolynomial 1 2 z = z ^ 2 - z + 1 ∧
    rileyPolynomial (-2) 2 z = z ^ 3 + z ^ 2 + 2 * z + 1 := by
  have h : Polynomial.Chebyshev.S ℤ (-2 - 1) = -Polynomial.X := by
    simpa using Polynomial.Chebyshev.S_neg_sub_two ℤ 1
  constructor
  · simp [rileyPolynomial]
    ring
  · rw [rileyPolynomial, h]
    simp [Polynomial.Chebyshev.S_neg_two]
    ring

/-- Value. The eigenvalue `m` of the longitude of the figure-eight knot in a representation by
Riley's matrices satisfies `τ (m + μ²) = (μ² - 1) (1 - m)`. -/
theorem figureEight_longitude (μ : Rˣ) (τ : R) (ρ : KnotGroup 1 →* SpecialLinearGroup (Fin 2) R)
    (ha : ρ (a 1) = wordMatrix μ τ (.of 0)) (hb : ρ (b 1) = wordMatrix μ τ (.of 1)) :
    τ * (ρ (longitude 1) 1 1 + (μ : R) ^ 2) = ((μ : R) ^ 2 - 1) * (1 - ρ (longitude 1) 1 1) := by
  have h : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have h1 := (exists_representation_iff 1 μ τ).1 ⟨ρ, ha, hb⟩
  have h2 : ρ (longitude 1) = wordMatrix μ τ reversedWord * wordMatrix μ τ word := by
    rw [longitude_eq]
    simp [ha, hb, word, reversedWord]
  have h3 : ρ (longitude 1) 1 1 = (wordMatrix μ τ reversedWord : Matrix (Fin 2) (Fin 2) R) 1 0 *
      (wordMatrix μ τ word : Matrix (Fin 2) (Fin 2) R) 0 1 +
      (wordMatrix μ τ reversedWord : Matrix (Fin 2) (Fin 2) R) 1 1 *
      (wordMatrix μ τ word : Matrix (Fin 2) (Fin 2) R) 1 1 := by
    rw [h2, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h3, coe_wordMatrix_word, coe_wordMatrix_reversedWord]
  generalize (μ : R) = m at h h1 ⊢
  generalize ((μ⁻¹ : Rˣ) : R) = k at h h1 ⊢
  simp [rileyPolynomial] at h1 ⊢
  linear_combination (τ ^ 2 + k ^ 2 * τ ^ 2 + τ + m ^ 2 * τ) * h1 + (3 * τ ^ 2 - 3 * τ ^ 3 + τ ^ 4 +
    k ^ 2 * τ ^ 2 + 2 * m * k * τ - m * k * τ ^ 2 + m * k ^ 3 * τ ^ 2 + 2 * m ^ 2 * τ -
    2 * m ^ 2 * τ ^ 2 + m ^ 2 * τ ^ 3) * h

end Published3.TwistKnot
