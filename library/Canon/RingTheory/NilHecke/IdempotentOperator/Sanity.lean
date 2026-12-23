import Canon.RingTheory.NilHecke.IdempotentOperator

noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra.IdempotentOperatorSanity

/-- For `a = 2` the longest element of `S_2` is the one simple transposition.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem longestElement_one : Perm.longestElement 1 = Perm.coxeterGen 1 0 := by
  rw [(Schubert.hLongest 1).1]
  ext j
  fin_cases j <;> rfl

/-- For `a = 2`, `∂_{w₀} = ∂₀` on `ℤ[x₀, x₁]`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiffOfPerm_longestElement_one :
    divDiffOfPerm ℤ (Perm.longestElement 1) = divDiff ℤ (0 : Fin 1) := by
  rw [longestElement_one, Schubert.hGen ℤ 1 0]

/-- For `a = 2` the staircase is `x₀`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem stair_one : Schubert.stair ℤ 1 = X 0 := by
  simp [Schubert.stair, Fin.prod_univ_two]

/-- At `a = 2`, `e = x₀ ∂₀` sends `x₁` to `-x₀` (`∂₀ x₁ = -1` in Lauda's sign, `∂ᵢ xᵢ = 1`).
A reading with Rouquier's sign of `∂`, or with `e = 1`, fails here.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent_one_X_one :
    polynomialRep ℤ 1 (idempotent ℤ 1) (X 1) = -X 0 := by
  have h : divDiff ℤ (0 : Fin 1) (X 1) = -1 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by simp [Perm.coxeterGen_eq_swap])
  rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
    divDiffOfPerm_longestElement_one, h, stair_one, mul_neg, mul_one]

/-- At `a = 2`, `e` kills `1` (so `e ≠ 1`: a non-example of the degenerate reading).
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent_one_one :
    polynomialRep ℤ 1 (idempotent ℤ 1) 1 = 0 := by
  have h : divDiff ℤ (0 : Fin 1) 1 = 0 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by simp)
  rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
    divDiffOfPerm_longestElement_one, h, mul_zero]

/-- At `a = 2`, `e` kills the symmetric `x₀ x₁`: `∂_{w₀}` kills symmetric polynomials, and this
is a value, not a vacuous clause.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent_one_X_mul_X :
    polynomialRep ℤ 1 (idempotent ℤ 1) (X 0 * X 1) = 0 := by
  have h : divDiff ℤ (0 : Fin 1) (X 0 * X 1) = 0 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by simp [Perm.coxeterGen_eq_swap]; ring)
  rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
    divDiffOfPerm_longestElement_one, h, mul_zero]

/-- At `a = 2`, the reflected `ψ(e) = ∂₀ x₀` sends `x₀` to `x₀ + x₁`, while `e` fixes `x₀`: the
two orders of dots and `∂_{w₀}` give different idempotents.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem reflected_ne_idempotent_one :
    polynomialRep ℤ 1 (reflectedIdempotent ℤ 1) (X 0) = X 0 + X 1 ∧
      polynomialRep ℤ 1 (idempotent ℤ 1) (X 0) = X 0 := by
  have h2 : divDiff ℤ (0 : Fin 1) (X 0 * X 0) = X 0 + X 1 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by simp [Perm.coxeterGen_eq_swap]; ring)
  have h1 : divDiff ℤ (0 : Fin 1) (X 0) = 1 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by simp [Perm.coxeterGen_eq_swap])
  refine ⟨?_, ?_⟩
  · rw [polynomialRep_reflectedIdempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
      divDiffOfPerm_longestElement_one, stair_one, h2]
  · rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
      divDiffOfPerm_longestElement_one, h1, stair_one, mul_one]

/-- At `a = 3` the operator of `x^δ ∂_{w₀}` is idempotent.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent_two_mul_self :
    polynomialRep ℤ 2 (idempotent ℤ 2) * polynomialRep ℤ 2 (idempotent ℤ 2) =
      polynomialRep ℤ 2 (idempotent ℤ 2) :=
  isIdempotentElem_polynomialRep_idempotent ℤ 2

/-- At `a = 3`, `e` fixes the staircase `x₀² x₁`, since `∂_{w₀}(x^δ) = S_1 = 1`; it is not zero.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_idempotent_two_stair :
    polynomialRep ℤ 2 (idempotent ℤ 2) (X 0 ^ 2 * X 1) = X 0 ^ 2 * X 1 ∧
      X 0 ^ 2 * X 1 ≠ (0 : MvPolynomial (Fin 3) ℤ) := by
  have hs : Schubert.stair ℤ 2 = X 0 ^ 2 * X 1 := by
    simp [Schubert.stair, Fin.prod_univ_three]
  have htop : divDiffOfPerm ℤ (Perm.longestElement 2) (Schubert.stair ℤ 2) = 1 :=
    (Schubert.leaves ℤ 2).top
  refine ⟨?_, ?_⟩
  · rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply, ← hs, htop,
      mul_one]
  · rw [← hs]
    intro h0
    rw [h0, map_zero] at htop
    exact zero_ne_one htop

/-- At `a = 3`, the operator of `ψ(e) = ∂_{w₀} x^δ` is idempotent too.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).
Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_reflectedIdempotent_two_mul_self :
    polynomialRep ℤ 2 (reflectedIdempotent ℤ 2) * polynomialRep ℤ 2 (reflectedIdempotent ℤ 2) =
      polynomialRep ℤ 2 (reflectedIdempotent ℤ 2) :=
  isIdempotentElem_polynomialRep_reflectedIdempotent ℤ 2

end NilHeckeAlgebra.IdempotentOperatorSanity
