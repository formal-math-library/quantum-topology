import Canon.RingTheory.NilHecke.Faithful

noncomputable section

namespace NilHeckeFaithfulTests

open Equiv MvPolynomial NilHeckeAlgebra

/-- `e_{w0}` is idempotent in `NH_3` over `ℤ` (`a = 3`: beyond the library's `a = 2`).
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem idempotent_three_mul_self :
    idempotent ℤ 2 * idempotent ℤ 2 = idempotent ℤ 2 :=
  isIdempotentElem_idempotent ℤ 2

/-- `e_{w0}` and `ψ(e_{w0})` are idempotent in `NH_4` over the field `ℚ`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem idempotent_four_rat :
    IsIdempotentElem (idempotent ℚ 3) ∧ IsIdempotentElem (reflectedIdempotent ℚ 3) :=
  ⟨isIdempotentElem_idempotent ℚ 3, isIdempotentElem_reflectedIdempotent ℚ 3⟩

/-- `e_{w0} ≠ 0` in `NH_3` over `ℤ`: it fixes the staircase `x^δ = x₀² x₁`, so the idempotence
above is not the degenerate `0 * 0 = 0`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74, and §3.2, pdf p. 16
(`∂_{w0} x^δ = S_1 = 1`).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem idempotent_three_ne_zero : idempotent ℤ 2 ≠ 0 := by
  intro h
  have hfix : polynomialRep ℤ 2 (idempotent ℤ 2) (Schubert.stair ℤ 2) = Schubert.stair ℤ 2 := by
    rw [polynomialRep_idempotent, Module.End.mul_apply, LinearMap.mulLeft_apply,
      (Schubert.leaves ℤ 2).top, mul_one]
  rw [h, map_zero, LinearMap.zero_apply] at hfix
  have hne : Schubert.stair ℤ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_ne_zero k)
  exact hne hfix.symm

/-- The commutation rule at `f = x₀²` in `NH_2` over `ℤ`: `u₀ x₀² = x₁² u₀ + (x₀ + x₁)`, with
`∂₀(x₀²) = x₀ + x₁` computed.
See more: Lauda, A categorification of quantum sl(2), Definition 3.2, (3.6), pdf p. 15; (3.10).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_x_sq : u ℤ (0 : Fin 1) * x ℤ 0 ^ 2 = x ℤ 1 ^ 2 * u ℤ 0 + (x ℤ 0 + x ℤ 1) := by
  have hs : rename (Perm.coxeterGen 1 0) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = X 1 ^ 2 := by
    rw [map_pow, rename_X]
    rfl
  have hd : divDiff ℤ (0 : Fin 1) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = X 0 + X 1 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by
      rw [hs]
      show (X 0 - X 1) * (X 0 + X 1) = X 0 ^ 2 - X 1 ^ 2
      ring)
  have h := u_mul_polynomialInclusion ℤ (0 : Fin 1) (X 0 ^ 2)
  simp only [hs, hd, map_pow, map_add, polynomialInclusion_X_eq_x] at h
  exact h

/-- `u₀ ∂_1 = ∂_{s₀}` and `u₀ ∂_{s₀} = 0` in `NH_2`: both branches of `u_j ∂_w`.
See more: Lauda, A categorification of quantum sl(2), §3.1, (3.1), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_partialOfPerm_branches :
    u ℤ (0 : Fin 1) * partialOfPerm ℤ 1 = partialOfPerm ℤ (Perm.coxeterGen 1 0) ∧
      u ℤ (0 : Fin 1) * partialOfPerm ℤ (Perm.coxeterGen 1 0) = 0 := by
  constructor
  · rw [u_mul_partialOfPerm, mul_one, if_pos]
    rw [Schubert.coxeterLength_coxeterGen, Schubert.coxeterLength_one]
  · rw [u_mul_partialOfPerm, Schubert.gen_sq, if_neg]
    rw [Schubert.coxeterLength_one, Schubert.coxeterLength_coxeterGen]
    omega

/-- The word property in `NH_3`: `u₀ u₁ u₀ = u₁ u₀ u₁ = ∂_{(0 2)}`, whichever reduced word of the
longest element the library chose for `∂_{(0 2)}`.
See more: Khovanov–Lauda, A diagrammatic approach to categorification of quantum groups I, p. 11,
in the running text.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_braid_eq_partialOfPerm :
    u ℤ (0 : Fin 2) * u ℤ 1 * u ℤ 0 = partialOfPerm ℤ (swap (0 : Fin 3) 2) ∧
      u ℤ (1 : Fin 2) * u ℤ 0 * u ℤ 1 = partialOfPerm ℤ (swap (0 : Fin 3) 2) := by
  have hp1 : (([0, 1, 0] : List (Fin 2)).map (Perm.coxeterGen 2)).prod = swap 0 2 := by decide
  have hp2 : (([1, 0, 1] : List (Fin 2)).map (Perm.coxeterGen 2)).prod = swap 0 2 := by decide
  have hl1 : Perm.coxeterLength 2 (([0, 1, 0] : List (Fin 2)).map (Perm.coxeterGen 2)).prod =
      ([0, 1, 0] : List (Fin 2)).length := by
    rw [Schubert.hLenInv 2, hp1]
    decide
  have hl2 : Perm.coxeterLength 2 (([1, 0, 1] : List (Fin 2)).map (Perm.coxeterGen 2)).prod =
      ([1, 0, 1] : List (Fin 2)).length := by
    rw [Schubert.hLenInv 2, hp2]
    decide
  have e1 := prod_map_u_of_reduced ℤ _ hl1
  have e2 := prod_map_u_of_reduced ℤ _ hl2
  rw [hp1] at e1
  rw [hp2] at e2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e1 e2
  exact ⟨by rw [← e1, mul_assoc], by rw [← e2, mul_assoc]⟩

/-- A word that is not reduced gives `0` in `NH_3`: `u₀ u₁ u₀ u₁ = 0` (its product `s₁ s₀` has
length `2`, not `4`).
See more: Lauda, A categorification of quantum sl(2), §3.1, (3.1)–(3.2), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_word_not_reduced : u ℤ (0 : Fin 2) * (u ℤ 1 * (u ℤ 0 * u ℤ 1)) = 0 := by
  have hl : Perm.coxeterLength 2 (([0, 1, 0, 1] : List (Fin 2)).map (Perm.coxeterGen 2)).prod ≠
      ([0, 1, 0, 1] : List (Fin 2)).length := by
    rw [Schubert.hLenInv 2]
    decide
  have e := prod_map_u_eq_zero ℤ _ hl
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using e

/-- The word property for the nilCoxeter generators `Tᵢ` of `NC_{n+1}`: two reduced words with
one product give one product of the `Tᵢ` (the generic lemma, at another family).
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 (the paragraph after
Definition 3.1: `u_w` does not depend on the reduced word).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem prod_map_T_eq_of_isReducedWord (R : Type*) [CommSemiring R] (n : ℕ)
    (l₁ l₂ : List (Fin n)) (h₁ : Perm.IsReducedWord n l₁) (h₂ : Perm.IsReducedWord n l₂)
    (h : (l₁.map (Perm.coxeterGen n)).prod = (l₂.map (Perm.coxeterGen n)).prod) :
    (l₁.map (NilCoxeterAlgebra.T R)).prod = (l₂.map (NilCoxeterAlgebra.T R)).prod := by
  have hcomm (i j : Fin n) (hij : (i : ℕ) + 1 < j) :
      NilCoxeterAlgebra.T R i * NilCoxeterAlgebra.T R j =
        NilCoxeterAlgebra.T R j * NilCoxeterAlgebra.T R i := by
    rw [NilCoxeterAlgebra.T, NilCoxeterAlgebra.T, ← map_mul, ← map_mul,
      RingQuot.mkAlgHom_rel R (NilCoxeterAlgebra.Rel.comm i j hij)]
  have hbraid (i j : Fin n) (hij : (j : ℕ) = i + 1) :
      NilCoxeterAlgebra.T R i * NilCoxeterAlgebra.T R j * NilCoxeterAlgebra.T R i =
        NilCoxeterAlgebra.T R j * NilCoxeterAlgebra.T R i * NilCoxeterAlgebra.T R j := by
    rw [NilCoxeterAlgebra.T, NilCoxeterAlgebra.T, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      RingQuot.mkAlgHom_rel R (NilCoxeterAlgebra.Rel.braid i j hij)]
  have hlen : l₂.length = l₁.length := by
    rw [← h₂, ← h₁, h]
  exact wordProd_eq_of_reduced (NilCoxeterAlgebra.T R) hcomm hbraid l₁.length l₁ l₂ rfl hlen
    h₁ h

/-- Faithfulness in earnest: an element of `NH_2` over `ℤ` acting on `ℤ[x₀, x₁]` as the identity
is `1`.
See more: Lauda, A categorification of quantum sl(2), Proposition 3.5, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem eq_one_of_polynomialRep_eq_one (a : NilHeckeAlgebra ℤ 1) (h : polynomialRep ℤ 1 a = 1) :
    a = 1 :=
  polynomialRep_injective ℤ 1 (by rw [h, map_one])

/-- `x₀ u₀ - u₀ x₁ = 1` in `NH_2`, read back from the operators: a relation recovered by
faithfulness.
See more: Lauda, A categorification of quantum sl(2), Definition 3.2, (3.7), pdf p. 15, and
Proposition 3.5, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem x_mul_u_sub_by_faithfulness :
    x ℤ (0 : Fin 2) * u ℤ (0 : Fin 1) - u ℤ 0 * x ℤ 1 = 1 := by
  refine eq_one_of_polynomialRep_eq_one _ ?_
  have hx (i : Fin 2) : polynomialRep ℤ 1 (x ℤ i) = LinearMap.mulLeft ℤ (X i) := by
    rw [← polynomialInclusion_X_eq_x, polynomialRep_polynomialInclusion]
  refine LinearMap.ext fun f => ?_
  rw [map_sub, map_mul, map_mul, hx, hx, polynomialRep_u_eq_divDiff, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, Module.End.one_apply]
  have h0 : divDiff ℤ (0 : Fin 1) (X 1 : MvPolynomial (Fin 2) ℤ) = -1 :=
    Schubert.divDiff_eq ℤ 1 0 _ _ (by
      rw [rename_X]
      show (X 0 - X 1) * (-1) = X 1 - X 0
      ring)
  rw [LinearMap.mulLeft_apply, mul_comm (X 1) f, divDiff_mul_X, h0]
  have h1 := sub_mul_divDiff ℤ (0 : Fin 1) f
  have hs : (X (Fin.castSucc (0 : Fin 1)) : MvPolynomial (Fin 2) ℤ) = X 0 := rfl
  have hs' : (X (Fin.succ (0 : Fin 1)) : MvPolynomial (Fin 2) ℤ) = X 1 := rfl
  rw [hs, hs'] at h1
  linear_combination h1

end NilHeckeFaithfulTests
