/-
Tests for the Poisson structures of commuting derivations.
-/
import Canon.Lemmas.Poisson.PolynomialBracket
import Canon.Published2.PoissonDerivations

/-!
# Tests for the Poisson structures of commuting derivations

* On a polynomial algebra with the partial derivatives, the constant Poisson structure of `Ω` is the
  only Poisson structure with `{x i, x j} = Ω i j`. With the Euler derivations it has
  `{x i, x j} = Ω i j x i x j`.
* The Poisson structures of the plane are exactly the ones of the two partial derivatives and a
  polynomial; with the polynomial `1` the structure is constant.
* Two derivations which do not commute: the bracket does not satisfy the Jacobi identity.
-/

namespace Published2.PoissonDerivations.Sanity

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Partial derivatives commute. -/
theorem pderiv_comm {ι : Type*} (i j : ι) (p : MvPolynomial ι R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    classical
    simp only [Derivation.leibniz, pderiv_X, map_add, hp, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp <;> ring

section Constant

variable {ι : Type*} [Fintype ι]

/-- With the partial derivatives the bracket of two variables is the entry of the matrix. -/
theorem bracket_X_X (Ω : ι → ι → R) (i j : ι) : bracket pderiv Ω (X i) (X j) = C (Ω i j) := by
  classical
  simp [bracket, PoissonAlgebra.familyBracket_apply, pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- The constant Poisson structure of a matrix on a polynomial algebra is the only Poisson structure
for which the brackets of the variables are the entries of the matrix. -/
theorem eq_constant_iff
    (hδ : ∀ i j (p : MvPolynomial ι R), pderiv i (pderiv j p) = pderiv j (pderiv i p))
    {Ω : ι → ι → R} (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0)
    (P : PoissonAlgebra R (MvPolynomial ι R)) :
    P = constant pderiv hδ Ω hΩ hΩ₀ ↔ ∀ i j, P.bracket (X i) (X j) = C (Ω i j) :=
  ⟨fun h i j => h ▸ bracket_X_X Ω i j,
    fun h => PoissonAlgebra.eq_of_bracket_X_X fun i j => (h i j).trans (bracket_X_X Ω i j).symm⟩

/-- The bracket of the constant Poisson structure is the bracket of the matrix. If the derivations
multiply the elements `x i` of an algebra as the Euler derivations `x i ∂/∂x i` do, it is
log-canonical in them. -/
theorem constant_bracket_of_euler {A : Type*} [CommRing A] [Algebra R A] [DecidableEq ι]
    (δ : ι → Derivation R A A) (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) {Ω : ι → ι → R}
    (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0) {x : ι → A}
    (hx : ∀ i j, δ i (x j) = if i = j then x j else 0) (i j : ι) :
    (constant δ hδ Ω hΩ hΩ₀).bracket = bracket δ Ω ∧
      (constant δ hδ Ω hΩ hΩ₀).bracket (x i) (x j) = Ω i j • (x i * x j) := by
  refine ⟨rfl, ?_⟩
  change PoissonAlgebra.familyBracket δ Ω (x i) (x j) = _
  simp [PoissonAlgebra.familyBracket_apply, hx]

end Constant

section Planar

/-- The Poisson structures of the plane are the ones of the two partial derivatives and a
polynomial, which is the bracket of the two coordinates. -/
theorem eq_planar_iff
    (hD : ∀ p : MvPolynomial (Fin 2) R, pderiv 0 (pderiv 1 p) = pderiv 1 (pderiv 0 p))
    (P : PoissonAlgebra R (MvPolynomial (Fin 2) R)) (h : MvPolynomial (Fin 2) R) :
    P = planar (pderiv 0) (pderiv 1) hD h ↔ P.bracket (X 0) (X 1) = h := by
  have hX : (planar (pderiv 0) (pderiv 1) hD h).bracket (X 0) (X 1) = h := by
    simp [planar, pderiv_X]
  refine ⟨fun hP => hP ▸ hX, fun hP => PoissonAlgebra.eq_of_bracket_X_X fun i j => ?_⟩
  have hswap : ∀ Q : PoissonAlgebra R (MvPolynomial (Fin 2) R),
      Q.bracket (X 1) (X 0) = -Q.bracket (X 0) (X 1) := fun Q => by
    have h₁ := Q.bracket_self (X 0 + X 1)
    simp only [map_add, LinearMap.add_apply, Q.bracket_self, zero_add, add_zero] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  fin_cases i <;> fin_cases j
  · simp [P.bracket_self, PoissonAlgebra.bracket_self]
  · exact hP.trans hX.symm
  · exact (hswap P).trans ((congrArg Neg.neg (hP.trans hX.symm)).trans (hswap _).symm)
  · simp [P.bracket_self, PoissonAlgebra.bracket_self]

/-- With coefficient `1` the Poisson structure of two derivations is constant. -/
theorem planar_one {A : Type*} [CommRing A] [Algebra R A] (D : Fin 2 → Derivation R A A)
    (hD : ∀ i j a, D i (D j a) = D j (D i a)) :
    (planar (D 0) (D 1) (hD 0 1) 1).bracket = bracket D ![![0, 1], ![-1, 0]] := by
  ext a b
  simp [planar, bracket, PoissonAlgebra.familyBracket_apply, sub_eq_add_neg]

end Planar

/-- **Derivations that do not commute.** On the polynomials in `x, y, z` take `∂/∂x` and
`x ∂/∂y + ∂/∂z`. Their bracket does not satisfy the Jacobi identity. -/
theorem exists_not_jacobi :
    ∃ D : Fin 2 → Derivation ℤ (MvPolynomial (Fin 3) ℤ) (MvPolynomial (Fin 3) ℤ),
      ¬ ∃ P : PoissonAlgebra ℤ (MvPolynomial (Fin 3) ℤ),
        P.bracket = bracket D ![![0, 1], ![-1, 0]] := by
  refine ⟨![pderiv 0, (X 0 : MvPolynomial (Fin 3) ℤ) • pderiv 1 + pderiv 2], fun ⟨P, hP⟩ => ?_⟩
  have h := P.jacobi (X 0) (X 1) (X 2)
  simp [hP, bracket, PoissonAlgebra.familyBracket_apply, pderiv_X] at h

end Published2.PoissonDerivations.Sanity
