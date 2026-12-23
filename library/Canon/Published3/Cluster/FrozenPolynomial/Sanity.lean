import Canon.Published3.Cluster.BipartiteSeed
import Canon.Published3.Cluster.FrozenPolynomial
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for frozen variables as polynomials in cluster variables
-/

namespace Published3.Cluster.FrozenPolynomialSanity

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- Type `A₃`. The relations `f_1 = x_1 x'_1 - x_2`, `f_2 = x_2 x'_2 - x_1 x_3` and
`f_3 = x_3 x'_3 - x_2`. -/
theorem frozenPolynomial_A_three : frozenPolynomial R (CartanMatrix.A 3) =
    ![X (.inl 0) * X (.inr 0) - X (.inl 1), X (.inl 1) * X (.inr 1) - X (.inl 0) * X (.inl 2),
      X (.inl 2) * X (.inr 2) - X (.inl 1)] := by
  have h0 : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  ext1 i
  fin_cases i <;> simp [frozenPolynomial, h0, h1, h2, CartanMatrix.A]

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}

/-- At the variables of a seed and those of the neighbouring seeds the polynomial takes the value of
the frozen variable. -/
theorem aeval_frozenPolynomial {F : Type*} [Field F] [Algebra R F] (hA : ∀ i j, i ≠ j → A i j ≤ 0)
    (x f : I → F) (i : I) (hx : x i ≠ 0) :
    aeval (Sum.elim x (adjacentVariable A x f)) (frozenPolynomial R A i) = f i := by
  have h : ∏ j ∈ Finset.univ.erase i, x j ^ (-A i j).toNat =
      ∏ j ∈ Finset.univ.erase i, x j ^ (-A i j) := Finset.prod_congr rfl fun j hj => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by
      have := hA i j (Finset.ne_of_mem_erase hj).symm
      omega)]
  simp [frozenPolynomial, adjacentVariable, h, mul_div_cancel₀ _ hx]

/-- The cluster variables of the seed and the frozen variables are algebraically independent. -/
theorem algebraicIndependent_frozenPolynomial [IsDomain R] (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    AlgebraicIndependent R (Sum.elim (fun i => X (.inl i)) (frozenPolynomial R A)) := by
  let v (i : I ⊕ I) : FractionRing (MvPolynomial (I ⊕ I) R) :=
    algebraMap (MvPolynomial (I ⊕ I) R) _ (X i)
  have h : AlgebraicIndependent R v := (algebraicIndependent_X (I ⊕ I) R).map'
    (f := IsScalarTower.toAlgHom R _ (FractionRing (MvPolynomial (I ⊕ I) R)))
    (IsFractionRing.injective _ _)
  refine .of_comp (aeval (Sum.elim (v ∘ .inl) (adjacentVariable A (v ∘ .inl) (v ∘ .inr)))) ?_
  convert h using 1
  ext1 (i | i)
  · simp
  · exact aeval_frozenPolynomial R hA (v ∘ .inl) (v ∘ .inr) i (h.ne_zero _)

end Published3.Cluster.FrozenPolynomialSanity
