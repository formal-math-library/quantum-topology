import Canon.Other.Proofs.QuantumGroup.CoordinateSL.Comodule
import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Weights of comodules of the quantum SL(n)

The homomorphism from `O_q(SL(n))` to the group algebra of the weight lattice, dual to the
inclusion of the diagonal torus, and the weights of a comodule. A comodule has highest weight `l`
when `l` is a weight and every other weight lies below it by a sum of positive roots.

## Main definitions

* `Canon.CoordinateSL.torusCharacter n q`;
* `Canon.CoordinateSL.IsWeight V μ`, `Canon.CoordinateSL.HasHighestWeight V l`.
-/

noncomputable section

open Finset

namespace Canon

universe u

namespace CoordinateSL

section Torus

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The weight `ε i` of the `i`th basis vector of the vector representation, in fundamental
weights: `ω (i + 1) - ω i`. -/
def coordinateWeight (i : Fin n) : Fin (n - 1) → ℤ :=
  fun j => (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) + 1 = i then 1 else 0

theorem sum_coordinateWeight : ∑ i : Fin n, coordinateWeight i = 0 := by
  funext j
  simp only [Finset.sum_apply, coordinateWeight, sum_sub_distrib, Pi.zero_apply]
  have h := j.isLt
  rw [sum_eq_single ⟨j, by omega⟩, sum_eq_single ⟨j + 1, by omega⟩]
  · simp
  all_goals simp +contextual [Fin.ext_iff, eq_comm]

/-- A diagonal matrix over a commutative algebra whose entries multiply to one is a quantum matrix
of determinant one. -/
theorem isQuantumSLMatrix_diagonal_of_prod {B : Type*} [CommRing B] [Algebra R B] (q : Rˣ)
    (d : Fin n → B) (hd : ∏ i, d i = 1) : IsQuantumSLMatrix R q (Matrix.diagonal d) where
  rMatrix_comm := by
    have h : doubleMatrix (Matrix.diagonal d) =
        Matrix.diagonal fun x : Fin n × Fin n => d x.1 * d x.2 := by
      ext ⟨a, b⟩ ⟨c, e⟩
      by_cases h₁ : a = c <;> by_cases h₂ : b = e <;> simp [doubleMatrix, h₁, h₂]
    rw [h]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hz : rMatrix q x y = 0
    · simp [hz]
    · have hxy : d x.1 * d x.2 = d y.1 * d y.2 := by
        simp only [rMatrix, Matrix.of_apply] at hz
        by_cases h₁ : x.1 = y.2 ∧ x.2 = y.1
        · rw [h₁.1, h₁.2, mul_comm]
        · by_cases h₂ : x = y ∧ x.2 < x.1
          · rw [h₂.1]
          · exact absurd (by rw [if_neg h₁, if_neg h₂, zero_add]) hz
      rw [hxy, mul_comm]
  antisymmetrizer_fixed i := by
    have h : ∀ m, word (Matrix.diagonal d) i m = if m = i then ∏ a, d (i a) else 0 := by
      intro m
      split_ifs with hm
      · subst hm
        simp [word, List.prod_ofFn]
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
        exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨a, Matrix.diagonal_apply_ne _ (Ne.symm ha)⟩)
    simp only [h, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true]
    by_cases hi : Function.Injective i
    · rw [Function.Bijective.prod_comp (Finite.injective_iff_bijective.1 hi) d, hd]
    · simp [qSign, hi]

variable (n) in
/-- The homomorphism to the group algebra of the weight lattice sending `x_{ij}` to `δ_{ij}` times
the exponential of the weight `ε i`. Dually, it is the inclusion of the diagonal torus.


-/
def torusCharacter (q : Rˣ) :
    CoordinateSL n q →ₐ[R] AddMonoidAlgebra R (Fin (n - 1) → ℤ) :=
  lift (Matrix.diagonal fun i => AddMonoidAlgebra.single (coordinateWeight i) 1)
    (isQuantumSLMatrix_diagonal_of_prod q _ (by
      have h := map_prod (AddMonoidAlgebra.of R (Fin (n - 1) → ℤ))
        (fun i : Fin n => Multiplicative.ofAdd (coordinateWeight i)) univ
      rw [← ofAdd_sum, sum_coordinateWeight, ofAdd_zero, map_one] at h
      exact h.symm))

theorem torusCharacter_gen (q : Rˣ) (i j : Fin n) :
    torusCharacter n q (gen n q i j) =
      if i = j then AddMonoidAlgebra.single (coordinateWeight i) 1 else 0 := by
  simp [torusCharacter, Matrix.diagonal_apply]

end Torus

section Weight

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

/-- The projection of a comodule on its part of weight `μ`: the action of the functional that
takes the coefficient of `μ` in the torus character. -/
def weightProjection (V : QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) : V →ₗ[k] V :=
  FDComodule.act
    (Finsupp.lapply μ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (R := k) (S := k)
      (M := Fin (n - 1) → ℤ)).toLinearMap ∘ₗ (torusCharacter n q).toLinearMap) V

/-- `μ` is a weight of a comodule over `O_q(SL(n))`: its restriction to the diagonal torus has a
non-zero part of weight `μ`.

-/
def IsWeight (V : QuantumSLComodule n q) (μ : Fin (n - 1) → ℤ) : Prop :=
  weightProjection V μ ≠ 0

/-- The comodule has highest weight `l`, as a highest weight module has: `l` is a weight, and
subtracting any weight from it leaves a combination of simple roots with non-negative coefficients.


-/
def HasHighestWeight (V : QuantumSLComodule n q) (l : Fin (n - 1) → ℤ) : Prop :=
  IsWeight V l ∧ ∀ μ, IsWeight V μ → ∃ c : Fin (n - 1) → ℕ,
    l - μ = ∑ i, c i • (CartanDatum.typeA (n - 1)).weightLattice.root i

end Weight

end CoordinateSL

end Canon

end
