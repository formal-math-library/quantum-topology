/-
Tests for the Frobenius algebra of an inclusion of algebras.
-/
import Canon.Lemmas.Links3.Subfactor.DiagonalExpectation
import Canon.Published3.Subfactor.InclusionComul.Sanity
import Canon.Published3.Subfactor.InclusionFrobenius

namespace Published3.Subfactor.InclusionFrobeniusSanity

open CategoryTheory MonoidalCategory MulOpposite TensorProduct _root_.Subfactor

universe w u

/-! ### Diagonal matrices in matrices -/

/-- For the diagonal matrices in the matrices of size two the unit followed by the counit keeps the
unit element. -/
theorem unit_counit_diagonal :
    ((regularBimod.equiv ℤ (diagonalSubalgebra ℤ)).symm
      (((inclusionFrobenius (diagonalExpectation_mul_mul ℤ) (sum_diagonalBasis_mul ℤ)
          (sum_mul_diagonalBasis ℤ)).v ≫
        (inclusionFrobenius (diagonalExpectation_mul_mul ℤ) (sum_diagonalBasis_mul ℤ)
          (sum_mul_diagonalBasis ℤ)).v').hom
        (regularBimod.equiv ℤ (diagonalSubalgebra ℤ) 1)) :
          Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  change Matrix.diagonal (fun i => (1 : Matrix (Fin 2) (Fin 2) ℤ) i i) = 1
  decide

/-- For the diagonal matrices in the matrices of size two the product of two matrices, given by the
multiplication of the Frobenius algebra, is the usual one. -/
theorem mul_diagonal :
    (inclusionBimodule.equiv (diagonalSubalgebra ℤ)).symm
      ((inclusionFrobenius (diagonalExpectation_mul_mul ℤ) (sum_diagonalBasis_mul ℤ)
          (sum_mul_diagonalBasis ℤ)).w'.hom
        (inclusionTmul (diagonalSubalgebra ℤ) !![1, 1; 0, 1] !![1, 0; 1, 1])) = !![2, 1; 1, 1] := by
  rw [inclusionTmul]
  change (inclusionBimodule.equiv (diagonalSubalgebra ℤ)).symm
    ((inclusionBimodule.mul (diagonalSubalgebra ℤ)).hom _) = _
  rw [inclusionBimodule.mul_tmul, AddEquiv.symm_apply_apply]
  decide

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] {N : Subalgebra k M}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {E : M →ₗ[k] N} {b c : ι → M} {b' c' : κ → M}

/-- The comultiplication followed by the multiplication is the multiplication by the sum
`∑ b i * c i`, the index of the conditional expectation. -/
theorem comul_mul_apply (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b)
    (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m) (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m)
    (m : M) :
    ((inclusionFrobenius hE hb hc).w ≫ (inclusionFrobenius hE hb hc).w').hom
      (inclusionBimodule.equiv N m) = inclusionBimodule.equiv N (m * ∑ i, b i * c i) := by
  refine (comp_hom_apply (inclusionComul hb hc) (inclusionBimodule.mul N) _).trans ?_
  rw [inclusionComul_apply, Finset.mul_sum, map_sum (inclusionBimodule.equiv N)]
  refine hom_sum_apply _ _ _ fun i => ?_
  rw [inclusionTmul, inclusionBimodule.mul_tmul, mul_assoc]

/-- The index of the diagonal matrices in the matrices of size two is two. -/
theorem comul_mul_diagonal (m : Matrix (Fin 2) (Fin 2) ℤ) :
    ((inclusionFrobenius (diagonalExpectation_mul_mul ℤ) (sum_diagonalBasis_mul ℤ)
          (sum_mul_diagonalBasis ℤ)).w ≫
        (inclusionFrobenius (diagonalExpectation_mul_mul ℤ) (sum_diagonalBasis_mul ℤ)
          (sum_mul_diagonalBasis ℤ)).w').hom
        (inclusionBimodule.equiv (diagonalSubalgebra ℤ) m) =
      inclusionBimodule.equiv (diagonalSubalgebra ℤ) (m * 2) := by
  rw [comul_mul_apply]
  congr 2
  decide

/-- The Frobenius algebra does not depend on the dual bases. -/
theorem inclusionFrobenius_eq (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b)
    (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m) (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m)
    (hb' : ∀ m, ∑ i, b' i * (E (c' i * m) : M) = m)
    (hc' : ∀ m, ∑ i, (E (m * b' i) : M) * c' i = m) :
    inclusionFrobenius hE hb hc = inclusionFrobenius hE hb' hc' := by
  rw [inclusionFrobenius, inclusionFrobenius]
  congr 1
  exact InclusionComulSanity.inclusionComul_eq hb hc hb' hc'

/-- Not every conditional expectation has dual bases: the corner entry of a matrix of size two gives
a conditional expectation onto the scalars that has none. -/
theorem not_exists_dual_bases :
    ¬ ∃ (n : ℕ) (b c : Fin n → Matrix (Fin 2) (Fin 2) ℤ),
      ∀ m, ∑ i, b i * algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) ((c i * m) 0 0) = m := by
  rintro ⟨n, b, c, h⟩
  have h' := congrFun (congrFun (h !![0, 1; 0, 1]) 0) 1
  simp [Matrix.mul_apply] at h'

end Published3.Subfactor.InclusionFrobeniusSanity
