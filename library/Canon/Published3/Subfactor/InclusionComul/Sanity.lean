/-
Tests for the comultiplication of an inclusion of algebras.
-/
import Canon.Lemmas.Links3.Subfactor.DiagonalExpectation
import Canon.Published3.Subfactor.InclusionComul

namespace Published3.Subfactor.InclusionComulSanity

open CategoryTheory MonoidalCategory MulOpposite TensorProduct _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] {N : Subalgebra k M}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {E : M →ₗ[k] N} {b c : ι → M} {b' c' : κ → M}

/-- The comultiplication sends `m` to the sum of the classes of `(m * b i) ⊗ c i`. -/
theorem inclusionComul_equiv (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m)
    (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m) (m : M) :
    (inclusionComul hb hc).hom (inclusionBimodule.equiv N m) =
      ∑ i, inclusionTmul N (m * b i) (c i) :=
  rfl

/-- For the diagonal matrices in the matrices of size two the comultiplication sends the unit
element to the sum of two classes, of `1 ⊗ 1` and `s ⊗ s` for the matrix `s` that exchanges the
coordinates. -/
theorem comul_diagonal :
    (inclusionComul (sum_diagonalBasis_mul ℤ) (sum_mul_diagonalBasis ℤ)).hom
        (inclusionBimodule.equiv (diagonalSubalgebra ℤ) 1) =
      inclusionTmul (diagonalSubalgebra ℤ) 1 1 +
        inclusionTmul (diagonalSubalgebra ℤ) !![0, 1; 1, 0] !![0, 1; 1, 0] := by
  rw [inclusionComul_equiv]
  simp [Fin.sum_univ_two, diagonalBasis]

/-- The comultiplication does not depend on the dual bases. -/
theorem inclusionComul_eq (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m)
    (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m) (hb' : ∀ m, ∑ i, b' i * (E (c' i * m) : M) = m)
    (hc' : ∀ m, ∑ i, (E (m * b' i) : M) * c' i = m) :
    inclusionComul hb hc = inclusionComul hb' hc' := by
  refine inclusion_ext fun m => ?_
  have h := sum_inclusionTmul_eq hb hc' m 1
  simp only [mul_one] at h
  rw [inclusionComul_equiv, inclusionComul_equiv, h]

end Published3.Subfactor.InclusionComulSanity
