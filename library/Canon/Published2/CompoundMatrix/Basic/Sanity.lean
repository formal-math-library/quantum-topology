/-
Tests for compound matrices.
-/
import Canon.Published2.CompoundMatrix.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for compound matrices

The compound matrices are linked to Mathlib's exterior powers and exterior algebra: they are the
matrices of the maps that a matrix induces there.  This gives the formula of Cauchy and Binet.
-/

namespace Published2.CompoundMatrix.Sanity

variable {l m n R : Type*} [LinearOrder l] [LinearOrder m] [LinearOrder n] [CommRing R]

/-- Link. The `k`-th compound matrix of `A` is the matrix of the map that `A` induces on the `k`-th
exterior power, in the bases of exterior products of vectors of the standard bases. -/
theorem compound_eq_toMatrix [Fintype m] [Fintype n] (k : ℕ) (A : Matrix m n R) :
    compound k A = LinearMap.toMatrix ((Pi.basisFun R n).exteriorPower k)
      ((Pi.basisFun R m).exteriorPower k) (exteriorPower.map k (Matrix.mulVecLin A)) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti]
  refine (Matrix.det_transpose _).symm.trans (congrArg Matrix.det ?_)
  ext i j
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- Property. The formula of Cauchy and Binet: the compound matrix of a product is the product of
the compound matrices. -/
theorem compound_mul [Fintype l] [Fintype m] [Fintype n] (k : ℕ) (A : Matrix l m R)
    (B : Matrix m n R) : compound k (A * B) = compound k A * compound k B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R m).exteriorPower k)]

/-- Property. The compound matrices of the identity matrix are identity matrices. -/
theorem compound_one [Fintype n] (k : ℕ) : compound k (1 : Matrix n n R) = 1 := by
  rw [compound_eq_toMatrix, Matrix.mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- Property. The compound matrices of the transpose are the transposes of the compound matrices. -/
theorem compound_transpose (k : ℕ) (A : Matrix m n R) :
    compound k A.transpose = (compound k A).transpose := by
  ext s t
  exact Matrix.det_transpose _

/-- Value. The entry of the `0`-th compound matrix is `1`. -/
theorem compound_zero (A : Matrix m n R) (s : Set.powersetCard m 0) (t : Set.powersetCard n 0) :
    compound 0 A s t = 1 := by
  simp [compound]

/-- Value. The entries of the first compound matrix are the entries of the matrix. -/
theorem compound_one_apply (A : Matrix m n R) (i : m) (j : n) :
    compound 1 A ⟨{i}, Finset.card_singleton i⟩ ⟨{j}, Finset.card_singleton j⟩ = A i j := by
  simp [compound, Matrix.det_unique]

/-- Value. The entry of the `n`-th compound matrix of an `n × n` matrix is its determinant. -/
theorem compound_self (k : ℕ) (A : Matrix (Fin k) (Fin k) R) :
    compound k A ⟨Finset.univ, Finset.card_fin k⟩ ⟨Finset.univ, Finset.card_fin k⟩ = A.det := by
  have h : id = ⇑((Finset.univ : Finset (Fin k)).orderEmbOfFin (Finset.card_fin k)) :=
    Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id
  simp [compound, ← h]

/-- Link. The direct sum of all compound matrices of `A` is the matrix of the map that `A` induces
on the exterior algebra, in the bases of exterior products of vectors of the standard bases. -/
theorem directSum_eq_toMatrix [Fintype m] [Fintype n] (A : Matrix m n R) :
    directSum A = LinearMap.toMatrix (Pi.basisFun R n).ExteriorAlgebra
      (Pi.basisFun R m).ExteriorAlgebra (ExteriorAlgebra.map (Matrix.mulVecLin A)).toLinearMap := by
  ext s t
  have h : ExteriorAlgebra.map (Matrix.mulVecLin A) ((Pi.basisFun R n).ExteriorAlgebra t) =
      ∑ u : Set.powersetCard m t.card, compound t.card A u ⟨t, rfl⟩ •
        (Pi.basisFun R m).ExteriorAlgebra u.1 := by
    have h₁ : ExteriorAlgebra.map (Matrix.mulVecLin A) ((Pi.basisFun R n).ExteriorAlgebra t) =
        (exteriorPower.map t.card (Matrix.mulVecLin A)
          ((Pi.basisFun R n).exteriorPower t.card ⟨t, rfl⟩) : ExteriorAlgebra R (m → R)) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.basis_apply_ofCard _ rfl,
        ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.map_apply_ιMulti]
      rfl
    rw [h₁, ← ((Pi.basisFun R m).exteriorPower t.card).sum_repr
      (exteriorPower.map t.card (Matrix.mulVecLin A) _)]
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [compound_eq_toMatrix, LinearMap.toMatrix_apply]
    exact congrArg _ (ExteriorAlgebra.basis_eq_coe_basis _ u).symm
  rw [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, h]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hst : s.card = t.card
  · rw [Finset.sum_eq_single (⟨s, hst⟩ : Set.powersetCard m t.card)]
    · simp [directSum, hst]
    · exact fun u _ hu => if_neg fun h => hu (Subtype.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine (dif_neg hst).trans (Finset.sum_eq_zero fun u _ => if_neg fun h => ?_).symm
    exact hst (h ▸ u.2)

/-- Property. The direct sum of all compound matrices of a product is the product of those of the
factors. -/
theorem directSum_mul [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix m n R) :
    directSum (A * B) = directSum A * directSum B := by
  rw [directSum_eq_toMatrix, directSum_eq_toMatrix, directSum_eq_toMatrix, Matrix.mulVecLin_mul,
    ← LinearMap.toMatrix_comp, ← AlgHom.comp_toLinearMap, ExteriorAlgebra.map_comp_map]

/-- Property. The direct sum of all compound matrices of the identity matrix is the identity
matrix. -/
theorem directSum_one [Fintype n] : directSum (1 : Matrix n n R) = 1 := by
  rw [directSum_eq_toMatrix, Matrix.mulVecLin_one, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id,
    LinearMap.toMatrix_id]

/-- Value. Between a set of rows and a set of columns of different sizes the entry is `0`. -/
theorem directSum_of_card_ne (A : Matrix m n R) {s : Finset m} {t : Finset n}
    (h : s.card ≠ t.card) : directSum A s t = 0 := by
  simp [directSum, h]

/-- Link. Between `k` rows and `k` columns the entry is that of the `k`-th compound matrix. -/
theorem directSum_powersetCard (k : ℕ) (A : Matrix m n R) (s : Set.powersetCard m k)
    (t : Set.powersetCard n k) : directSum A s.1 t.1 = compound k A s t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, rfl⟩ := t
  exact dif_pos hs

/-- Example. Of the matrix with the rows `(1, 2, 3)` and `(4, 5, 6)`, the minor on both rows and on
the first and the third column is `1 * 6 - 3 * 4 = -6`. -/
theorem directSum_example :
    directSum !![(1 : ℤ), 2, 3; 4, 5, 6] {0, 1} {0, 2} = -6 := by
  have h₁ : ![0, 1] = ⇑(({0, 1} : Finset (Fin 2)).orderEmbOfFin (k := 2) rfl) :=
    Finset.orderEmbOfFin_unique _ (by decide) (by decide)
  have h₂ : ![0, 2] = ⇑(({0, 2} : Finset (Fin 3)).orderEmbOfFin (k := 2) rfl) :=
    Finset.orderEmbOfFin_unique _ (by decide) (by decide)
  refine (directSum_powersetCard 2 _ ⟨{0, 1}, rfl⟩ ⟨{0, 2}, rfl⟩).trans ?_
  simp [compound, ← h₁, ← h₂, Matrix.det_fin_two]

end Published2.CompoundMatrix.Sanity
