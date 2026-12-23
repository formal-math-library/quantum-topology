import Canon.Published.CompactQuantumGroup.ConcreteTensorCategory.Sanity
import Canon.Published.FreeOrthogonal.RepresentationCategory

/-!
# Tests of the representation category of a free orthogonal quantum group

It is the smallest concrete tensor category that contains the vector `t_F`, and its morphisms are
intertwiners of the fundamental corepresentation.
-/

namespace Published.FreeOrthogonal.RepresentationCategorySanity

open CompactQuantumGroup Matrix Kronecker

variable {n : ℕ}

/-- The vector `t_F` is a morphism from the trivial corepresentation. -/
theorem cupMatrix_mem (F : Matrix (Fin n) (Fin n) ℂ) :
    cupMatrix F 0 0 ∈ (representationCategory F).hom 0 2 :=
  cupMatrix_mem_temperleyLieb (r := 0) (s := 0)

theorem cupMatrix_mem_of_mem {F : Matrix (Fin n) (Fin n) ℂ} {C : ConcreteTensorCategory n}
    (h : cupMatrix F 0 0 ∈ C.hom 0 2) (r s : ℕ) : cupMatrix F r s ∈ C.hom (r + s) (r + 2 + s) := by
  have h1 := C.tensor_mem (C.tensor_mem (C.one_mem r) h) (C.one_mem s)
  have h2 : cupMatrix F r s = (((1 : Matrix (Fin r → Fin n) (Fin r → Fin n) ℂ) ⊗ₖ
      cupMatrix F 0 0).reindex (Fin.appendEquiv r 2) (Fin.appendEquiv r 0) ⊗ₖ
        (1 : Matrix (Fin s → Fin n) (Fin s → Fin n) ℂ)).reindex (Fin.appendEquiv (r + 2) s)
          (Fin.appendEquiv r s) := by
    ext x y
    obtain ⟨⟨x, q'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨p', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv _).symm.surjective x
    obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    have h3 : cupMatrix F r s (Fin.append (Fin.append p' ![a, b]) q') (Fin.append p q) =
        (if p' = p then 1 else 0) * F b a * if q' = q then 1 else 0 := by
      rw [cupMatrix_append]
      by_cases hp : p' = p <;> by_cases hq : q' = q <;> simp [hp, hq]
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      kronecker_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    refine h3.trans (congrArg₂ (· * ·) ?_ rfl)
    exact congrArg₂ (· * ·) rfl (toMatrix_cupAt_zero_zero F a b _).symm
  rw [h2]
  exact h1

/-- It is the smallest concrete tensor category that contains `t_F`. -/
theorem hom_le {F : Matrix (Fin n) (Fin n) ℂ} {C : ConcreteTensorCategory n}
    (h : cupMatrix F 0 0 ∈ C.hom 0 2) (k l : ℕ) :
    (representationCategory F).hom k l ≤ C.hom k l := fun _ hT =>
  mem_temperleyLieb.1 hT C.hom (cupMatrix_mem_of_mem h) C.one_mem
    (fun _ _ _ _ hS _ hT => C.mul_mem hT hS) fun _ _ _ => C.conjTranspose_mem

/-- The morphisms are intertwiners between the tensor powers of the fundamental corepresentation. -/
theorem hom_le_intertwiners (F : GL (Fin n) ℂ) (k l : ℕ) :
    (representationCategory F.1).hom k l ≤ (ConcreteTensorCategorySanity.intertwiners
      (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).1).hom k l := fun _ hT =>
  map_mul_wordPower (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).1
    (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).2 hT

end Published.FreeOrthogonal.RepresentationCategorySanity
