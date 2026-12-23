import Canon.Published.CompactQuantumGroup.CoefficientAlgebra.Sanity
import Canon.Published.CompactQuantumGroup.CoefficientBasis
import Canon.Published.CompactQuantumGroup.RepresentativeSystem.Sanity

/-!
# Tests of the basis of coefficients of a compact quantum group

The comultiplication of the elements of the basis is that of the entries of corepresentations. The
squares of the dimensions of the irreducible corepresentations of a finite group sum to its order.
For the group with two elements the basis consists of the characters.
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u v

namespace Published.CompactQuantumGroup.CoefficientBasisSanity

/-- Property. The elements of the basis are the entries of the representatives. -/
theorem coefficientBasis_apply {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : IsCompactQuantumGroup Δ) {ι : Type v} {d : ι → ℕ}
    {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A} (hu : IsRepresentativeSystem Δ u) (x : ι)
    (i j : Fin (d x)) : (coefficientBasis hΔ hu ⟨x, i, j⟩ : A) = u x i j := by
  rw [coefficientBasis, Module.Basis.mk_apply]
  rfl

/-- Property. The comultiplication of an element of the basis. -/
theorem comul_coefficientBasis {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : IsCompactQuantumGroup Δ) {ι : Type v} {d : ι → ℕ}
    {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A} (hu : IsRepresentativeSystem Δ u) (x : ι)
    (i j : Fin (d x)) : Δ (coefficientBasis hΔ hu ⟨x, i, j⟩) =
      ∑ k, tmul (coefficientBasis hΔ hu ⟨x, i, k⟩ : A) (coefficientBasis hΔ hu ⟨x, k, j⟩ : A) := by
  simp only [coefficientBasis, Module.Basis.mk_apply]
  exact (hu.isUnitaryCorepMatrix x).comul_apply i j

/-! ## Finite groups -/

open FinitePoints StandardForms.CompactQuantumGroupSanity CoefficientAlgebraSanity

/-- Example. For a finite group the squares of the dimensions of the irreducible corepresentations
sum to the order of the group. -/
theorem sum_dim_sq {M : Type} [Fintype M] [DecidableEq M] [Group M] {ι : Type v} [Fintype ι]
    {d : ι → ℕ} {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) (M → ℂ)}
    (hu : IsRepresentativeSystem (comul fun x y : M => x * y) u) :
    ∑ x, d x ^ 2 = Fintype.card M := by
  have hΔ : IsCompactQuantumGroup (comul fun x y : M => x * y) :=
    isCompactQuantumGroup_of_group mul_assoc mul_right_injective mul_left_injective
  let e : coefficientAlgebra hΔ ≃ₗ[ℂ] (M → ℂ) :=
    .ofBijective (coefficientAlgebra hΔ).subtype.toAlgHom.toLinearMap ⟨Subtype.val_injective,
      fun f => ⟨⟨f, coefficientAlgebra_eq_top hΔ ▸ StarSubalgebra.mem_top⟩, rfl⟩⟩
  have h := Module.finrank_eq_card_basis ((coefficientBasis hΔ hu).map e)
  simpa [Fintype.card_sigma, ← sq, eq_comm] using h

/-- Example. For the group with two elements the basis consists of the two characters. -/
theorem coefficientBasis_characters (x : Fin 2) :
    (coefficientBasis (isCompactQuantumGroup_of_group (op := fun x y : Fin 2 => x + y) add_assoc
      add_right_injective add_left_injective)
        RepresentativeSystemSanity.isRepresentativeSystem_characters ⟨x, 0, 0⟩ : Fin 2 → ℂ) =
      ![1, ![1, -1]] x := by
  rw [coefficientBasis, Module.Basis.mk_apply]
  rfl

end Published.CompactQuantumGroup.CoefficientBasisSanity

end
