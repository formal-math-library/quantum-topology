import Canon.Lemmas.Links.CompactQuantumGroup.Representatives
import Canon.Published.CompactQuantumGroup.CoefficientAlgebra

/-!
# The basis of coefficients of a compact quantum group

The coefficients of representatives of the irreducible corepresentations of a compact quantum group
form a basis of the coefficient algebra.

## Main definitions

* `Published.CompactQuantumGroup.coefficientBasis hΔ hu`: the basis.
-/

noncomputable section

open CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup Published.QuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  (hΔ : IsCompactQuantumGroup Δ) {ι : Type*} {d : ι → ℕ}
  {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A}

/-- The coefficients of inequivalent irreducible corepresentations are linearly independent. -/
theorem linearIndependent_coefficient (hu : IsInequivalentIrreducible Δ u) :
    LinearIndependent ℂ fun p : Σ x, Fin (d x) × Fin (d x) =>
      coefficient hΔ (hu.isUnitaryCorepMatrix p.1) p.2.1 p.2.2 :=
  .of_comp (coefficientAlgebra hΔ).subtype.toAlgHom.toLinearMap (linearIndependent_entries hΔ hu)

/-- The coefficients of representatives of the irreducible corepresentations span. -/
theorem top_le_span_coefficient (hu : IsRepresentativeSystem Δ u) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) =>
      coefficient hΔ (hu.isUnitaryCorepMatrix p.1) p.2.1 p.2.2) := fun a _ => by
  have h : matrixCoefficients Δ ≤ (Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) =>
      coefficient hΔ (hu.isUnitaryCorepMatrix p.1) p.2.1 p.2.2)).map
        (coefficientAlgebra hΔ).subtype.toAlgHom.toLinearMap := by
    rw [matrixCoefficients_eq_span hu, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨p, rfl⟩, rfl⟩
  obtain ⟨b, hb, hab⟩ := h a.2
  exact (Subtype.ext hab : b = a) ▸ hb

/-- The *basis of coefficients* of the coefficient algebra: the coefficients `u^x_ij` of
representatives `u^x` of the irreducible corepresentations.

See more: bdv-ergodic-coactions-with p.15
See more: bdv-ergodic-coactions-with p.6 -/
def coefficientBasis (hu : IsRepresentativeSystem Δ u) :
    Module.Basis (Σ x, Fin (d x) × Fin (d x)) ℂ (coefficientAlgebra hΔ) :=
  .mk (linearIndependent_coefficient hΔ hu.toIsInequivalentIrreducible)
    (top_le_span_coefficient hΔ hu)

end Published.CompactQuantumGroup

end
