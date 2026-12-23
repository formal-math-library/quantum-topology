import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Invariant
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Coassociativity
import Canon.StandardForms.CompactQuantumGroup.Haar.Statements

/-!
# The Haar state of a compact quantum group: proof
-/

noncomputable section

open CStarAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

/-- On a nonzero compact quantum group every state has its two slice maps and exactly one state is
invariant under the comultiplication.

Route: the source quotes the theorem from Woronowicz. The slice maps of a state come from its GNS
vector (`exists_slices`). Coassociativity, in the form of `exists_comulTensorId`, makes the
convolution of states associative (`conv_assoc_of_coassoc`); the involution moves `Δ a` to the
right in the cancellation conditions (`dense_span_mul_comul_of_comul_mul`); existence is
Van Daele's argument rather than Woronowicz's, which needs separability: Cesàro means, the passage
from a mean of states to each state by cancellation and weak-* compactness, with uniqueness from the
two invariances (`existsUnique_invariant_of_conv_assoc`). -/
theorem existsUnique_isHaarState_proved {A : Type u} [CStarAlgebra A] [Nontrivial A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    (∀ φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ →
      ∃ L R : CStarMinTensor A A →L[ℂ] A, IsSlicePair φ L R) ∧
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h := by
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  exact ⟨fun φ hφ => let ⟨L, R, hL, hR⟩ := exists_slices hφ; ⟨L, R, hL, hR⟩,
    existsUnique_isHaarState_of_coassoc
      (L := ⟨{ toFun := Γ, map_add' := map_add _, map_smul' := map_smul _ }, map_continuous Γ⟩)
      hΓ hco hΔ.dense_left hΔ.dense_right⟩

end StandardForms.CompactQuantumGroup

end
