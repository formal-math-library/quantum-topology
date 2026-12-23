import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup
import Canon.StandardForms.CompactQuantumGroup.Slice

/-!
# The Haar state of a compact quantum group
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

/-- On a nonzero compact quantum group every state has its two slice maps, the bounded linear maps
with `a ⊗ b ↦ φ b • a` and `a ⊗ b ↦ φ a • b`, and exactly one state is invariant under the
comultiplication.  Neither a fundamental corepresentation nor separability is assumed.

Catalogue: qt-thm-w-std-haar-state-on-a-compact-matrix-quantum-group
See more: bdv-ergodic-coactions-with p.5 -/
theorem existsUnique_isHaarState {A : Type u} [CStarAlgebra A] [Nontrivial A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    (∀ φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ →
      ∃ L R : CStarMinTensor A A →L[ℂ] A, IsSlicePair φ L R) ∧
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h :=
  sorry

end StandardForms.CompactQuantumGroup

end
