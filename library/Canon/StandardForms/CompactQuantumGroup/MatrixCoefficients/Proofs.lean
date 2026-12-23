import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Coassociative
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Existence
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Coassociativity
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.HopfAlgebra
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularBlocks
import Canon.QuantumGroup.Woronowicz.Proofs.MatrixCoefficients
import Canon.StandardForms.CompactQuantumGroup.MatrixCoefficients.Statements

/-!
# The Hopf `*`-algebra of a compact quantum group

The matrix coefficients of a compact quantum group form a dense Hopf `*`-subalgebra.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

/-- The matrix coefficients of a compact quantum group form a dense Hopf `*`-subalgebra.

Route: the page cites Woronowicz and Maes–Van Daele and proves nothing. The Haar state is
`exists_invariant_of_conv_assoc` over `conv_assoc_of_coassoc`; Woronowicz's regular corepresentation
is used through its pairings on the GNS space rather than as a multiplier, and the spectral blocks
of its compact intertwiners give unitary matrices without null row combination whose entries span a
dense subspace (`dense_span_rows_nondegenerate_entries`); such matrices have invertible conjugates
(`isGood_of_rows_nondegenerate`, in place of the generating matrix of the compact matrix case); the
orthogonality relations then give the Hopf algebra (`exists_hopfStarSubalgebra_of_dense`). -/
theorem exists_hopfStarSubalgebra_matrixCoefficients_proved {A : Type u} [CStarAlgebra A]
    [Nontrivial A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S := by
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  have hassoc := fun φ ψ χ => conv_assoc_of_coassoc (Δ := Δ) (L := homCLM Γ) hΓ hco
    (φ := φ) (ψ := ψ) (χ := χ)
  have hL := dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left
  have hR := dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right
  obtain ⟨h, hh, hr, hl⟩ := exists_invariant_of_conv_assoc hassoc hL hR
  obtain ⟨S, hS, hdense, hHopf⟩ := exists_hopfStarSubalgebra_of_dense hh hr hl
    (dense_span_rows_nondegenerate_entries hh hl hΓ hco hL hR)
  exact ⟨S, by rw [hS, matrixCoefficients_eq_irredSpan], hdense, hHopf⟩

end StandardForms.CompactQuantumGroup

end
