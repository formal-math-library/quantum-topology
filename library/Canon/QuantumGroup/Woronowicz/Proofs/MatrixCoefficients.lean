import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.CoefficientAlgebra
import Canon.QuantumGroup.Woronowicz.Statements

/-!
# The Hopf `*`-algebra of matrix coefficients

Woronowicz's theorem that the coefficients of the irreducible finite-dimensional unitary
corepresentations of a compact matrix quantum group form a dense Hopf `*`-subalgebra.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar
open scoped TensorProduct

universe u

namespace CompactMatrixQuantumGroup

/-- The irreducible coefficients in the two spellings. -/
theorem matrixCoefficients_eq_irredSpan {A : Type u} [CStarAlgebra A]
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : matrixCoefficients Δ = irredSpan Δ := by
  unfold matrixCoefficients irredSpan
  congr 1
  ext x
  constructor
  · rintro ⟨m, v, hv, hi, i, j, rfl⟩
    exact ⟨m, v, hv.comul_apply, hv.mem_unitary, ⟨⟨⟨0, hi.1⟩⟩, fun T hT => hi.2 T hT⟩, i, j, rfl⟩
  · rintro ⟨m, v, hv, hvu, hi, i, j, rfl⟩
    exact ⟨m, v, ⟨hvu, hv⟩, ⟨Fin.pos_iff_nonempty.2 hi.nonempty, fun T hT => hi.eq_smul_one T hT⟩,
      i, j, rfl⟩

/-- The matrix coefficients of a compact matrix quantum group form a dense Hopf `*`-subalgebra.

Route: the cancellation conditions of a compact quantum group are
`QuantumHaar.dense_span_inl_mul_comul` and `QuantumHaar.dense_span_inr_mul_comul`; with them the
Haar state is `QuantumHaar.exists_haar`. Woronowicz's unitarisation of an invertible
corepresentation is `QuantumHaar.exists_unitarise`; every irreducible one is a compression of a
product of the generators and their conjugates (`QuantumHaar.IsIrred.isGood`), so that the
coefficients are closed under the star (`QuantumHaar.star_mem_irredSpan`); every finite-dimensional
one is a sum of irreducibles (`QuantumHaar.mem_irredSpan`), which gives the algebra and the density
(`QuantumHaar.dense_goodSpan`); the orthogonality relations give dual elements for the pairing by
the Haar state (`QuantumHaar.IsIrred.exists_dual_mul`) and so a basis (`QuantumHaar.coeffBasis`), on
which counit and antipode are defined (`QuantumHaar.coeffCounit`, `QuantumHaar.coeffAntipode`).
Departure: the injectivity of the algebraic tensor square is that of the minimal tensor product
(`CStarMinTensor.ofAlgTensor_injective`), not the faithfulness of the Haar state. -/
theorem exists_hopfStarSubalgebra_matrixCoefficients_proved {A : Type u} [CStarAlgebra A]
    [Nontrivial A] {n : ℕ} {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S := by
  have hbar : IsUnit (u.map star) := isUnit_map_star_of_transpose hu.isUnit_transpose
  obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan hu.comul_apply hu.dense_adjoin)
    (dense_span_inl_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
    (dense_span_inr_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
  have hd := dense_goodSpan hh hl hu.comul_apply hu.isUnit hbar hu.dense_adjoin
  have hle : goodSpan Δ ≤ irredSpan Δ := Submodule.span_le.2 (by
    rintro _ ⟨m, v, hv, i, j, rfl⟩
    exact mem_irredSpan hv.comul hv.mem_unitary i j)
  refine ⟨coeffAlgebra hh hl hd, ?_, hd.mono hle, coeffTensor_injective hh hl hd,
    coeffComul hh hl hd, coeffCounit hh hl hd, coeffAntipode hh hl hd,
    coeffTensor_comulLin hh hl hd, coeffComulLin_coassoc hh hl hd,
    coeffCounitLin_rTensor hh hl hd, coeffCounitLin_lTensor hh hl hd,
    coeffAntipode_rTensor hh hl hd, coeffAntipode_lTensor hh hl hd⟩
  rw [matrixCoefficients_eq_irredSpan]
  rfl

end CompactMatrixQuantumGroup
