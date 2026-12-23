import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup

/-!
# The Hopf `*`-algebra of a compact quantum group
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

/-- The span of the entries of the finite-dimensional irreducible unitary corepresentations of a
nonzero compact quantum group is a norm-dense unital `*`-subalgebra on which the restricted
comultiplication makes a Hopf `*`-algebra.

Catalogue: qt-thm-w-std-matrix-coefficients-of-a-compact-matrix-quantum
See more: bdv-ergodic-coactions-with p.6 -/
theorem exists_hopfStarSubalgebra_matrixCoefficients {A : Type u} [CStarAlgebra A] [Nontrivial A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S :=
  sorry

end StandardForms.CompactQuantumGroup

end
