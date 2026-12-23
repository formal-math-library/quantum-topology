import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Corepresentation
import Canon.StandardForms.CompactQuantumGroup
import Canon.StandardForms.CompactQuantumGroup.Compression
import Canon.StandardForms.CompactQuantumGroup.Corepresentation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Decomposition of unitary corepresentations
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

/-- Let `(A, Δ)` be given by a square matrix `u` of size `n ≥ 1` over the unital C*-algebra `A`
that makes it a compact matrix quantum group (its entries generate a dense `*`-subalgebra, `Δ` maps
them by `u_ij ↦ ∑ u_ik ⊗ u_kj`, and `u` and the matrix of adjoints are invertible; the zero
algebra is allowed), or let it be any compact quantum group.  Every unitary corepresentation `v` on
a Hilbert space `H` is an orthogonal direct sum of irreducible ones on finite-dimensional spaces:
`H` has nonzero finite-dimensional pairwise orthogonal subspaces with dense span whose projections
intertwine `v` with itself and on each of which the compression of `v` is an irreducible unitary
corepresentation.  In particular an irreducible `v` has a finite-dimensional space.

Catalogue: qt-thm-w-std-decomposition-of-unitary-corepresentations-of-co
See more: bdv-ergodic-coactions-with p.6
Convention: besides a matrix u of size n ≥ 1 with Woronowicz's three conditions, which the zero algebra meets, any compact quantum group is allowed, as in the cited page, so more is claimed; A and H lie in one universe, as both may be lifted into a common one. -/
theorem exists_irreducible_decomposition {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : (∃ (n : ℕ) (u : Matrix (Fin n) (Fin n) A),
      0 < n ∧ (Subsingleton A ∨ IsCompactMatrixQuantumGroup Δ u)) ∨ IsCompactQuantumGroup Δ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : 𝓜(ℂ, compactTensor H A)) (hv : IsUnitaryCorepresentation Δ v) :
    (∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ w : 𝓜(ℂ, compactTensor (K i) A), IsCompression v (K i) w ∧
          IsUnitaryCorepresentation Δ w ∧ IsIrreducibleCorepresentation w) ∧
    (IsIrreducibleCorepresentation v → FiniteDimensional ℂ H) :=
  sorry

end StandardForms.CompactQuantumGroup

end
