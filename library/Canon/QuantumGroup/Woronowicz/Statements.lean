import Canon.QuantumGroup.SUq.Algebra
import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Corepresentation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Woronowicz's theorems on compact matrix quantum groups

The Haar state, the decomposition of unitary corepresentations, the Hopf `*`-algebra of matrix
coefficients and the quantum group `SU_q(2)`, as recalled by Bichon, De Rijdt and Vaes.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor

universe u

namespace CompactMatrixQuantumGroup

/-- A nonzero compact matrix quantum group has exactly one Haar state.

Catalogue: qt-thm-w-haar-state-on-a-compact-matrix-quantum-group
First proved or stated (we believe): Woronowicz (1987), Compact matrix pseudogroups; Woronowicz (1991), A remark on compact matrix quantum groups.
See more: bdv-ergodic-coactions-with p.5 -/
theorem existsUnique_isHaarState {A : Type u} [CStarAlgebra A] [Nontrivial A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h :=
  sorry

/-- Every unitary corepresentation of a compact matrix quantum group is an orthogonal direct sum of
finite-dimensional irreducible unitary corepresentations: there are nonzero finite-dimensional
pairwise orthogonal subspaces with dense span whose projections are self-intertwiners and on which
the compressions, written in an orthonormal basis, are irreducible unitary corepresentations.
The algebra may be zero: every matrix of positive size over it meets Woronowicz's conditions on the
generators.

Catalogue: qt-thm-w-decomposition-of-unitary-corepresentations-of-co
First proved or stated (we believe): Woronowicz (1987), Compact matrix pseudogroups (finite-dimensional case); Woronowicz (1998), Compact quantum groups (general case).
See more: bdv-ergodic-coactions-with p.6
Convention: A and H lie in one universe, as both may be lifted into a common one. -/
theorem exists_irreducible_decomposition {A : Type u} [CStarAlgebra A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : Subsingleton A ∨ IsCompactMatrixQuantumGroup Δ u) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : 𝓜(ℂ, compactTensor H A))
    (hv : IsUnitaryCorepresentation Δ v) :
    ∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℂ (K i)) (w : Matrix (Fin m) (Fin m) A),
          (∀ k l, IsMatrixCoefficient v (b k : H) (b l : H) (w k l)) ∧
          IsUnitaryCorepMatrix Δ w ∧ IsIrreducibleMatrix w :=
  sorry

/-- The matrix coefficients of the irreducible finite-dimensional unitary corepresentations of a
nonzero compact matrix quantum group form a dense Hopf `*`-subalgebra.

Catalogue: qt-thm-w-matrix-coefficients-of-a-compact-matrix-quantum
First proved or stated (we believe): Woronowicz (1987), Compact matrix pseudogroups; Woronowicz (1991), A remark on compact matrix quantum groups; Woronowicz (1998), Compact quantum groups.
See more: bdv-ergodic-coactions-with p.6 -/
theorem exists_hopfStarSubalgebra_matrixCoefficients {A : Type u} [CStarAlgebra A] [Nontrivial A]
    {n : ℕ} {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S :=
  sorry

/-- For `q ∈ [-1, 1]`, `q ≠ 0`, unitarity of `!![α, -q γ*; γ, α*]` is equivalent to Woronowicz's
relations and bounds the norms of `α`, `γ` by one, and `(C(SU_q(2)), U)` is a compact matrix
quantum group, its comultiplication being the only unital `*`-homomorphism with the standard values
on `α` and `γ`.

Catalogue: qt-thm-w-su-q-2-is-a-compact-matrix-quantum-group
First proved or stated (we believe): Woronowicz (1987), Twisted SU(2) group.
See more: bdv-ergodic-coactions-with p.20 -/
theorem suq_isCompactMatrixQuantumGroup (q : ℝ) (h₀ : q ≠ 0) (h₁ : -1 ≤ q) (h₂ : q ≤ 1) :
    (∀ (B : Type u) [CStarAlgebra B] (a c : B),
      (!![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B) ↔
        star a * a + star c * c = 1 ∧ a * star a + (q : ℂ) ^ 2 • (c * star c) = 1 ∧
        star c * c = c * star c ∧ a * c = (q : ℂ) • (c * a) ∧
        a * star c = (q : ℂ) • (star c * a)) ∧
      (!![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B) →
        ‖a‖ ≤ 1 ∧ ‖c‖ ≤ 1)) ∧
    ∃ Δ : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q),
      IsCompactMatrixQuantumGroup Δ (SUqAlgebra.fund q) ∧ SUqAlgebra.HasComulFormulas q Δ ∧
        ∀ Δ' : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q),
          SUqAlgebra.HasComulFormulas q Δ' → Δ' = Δ :=
  sorry

end CompactMatrixQuantumGroup

end
