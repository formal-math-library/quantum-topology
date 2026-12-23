import Canon.Subfactor.ADE.Proofs.Existence
import Canon.Subfactor.ADE.Proofs.Uniqueness
import Canon.Subfactor.ADE.Proofs.UniquenessD
import Canon.Subfactor.ADE.Statements

/-!
# Proof of the uniqueness of the subfactors with principal graph `Aₙ` and `D₂ₙ`
-/

universe u

namespace Subfactor

open PointedGraph

/-- **Uniqueness for `Aₙ` and `D₂ₙ`.**

Route: existence from the subfactors of the connections on the two diagrams, moved into `R` by
the uniqueness of the hyperfinite factor, and for `A₂` from the trivial inclusion
(`exists_isPrincipalGraph_dynkinTypeA`, `exists_isPrincipalGraph_dynkinTypeD`). Uniqueness: in
index below `4` the subfactor has finite depth, so it is amenable and extremal and Popa's
generating tunnel makes its standard invariant a complete
invariant (`areConjugate_of_realisations`); the invariant is fixed by the dimensions, which are
closed walks in the graph, and the modulus, as the Jones projections generate it for `Aₙ` and as
for `D₂ₙ` one new element with phase `-1` is left (`areConjugate_of_dynkinTypeA`,
`areConjugate_of_dynkinTypeD`).
Departures: the invariant is compared as a λ-lattice, with no planar algebra or connection; that
the subfactor is hyperfinite is proved by Popa's construction, without Connes' theorem.

Catalogue: qt-thm-w-uniqueness-of-subfactors-with-principal-graph-a -/
theorem existsUnique_subfactor_dynkinTypeA_dynkinTypeD_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hyp : R.IsHyperfiniteB) (n : ℕ) (hn : 2 ≤ n) :
    ((∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeA n)) ∧
        ∀ N₁ N₂, VonNeumannAlgebra.IsPrincipalGraph N₁ R (dynkinTypeA n) →
          VonNeumannAlgebra.IsPrincipalGraph N₂ R (dynkinTypeA n) →
          AreConjugate N₁ R N₂ R) ∧
      ((∃ N, VonNeumannAlgebra.IsPrincipalGraph N R (dynkinTypeD (2 * n))) ∧
        ∀ N₁ N₂, VonNeumannAlgebra.IsPrincipalGraph N₁ R (dynkinTypeD (2 * n)) →
          VonNeumannAlgebra.IsPrincipalGraph N₂ R (dynkinTypeD (2 * n)) →
          AreConjugate N₁ R N₂ R) := by
  refine ⟨⟨?_, fun N₁ N₂ h₁ h₂ => areConjugate_of_dynkinTypeA hn hyp hyp h₁ h₂⟩,
    ⟨?_, fun N₁ N₂ h₁ h₂ => areConjugate_of_dynkinTypeD hn hyp hyp h₁ h₂⟩⟩
  · exact exists_isPrincipalGraph_dynkinTypeA R hR hyp hn
  · exact exists_isPrincipalGraph_dynkinTypeD R hR hyp hn

end Subfactor
