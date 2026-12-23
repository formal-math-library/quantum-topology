import Canon.Subfactor.Amenable
import Canon.LambdaLattice.PrincipalGraph

/-!
# Statements on the norm of the principal graph

Here a subfactor is an inclusion `N ≤ M` of von Neumann algebras on one Hilbert space, both
factors of type II₁; its principal graph and its depth are those of `N` seen as a subalgebra of
the algebra `M`, which is written `Subalgebra.comap M.toSubalgebra.val N.toSubalgebra`.

A λ-lattice is Popa's: its union carries a trace that the conditional expectations preserve. The
lattices of commuting squares without such a trace, among them the standard invariants of the
subfactors that are not extremal, satisfy the inequality too; that is a theorem of its own,
`Subfactor.sq_graphNorm_latticePrincipalGraph_le`. The equality at finite depth needs the trace: the
weighted tensor lattices `CommutingSquareLattice.weighted` have one double edge as principal graph,
and every real number `d ≥ 2` as modulus.
-/

open scoped ENNReal

namespace Subfactor

universe u v w

/-- **The squared norm of the principal graph and the index.** Let `N ≤ M` be a subfactor of
factors of type II₁ of finite index. Then the subfactor has a principal graph, and every
principal graph `Γ` of it has `‖Γ‖² ≤ [M : N]`; if the subfactor has finite depth, then
`‖Γ‖² = [M : N]`, and so the subfactor is amenable. Likewise, the principal graph `Γ` of a
standard λ-lattice with `λ⁻¹ = d²` has `‖Γ‖² ≤ d²`; if the lattice has finite depth, then
`‖Γ‖² = d²`, and so the lattice is amenable.

Catalogue: qt-thm-norm-of-a-finite-principal-graph-is-the-index

First proved or stated (we believe): Goodman, de la Harpe, Jones (1989), Coxeter graphs and towers of algebras.
See more: jones-morrison-snyder-index-5 p.8
Convention: the λ-lattices are Popa's, which carry a trace: without one the equality at finite depth can fail. The inequality without a trace, which covers the standard invariants of the subfactors that are not extremal, is `Subfactor.sq_graphNorm_latticePrincipalGraph_le`. -/
theorem sq_graphNorm_le_jonesIndex :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        VonNeumannAlgebra.jonesIndex N M ≠ ⊤ →
        (∃ (V : Type u) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) ∧
        ∀ (V : Type v) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
          Γ.graphNorm ^ 2 ≤ VonNeumannAlgebra.jonesIndex N M ∧
            (IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) →
              Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M ∧ IsAmenable N M)) ∧
      ∀ (𝔄 : Type w) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        (L : LambdaLattice 𝔄), L.IsStandard →
        L.principalGraph.graphNorm ^ 2 ≤ ENNReal.ofReal (L.modulus ^ 2) ∧
          (L.HasFiniteDepth →
            L.principalGraph.graphNorm ^ 2 = ENNReal.ofReal (L.modulus ^ 2) ∧ L.IsAmenable) :=
  sorry

end Subfactor
