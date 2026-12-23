/-
Statements on the topological vertex.
-/
import Canon.SymmetricFunction.LittlewoodRichardson
import Canon.SymmetricFunction.TopologicalVertex

/-!
# Statements on the topological vertex
-/

noncomputable section

namespace TopologicalVertex

open SymmetricFunction

/-- The combinatorial topological vertex is invariant under cyclic permutations of its three
partitions, in `ℚ((t))`.

Catalogue: qt-thm-w-cyclic-symmetry-of-the-combinatorial-topological
First proved or stated (we believe): Aganagic, Klemm, Mariño, Vafa (2003), The topological vertex; Okounkov, Reshetikhin, Vafa (2003), Quantum Calabi-Yau and classical crystals. -/
theorem vertexSeries_cyclic (lam μ ν : YoungDiagram) :
    vertexSeries lam μ ν = vertexSeries μ ν lam ∧
      vertexSeries μ ν lam = vertexSeries ν lam μ :=
  sorry

/-- The invariants of the Hopf link and of the unknot are not zero, the former is a sum of products
of skew Schur functions, and the topological vertex is the expression in these invariants with
Littlewood–Richardson coefficients.

Catalogue: qt-thm-w-topological-vertex-in-terms-of-hopf-link-invaria
First proved or stated (we believe): Aganagic, Klemm, Mariño, Vafa (2003), The topological vertex; Okounkov, Reshetikhin, Vafa (2003), Quantum Calabi-Yau and classical crystals; Zhou (2003), A conjecture on Hodge integrals. -/
theorem vertex_eq_hopfLinkW (lam μ ν : YoungDiagram) :
    unknotW μ ≠ 0 ∧ hopfLinkW lam μ ≠ 0 ∧
      hopfLinkW lam μ = RatFunc.X ^ (lam.kappa + μ.kappa) *
        ∑ᶠ η : YoungDiagram,
          shiftedEval ⊥ (skewSchur ℚ lam.transpose η) *
            shiftedEval ⊥ (skewSchur ℚ μ.transpose η) ∧
      {x : YoungDiagram × YoungDiagram × YoungDiagram |
        lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ν.transpose ≠ 0}.Finite ∧
      vertex lam μ ν = RatFunc.X ^ (μ.kappa + ν.kappa) *
        ∑ᶠ x : YoungDiagram × YoungDiagram × YoungDiagram,
          ((lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ν.transpose : ℤ) : RatFunc ℚ) *
            hopfLinkW μ.transpose x.2.1 * hopfLinkW μ x.2.2 / unknotW μ :=
  sorry

end TopologicalVertex
