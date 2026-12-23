/-
Proof of the formula of the topological vertex in the invariants of the Hopf link.
-/
import Canon.SymmetricFunction.TopologicalVertex.Proofs.Cyclic
import Canon.Lemmas.TopologicalVertex.HopfLink

/-!
# The topological vertex through the invariants of the Hopf link
-/

noncomputable section

namespace TopologicalVertex

open SymmetricFunction

/-- The invariants of the Hopf link and of the unknot are not zero, the former is a sum of products
of skew Schur functions, and the topological vertex is the expression in these invariants with
Littlewood–Richardson coefficients.

Route: Okounkov–Reshetikhin–Vafa's comparison of the two forms of the vertex.  Cyclic symmetry
(`vertexSeries_cyclic_proved`) is carried to `ℚ(q^(1/2))` by the embedding in `ℚ((t))`
(`expansion_vertex`).  The transposition rule at `q^ρ` (`shiftedEval_schur_transpose`) and the sum
formula for the Hopf link (`hopfLinkW_eq_finsum_of_cyclic`) are read from vertices with an empty
partition; the expansion of skew Schur functions with Littlewood–Richardson coefficients
(`skewSchur_eq_finsum_lrCoeff`) in `C_(νλμ)` gives the vertex (`vertex_eq_finsum_of_cyclic`).
Departure: that expansion is proved from the finite identity of Cauchy
(`completePoly_eq_cauchyPoly`) in place of the Hall inner product, and the non-vanishing of the
invariants from the positivity of the series in `t` (`shiftedEvalSeries_schur_ne_zero`). -/
theorem vertex_eq_hopfLinkW_proved (lam μ ν : YoungDiagram) :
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
            hopfLinkW μ.transpose x.2.1 * hopfLinkW μ x.2.2 / unknotW μ := by
  have hcyc : ∀ a b c : YoungDiagram, vertex a b c = vertex b c a := fun a b c =>
    expansion.injective (by
      rw [expansion_vertex, expansion_vertex]
      exact (vertexSeries_cyclic_proved a b c).1)
  exact ⟨shiftedEval_schur_ne_zero ⊥ μ,
    mul_ne_zero (shiftedEval_schur_ne_zero ⊥ lam) (shiftedEval_schur_ne_zero lam μ),
    hopfLinkW_eq_finsum_of_cyclic hcyc lam μ, finite_setOf_lrCoeff_mul_ne_zero lam ν.transpose,
    vertex_eq_finsum_of_cyclic hcyc lam μ ν⟩

end TopologicalVertex
