import Canon.Other.Proofs.Lemmas.Skein.Reduced.BasisAssembly
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Proof of Müller's basis theorem for reduced stated skein algebras
-/

noncomputable section

namespace Canon.Skein.ReducedStatedSkeinAlgebra

/-- Müller's basis theorem.
Route: departs from Karuo and Korinman, who compare with the basis of Costantino and Lê (their
Theorem 7.1, whose basis statement is not used here). Spanning: simple diagrams span
(`StatedSkeinAlgebra.span_simple_eq_top`) and corner words reduce them
(`span_signedMullerBasis_eq_top`). The inverse of a corner arc (their Lemma 2.11) is
`IsCornerChart.mk_chordArc_mul_cornerArc`; only the bad arcs themselves need to vanish
(`IsCornerChart.exists_mk_cornerArc_mul`), in place of their Lemma 2.14. Independence on a triangulated surface: the quantum trace kills the bad arcs
(`IdealTriangulation.IsQuantumTrace.apply_badArc_eq_zero`) and has different leading terms on the
diagrams (`linearIndepOn_signedMullerBasis_triangulated`); on discs with one or two marked points:
the counit of the bigon (`linearIndepOn_signedMullerBasis_disc`). The general surface is reduced to
these by `signedMullerBasis_of_cases`. -/
theorem signedMullerBasis_linearIndependent_and_span_proved (S : MarkedSurface)
    (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) (R : Type*) [CommRing R] (u : Rˣ) :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  have h := linearIndepOn_and_span_signedMullerBasis (ω := u⁻¹) S hS
  rwa [inv_inv] at h

end Canon.Skein.ReducedStatedSkeinAlgebra

end
