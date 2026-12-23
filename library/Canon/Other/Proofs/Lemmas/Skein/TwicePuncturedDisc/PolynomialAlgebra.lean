import Canon.Other.Proofs.Lemmas.Skein.Diagram.Polynomials
import Canon.Other.Proofs.Lemmas.Skein.Diagram.MulticurveBasis
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.StandardLoops

/-!
# The skein algebra of the twice-punctured disc is a polynomial algebra

Every nontrivial simple closed curve of the twice-punctured disc is isotopic to one of the three
standard loops and every three numbers of parallel copies of them occur in a simple diagram, so
the multicurve basis makes the skein algebra the polynomial algebra on the three loops.
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single mapDomain)

namespace Canon.Skein.TwicePuncturedDisc

/-- The skein algebra of the twice-punctured disc is the polynomial algebra on the two inner
loops and the outer loop, given the multicurve basis. -/
theorem exists_mvPolynomial_algEquiv (R : Type*) [CommRing R] (A : Rˣ)
    (hfree : ∀ c : Multicurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc →
        FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval),
      (∀ q, ∃ D : SimpleDiagram 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc,
        (Quot.mk _ D : Multicurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) = q ∧
          D.IsFramedLift (fun x => (x, ⟨1 / 2, by norm_num, by norm_num⟩)) (c q)) →
      ∃ b : Module.Basis (Multicurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) R
          (SkeinModule (thickeningOrientation orientation) R A),
        ∀ q, b q = SkeinModule.mk (thickeningOrientation orientation) R A (c q)) :
    ∃ e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A,
      e (MvPolynomial.X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift ∧
      e (MvPolynomial.X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift ∧
      e (MvPolynomial.X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift := by
  obtain ⟨hspan, hind⟩ := SkeinAlgebra.span_and_linearIndependent_flatLift orientation hfree
  have hdiag : ∀ n : Fin 3 →₀ ℕ,
      mapDomain (fun i => Quot.mk SimpleClosedCurve.IsIsotopic (standardLoop i)) n ∈
        Set.range SimpleDiagram.exponent := fun n => by
    obtain ⟨D, ε, hε⟩ := exists_simpleDiagram_standardLoop n
    refine ⟨D, ?_⟩
    rw [SimpleDiagram.exponent]
    simp only [fun k => Quot.sound (hε k)]
    rw [Equiv.sum_comp ε fun p : Σ i, Fin (n i) =>
      single (Quot.mk SimpleClosedCurve.IsIsotopic (standardLoop p.1)) 1, Fintype.sum_sigma,
      Finsupp.mapDomain, Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _]
    simp
  obtain ⟨e, he⟩ := SkeinAlgebra.exists_mvPolynomial_algEquiv orientation R A standardLoop
    injective_mk_standardLoop
    exists_isIsotopic_standardLoop hdiag hspan hind
  exact ⟨e, he 0, he 1, he 2⟩

end Canon.Skein.TwicePuncturedDisc

end
