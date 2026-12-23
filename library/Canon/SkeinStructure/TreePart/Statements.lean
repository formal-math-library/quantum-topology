/-
The tree part of the Kontsevich integral of a zero-framed knot: statement.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.SkeinStructure.Strut

/-!
# The part without loops

With all legs of one colour a connected tree has no value beyond the strut, and the strut carries
half the framing; so a knot with framing zero has no tree part.

## Main statements

* `SkeinStructure.openIntegral_treePart_eq_zero`: the tree part vanishes.
-/

open scoped Manifold
open Jacobi

noncomputable section

namespace SkeinStructure

/-- **A zero-framed knot has no tree part.**  The series `χ⁻¹ Z(K)` has constant term `1` and the
part without loops of its logarithm, for the disjoint union, is zero.  Over any field of
characteristic zero a connected tree of degree at least `2` with legs of one colour vanishes
modulo AS and IHX.  The term of degree one of `χ⁻¹` of the integral with framing `w` is `w / 2`
times the strut, the diagram with two legs and no trivalent vertex, hence zero for framing zero.

Catalogue: qt-thm-w-step-tree-part-knot-vanishes
Convention: a knot of the sphere is represented by a Morse knot of `ℝ³`; the coefficients of the integral are complex. -/
theorem openIntegral_treePart_eq_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) :
    GradedCompletion.component _ 0 (Kontsevich.openIntegral K) = 1 ∧
      loopPart ℂ 0 (GradedCompletion.log (Kontsevich.openIntegral K)) = 0 ∧
      (∀ (k : Type) [Field k] [CharZero k] [Invertible (2 : k)]
        (x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.asterisk))
        (d : ℕ), 2 ≤ d → GradedCompletion.component _ d (loopPart k 0 x) = 0) ∧
      GradedCompletion.component _ 1 (GradedCompletion.log (Kontsevich.openIntegral K)) = 0 ∧
      ∀ (w : Fin 1 → ℤ),
        (∃! Y : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
          completedSymmetrization ℂ Y =
            ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w)) ∧
        ∀ Y : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
          completedSymmetrization ℂ Y =
              ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w) →
            GradedCompletion.component _ 1 Y = ((w 0 : ℂ) / 2) • strut ℂ :=
  sorry

end SkeinStructure

end
