/-
The invariance of the arrow polynomial: proof.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Lemmas.Virtual.Arrow.LinkInvariance

/-!
# Invariance of the arrow polynomial

The arrow polynomial under the moves of virtual link diagrams.
-/

open LaurentPolynomial

namespace Virtual.OrientedDiagram

/-- Invariance of the arrow polynomial: diagrams of one virtual link have equal `W`; the
unnormalised polynomial is kept by isotopy, by the classical moves II and III and by the virtual
and mixed moves; a classical first move changes the writhe by 1 and multiplies it by `-A³` when
the writhe goes up and by `-A⁻³` when it goes down.

Route: as the source, local skein tables with the cusps cancelling in each region, the virtual and
mixed moves leaving every state alone (`Virtual.Arrow.sameSum_of_isVirtualMove`); the work is done
on the signed Gauss code of the classical crossings (`Virtual.Arrow.diagramCode`), where the states
are those of the diagram (`Virtual.Arrow.sum_smooth_eq_codeSum`). The invariance under the moves II
and III, which the source proves first, is `Virtual.Arrow.sameSum_of_isClassicalMove2` and
`Virtual.Arrow.sameSum_of_isClassicalMove3`, with the tables `Virtual.Arrow.codeSum_bigon` and
`Virtual.Arrow.codeSum_triangle`; the table of a first move is `Virtual.Arrow.codeSum_kink`, whose
factor the writhe cancels (`Virtual.Arrow.invariant_of_equivalent`). Departure: the lemma that the
moves keep the set of arrow numbers of the surviving states, from which the source starts, is not
used; the tables compare coefficients and arrow numbers together, and the lemma follows from the
theorem. -/
theorem arrowPolynomial_invariant_proved (X Y : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) :
    (X.Equivalent Y → X.arrowPolynomial = Y.arrowPolynomial) ∧
      (X.IsPlanarIsotopic Y ∨ X.IsClassicalMove2 Y ∨ X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y →
        X.arrowBracket = Y.arrowBracket) ∧
      (X.IsClassicalMove1 Y →
        (Y.writhe = X.writhe + 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T 3) * X.arrowBracket) ∨
          (Y.writhe = X.writhe - 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T (-3)) * X.arrowBracket)) := by
  refine ⟨fun h => (Arrow.invariant_of_equivalent h).2 hX, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h | h | h
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isPlanarIsotopic h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isClassicalMove2 h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isClassicalMove3 h) hX
    · exact Arrow.arrowBracket_eq_of_sameSum (Arrow.sameSum_of_isVirtualMove h) hX
  · obtain ⟨-, ε, rfl | rfl, hw, hb⟩ := Arrow.arrowBracket_of_isClassicalMove1 h hX
    · exact Or.inl ⟨hw, by rw [hb]; norm_num⟩
    · exact Or.inr ⟨by omega, by rw [hb]; norm_num⟩

end Virtual.OrientedDiagram
