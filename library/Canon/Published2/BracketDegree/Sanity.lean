import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Incidence
import Canon.Published2.BracketDegree

/-!
# Tests for the degree of an enhanced state
-/

namespace Published2.BracketDegreeTest

open KhovanovB Diagram Example

/-- The degrees on the diagram of the unknot with one crossing: `2, 0, 0, -2` on the two circles of
the 0-smoothing and `1 + 1, -1 + 1` on the one circle of the 1-smoothing. -/
theorem map_kink : (Finset.univ.val.map fun x : EnhancedState kink => (x.height, bracketDegree x)) =
    {(0, 2), (0, 0), (0, 0), (0, -2), (1, 2), (1, 0)} := by
  decide

variable {D : PD} (x y : EnhancedState D)

/-- The function is the one with which the library writes the graded pieces of the bracket. -/
theorem eq_qDegree : bracketDegree x = x.qDegree := rfl

/-- The basis vector of an enhanced state lies in the piece of the bracket of its degree. -/
theorem single_mem_bracketPiece_iff (i j : ℤ) :
    Pi.single x 1 ∈ bracketPiece ℤ D i j ↔ x.height = i ∧ bracketDegree x = j := by
  refine ⟨fun h => h x (by simp), fun h y hy => ?_⟩
  obtain rfl : y = x := by
    by_contra hne
    exact hy (Pi.single_eq_of_ne hne 1)
  exact h

/-- The Khovanov differential keeps the degree. -/
theorem bracketDegree_eq_of_differentialCoeff_ne_zero (hD : D.IsPlanar)
    (h : differentialCoeff D x y ≠ 0) : bracketDegree x = bracketDegree y :=
  (incidence_ne_zero hD h).2

end Published2.BracketDegreeTest
