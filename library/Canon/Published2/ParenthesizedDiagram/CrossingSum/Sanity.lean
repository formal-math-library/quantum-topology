/-
Tests for the signed number of crossings between two components of a link diagram.
-/
import Canon.Kontsevich.Combinatorial.Diagram.Sanity
import Canon.Published2.ParenthesizedDiagram.CrossingSum

/-!
# Tests for the crossings between two components

The two Hopf links have the sums `2` and `-2`, the sum is symmetric in the two components, and for
two components of a presented link it is twice their linking number.
-/

namespace Published2.ParenthesizedDiagram.CrossingSumSanity

open scoped Manifold
open Kontsevich Kontsevich.ParenthesizedDiagramSanity

/-- Value. The two crossings of the Hopf link diagram are between its components. If the strand from
the bottom left passes over, both are negative, since the strands run in opposite directions there.
In the mirror image both are positive. -/
theorem crossingSum_hopf :
    crossingSum (hopf true) 0 1 = -2 ∧ crossingSum (hopf false) 1 0 = 2 := by
  constructor <;> decide

/-- Property. The sum does not depend on the order of the two components. -/
theorem crossingSum_comm {k : ℕ} (D : ParenthesizedDiagram k) (a b : Fin k) :
    crossingSum D a b = crossingSum D b a := by
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize D.levels[j] = l
  cases l <;> simp only [or_comm]

/-- Link. The sum is the one of the library, whose sign is a product of two signs. -/
theorem crossingSum_eq_mixedWrithe {k : ℕ} (D : ParenthesizedDiagram k) (a b : Fin k) :
    crossingSum D a b = D.mixedWrithe a b := by
  rw [Kontsevich.ParenthesizedDiagram.mixedWrithe, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize D.levels[j] = l
  cases l with
  | crossing pos t i =>
    simp only [Kontsevich.ParenthesizedDiagram.mixedSign]
    split_ifs <;> simp_all
  | _ => rfl

/-- Property. For a component and itself the sum is the writhe of the component. -/
theorem crossingSum_self {k : ℕ} (D : ParenthesizedDiagram k) (a : Fin k) :
    crossingSum D a a = D.selfWrithe a := by
  rw [crossingSum_eq_mixedWrithe, Kontsevich.ParenthesizedDiagram.mixedWrithe,
    Kontsevich.ParenthesizedDiagram.selfWrithe]
  congr 2
  funext j
  generalize D.levels[j] = l
  cases l <;> simp [Kontsevich.ParenthesizedDiagram.mixedSign,
    Kontsevich.ParenthesizedDiagram.selfSign]

/-- Property. For two components of a link the sum is twice their linking number, whatever diagram
presents the link. -/
theorem crossingSum_of_presents {k : ℕ} (D : ParenthesizedDiagram k)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (h : D.Presents L) {a b : Fin k}
    (hab : a ≠ b) : crossingSum D a b = 2 * L.toLink.linkingNumber a b := by
  rw [crossingSum_eq_mixedWrithe, mixedWrithe_of_presents D L h hab]

end Published2.ParenthesizedDiagram.CrossingSumSanity
