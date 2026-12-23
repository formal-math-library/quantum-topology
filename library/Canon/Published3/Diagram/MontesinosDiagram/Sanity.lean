/-
Tests of Montesinos diagrams.
-/
import Canon.Published3.Diagram.MontesinosDiagram
import Canon.Diagram.Montesinos.Sanity
import Canon.Knot.MontesinosLink
import Canon.Lemmas.Diagram.ClosedRowCycle

/-!
# Montesinos diagrams, tested

* The diagram with the slopes `4/3`, `1/2`, `4/7`, `-1/3` is a knot diagram with 14 crossings.
* One tangle gives its numerator closure, two tangles the diagram of a two-bridge link, vertical
  bands a pretzel diagram; Montesinos links are the links with such a diagram.
* A cyclic permutation of the tangles does not change the diagram.
* The diagram is alternating for slopes of one sign; among three tangles, two positive ones give an
  `A`-adequate diagram and two negative ones a `B`-adequate one.
-/

namespace Published3.MontesinosDiagramSanity

open Diagram

/-- The number of crossings is the sum of the absolute values of all entries. -/
theorem numCrossings_montesinosDiagram (a : List (List ℤ)) :
    (montesinosDiagram a).numCrossings = (a.map fun l => (l.map Int.natAbs).sum).sum :=
  numCrossings_closedRow a

/-- The four continued fractions `[1, 3]`, `[0, 2]`, `[0, 1, 1, 3]` and `[0, -3]` have the values
`4/3`, `1/2`, `4/7` and `-1/3`.  Their Montesinos diagram is a diagram of a knot with `14`
crossings, which is not alternating. -/
theorem montesinosDiagram_four_tangles :
    [[1, 3], [0, 2], [0, 1, 1, 3], [0, -3]].map fraction = [(4, 3), (1, 2), (4, 7), (1, -3)] ∧
    (montesinosDiagram [[1, 3], [0, 2], [0, 1, 1, 3], [0, -3]]).numCrossings = 14 ∧
    (montesinosDiagram [[1, 3], [0, 2], [0, 1, 1, 3], [0, -3]]).numComponentsB = 1 ∧
    ¬ (montesinosDiagram [[1, 3], [0, 2], [0, 1, 1, 3], [0, -3]]).IsAlternating := by
  decide +kernel

/-- The Montesinos diagram of one continued fraction is the numerator closure of its rational
tangle. -/
theorem montesinosDiagram_of_one (a : List ℤ) :
    montesinosDiagram [a] = numerator (rationalTangle a) :=
  closedRow_of_one a

/-- The cyclic sum of the tangles of slopes `1/2` and `1/3` is the diagram of a two-bridge link: the
closed band of five crossings. -/
theorem montesinosDiagram_two_tangles :
    (montesinosDiagram [[0, 2], [0, 3]]).Iso (twoBridge [5]) := by
  refine ⟨by decide, (Equiv.swap 2 4 : Fin 5 ≃ Fin 5), fun c => if c.val < 2 then 0 else 2,
    ?_, ?_⟩ <;> decide +kernel

/-- A pretzel diagram is the Montesinos diagram of tangles that are vertical bands. -/
theorem montesinosDiagram_pretzel (q : List ℤ) :
    montesinosDiagram (q.map fun k => [0, k]) = pretzel q :=
  rfl

/-- A link of the 3-sphere is the Montesinos link `M(e; r₁, …, rₖ)`, for fractions `rⱼ` that are not
integers, exactly when it has the Montesinos diagram of the continued fractions of `r₁, …, rₖ` and
of the integer `e`. -/
theorem isMontesinosLink_iff {n : ℕ} (e : ℤ) (r : List ℚ) (hr : r ≠ []) (hd : ∀ x ∈ r, 2 ≤ x.den)
    (L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Knot.IsMontesinosLink e r L ↔
      ∃ o, (montesinosDiagram (r.map continuedFraction ++ [[e]])).IsDiagramOfSphere o L :=
  ⟨fun h => h.2.2, fun h => ⟨hr, hd, h⟩⟩

/-- A cyclic permutation of the tangles gives the same diagram. -/
theorem montesinosDiagram_iso_of_isRotated {a b : List (List ℤ)} (h : a.IsRotated b) :
    (montesinosDiagram a).Iso (montesinosDiagram b) :=
  closedRow_iso_of_isRotated h

/-- The diagram of three tangles of positive slope is alternating, and so is that of three tangles
of negative slope; with both signs it is not. -/
theorem montesinosDiagram_isAlternating :
    (montesinosDiagram [[0, 2], [0, 1, 2], [0, 3]]).IsAlternating ∧
    (montesinosDiagram [[0, -2], [0, -1, -2], [0, -3]]).IsAlternating ∧
    ¬ (montesinosDiagram [[0, 2], [0, 1, 2], [0, -3]]).IsAlternating := by
  decide +kernel

/-- With two tangles of positive slope and one of negative slope the diagram is `A`-adequate and not
`B`-adequate; with one of positive slope and two of negative slope it is the other way round. -/
theorem montesinosDiagram_adequate :
    ((montesinosDiagram [[0, 2], [0, 1, 2], [0, -3]]).IsAAdequate ∧
      ¬ (montesinosDiagram [[0, 2], [0, 1, 2], [0, -3]]).IsBAdequate) ∧
    ¬ (montesinosDiagram [[0, 2], [0, -1, -2], [0, -3]]).IsAAdequate ∧
      (montesinosDiagram [[0, 2], [0, -1, -2], [0, -3]]).IsBAdequate := by
  decide +kernel

/-- Three tangles of slope `1/2` give a link of three components. -/
theorem numComponents_montesinosDiagram :
    (montesinosDiagram [[0, 2], [0, 2], [0, 2]]).numComponentsB = 3 := by
  decide +kernel

end Published3.MontesinosDiagramSanity
