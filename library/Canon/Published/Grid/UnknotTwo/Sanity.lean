/-
Tests for the grid diagram of grid number two of the unknot.
-/
import Canon.Published.Grid.UnknotTwo
import Canon.Grid.Grading
import Canon.Grid.Link
import Canon.Grid.Moves
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Published.Grid.unknotTwo`

* Values: the squares that carry the decorations; every `X` lies in the square under an `O`, rows
  being counted cyclically; the diagram has one component; the Maslov gradings of the two generators
  of its grid complex.
* The knots presented by the diagram are exactly the unknots, and the trefoil is not presented.
* The diagram is unique up to a cyclic permutation, and no grid diagram has grid number one.
* A diagram of grid number three with every `X` under an `O` destabilizes to it.
-/

namespace Published.Grid.UnknotTwoSanity

open scoped Manifold ContDiff

/-- Value: the `O`s lie in the lower left and in the upper right square, the `X`s in the upper left
and in the lower right one. -/
theorem decorations :
    unknotTwo.O 0 = 0 ∧ unknotTwo.O 1 = 1 ∧ unknotTwo.X 0 = 1 ∧ unknotTwo.X 1 = 0 := by
  decide

/-- Value: in every column the `X` lies immediately under the `O`, the top row being counted as
the row under the bottom one. -/
theorem X_eq_O_sub_one (i : Fin 2) : unknotTwo.X i = unknotTwo.O i - 1 := by
  revert i; decide

set_option maxRecDepth 100000 in
/-- Value: of the two generators of the grid complex, the one on the falling diagonal has Maslov
grading `0`, that of the homology of the unknot, and the other one has Maslov grading `-1`. -/
theorem maslov : unknotTwo.maslov (Equiv.swap 0 1) = 0 ∧ unknotTwo.maslov 1 = -1 := by
  decide +kernel

/-- Value: the link drawn by the diagram has one component, which runs through both `O`s. -/
theorem card_component : Fintype.card unknotTwo.Component = 1 := by decide

/-- Example: the diagram presents the unknot, the column `0` being marked. -/
theorem presentsAt_unknot : unknotTwo.PresentsAt ![0] Knot.unknot.toSphere :=
  (Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
    (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
    Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere

/-- The knots presented by the diagram are exactly the unknots. -/
theorem presents_iff {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    unknotTwo.Presents K ↔ K.IsotopicB Knot.unknot.toSphere :=
  ⟨fun h => h.isotopic presentsAt_unknot.presents,
    fun h => presentsAt_unknot.presents.of_isotopic h.symm⟩

/-- Non-example: the diagram does not present the trefoil. -/
theorem not_presents_leftTrefoil : ¬ unknotTwo.Presents Knot.leftTrefoil.toSphere :=
  fun h => Knot.not_isotopic_leftTrefoil_unknot
    (Knot.Link.isotopic_toSphere_iff.1 (presents_iff.1 h))

/-- Every grid diagram of grid number two arises from this one by a cyclic permutation. -/
theorem isCyclicPermutation (G : Grid.Diagram 2) : unknotTwo.IsCyclicPermutation G := by
  revert G; decide

/-- There is a second grid diagram of grid number two, with the decorations exchanged. -/
theorem exists_ne : ∃ G : Grid.Diagram 2, G ≠ unknotTwo ∧ G.O = unknotTwo.X ∧ G.X = unknotTwo.O :=
  ⟨⟨unknotTwo.X, unknotTwo.O, fun i => (unknotTwo.O_ne_X i).symm⟩, by decide, rfl, rfl⟩

/-- No grid diagram is smaller: there is none of grid number one. -/
theorem isEmpty_diagram_one : IsEmpty (Grid.Diagram 1) :=
  ⟨fun G => G.O_ne_X 0 (Subsingleton.elim _ _)⟩

/-- The diagram of grid number three with its `O`s on the diagonal and each `X` in the square
under an `O` destabilizes to this one. -/
theorem isStabilization :
    unknotTwo.IsStabilization ⟨1, (finRotate 3)⁻¹, by decide⟩ := by
  decide

end Published.Grid.UnknotTwoSanity
