/-
Tests for the reducing moves of the Yamada-Vogel algorithm.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Links2.YamadaVogel.Region
import Canon.Published2.BigonMove.Sanity
import Canon.Published2.RegularIsotopy.Sanity
import Canon.Published2.SeifertCircle.Sanity
import Canon.Published2.YamadaVogel.ReducingMove

/-!
# Tests for `Published2.YamadaVogel.IsReducingArc` and `Published2.YamadaVogel.IsReducingMove`

* An arc that crosses a region is a reducing arc exactly if it joins edges of different Seifert
  circles that run the same way around the region.
* A reducing move is an oriented second Reidemeister move and adds two crossings.
* The diagrams of the trefoil, the Hopf link and the figure-eight knot are closed braids and have no
  defect region. The diagram of the knot `5_2` has two, and one is left after a reducing move.
* A reducing move turns a diagram of the unknot with two crossings into a closed braid; the number
  of Seifert circles stays the same.
-/

namespace Published2.YamadaVogel.ReducingMoveSanity

open Diagram Diagram.PD Diagram.Example

variable {D : PD} {o : D.Orientation}

/-- A reducing arc joins two edges that run the same way around a region and belong to different
Seifert circles. -/
theorem isReducingArc_iff {a b : D.Dart} : IsReducingArc D o a b ↔
    D.nextCorner.SameCycle a b ∧ o.out a = o.out b ∧
      SeifertCircle.through D o a ≠ SeifertCircle.through D o b :=
  ⟨fun h => ⟨h.1, (isIncoherent_iff_of_sameCycle h.2.1 h.1).1 h.2, h.2.1⟩,
    fun h => ⟨h.1, (isIncoherent_iff_of_sameCycle h.2.2 h.1).2 h.2.1⟩⟩

/-- A reducing arc can be followed in both directions. -/
theorem isReducingArc_comm {a b : D.Dart} : IsReducingArc D o a b ↔ IsReducingArc D o b a :=
  and_congr Equiv.Perm.sameCycle_comm SeifertCircle.Sanity.isIncoherent_comm

/-- Whether there is a defect region is decided by looking at all pairs of darts. -/
theorem hasDefectRegion_iff : HasDefectRegion D o ↔ ∃ a b : D.Dart,
    D.nextCorner.SameCycle a b ∧ o.out a = o.out b ∧
      SeifertCircle.through D o a ≠ SeifertCircle.through D o b :=
  exists₂_congr fun _ _ => isReducingArc_iff

/-! ### The move -/

/-- A reducing move adds two crossings. -/
theorem numCrossings_of_isReducingMove {X Y : Σ D : PD, D.Orientation} (h : IsReducingMove X Y) :
    Y.1.numCrossings = X.1.numCrossings + 2 := by
  obtain ⟨a, b, above, h, hY⟩ := h
  exact hY.iso.numCrossings_eq.symm

/-- A reducing move is a second Reidemeister move of oriented diagrams, so it is a regular isotopy.
-/
theorem orientedRegularIsotopic_of_isReducingMove {X Y : Σ D : PD, D.Orientation}
    (h : IsReducingMove X Y) : RegularIsotopy.OrientedRegularIsotopic X Y := by
  obtain ⟨a, b, above, h, hY⟩ := h
  obtain ⟨σ, hσ⟩ := BigonMove.BigonMoveSanity.isOrientedReidemeisterMove_push X.1 X.2 above h.ne h.1
  exact (RegularIsotopy.RegularIsotopySanity.orientedRegularIsotopic_of_step (Or.inr ⟨_, hσ⟩)).trans
    (RegularIsotopy.RegularIsotopySanity.orientedRegularIsotopic_of_step (Or.inl hY))

/-! ### Closed braids -/

/-- The standard diagrams of the trefoil, the Hopf link and the figure-eight knot are closed braids
and have no defect region. -/
theorem not_hasDefectRegion :
    ¬ HasDefectRegion trefoilLeft trefoilLeftOrientation ∧ ¬ HasDefectRegion hopf hopfOrientation ∧
      ¬ HasDefectRegion figureEight figureEightOrientation := by
  simp only [hasDefectRegion_iff]
  decide +kernel

/-! ### The knot `5_2` -/

/-- The diagram of the knot `5_2` with five crossings, oriented. -/
def fiveTwo : Σ D : PD, D.Orientation :=
  ⟨SeifertCircle.Sanity.fiveTwo, SeifertCircle.Sanity.fiveTwoOrientation⟩

/-- The dart `i` of the crossing `c`. -/
def dart (c : Fin 5) (i : ZMod 4) : fiveTwo.1.Dart := (c, i)

/-- There are two regions with a reducing arc in the diagram of `5_2`. -/
theorem isReducingArc_fiveTwo :
    IsReducingArc fiveTwo.1 fiveTwo.2 (dart 0 3) (dart 3 3) ∧
      IsReducingArc fiveTwo.1 fiveTwo.2 (dart 0 1) (dart 3 1) := by
  simp only [isReducingArc_iff]
  exact ⟨⟨⟨2, by decide +kernel⟩, by decide +kernel⟩, ⟨⟨2, by decide +kernel⟩, by decide +kernel⟩⟩

/-- The diagram after a reducing move in the first region. -/
def once : Σ D : PD, D.Orientation :=
  ⟨BigonMove.push fiveTwo.1 (dart 0 3) (dart 3 3) true isReducingArc_fiveTwo.1.ne
      isReducingArc_fiveTwo.1.1,
    BigonMove.pushOrientation fiveTwo.1 fiveTwo.2 (dart 0 3) (dart 3 3) true
      isReducingArc_fiveTwo.1.ne isReducingArc_fiveTwo.1.1⟩

/-- A reducing move leads from the first diagram to the second one, in which the other region still
has a reducing arc. -/
theorem isReducingMove_fiveTwo :
    IsReducingMove fiveTwo once ∧ HasDefectRegion once.1 once.2 := by
  refine ⟨⟨_, _, true, isReducingArc_fiveTwo.1, IsoCarrying.refl _ _⟩,
    ⟨((0 : Fin 7), 1), ((3 : Fin 7), 1), isReducingArc_iff.2 ⟨⟨2, ?_⟩, ?_⟩⟩⟩ <;>
    decide +kernel

/-! ### A circle with two curls -/

/-- The dart `i` of the crossing `c` in the diagram of the unknot with two crossings, a circle with
two curls on the same side. -/
def dartCurls (c : Fin 2) (i : ZMod 4) : twoCrossingUnknotOriented.1.Dart := (c, i)

/-- The diagram has three Seifert circles, and two of them are joined by a reducing arc. -/
theorem isReducingArc_curls : IsReducingArc twoCrossingUnknotOriented.1 twoCrossingUnknotOriented.2
    (dartCurls 0 2) (dartCurls 1 3) := by
  rw [isReducingArc_iff]
  decide +kernel

/-- The diagram after a reducing move. -/
def reduced : Σ D : PD, D.Orientation :=
  ⟨BigonMove.push twoCrossingUnknotOriented.1 (dartCurls 0 2) (dartCurls 1 3) true
      isReducingArc_curls.ne isReducingArc_curls.1,
    BigonMove.pushOrientation twoCrossingUnknotOriented.1 twoCrossingUnknotOriented.2
      (dartCurls 0 2) (dartCurls 1 3) true isReducingArc_curls.ne isReducingArc_curls.1⟩

/-- One reducing move leads to a diagram without defect regions, a closed braid, and the number of
Seifert circles stays the same. -/
theorem isReducingMove_curls :
    IsReducingMove twoCrossingUnknotOriented reduced ∧ ¬ HasDefectRegion reduced.1 reduced.2 ∧
      twoCrossingUnknotOriented.1.numSeifertCircles twoCrossingUnknotOriented.2 = 3 ∧
        reduced.1.numSeifertCircles reduced.2 = 3 := by
  refine ⟨⟨_, _, true, isReducingArc_curls, IsoCarrying.refl _ _⟩, ?_⟩
  rw [hasDefectRegion_iff]
  decide +kernel

end Published2.YamadaVogel.ReducingMoveSanity
