/-
Tests for the permutation that runs through the Seifert circles.
-/
import Canon.Diagram.SeifertCircles
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Links2.SeifertCircle.Sides
import Canon.Published2.YamadaVogel.SeifertPermutation

/-!
# Tests for `Published2.YamadaVogel.seifertPerm`

* One step goes along an arc and on to a neighbouring dart of the same crossing, and it keeps the
  direction.
* Two darts lie on one cycle exactly if they lie on one Seifert circle and the strand leaves its
  crossing at both or at neither of them.
* The cycles in the standard diagrams of the trefoil, the Hopf link and the figure-eight knot.
-/

namespace Published2.YamadaVogel.SeifertPermutationSanity

open Diagram Diagram.Example

variable (D : PD) (o : D.Orientation)

/-- One step ends at the crossing to which the arc leads, at a dart next to the end of the arc. -/
theorem seifertPerm_eq (d : D.Dart) :
    seifertPerm D o d = D.rot (D.edge d) ∨ D.rot (seifertPerm D o d) = D.edge d := by
  change D.smooth _ (D.edge d) = _ ∨ D.rot (D.smooth _ (D.edge d)) = _
  unfold PD.smooth
  split
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (sub_add_cancel _ 1))

/-- From a dart at which a strand leaves its crossing the walk goes on to such a dart. -/
theorem out_seifertPerm (d : D.Dart) : o.out (seifertPerm D o d) = o.out d :=
  (SeifertCircle.out_smooth (D.edge d)).trans
    ((congrArg (!·) (o.out_edge d)).trans (Bool.not_not _))

/-- The cycles are the Seifert circles, each of them in both directions. -/
theorem sameCycle_seifertPerm_iff (d e : D.Dart) : (seifertPerm D o).SameCycle d e ↔
    SeifertCircle.through D o d = SeifertCircle.through D o e ∧ o.out d = o.out e := by
  have hout : ∀ {x y : D.Dart}, (seifertPerm D o).SameCycle x y → o.out x = o.out y := fun h =>
    InvolutionPair.colour_eq_of_sameCycle (χ := o.out) o.out_edge SeifertCircle.out_smooth h
  refine Iff.trans ⟨fun h => ⟨Or.inl h, hout h⟩, ?_⟩
    (and_congr_left fun _ => (D.dartCircle_eq_iff (D.seifertResolution o) d e).symm)
  rintro ⟨h | h, hde⟩
  · exact h
  · exact absurd ((hout h).symm.trans hde) (by
      rw [show o.out (D.edgePerm e) = !o.out e from o.out_edge e]
      exact Bool.not_ne_self _)

/-- The number of Seifert circles in terms of the cycles. -/
theorem numSeifertCircles_eq :
    D.numSeifertCircles o = numCycles (seifertPerm D o) / 2 + D.loops :=
  rfl

/-- The dart `i` of the crossing `c` of the trefoil diagram. -/
def dart (c : Fin 3) (i : ZMod 4) : trefoilLeft.Dart := (c, i)

/-- In the diagram of the left-handed trefoil both Seifert circles run through the three crossings
one after the other, in the same order. -/
theorem seifertPerm_trefoilLeft : ∀ c,
    seifertPerm trefoilLeft trefoilLeftOrientation (dart c 2) = dart (c - 1) 2 ∧
      seifertPerm trefoilLeft trefoilLeftOrientation (dart c 3) = dart (c - 1) 3 := by
  decide +kernel

/-- The diagram of the trefoil has two Seifert circles, the one of the Hopf link has two and the one
of the figure-eight knot has three; each of them is a pair of cycles. -/
theorem numCycles_seifertPerm :
    numCycles (seifertPerm trefoilLeft trefoilLeftOrientation) = 4 ∧
      numCycles (seifertPerm hopf hopfOrientation) = 4 ∧
        numCycles (seifertPerm figureEight figureEightOrientation) = 6 := by
  decide +kernel

end Published2.YamadaVogel.SeifertPermutationSanity
