import Canon.Published.LinkDiagram.HopfLink
import Canon.Diagram.Alternating
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.HopfProjection

/-!
# Tests for the standard diagram of the Hopf link

The oriented diagram is one of the Hopf link in space. It has two crossings and two components, each through both crossings, and it is
alternating. Its states have two circles when the two crossings are smoothed alike and one circle
otherwise. In the chosen orientation both crossings are negative and the linking number is `-1`; in
every orientation the two crossings have the same sign, unlike those of the diagram in which one
crossing is changed, which shows two unlinked circles. The diagram is the same as its mirror image,
up to a relabelling.
-/

namespace Published.LinkDiagram

namespace HopfSanity

open Diagram

/-- The oriented diagram is a diagram of the link of two round circles in space each of which
passes through the disc spanned by the other. -/
theorem isDiagramOf_hopf : hopf.IsDiagramOf hopfOrientation Knot.hopfLink :=
  PD.isDiagramOf_hopfCode_hopfLink.of_isoCarrying
    ⟨rfl, Equiv.refl _, fun c => if c.val = 0 then 2 else 1, by decide, by decide, by decide⟩

/-- The diagram has two crossings, and two components that pass through them. -/
theorem numComponentsB_hopf :
    hopf.numCrossings = 2 ∧ hopf.numComponentsB = 2 ∧ hopf.loops = 0 := by
  decide

/-- The ends `0` and `2` at the two crossings lie on one component and the ends `1` and `3` on the
other. -/
theorem componentOf_eq_iff (d e : hopf.Dart) :
    hopf.componentOf d = hopf.componentOf e ↔ Even d.2.val = Even e.2.val := by
  revert d e
  decide

/-- The component through the ends `1` and `3` passes over at the crossing `0` and under at the
crossing `1`. -/
theorem isOver_hopf :
    hopf.isOver ((0 : Fin 2), 1) = true ∧ hopf.isOver ((1 : Fin 2), 1) = false := by
  decide

/-- The diagram is alternating. -/
theorem isAlternating_hopf : hopf.IsAlternating := by
  decide

/-- A state has two circles when both crossings are smoothed alike, and one otherwise. -/
theorem numCircles_hopf (s : hopf.State) :
    hopf.numCircles s = if s (0 : Fin 2) = s (1 : Fin 2) then 2 else 1 := by
  revert s
  decide

/-- Both crossings are negative. -/
theorem sign_hopfOrientation (c : hopf.Crossing) : hopf.sign hopfOrientation c = -1 := by
  revert c
  decide

/-- The writhe is `-2`. -/
theorem writhe_hopfOrientation : hopf.writhe hopfOrientation = -2 := by
  decide

/-- The linking number of the two components is `-1`. -/
theorem linking_hopfOrientation :
    hopf.linking hopfOrientation (hopf.componentOf ((0 : Fin 2), 0))
      (hopf.componentOf ((0 : Fin 2), 1)) = -1 := by
  decide

/-- In every orientation the two crossings have the same sign. -/
theorem sign_eq_sign (o : hopf.Orientation) :
    hopf.sign o (0 : Fin 2) = hopf.sign o (1 : Fin 2) := by
  change (if (o.out ((0 : Fin 2), 0) == o.out ((0 : Fin 2), 1)) != true then (1 : ℤ) else -1) =
    if (o.out ((1 : Fin 2), 0) == o.out ((1 : Fin 2), 1)) != false then 1 else -1
  have h₀ : o.out ((0 : Fin 2), 2) = !o.out ((0 : Fin 2), 0) := o.out_opp ((0 : Fin 2), 0)
  have h₁ : o.out ((1 : Fin 2), 0) = !o.out ((0 : Fin 2), 2) := o.out_edge ((0 : Fin 2), 2)
  have h₂ : o.out ((1 : Fin 2), 1) = !o.out ((0 : Fin 2), 1) := o.out_edge ((0 : Fin 2), 1)
  rw [h₁, h₂, h₀]
  cases o.out ((0 : Fin 2), 0) <;> cases o.out ((0 : Fin 2), 1) <;> rfl

/-- When one crossing is changed, the two crossings have opposite signs in every orientation. -/
theorem sign_crossingChange (o : (hopf.crossingChange (0 : Fin 2)).Orientation) :
    (hopf.crossingChange (0 : Fin 2)).sign o (0 : Fin 2) =
      -(hopf.crossingChange (0 : Fin 2)).sign o (1 : Fin 2) := by
  change (if (o.out ((0 : Fin 2), 0) == o.out ((0 : Fin 2), 1)) != false then (1 : ℤ) else -1) =
    -if (o.out ((1 : Fin 2), 0) == o.out ((1 : Fin 2), 1)) != false then 1 else -1
  have h₀ : o.out ((0 : Fin 2), 2) = !o.out ((0 : Fin 2), 0) := o.out_opp ((0 : Fin 2), 0)
  have h₁ : o.out ((1 : Fin 2), 0) = !o.out ((0 : Fin 2), 2) := o.out_edge ((0 : Fin 2), 2)
  have h₂ : o.out ((1 : Fin 2), 1) = !o.out ((0 : Fin 2), 1) := o.out_edge ((0 : Fin 2), 1)
  rw [h₁, h₂, h₀]
  cases o.out ((0 : Fin 2), 0) <;> cases o.out ((0 : Fin 2), 1) <;> rfl

/-- The diagram is the same as its mirror image, up to a relabelling. -/
theorem iso_mirror_hopf : hopf.Iso hopf.mirror := by
  refine ⟨rfl, Equiv.refl _, fun c => if c.val = 0 then 1 else 3, ?_, ?_⟩ <;> decide

end HopfSanity

end Published.LinkDiagram
