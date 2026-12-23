/-
The crossings of a link diagram determined by a height function.
-/
import Canon.Diagram.Basic

/-!
# The state of a link diagram given by heights

The plane curves of a link diagram become the diagram of many different links when it is decided
anew at each double point which strand passes over.  One way to decide is to lift the curves to
given heights: the higher strand passes over.  Ascending and descending diagrams, which are diagrams
of unlinks, arise from heights that grow or fall along every component.

## Main definitions

* `Published3.HeightFunction D α`: a height for each of the two strands at every crossing of `D`.
* `Published3.HeightFunction.diagram`: the diagram with the plane curves of `D` in which the higher
  strand passes over at every crossing.
-/

namespace Published3

open Diagram

/-- A **height function** on the link diagram `D`, with values in a linearly ordered set: it gives a
height to each of the two strands that meet at a crossing, the same one at both ends of the strand,
and the two strands have different heights.  Which strand passes over in `D` is irrelevant.

See more: standard notion (a strand of a link diagram passes over another one where its points are higher)
See more: bbrp-algebraic-presentation-4 p.51
See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21
Convention: only the heights at the crossings are recorded, as they alone decide which strand passes over; a real function on the curves of the diagram that takes two different values at every double point restricts to them. -/
structure HeightFunction (D : PD) (α : Type*) [LinearOrder α] where
  /-- The height at an end of a strand at a crossing. -/
  height : D.Dart → α
  /-- The two ends of a strand at a crossing have the same height. -/
  height_opp : ∀ d, height (D.opp d) = height d
  /-- The two strands at a crossing have different heights. -/
  height_rot : ∀ d, height (D.rot d) ≠ height d

namespace HeightFunction

variable {D : PD} {α : Type*} [LinearOrder α] (h : HeightFunction D α)

theorem height_rot_rot (d : D.Dart) : h.height (D.rot (D.rot d)) = h.height d := by
  rw [← h.height_opp d]
  exact congrArg h.height (Prod.ext rfl (by
    show d.2 + 1 + 1 = d.2 + 2
    rw [add_assoc]
    rfl))

/-- The **state of a link diagram given by a height function**: the diagram with the same plane
curves in which at every crossing the strand of greater height passes over and the strand of smaller
height passes under.

See more: standard notion (a strand of a link diagram passes over another one where its points are higher)
See more: bbrp-algebraic-presentation-4 p.51 ; bbrp-algebraic-presentation-4 p.50
See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
def diagram : PD :=
  { D with
    isOver := fun d => decide (h.height (D.rot d) < h.height d)
    isOver_rot := fun c i => by
      have h2 : h.height (c, i + 1 + 1) = h.height (c, i) := h.height_rot_rot (c, i)
      have h1 : h.height (c, i + 1) < h.height (c, i) ∨ h.height (c, i) < h.height (c, i + 1) :=
        lt_or_gt_of_ne (h.height_rot (c, i))
      rcases h1 with hlt | hlt <;> simp [PD.rot, h2, hlt, hlt.not_gt] }

end HeightFunction

end Published3
