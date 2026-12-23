/-
The twist move about a circle of the standard pair of pants which is parallel to the outer circle.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.Marking.Sanity
import Canon.Surface.PositiveDehnTwist.Sanity
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.GenusZero.PantsTwist

/-!
# A twist move on the standard pair of pants

The left-handed twist about the circle of radius `37/20`, which is parallel to the outer circle,
leads from the standard marking to its image.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Surface.TwistMoveWitness

open PantsModel Planar MarkingSanity

/-- The standard marking of the pair of pants and its image under the twist. -/
theorem exists_isTwistMove : ∃ M' : Marking eSurface, standardMarking.IsTwistMove M' := by
  obtain ⟨h, hh, -⟩ := exists_twist_turn
  exact ⟨_, core, h, Or.inr ⟨lift '' sphere 0 2, isBoundaryCircle_lift (mem_insert _ _),
    coboundAnnulus_core⟩, hh, BordismPresentation.isImage_imageMarking h standardMarking⟩

end Surface.TwistMoveWitness
