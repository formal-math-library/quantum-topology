/-
The enhanced states of the mirror image of a link diagram.
-/
import Canon.Khovanov.Basic
import Canon.Lemmas.Diagram.Iso
import Mathlib.Logic.Equiv.Bool

/-!
# Enhanced states of a mirror image

When over and under are exchanged at a crossing, its `0`-smoothing becomes its `1`-smoothing.  So a
smoothing of a link diagram consists of the same circles as the opposite smoothing of its mirror
image.  The Khovanov complex of the mirror image is the dual complex, and on generators the duality
exchanges the labels `1` and `x` of all these circles.

## Main definitions

* `Published3.Khovanov.mirrorState`: the bijection of the enhanced states.
-/

open Diagram KhovanovB

namespace Published3.Khovanov

/-- The circles of a smoothing of the diagram `D` are the circles of the opposite smoothing of its
mirror image. -/
def mirrorCircle (D : PD) (s : D.State) : D.Circle s ≃ D.mirror.Circle fun c => !s c :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun d => by
    have h : D.mirror.smooth (fun c => !s c) = D.smooth s :=
      funext fun u => (D.mirror_smooth _ u).trans
        (congrArg (D.smooth · u) (funext fun c => Bool.not_not (s c)))
    unfold PD.IsFirstOnCircle
    rw [h]
    rfl) (Equiv.refl _)

/-- The bijection from the enhanced states of the link diagram `D` to the enhanced states of its
**mirror image**.  It reverses the smoothing of every crossing, the `0`-smoothing to the
`1`-smoothing and conversely, which leaves the circles as they are, and it reverses the label of
every circle, `1` to `x` and `x` to `1`.

See more: lawson-lipshitz-sarkar-burnside p.79 -/
def mirrorState (D : PD) : EnhancedState D ≃ EnhancedState D.mirror :=
  (EnhancedState.equivSigma D).trans
    ((Equiv.sigmaCongr (Equiv.piCongrRight fun _ => Equiv.boolNot) fun s =>
      (mirrorCircle D s).arrowCongr Equiv.boolNot).trans (EnhancedState.equivSigma D.mirror).symm)

end Published3.Khovanov
