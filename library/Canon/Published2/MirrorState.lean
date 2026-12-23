/-
The enhanced states of a link diagram and those of its mirror image.
-/
import Canon.Khovanov.Reduced

/-!
# Enhanced states of the mirror image

The mirror image of a link diagram has the same crossings with over and under exchanged, so the
`0`-smoothing of a crossing is the `1`-smoothing of its mirror image.  A state of the diagram and
the opposite state of the mirror image therefore have the same circles.  If in addition every label
is replaced by the other one, an enhanced state of the diagram gives one of the mirror image, and
this turns the Khovanov complex of the mirror image into the dual of that of the diagram.

## Main definitions

* `Published2.MirrorState.opposite s`: the opposite state of the mirror image.
* `Published2.MirrorState.circle D s`: the identification of the circles of `s` and of its opposite.
* `Published2.MirrorState.dual S`: the enhanced state of the mirror image dual to `S`.
* `Published2.MirrorState.reducedDual S`: the same for the reduced complex.
-/

namespace Published2.MirrorState

open Diagram KhovanovB

variable {D : PD}

/-- The *opposite state* of the mirror image: every crossing gets the other one of its two
smoothings. -/
def opposite (s : D.State) : D.mirror.State := fun c => !s c

/-- The opposite state of the mirror image joins the ends of the strands at every crossing as the
state of the diagram does. -/
theorem smooth_opposite (s : D.State) : D.mirror.smooth (opposite s) = D.smooth s := by
  funext d
  have h : (D.mirror.isOver d = opposite s d.1) ↔ D.isOver d = s d.1 :=
    Bool.not_inj_iff
  exact if_congr h rfl rfl

/-- A dart is the first on its circle for the opposite state of the mirror image exactly when it is
for the state of the diagram. -/
theorem isFirstOnCircle_opposite (s : D.State) (d : D.Dart) :
    D.mirror.IsFirstOnCircle (opposite s) d ↔ D.IsFirstOnCircle s d := by
  unfold PD.IsFirstOnCircle
  rw [smooth_opposite]
  exact Iff.rfl

variable (D) in
/-- The *identification of the circles* of the state `s` of a diagram with the circles of the
opposite state of the mirror image: they are the same curves, and a circle goes to the circle
through the same ends of strands.

See more: aps-categorification-kauffman-bracket p.12 -/
def circle (s : D.State) : D.Circle s ≃ D.mirror.Circle (opposite s) :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun d => (isFirstOnCircle_opposite s d).symm)
    (Equiv.refl _)

/-- The enhanced state of the mirror image *dual* to the enhanced state `S` of a diagram: every
crossing gets the other smoothing, so that the circles are the same, and every circle gets the other
label, `x` in place of `1` and `1` in place of `x`.

See more: aps-categorification-kauffman-bracket p.12 -/
def dual (S : EnhancedState D) : EnhancedState D.mirror where
  state := opposite S.state
  label C := !S.label ((circle D S.state).symm C)

/-- The reduced enhanced state of the mirror image *dual* to the reduced enhanced state `S` of a
diagram marked at the arc `p`: every crossing gets the other smoothing, every circle that does not
pass through the marked arc gets the other label, and the marked circle keeps the label `1`.

See more: kronheimer-mrowka-unknot-detector p.122 ; aps-categorification-kauffman-bracket p.12
Convention: the reduced complex is the quotient in which the marked circle is labelled `1`; its dual is the subcomplex with marked label `x` of the mirror image, identified with the quotient by changing that label. -/
def reducedDual {p : D.Edge} (S : ReducedState D p) : ReducedState D.mirror p where
  val :=
    { state := opposite S.1.state
      label := fun C =>
        if C = D.mirror.circleOf (opposite S.1.state) p then false
        else !S.1.label ((circle D S.1.state).symm C) }
  property := if_pos rfl

end Published2.MirrorState
