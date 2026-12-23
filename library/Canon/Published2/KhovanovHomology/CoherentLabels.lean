import Canon.Khovanov.LabelAt

/-!
# Coherent labels

An orientation `o` of a link singles out a generator `s_o` of Lee's homology.  It is the resolution
of the diagram that respects `o`, with every circle labelled by one of the two vectors `a` and `b`
of Lee's basis: the label depends on the direction of the circle and on the parity of the number of
circles around it.  One can tell such labels locally: next to each other, strands with the same
direction have different labels, and strands with opposite directions have the same label.

## Main definitions

* `Published2.KhovanovHomology.IsCoherentAt D o x d`: the labelled resolution `x` has this property
  at the corner of a crossing that begins at the dart `d`.
-/

namespace Published2.KhovanovHomology

open Diagram KhovanovB

/-- The labelled resolution `x` of the oriented link diagram `(D, o)` is **coherent** at the corner
between the dart `d` and the next dart counterclockwise at the same crossing: the strands with these
two ends have the same direction, both away from the crossing or both towards it, exactly when the
circles of `x` on which they lie have different labels.  Lee's canonical generator `s_o` has this
property at every corner.

See more: rasmussen-slice-genus p.5
Convention: the two labels of an enhanced state stand for the vectors `a` and `b` of Lee's basis; the condition is symmetric in them. -/
def IsCoherentAt (D : PD) (o : D.Orientation) (x : EnhancedState D) (d : D.Dart) : Prop :=
  o.out d = o.out (D.rot d) ↔ x.labelAt (.inl d) ≠ x.labelAt (.inl (D.rot d))

end Published2.KhovanovHomology
