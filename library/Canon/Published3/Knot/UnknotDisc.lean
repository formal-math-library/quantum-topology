import Canon.Lemmas.Knot.SeifertMatrixDisc

/-!
# The flat disc of the round unknot

The round unknot of `ℝ³` is the unit circle of the plane `z = 0`, and it bounds the flat unit disc
of this plane.  With the upward normal the disc is an oriented Seifert surface of the unknot, the
simplest of all Seifert surfaces.

## Main definition

* `Published3.unknotDisc`: the flat disc together with its positive unit normal field.
-/

namespace Published3

/-- The **flat disc of the round unknot**, as an oriented surface in `ℝ³`: the unit disc of the
plane `z = 0` together with its upward unit normal field, the constant field `(0, 0, 1)`.  The disc
is a Seifert surface of genus zero of the unknot `t ↦ (cos t, sin t, 0)`, and its normal field is
the positive one for the direction in which the unknot runs round the disc.

See more: standard textbooks
Convention: an oriented surface is given by its set of points and its positive unit normal field, which is extended to `ℝ³`. -/
noncomputable def unknotDisc :
    Set (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  (Knot.planeDisc, fun _ => EuclideanSpace.single 2 1)

end Published3
