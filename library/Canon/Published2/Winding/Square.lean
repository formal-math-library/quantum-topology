import Canon.Published2.Winding.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The rotation of a plane vector field around a square

A continuous vector field in the plane without zeros on the boundary of a square turns a whole
number of times while the boundary is run through once.

## Main definitions

* `Published2.Winding.squareIndex v`: the number of turns of the vector field `v` around the
  boundary of the unit square.
-/

open scoped unitInterval

namespace Published2.Winding

/-- The **index of a plane vector field** `v` around the boundary of the unit square `[0, 1]²`,
where `v` is continuous and has no zeros: the number of turns that `v` makes while the boundary is
run through once counterclockwise. It is the sum of the winding numbers of `v` about the origin
along the four sides: the lower side from left to right, the right side upwards, the upper side from
right to left and the left side downwards.

See more: standard textbooks
Convention: the counterclockwise direction is positive, for the boundary and for the turns of `v`. -/
noncomputable def squareIndex (v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})) : ℝ :=
  -- the side on which the coordinate `i` is `0` or `1`, in the direction of the other coordinate
  let side (i : Fin 2) (b : Bool) : C(I, Cube.boundary (Fin 2)) :=
    ⟨fun t => ⟨Function.update (fun _ => t) i (if b then 1 else 0), i, by cases b <;> simp⟩,
      by fun_prop⟩
  windingNumber 0 (v.comp (side 1 false)) + windingNumber 0 (v.comp (side 0 true)) -
    windingNumber 0 (v.comp (side 1 true)) - windingNumber 0 (v.comp (side 0 false))

end Published2.Winding
