/-
The two ribbon structures on super lines.
-/
import Canon.Published3.PointedCategory.GradedLine
import Canon.Published3.PointedCategory.SignBicharacter

/-!
# The ribbon structures on super lines

The category of super lines has two simple objects, the even line and the odd line.  Its braiding is
the exchange of the factors with the Koszul sign: the exchange of two odd lines is `-1`.  It is the
category of graded lines `Published3.GradedLine b` for the Koszul sign `b` on the group `ℤ/2`.  This
file has its two ribbon structures.

## Main definitions

* `Published3.superTwist k`: the twist of the odd line is `-1`, and both lines have dimension `1`.
* `Published3.trivialTwist k`: all twists are trivial, and the odd line has dimension `-1`.
-/

universe u

namespace Published3

open CategoryTheory

variable (k : Type u) [Field k]

/-- The **unitary ribbon structure** on super lines: the twist of a line is its exchange with
itself, which is `-1` for the odd line and `1` for the even line.  Both lines have dimension `1`.

See more: reutter-semisimple-4-dimensional p.19
See more: egno-tensor-categories p.233
See more: bdsv-modular-categories-bordism p.18
Convention: the structure is given on the simple objects of the category of super vector spaces, the super lines. -/
@[reducible] def superTwist : RibbonCategory (GradedLine (superSign k)) :=
  GradedLine.ribbonOfTwist (fun x => superSign k x x)
    (fun g h => Units.ext <| by
      simp only [map_mul, MonoidHom.mul_apply, Units.val_mul]
      ring)
    fun g => by rw [map_inv, map_inv, MonoidHom.inv_apply, inv_inv]

/-- The ribbon structure with **trivial twist** on super lines: the twist of each line is the
identity.  The dimension of a line is its super-dimension, so the odd line has dimension `-1`.

See more: dgno-braided-fusion-i p.19
Convention: the structure is given on the simple objects of the category of super vector spaces, the super lines. -/
@[reducible] def trivialTwist : RibbonCategory (GradedLine (superSign k)) :=
  GradedLine.ribbonOfTwist (fun _ => 1)
    (fun g h => by rw [mul_one, mul_one, superSign_mul_superSign])
    fun _ => rfl

end Published3
