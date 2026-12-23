import Canon.Diagram.Reidemeister
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Defs

/-!
# Invariants of regular isotopy with a curl factor

Kauffman's bracket and his two-variable polynomial are computed from unoriented link diagrams by
functions that the second and third Reidemeister moves do not change and that the first move, the
addition of a curl, multiplies by a fixed factor or by its inverse.  For an oriented diagram the
factor is then taken off with a power given by the writhe.

## Main definition

* `Published3.IsRegularIsotopyInvariant a f`: the function `f` is invariant under regular isotopy
  and is multiplied by `a` when a positive curl is added.
-/

namespace Published3

open Diagram

variable {R : Type*} [CommRing R]

/-- The function `f` on unoriented link diagrams is an **invariant of regular isotopy with the
curl factor `a`**: it takes the same value on two diagrams that differ by a relabelling or by a
second or third Reidemeister move, it is multiplied by `a` when a positive curl is added to a
diagram, and by `a⁻¹` when a negative curl is added.  Conversely the value is divided by `a` when a
positive curl is removed.

See more: cdm-vassiliev-book p.59
Convention: a curl is positive when its crossing has writhe `+1`, for either orientation of the strand; `a` is a unit of any commutative ring; of the source's relations for `Λ` only these are asked, neither the relation between the four diagrams nor a value on the circle. -/
def IsRegularIsotopyInvariant (a : Rˣ) (f : PD → R) : Prop :=
  (∀ D D' : PD, D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D' → f D = f D') ∧
  (∀ D D' : PD, PD.AddsCurl true D D' → f D' = a * f D) ∧
    ∀ D D' : PD, PD.AddsCurl false D D' → f D' = (a⁻¹ : Rˣ) * f D

end Published3
