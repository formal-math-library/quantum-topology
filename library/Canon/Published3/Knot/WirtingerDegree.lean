/-
The homomorphism from the link group to the infinite cyclic group.
-/
import Canon.Published3.Knot.WirtingerLabelling
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The degree on the link group

The relations of the Wirtinger presentation only say that meridians are conjugate.  So every
meridian can be sent to the generator `t` of the infinite cyclic group.

## Main definitions

* `Published3.Wirtinger.degree o`: the homomorphism from the link group to `⟨t⟩` with value `t` on
  every meridian.
-/

open Diagram

namespace Published3.Wirtinger

variable {D : PD}

/-- The homomorphism from the link group of an oriented diagram to the infinite cyclic group `⟨t⟩`
that sends the meridian of every arc to `t`.  For a knot it is the abelianisation of the knot group.

See more: purcell-hyperbolic-knot-theory p.330
Convention: the group `⟨t⟩` is `Multiplicative ℤ`, with `t` the element `1`; the diagram may be one of a link, and the meridians of all components are sent to `t`. -/
def degree (o : D.Orientation) : LinkGroup D o →* Multiplicative ℤ :=
  (homEquiv (Multiplicative ℤ) o).symm
    ⟨fun _ => Multiplicative.ofAdd 1, fun _ _ _ => mul_comm _ _⟩

end Published3.Wirtinger
