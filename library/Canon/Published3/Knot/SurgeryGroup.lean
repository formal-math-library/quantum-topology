/-
Longitudes in the Wirtinger presentation of a link diagram, and the group after surgery on the link.
-/
import Canon.Diagram.Linking
import Canon.Published3.Diagram.Ascending
import Canon.Published3.Knot.Wirtinger
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Longitudes and surgery

The longitudes of a link can be read off a diagram: go once around a component and write down the
generators of the arcs under which it passes.  Surgery on some of the components makes a curve on
the boundary torus of each of them trivial, which adds one relation for each of these components to
the Wirtinger presentation.

## Main definitions

* `Published3.Wirtinger.framedLongitude o n x`: the longitude with framing `n` of the component
  through the place `x`.
* `Published3.Wirtinger.SurgeryGroup o s p q`: the link group after surgery with the coefficients
  `p c / q c` on the components `c` in `s`.
* `Published3.Wirtinger.toSurgeryGroup o s p q`: the homomorphism from the link group to it.
-/

open Diagram

namespace Published3.Wirtinger

variable {D : PD}

/-- The **longitude with framing `n`** of a component of an oriented link diagram, as an element of
the link group.  It is read once around the component, in its direction, from the place `x`, which
is the edge at a dart or a component without crossings.  Whenever the component passes under an arc,
the generator of this arc is written down, to the power `1` at a positive crossing and `-1` at a
negative one.  The product is the longitude with the blackboard framing, the writhe of the
component, and it is multiplied by the power of the meridian at `x` that changes the framing to `n`.
The framing is the linking number of the longitude with the component, so the preferred longitude
has framing `0`.

See more: purcell-hyperbolic-knot-theory p.330
See more: goussarov-polyak-viro-virtual p.5
Convention: the generators are multiplied from left to right in the order of the passages, as the relators `Published3.Wirtinger.relator` demand, so that the longitude commutes with the meridian at `x`; another place on the component gives a conjugate pair of a meridian and a longitude. -/
def framedLongitude (o : D.Orientation) (n : ℤ) : D.Dart ⊕ Fin D.loops → LinkGroup D o :=
  Sum.elim
    (fun d => (((passages D [if o.out d then d else D.edge d]).filter fun a => !D.isOver a).map
        fun a => meridian o (arcOf (D.rot a)) ^ D.sign o a.1).prod *
      meridian o (arcOf d) ^ (n - D.linking o (D.componentOf d) (D.componentOf d)))
    fun k => meridian o (loopArc k) ^ n

/-- The link group after **surgery** on the components `c` in the set `s` of an oriented link, with
the coefficients `p c / q c`, where `p c` and `q c` are relatively prime.  The surgery makes the
element `μ ^ p c * λ ^ q c` trivial, `μ` being a meridian of the component `c` and `λ` its preferred
longitude.  With `q c = 1` this is the longitude with framing `p c`.  The components outside `s`
remain removed, so this is the fundamental group of their complement in the new manifold.

See more: clay-rolfsen-ordered-groups p.62
See more: clay-rolfsen-ordered-groups p.63 -/
def SurgeryGroup (o : D.Orientation) (s : Set D.Component) (p q : D.Component → ℤ) : Type :=
  LinkGroup D o ⧸ Subgroup.normalClosure {g | ∃ c ∈ s, ∃ x,
    Sum.elim D.componentOf D.loopComponent x = c ∧
      meridian o (Sum.elim arcOf loopArc x) ^ p c * framedLongitude o 0 x ^ q c = g}
deriving Group

/-- The homomorphism from the link group to the group after surgery that is induced by the inclusion
of the complement of the link in the new manifold.  It kills the surgery curves.

See more: clay-rolfsen-ordered-groups p.62 -/
def toSurgeryGroup (o : D.Orientation) (s : Set D.Component) (p q : D.Component → ℤ) :
    LinkGroup D o →* SurgeryGroup o s p q :=
  QuotientGroup.mk' _

end Published3.Wirtinger
