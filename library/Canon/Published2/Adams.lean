/-
The Adams operations on the space of Jacobi diagrams on a circle.
-/
import Canon.Lemmas.Links2.Adams

/-!
# Adams operations on Jacobi diagrams

The covering `z ↦ z ^ q` of the unit circle is a circle that winds `q` times around it. Lifting the
legs of a Jacobi diagram to this circle in all possible ways, and adding up the diagrams obtained,
gives the operation `ψ^q` on the space of Jacobi diagrams on a circle.

## Main definition

* `Published2.Adams.operation k q`: the operation `ψ^q`.
-/

noncomputable section

namespace Published2.Adams

open Jacobi

variable (k : Type*) [CommRing k]

/-- The *Adams operation* `ψ^q`, for an integer `q`, on the space of Jacobi diagrams on a circle
modulo the relations AS, IHX and STU. For `q ≠ 0` it sends the class of a diagram to the sum of the
classes of all its liftings to the covering `z ↦ z ^ q` of the circle; `ψ^0` keeps the class of the
empty diagram and sends the class of any other diagram to zero.

For `q < 0` the covering reverses the orientation of the circle, and the sum gets the sign
`(-1) ^ n`, where `n` is the number of the trivalent vertices of the diagram off the circle: this is
the sign with which the relation STU holds on the reversed circle.

See more: bar-natan-vassiliev-invariants p.19
Convention: the sign of `q` to the power `n` for negative `q`; any commutative ring. -/
def operation (q : ℤ) : ClosedSpace k →ₗ[k] ClosedSpace k :=
  TangleSpace.lift
    (fun D => (q.sign : k) ^ Fintype.card D.V • ∑ s, TangleSpace.of k _ (lift D q s))
    (fun _ _ h => signedSum_iso k q h)
    (fun D v _ _ hij => signedSum_swapSlots k q D v hij)
    (fun D _ _ hD hvw => signedSum_ihx k q D hD hvw)
    (fun D _ _ _ _ _ hab _ hl => signedSum_stu k q D hab hl)
    (fun _ _ _ h => by cases h)

end Published2.Adams

end
