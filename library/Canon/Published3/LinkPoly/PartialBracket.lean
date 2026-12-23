/-
The Kauffman bracket of a link diagram in which some of the crossings are smoothed already.
-/
import Canon.Diagram.Basic

/-!
# The bracket of a partial smoothing

When the Kauffman bracket of a link diagram is expanded one crossing after the other, the diagrams
in between have some of their crossings smoothed and the others left.  Such a partial smoothing is
given by a diagram, the set of the crossings that are left and a state, which says how the others
are smoothed.  Its bracket is the state sum over the smoothings of the crossings that are left.

## Main definitions

* `Published3.partialBracket A D L s`: the bracket, at a unit `A` of a commutative ring, of the
  diagram `D` with the crossings outside `L` smoothed as in the state `s`.
-/

namespace Published3

open Diagram

/-- The **Kauffman bracket of a partial smoothing** of a link diagram `D`, at a unit `A` of a
commutative ring.  The crossings outside the set `L` are smoothed as the state `s` says, those in
`L` are left.  The bracket is the sum over all subsets `T` of `L` of
`A ^ (a - b) * (-A ^ 2 - A ^ (-2)) ^ c`, where the `b` crossings in `T` get the `B`-smoothing, the
`a` other crossings in `L` get the `A`-smoothing, and `c` is the number of circles that result.
The smoothings that are prescribed by `s` have no weight.

See more: abdiel-frohman-frobenius p.10
See more: standard textbooks
Convention: stated for diagrams in the plane, the source's lie on a surface, so that every circle contributes `-A ^ 2 - A ^ (-2)`; the `A`-smoothing, of weight `A`, is the one turning clockwise from the over strand; the values of `s` in `L` are not used. -/
def partialBracket {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (L : Finset D.Crossing)
    (s : D.State) : R :=
  ∑ T ∈ L.powerset, (A : R) ^ (L \ T).card * ((A⁻¹ : Rˣ) : R) ^ T.card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
      D.numCircles fun c => if c ∈ L then decide (c ∈ T) else s c

end Published3
