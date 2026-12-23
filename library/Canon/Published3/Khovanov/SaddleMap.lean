/-
Saddles between two smoothings of a link diagram and their maps for a rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoCube
import Mathlib.Data.Matrix.Basic

/-!
# Saddle maps between smoothings

A smoothing of a link diagram is a collection of disjoint circles.  It is given here by a set `P`
of points of the diagram, at least one on every circle, and the equivalence relation on `P` of
lying on one circle; the circles are its classes.  Two smoothings that differ at one crossing are
joined by a saddle, which merges two circles into one or splits one circle into two.

For the Frobenius algebra `A = R[X]/(X² - hX - t)` a smoothing carries the tensor power of `A`
over its circles, free on the labellings of the circles by `1` and `X`.  The saddle acts by the
product or by the comultiplication of `A` on the circles that it touches.  A marked point makes
the tensor power an `A`-module, by multiplication on the circle through that point.

## Main definitions

* `Published3.Smoothing.IsSaddle r s p q`: the smoothings `r` and `s` differ by a saddle at the
  points `p` and `q`;
* `Published3.Smoothing.saddleMatrix h t H`: the matrix of the map of the saddle `H`;
* `Published3.Smoothing.markedPointMatrix h t r e`: the matrix of the action of `X` at the marked
  point `e`.
-/

namespace Published3

namespace Smoothing

open KhovanovB

variable {P : Type*}

/-- The smoothing `s` merges two circles of the smoothing `r`, the one through `p` and the one
through `q`: these are different circles of `r`, and two points lie on one circle of `s` exactly
when they lie on one circle of `r` or when one of them lies on the first and the other one on the
second of these two circles. -/
def IsMerge (r s : Setoid P) (p q : P) : Prop :=
  ¬ r p q ∧ ∀ u v, s u v ↔ r u v ∨ (r u p ∧ r v q) ∨ (r u q ∧ r v p)

/-- The smoothings `r` and `s` differ by a **saddle** at the points `p` and `q`: either two
circles of `r`, one through `p` and the other one through `q`, merge into one circle of `s`, or one
circle of `r` through both points splits into two circles of `s`, one through `p` and the other
one through `q`.  The other circles of `r` and `s` are the same.

See more: lawson-lipshitz-sarkar-burnside p.7
Convention: a smoothing is given by a set of points, at least one on each of its circles, and the relation of lying on one circle; `p` and `q` are points of the two strands next to the saddle. -/
def IsSaddle (r s : Setoid P) (p q : P) : Prop :=
  IsMerge r s p q ∨ IsMerge s r p q

universe u

variable {R : Type u} [CommRing R] (h t : R)

open Classical in
/-- The matrix of the map of a saddle from the smoothing `r` to the smoothing `s`, for the
Frobenius algebra `A = R[X]/(X² - hX - t)`, in the bases of the labellings of the circles by `1` and
`X`: the entry at `x`, `y` is the coefficient of the labelling `y` of the circles of `s` in the
image of the labelling `x` of the circles of `r`.  If the saddle merges the circles through `p` and
`q`, their labels are multiplied in `A`; if it splits the circle through `p` and `q`, its label goes
to its coproduct, with the first factor on the circle through `p` and the second one on the circle
through `q`.  The labels of the other circles are kept.

See more: lawson-lipshitz-sarkar-burnside p.8
See more: khovanov-link-homology-frobenius p.3
Convention: the label `false` is `1` and `true` is `X`; the rows of the matrix are the labellings of the source; no sign of an edge of the cube is included. -/
noncomputable def saddleMatrix {r s : Setoid P} {p q : P} (_H : IsSaddle r s p q) :
    Matrix (Quotient r → Bool) (Quotient s → Bool) R :=
  Matrix.of fun x y =>
    if ∀ u, ¬ r u p → ¬ r u q → y (Quotient.mk s u) = x (Quotient.mk r u) then
      if r p q then
        rankTwoComulCoeff h t (x (Quotient.mk r p)) (y (Quotient.mk s p)) (y (Quotient.mk s q))
      else rankTwoMulCoeff h t (x (Quotient.mk r p)) (x (Quotient.mk r q)) (y (Quotient.mk s p))
    else 0

open Classical in
/-- The matrix of the action of `X` at the marked point `e` on the tensor power of the Frobenius
algebra `A = R[X]/(X² - hX - t)` over the circles of the smoothing `r`, in the basis of the
labellings of the circles by `1` and `X`: the entry at `x`, `y` is the coefficient of the labelling
`y` in the image of the labelling `x`.  The label of the circle through `e` is multiplied by `X` in
`A`, and the labels of the other circles are kept.

See more: hedden-ni-khovanov-module-detection p.5
Convention: the source's algebra is the case `h = t = 0`; the label `false` is `1` and `true` is `X`; the rows of the matrix are the labellings before the multiplication. -/
noncomputable def markedPointMatrix (r : Setoid P) (e : P) :
    Matrix (Quotient r → Bool) (Quotient r → Bool) R :=
  Matrix.of fun x y =>
    if ∀ u, ¬ r u e → y (Quotient.mk r u) = x (Quotient.mk r u) then
      rankTwoMulCoeff h t true (x (Quotient.mk r e)) (y (Quotient.mk r e))
    else 0

end Smoothing

end Published3
