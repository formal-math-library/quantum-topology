import Mathlib.Algebra.Algebra.Defs

/-!
# The bracket of a crossing in an algebra

Kauffman's bracket replaces a crossing by a combination of its two smoothings. For a crossing of two
neighbouring strands of a braid these are the identity and the generator of the Temperley–Lieb
algebra with a cup and a cap at the two strands. The same combination makes sense in every algebra
on which the Temperley–Lieb algebra is represented.

## Main definition

* `Published3.bracketCrossing x y e`: the combination `x • 1 + y • e`.
-/

namespace Published3

/-- The value of a crossing of two neighbouring strands under Kauffman's bracket, in an algebra in
which `e` stands for the cup and cap at these strands. The smoothing into two parallel strands has
the weight `x`, and the smoothing into a cup and a cap the weight `y`.

See more: rolfsen-tutorial-braid-groups p.12 ; rolfsen-tutorial-braid-groups p.13 ; aharonov-jones-landau p.7
Convention: the weights are independent, as in the bracket with three variables; an Artin generator has the weights `A`, `A⁻¹` in one of the sources and `A⁻¹`, `A` in the other. -/
def bracketCrossing {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (x y : R) (e : A) :
    A :=
  x • 1 + y • e

end Published3
