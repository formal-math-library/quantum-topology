/-
The twist formulas of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Operators
import Canon.Skein.Algebra.Stacking

/-!
# q-commutators and the twists of the six knot operators

## Main definitions

* `Published3.qCommutator u f g`: the q-commutator of two elements of an algebra, divided by
  `q^{1/2} - q^{-1/2}`, for `q^{1/4} = u`.
* `Published3.twistedKnotOperator u w l m`: the operator to which the twist along the loop `l` takes
  the knot operator of the loop `m`.
-/

noncomputable section

namespace Published3

open GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The **q-commutator** of two elements of an algebra, in the normalisation
`(q^{1/4} f g - q^{-1/4} g f) / (q^{1/2} - q^{-1/2})` with `q^{1/4} = u`.

See more: arthamonov-shakirov-genus-two-generalization p.7
Convention: two elements of any algebra in place of two knot operators, and any unit `u` of the field; for `q = 1`, outside the source's domain, the value is `0`. -/
def qCommutator {B : Type*} [Ring B] [Algebra K B] (u : Kˣ) (f g : B) : B :=
  ((u : K) ^ 2 - (u : K) ^ (-2 : ℤ))⁻¹ • deformedCommutator u f g

/-- Two of the six loops cross: one is an `A_i` and the other a `B_{ij}`. -/
def loopsCross : Loop → Loop → Bool
  | .A i, .B k | .B k, .A i => i ≠ k
  | _, _ => false

/-- The **twist formula** of the genus two spherical DAHA: the operator to which the twist along the
loop `l` takes the knot operator of the loop `m`. It is the knot operator itself when the loops are
equal or disjoint, and its q-commutator with the knot operator of `l` when they cross.

See more: arthamonov-shakirov-genus-two-generalization p.7
See more: arthamonov-shakirov-genus-two-generalization p.8
Convention: the operators act on rational functions, and `q^{1/4} = u`, `t^{1/4} = w` are any two units of a field; the twists along the `B` loops are the `b_{ij}` of the source and those along the `A` loops its `a_k`. -/
def twistedKnotOperator (u w : Kˣ) (l m : Loop) : Module.End K (RatFun K) :=
  if loopsCross l m then qCommutator u (knotOperator u w m) (knotOperator u w l)
  else knotOperator u w m

end Published3
