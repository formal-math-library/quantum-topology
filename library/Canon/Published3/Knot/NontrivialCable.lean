/-
Non-trivial cables of knots in the 3-sphere.
-/
import Canon.Knot.Cable

/-!
# Non-trivial cables

The `(p, q)`-cable of a knot runs `q` times along the knot.  For `q = 1` and `q = -1` the cable is
isotopic to the knot, up to its direction, and for `q = 0` it is a meridian of the knot; the other
cables are the non-trivial ones.

## Main definitions

* `Published3.IsNontrivialCable p q K C`: the knot `C` is a non-trivial `(p, q)`-cable of the knot
  `K`.
-/

open scoped Manifold

namespace Published3

/-- The knot `C` is a *non-trivial `(p, q)`-cable* of the knot `K` in the 3-sphere: it is a
`(p, q)`-cable of `K` (`Knot.IsCable`), and the number `q` of times that it runs along `K` is at
least two in absolute value.

See more: kalfagianni-tran-knot-cabling p.2
Convention: the pair `(p, q)` is read as for `Knot.IsCable`: `q` is the number of times the cable runs along the knot, so `p` and `q` are coprime. -/
def IsNontrivialCable (p q : ℤ)
    (K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  Knot.IsCable p q K C ∧ 1 < |q|

end Published3
