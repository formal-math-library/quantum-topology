import Mathlib.Algebra.Ring.Defs

/-!
# Schur's expression

Schur's inequality says that `x^t (x - y) (x - z) + y^t (y - x) (y - z) + z^t (z - x) (z - y)` is
not negative when `x`, `y` and `z` are not negative. For `t = 2` this expression in the eigenvalues
of the Ricci tensor occurs in Hamilton's work on three-manifolds of positive Ricci curvature.

## Main definition

* `Published3.schurExpression t x y z`: the expression.
-/

namespace Published3

/-- **Schur's expression** `x^t (x - y) (x - z) + y^t (y - x) (y - z) + z^t (z - x) (z - y)` in
three numbers. For `t = 2` and the eigenvalues `x`, `y`, `z` of the Ricci tensor of a three-manifold
it is the quartic of Hamilton that bounds the reaction of the traceless Ricci tensor under the Ricci
flow.

See more: standard notion (Schur's inequality)
See more: Hamilton, Three-manifolds with positive Ricci curvature, §10
Convention: the exponent is a natural number and the numbers lie in any commutative ring. -/
def schurExpression {R : Type*} [CommRing R] (t : ℕ) (x y z : R) : R :=
  x ^ t * (x - y) * (x - z) + y ^ t * (y - x) * (y - z) + z ^ t * (z - x) * (z - y)

end Published3
