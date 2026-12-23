import Canon.AlgebraicSet.PurePart
import Mathlib.Analysis.Complex.Basic

/-!
# Essential equality of plane algebraic sets

Garoufalidis compares the characteristic variety and the deformation variety of a knot, two
algebraic subsets of the plane `ℂ²`, only through their parts of pure dimension one and only up
to lines on which the second coordinate is constant.

## Main definition

* `QHolonomic.IsEssentiallyEqual V W`: the one-dimensional part of `V` is the one-dimensional
  part of `W` together with finitely many lines `{p | p 1 = a}`.
-/

namespace QHolonomic

/-- Essential equality of two subsets `V` and `W` of the plane `ℂ²`: the union of the
one-dimensional irreducible components of `V` equals the union of the one-dimensional irreducible
components of `W` together with finitely many lines `{p | p 1 = a}`, `a ∈ ℂ`, on which the
second coordinate is constant. Isolated points and the position of the lines do not matter. The
relation is reflexive and transitive but, read literally as here, not symmetric: the extra lines
sit in the first set `V`, which in the source is the characteristic variety of a knot, the second
being its deformation variety. For sets that are not Zariski closed the components are those of
the closure.

See more: garoufalidis-characteristic-deformation p.4
Convention: a point `p : Fin 2 → ℂ` is the pair `(x, y) = (p 0, p 1)`; for the varieties of a knot `p 0` is the coordinate of the shift or longitude `L` and `p 1` that of the meridian `M`. -/
def IsEssentiallyEqual (V W : Set (Fin 2 → ℂ)) : Prop :=
  ∃ S : Finset ℂ, MvPolynomial.purePart ℂ 1 V = MvPolynomial.purePart ℂ 1 W ∪ {p | p 1 ∈ S}

end QHolonomic
