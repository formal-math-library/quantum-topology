/-
The chains of the reduced Khovanov complex as chains of the Khovanov complex.
-/
import Canon.Khovanov.Reduced

/-!
# Lifts of reduced chains

Mark a point on an arc of a link diagram.  The enhanced states whose marked circle is labelled `x`
span a subcomplex of the Khovanov complex, and the quotient by it is the reduced complex.  The other
enhanced states, whose marked circle is labelled `1`, give a basis of the reduced complex, and they
span a complement of the subcomplex.

## Main definition

* `Published3.Khovanov.reducedLift R D p`: the chains of the reduced complex of the diagram `D`
  marked at the arc `p` as the chains of this complement.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- **The lift of reduced chains** of the diagram `D`, marked at the arc `p`, to the Khovanov
complex of `D`.  A generator of the reduced complex is an enhanced state whose marked circle is
labelled `1`, and it goes to itself.  So a reduced chain keeps its coefficients at these enhanced
states and gets the coefficient zero at those whose marked circle is labelled `x`.  The map is
linear and is a section of the projection onto the reduced complex; it does not commute with the
differentials.  The reduced complex is the quotient complex of Section 8 of Lipshitz and Sarkar, A
Khovanov stable homotopy type, whose labels `x₊` and `x₋` are `1` and `x` here.

See more: standard notion (the section of the projection onto the reduced Khovanov complex) -/
noncomputable def reducedLift (R : Type*) [CommRing R] (D : PD) (p : D.Edge) :
    (ReducedState D p → R) →ₗ[R] (EnhancedState D → R) :=
  Function.ExtendByZero.linearMap R fun S => S.1

end Published3.Khovanov
