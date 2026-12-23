/-
The reduced Khovanov complex as a subcomplex of the Khovanov complex.
-/
import Canon.Khovanov.Reduced

/-!
# The reduced complex as a subcomplex

Mark a point on an arc of a link diagram.  The enhanced states whose marked circle is labelled `1`
are a basis of the reduced Khovanov complex, a quotient of the Khovanov complex.  The enhanced
states whose marked circle is labelled `x` span a subcomplex that is isomorphic to it.

## Main definition

* `Published3.Khovanov.reducedInclusion R D p`: the inclusion of the reduced complex of the diagram
  `D` marked at the arc `p` as this subcomplex.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- **The inclusion of the reduced Khovanov complex** of the diagram `D`, marked at the arc `p`,
into the Khovanov complex of `D`.  The basis vector of an enhanced state whose marked circle is
labelled `1` goes to the basis vector of the enhanced state in which this circle is labelled `x` and
nothing else is changed.  The image is the subcomplex spanned by the enhanced states whose marked
circle is labelled `x`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.56
See more: shumakovitch-torsion-khovanov-homology p.8
Convention: the reduced complex is given by its quotient model `KhovanovB.reducedDifferential`, and the map is its isomorphism onto the subcomplex model followed by the inclusion; it keeps the height and lowers the reduced quantum degree by one; the coefficients are any commutative ring. -/
noncomputable def reducedInclusion (R : Type*) [CommRing R] (D : PD) (p : D.Edge) :
    (ReducedState D p → R) →ₗ[R] (EnhancedState D → R) :=
  (Pi.basisFun R (ReducedState D p)).constr R fun S =>
    Pi.single ⟨S.1.state, Function.update S.1.label (D.circleOf S.1.state p) true⟩ 1

end Published3.Khovanov
