/-
The side of the tube around a component of a bottom-top tangle.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic

/-!
# The side of a tube

A cobordism is presented by a tangle: tubes around the components of the tangle are dug out of a
cube.  The boundary of what is left consists of the boundary of the cube, without the end discs of
the tubes, and of the sides of the tubes.

## Main definitions

* `Published2.TangleExterior.tubeSide T a`: the side of the tube around the component `a` of the
  bottom-top tangle `T`.
-/

open FiniteTypeFoundations

namespace Published2.TangleExterior

/-- The *side* of the tube around the component `a` of the bottom-top tangle `T`: the annulus of the
points of the tube whose disc coordinate has modulus `1`.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Cheptea, Habiro and Massuyeau, A functorial LMO invariant for Lagrangian cobordisms,
arXiv:math/0701277, Section 2.3, Definition 2.9) -/
def tubeSide {g f : ℕ} (T : BottomTopTangle g f) (a : ArcIndex g f) : Set T.carrier :=
  T.tube a '' {p | ‖(p.2 : ℂ)‖ = 1}

end Published2.TangleExterior
