/-
The sutured differential of any sign assignment, the associated graded complex of the annular
filtration, and the intersection number of the oriented circles of a generator with the arc.
-/
import Canon.Khovanov.AnnularComplex
import Mathlib.Algebra.DirectSum.Module

/-!
# The annular grading as an intersection number, and the associated graded complex

A generator of the Khovanov complex of a diagram on the annulus is a state whose circles are
directed according to their labels.  Its annular grading is read off from the crossings of these
directed circles with the arc `γ` from `X` to `O`.  The part of the differential that keeps the
grading is the differential of the associated graded complex of the annular filtration.

## Main definitions

* `StandardForms.AnnularFiltration.signedAnnularDifferential`: the grading-preserving part `∂₀`
  of the Khovanov differential with the signs `σ`.
* `StandardForms.AnnularFiltration.associatedGraded`, `associatedGradedMap`: the sum of the
  quotients `F_m / F_(m-1)` and the map that a filtered map induces on it.
* `StandardForms.AnnularFiltration.IsLabelOrientation`: the directions of the circles of a
  generator prescribed by its labels.
* `StandardForms.AnnularFiltration.intersectionNumber`: the algebraic number of crossings of the
  arc with the directed circles.
-/

namespace StandardForms.AnnularFiltration

open Diagram KhovanovB

universe u

/-- The part `∂₀` of the Khovanov differential with the signs `σ` that preserves the annular
grading: the matrix entries of the differential between generators of equal grading.

See more: glw-annular-khovanov-homology p.8
Convention: coefficients in any commutative ring; for the signs `edgeSign` it is `KhovanovB.annularDifferential`. -/
def signedAnnularDifferential (R : Type u) [CommRing R] (A : AnnularPD)
    (σ : A.toPD.State → A.toPD.Crossing → ℤ) :
    (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R) :=
  Matrix.vecMulLinear (Matrix.of fun x y =>
    if kDegree A y = kDegree A x then signedDifferential R A.toPD σ (Pi.single x 1) y else 0)

/-- The associated graded module `⨁ F_m / F_(m-1)` of the annular filtration.

See more: standard textbooks
Convention: all homological degrees are kept in one module; the increasing filtration is indexed by all integers. -/
abbrev associatedGraded (R : Type u) [CommRing R] (A : AnnularPD) : Type u :=
  DirectSum ℤ fun m =>
    ↥(annularFiltration R A m) ⧸
      (annularFiltration R A (m - 1)).submoduleOf (annularFiltration R A m)

/-- The map that an endomorphism `d` carrying every term of the annular filtration into itself
induces on the associated graded module: the class of a chain `f` of `F_m` in `F_m / F_(m-1)`
goes to the class of `d f`.

See more: standard textbooks -/
def associatedGradedMap (R : Type u) [CommRing R] (A : AnnularPD)
    (d : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R))
    (hd : ∀ m, ∀ f ∈ annularFiltration R A m, d f ∈ annularFiltration R A m) :
    associatedGraded R A →ₗ[R] associatedGraded R A :=
  DirectSum.lmap fun m =>
    Submodule.mapQ _ _ (d.restrict (hd m)) fun f hf => hd (m - 1) f.1 hf

/-- The sides `a` with `E a = true` face the point `O`.  In each connected piece of the diagram they
are the sides of one region; if `γ` meets the piece, it is the region into which `γ` passes at the
last meeting. -/
def FacesInfinity (A : AnnularPD) (E : A.toPD.Side → Bool) : Prop :=
  (∀ a, ∃ b, E b ∧ A.toPD.SamePiece a b) ∧
    (∀ a, E a → ∀ b, A.toPD.SamePiece a b → (E b ↔ A.toPD.SameFace a b)) ∧
    ∀ i : Fin A.gamma.length,
      (∀ j, i < j → ¬ A.toPD.SamePiece (A.gamma.get i) (A.gamma.get j)) →
        E (A.toPD.otherSide (A.gamma.get i))

/-- The function `r` on the sides of the arcs directs the circles of the generator `x` as in its
**oriented Kauffman state**, `r a` being true when the side `a` is to the right of its circle: in
the plane, the sphere without `O`, a circle labelled `v₊` runs counterclockwise and one labelled
`v₋` clockwise.

The function `χ` tells which sides lie outside the circle `C`, on the side of `O`: it is constant on
the regions of the diagram and changes across the arcs of `C`.  The outside is on the right of `C`
if `C` runs counterclockwise.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.9
Convention: the generators are the oriented Kauffman states, v₊ counterclockwise and v₋ clockwise, O being at infinity; the code of a diagram does not record in which region of a connected piece that γ misses the point O lies, so that any is allowed. -/
def IsLabelOrientation (A : AnnularPD) (x : EnhancedState A.toPD) (r : A.toPD.Side → Bool) :
    Prop :=
  ∃ E, FacesInfinity A E ∧ ∀ C : A.toPD.Circle x.state, ∃ χ : A.toPD.Side → Bool,
    (∀ a b, A.toPD.SameFace a b → χ a = χ b) ∧
    (∀ a, χ (A.toPD.otherSide a) =
      if A.toPD.circleOf x.state (A.toPD.sideEdge a) = C then !χ a else χ a) ∧
    ∀ a, A.toPD.circleOf x.state (A.toPD.sideEdge a) = C →
      (∀ b, E b → A.toPD.SamePiece a b → χ b = true) ∧ r a = if x.label C then !χ a else χ a

/-- The algebraic intersection number of the arc `γ` with the circles directed by `r`: every
meeting counts `+1` if the tangents of `γ` and of the circle, in that order, form a positive
basis, that is, if `γ` comes from the left of the circle, and `-1` if it comes from the right.

See more: glw-annular-khovanov-homology p.8
Convention: r a means side a is right of its directed circle. The arc γ runs from X to O, each entry the side from which γ arrives, and is the first vector of the basis: a meeting counts +1 when γ comes from the left of the circle, -1 when from the right. -/
def intersectionNumber (A : AnnularPD) (r : A.toPD.Side → Bool) : ℤ :=
  ∑ i : Fin A.gamma.length, if r (A.gamma.get i) then -1 else 1

end StandardForms.AnnularFiltration
