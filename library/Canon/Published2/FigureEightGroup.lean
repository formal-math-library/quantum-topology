import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The group of the figure-eight knot

The fundamental group of the complement of the figure-eight knot has a presentation with two
meridians as generators and one relation, `⟨a, b | a b a⁻¹ b a = b a b⁻¹ a b⟩`.

## Main definitions

* `Published2.FigureEightGroup`: this group, with `Published2.FigureEightGroup.relator` and the
  generators `Published2.FigureEightGroup.a` and `Published2.FigureEightGroup.b`.
* `Published2.FigureEightGroup.longitude`: the longitude that commutes with the meridian `a`.
* `Published2.FigureEightGroup.rileyPolynomial`: the polynomial whose roots are the parameters of
  the representations of the group by matrices of determinant one.
* `Published2.FigureEightGroup.aPolynomial`: the relation between the eigenvalues of the longitude
  and of the meridian in these representations.
-/

namespace Published2

/-- The **relator** `a b a⁻¹ b a (b a b⁻¹ a b)⁻¹` of the group of the figure-eight knot, a word in
the free group on the two generators `a` and `b`. The generators have the indices `0` and `1`.

See more: berest-samuelson-double-affine-hecke p.22 -/
def FigureEightGroup.relator : FreeGroup (Fin 2) :=
  let a := FreeGroup.of 0
  let b := FreeGroup.of 1
  a * b * a⁻¹ * b * a * (b * a * b⁻¹ * a * b)⁻¹

/-- The **group of the figure-eight knot**, presented with two generators `a` and `b` and the
single relation `a b a⁻¹ b a = b a b⁻¹ a b`.

See more: berest-samuelson-double-affine-hecke p.22
Convention: the presentation is taken as the definition. -/
def FigureEightGroup : Type :=
  PresentedGroup {FigureEightGroup.relator}
deriving Group

namespace FigureEightGroup

/-- The **first generator** `a` of the group of the figure-eight knot, a meridian of the knot.

See more: berest-samuelson-double-affine-hecke p.22 -/
def a : FigureEightGroup :=
  PresentedGroup.of 0

/-- The **second generator** `b` of the group of the figure-eight knot.

See more: berest-samuelson-double-affine-hecke p.22 -/
def b : FigureEightGroup :=
  PresentedGroup.of 1

/-- The **longitude** `b a⁻¹ b⁻¹ a² b⁻¹ a⁻¹ b` of the figure-eight knot, for the meridian `a`.

See more: berest-samuelson-double-affine-hecke p.22 -/
def longitude : FigureEightGroup :=
  b * a⁻¹ * b⁻¹ * a ^ 2 * b⁻¹ * a⁻¹ * b

section Riley

open Polynomial

/-- The **Riley polynomial** `τ² + (3 - μ² - μ⁻²) (1 - τ)` of the figure-eight knot, for a unit `μ`
of a commutative ring. Its roots are the elements `τ` for which the matrices with the rows
`(μ, 1)`, `(0, μ⁻¹)` and `(μ, 0)`, `(τ, μ⁻¹)` satisfy the relation of the group of the knot.

See more: detcherry-kalfagianni-sikora-small-manifolds p.25 -/
noncomputable def rileyPolynomial {R : Type*} [CommRing R] (μ : Rˣ) : R[X] :=
  X ^ 2 + C (3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2) * (1 - X)

end Riley

open MvPolynomial in
/-- The **A-polynomial** of the figure-eight knot, in the eigenvalues `l = X 0` of the longitude and
`m = X 1` of the meridian: `-l + l m² + m⁴ + 2 l m⁴ + l² m⁴ + l m⁶ - l m⁸`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.23
Convention: the factor `l - 1` of the abelian representations is left out. -/
noncomputable def aPolynomial : MvPolynomial (Fin 2) ℤ :=
  -X 0 + X 0 * X 1 ^ 2 + X 1 ^ 4 + 2 * X 0 * X 1 ^ 4 + X 0 ^ 2 * X 1 ^ 4 + X 0 * X 1 ^ 6 -
    X 0 * X 1 ^ 8

end FigureEightGroup

end Published2
