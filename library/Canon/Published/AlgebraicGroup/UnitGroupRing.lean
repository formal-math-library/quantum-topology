/-
The norm form of a free finite algebra and the coordinate ring of its group of units.
-/
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The unit group of a free finite algebra as a group scheme

For an algebra `A` over a commutative ring `R` with a finite basis `b`, the units of `S ⊗ A`, for
the commutative `R`-algebras `S`, are the points of an affine group scheme. An element
`∑ sᵢ ⊗ bᵢ` is a unit exactly when its norm is a unit, so that the coordinate ring of this scheme is
the polynomial ring in the coordinates `xᵢ` with the norm form inverted.

## Main definitions

* `Published.AlgebraicGroup.normForm b`: the norm form of `A` in the basis `b`.
* `Published.AlgebraicGroup.UnitGroupRing b`: the coordinate ring of the unit group of `A`.
-/

open scoped TensorProduct

namespace Published.AlgebraicGroup

noncomputable section

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {ι : Type*} [Fintype ι]

/-- The **norm form** of the algebra `A` in the basis `b`: the norm over the polynomial ring
`R[xᵢ]` of the element `∑ xᵢ bᵢ` of `R[xᵢ] ⊗ A`, that is, the determinant of the left
multiplication by it.

Original citation: Poonen (2017), Rational points on varieties, p.17.
See more: Wikipedia, Norm form
Convention: for any algebra with a finite basis over a commutative ring, not only a finite field extension; the norm is taken over the polynomial ring instead of its fraction field, with the same value. -/
def normForm (b : Module.Basis ι R A) : MvPolynomial ι R :=
  Algebra.norm (MvPolynomial ι R) (∑ i, (MvPolynomial.X i : MvPolynomial ι R) ⊗ₜ[R] b i)

/-- The **coordinate ring of the unit group** of an algebra `A` with a finite basis `b` over `R`:
the polynomial ring in the coordinates `xᵢ` of the elements of `A`, with the norm form inverted. It
represents the group scheme `S ↦ (S ⊗ A)ˣ`.

See more: getz-hahn p.16
See more: getz-hahn p.7
Convention: the ring is given by the coordinates of a basis; other bases give isomorphic rings. -/
def UnitGroupRing (b : Module.Basis ι R A) : Type _ :=
  Localization.Away (normForm b)
deriving CommRing, Algebra R, Algebra (MvPolynomial ι R), IsScalarTower R (MvPolynomial ι R)

instance (b : Module.Basis ι R A) : IsLocalization.Away (normForm b) (UnitGroupRing b) :=
  inferInstanceAs (IsLocalization.Away (normForm b) (Localization.Away (normForm b)))

end

end Published.AlgebraicGroup
