/-
The Azumaya locus of an algebra.
-/
import Canon.RingTheory.PIDegree
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Azumaya locus

Let `A` be an algebra with centre `Z`.  The fibre of `A` at a maximal ideal `m` of `Z` is the
algebra `(Z ⧸ m) ⊗[Z] A` over the field `Z ⧸ m`, the quotient of `A` by the ideal which `m`
generates.  The point `m` lies in the *Azumaya locus* of `A` when this fibre is the algebra of
`D × D` matrices over `Z ⧸ m`, where `D` is the PI-degree of `A`.

## Main definitions

* `Algebra.azumayaLocus k A`: the Azumaya locus of the `k`-algebra `A`, a set of points of the
  maximal spectrum of the centre of `A`.

The condition on the fibre is stated in `RingHom.azumayaLocus f`, the Azumaya locus of `A` along a
ring homomorphism `f : B →+* A` from a commutative ring `B` with central image; the Azumaya locus
of `A` is the case of the inclusion of the centre.
-/

open scoped TensorProduct

/-- The Azumaya locus of a ring `A` along a ring homomorphism `f : B →+* A` from a commutative
ring `B` with central image: the maximal ideals `m` of `B` at which the fibre `(B ⧸ m) ⊗[B] A` of
the `B`-algebra `A` is isomorphic, as an algebra over the field `B ⧸ m`, to the algebra of
`D × D` matrices over `B ⧸ m`, where `D` is the PI-degree of `A` (`Ring.piDegreeB`).  If the image
of `f` is not central, the set is empty. -/
def RingHom.azumayaLocus {B A : Type*} [CommRing B] [Ring A] (f : B →+* A) :
    Set (MaximalSpectrum B) :=
  {m | ∃ h : ∀ (b : B) (a : A), Commute (f b) a,
    letI : Algebra B A := f.toAlgebra' h
    Nonempty ((B ⧸ m.asIdeal) ⊗[B] A ≃ₐ[B ⧸ m.asIdeal]
      Matrix (Fin (Ring.piDegreeB A)) (Fin (Ring.piDegreeB A)) (B ⧸ m.asIdeal))}

/-- The Azumaya locus of an algebra `A` over a commutative ring `k`: the set of maximal ideals `m`
of the centre `Z` of `A` such that the fibre `(Z ⧸ m) ⊗[Z] A` of `A` at `m`, the quotient of `A`
by the ideal which `m` generates, is isomorphic as an algebra over the field `Z ⧸ m` to the
algebra of `D × D` matrices over `Z ⧸ m`, where `D` is the PI-degree of `A` (`Ring.piDegreeB`).
In the source this fibre is a finite dimensional algebra over the complex numbers, so that the
field `Z ⧸ m` is the complex numbers.

Over a field `Z ⧸ m` that is not algebraically closed there are central simple algebras other than
matrices.  A point with such a fibre is left out, although the localisation of `A` at it can be an
Azumaya algebra: the locus of the real quaternions is empty.

See more: korinman-stated-skein-survey p.44
Convention: any algebra; in the source it is prime, complex and finite over its centre `Z`, so that `Z ⧸ m` is the complex numbers; over a field `Z ⧸ m` not algebraically closed, Azumaya points can be left out: the real quaternions have none here; `k` plays no part; PI-degree 0 asks for a zero fibre -/
def Algebra.azumayaLocus (k : Type*) (A : Type*) [CommSemiring k] [Ring A] [Algebra k A] :
    Set (MaximalSpectrum (Subalgebra.center k A)) :=
  RingHom.azumayaLocus ((Subalgebra.center k A).val : Subalgebra.center k A →+* A)
