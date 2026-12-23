/-
The Azumaya locus of a ring, and its fully Azumaya locus over a commutative ring that maps to the
centre.
-/
import Canon.RingTheory.Azumaya.Basic
import Canon.RingTheory.AzumayaLocus
import Mathlib.RingTheory.Ideal.Maps

/-!
# The Azumaya locus and the fully Azumaya locus of a ring

Let `R` be a ring with centre `Z`.  The fibre of `R` at a maximal ideal `m` of `Z` is the algebra
`(Z ⧸ m) ⊗[Z] R` over the field `Z ⧸ m`, and `m` lies in the *Azumaya locus* of `R` when this
fibre is the algebra of `D × D` matrices over `Z ⧸ m`, with `D` the PI-degree of `R`.

Let `Fr : B₀ → Z` be a ring homomorphism from a commutative ring, such as the inclusion of a
subring `Z₀` of `Z`.  It induces a map `π` from the maximal ideals of `Z` to the prime ideals of
`B₀`, sending `m` to its preimage; when `Z` is integral over `B₀`, as for the Frobenius morphisms
of quantum algebras at roots of unity, the preimage of a maximal ideal is maximal and `π` is a
map of maximal spectra.  A maximal ideal `x` of `B₀` lies in the *fully Azumaya locus* when every
point of the fibre of `π` over `x` lies in the Azumaya locus of `R`.

## Main definitions

* `Ring.azumayaLocus R`: the Azumaya locus of the ring `R`, a set of maximal ideals of its centre.
* `Ring.fullyAzumayaLocus Fr`: the fully Azumaya locus of `R` along a ring homomorphism `Fr` from
  a commutative ring to the centre of `R`, a set of maximal ideals of the source of `Fr`.
* `Subring.fullyAzumayaLocus Z₀`: the fully Azumaya locus of `R` over a subring `Z₀` of its
  centre, a set of maximal ideals of `Z₀`.
-/

namespace Ring

/-- The *Azumaya locus* of a ring `R` with centre `Z`: the set of the maximal ideals `m` of `Z`
such that the fibre `(Z ⧸ m) ⊗[Z] R` of `R` at `m`, the quotient of `R` by the ideal which `m`
generates, is isomorphic as an algebra over the field `Z ⧸ m` to the algebra of `D × D` matrices
over `Z ⧸ m`, where `D` is the PI-degree of `R` (`Ring.piDegreeB`).  It is the Azumaya locus of
`R` along the inclusion of its centre (`RingHom.azumayaLocus`).

See more: karuo-korinman-semi-weight p.35
Convention: for any ring; the source's case is a quantum cluster algebra at a root of unity, a complex domain finite over its centre `Z`, where each `Z ⧸ m` is the complex numbers; the matrices are over the field `Z ⧸ m`; PI-degree 0 asks for a zero fibre -/
def azumayaLocus (R : Type*) [Ring R] : Set (MaximalSpectrum (Subring.center R)) :=
  RingHom.azumayaLocus (Subring.center R).subtype

/-- The *fully Azumaya locus* of a ring `R` with centre `Z` along a ring homomorphism
`Fr : B₀ →+* Z` from a commutative ring `B₀`: the set of the maximal ideals `x` of `B₀` such that
every maximal ideal `m` of `Z` whose preimage under `Fr` is `x` lies in the Azumaya locus of `R`
(`Ring.azumayaLocus`).  The maximal ideals `m` of `Z` with `Fr ⁻¹ m = x` are the points of the
fibre over `x` of the map that `Fr` induces from the maximal spectrum of `Z` to that of `B₀`.

See more: karuo-korinman-semi-weight p.35
Convention: for any ring and any homomorphism `Fr` from a commutative ring to its centre; the source's `Fr` is the integral Frobenius embedding of the classical cluster algebra in the centre of a quantum cluster algebra; a maximal ideal with empty fibre lies in the locus, and integral embeddings have none -/
def fullyAzumayaLocus {R B₀ : Type*} [Ring R] [CommRing B₀] (Fr : B₀ →+* Subring.center R) :
    Set (MaximalSpectrum B₀) :=
  {x | ∀ m : MaximalSpectrum (Subring.center R),
    m.asIdeal.comap Fr = x.asIdeal → m ∈ azumayaLocus R}

end Ring

/-- The *fully Azumaya locus* of a ring `R` over a subring `Z₀` of its centre `Z`: the set of the
maximal ideals `x` of `Z₀` such that every maximal ideal `m` of `Z` with `m ∩ Z₀ = x` lies in the
Azumaya locus of `R`.  It is the fully Azumaya locus of `R` along the inclusion of `Z₀` in `Z`
(`Ring.fullyAzumayaLocus`): the maximal ideals `m` of `Z` with `m ∩ Z₀ = x` are the points of the
fibre over `x` of the map `m ↦ m ∩ Z₀` between the maximal spectra.

See more: karuo-korinman-semi-weight p.46
See more: korinman-stated-skein-survey p.45
Convention: for any ring and any subring `Z₀` of its centre; the source's case is the image of the Chebyshev–Frobenius morphism in the centre of a stated skein algebra, over which the centre is integral; a maximal ideal of `Z₀` with empty fibre lies in the locus, which integral extensions exclude -/
def Subring.fullyAzumayaLocus {R : Type*} [Ring R] (Z₀ : Subring (Subring.center R)) :
    Set (MaximalSpectrum Z₀) :=
  Ring.fullyAzumayaLocus Z₀.subtype
