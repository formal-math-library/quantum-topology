/-
The Chern classes of a complex vector bundle with given Chern roots.
-/
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Chern classes from Chern roots

For the characteristic classes a complex vector bundle is a sum of line bundles, whose first Chern
classes are its Chern roots.  Its total Chern class, the inverse of it and the Chern classes of a
difference of two bundles are then given by the roots.

## Main definitions

* `Published3.chernSeries s`: the total Chern class of a bundle with the Chern roots `s`.
* `Published3.segreSeries s`: its inverse, the total Segre class.
* `Published3.chernClassOfDifference s t m`: the `m`-th Chern class of the difference `E - F` of
  bundles with the Chern roots `s` and `t`.
-/

open PowerSeries

namespace Published3

variable {R : Type*} [CommRing R]

/-- The total Chern class `c_t = 1 + c₁ t + c₂ t² + ⋯ = ∏ (1 + x t)` of a complex vector bundle
whose Chern roots `x`, with multiplicities, are the elements of `s`: the first Chern classes of the
line bundles of which it is formally the sum.  The variable `t` records the degrees.

Original citation: Fulton, Intersection Theory.
See more: standard notion (Stacks Project, Tag 02UK; Wikipedia, Chern class; Bauer, Characteristic classes in
topology, geometry, and algebra)
Convention: the bundle enters only through its Chern roots, elements of any commutative ring, which stands for the cohomology ring in even degrees. -/
noncomputable def chernSeries (s : Multiset R) : R⟦X⟧ := (s.map fun x => 1 + C x * X).prod

/-- The total Segre class of a complex vector bundle with the Chern roots `s`: the multiplicative
inverse of its total Chern class.

Original citation: Fulton, Intersection Theory.
See more: standard notion (Darondeau and Pragacz, Flag bundles, Segre polynomials and push-forwards,
arXiv:1802.09039, §1)
Convention: the bundle enters only through its Chern roots; the signs are those of the inverse, so a line bundle with first Chern class `x` has `1 - x t + x² t² - ⋯`. -/
noncomputable def segreSeries (s : Multiset R) : R⟦X⟧ := invOfUnit (chernSeries s) 1

/-- The `m`-th Chern class `c_m(E - F)` of the difference of two complex vector bundles with the
Chern roots `s` and `t`: the coefficient of degree `m` in the quotient of their total Chern classes.
It is the `m`-th Chern class of `E / F` when `F` is a subbundle of `E`, so it is zero in the degrees
above the rank of `E / F`.  These are the relations of the cohomology ring of a Grassmannian.

See more: lauda-categorification-quantum-sl2 p.46
Convention: on the page `E` is trivial and `F` the universal subbundle, with `y_m = c_m(E - F)` by (6.1). -/
noncomputable def chernClassOfDifference (s t : Multiset R) (m : ℕ) : R :=
  coeff m (chernSeries s * segreSeries t)

end Published3
