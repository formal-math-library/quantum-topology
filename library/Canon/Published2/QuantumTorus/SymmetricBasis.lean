import Canon.Skein.QuantumTorus
import Mathlib.Data.Int.GCD

/-!
# Bases of the symmetric part of the quantum torus

The quantum torus with generators `l`, `m` and the relation `l m = t ^ 2 m l` has the basis
`e (p, q) = t ^ (-(p q)) l ^ p m ^ q`, and its symmetric part is the subalgebra fixed by the
involution `e (p, q) ↦ e (-p, -q)`. The theorem of Frohman and Gelca identifies this subalgebra with
the Kauffman bracket skein algebra of the torus. Two bases of it are in use: the symmetrised
monomials, and the elements that stand for the links made of parallel copies of one simple closed
curve.

## Main definitions

* `Published2.QuantumTorus.symmetricBasis`: the basis of the unit and the symmetrised monomials.
* `Published2.QuantumTorus.curvePower`: the element of the link labelled by a pair of integers.
* `Published2.QuantumTorus.powerBasis`: the basis of these elements.

That the two sets are bases is proved in `Canon.Lemmas.Links2.QuantumTorus.SymmetricBasis`.
-/

namespace Published2.QuantumTorus

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R]

/-- The *basis of symmetrised monomials* of the symmetric part of the quantum torus, as a set of
elements: the unit, and the elements `e (p, q) + e (-p, -q)` for the pairs of integers
`(p, q) ≠ (0, 0)`. The pairs `(p, q)` and `(-p, -q)` give the same element.

See more: frohman-gelca-torus p.7
Convention: the unit `1` stands in the place of `e (0, 0) + e (0, 0) = 2`, so that the set is a basis over every commutative ring and not only where `2` is invertible. -/
noncomputable def symmetricBasis (t : Rˣ) : Set (symmetricSubalgebra t detForm) :=
  {x | x = 1 ∨ ∃ v : ℤ × ℤ, v ≠ 0 ∧ x = threaded t detForm v}

/-- The element of the symmetric part of the quantum torus that stands for the link of the torus
labelled by the pair of integers `v = (p, q)`, made of `g` parallel copies of the simple closed
curve of slope `(p / g, q / g)`, where `g` is the greatest common divisor of `p` and `q`. It is the
power `g` of the symmetrised monomial `e (p / g, q / g) + e (-p / g, -q / g)`, and `1` for
`v = (0, 0)`.

See more: frohman-gelca-lofaro-a-polynomial p.8 ; berest-samuelson-double-affine-hecke p.14
Convention: the greatest common divisor of `0` and `0` is `0`, so that `(0, 0)` labels the empty link; the skein algebra of the torus is read in the quantum torus by the isomorphism of Frohman and Gelca, which sends the curve of slope `(p, q)` to `e (p, q) + e (-p, -q)`. -/
noncomputable def curvePower (t : Rˣ) (v : ℤ × ℤ) : symmetricSubalgebra t detForm :=
  threaded t detForm (v.1 / Int.gcd v.1 v.2, v.2 / Int.gcd v.1 v.2) ^ Int.gcd v.1 v.2

/-- The *basis of parallel copies* of the symmetric part of the quantum torus, as a set of elements:
the elements of the links of the torus made of parallel copies of one simple closed curve, the empty
link among them.

See more: frohman-gelca-lofaro-a-polynomial p.8 ; berest-samuelson-double-affine-hecke p.14
Convention: the skein algebra of the torus is read in the quantum torus by the isomorphism of Frohman and Gelca. -/
noncomputable def powerBasis (t : Rˣ) : Set (symmetricSubalgebra t detForm) :=
  Set.range (curvePower t)

end Published2.QuantumTorus
