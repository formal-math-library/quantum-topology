import Canon.Soergel.Hochschild

/-!
# The triply graded homology as a triply graded module

The triply graded homology of a complex of graded bimodules over a polynomial ring has three
gradings: the internal one, recorded by the shift `Q`, the Hochschild one, recorded by `A`, and the
homological one, recorded by `T`. This file packages the three degrees into one index.

## Main definitions

* `Soergel.triplyGradedHomology C`: the triply graded homology of the complex `C` as a family of
  modules indexed by the triples `(i, j, l)` of integers, the exponents of `Q`, `A` and `T`.
-/

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

set_option backward.inferInstanceAs.wrap false in
/-- The triply graded homology `HHH(C)` of a complex `C` of graded bimodules over the polynomial
ring `R = k[x_1, …, x_n]` with variables of degree two, as a triply graded module over the ring
of coefficients `k`: the family of `k`-modules indexed by the triples `(i, j, l)` of integers,
where `i` is the internal degree (the exponent of `Q`), `j` is the Hochschild degree (the exponent
of `A`) and `l` is the homological degree (the exponent of `T`). Its member at `(i, j, l)` is the
cohomology at the position `l` of the complex obtained from `C` by applying, to every term and
to the differential, the part of internal degree `i` of the Hochschild cohomology `HH^j`, the
`j`-th extension group of graded bimodules from `R` to the term.

See more: elias-hogancamp-torus-link-homology p.25
See more: elias-hogancamp-torus-link-homology p.26
See more: elias-hogancamp-torus-link-homology p.25
See more: elias-hogancamp-torus-link-homology p.26
Convention: the index is the triple (`Q`-degree, `A`-degree, `T`-degree) in this order; the coefficients form any commutative ring (the rationals and the integers in the source), `n = 0` is allowed, and the complex need not be bounded. -/
def triplyGradedHomology (C : BimoduleComplex k n) (d : ℤ × ℤ × ℤ) : Type :=
  ↥(LinearMap.ker (C.hochschildMap d.1 d.2.1 d.2.2 (d.2.2 + 1) rfl)) ⧸
    (LinearMap.range
      (C.hochschildMap d.1 d.2.1 (d.2.2 - 1) d.2.2 (sub_add_cancel d.2.2 1))).submoduleOf
      (LinearMap.ker (C.hochschildMap d.1 d.2.1 d.2.2 (d.2.2 + 1) rfl))
deriving AddCommGroup, Module k

end Soergel
