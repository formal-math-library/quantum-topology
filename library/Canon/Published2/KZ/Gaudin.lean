/-
The elements of the Gaudin model in an algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Gaudin elements

Sites `a`, `b`, … stand at points `z_a`, `z_b`, … of a line, and each pair of sites has an element
`T_ab` of an algebra. The Gaudin element of a site is the sum of its elements `T_ab`, divided by the
differences of the points. If the `T_ab` satisfy the infinitesimal braid relations, the Gaudin
elements commute; they are the coefficients of the Knizhnik–Zamolodchikov equations.

## Main definitions

* `Published2.KZ.gaudin T z S a`: the sum of `(z_a - z_b)⁻¹ T_ab` over the sites `b` in `S`.
-/

namespace Published2.KZ

/-- The **Gaudin element** at the site `a`, for elements `T_ab` of an algebra and points `z_a` of
the field of coefficients: the sum of `(z_a - z_b)⁻¹ T_ab` over the sites `b` in the finite set
`S`. With all sites other than `a` in `S` it is the coefficient of `dz_a` in the form
`∑ T_ab d log (z_a - z_b)` of the Knizhnik–Zamolodchikov equation. When the `T_ab` are the operators
`T_a · T_b` on a tensor product of representations it is the Hamiltonian `H_a` of the Gaudin model.

See more: cdm-vassiliev-book p.278
See more: cdm-vassiliev-book p.279
See more: gaiotto-witten-knot-invariants-four p.26
Convention: the last source has operators `T_a · T_b` on a tensor product of representations and the sites at distinct points. A site `b` at the point `z_a`, such as `a` itself, contributes zero. -/
def gaudin {ι k A : Type*} [Field k] [Ring A] [Algebra k A] (T : ι → ι → A) (z : ι → k)
    (S : Finset ι) (a : ι) : A :=
  ∑ b ∈ S, (z a - z b)⁻¹ • T a b

end Published2.KZ
