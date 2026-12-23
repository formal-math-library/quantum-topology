/-
The generators of the genus two spherical DAHA.
-/
import Canon.Lemmas.Links3.DAHA.KnotOperatorSymmetric

/-!
# The polynomial representation of the genus two knot operators

The knot operators of the six loops act on rational functions in three variables and preserve the
symmetric polynomials `H`.  Their restrictions to `H` generate the genus two spherical DAHA, a
subalgebra of the endomorphisms of `H`.

## Main definitions

* `Published3.GenusTwoDAHA.loopGenerator u w l`: the restriction to `H` of the knot operator of the
  loop `l`, as an element of the genus two spherical DAHA.
-/

noncomputable section

open GenusTwoDAHA

namespace Published3.GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The *generator* of the loop `l` in the genus two spherical DAHA: the endomorphism `h ↦ O_l h`
of the symmetric polynomials, where `O_l` is the knot operator of `l` for `q^{1/4} = u` and
`t^{1/4} = w`.  This is the image of `O_l` in the polynomial representation.

See more: arthamonov-shakirov-genus-two-generalization p.7
Convention: any field with two units in place of `q^{1/4}` and `t^{1/4}`, as for the knot operators, which preserve the symmetric polynomials for all values of the two parameters. -/
def loopGenerator (u w : Kˣ) (l : Loop) : sphericalDAHA u w :=
  ⟨(knotOperator u w l).restrict fun _ => knotOperator_mem_symmetricPolynomials u w l,
    Algebra.subset_adjoin ⟨l, fun _ => rfl⟩⟩

end Published3.GenusTwoDAHA
