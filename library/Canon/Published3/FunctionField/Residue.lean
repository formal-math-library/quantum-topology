/-
Residues of differentials at the places of a function field.
-/
import Canon.Published3.FunctionField.Adeles
import Canon.Published3.FunctionField.TateResidue

/-!
# Residues at the places of a function field

Let `K` be a function field of one variable over a field `k`.  The local ring of a place is almost
stable under the multiplications by the elements of `K`, and Tate's residue for this subspace is the
residue of a differential at the place.  For a rational place with the coordinate `t` it is the
coefficient of `t⁻¹ dt`.

## Main definitions

* `Published3.FunctionField.residue x`: the residue at the place `x`.
* `Published3.FunctionField.regularForms x`: the differentials that are regular at `x`.
-/

namespace Published3.FunctionField

open AlgebraicSet KaehlerDifferential

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open scoped Classical in
/-- The **residue** of the differentials of a function field `K` over `k` at the place `x`: Tate's
residue for the local ring of `x`, as a subspace of `K`.

See more: standard notion (J. Tate, Residues of differentials on curves, Section 3)
Convention: the local ring in `K` is taken in place of its completion, which gives the same residue; the residue is 0 if the local ring is not almost stable in `K`, which does not happen in a function field of one variable. -/
noncomputable def residue (x : Place k K) : Ω[K⁄k] →ₗ[k] k :=
  if h : IsAlmostStable K (localRing x) then tateResidue h else 0

/-- The space of the differentials that are **regular at the place** `x`: the sums of differentials
`a db` with `a` and `b` in the local ring of `x`.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: standard notion (Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169, Section 2.2) -/
noncomputable def regularForms (x : Place k K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {ω | ∃ a ∈ localRing x, ∃ b ∈ localRing x, ω = a • D k K b}

end Published3.FunctionField
