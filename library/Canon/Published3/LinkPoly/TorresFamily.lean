/-
Torres's relations between the Conway potential functions of the sublinks of a link.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Torres families

The Torres conditions on the Conway potential function of a link are its symmetry, the parity of its
exponents and Torres's formula, which compares the potential function, with the variable of one
component set to one, with the potential function of the link that is left when this component is
removed. The potential functions of all the sublinks of a link are therefore a family of Laurent
polynomials with relations that involve nothing but the linking numbers.

The Laurent polynomials in variables `t i` are elements of `AddMonoidAlgebra ℤ (ι → ℤ)`: the vector
`v` of exponents stands for the monomial `∏ i, t i ^ v i`.

* `Published3.IsTorresFamily E N`: the Laurent polynomials `N J` satisfy the relations for the
  linking numbers `E`.
-/

namespace Published3

variable {ι : Type*}

/-- The Laurent polynomial `t ^ v - t ^ (-v)`, for a vector `v` of exponents. -/
noncomputable def oddBinomial (v : ι → ℤ) : AddMonoidAlgebra ℤ (ι → ℤ) :=
  .single v 1 - .single (-v) 1

/-- The Laurent polynomial `p` with the variable `t i` set to one. -/
noncomputable def setVariableOne [DecidableEq ι] (i : ι) (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    AddMonoidAlgebra ℤ (ι → ℤ) :=
  p.mapDomain fun v => Function.update v i 0

/-- A **Torres family** for the symmetric matrix `E` of linking numbers `E i j` of a link with
components `i : ι`: Laurent polynomials `N J`, one for each finite set `J` of components, that
satisfy the Torres conditions on the numerators of the Conway potential functions `∇` of the
sublinks. The numerator of a link with at least two components is `∇` itself, and that of a knot is
`(t - t⁻¹) ∇(t) = Δ(t²)`, with `Δ` its Alexander polynomial.

The numerator of a knot is a symmetric Laurent polynomial in `t²` with value one at one. The
potential function of `μ ≥ 2` components satisfies `∇(t⁻¹) = (-1) ^ μ ∇(t)`, and the exponents of
`t i` in it are even exactly if the linking number of the component `i` with the union of the other
ones is odd. When the variable of the component `i` is set to one in the numerator of the sublink on
`J ∪ {i}`, it becomes, by Torres's formula, the product of the potential function of the sublink on
`J` with `T - T⁻¹`, where `T` is the monomial `∏ j ∈ J, t j ^ E i j`.

See more: standard notion (Torres's formula for the Conway potential function, with the other Torres conditions)
See more: cimasoni-studying-multivariable-alexander p.8
Convention: the diagonal of `E` is not used, and nothing but the variables of `N ∅` is prescribed. -/
structure IsTorresFamily [DecidableEq ι] (E : Matrix ι ι ℤ)
    (N : Finset ι → AddMonoidAlgebra ℤ (ι → ℤ)) : Prop where
  /-- The linking number of two components does not depend on their order. -/
  isSymm : E.IsSymm
  /-- The numerator of the sublink on `J` has no variables but those of `J`. -/
  eq_zero_of_notMem : ∀ J, ∀ v ∈ (N J).coeff.support, ∀ i ∉ J, v i = 0
  /-- The numerator of a knot has the value one at one. -/
  sum_knot : ∀ i, ((N {i}).coeff.sum fun _ c => c) = 1
  /-- The numerator of a knot is a polynomial in `t²`. -/
  even_knot : ∀ i, ∀ v ∈ (N {i}).coeff.support, Even (v i)
  /-- The numerator of a knot is symmetric. -/
  neg_knot : ∀ i, (N {i}).mapDomain (fun v => -v) = N {i}
  /-- The exponents of the variable `t i` for at least two components. -/
  odd_link : ∀ J : Finset ι, 2 ≤ J.card → ∀ v ∈ (N J).coeff.support, ∀ i ∈ J,
    Odd (v i + ∑ j ∈ J.erase i, E i j)
  /-- The symmetry of the potential function of at least two components. -/
  neg_link : ∀ J : Finset ι, 2 ≤ J.card → (N J).mapDomain (fun v => -v) = (-1) ^ J.card * N J
  /-- Torres's formula for two components. -/
  torres_pair : ∀ i j, i ≠ j → setVariableOne i (N {i, j}) * oddBinomial (Pi.single j 1) =
    oddBinomial (Pi.single j (E i j)) * N {j}
  /-- Torres's formula for more components. -/
  torres : ∀ (J : Finset ι) (i : ι), i ∉ J → 2 ≤ J.card → setVariableOne i (N (insert i J)) =
    oddBinomial (fun j => if j ∈ J then E i j else 0) * N J

end Published3
