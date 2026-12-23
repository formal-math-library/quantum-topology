import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# The quantum dimension as a Laurent polynomial

The quantum dimension of a Weyl module is one Laurent polynomial in `v`, the sum over the weights
`μ` of the module of `v ^ (μ | 2ρ)`; so it is the value at a root of unity of an element of the
Habiro ring of the variable `v`.

## Main definitions

* `Canon.CartanDatum.dimensionLaurent`: the Laurent polynomial.

## Main statements

* `Canon.CartanDatum.IsFiniteType.eval_mapLaurent_dimensionLaurent`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type*}

/-- The Laurent polynomial `∑ v ^ (μ | 2ρ)` over the weights `μ` of the Weyl module of highest
weight `n`, with multiplicity; it is zero when that module has infinite dimension. -/
def dimensionLaurent (D : CartanDatum I) (n : I → ℕ) : ℤ[T;T⁻¹] :=
  ∑ᶠ b : weylLabels D n, T (D.weightPairing (lusztigForm.labelWeight n b.1) D.twoRho)

variable {D : CartanDatum I}

/-- It specialises to the quantum dimension. -/
theorem IsFiniteType.eval₂_dimensionLaurent (h : D.IsFiniteType) {k : Type*} [Field k] [CharZero k]
    (v : kˣ) (n : I → ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom k) v (D.dimensionLaurent n) =
      D.weylQuantumDimension v n := by
  have := finite_weylLabels h n
  cases nonempty_fintype (weylLabels D n)
  rw [dimensionLaurent, finsum_eq_sum_of_fintype, map_sum]
  simp only [LaurentPolynomial.eval₂_T]
  exact (trace_pivotalElement_weylModule v n).symm

/-- Its value in the Habiro ring at a root of unity is the quantum dimension. -/
theorem IsFiniteType.eval_mapLaurent_dimensionLaurent (h : D.IsFiniteType) {v : ℂˣ}
    (hv : IsOfFinOrder (v : ℂ)) (n : I → ℕ) :
    HabiroRing.eval (v : ℂ) hv (HabiroRing.mapLaurent (D.dimensionLaurent n)) =
      D.weylQuantumDimension v n := by
  rw [HabiroRing.eval_mapLaurent, h.eval₂_dimensionLaurent]

end Canon.CartanDatum

end
