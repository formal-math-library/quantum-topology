/-
The universal R-matrix of a quantum group and the braiding of `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.SourceExists

/-!
# The braiding of `O_int`

For `U = U_q(𝔤)` of finite type over a field of characteristic zero, `q = s ^ D` not a root of
unity, there is exactly one universal R-matrix in the completion `𝒰⁽²⁾`, and it gives the
commutativity isomorphisms of `O_int`.

## Main definitions

* `QuantumGroup.OIntRep.universalRMatrix C s`: the universal R-matrix.
* `QuantumGroup.OIntRep.braiding M N`: the commutativity isomorphism `M ⊗ N → N ⊗ M`.

## Main results

* `QuantumGroup.OIntRep.isUniversalRMatrix_universalRMatrix`,
  `QuantumGroup.OIntRep.IsUniversalRMatrix.eq_universalRMatrix`: it is the only universal
  R-matrix.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [CharZero k] (s : kˣ) [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- An element of the form `Θ κ⁻¹` exists. -/
theorem exists_hasStandardForm : ∃ R : completionTwo C (s ^ C.index), HasStandardForm R :=
  exists_quasiR_kappaInv C s

/-- **The universal R-matrix** `R^U = Θ κ⁻¹` of `U = U_q(𝔤)`, `q = s ^ D`, in `𝒰⁽²⁾`: on vectors
of weights `x`, `y` it is `q ^ (-(x, y))` times the quasi-R-matrix `Θ`.  It is the only element
of this form (`HasStandardForm.eq_universalRMatrix`), so nothing depends on its being chosen from a
proof of existence, and it is the universal R-matrix
(`isUniversalRMatrix_universalRMatrix`).

See more: balagovic-kolb-universal-k-matrix p.17
See more: balagovic-kolb-universal-k-matrix p.4
Convention: the source's `R κ⁻¹`, `R` the quasi-R-matrix in `U⁻ ⊗ U⁺`: the operator `R^U` of p.4, without the flip of `R κ⁻¹ flip`; the element chosen is shown unique. -/
noncomputable def universalRMatrix : completionTwo C (s ^ C.index) :=
  (exists_hasStandardForm C s).choose

/-- It has the form `Θ κ⁻¹`. -/
theorem hasStandardForm_universalRMatrix : HasStandardForm (universalRMatrix C s) :=
  (exists_hasStandardForm C s).choose_spec

variable {C s}

/-- It is the only element of the form `Θ κ⁻¹`. -/
theorem HasStandardForm.eq_universalRMatrix {R : completionTwo C (s ^ C.index)}
    (hR : HasStandardForm R) : R = universalRMatrix C s :=
  hR.eq (hasStandardForm_universalRMatrix C s)

variable (C s)

/-- The universal R-matrix is one. -/
theorem isUniversalRMatrix_universalRMatrix : IsUniversalRMatrix (universalRMatrix C s) :=
  (hasStandardForm_universalRMatrix C s).isUniversalRMatrix

variable {C s}

/-- Every universal R-matrix is the universal R-matrix. -/
theorem IsUniversalRMatrix.eq_universalRMatrix {R : completionTwo C (s ^ C.index)}
    (hR : IsUniversalRMatrix R) : R = universalRMatrix C s :=
  hR.2.2.2.eq_universalRMatrix

/-- The **braiding** `c_{M,N} = R κ⁻¹ flip : M ⊗ N → N ⊗ M` of `O_int`: the exchange of the
factors, then the universal R-matrix at `(N, M)`.  On `v ⊗ w` of weights `x` and `y` its value is
`q ^ (-(x, y)) Θ (w ⊗ v)`, `Θ` the quasi-R-matrix.

See more: balagovic-kolb-universal-k-matrix p.17
See more: balagovic-kolb-universal-k-matrix p.18 -/
noncomputable def braiding (M N : OIntRep C (s ^ C.index)) :
    M.V ⊗[k] N.V →ₗ[k] N.V ⊗[k] M.V :=
  (universalRMatrix C s).1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap

end QuantumGroup.OIntRep
