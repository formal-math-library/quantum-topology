/-
The quadratic Casimir number of a weight of a semisimple Lie algebra.
-/
import Canon.RootSystem.Highest
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The quadratic Casimir number of a weight

Let `𝔤` be the semisimple Lie algebra of a Cartan datum `C` of finite type, with the invariant form
for which `(α_i, α_j) = d_i a_ij`.  The quadratic Casimir element of this form acts on the
irreducible module with the highest weight `μ` as the scalar `(μ, μ + 2ρ)`.

## Main definition

* `Published2.CasimirNumber.casimirNumber C μ`: the scalar `(μ, μ + 2ρ)`.
-/

namespace Published2.CasimirNumber

open QuantumGroup Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k]

/-- The form `(x, y)` on the weights, the linear forms on the Cartan subalgebra: `x` and `y` are
given by their values at the simple coroots, their coordinates in the fundamental weights, on which
the form with `(α_i, α_j) = d_i a_ij` has the Gram matrix `diag d * a⁻¹`. -/
noncomputable def form (C : CartanDatum I) (x y : I → k) : k :=
  x ⬝ᵥ (diagonal (fun i => (C.d i : k)) * (C.cartan.map (Int.cast : ℤ → k))⁻¹) *ᵥ y

/-- The **quadratic Casimir number** `c_μ = (μ, μ + 2ρ)` of a weight `μ` of a semisimple Lie
algebra: the constant by which the quadratic Casimir element acts on the irreducible module with
the highest weight `μ`.  Here `ρ` is half the sum of the positive roots, which is the sum of the
fundamental weights, and both the form on the weights and the Casimir element belong to the
invariant form with `(α_i, α_j) = d_i a_ij`.

See more: cdm-vassiliev-book p.323
Convention: the Lie algebra is given by its Cartan datum, of finite type, and the constant by its value `(μ, μ + 2ρ)`; `μ` is any linear form on the Cartan subalgebra, given by values at the simple coroots; if the Cartan matrix is singular in `k`, never for finite type in characteristic `0`, the value is `0`. -/
noncomputable def casimirNumber (C : CartanDatum I) (μ : I → k) : k :=
  form C μ (μ + 2 • fun i => (C.rho i : k))

end Published2.CasimirNumber
