/-
The Shapovalov form on a tensor product of integrable highest weight modules and on its integral
form.
-/
import Canon.QuantumGroup.IntegrableTensor
import Canon.QuantumGroup.QuasiRMatrix
import Canon.QuantumGroup.TensorShapovalov

/-!
# The Shapovalov form on `V_λ^ℤ`

Let `W` be a weight lattice of a Cartan datum and `λ = (λ₁, …, λ_ℓ)` a list of dominant weights.
The tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over `ℚ(q)` of the integrable highest weight modules of
the quantum group contains the tensor product `V_λ^ℤ = V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of their
integral forms, a module over `ℤ[q, q⁻¹]`.  The Shapovalov form of the tensor product is
`⟨v, w⟩ = ⟨Θ^(ℓ) v, w⟩_Ш`: the factor-wise q-Shapovalov form `⟨-, -⟩_Ш` twisted by the `ℓ`-fold
quasi-R-matrix `Θ^(ℓ)`.  Like the q-Shapovalov forms of the factors it is antilinear in its first
variable, for the involution `q ↦ q⁻¹`, and linear in its second.  The Shapovalov form on `V_λ^ℤ`
is its restriction.

The form is invariant, `⟨u v, w⟩ = ⟨v, τ(u) w⟩`, for the quantum group acting on the tensor product
through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, which `Θ^(ℓ)` takes to its
bar-conjugate.  The operators `piTensorF` and `piTensorE` act through the bar-conjugate coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`; the inverse of `Θ^(ℓ)` carries this action to the
first one, and the form that is invariant for it is `⟨(Θ^(ℓ))⁻¹ v, (Θ^(ℓ))⁻¹ w⟩`.

## Main definitions

* `QuantumGroup.IntegrableModule.twistedShapovalov W lam hlam`: the Shapovalov form of
  `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`.
* `QuantumGroup.IntegrableModule.latticeTwistedShapovalov W lam hlam`: the Shapovalov form on
  `V_λ^ℤ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The Shapovalov form `⟨v, w⟩ = ⟨Θ^(ℓ) v, w⟩_Ш` of the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over
`ℚ(q)` of integrable highest weight modules of a quantum group, for dominant weights
`λ_m = lam m` of a weight lattice `W`: the factor-wise q-Shapovalov form `⟨-, -⟩_Ш`, twisted by the
`ℓ`-fold quasi-R-matrix `Θ^(ℓ)` in its first variable.  It is antilinear in `v`, for the involution
`q ↦ q⁻¹` of `ℚ(q)`, and linear in `w`, and it is invariant for the quantum group acting through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`.  Its restriction to the integral form
`V_λ^ℤ` is `latticeTwistedShapovalov`.

See more: webster-knot-invariants-higher-rep p.44
See more: webster-knot-invariants-higher-rep p.44
Convention: taken on the tensor product over `ℚ(q)`, which the integral forms span; the source's coproduct is read as `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`, with `Θ Δ(u) = Δbar(u) Θ` as in the proof on p.44; page 6 prints its bar-conjugate; for `ℓ = 0` it is `⟨a, b⟩ = ā b`. -/
noncomputable def twistedShapovalov :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (piTensorShapovalov W lam hlam).comp (quasiR W lam hlam)

/-- The Shapovalov form `⟨v, w⟩ = ⟨Θ^(ℓ) v, w⟩_Ш` on the integral form
`V_λ^ℤ = V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of a tensor product of integrable highest weight modules of a
quantum group, for a list `λ = (λ₁, …, λ_ℓ)` of dominant weights `λ_m = lam m` of a weight lattice
`W`: the factor-wise q-Shapovalov form `⟨-, -⟩_Ш` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, a tensor product over
`ℚ(q)` that contains `V_λ^ℤ`, at `Θ^(ℓ) v` and `w`, for the `ℓ`-fold quasi-R-matrix `Θ^(ℓ)`.  It is
antilinear in `v` and linear in `w` over `ℤ[q, q⁻¹]`, for the involution `q ↦ q⁻¹`, with values in
`ℤ[q, q⁻¹]`.  The empty list is allowed: then `V_λ^ℤ = ℤ[q, q⁻¹]` and `⟨a, b⟩ = ā b`.

The form is invariant, `⟨u v, w⟩ = ⟨v, τ(u) w⟩`, for the quantum group acting through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, which `Θ^(ℓ)` takes to its bar-conjugate, the
coproduct of the operators `piTensorF` and `piTensorE`.

See more: webster-knot-invariants-higher-rep p.44
See more: webster-knot-invariants-higher-rep p.44
Convention: the source's coproduct is read as `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`, with `Θ Δ(u) = Δbar(u) Θ` as in the proof on p.44; page 6 prints its bar-conjugate; the values, Laurent polynomials in `q`, are given as elements of `ℚ(q)`; `ℓ = 0` is allowed, with `⟨a, b⟩ = ā b`. -/
noncomputable def latticeTwistedShapovalov :
    piTensorIntegralForm W lam hlam → piTensorIntegralForm W lam hlam → RatFunc ℚ :=
  fun v w => piTensorShapovalov W lam hlam (quasiR W lam hlam v) w

end IntegrableModule

end QuantumGroup
