/-
The quasi-R-matrix on a tensor product of integrable highest weight modules.
-/
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.QuantumGroup.CanonicalSumV

/-!
# The quasi-R-matrix `Θ^(ℓ)` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

Lusztig's quasi-R-matrix of two tensor factors, for his variable `v = q`, is a formal sum
`Θ = ∑_ν Θ_ν` over the weights `ν` of his algebra `f`, with `Θ_ν = (-1)^(tr ν) q_ν ∑ b⁻ ⊗ (b*)⁺`:
here `b` runs over a basis of the weight space `f_ν`, `b*` is the dual basis for the form with
`(θ_i, θ_i) = (1 - q_i⁻²)⁻¹`, `x ↦ x⁻` sends `θ_i` to `F_i` and `x ↦ x⁺` sends `θ_i` to `E_i`.  It
begins with `1 - (q_i - q_i⁻¹) F_i ⊗ E_i`.  On a tensor product of integrable highest weight modules
all but finitely many terms kill a given vector, so the sum is an operator.

The operator `Θ` takes the coproduct with `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i` and
`Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` to its bar-conjugate `Δ̄`, that is, `Θ Δ(u) = Δ̄(u) Θ`.  The
`ℓ`-fold quasi-R-matrix is given by `Θ^(ℓ) = (Θ ⊗ 1) (Δ ⊗ 1) (Θ^(ℓ-1))`, and it takes the `ℓ`-fold
coproduct to its bar-conjugate.

## Main definitions

* `QuantumGroup.IntegrableModule.quasiR W lam hlam`: the `ℓ`-fold quasi-R-matrix on the tensor
  product of the modules `V(lam m)` of dominant weights `lam m` of a weight lattice `W`.
* `QuantumGroup.IntegrableModule.Carrier.quasiR C n`: the operator on the tensor product of the
  spaces with `⟨h_i, λ_m⟩ = n m i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The coefficient `(-1)^(tr ν) q_ν` of `∑ b⁻ ⊗ (b*)⁺` in the term of weight `ν` of the
quasi-R-matrix, where `tr ν = ∑ ν i` and `q_ν = q^(∑ ν i * d i)`. -/
noncomputable def quasiRCoeff (ν : I →₀ ℕ) : RatFunc ℚ :=
  (-1) ^ (ν.sum fun _ k => k) * (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun i k => k * C.d i)

/-- The `ℓ`-fold quasi-R-matrix `Θ^(ℓ)` on the tensor product of the spaces of the integrable
highest weight modules with `⟨h_i, λ_m⟩ = lam m i`: the product
`Θ_{12} Θ_{(12)3} ⋯ Θ_{(1 … ℓ-1)ℓ}`, where `Θ_{(1 … m), m+1} = ∑_ν (-1)^(tr ν) q_ν ∑ b⁻ ⊗ (b*)⁺`
is the quasi-R-matrix of the first `m` factors and the next one. -/
noncomputable def quasiR :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  (List.ofFn fun m : Fin l => RootForm.canonicalSumV C lam m (quasiRCoeff C)).prod

end IntegrableModule.Carrier

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The `ℓ`-fold quasi-R-matrix `Θ^(ℓ)` on the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of
integrable highest weight modules, for dominant weights `λ_m = lam m` of a weight lattice `W`:
the product `Θ_{12} Θ_{(12)3} ⋯ Θ_{(1 … ℓ-1)ℓ}`.  It satisfies the recursion
`Θ^(ℓ) = (Θ^(2) ⊗ 1) (Δ ⊗ 1) (Θ^(ℓ-1))`: see `QuantumGroup.IntegrableModule.quasiR_recursion`.

Here `Θ = ∑_ν (-1)^(tr ν) q_ν ∑ b⁻ ⊗ (b*)⁺` is Lusztig's quasi-R-matrix for his variable `v = q`,
the sum over the weights `ν` of his algebra `f` and a basis `b` of `f_ν` with dual basis `b*` for
the form with `(θ_i, θ_i) = (1 - q_i⁻²)⁻¹`.  In `Θ_{(1 … m), m+1}` the element `b⁻` acts on the
first `m` factors through the `F_i` and the coproduct `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`, and `(b*)⁺` on
the next factor through the `E_i`.  In rank one the first terms for two factors are
`1 - (q - q⁻¹) F ⊗ E`.

See more: webster-knot-invariants-higher-rep p.44
Convention: `q` is the variable of the forms of pp. 27 and 44, the inverse of that of p. 6, whose coproduct so reads `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`: the one that Lusztig's `Θ`, with his `v = q`, takes to its bar-conjugate, as p. 44 says. The recursion is unfolded into the product. -/
noncomputable def quasiR :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :=
  Carrier.quasiR C fun m => labels W (lam m)

end IntegrableModule

end QuantumGroup
