/-
The weight spaces of the integral form of an integrable highest weight module.
-/
import Canon.QuantumGroup.IntegrableForm
import Canon.QuantumGroup.WeightModule

/-!
# The weight spaces of the integral form of `V(λ)`

Let `V(λ)` be the integrable module of dominant highest weight `λ` of a quantum group, with the
highest weight vector `v_λ`.  Its integral form `_A V(λ) = _A U⁻ · v_λ` over `A = ℤ[q, q⁻¹]` is the
direct sum of its weight spaces, of the weights `λ - ∑ i, ν i • α_i` with `ν ∈ ℕ[I]`.

## Main definition

* `Published3.IntegrableModule.integralWeightSpace W λ _ ν`: the weight space for `ν`.
-/

namespace Published3.IntegrableModule

open QuantumGroup

/-- The `ν`-weight space, for `ν ∈ ℕ[I]`, of the integral form `_A V(λ) = _A U⁻ · v_λ` of the
integrable module `V(λ)` of dominant highest weight `λ`: the module over `A = ℤ[q, q⁻¹]` of the
vectors of `_A V(λ)` that have the weight `λ - ∑ i, ν i • α_i`.

See more: lauda-vazirani-crystals p.52
See more: lauda-vazirani-crystals p.2 -/
noncomputable def integralWeightSpace {I P : Type*} [AddCommGroup P] {C : CartanDatum I}
    (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam) (ν : I →₀ ℕ) :
    Submodule (laurentSubalgebra ℤ ℚ) (QuantumGroup.IntegrableModule W lam hlam) :=
  IntegrableModule.integralForm W lam hlam ⊓
    (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (QuantumGroup.IntegrableModule W lam hlam)
      (AddMonoidHom.eval (lam - ν.sum fun i n => n • W.root i))).restrictScalars
        (laurentSubalgebra ℤ ℚ)

end Published3.IntegrableModule
