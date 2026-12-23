/-
Weight spaces of representations of Lusztig's quantum group with the divided powers of the torus.
-/
import Canon.QuantumGroup.LusztigUq
import Canon.QuantumGroup.ReductiveDatum
import Canon.QuantumGroup.RestrictedWeight
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight spaces for Lusztig's quantum group

On a vector of weight `x` an element `K_μ` of Lusztig's quantum group acts as `q ^ μ(x)`, and the
binomial element `[K_μ; 0 choose n]` as the Gaussian binomial coefficient `[μ(x) choose n]` at `q`.
At a root of unity the `K_μ` alone do not separate the weights; with the binomial elements they do.

* `QuantumGroup.LusztigUq.weightSpace G q ρ x`: the weight space of the weight `x`.
-/

noncomputable section

namespace QuantumGroup.LusztigUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (q : ℂˣ) {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The weight space of a weight `x` for a representation `ρ` of Lusztig's quantum group of `G`: the
vectors on which every `K_μ` acts as `q ^ μ(x)` and every `[K_μ; 0 choose n]` as the Gaussian
binomial coefficient `[μ(x) choose n]` at `q`. -/
def weightSpace (ρ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V) (x : Λ) : Submodule ℂ V :=
  ⨅ μ : Λ →+ ℤ, Module.End.eigenspace (ρ (K G.latticeDatum q μ)) ((q ^ μ x : ℂˣ) : ℂ) ⊓
    ⨅ n, Module.End.eigenspace (ρ (binom G.latticeDatum q μ n)) (qBinomialInt q (μ x) n)

variable {G q}

theorem mem_weightSpace {ρ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V} {x : Λ} {v : V} :
    v ∈ weightSpace G q ρ x ↔ ∀ μ : Λ →+ ℤ,
      ρ (K G.latticeDatum q μ) v = ((q ^ μ x : ℂˣ) : ℂ) • v ∧
        ∀ n, ρ (binom G.latticeDatum q μ n) v = qBinomialInt q (μ x) n • v := by
  simp only [weightSpace, Submodule.mem_iInf, Submodule.mem_inf, Module.End.mem_eigenspace_iff]

end QuantumGroup.LusztigUq

end
