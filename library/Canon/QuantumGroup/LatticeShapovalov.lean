/-
The q-Shapovalov form on Lusztig's integral form of an integrable highest weight module.
-/
import Canon.QuantumGroup.IntegrableLattice
import Canon.QuantumGroup.Shapovalov

/-!
# The q-Shapovalov form on `V_λ^ℤ`

Let `W` be a weight lattice of a Cartan datum, `λ` a dominant weight, `V(λ)` the integrable
highest weight module of the quantum group over `ℚ(q)` with highest weight vector `v_λ`, and
`V_λ^ℤ = U_q^ℤ(𝔤) v_λ` its integral form over `ℤ[q, q⁻¹]`, the lattice
`QuantumGroup.IntegrableModule.lusztigLattice W λ _`.  The q-Shapovalov form of `V(λ)` is the
form `⟨ , ⟩` with values in `ℚ(q)`, antilinear in the first variable for the involution
`q ↦ q⁻¹` and linear in the second, with `⟨v_λ, v_λ⟩ = 1` and `⟨u x, y⟩ = ⟨x, τ(u) y⟩`; the
q-Shapovalov form on `V_λ^ℤ` is its restriction to the lattice.

## Main definitions

* `QuantumGroup.IntegrableModule.latticeShapovalov W lam hlam`: the q-Shapovalov form on
  `V_λ^ℤ`.
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The q-Shapovalov form `⟨ , ⟩` on Lusztig's integral form `V_λ^ℤ = U_q^ℤ(𝔤) v_λ` of the
integrable highest weight module `V(λ)` of the quantum group over `ℚ(q)`, for a weight lattice
`W` and a dominant weight `λ = lam`: the restriction to `V_λ^ℤ × V_λ^ℤ` of the q-Shapovalov form
of `V(λ)`, the form with values in `ℚ(q)`, antilinear in the first variable for the involution
`q ↦ q⁻¹` and linear in the second, with `⟨v_λ, v_λ⟩ = 1` and `⟨u x, y⟩ = ⟨x, τ(u) y⟩`, where
`τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, `τ(F_i) = q_i⁻¹ K_i E_i` and `τ(q ^ h) = q ^ (-h)`.

See more: webster-knot-invariants-higher-rep p.27
Convention: the lattice is `QuantumGroup.IntegrableModule.lusztigLattice W lam hlam`, generated from `v_λ` by the divided powers alone; adjoining the `K_μ` to them gives the same lattice. The values are taken in `ℚ(q)`, as for the form of `V(λ)` that is restricted. -/
noncomputable def latticeShapovalov :
    lusztigLattice W lam hlam → lusztigLattice W lam hlam → RatFunc ℚ :=
  fun x y => shapovalov W lam hlam x.1 y.1

end IntegrableModule

end QuantumGroup
