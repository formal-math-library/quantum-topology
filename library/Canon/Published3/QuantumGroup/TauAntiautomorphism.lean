/-
The antilinear antiautomorphism `τ` of a quantum group.
-/
import Canon.QuantumGroup.UqAntiInvolution
import Canon.QuantumGroup.UqBar

/-!
# The antiautomorphism `τ` of a quantum group

Let `U` be the Drinfeld–Jimbo quantum group over `ℚ(q)` with generators `E_i`, `F_i` and `K_μ`.
The `q`-Shapovalov form of an integrable module satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for an
antiautomorphism `τ` of `U` that exchanges the `E_i` with the `F_i` up to factors in the torus.

* `Published3.QuantumGroup.tau R`: the antiautomorphism `τ`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **antilinear antiautomorphism `τ`** of the quantum group `U` over `ℚ(q)` with generators
`E_i`, `F_i` and `K_μ`: the map `τ : U → U` that reverses products, is antilinear for the
involution `q ↦ q⁻¹` of `ℚ(q)`, and has the values `τ(E_i) = q_i⁻¹ K̃_{-i} F_i`,
`τ(F_i) = q_i⁻¹ K̃_i E_i` and `τ(K_μ) = K_{-μ}`, where `q_i = q ^ (d i)` and
`K̃_{±i} = K (± root i)`. It is the linear antiinvolution `ρ` followed by the bar involution.

See more: webster-knot-invariants-higher-rep p.27 -/
noncomputable def tau {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) :
    Uq (RatFunc ℚ) Udot.indeterminate R →ₛₗ[ratFuncBar] Uq (RatFunc ℚ) Udot.indeterminate R where
  toFun x := Uq.barInvolution R (Uq.antiInvolution (RatFunc ℚ) Udot.indeterminate R x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' f x := by
    rw [map_smul]
    exact (Uq.existsUnique_bar R).choose_spec.1.2.1 f _

end Published3.QuantumGroup
