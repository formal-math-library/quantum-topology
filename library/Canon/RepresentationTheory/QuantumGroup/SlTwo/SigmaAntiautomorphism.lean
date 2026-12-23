/-
The linear antiautomorphism `σ` of the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.SigmaExistence

/-!
# The antiautomorphism `σ` of `U_q(sl₂)`

The quantum group `U_q(sl₂)` has an isomorphism with its opposite algebra that keeps `E` and `F`
and exchanges `K` with `K⁻¹`.

## Main definitions

* `QuantumGroup.Uqsl2.sigma q`: the antiautomorphism `σ`, as an algebra isomorphism from
  `Uqsl2 q` to its opposite algebra.

Its values, its being an involution and its uniqueness are proved in
`Canon.RepresentationTheory.QuantumGroup.SlTwo.SigmaAntiautomorphism.Sanity`.
-/

noncomputable section

universe u

namespace QuantumGroup.Uqsl2

open MulOpposite

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The algebra map `x ↦ σ x` from `U_q(sl₂)` to its opposite algebra, with values `E`, `F`,
`K⁻¹`, `K` on `E`, `F`, `K`, `K⁻¹`; these four values determine it. -/
def sigmaHom : Uqsl2 q →ₐ[k] (Uqsl2 q)ᵐᵒᵖ :=
  (Presentation.exists_flip q).choose

theorem sigmaHom_gen (g : Gen Unit) :
    sigmaHom q (UqAt.gen _ 1 q g) = op (UqAt.gen _ 1 q
      (match g with | .E i => .E i | .F i => .F i | .K i => .Kinv i | .Kinv i => .K i)) := by
  obtain ⟨hE, hF, hK, hKinv⟩ := (Presentation.exists_flip q).choose_spec
  cases g <;> assumption

theorem sigmaHom_sigmaHom (x : Uqsl2 q) : (sigmaHom q (sigmaHom q x).unop).unop = x :=
  Presentation.unop_unop_eq_self q (sigmaHom q) (fun g => by cases g <;> simp [sigmaHom_gen]) x

/-- The antiautomorphism `σ` of `U = U_q(sl₂)`: the isomorphism of `k`-algebras from `U` to the
opposite algebra with `σ E = E`, `σ F = F` and `σ K = K⁻¹`. So it is `k`-linear and reverses
products, `σ (x y) = σ y σ x`. It is its own inverse, and it is the only such map.

See more: lauda-categorification-quantum-sl2 p.9
Convention: defined over any commutative ring `k` and unit `q`, the passage's case being `k = ℚ(q)` with `q` the indeterminate; the value at `x` read in `U` itself is `(sigma q x).unop`. -/
def sigma : Uqsl2 q ≃ₐ[k] (Uqsl2 q)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (sigmaHom q)
    ⟨fun x y h => by rw [← sigmaHom_sigmaHom q x, h, sigmaHom_sigmaHom q y],
      fun y => ⟨(sigmaHom q y.unop).unop, unop_injective (sigmaHom_sigmaHom q y.unop)⟩⟩

end QuantumGroup.Uqsl2
