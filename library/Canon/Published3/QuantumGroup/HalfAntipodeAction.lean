/-
The action of the positive half of a quantum group on its weight representations through the
antipode.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepDual
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry

/-!
# The positive half acting through the antipode

An antipode of a Hopf algebra reverses products.  So a Hopf algebra acts on a left module `M` from
the right as well, with `a` acting as the antipode of `a`.

## Main definition

* `Published3.QuantumGroup.WeightRep.antipodeAction M`: this action of the positive half `U⁺` of a
  quantum group on a weight representation, with `θ_i ↦ -K_i⁻¹ E_i`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- The operators `-K_i⁻¹ E_i` satisfy the quantum Serre relations. -/
theorem serre_neg_K_mul_E (M : WeightRep D k q) (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (-(M.K (-(C.d i • h i)) * M.E i))
      (-(M.K (-(C.d j • h j)) * M.E j)) = 0 := by
  rw [K_mul_E, K_mul_E, ← neg_smul, ← neg_smul, qSerre_smul_smul, M.antipode_serre_E i j hij,
    smul_zero]

/-- The **action of the positive half through the antipode** on a weight representation `M` of a
quantum group: the antihomomorphism from the positive half `U⁺` to the algebra of endomorphisms of
`M` that sends the generator `θ_i`, which is `E_i` in the quantum group, to the operator of its
antipode `-K_i⁻¹ E_i`.

See more: standard notion (Clark, Hill and Wang, Quantum supergroups I. Foundations, arXiv:1301.1665, Lemma
2.4.1)
Convention: an antihomomorphism is written as a homomorphism to the opposite algebra; the antipode is that of the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, which for the coproduct of `WeightRep.tensorObj` is the inverse of the antipode. -/
def antipodeAction (M : WeightRep D k q) : PositiveHalf k q C →ₐ[k] (Module.End k M.V)ᵐᵒᵖ :=
  PositiveHalf.lift k q C (fun i => MulOpposite.op (-(M.K (-(C.d i • h i)) * M.E i)))
    fun i j hij => qSerre_op_eq_zero _ _ (M.serre_neg_K_mul_E i j hij)

end Published3.QuantumGroup.WeightRep

end
