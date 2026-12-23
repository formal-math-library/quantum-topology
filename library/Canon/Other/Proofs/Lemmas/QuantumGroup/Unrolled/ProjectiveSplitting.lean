import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.OpenHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Subobjects

/-!
# A projective module is a summand of a product with a module `V_α`

The evaluation `V ⊗ V* → 1` of `V = V_α` is onto, so the map `V ⊗ (V* ⊗ P) → P` it gives is an
epimorphism and splits when `P` is projective.

## Main results

* `Canon.UnrolledWeightModule.exists_splitting_of_projective`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- A projective module is a summand of `V_α ⊗ (V_α* ⊗ P)`. -/
theorem exists_splitting_of_projective (α : ℂ) (P : UnrolledWeightModule r) [Projective P] :
    ∃ (f : P ⟶ highestWeightModule r α ⊗ ((highestWeightModule r α)ᘁ ⊗ P))
      (g : highestWeightModule r α ⊗ ((highestWeightModule r α)ᘁ ⊗ P) ⟶ P), f ≫ g = 𝟙 P := by
  set V := highestWeightModule r α
  let g : V ⊗ (Vᘁ ⊗ P) ⟶ P :=
    (α_ V Vᘁ P).inv ≫ pivotalEvaluation V ▷ P ≫ (λ_ P).hom
  let φ : Module.Dual ℂ (Fin r → ℂ) := LinearMap.proj ⟨0, NeZero.pos r⟩
  let w : V.obj := V.obj.action (UnrolledQuantumGroup.K ^ (r - 1))
    (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ)
  have hw : linearMap (pivotalEvaluation V) (w ⊗ₜ[ℂ] φ) = (1 : ℂ) := by
    refine (pivotalEvaluation_tmul V w φ).trans ?_
    have key : ∀ x : V.obj,
        V.obj.action (Kinv ^ (r - 1)) (V.obj.action (K ^ (r - 1)) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, pow_mul_pow_eq_one _ Kinv_mul_K, map_one]
      rfl
    refine (congrArg φ (key _)).trans ?_
    exact (show φ (Pi.single ⟨0, NeZero.pos r⟩ 1) = 1 by simp [φ])
  have : Epi g := epi_of_surjective fun y => ⟨w ⊗ₜ[ℂ] (φ ⊗ₜ[ℂ] y), by
    show (linearMap (pivotalEvaluation V) (w ⊗ₜ[ℂ] φ) : ℂ) • y = y
    rw [hw]
    exact one_smul ℂ y⟩
  exact ⟨Projective.factorThru (𝟙 P) g, g, Projective.factorThru_comp _ _⟩

end Canon.UnrolledWeightModule

end
