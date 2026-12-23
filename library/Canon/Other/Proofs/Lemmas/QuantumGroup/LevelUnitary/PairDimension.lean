import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularDimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure

/-!
# The singular vectors of a product of two Weyl modules

The tensor product of two tilting Weyl modules is tilting with the product of Weyl's characters,
so the dimension of its singular vectors of a weight is the same at all parameters where the two
Weyl modules are tilting.

## Main statements

* `Canon.LusztigSpecialisation.finrank_singularSpace_weylModule_tensor_eq`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k]

/-- The dimension of the singular vectors of a weight in the product of two Weyl modules is the
same at any two parameters where both are tilting. -/
theorem finrank_singularSpace_weylModule_tensor_eq (hD : D.IsFiniteType) {ζ ζ' : kˣ} {m n : I → ℕ}
    (hm : IsTilting D ζ (WeylModule D ζ m)) (hn : IsTilting D ζ (WeylModule D ζ n))
    (hm' : IsTilting D ζ' (WeylModule D ζ' m)) (hn' : IsTilting D ζ' (WeylModule D ζ' n))
    (μ : I → ℤ) :
    finrank k (singularSpace D ζ (weylModuleObject D ζ hD m ⊗ weylModuleObject D ζ hD n :
        FinDimModule k (LusztigSpecialisation D ζ)) μ) =
      finrank k (singularSpace D ζ' (weylModuleObject D ζ' hD m ⊗ weylModuleObject D ζ' hD n :
        FinDimModule k (LusztigSpecialisation D ζ')) μ) := by
  have key : ∀ {η : kˣ}, IsTilting D η (WeylModule D η m) → IsTilting D η (WeylModule D η n) →
      tiltingModules D η (weylModuleObject D η hD m ⊗ weylModuleObject D η hD n) ∧
        formalCharacter D η (weylModuleObject D η hD m ⊗ weylModuleObject D η hD n :
            FinDimModule k (LusztigSpecialisation D η)) =
          D.weylCharacter (fun i => (m i : ℤ)) * D.weylCharacter fun i => (n i : ℤ) :=
    fun {η} h₁ h₂ => by
      have := tiltingModules_isMonoidal (k := k) (ζ := η) hD
      have hm : tiltingModules D η (weylModuleObject D η hD m) :=
        ⟨isTypeOne_weylModule D η m, h₁⟩
      have hn : tiltingModules D η (weylModuleObject D η hD n) :=
        ⟨isTypeOne_weylModule D η n, h₂⟩
      exact ⟨ObjectProperty.prop_tensor hm hn, by
        rw [formalCharacter_tensor hm.1 hn.1, formalCharacter_weylModuleObject hD m,
          formalCharacter_weylModuleObject hD n]⟩
  obtain ⟨⟨h₁, -, h₂⟩, e⟩ := key hm hn
  obtain ⟨⟨h₁', -, h₂'⟩, e'⟩ := key hm' hn'
  exact finrank_singularSpace_eq_of_formalCharacter_eq hD h₁ h₂ h₁' h₂' (e.trans e'.symm) μ

end Canon.LusztigSpecialisation

end
