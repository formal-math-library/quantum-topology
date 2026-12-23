import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.FRS.Bridge
import Canon.TensorCat.FRS.Statements

/-!
# Morita invariance of the torus partition function: proof

Proof of `TensorCat.inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent`.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]

/-- Morita equivalent special symmetric Frobenius algebras in a modular category have the same
matrix of induction multiplicities.

Route: with `M ⊗_B N ≅ A` and `N ⊗_A M ≅ B`, tensoring with `M` is bijective on bimodule maps
(`Bimod.bijective_map_tensorLeftFunctor`, `Bimod.bijective_map_tensorRightFunctor`), and it takes
both `U ⊗ A ⊗ V` and `U ⊗ B ⊗ V` to `U ⊗ M ⊗ V` (`Bimod.nonempty_shift_regular_tensorBimod_iso`,
`Bimod.nonempty_tensorBimod_shift_regular_iso`): so the two spaces of bimodule maps are both that of
the maps `U ⊗ M ⊗ V ⟶ M` (`Bimod.nonempty_linearEquiv_shift_regular_hom`). The coequalizer
presentations of the hypothesis give these isomorphisms by
`CategoryTheory.BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver`. Departure: neither the
Frobenius structures nor modularity are used, only that a fusion category has coequalizers which the
tensor product preserves. -/
theorem inductionMultiplicity_eq_of_isBimoduleMoritaEquivalent_proved (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : IsModularTensorCategory ℂ θ) (A B : C) [FrobeniusObj A] [FrobeniusObj B]
    (_hA : IsSpecialSymmetricFrobenius ℂ θ A) (_hB : IsSpecialSymmetricFrobenius ℂ θ B)
    (h : IsBimoduleMoritaEquivalent A B) (s t : Bool) (i j : SimpleClass C) :
    inductionMultiplicity ℂ s t A i.out j.out = inductionMultiplicity ℂ s t B i.out j.out := by
  obtain ⟨⟨hF, -⟩, -⟩ := hθ
  have := IsMultitensor.hasCoequalizers ℂ C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  obtain ⟨M, N, P, Q, ⟨π, hπ⟩, π', hπ'⟩ := h
  rw [inductionMultiplicity_eq_finrank_shift, inductionMultiplicity_eq_finrank_shift]
  exact Bimod.finrank_shift_regular_hom_eq ℂ P.toBimodObj Q.toBimodObj
    (BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver hπ)
    (BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver hπ')
    (Center.crossingObj s i.out) (Center.crossingObj t j.out)

end TensorCat
