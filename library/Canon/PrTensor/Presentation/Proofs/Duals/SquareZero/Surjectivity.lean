import Canon.PrTensor.Presentation.Proofs.Duals.Generated
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Cocontinuous
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Functors

/-!
# Surjectivity read off a square-zero extension

Let a fully faithful cocontinuous monoidal endofunctor of a square-zero extension keep degree one.
Suppose that, for every object `s`, a monoidal autoequivalence brings the image of `s` in degree
one back to `s`. Then the endofunctor is essentially surjective on degree zero.

* `BraidedDualizability.BrTensModel.Duals.SquareZero.essSurj_degZero`
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel.Duals.SquareZero

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

variable [BraidedCategory C] [HasColimitsOfSize.{v, v} C] [IsLocallyPresentable.{v} C]

/-- A fully faithful cocontinuous monoidal endofunctor of a square-zero extension which keeps
degree one, and which autoequivalences bring back on each object of degree one, is essentially
surjective on degree zero. -/
theorem essSurj_degZero (φ : SquareZero C ⥤ SquareZero C) [φ.Monoidal] [φ.Full] [φ.Faithful]
    [PreservesColimitsOfSize.{v, v} φ]
    (h₁ : ∀ m, IsZero (φ.obj ((inOne C).obj m)).zero')
    (hχ : ∀ s, ∃ (χ : SquareZero C ⥤ SquareZero C) (_ : χ.Monoidal) (_ : χ.IsEquivalence),
      Nonempty (χ.obj (φ.obj ((inOne C).obj s)) ≅ (inOne C).obj s)) :
    (inZero C ⋙ φ ⋙ degZero C).EssSurj := by
  obtain ⟨s, ⟨r⟩, hs⟩ := exists_retracts.{v, u, u} (𝟙_ C)
  obtain ⟨χ, _, _, ⟨e⟩⟩ := hχ s
  have hall := hs (inOne C ⋙ φ ⋙ χ) (inOne C) ⟨s, ⟨e⟩⟩
  let ℓ := (φ.obj ((inOne C).obj (𝟙_ C))).one'
  let i := isoInOne (h₁ (𝟙_ C))
  have hg : ∀ a, Nonempty ((φ.obj ((inOne C).obj a)).one' ≅
      (φ.obj ((inZero C).obj a)).zero' ⊗ ℓ) := fun a => by
    exact ⟨(degOne C).mapIso (φ.mapIso (inOneIso a) ≪≫ (Functor.Monoidal.μIso φ _ _).symm ≪≫
      whiskerLeftIso (φ.obj ((inZero C).obj a)) i) ≪≫
        (isoBiprodZero (isZero_tensor_zero _)).symm⟩
  have hχ₁ : IsZero (χ.obj ((inOne C).obj (𝟙_ C))).zero' := by
    obtain ⟨a, ⟨j⟩⟩ := hall (𝟙_ C)
    let j' : χ.obj (φ.obj ((inOne C).obj a)) ≅ (inOne C).obj (𝟙_ C) := j
    have hz : IsZero ((inOne C).obj (𝟙_ C) ⊗ φ.obj ((inOne C).obj a)) :=
      (isZero_inOne_tensor_inOne _ _).of_iso (whiskerLeftIso _ (isoInOne (h₁ a)))
    exact ((degOne C).map_isZero ((χ.map_isZero hz).of_iso
      ((tensorInOneIso (χ.obj ((inOne C).obj (𝟙_ C)))).symm ≪≫
        whiskerLeftIso (χ.obj ((inOne C).obj (𝟙_ C))) j'.symm ≪≫
          Functor.Monoidal.μIso χ _ _)))
  have hχN : ∀ z, IsZero (χ.obj ((inOne C).obj z)).zero' := fun z => by
    exact ((tensorLeft (χ.obj ((inZero C).obj z)).zero').map_isZero hχ₁).of_iso
      ((degZero C).mapIso (χ.mapIso (inOneIso z) ≪≫ (Functor.Monoidal.μIso χ _ _).symm))
  have hmul : ∀ z, ∃ a, Nonempty ((φ.obj ((inZero C).obj a)).zero' ⊗ ℓ ≅ z) := fun z => by
    obtain ⟨a, ⟨j⟩⟩ := hall (χ.obj ((inOne C).obj z)).one'
    obtain ⟨q⟩ := hg a
    exact ⟨a, ⟨q.symm ≪≫ (degOne C).mapIso (χ.preimageIso (j ≪≫ (isoInOne (hχN z)).symm))⟩⟩
  obtain ⟨a₁, ⟨u₁⟩⟩ := hmul (𝟙_ C)
  refine ⟨fun z => ?_⟩
  obtain ⟨a, ⟨w⟩⟩ := hmul (z ⊗ ℓ)
  let c : ℓ ⊗ (φ.obj ((inZero C).obj a₁)).zero' ≅ 𝟙_ C := β_ _ _ ≪≫ u₁
  exact ⟨a, ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ c.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso w _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ c ≪≫ ρ_ _⟩⟩

end BraidedDualizability.BrTensModel.Duals.SquareZero

end
