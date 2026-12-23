/-
The field theory of dimensions one, two and three of a Drinfeld centre exists.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.CentreStateSums

/-!
# The theory of the centre exists

The centre is made by a model of the generators in linear categories.  The state sums are values of
this model, and they depend only on the bordisms.  So the model is that of a homomorphism.

## Main results

* `BordismPresentation.Comparison.exists_isBalancedCategoryOfImage_center`: the theory of the
  centre.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB
open BordismPresentation.Classification ShortProofs

universe v u

noncomputable section

namespace BordismPresentation.Comparison

/-- **The theory of the centre.**  Some homomorphism has the centre as its category on every
circle. -/
theorem exists_isBalancedCategoryOfImage_center {k : Type} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
    (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
    {D : k} (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    ∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
      ∀ P : BalancedPseudomonoid (BordismBicat 1),
        (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
          V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality) := by
  obtain ⟨P, hP⟩ := exists_isCirclePseudomonoid
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨ψ, hψ⟩ := exists_model_of_modularCat V (centerModularCat C hD hD₀)
    (isAnomalyFree_center C hD hD₀)
  have hval : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (p : Paragraph RibbonGen₂.{0} f g), ψ.paragraph p ≍ dataValue (dataOfModel ψ) p := fun p =>
    evalParagraph_heq_dataValue (dataOfModel ψ) ψ.hom ψ.hom₂ (fun x => by cases x <;> rfl)
      (fun x => by cases x <;> rfl) p
  obtain ⟨Z, hZ⟩ := exists_isBalancedCategoryOfImage_of_faithful hI ψ hψ fun p q h =>
    eq_of_heq ((hval p).trans ((heq_of_eq (TuraevViroExtended.dataValue_eq_of_cellsMake r
      (D := ⟨D, hD⟩) hI hD₀ (isAnomalyFree_dataOfModel ψ) hψ.2 p q h)).trans (hval q).symm))
  exact ⟨Z, fun P' hP' => isBalancedCategoryOfImage_of_isCirclePseudomonoid hP hP' hZ⟩

end BordismPresentation.Comparison

end
