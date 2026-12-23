/-
Tests for the category of a slightly degenerate s-subcategory.
-/
import Canon.Published2.SSubcategory.Category
import Canon.Published2.SSubcategory.Sanity
import Canon.TensorCat.SlightlyDegenerate

/-!
# Tests for the category of a slightly degenerate s-subcategory
-/

namespace Published2.SSubcategory.CategorySanity

open CategoryTheory MonoidalCategory TensorCat

universe w v

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {P : ObjectProperty C}

/-- Property. The category is a full braided subcategory of `C` whose objects are those of the class
`P`, and the functor from `sVec` to it is the given one. -/
theorem exists_functor (h : IsSlightlyDegenerate k e P) :
    ∃ (F : h.category.Obj ⥤ C) (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
      F.essImage = P ∧ ∃ i : h.category.emb ⋙ F ≅ e, NatTrans.IsMonoidal i.hom := by
  have := h.isFusionSubcategory
  let F : h.category.Obj ⥤ C := P.ι
  let _ : F.Braided := (inferInstance : P.ι.Braided)
  let i : h.category.emb ⋙ F ≅ e := Iso.refl _
  have hi : NatTrans.IsMonoidal i.hom := by
    refine ⟨?_, fun X Y => ?_⟩
    · change (𝟙 _ ≫ Functor.LaxMonoidal.ε e) ≫ 𝟙 _ = Functor.LaxMonoidal.ε e
      simp
    · change (𝟙 _ ≫ Functor.LaxMonoidal.μ e X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ e X Y
      simp
  refine ⟨F, inferInstance, (inferInstance : P.ι.Additive), (inferInstance : P.ι.Linear k),
    (inferInstance : P.ι.Full), (inferInstance : P.ι.Faithful), ?_, i, hi⟩
  ext X
  exact ⟨fun ⟨Y, ⟨i⟩⟩ => P.prop_of_iso i Y.property, fun hX => ⟨⟨X, hX⟩, ⟨Iso.refl X⟩⟩⟩

/-- Link. It is slightly degenerate as a braided fusion category. -/
theorem isSlightlyDegenerate (h : IsSlightlyDegenerate k e P) :
    TensorCat.IsSlightlyDegenerate k h.category.Obj :=
  (isBraidedEquivalent_mugerCenter_of_essImage k h.category.emb
    h.category.2.2.2.2.2.2.2.2.2.2.2.2.2).symm

end Published2.SSubcategory.CategorySanity
