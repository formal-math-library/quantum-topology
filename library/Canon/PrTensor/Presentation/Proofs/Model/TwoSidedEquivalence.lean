import Mathlib.CategoryTheory.Equivalence

/-!
# Functors with equivalences as composites on both sides

## Main results

* `BraidedDualizability.TensModel.isEquivalence_of_comp_left_of_comp_right`
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

/-- If `G' ⋙ F` and `F ⋙ G` are equivalences, so is `F`. -/
theorem isEquivalence_of_comp_left_of_comp_right {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] (G' : A ⥤ B) (F : B ⥤ C) (G : C ⥤ D) [(G' ⋙ F).IsEquivalence]
    [(F ⋙ G).IsEquivalence] : F.IsEquivalence := by
  let L := (G' ⋙ F).inv ⋙ G'
  let R := G ⋙ (F ⋙ G).inv
  let a : F ⋙ R ≅ 𝟭 B := (F ⋙ G).asEquivalence.unitIso.symm
  let b : L ⋙ F ≅ 𝟭 C := (G' ⋙ F).asEquivalence.counitIso
  let c : R ≅ L :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight b.symm R ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L a ≪≫ Functor.rightUnitor _
  exact (CategoryTheory.Equivalence.mk F R a.symm
    (Functor.isoWhiskerRight c _ ≪≫ b)).isEquivalence_functor

end BraidedDualizability.TensModel
