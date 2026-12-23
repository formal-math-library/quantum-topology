import Canon.PrTensor.Presentation.Proofs.Model.CollagePointHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom

/-!
# Morphisms of constant planes

A cocontinuous braided equivalence of coded braided tensor categories gives a morphism of their
constant planes, an equivalence on every box.

## Main definitions

* `BraidedDualizability.BrTensModel.braidedPlaneMap`: the morphism.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A B : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [BraidedCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (Q : Type) [Preorder Q]

/-- The morphism of constant planes of a braided equivalence. -/
def braidedPlaneMap (F : A.Obj ⥤ B.Obj) [F.Braided] [F.IsEquivalence]
    (hF : IsCocontinuousLinear k F) : PlaneHom (braidedPlane A Q) (braidedPlane B Q) where
  row _ _ _ := Collage.pointMap F hF
  vμ := fun {p q r} _ _ {i j} _ (X Y : A.Obj) ↦ μIso F X Y
  vε := fun _ {i j} _ ↦ εIso F
  vequiv _ _ _ _ := inferInstanceAs F.IsEquivalence
  vμ_naturality_left := fun {p q r} _ _ {i j} _ {X X'} f Y ↦ μ_natural_left (C := A.Obj) F f Y
  vμ_naturality_right := fun {p q r} _ _ {i j} _ X {Y Y'} f ↦ μ_natural_right (C := A.Obj) F X f
  vμ_comp := fun {p q r} _ _ {i j l} _ _ (X Y X' Y' : A.Obj) ↦ by
    have e : tensorμ (F.obj X) (F.obj Y) (F.obj X') (F.obj Y') ≫
        (μ F X X' ⊗ₘ μ F Y Y') ≫ μ F (X ⊗ X') (Y ⊗ Y') =
      (μ F X Y ⊗ₘ μ F X' Y') ≫ μ F (X ⊗ Y) (X' ⊗ Y') ≫ F.map (tensorμ X Y X' Y') :=
      tensorμ_comp_μ_tensorHom_μ_comp_μ F X Y X' Y'
    simp only [tensorHom_def] at e
    exact e
  vμ_unit := fun {p q r} _ _ _ ↦ by
    have e : (λ_ (𝟙_ B.Obj)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A.Obj) (𝟙_ A.Obj) =
        ε F ≫ F.map (λ_ (𝟙_ A.Obj)).inv := by
      rw [tensorHom_def'_assoc, ← cancel_mono (F.map (λ_ (𝟙_ A.Obj)).hom), Category.assoc,
        Category.assoc, Category.assoc, ← left_unitality, leftUnitor_naturality,
        Iso.inv_hom_id_assoc, Category.assoc, ← F.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [tensorHom_def] at e
    exact e
  vε_comp := fun _ {i j l} _ _ ↦ by
    have e : (λ_ (𝟙_ B.Obj)).hom ≫ ε F =
        (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A.Obj) (𝟙_ A.Obj) ≫ F.map (λ_ (𝟙_ A.Obj)).hom := by
      rw [tensorHom_def'_assoc, ← left_unitality, leftUnitor_naturality]
    rw [tensorHom_def] at e
    exact e
  vε_unit _ _ := by
    have e : 𝟙 (𝟙_ B.Obj) ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ A.Obj)) := by simp
    exact e
  vμ_assoc := fun {p q r s} _ _ _ {i j} _ X Y Z ↦
    Functor.LaxMonoidal.associativity (C := A.Obj) F X Y Z
  vμ_lu := fun {p q} _ {i j} _ X ↦
    (Functor.LaxMonoidal.left_unitality (C := A.Obj) F X).symm
  vμ_ru := fun {p q} _ {i j} _ X ↦
    (Functor.LaxMonoidal.right_unitality (C := A.Obj) F X).symm

end BraidedDualizability.BrTensModel

end
