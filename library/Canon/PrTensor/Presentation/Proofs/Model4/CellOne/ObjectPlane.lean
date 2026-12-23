import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The constant plane of a coded braided tensor category

A coded braided tensor category gives a plane on one point and any preorder: every box is the
category, both compositions are its tensor product, and their interchange passes the second
object across the third by the braiding.

## Main definitions

* `BraidedDualizability.BrTensModel.tensorProduct`: the tensor product of a coded braided tensor
  category as a product of collages on a point.
* `BraidedDualizability.BrTensModel.tensorPoint`: its unit as a point of that collage.
* `BraidedDualizability.BrTensModel.braidedPlane`: the constant plane.

## Main results

* `BraidedDualizability.BrTensModel.isMorita_braidedPlane`: the constant plane is Morita.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] (A : PrCode k)
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The tensor product of a coded braided tensor category, as a product of collages on a point
whose exchange passes the second object across the third. -/
def tensorProduct :
    CollageProduct (Collage.point A) (Collage.point A) (Collage.point A) where
  functor _ _ _ := curriedTensor A.Obj
  cocontinuous_left _ _ _ := (Collage.point A).cocontinuous_left (i := 0) le_rfl le_rfl
  cocontinuous_right _ _ _ := (Collage.point A).cocontinuous_right (i := 0) le_rfl le_rfl
  interchange _ _ (X Y X' Y' : A.Obj) :=
    { hom := tensorμ X Y X' Y'
      inv := tensorδ X Y X' Y'
      hom_inv_id := tensorμ_tensorδ X Y X' Y'
      inv_hom_id := tensorδ_tensorμ X Y X' Y' }
  unitIso _ := (λ_ (𝟙_ A.Obj)).symm
  interchange_naturality {i j l} h h' := by
    intro (X₁ : A.Obj) (X₂ : A.Obj) (f : X₁ ⟶ X₂) (Y₁ : A.Obj) (Y₂ : A.Obj) (g : Y₁ ⟶ Y₂)
      (X₁' : A.Obj) (X₂' : A.Obj) (f' : X₁' ⟶ X₂') (Y₁' : A.Obj) (Y₂' : A.Obj)
      (g' : Y₁' ⟶ Y₂')
    have e := tensorμ_natural f g f' g'
    simp only [tensorHom_def] at e
    exact e
  interchange_assoc h h' h'' (X Y X' Y' X'' Y'' : A.Obj) := by
    have e := tensor_associativity X Y X' Y' X'' Y''
    rw [tensorHom_def] at e
    exact e
  interchange_lu h (X Y : A.Obj) := by
    have e := (tensor_left_unitality X Y).symm
    rw [tensorHom_def] at e
    exact e
  interchange_ru h (X Y : A.Obj) := by
    have e := (tensor_right_unitality X Y).symm
    rw [tensorHom_def] at e
    exact e

/-- The unit of a coded tensor category, as a point of its collage. -/
def tensorPoint : CollagePoint (Collage.point A) where
  cell _ _ _ := 𝟙_ A.Obj
  compIso _ _ := (λ_ (𝟙_ A.Obj) :)
  unitIso _ := Iso.refl _
  compIso_assoc _ _ _ := by
    change (λ_ (𝟙_ A.Obj)).hom ▷ 𝟙_ A.Obj ≫ (λ_ (𝟙_ A.Obj)).hom =
      (α_ (𝟙_ A.Obj) (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫ 𝟙_ A.Obj ◁ (λ_ (𝟙_ A.Obj)).hom ≫
        (λ_ (𝟙_ A.Obj)).hom
    monoidal
  compIso_lu _ := by
    change 𝟙 (𝟙_ A.Obj) ▷ 𝟙_ A.Obj ≫ (λ_ (𝟙_ A.Obj)).hom = (λ_ (𝟙_ A.Obj)).hom
    simp
  compIso_ru _ := by
    change 𝟙_ A.Obj ◁ 𝟙 (𝟙_ A.Obj) ≫ (λ_ (𝟙_ A.Obj)).hom = (ρ_ (𝟙_ A.Obj)).hom
    simp [unitors_equal]

variable (Q : Type) [Preorder Q]

/-- The plane on one point and `Q` with the coded braided tensor category `A` in every box. -/
def braidedPlane : Plane k (Fin 1) Q where
  row _ _ _ := Collage.point A
  vprod _ _ := tensorProduct A
  vpoint _ := tensorPoint A
  vassoc := fun {p q r s} _ _ _ {i j} _ (X Y Z : A.Obj) ↦ (α_ X Y Z :)
  vassoc_naturality_left := fun {p q r s} _ _ _ {i j} _ {X X'} f Y Z ↦
    associator_naturality_left (C := A.Obj) f Y Z
  vassoc_naturality_middle := fun {p q r s} _ _ _ {i j} _ X {Y Y'} f Z ↦
    associator_naturality_middle (C := A.Obj) X f Z
  vassoc_naturality_right := fun {p q r s} _ _ _ {i j} _ X Y {Z Z'} f ↦
    associator_naturality_right (C := A.Obj) X Y f
  vleftUnitor := fun {p q} _ {i j} _ ↦ leftUnitorNatIso A.Obj
  vrightUnitor := fun {p q} _ {i j} _ ↦ rightUnitorNatIso A.Obj
  vpentagon := fun {p q r s t} _ _ _ _ {i j} _ W X Y Z ↦
    MonoidalCategory.pentagon (C := A.Obj) W X Y Z
  vtriangle := fun {p q r} _ _ {i j} _ X Y ↦ MonoidalCategory.triangle (C := A.Obj) X Y
  vassoc_comp := fun {p q r s} _ _ _ {i j l} _ _ (X Y Z X' Y' Z' : A.Obj) ↦ by
    have e := associator_monoidal X Y Z X' Y' Z'
    rw [← tensorHom_id, ← id_tensorHom] at e
    simp only [tensorHom_def] at e
    exact e
  vassoc_unit _ _ _ _ := by
    have e : (λ_ (𝟙_ A.Obj)).inv ≫ ((λ_ (𝟙_ A.Obj)).inv ▷ 𝟙_ A.Obj ≫
          (𝟙_ A.Obj ⊗ 𝟙_ A.Obj) ◁ 𝟙 (𝟙_ A.Obj)) ≫
          (α_ (𝟙_ A.Obj) (𝟙_ A.Obj) (𝟙_ A.Obj)).hom =
        (λ_ (𝟙_ A.Obj)).inv ≫ (𝟙 (𝟙_ A.Obj) ▷ 𝟙_ A.Obj ≫
          𝟙_ A.Obj ◁ (λ_ (𝟙_ A.Obj)).inv) := by
      monoidal
    exact e
  vleftUnitor_comp := fun {p q} _ {i j l} _ _ (X X' : A.Obj) ↦ by
    have e := (leftUnitor_monoidal X X').symm
    rw [← tensorHom_id] at e
    simp only [tensorHom_def] at e
    exact e
  vrightUnitor_comp := fun {p q} _ {i j l} _ _ (X X' : A.Obj) ↦ by
    have e := (rightUnitor_monoidal X X').symm
    rw [← id_tensorHom] at e
    simp only [tensorHom_def] at e
    exact e
  vleftUnitor_unit _ _ := by
    have e : (λ_ (𝟙_ A.Obj)).inv ≫ (𝟙 (𝟙_ A.Obj) ▷ 𝟙_ A.Obj ≫
        𝟙_ A.Obj ◁ 𝟙 (𝟙_ A.Obj)) ≫ (λ_ (𝟙_ A.Obj)).hom = 𝟙 (𝟙_ A.Obj) := by
      monoidal
    exact e
  vrightUnitor_unit _ _ := by
    have e : (λ_ (𝟙_ A.Obj)).inv ≫ (𝟙 (𝟙_ A.Obj) ▷ 𝟙_ A.Obj ≫
        𝟙_ A.Obj ◁ 𝟙 (𝟙_ A.Obj)) ≫ (ρ_ (𝟙_ A.Obj)).hom = 𝟙 (𝟙_ A.Obj) := by
      monoidal
    exact e

/-- The constant plane of a coded braided tensor category is a diagram of the Morita
4-category. -/
theorem isMorita_braidedPlane : (braidedPlane A Q).IsMorita where
  row _ _ _ := Collage.isMoritaDiagram_point A
  col _ _ _ := ⟨fun {_ _ _} _ _ ↦
    (Collage.point A).isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩

end BraidedDualizability.BrTensModel

end
