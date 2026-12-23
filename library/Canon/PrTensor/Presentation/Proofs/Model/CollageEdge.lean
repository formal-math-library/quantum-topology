import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleRestriction
import Canon.PrTensor.Presentation.Proofs.Model.CollagePoint

/-!
# The collage of a coded presentable bimodule category

A coded bimodule category with cocontinuous actions over two coded tensor categories is a collage on
an edge, with the collages of the two tensor categories at its vertices.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

universe u

namespace Collage

variable {k : Type u} [Field k] (A B : PrCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : PrCode k) [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]

/-- The categories of the collage of a bimodule category. -/
@[reducible]
def edgeHom : ∀ i j : Fin 2, i ≤ j → PrCode k
  | 0, 0, _ => A
  | 0, 1, _ => M
  | 1, 1, _ => B
  | 1, 0, h => absurd h (by decide)

/-- Composition in the collage of a bimodule category. -/
def edgeComp : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l), (edgeHom A B M i j h).Obj ⥤
    (edgeHom A B M j l h').Obj ⥤ (edgeHom A B M i l (h.trans h')).Obj := fun {i j l} h h' ↦
  match i, j, l, h, h' with
  | 0, 0, 0, _, _ => curriedTensor A.Obj
  | 0, 0, 1, _, _ => MonoidalLeftAction.curriedAction A.Obj M.Obj
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 1, 1, _, _ => (MonoidalRightAction.curriedAction B.Obj M.Obj).flip
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 1, _, _ => curriedTensor B.Obj

/-- The associator of the collage of a bimodule category. -/
def edgeAssoc : ∀ {i j l p : Fin 2} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (edgeHom A B M i j h).Obj) (Y : (edgeHom A B M j l h').Obj)
    (Z : (edgeHom A B M l p h'').Obj),
    ((edgeComp A B M (h.trans h') h'').obj (((edgeComp A B M h h').obj X).obj Y)).obj Z ≅
      ((edgeComp A B M h (h'.trans h'')).obj X).obj (((edgeComp A B M h' h'').obj Y).obj Z) :=
  fun {i j l p} h h' h'' ↦ match i, j, l, p, h, h', h'' with
  | 0, 0, 0, 0, _, _, _ => fun (X Y Z : A.Obj) ↦
    let a := α_ X Y Z; a
  | 0, 0, 0, 1, _, _, _ => fun (X Y : A.Obj) (Z : M.Obj) ↦
    let a := αₗ X Y Z; a
  | 0, 0, 1, 0, _, _, h => absurd h (by decide)
  | 0, 0, 1, 1, _, _, _ => fun (X : A.Obj) (Y : M.Obj) (Z : B.Obj) ↦
    BimoduleCategory.middle k X Y Z
  | 0, 1, 0, 0, _, h, _ => absurd h (by decide)
  | 0, 1, 0, 1, _, h, _ => absurd h (by decide)
  | 0, 1, 1, 0, _, _, h => absurd h (by decide)
  | 0, 1, 1, 1, _, _, _ => fun (X : M.Obj) (Y Z : B.Obj) ↦ (αᵣ X Y Z).symm
  | 1, 0, 0, 0, h, _, _ => absurd h (by decide)
  | 1, 0, 0, 1, h, _, _ => absurd h (by decide)
  | 1, 0, 1, 0, h, _, _ => absurd h (by decide)
  | 1, 0, 1, 1, h, _, _ => absurd h (by decide)
  | 1, 1, 0, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, 1, _, h, _ => absurd h (by decide)
  | 1, 1, 1, 0, _, _, h => absurd h (by decide)
  | 1, 1, 1, 1, _, _, _ => fun (X Y Z : B.Obj) ↦
    let a := α_ X Y Z; a

/-- The collage on `[1]` of a coded bimodule category. -/
def edge : CollageData k (SimplexCategory.mk 1) where
  hom := edgeHom A B M
  comp := edgeComp A B M
  cocontinuous_left {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    exacts [(point A).cocontinuous_left (i := 0) le_rfl le_rfl,
      fun X ↦ isCocontinuousLinear_left (k := k) (D := B.Obj) (M := M.Obj) X,
      fun X ↦ isCocontinuousLinear_right' (k := k) (C := A.Obj) (D := B.Obj) (M := M.Obj) X,
      (point B).cocontinuous_left (i := 0) le_rfl le_rfl]
  cocontinuous_right {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    exacts [(point A).cocontinuous_right (i := 0) le_rfl le_rfl,
      fun Y ↦ isCocontinuousLinear_left' (k := k) (C := A.Obj) (D := B.Obj) (M := M.Obj) Y,
      fun Y ↦ isCocontinuousLinear_right (k := k) (C := A.Obj) (M := M.Obj) Y,
      (point B).cocontinuous_right (i := 0) le_rfl le_rfl]
  unit i := match i with
    | 0 => 𝟙_ A.Obj
    | 1 => 𝟙_ B.Obj
  assoc := edgeAssoc A B M
  assoc_naturality_left {i j l p} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · exact fun {X X'} (f : X ⟶ X') Y Z ↦ associator_naturality_left (C := A.Obj) f Y Z
    · intro X X' f (Y : A.Obj) (Z : M.Obj)
      change (f ▷ Y) ⊵ₗ Z ≫ (αₗ _ Y Z).hom = (αₗ _ Y Z).hom ≫ f ⊵ₗ (Y ⊙ₗ Z)
      simp
    · intro X X' f (Y : M.Obj) (Z : B.Obj)
      exact BimoduleCategory.middle_naturality_left (k := k) (C := A.Obj) f Y Z
    · intro X X' f (Y : B.Obj) (Z : B.Obj)
      change (f ⊵ᵣ Y) ⊵ᵣ Z ≫ (αᵣ _ Y Z).inv = (αᵣ _ Y Z).inv ≫ f ⊵ᵣ (Y ⊗ Z)
      simp
    · exact fun {X X'} (f : X ⟶ X') Y Z ↦ associator_naturality_left (C := B.Obj) f Y Z
  assoc_naturality_middle {i j l p} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · exact fun X {Y Y'} g Z ↦ associator_naturality_middle (C := A.Obj) X g Z
    · intro (X : A.Obj) Y Y' g (Z : M.Obj)
      change (X ◁ g) ⊵ₗ Z ≫ (αₗ X _ Z).hom = (αₗ X _ Z).hom ≫ X ⊴ₗ (g ⊵ₗ Z)
      simp
    · intro (X : A.Obj) Y Y' g (Z : B.Obj)
      exact BimoduleCategory.middle_naturality (k := k) (M := M.Obj) X g Z
    · intro (X : M.Obj) Y Y' g (Z : B.Obj)
      change (X ⊴ᵣ g) ⊵ᵣ Z ≫ (αᵣ X _ Z).inv = (αᵣ X _ Z).inv ≫ X ⊴ᵣ (g ▷ Z)
      simp
    · exact fun X {Y Y'} g Z ↦ associator_naturality_middle (C := B.Obj) X g Z
  assoc_naturality_right {i j l p} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · exact fun X Y {Z Z'} e ↦ associator_naturality_right (C := A.Obj) X Y e
    · intro (X : A.Obj) (Y : A.Obj) Z Z' e
      change (X ⊗ Y) ⊴ₗ e ≫ (αₗ X Y _).hom = (αₗ X Y _).hom ≫ X ⊴ₗ (Y ⊴ₗ e)
      simp
    · intro (X : A.Obj) (Y : M.Obj) Z Z' e
      exact BimoduleCategory.middle_naturality_right (k := k) (D := B.Obj) X Y e
    · intro (X : M.Obj) (Y : B.Obj) Z Z' e
      change (X ⊙ᵣ Y) ⊴ᵣ e ≫ (αᵣ X Y _).inv = (αᵣ X Y _).inv ≫ X ⊴ᵣ (Y ◁ e)
      simp
    · exact fun X Y {Z Z'} e ↦ associator_naturality_right (C := B.Obj) X Y e
  leftUnitor {i j} h := match i, j, h with
    | 0, 0, _ => leftUnitorNatIso A.Obj
    | 0, 1, _ => MonoidalLeftAction.actionUnitNatIso A.Obj M.Obj
    | 1, 1, _ => leftUnitorNatIso B.Obj
    | 1, 0, h => absurd h (by decide)
  rightUnitor {i j} h := match i, j, h with
    | 0, 0, _ => rightUnitorNatIso A.Obj
    | 0, 1, _ => MonoidalRightAction.actionUnitNatIso B.Obj M.Obj
    | 1, 1, _ => rightUnitorNatIso B.Obj
    | 1, 0, h => absurd h (by decide)
  pentagon {i j l p q} h h' h'' e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide)) <;>
      fin_cases q <;> (try exact absurd e (by decide))
    · exact fun X Y Z W ↦ MonoidalCategory.pentagon (C := A.Obj) X Y Z W
    · exact fun (X Y Z : A.Obj) (W : M.Obj) ↦ MonoidalLeftAction.associator_actionHom X Y Z W
    · exact fun (X Y : A.Obj) (Z : M.Obj) (W : B.Obj) ↦
        (BimoduleCategory.pentagon_left X Y Z W).symm
    · intro (X : A.Obj) (Y : M.Obj) (Z : B.Obj) (W : B.Obj)
      change (BimoduleCategory.middle k X Y Z).hom ⊵ᵣ W ≫
          (BimoduleCategory.middle k X (Y ⊙ᵣ Z) W).hom ≫ X ⊴ₗ (αᵣ Y Z W).inv =
        (αᵣ (X ⊙ₗ Y) Z W).inv ≫ (BimoduleCategory.middle k X Y (Z ⊗ W)).hom
      rw [Iso.eq_inv_comp, ← cancel_mono (X ⊴ₗ (αᵣ Y Z W).hom)]
      simp [BimoduleCategory.pentagon_right]
    · intro (X : M.Obj) (Y : B.Obj) (Z : B.Obj) (W : B.Obj)
      change (αᵣ X Y Z).inv ⊵ᵣ W ≫ (αᵣ X (Y ⊗ Z) W).inv ≫ X ⊴ᵣ (α_ Y Z W).hom =
        (αᵣ (X ⊙ᵣ Y) Z W).inv ≫ (αᵣ X Y (Z ⊗ W)).inv
      rw [Iso.eq_inv_comp, ← cancel_mono (αᵣ X Y (Z ⊗ W)).hom,
        ← cancel_mono (αᵣ (X ⊙ᵣ Y) Z W).hom]
      simp only [Category.assoc, Iso.inv_hom_id, MonoidalRightAction.actionHom_associator,
        Iso.inv_hom_id_assoc, Category.id_comp]
      simp
    · exact fun X Y Z W ↦ MonoidalCategory.pentagon (C := B.Obj) X Y Z W
  triangle {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact fun X Y ↦ MonoidalCategory.triangle (C := A.Obj) X Y
    · exact fun (X : A.Obj) (Y : M.Obj) ↦ (MonoidalLeftAction.rightUnitor_actionHom X Y).symm
    · intro (X : M.Obj) (Y : B.Obj)
      change (αᵣ X (𝟙_ B.Obj) Y).inv ≫ X ⊴ᵣ (λ_ Y).hom = (ρᵣ X).hom ⊵ᵣ Y
      simp
    · exact fun X Y ↦ MonoidalCategory.triangle (C := B.Obj) X Y

end Collage

end BraidedDualizability.TensModel

end
