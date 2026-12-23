import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model.ExternalCode

/-!
# Products of collages of tensor categories and bimodules

A monoidal bilinear functor on pairs of coded tensor categories is a product of their collages on
`[0]`; one of coded bimodule categories compatible with the actions is a product of their collages
on `[1]`, and squares of such functors compare these products along morphisms of collages.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatProduct.collageProduct`,
  `BraidedDualizability.TensModel.BimoduleProduct.collageProduct`;
* `BraidedDualizability.TensModel.FunctorProduct.collageProductHom`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

open Canon

universe u

/-- A curried functor on a pair of morphisms is the functor on the pair. -/
theorem bimap_curry {C D E : Type*} [Category C] [Category D] [Category E] (F : C × D ⥤ E)
    {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') :
    bimap (Functor.curry.obj F) f g = F.map (f ×ₘ g) := by
  simp [bimap, ← Functor.map_comp]

attribute [local instance] prodLeftAction prodRightAction

variable {k : Type u} [Field k]

namespace Collage

variable {A A' P : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj] [MonoidalLinear k A.Obj]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [MonoidalPreadditive A'.Obj] [MonoidalLinear k A'.Obj]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj] [MonoidalLinear k P.Obj]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (F : A.Obj × A'.Obj ⥤ P.Obj) [F.Monoidal]
  (hF : IsCocontinuousBilinear k (Functor.curry.obj F))

/-- The product of collages on `[0]` of a monoidal functor of pairs. -/
def pointProduct : CollageProduct (point A) (point A') (point P) where
  functor _ _ _ := Functor.curry.obj F
  cocontinuous_left _ _ _ := hF.cocontinuousLinear_left
  cocontinuous_right _ _ _ := hF.cocontinuousLinear_right
  interchange _ _ (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) :=
    Functor.Monoidal.μIso F (X, Y) (X', Y')
  unitIso _ := Functor.Monoidal.εIso F
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    change A.Obj at X₁ X₂ X₁' X₂'
    change A'.Obj at Y₁ Y₂ Y₁' Y₂'
    change X₁ ⟶ X₂ at f; change Y₁ ⟶ Y₂ at g; change X₁' ⟶ X₂' at f'; change Y₁' ⟶ Y₂' at g'
    change (bimap (Functor.curry.obj F) f g ▷ _ ≫ _ ◁ bimap (Functor.curry.obj F) f' g') ≫
        μ F (X₂, Y₂) (X₂', Y₂') =
      μ F (X₁, Y₁) (X₁', Y₁') ≫
        bimap (Functor.curry.obj F) (f ▷ _ ≫ _ ◁ f') (g ▷ _ ≫ _ ◁ g')
    rw [bimap_curry, bimap_curry, bimap_curry, ← tensorHom_def, ← tensorHom_def, ← tensorHom_def]
    exact μ_natural F (f ×ₘ g) (f' ×ₘ g')
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    change A.Obj at X X' X''
    change A'.Obj at Y Y' Y''
    change μ F (X, Y) (X', Y') ▷ _ ≫ μ F _ (X'', Y'') ≫
      bimap (Functor.curry.obj F) (α_ X X' X'').hom (α_ Y Y' Y'').hom = _
    rw [bimap_curry]
    exact associativity F (X, Y) (X', Y') (X'', Y'')
  interchange_lu {i j} h X Y := by
    change A.Obj at X
    change A'.Obj at Y
    change ε F ▷ _ ≫ μ F _ (X, Y) ≫ bimap (Functor.curry.obj F) (λ_ X).hom (λ_ Y).hom = _
    rw [bimap_curry]
    exact (left_unitality F (X, Y)).symm
  interchange_ru {i j} h X Y := by
    change A.Obj at X
    change A'.Obj at Y
    change _ ◁ ε F ≫ μ F (X, Y) _ ≫ bimap (Functor.curry.obj F) (ρ_ X).hom (ρ_ Y).hom = _
    rw [bimap_curry]
    exact (right_unitality F (X, Y)).symm

variable {B B' Q : PrCode k}
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj] [MonoidalLinear k B.Obj]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B'.Obj] [MonoidalPreadditive B'.Obj] [MonoidalLinear k B'.Obj]
  [∀ X : B'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory Q.Obj] [MonoidalPreadditive Q.Obj] [MonoidalLinear k Q.Obj]
  [∀ X : Q.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : Q.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M M' R : PrCode k} [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction A'.Obj M'.Obj] [MonoidalRightAction B'.Obj M'.Obj]
  [BimoduleCategory k A'.Obj B'.Obj M'.Obj]
  [IsCocontinuousBimodule A'.Obj B'.Obj M'.Obj]
  [MonoidalLeftAction P.Obj R.Obj] [MonoidalRightAction Q.Obj R.Obj]
  [BimoduleCategory k P.Obj Q.Obj R.Obj]
  [IsCocontinuousBimodule P.Obj Q.Obj R.Obj]
  (FA : A.Obj × A'.Obj ⥤ P.Obj) [FA.Monoidal]
  (hFA : IsCocontinuousBilinear k (Functor.curry.obj FA))
  (FB : B.Obj × B'.Obj ⥤ Q.Obj) [FB.Monoidal]
  (hFB : IsCocontinuousBilinear k (Functor.curry.obj FB))
  {G : M.Obj × M'.Obj ⥤ R.Obj} (hG : IsCocontinuousBilinear k (Functor.curry.obj G))
  (Φ : ActionMap FA FB
    (fun c (m : M.Obj × M'.Obj) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun (p : P.Obj) (r : R.Obj) (q : Q.Obj) ↦ BimoduleCategory.middle k p r q) G)

/-- The functors of a product of collages on `[1]`. -/
def edgeProductFunctor : ∀ i j (h : i ≤ j),
    (edgeHom A B M i j h).Obj ⥤ (edgeHom A' B' M' i j h).Obj ⥤ (edgeHom P Q R i j h).Obj
  | 0, 0, _ => Functor.curry.obj FA
  | 0, 1, _ => Functor.curry.obj G
  | 1, 1, _ => Functor.curry.obj FB
  | 1, 0, h => absurd h (by decide)

/-- The exchanges of a product of collages on `[1]`. -/
def edgeInterchange : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : (edgeHom A B M i j h).Obj) (Y : (edgeHom A' B' M' i j h).Obj)
    (X' : (edgeHom A B M j l h').Obj) (Y' : (edgeHom A' B' M' j l h').Obj),
    ((edgeComp P Q R h h').obj (((edgeProductFunctor FA FB (G := G) i j h).obj X).obj Y)).obj
        (((edgeProductFunctor FA FB (G := G) j l h').obj X').obj Y') ≅
      ((edgeProductFunctor FA FB (G := G) i l (h.trans h')).obj
        (((edgeComp A B M h h').obj X).obj X')).obj (((edgeComp A' B' M' h h').obj Y).obj Y') :=
  fun {i j l} h h' ↦ match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) ↦
    Functor.Monoidal.μIso FA (X, Y) (X', Y')
  | 0, 0, 1, _, _ => fun (X : A.Obj) (Y : A'.Obj) (X' : M.Obj) (Y' : M'.Obj) ↦
    Φ.left (X, Y) (X', Y')
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 1, 1, _, _ => fun (X : M.Obj) (Y : M'.Obj) (X' : B.Obj) (Y' : B'.Obj) ↦
    Φ.right (X, Y) (X', Y')
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 1, _, _ => fun (X : B.Obj) (Y : B'.Obj) (X' : B.Obj) (Y' : B'.Obj) ↦
    Functor.Monoidal.μIso FB (X, Y) (X', Y')

/-- The product of collages on `[1]` of a compatible functor of pairs. -/
def edgeProduct : CollageProduct (edge A B M) (edge A' B' M') (edge P Q R) where
  functor := edgeProductFunctor FA FB (G := G)
  cocontinuous_left i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [hFA.cocontinuousLinear_left, hG.cocontinuousLinear_left, hFB.cocontinuousLinear_left]
  cocontinuous_right i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [hFA.cocontinuousLinear_right, hG.cocontinuousLinear_right, hFB.cocontinuousLinear_right]
  interchange h h' := edgeInterchange FA FB Φ h h'
  unitIso i := match i with
    | 0 => Functor.Monoidal.εIso FA
    | 1 => Functor.Monoidal.εIso FB
  interchange_naturality {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (pointProduct FA hFA).interchange_naturality (i := 0) le_rfl le_rfl
    · intro X₁ X₂ f Y₁ Y₂ g X₁' X₂' f' Y₁' Y₂' g'
      change A.Obj at X₁ X₂; change A'.Obj at Y₁ Y₂; change M.Obj at X₁' X₂'
      change M'.Obj at Y₁' Y₂'
      change X₁ ⟶ X₂ at f; change Y₁ ⟶ Y₂ at g; change X₁' ⟶ X₂' at f'; change Y₁' ⟶ Y₂' at g'
      change (bimap (Functor.curry.obj FA) f g ⊵ₗ _ ≫ _ ⊴ₗ bimap (Functor.curry.obj G) f' g') ≫
          (Φ.left (X₂, Y₂) (X₂', Y₂')).hom =
        (Φ.left (X₁, Y₁) (X₁', Y₁')).hom ≫
          bimap (Functor.curry.obj G) (f ⊵ₗ _ ≫ _ ⊴ₗ f') (g ⊵ₗ _ ≫ _ ⊴ₗ g')
      rw [bimap_curry, bimap_curry, bimap_curry, ← MonoidalLeftAction.actionHom_def,
        ← MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.actionHom_def]
      exact Φ.left_naturality (f ×ₘ g) (f' ×ₘ g')
    · intro X₁ X₂ f Y₁ Y₂ g X₁' X₂' f' Y₁' Y₂' g'
      change M.Obj at X₁ X₂; change M'.Obj at Y₁ Y₂; change B.Obj at X₁' X₂'
      change B'.Obj at Y₁' Y₂'
      change X₁ ⟶ X₂ at f; change Y₁ ⟶ Y₂ at g; change X₁' ⟶ X₂' at f'; change Y₁' ⟶ Y₂' at g'
      change (bimap (Functor.curry.obj G) f g ⊵ᵣ _ ≫ _ ⊴ᵣ bimap (Functor.curry.obj FB) f' g') ≫
          (Φ.right (X₂, Y₂) (X₂', Y₂')).hom =
        (Φ.right (X₁, Y₁) (X₁', Y₁')).hom ≫
          bimap (Functor.curry.obj G) (f ⊵ᵣ _ ≫ _ ⊴ᵣ f') (g ⊵ᵣ _ ≫ _ ⊴ᵣ g')
      rw [bimap_curry, bimap_curry, bimap_curry, ← MonoidalRightAction.actionHom_def,
        ← MonoidalRightAction.actionHom_def, ← MonoidalRightAction.actionHom_def]
      exact Φ.right_naturality (f ×ₘ g) (f' ×ₘ g')
    · exact (pointProduct FB hFB).interchange_naturality (i := 0) le_rfl le_rfl
  interchange_assoc {i j l p} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · exact (pointProduct FA hFA).interchange_assoc (i := 0) le_rfl le_rfl le_rfl
    · intro (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) (X'' : M.Obj) (Y'' : M'.Obj)
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (bimap_curry G (αₗ X X' X'').hom
        (αₗ Y Y' Y'').hom))).trans (Φ.left_assoc (X, Y) (X', Y') (X'', Y''))
    · intro (X : A.Obj) (Y : A'.Obj) (X' : M.Obj) (Y' : M'.Obj) (X'' : B.Obj) (Y'' : B'.Obj)
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (bimap_curry G
        (BimoduleCategory.middle k X X' X'').hom (BimoduleCategory.middle k Y Y' Y'').hom))).trans
          (Φ.middle (X, Y) (X', Y') (X'', Y''))
    · intro (X : M.Obj) (Y : M'.Obj) (X' : B.Obj) (Y' : B'.Obj) (X'' : B.Obj) (Y'' : B'.Obj)
      have e := Φ.right_assoc (X, Y) (X', Y') (X'', Y'')
      have key : (Φ.right (X, Y) (X', Y')).hom ⊵ᵣ FB.obj (X'', Y'') ≫
          (Φ.right (X ⊙ᵣ X', Y ⊙ᵣ Y') (X'', Y'')).hom ≫
            G.map (αᵣ (X, Y) (X', Y') (X'', Y'')).inv =
        (αᵣ (G.obj (X, Y)) (FB.obj (X', Y')) (FB.obj (X'', Y''))).inv ≫
          G.obj (X, Y) ⊴ᵣ μ FB (X', Y') (X'', Y'') ≫
            (Φ.right (X, Y) ((X', Y') ⊗ (X'', Y''))).hom := by
        rw [Iso.eq_inv_comp]
        erw [← reassoc_of% e]
        exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((G.map_comp _ _).symm.trans
          ((congrArg G.map (αᵣ (X, Y) (X', Y') (X'', Y'')).hom_inv_id).trans
            (G.map_id _)))).trans (Category.comp_id _))
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (bimap_curry G (αᵣ X X' X'').inv (αᵣ Y Y' Y'').inv))).trans key
    · exact (pointProduct FB hFB).interchange_assoc (i := 0) le_rfl le_rfl le_rfl
  interchange_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (pointProduct FA hFA).interchange_lu (i := 0) le_rfl
    · intro (X : M.Obj) (Y : M'.Obj)
      change ε FA ⊵ₗ G.obj (X, Y) ≫ (Φ.left (𝟙_ A.Obj, 𝟙_ A'.Obj) (X, Y)).hom ≫
        bimap (Functor.curry.obj G) (λₗ X).hom (λₗ Y).hom = _
      rw [bimap_curry]
      exact Φ.left_unit (X, Y)
    · exact (pointProduct FB hFB).interchange_lu (i := 0) le_rfl
  interchange_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (pointProduct FA hFA).interchange_ru (i := 0) le_rfl
    · intro (X : M.Obj) (Y : M'.Obj)
      change G.obj (X, Y) ⊴ᵣ ε FB ≫ (Φ.right (X, Y) (𝟙_ B.Obj, 𝟙_ B'.Obj)).hom ≫
        bimap (Functor.curry.obj G) (ρᵣ X).hom (ρᵣ Y).hom = _
      rw [bimap_curry]
      exact Φ.right_unit (X, Y)
    · exact (pointProduct FB hFB).interchange_ru (i := 0) le_rfl

/-- The product of collages on `[1]` is that of the sources at the source. -/
theorem edgeProduct_source :
    (edgeProduct FA hFA FB hFB hG Φ).restrict
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom =
      pointProduct FA hFA :=
  rfl

/-- The product of collages on `[1]` is that of the targets at the target. -/
theorem edgeProduct_target :
    (edgeProduct FA hFA FB hFB hG Φ).restrict
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom =
      pointProduct FB hFB :=
  rfl

variable {N N' S : PrCode k} [MonoidalLeftAction A.Obj N.Obj] [MonoidalRightAction B.Obj N.Obj]
  [BimoduleCategory k A.Obj B.Obj N.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj N.Obj]
  [MonoidalLeftAction A'.Obj N'.Obj] [MonoidalRightAction B'.Obj N'.Obj]
  [BimoduleCategory k A'.Obj B'.Obj N'.Obj]
  [IsCocontinuousBimodule A'.Obj B'.Obj N'.Obj]
  [MonoidalLeftAction P.Obj S.Obj] [MonoidalRightAction Q.Obj S.Obj]
  [BimoduleCategory k P.Obj Q.Obj S.Obj]
  [IsCocontinuousBimodule P.Obj Q.Obj S.Obj]
  {G₂ : N.Obj × N'.Obj ⥤ S.Obj} (hG₂ : IsCocontinuousBilinear k (Functor.curry.obj G₂))
  (Ψ : ActionMap FA FB
    (fun c (m : N.Obj × N'.Obj) d ↦ Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun (p : P.Obj) (r : S.Obj) (q : Q.Obj) ↦ BimoduleCategory.middle k p r q) G₂)
  {U : BimHom k A.Obj B.Obj M.Obj N.Obj}
  {U' : BimHom k A'.Obj B'.Obj M'.Obj N'.Obj}
  {V : BimHom k P.Obj Q.Obj R.Obj S.Obj}
  (T : ActionMap.Square Φ Ψ (U.obj.toFunctor.prod U'.obj.toFunctor)
    (fun c m ↦ (μₗ U.obj.toFunctor c.1 m.1, μₗ U'.obj.toFunctor c.2 m.2))
    (fun m d ↦ (μᵣ U.obj.toFunctor m.1 d.1, μᵣ U'.obj.toFunctor m.2 d.2))
    V.obj.toFunctor (μₗ V.obj.toFunctor) (μᵣ V.obj.toFunctor))

/-- The comparisons of products along the morphisms of collages of bimodule functors. -/
def edgeIso : ∀ {i j : Fin 2} (h : i ≤ j) (X : (edgeHom A B M i j h).Obj)
    (Y : (edgeHom A' B' M' i j h).Obj),
    ((edgeProductFunctor FA FB (G := G₂) i j h).obj ((edgeMapApp U.obj i j h).obj X)).obj
        ((edgeMapApp U'.obj i j h).obj Y) ≅
      (edgeMapApp V.obj i j h).obj (((edgeProductFunctor FA FB (G := G) i j h).obj X).obj Y) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun _ _ ↦ Iso.refl _
  | 0, 1, _ => fun (X : M.Obj) (Y : M'.Obj) ↦ (T.iso.app (X, Y)).symm
  | 1, 1, _ => fun _ _ ↦ Iso.refl _
  | 1, 0, h => absurd h (by decide)

/-- A square of products gives comparisons of the products of collages on `[1]`. -/
def edgeProductHom :
    CollageProductHom (edgeProduct FA hFA FB hFB hG Φ) (edgeProduct FA hFA FB hFB hG₂ Ψ)
      (edgeMap U) (edgeMap U') (edgeMap V) where
  iso := edgeIso FA FB Φ Ψ T
  iso_naturality {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun {X X'} f {Y Y'} g ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    · intro X X' f Y Y' g
      change M.Obj at X X'; change M'.Obj at Y Y'
      change X ⟶ X' at f; change Y ⟶ Y' at g
      change bimap (Functor.curry.obj G₂) (U.obj.toFunctor.map f) (U'.obj.toFunctor.map g) ≫
          T.iso.inv.app (X', Y') =
        T.iso.inv.app (X, Y) ≫ V.obj.toFunctor.map (bimap (Functor.curry.obj G) f g)
      rw [bimap_curry, bimap_curry]
      exact T.iso.inv.naturality (f ×ₘ g)
    · exact fun {X X'} f {Y Y'} g ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  iso_comp {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · intro (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj)
      change μ FA (X, Y) (X', Y') ≫ bimap (Functor.curry.obj FA) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫
          𝟙 _ =
        (𝟙 _ ▷ _ ≫ _ ◁ 𝟙 (FA.obj (X', Y'))) ≫ 𝟙 _ ≫ μ FA (X, Y) (X', Y')
      simp
    · intro (X : A.Obj) (Y : A'.Obj) (X' : M.Obj) (Y' : M'.Obj)
      have key : (Ψ.left (X, Y) (U.obj.toFunctor.obj X', U'.obj.toFunctor.obj Y')).hom ≫
          G₂.map (μₗ U.obj.toFunctor X X' ×ₘ μₗ U'.obj.toFunctor Y Y') ≫
            T.iso.inv.app (X ⊙ₗ X', Y ⊙ₗ Y') =
          FA.obj (X, Y) ⊴ₗ T.iso.inv.app (X', Y') ≫ μₗ V.obj.toFunctor _ _ ≫
            V.obj.toFunctor.map (Φ.left (X, Y) (X', Y')).hom := by
        exact T.left_inv (X, Y) (X', Y')
      refine ((congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (bimap_curry G₂ (μₗ U.obj.toFunctor X X') (μₗ U'.obj.toFunctor Y Y')))).trans key).trans ?_
      change _ = (𝟙 _ ⊵ₗ _ ≫ FA.obj (X, Y) ⊴ₗ T.iso.inv.app (X', Y')) ≫ _
      simp
      rfl
    · intro (X : M.Obj) (Y : M'.Obj) (X' : B.Obj) (Y' : B'.Obj)
      have key : (Ψ.right (U.obj.toFunctor.obj X, U'.obj.toFunctor.obj Y) (X', Y')).hom ≫
          G₂.map (μᵣ U.obj.toFunctor X X' ×ₘ μᵣ U'.obj.toFunctor Y Y') ≫
            T.iso.inv.app (X ⊙ᵣ X', Y ⊙ᵣ Y') =
          T.iso.inv.app (X, Y) ⊵ᵣ FB.obj (X', Y') ≫ μᵣ V.obj.toFunctor _ _ ≫
            V.obj.toFunctor.map (Φ.right (X, Y) (X', Y')).hom := by
        exact T.right_inv (X, Y) (X', Y')
      refine ((congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (bimap_curry G₂ (μᵣ U.obj.toFunctor X X') (μᵣ U'.obj.toFunctor Y Y')))).trans key).trans ?_
      change _ = (T.iso.inv.app (X, Y) ⊵ᵣ _ ≫ _ ⊴ᵣ 𝟙 (FB.obj (X', Y'))) ≫ _
      simp
      rfl
    · intro (X : B.Obj) (Y : B'.Obj) (X' : B.Obj) (Y' : B'.Obj)
      change μ FB (X, Y) (X', Y') ≫ bimap (Functor.curry.obj FB) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫
          𝟙 _ =
        (𝟙 _ ▷ _ ≫ _ ◁ 𝟙 (FB.obj (X', Y'))) ≫ 𝟙 _ ≫ μ FB (X, Y) (X', Y')
      simp
  iso_unit i := by
    fin_cases i
    · change ε FA ≫ bimap (Functor.curry.obj FA) (𝟙 (𝟙_ A.Obj)) (𝟙 (𝟙_ A'.Obj)) ≫ 𝟙 _ =
        𝟙 _ ≫ ε FA
      simp
    · change ε FB ≫ bimap (Functor.curry.obj FB) (𝟙 (𝟙_ B.Obj)) (𝟙 (𝟙_ B'.Obj)) ≫ 𝟙 _ =
        𝟙 _ ≫ ε FB
      simp

/-- Transformations commuting with two squares give icons commuting with the comparisons of
products. -/
theorem edgeProductHom_iso_comm {W : BimHom k A.Obj B.Obj M.Obj N.Obj}
    {W' : BimHom k A'.Obj B'.Obj M'.Obj N'.Obj}
    {Z : BimHom k P.Obj Q.Obj R.Obj S.Obj}
    (T' : ActionMap.Square Φ Ψ (W.obj.toFunctor.prod W'.obj.toFunctor)
      (fun c m ↦ (μₗ W.obj.toFunctor c.1 m.1, μₗ W'.obj.toFunctor c.2 m.2))
      (fun m d ↦ (μᵣ W.obj.toFunctor m.1 d.1, μᵣ W'.obj.toFunctor m.2 d.2))
      Z.obj.toFunctor (μₗ Z.obj.toFunctor) (μᵣ Z.obj.toFunctor))
    {η : U ⟶ W} {η' : U' ⟶ W'} {ζ : V ⟶ Z}
    (hζ : ∀ x : M.Obj × M'.Obj, ζ.hom.toNatTrans.app (G.obj x) ≫ T'.iso.hom.app x =
      T.iso.hom.app x ≫ G₂.map (η.hom.toNatTrans.app x.1 ×ₘ η'.hom.toNatTrans.app x.2))
    {i j : Fin 2} (h : i ≤ j) (X : (edge A B M).Cell i j h) (Y : (edge A' B' M').Cell i j h) :
    ((edgeProductHom FA hFA FB hFB hG Φ hG₂ Ψ T).iso h X Y).hom ≫
        ((edgeIcon ζ).app i j h).app ((edgeProduct FA hFA FB hFB hG Φ).obj h X Y) =
      (edgeProduct FA hFA FB hFB hG₂ Ψ).map h (((edgeIcon η).app i j h).app X)
          (((edgeIcon η').app i j h).app Y) ≫
        ((edgeProductHom FA hFA FB hFB hG Φ hG₂ Ψ T').iso h X Y).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · change A.Obj at X; change A'.Obj at Y
    change 𝟙 _ ≫ 𝟙 _ = bimap (Functor.curry.obj FA) (𝟙 X) (𝟙 Y) ≫ 𝟙 _
    simp
  · change M.Obj at X; change M'.Obj at Y
    change T.iso.inv.app (X, Y) ≫ ζ.hom.toNatTrans.app (G.obj (X, Y)) =
      bimap (Functor.curry.obj G₂) (η.hom.toNatTrans.app X) (η'.hom.toNatTrans.app Y) ≫
        T'.iso.inv.app (X, Y)
    rw [bimap_curry, ← cancel_epi (T.iso.hom.app (X, Y)), ← cancel_mono (T'.iso.hom.app (X, Y))]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, hζ]
    simp
  · change B.Obj at X; change B'.Obj at Y
    change 𝟙 _ ≫ 𝟙 _ = bimap (Functor.curry.obj FB) (𝟙 X) (𝟙 Y) ≫ 𝟙 _
    simp

end Collage

namespace TensorCatProduct

variable {C C' P : Canon.TensorCat.{u, u, u + 1} k} (e : TensorCatProduct C C' P)

/-- The product of the collages of tensor categories. -/
def collageProduct :
    CollageProduct (TensorCat.collage C) (TensorCat.collage C') (TensorCat.collage P) :=
  Collage.pointProduct (codedBox e) (isDeligneKellyProduct_codedBox e).isCocontinuousBilinear

/-- The product of the collages is a Deligne–Kelly product on cells. -/
theorem isDeligneKellyProduct_collageProduct (i j : Fin 1) (h : i ≤ j) :
    IsDeligneKellyProduct k ((collageProduct e).functor i j h) :=
  isDeligneKellyProduct_codedBox e

end TensorCatProduct

namespace BimoduleProduct

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M : Canon.TensorCatBimodule C D} {M' : Canon.TensorCatBimodule C' D'}
  {R : Canon.TensorCatBimodule P Q}
  (e : BimoduleProduct eC eD M M' R)

/-- The product of the collages of bimodule categories. -/
def collageProduct :
    CollageProduct (TensorCatBimodule.collage M) (TensorCatBimodule.collage M')
      (TensorCatBimodule.collage R) :=
  Collage.edgeProduct (TensorCatProduct.codedBox eC)
    (TensorCatProduct.isDeligneKellyProduct_codedBox eC).isCocontinuousBilinear
    (TensorCatProduct.codedBox eD)
    (TensorCatProduct.isDeligneKellyProduct_codedBox eD).isCocontinuousBilinear
    e.isDeligneKellyProduct_codedBox.isCocontinuousBilinear e.codedActionMap

/-- The product of the collages is a Deligne–Kelly product on cells. -/
theorem isDeligneKellyProduct_collageProduct (i j : Fin 2) (h : i ≤ j) :
    IsDeligneKellyProduct k (e.collageProduct.functor i j h) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [TensorCatProduct.isDeligneKellyProduct_codedBox eC, e.isDeligneKellyProduct_codedBox,
    TensorCatProduct.isDeligneKellyProduct_codedBox eD]

/-- The product of the collages begins at that of the sources. -/
theorem collageProduct_source :
    HEq (e.collageProduct.restrict (SimplexCategory.δ (n := 0) 1).toOrderHom)
      (TensorCatProduct.collageProduct eC) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact heq_of_eq (Collage.edgeProduct_source _ _ _ _ _ e.codedActionMap)

/-- The product of the collages ends at that of the targets. -/
theorem collageProduct_target :
    HEq (e.collageProduct.restrict (SimplexCategory.δ (n := 0) 0).toOrderHom)
      (TensorCatProduct.collageProduct eD) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact heq_of_eq (Collage.edgeProduct_target _ _ _ _ _ e.codedActionMap)

end BimoduleProduct

namespace FunctorProduct

open TensorCatBimodule (collageMap)

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M N : Canon.TensorCatBimodule C D} {M' N' : Canon.TensorCatBimodule C' D'}
  {R S : Canon.TensorCatBimodule P Q}
  {eM : BimoduleProduct eC eD M M' R} {eN : BimoduleProduct eC eD N N' S}
  {F G : BimHom k C.carrier D.carrier M.carrier N.carrier}
  {F' G' : BimHom k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H K : BimHom k P.carrier Q.carrier R.carrier S.carrier}
  (h : FunctorProduct eM eN F.obj F'.obj H.obj)
  (h' : FunctorProduct eM eN G.obj G'.obj K.obj)

/-- The comparisons of products along the morphisms of collages of bimodule functors. -/
def collageProductHom :
    CollageProductHom eM.collageProduct eN.collageProduct ((collageMap M N).obj F)
      ((collageMap M' N').obj F') ((collageMap R S).obj H) :=
  Collage.edgeProductHom (TensorCatProduct.codedBox eC) _ (TensorCatProduct.codedBox eD) _ _
    eM.codedActionMap _ eN.codedActionMap h.codedSquare

/-- The comparisons are identities at the source. -/
theorem collageProductHom_source (X : (TensorCat.code C).Obj) (Y : (TensorCat.code C').Obj) :
    h.collageProductHom.iso (i := 0) (j := 0) le_rfl X Y = Iso.refl _ :=
  rfl

/-- The comparisons are identities at the target. -/
theorem collageProductHom_target (X : (TensorCat.code D).Obj) (Y : (TensorCat.code D').Obj) :
    h.collageProductHom.iso (i := 1) (j := 1) le_rfl X Y = Iso.refl _ :=
  rfl

/-- A product of bimodule transformations gives icons commuting with the comparisons. -/
theorem collageProductHom_iso_comm {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}
    (hζ : h.IsExternalTransformation h' η.hom η'.hom ζ.hom) {i j : Fin 2} (l : i ≤ j)
    (X : (TensorCatBimodule.collage M).Cell i j l)
    (Y : (TensorCatBimodule.collage M').Cell i j l) :
    (h.collageProductHom.iso l X Y).hom ≫
        (((collageMap R S).map ζ).app i j l).app (eM.collageProduct.obj l X Y) =
      eN.collageProduct.map l ((((collageMap M N).map η).app i j l).app X)
          ((((collageMap M' N').map η').app i j l).app Y) ≫
        (h'.collageProductHom.iso l X Y).hom :=
  Collage.edgeProductHom_iso_comm (TensorCatProduct.codedBox eC)
    (TensorCatProduct.isDeligneKellyProduct_codedBox eC).isCocontinuousBilinear
    (TensorCatProduct.codedBox eD)
    (TensorCatProduct.isDeligneKellyProduct_codedBox eD).isCocontinuousBilinear
    eM.isDeligneKellyProduct_codedBox.isCocontinuousBilinear eM.codedActionMap
    eN.isDeligneKellyProduct_codedBox.isCocontinuousBilinear eN.codedActionMap h.codedSquare
    h'.codedSquare (codedSquare_comm h h' hζ) l X Y

end FunctorProduct

end BraidedDualizability.TensModel

end
