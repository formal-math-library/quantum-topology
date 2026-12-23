import Canon.PrTensor.Presentation.Proofs.Model.BimHom
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdge
import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon

/-!
# Morphisms between collages of presentable bimodule categories

A cocontinuous bimodule functor between coded bimodule categories gives a morphism of their collages
on an edge which is the identity at both vertices, and a transformation gives an icon.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Simplicial

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {A B : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N R : PrCode k} [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction A.Obj N.Obj] [MonoidalRightAction B.Obj N.Obj]
  [BimoduleCategory k A.Obj B.Obj N.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction B.Obj R.Obj]
  [BimoduleCategory k A.Obj B.Obj R.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj R.Obj]

namespace Collage

/-- The functors of the morphism of collages of a bimodule functor. -/
def edgeMapApp (F : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj) : ∀ i j (h : i ≤ j),
    (edgeHom A B M i j h).Obj ⥤ (edgeHom A B N i j h).Obj
  | 0, 0, _ => 𝟭 A.Obj
  | 0, 1, _ => F.toFunctor
  | 1, 1, _ => 𝟭 B.Obj
  | 1, 0, h => absurd h (by decide)

/-- The comparisons of the morphism of collages of a bimodule functor. -/
def edgeMapμ (F : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj) : ∀ {i j l : Fin 2} (h : i ≤ j)
    (h' : j ≤ l) (X : (edgeHom A B M i j h).Obj) (Y : (edgeHom A B M j l h').Obj),
    ((edgeComp A B N h h').obj ((edgeMapApp F i j h).obj X)).obj ((edgeMapApp F j l h').obj Y) ≅
      (edgeMapApp F i l (h.trans h')).obj (((edgeComp A B M h h').obj X).obj Y) :=
  fun {i j l} h h' ↦ match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun _ _ ↦ Iso.refl _
  | 0, 0, 1, _, _ => fun (c : A.Obj) (m : M.Obj) ↦ Functor.LeftLinear.μₗIso F.toFunctor c m
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 1, 1, _, _ => fun (m : M.Obj) (d : B.Obj) ↦ Functor.RightLinear.μᵣIso F.toFunctor m d
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 1, _, _ => fun _ _ ↦ Iso.refl _

/-- The morphism of collages of a bimodule functor. -/
def edgeMap (F : BimHom k A.Obj B.Obj M.Obj N.Obj) :
    CollageHom (edge A B M) (edge A B N) where
  app := edgeMapApp F.obj
  cocontinuous i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [⟨inferInstanceAs (𝟭 A.Obj).Additive, inferInstanceAs ((𝟭 A.Obj).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 A.Obj))⟩,
      F.isCocontinuousLinear,
      ⟨inferInstanceAs (𝟭 B.Obj).Additive, inferInstanceAs ((𝟭 B.Obj).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 B.Obj))⟩]
  isEquivalence i := by
    fin_cases i
    exacts [inferInstanceAs (𝟭 A.Obj).IsEquivalence, inferInstanceAs (𝟭 B.Obj).IsEquivalence]
  μ h h' := edgeMapμ F.obj h h'
  ε := fun i ↦ match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
  μ_naturality_left {i j l} h h' {X X'} f Y := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact μₗ_naturality_left F.obj.toFunctor (C := A.Obj) f Y
    · exact μᵣ_naturality_left F.obj.toFunctor (C := B.Obj) f Y
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  μ_naturality_right {i j l} h h' X {Y Y'} g := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact μₗ_naturality_right F.obj.toFunctor (C := A.Obj) X g
    · exact μᵣ_naturality_right F.obj.toFunctor X (C := B.Obj) g
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  μ_assoc {i j l p} h h' h'' X Y Z := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases p <;> (try exact absurd h'' (by decide))
    · change A.Obj at X Y Z
      change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ (𝟙 (Y ⊗ Z)) ≫ 𝟙 _
      simp
    · change A.Obj at X Y; change M.Obj at Z
      change (𝟙 (X ⊗ Y)) ⊵ₗ F.obj.toFunctor.obj Z ≫ μₗ F.obj.toFunctor (X ⊗ Y) Z ≫
          F.obj.toFunctor.map (αₗ X Y Z).hom =
        (αₗ X Y (F.obj.toFunctor.obj Z)).hom ≫ X ⊴ₗ μₗ F.obj.toFunctor Y Z ≫
          μₗ F.obj.toFunctor X (Y ⊙ₗ Z)
      simp
    · change A.Obj at X; change M.Obj at Y; change B.Obj at Z
      exact F.obj.μ_middle X Y Z
    · change M.Obj at X; change B.Obj at Y Z
      change μᵣ F.obj.toFunctor X Y ⊵ᵣ Z ≫ μᵣ F.obj.toFunctor (X ⊙ᵣ Y) Z ≫
          F.obj.toFunctor.map (αᵣ X Y Z).inv =
        (αᵣ (F.obj.toFunctor.obj X) Y Z).inv ≫ F.obj.toFunctor.obj X ⊴ᵣ (𝟙 (Y ⊗ Z)) ≫
          μᵣ F.obj.toFunctor X (Y ⊗ Z)
      simp
    · change B.Obj at X Y Z
      change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ (𝟙 (Y ⊗ Z)) ≫ 𝟙 _
      simp
  μ_lu {i j} h X := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · change A.Obj at X
      change 𝟙 (𝟙_ A.Obj) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom = (λ_ X).hom
      simp
    · change M.Obj at X
      change 𝟙 (𝟙_ A.Obj) ⊵ₗ F.obj.toFunctor.obj X ≫ μₗ F.obj.toFunctor (𝟙_ A.Obj) X ≫
        F.obj.toFunctor.map (λₗ X).hom = (λₗ (F.obj.toFunctor.obj X)).hom
      simp
    · change B.Obj at X
      change 𝟙 (𝟙_ B.Obj) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom = (λ_ X).hom
      simp
  μ_ru {i j} h X := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · change A.Obj at X
      change X ◁ 𝟙 (𝟙_ A.Obj) ≫ 𝟙 _ ≫ (ρ_ X).hom = (ρ_ X).hom
      simp
    · change M.Obj at X
      change F.obj.toFunctor.obj X ⊴ᵣ 𝟙 (𝟙_ B.Obj) ≫ μᵣ F.obj.toFunctor X (𝟙_ B.Obj) ≫
        F.obj.toFunctor.map (ρᵣ X).hom = (ρᵣ (F.obj.toFunctor.obj X)).hom
      simp
    · change B.Obj at X
      change X ◁ 𝟙 (𝟙_ B.Obj) ≫ 𝟙 _ ≫ (ρ_ X).hom = (ρ_ X).hom
      simp

/-- The morphism of a bimodule functor is the identity at the source. -/
theorem edgeMap_pullback_source (F : BimHom k A.Obj B.Obj M.Obj N.Obj) :
    (edgeMap F).pullback (SimplexCategory.const ⦋0⦌ _ 0) = CollageHom.id (point A) :=
  rfl

/-- The morphism of a bimodule functor is the identity at the target. -/
theorem edgeMap_pullback_target (F : BimHom k A.Obj B.Obj M.Obj N.Obj) :
    (edgeMap F).pullback (SimplexCategory.const ⦋0⦌ _ 1) = CollageHom.id (point B) :=
  rfl

variable {F G : BimHom k A.Obj B.Obj M.Obj N.Obj}

/-- The components of the icon of a bimodule transformation. -/
def edgeIconApp (η : F ⟶ G) : ∀ i j (h : i ≤ j), edgeMapApp F.obj i j h ⟶ edgeMapApp G.obj i j h
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => η.hom.toNatTrans
  | 1, 1, _ => 𝟙 _
  | 1, 0, h => absurd h (by decide)

/-- The icon of a bimodule transformation. -/
def edgeIcon (η : F ⟶ G) : edgeMap F ⟶ edgeMap G where
  app := edgeIconApp η
  μ_comm {i j l} h h' X Y := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · change A.Obj at X Y
      change 𝟙 _ ≫ 𝟙 _ = (𝟙 X) ▷ Y ≫ X ◁ (𝟙 Y) ≫ 𝟙 _
      simp
    · change A.Obj at X; change M.Obj at Y
      change μₗ F.obj.toFunctor X Y ≫ η.hom.toNatTrans.app (X ⊙ₗ Y) =
        𝟙 X ⊵ₗ F.obj.toFunctor.obj Y ≫ X ⊴ₗ η.hom.toNatTrans.app Y ≫ μₗ G.obj.toFunctor X Y
      simp [η.hom.left_comm]
    · change M.Obj at X; change B.Obj at Y
      change μᵣ F.obj.toFunctor X Y ≫ η.hom.toNatTrans.app (X ⊙ᵣ Y) =
        η.hom.toNatTrans.app X ⊵ᵣ Y ≫ G.obj.toFunctor.obj X ⊴ᵣ 𝟙 Y ≫ μᵣ G.obj.toFunctor X Y
      simp [η.hom.right_comm]
    · change B.Obj at X Y
      change 𝟙 _ ≫ 𝟙 _ = (𝟙 X) ▷ Y ≫ X ◁ (𝟙 Y) ≫ 𝟙 _
      simp
  ε_comm i := by
    fin_cases i
    · exact Category.id_comp _
    · exact Category.id_comp _

variable (A B M N) in
/-- Bimodule functors and their transformations as morphisms and icons of collages. -/
def edgeFunctor :
    BimHom k A.Obj B.Obj M.Obj N.Obj ⥤ CollageHom (edge A B M) (edge A B N) where
  obj := edgeMap
  map := edgeIcon
  map_id F := by
    ext i j h : 1
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  map_comp η θ := by
    ext i j h : 1
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Category.id_comp _).symm
    · rfl
    · exact (Category.id_comp _).symm

/-- The morphism of a composite is the composite of the morphisms. -/
theorem edgeMap_comp (F : BimHom k A.Obj B.Obj M.Obj N.Obj)
    (G : BimHom k A.Obj B.Obj N.Obj R.Obj) :
    edgeMap (F.comp G) = (edgeMap F).comp (edgeMap G) := by
  refine CollageHom.ext_of_comparisons ?_ (fun {i j l} h h' X Y ↦ ?_) fun i ↦ ?_
  · funext i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> refine heq_of_eq (Iso.ext ?_)
    exacts [(Category.id_comp _).symm, rfl, rfl, (Category.id_comp _).symm]
  · fin_cases i <;> exact heq_of_eq (Iso.ext (Category.id_comp _).symm)

end Collage

end BraidedDualizability.TensModel

end
