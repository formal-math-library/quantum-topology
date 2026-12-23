/-
Bimodule categories and bimodule functors restricted along tensor functors.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Restriction of bimodule categories

Tensor functors `F : A → C` and `G : B → D` turn a `(C, D)`-bimodule category into an
`(A, B)`-bimodule category: an object of `A` acts as its image in `C`, and an object of `B` as its
image in `D`.

## Main definitions

* `Published3.restrictBimodule F hF G hG M`: the bimodule category `M` restricted along `F` and `G`.
* `Published3.restrictBimoduleFunctor F hF G hG M N`: the restriction of bimodule functors from `M`
  to `N` and of their transformations.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear Functor.LeftLinear Functor.RightLinear
open scoped MonoidalLeftAction MonoidalRightAction

section Linear

variable {A C M N : Type*} [Category* A] [MonoidalCategory A] [Category* C] [MonoidalCategory C]
  [Category* M] [Category* N] (F : A ⥤ C) [F.Monoidal]

attribute [local instance] endofunctorMonoidalCategory

/-- A functor that is linear from the left over `C` is so over `A`, which acts through `F`. -/
abbrev restrictLeftLinear [MonoidalLeftAction C M] [MonoidalLeftAction C N] (Φ : M ⥤ N)
    [Φ.LeftLinear C] :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (F ⋙ MonoidalLeftAction.curriedActionMop C M)
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (F ⋙ MonoidalLeftAction.curriedActionMop C N)
    Φ.LeftLinear A :=
  letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (F ⋙ MonoidalLeftAction.curriedActionMop C M)
  letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (F ⋙ MonoidalLeftAction.curriedActionMop C N)
  { μₗ a m := μₗ Φ (F.obj a) m
    δₗ a m := δₗ Φ (F.obj a) m
    μₗ_naturality_left f m := μₗ_naturality_left Φ (F.map f) m
    μₗ_naturality_right a _ _ f := μₗ_naturality_right Φ (F.obj a) f
    μₗ_associativity a a' m := by
      change μₗ Φ (F.obj (a ⊗ a')) m ≫
          Φ.map (δ F a a' ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj a') m).hom) =
        (δ F a a' ⊵ₗ Φ.obj m ≫ (αₗ (F.obj a) (F.obj a') (Φ.obj m)).hom) ≫
          F.obj a ⊴ₗ μₗ Φ (F.obj a') m ≫ μₗ Φ (F.obj a) (F.obj a' ⊙ₗ m)
      rw [Functor.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
    μₗ_unitality m := by
      change η F ⊵ₗ Φ.obj m ≫ (λₗ[C] (Φ.obj m)).hom =
        μₗ Φ (F.obj (𝟙_ A)) m ≫ Φ.map (η F ⊵ₗ m ≫ (λₗ[C] m).hom)
      rw [Functor.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
    δₗ_naturality_left f m := δₗ_naturality_left Φ (F.map f) m
    δₗ_naturality_right a _ _ f := δₗ_naturality_right Φ (F.obj a) f
    δₗ_associativity a a' m := by
      change δₗ Φ (F.obj (a ⊗ a')) m ≫ δ F a a' ⊵ₗ Φ.obj m ≫
          (αₗ (F.obj a) (F.obj a') (Φ.obj m)).hom =
        Φ.map (δ F a a' ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj a') m).hom) ≫
          δₗ Φ (F.obj a) (F.obj a' ⊙ₗ m) ≫ F.obj a ⊴ₗ δₗ Φ (F.obj a') m
      rw [Functor.map_comp, Category.assoc, ← δₗ_naturality_left_assoc, δₗ_associativity]
    δₗ_unitality_inv m := by
      change (λₗ[C] (Φ.obj m)).inv ≫ ε F ⊵ₗ Φ.obj m =
        Φ.map ((λₗ[C] m).inv ≫ ε F ⊵ₗ m) ≫ δₗ Φ (F.obj (𝟙_ A)) m
      rw [Functor.map_comp, Category.assoc, δₗ_naturality_left, ← δₗ_unitality_inv_assoc]
    μₗ_comp_δₗ a m := μₗ_comp_δₗ Φ (F.obj a) m
    δₗ_comp_μₗ a m := δₗ_comp_μₗ Φ (F.obj a) m }

/-- A functor that is linear from the right over `C` is so over `A`, which acts through `F`. -/
abbrev restrictRightLinear [MonoidalRightAction C M] [MonoidalRightAction C N] (Φ : M ⥤ N)
    [Φ.RightLinear C] :
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (F ⋙ MonoidalRightAction.curriedAction C M)
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (F ⋙ MonoidalRightAction.curriedAction C N)
    Φ.RightLinear A :=
  letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ MonoidalRightAction.curriedAction C M)
  letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ MonoidalRightAction.curriedAction C N)
  { μᵣ m a := μᵣ Φ m (F.obj a)
    δᵣ m a := δᵣ Φ m (F.obj a)
    μᵣ_naturality_left f a := μᵣ_naturality_left Φ f (F.obj a)
    μᵣ_naturality_right m _ _ f := μᵣ_naturality_right Φ m (F.map f)
    μᵣ_associativity m a a' := by
      change μᵣ Φ m (F.obj (a ⊗ a')) ≫
          Φ.map (m ⊴ᵣ δ F a a' ≫ (αᵣ m (F.obj a) (F.obj a')).hom) =
        (Φ.obj m ⊴ᵣ δ F a a' ≫ (αᵣ (Φ.obj m) (F.obj a) (F.obj a')).hom) ≫
          μᵣ Φ m (F.obj a) ⊵ᵣ F.obj a' ≫ μᵣ Φ (m ⊙ᵣ F.obj a) (F.obj a')
      rw [Functor.map_comp, ← μᵣ_naturality_right_assoc, μᵣ_associativity, Category.assoc]
    μᵣ_unitality m := by
      change Φ.obj m ⊴ᵣ η F ≫ (ρᵣ[C] (Φ.obj m)).hom =
        μᵣ Φ m (F.obj (𝟙_ A)) ≫ Φ.map (m ⊴ᵣ η F ≫ (ρᵣ[C] m).hom)
      rw [Functor.map_comp, ← μᵣ_naturality_right_assoc, ← μᵣ_unitality]
    δᵣ_naturality_left f a := δᵣ_naturality_left Φ f (F.obj a)
    δᵣ_naturality_right m _ _ f := δᵣ_naturality_right Φ m (F.map f)
    δᵣ_associativity m a a' := by
      change δᵣ Φ m (F.obj (a ⊗ a')) ≫ Φ.obj m ⊴ᵣ δ F a a' ≫
          (αᵣ (Φ.obj m) (F.obj a) (F.obj a')).hom =
        Φ.map (m ⊴ᵣ δ F a a' ≫ (αᵣ m (F.obj a) (F.obj a')).hom) ≫
          δᵣ Φ (m ⊙ᵣ F.obj a) (F.obj a') ≫ δᵣ Φ m (F.obj a) ⊵ᵣ F.obj a'
      rw [Functor.map_comp, Category.assoc, ← δᵣ_naturality_right_assoc, δᵣ_associativity]
    δᵣ_unitality_inv m := by
      change (ρᵣ[C] (Φ.obj m)).inv ≫ Φ.obj m ⊴ᵣ ε F =
        Φ.map ((ρᵣ[C] m).inv ≫ m ⊴ᵣ ε F) ≫ δᵣ Φ m (F.obj (𝟙_ A))
      rw [Functor.map_comp, Category.assoc, δᵣ_naturality_right, ← δᵣ_unitality_inv_assoc]
    μᵣ_comp_δᵣ m a := μᵣ_comp_δᵣ Φ m (F.obj a)
    δᵣ_comp_μᵣ m a := δᵣ_comp_μᵣ Φ m (F.obj a) }

end Linear

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  (F : A.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
  (G : B.carrier ⥤ D.carrier) [G.Monoidal] (hG : IsRightExactLinear k G)

attribute [local instance] endofunctorMonoidalCategory in
/-- The **restriction of a bimodule category** `M` over finite tensor categories `C` and `D` along
right exact linear monoidal functors `F : A → C` and `G : B → D`: the category `M` with the actions
`a ⊙ m = F a ⊙ m` and `m ⊙ b = m ⊙ G b`.

See more: egno-tensor-categories p.187
Convention: the source restricts a module category along one tensor functor; here the actions on both sides of a bimodule category are restricted, and `F` and `G` need only be right exact. -/
def restrictBimodule (M : FinBimodCat k C D) : FinBimodCat k A B where
  carrier := M.carrier
  leftAction := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (F ⋙ MonoidalLeftAction.curriedActionMop C.carrier M.carrier)
  rightAction := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (G ⋙ MonoidalRightAction.curriedAction D.carrier M.carrier)
  bimodule :=
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (F ⋙ MonoidalLeftAction.curriedActionMop C.carrier M.carrier)
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (G ⋙ MonoidalRightAction.curriedAction D.carrier M.carrier)
    { middleAssocIso a m b := BimoduleCategory.middleAssocIso (F.obj a) m (G.obj b)
      middleAssocIso_hom_naturality f g h := by
        have e := BimoduleCategory.middleAssocIso_hom_naturality (F.map f) g (G.map h)
        simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] at e
        exact e
      pentagon_left a a' m b := by
        change (δ F a a' ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj a') m).hom) ⊵ᵣ G.obj b ≫ _ ≫ _ =
          _ ≫ δ F a a' ⊵ₗ (m ⊙ᵣ G.obj b) ≫ (αₗ (F.obj a) (F.obj a') (m ⊙ᵣ G.obj b)).hom
        rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
          ← reassoc_of% (BimoduleCategory.actionHomLeft_middleAssocIso_hom (δ F a a') m (G.obj b)),
          ← BimoduleCategory.pentagon_left]
        rfl
      pentagon_right a m b b' := by
        change _ ≫ F.obj a ⊴ₗ (m ⊴ᵣ δ G b b' ≫ (αᵣ m (G.obj b) (G.obj b')).hom) =
          ((F.obj a ⊙ₗ m) ⊴ᵣ δ G b b' ≫ (αᵣ (F.obj a ⊙ₗ m) (G.obj b) (G.obj b')).hom) ≫ _ ≫ _
        rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          ← reassoc_of% (BimoduleCategory.actionHomRight_middleAssocIso_hom (F.obj a) m (δ G b b')),
          BimoduleCategory.pentagon_right]
        rfl
      triangle_left m b := by
        change _ ≫ η F ⊵ₗ (m ⊙ᵣ G.obj b) ≫ (λₗ (m ⊙ᵣ G.obj b)).hom =
          (η F ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ G.obj b
        rw [MonoidalRightAction.comp_actionHomLeft, ← BimoduleCategory.triangle_left,
          reassoc_of% (BimoduleCategory.actionHomLeft_middleAssocIso_hom (η F) m (G.obj b))]
      triangle_right a m := by
        change _ ≫ F.obj a ⊴ₗ (m ⊴ᵣ η G ≫ (ρᵣ m).hom) =
          (F.obj a ⊙ₗ m) ⊴ᵣ η G ≫ (ρᵣ (F.obj a ⊙ₗ m)).hom
        rw [MonoidalLeftAction.actionHomRight_comp, ← BimoduleCategory.triangle_right,
          reassoc_of% (BimoduleCategory.actionHomRight_middleAssocIso_hom (F.obj a) m (η G))] }
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear :=
    ⟨fun a => M.leftAction_bilinear.1 (F.obj a), fun m => hF.comp (M.leftAction_bilinear.2 m)⟩
  rightAction_bilinear :=
    ⟨fun b => M.rightAction_bilinear.1 (G.obj b), fun m => hG.comp (M.rightAction_bilinear.2 m)⟩

/-- The **restriction of bimodule functors** along `F` and `G`: a bimodule functor from `M` to `N`
over `C` and `D` is one over `A` and `B` between the restricted bimodule categories, with the same
underlying functor, and so are the transformations between such functors.

See more: egno-tensor-categories p.187
See more: standard notion (restriction of bimodule functors along tensor functors)
Convention: `F` and `G` are linear, monoidal and right exact; tensor functors are exact. -/
def restrictBimoduleFunctor (M N : FinBimodCat k C D) :
    (M ⟶ N) ⥤ (restrictBimodule F hF G hG M ⟶ restrictBimodule F hF G hG N) where
  obj Φ :=
    { toFunctor := Φ.toFunctor
      leftLinear := restrictLeftLinear F Φ.toFunctor
      rightLinear := restrictRightLinear G Φ.toFunctor
      isRightExactLinear := Φ.isRightExactLinear
      middle a m b := Φ.middle (F.obj a) m (G.obj b) }
  map η := ⟨η.1, fun a m => η.2.1 (F.obj a) m, fun m b => η.2.2 m (G.obj b)⟩

end Published3
