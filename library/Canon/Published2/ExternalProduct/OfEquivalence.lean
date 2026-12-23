/-
The Deligne tensor product of bimodule categories along equivalences of the factors.
-/
import Canon.Lemmas.Links2.ExternalProduct.Map
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.TensorCat.BimoduleFunctor

/-!
# The Deligne tensor product and equivalences of the factors

The Deligne tensor product of finite bimodule categories depends on its factors only up to
equivalence.

## Main definitions

* `Published2.ExternalProduct.ofEquivalence`: the presentation of `M ⊠ N` as `M' ⊠ N'`, for
  equivalent factors.
-/

namespace Published2.ExternalProduct

open CategoryTheory MonoidalCategory TensorCat
open Functor.LeftLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear Functor.RightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- The Deligne tensor product along **equivalences of the factors**: if `X` presents the bimodule
category `P` as `M ⊠ N`, by the functor `(m, n) ↦ m ⊠ n`, and the bimodule functors `F : M' → M` and
`G : N' → N` are equivalences, then `(m, n) ↦ F m ⊠ G n` presents `P` as `M' ⊠ N'`. The actions are
compared through `F (a₁ m) ⊠ G (a₂ n) ≅ a₁ F m ⊠ a₂ G n ≅ (a₁ ⊠ a₂) (F m ⊠ G n)`.

See more: dsps-dualizable-tensor-categories p.42 -/
def ofEquivalence (X : FinBimodCat.ExternalProduct M N TA TB P)
    (F : BimoduleFunctor k A₁.carrier B₁.carrier M'.carrier M.carrier) [F.toFunctor.IsEquivalence]
    (G : BimoduleFunctor k A₂.carrier B₂.carrier N'.carrier N.carrier) [G.toFunctor.IsEquivalence] :
    FinBimodCat.ExternalProduct M' N' TA TB P where
  functor := F.toFunctor ⋙ X.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G.toFunctor
  isDeligneTensorProduct := X.isDeligneTensorProduct.precomp_of_isEquivalence
    F.toFunctor F.isRightExactLinear G.toFunctor G.isRightExactLinear
  leftIso a₁ a₂ m n :=
    (Functor.uncurry.obj X.functor).mapIso
      (Iso.prod (μₗIso F.toFunctor a₁ m).symm (μₗIso G.toFunctor a₂ n).symm) ≪≫
      X.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)
  rightIso m n b₁ b₂ :=
    (Functor.uncurry.obj X.functor).mapIso
      (Iso.prod (μᵣIso F.toFunctor m b₁).symm (μᵣIso G.toFunctor n b₂).symm) ≪≫
      X.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g h := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change map₂ X (F.toFunctor.map (f₁ ⊙ₗₘ g)) (G.toFunctor.map (f₂ ⊙ₗₘ h)) ≫
      map₂ X (δₗ F.toFunctor a₁' m') (δₗ G.toFunctor a₂' n') ≫ _ =
      (map₂ X (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) ≫ _) ≫
        (_ ⊙ₗₘ map₂ X (F.toFunctor.map g) (G.toFunctor.map h))
    rw [Category.assoc, ← map₂_leftIso, map₂_comp_assoc, map₂_comp_assoc]
    congr 2
    · simp [MonoidalLeftAction.actionHom_def]
    · simp [MonoidalLeftAction.actionHom_def]
  rightIso_naturality {m m' n n' b₁ b₁' b₂ b₂'} g h f₁ f₂ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change map₂ X (F.toFunctor.map (g ⊙ᵣₘ f₁)) (G.toFunctor.map (h ⊙ᵣₘ f₂)) ≫
      map₂ X (δᵣ F.toFunctor m' b₁') (δᵣ G.toFunctor n' b₂') ≫ _ =
      (map₂ X (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫ _) ≫
        (map₂ X (F.toFunctor.map g) (G.toFunctor.map h) ⊙ᵣₘ _)
    rw [Category.assoc, ← map₂_rightIso, map₂_comp_assoc, map₂_comp_assoc]
    congr 2
    · simp [MonoidalRightAction.actionHom_def]
    · simp [MonoidalRightAction.actionHom_def]
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    have h := (Category.assoc _ _ _).trans
      (X.leftIso_associativity a₁ a₁' a₂ a₂' (F.toFunctor.obj m) (G.toFunctor.obj n))
    change map₂ X _ _ ≫ _ = _ at h
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((congrArg (map₂ X (δₗ F.toFunctor _ m) (δₗ G.toFunctor _ n) ≫ ·) h).trans
        (Category.assoc _ _ _).symm))
    change map₂ X (F.toFunctor.map _) (G.toFunctor.map _) ≫
      (map₂ X (δₗ F.toFunctor a₁ _) (δₗ G.toFunctor a₂ _) ≫ _) ≫
        (_ ⊴ₗ (map₂ X (δₗ F.toFunctor a₁' m) (δₗ G.toFunctor a₂' n) ≫ _)) = _
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← map₂_whisker_leftIso_assoc, map₂_comp_assoc, map₂_comp_assoc, map₂_comp_assoc,
      δₗ_associativity, δₗ_associativity, Category.assoc, Category.assoc]
  leftIso_unitality m n := by
    have h := X.leftIso_unitality (F.toFunctor.obj m) (G.toFunctor.obj n)
    change _ = map₂ X _ _ at h
    refine (Category.assoc _ _ _).trans
      ((congrArg (map₂ X (δₗ F.toFunctor _ m) (δₗ G.toFunctor _ n) ≫ ·) h).trans ?_)
    rw [map₂_comp, δₗ_unitality_hom, δₗ_unitality_hom]
    rfl
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    have h := (Category.assoc _ _ _).trans
      (X.rightIso_associativity (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₁' b₂ b₂')
    change map₂ X _ _ ≫ _ = _ at h
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((congrArg (map₂ X (δᵣ F.toFunctor m _) (δᵣ G.toFunctor n _) ≫ ·) h).trans
        (Category.assoc _ _ _).symm))
    change map₂ X (F.toFunctor.map _) (G.toFunctor.map _) ≫
      (map₂ X (δᵣ F.toFunctor _ b₁') (δᵣ G.toFunctor _ b₂') ≫ _) ≫
        ((map₂ X (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫ _) ⊵ᵣ _) = _
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← map₂_whisker_rightIso_assoc, map₂_comp_assoc, map₂_comp_assoc, map₂_comp_assoc,
      δᵣ_associativity, δᵣ_associativity, Category.assoc, Category.assoc]
  rightIso_unitality m n := by
    have h := X.rightIso_unitality (F.toFunctor.obj m) (G.toFunctor.obj n)
    change _ = map₂ X _ _ at h
    refine (Category.assoc _ _ _).trans
      ((congrArg (map₂ X (δᵣ F.toFunctor m _) (δᵣ G.toFunctor n _) ≫ ·) h).trans ?_)
    rw [map₂_comp, δᵣ_unitality_hom, δᵣ_unitality_hom]
    rfl
  middle a₁ a₂ m n b₁ b₂ := by
    have h := (Category.assoc _ _ _).trans
      (X.middle a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂)
    change map₂ X _ _ ≫ _ = _ at h
    refine (Category.assoc _ _ _).symm.trans ?_
    change map₂ X (F.toFunctor.map _) (G.toFunctor.map _) ≫
      (map₂ X (δₗ F.toFunctor a₁ _) (δₗ G.toFunctor a₂ _) ≫ _) ≫
        (_ ⊴ₗ (map₂ X (δᵣ F.toFunctor m b₁) (δᵣ G.toFunctor n b₂) ≫ _)) =
      (map₂ X (δᵣ F.toFunctor _ b₁) (δᵣ G.toFunctor _ b₂) ≫ _) ≫
        ((map₂ X (δₗ F.toFunctor a₁ m) (δₗ G.toFunctor a₂ n) ≫ _) ⊵ᵣ _) ≫ _
    simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [← map₂_whisker_leftIso_assoc, ← map₂_whisker_rightIso_assoc, map₂_comp_assoc,
      map₂_comp_assoc, map₂_comp_assoc, Category.assoc, Category.assoc, F.middle, G.middle,
      ← Category.assoc (δᵣ F.toFunctor _ b₁), ← Category.assoc (δᵣ G.toFunctor _ b₂),
      ← map₂_comp_assoc]
    exact congrArg (map₂ X _ _ ≫ ·) h

end Published2.ExternalProduct
