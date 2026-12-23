/-
Flips of bimodule categories: an action moved to the other side, for the reversed tensor product.
-/
import Canon.Lemmas.PrTensor.BimoduleProdAction
import Canon.Lemmas.PrTensor.PrComparison
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Flips of bimodule categories

Let `M` be a bimodule category, with a left action of `C` and a right action of `D`. As a bimodule
over two rings is a one-sided module over the product of one ring with the opposite of the other,
so `M` is a one-sided module category in two ways, and a bimodule category with its sides exchanged.

* `Published3.flipToLeft C D M`: the right action is moved to the left, so that `C × Dᴹᵒᵖ` acts on
  `M` from the left.
* `Published3.flipToRight C D M`: the left action is moved to the right, so that `Cᴹᵒᵖ × D` acts on
  `M` from the right.
* `Published3.flipBoth C D M`: both actions are moved, `Dᴹᵒᵖ` acts from the left and `Cᴹᵒᵖ` from
  the right.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

section OneSided

attribute [local instance] PrTensorLemmas.bimoduleActionOfBimoduleCategory

/-- The flip of the right action of a `C`–`D`-bimodule category `M` to the left: a left action on
`M` of the product of `C` with the monoidal opposite of `D`. The pair of `c` and `d` takes `m` to
`(c ⊙ₗ m) ⊙ᵣ d`. The associator of the new action is composed of the associators of the two actions
and of the middle associator of `M`, its unitor of the two unitors.

See more: dsps-dualizable-tensor-categories p.47
See more: egno-tensor-categories p.153
Convention: for linear categories the sources let the Deligne product `C ⊠ D^op` act; this is its action on the objects `c ⊠ d`, written for arbitrary monoidal categories, and `Published3.LeftFlip` passes to the product. -/
@[instance_reducible]
def flipToLeft : MonoidalLeftAction (C × Dᴹᵒᵖ) M where
  actionObj x m := (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop
  actionHomLeft f m := (f.1 ⊵ₗ m) ⊙ᵣₘ f.2.unmop
  actionHomRight x _ _ g := (x.1 ⊴ₗ g) ⊵ᵣ x.2.unmop
  actionHom f g := (f.1 ⊙ₗₘ g) ⊙ᵣₘ f.2.unmop
  actionAssocIso x y m := αᵣ ((x.1 ⊗ y.1) ⊙ₗ m) y.2.unmop x.2.unmop ≪≫
    (MonoidalRightAction.actionRight M x.2.unmop).mapIso
      ((MonoidalRightAction.actionRight M y.2.unmop).mapIso (αₗ x.1 y.1 m) ≪≫
        BimoduleCategory.middleAssocIso x.1 (y.1 ⊙ₗ m) y.2.unmop)
  actionUnitIso m := ρᵣ (𝟙_ C ⊙ₗ m) ≪≫ λₗ m
  actionHom_def f g := PrTensorLemmas.prodMop_actionHom_def f.1 f.2.unmop g
  actionHomRight_id x m := by simp
  id_actionHomLeft x m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality f g h :=
    PrTensorLemmas.prodMopAssoc_naturality f.1 g.1 f.2.unmop g.2.unmop h
  actionUnitIso_hom_naturality f := PrTensorLemmas.prodMop_unit_naturality f
  whiskerLeft_actionHomLeft x _ _ f m :=
    PrTensorLemmas.prodMop_whiskerLeft x.1 x.2.unmop f.1 f.2.unmop m
  whiskerRight_actionHomLeft y f m :=
    PrTensorLemmas.prodMop_whiskerRight y.1 y.2.unmop f.1 f.2.unmop m
  associator_actionHom x y z m :=
    PrTensorLemmas.prodMop_pentagon x.1 y.1 z.1 x.2.unmop y.2.unmop z.2.unmop m
  leftUnitor_actionHom x m := PrTensorLemmas.prodMop_leftUnitor x.1 x.2.unmop m
  rightUnitor_actionHom x m := PrTensorLemmas.prodMop_rightUnitor x.1 x.2.unmop m

/-- The flip of the left action of a `C`–`D`-bimodule category `M` to the right: a right action on
`M` of the product of the monoidal opposite of `C` with `D`. The pair of `c` and `d` takes `m` to
`(c ⊙ₗ m) ⊙ᵣ d`. The associator of the new action is composed of the associators of the two actions
and of the middle associator of `M`, its unitor of the two unitors.

See more: dsps-dualizable-tensor-categories p.47
Convention: for linear categories the source lets the product `C^op ⊠ D` act; this is its action on the objects `c ⊠ d`, written for arbitrary monoidal categories, and `Published3.RightFlip` passes to the product. -/
@[instance_reducible]
def flipToRight : MonoidalRightAction (Cᴹᵒᵖ × D) M where
  actionObj m x := (x.1.unmop ⊙ₗ m) ⊙ᵣ x.2
  actionHomLeft g x := (x.1.unmop ⊴ₗ g) ⊵ᵣ x.2
  actionHomRight m _ _ f := (f.1.unmop ⊵ₗ m) ⊙ᵣₘ f.2
  actionHom g f := (f.1.unmop ⊙ₗₘ g) ⊙ᵣₘ f.2
  actionAssocIso m x y := αᵣ ((y.1.unmop ⊗ x.1.unmop) ⊙ₗ m) x.2 y.2 ≪≫
    (MonoidalRightAction.actionRight M y.2).mapIso
      ((MonoidalRightAction.actionRight M x.2).mapIso (αₗ y.1.unmop x.1.unmop m) ≪≫
        BimoduleCategory.middleAssocIso y.1.unmop (x.1.unmop ⊙ₗ m) x.2)
  actionUnitIso m := ρᵣ (𝟙_ C ⊙ₗ m) ≪≫ λₗ m
  actionHom_def g f := by
    rw [MonoidalLeftAction.actionHom_def', ← MonoidalRightAction.actionHom_id,
      ← MonoidalRightAction.actionHom_comp, Category.id_comp]
  actionHomRight_id x m := by simp
  id_actionHomLeft x m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality g f h :=
    PrTensorLemmas.prodMopAssoc_naturality h.1.unmop f.1.unmop h.2 f.2 g
  actionUnitIso_hom_naturality f := PrTensorLemmas.prodMop_unit_naturality f
  actionHomRight_whiskerRight f x m :=
    PrTensorLemmas.prodMop_whiskerLeft x.1.unmop x.2 f.1.unmop f.2 m
  whiskerRight_actionHomLeft x _ _ f m :=
    PrTensorLemmas.prodMop_whiskerRight x.1.unmop x.2 f.1.unmop f.2 m
  actionHom_associator x y z m := by
    have h := PrTensorLemmas.prodMop_pentagon z.1.unmop y.1.unmop x.1.unmop z.2 y.2 x.2 m
    have e : (((α_ z.1.unmop y.1.unmop x.1.unmop).inv ⊵ₗ m) ⊙ᵣₘ (α_ x.2 y.2 z.2).hom) ≫
        (((α_ z.1.unmop y.1.unmop x.1.unmop).hom ⊵ₗ m) ⊙ᵣₘ (α_ x.2 y.2 z.2).inv) = 𝟙 _ := by
      rw [← MonoidalRightAction.actionHom_comp, MonoidalLeftAction.inv_hom_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft]
    exact (congrArg (_ ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) e).trans (Category.id_comp _)))
  actionHom_leftUnitor x m := PrTensorLemmas.prodMop_rightUnitor x.1.unmop x.2 m
  actionHom_rightUnitor x m := PrTensorLemmas.prodMop_leftUnitor x.1.unmop x.2 m

end OneSided

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

/-- The flip of both actions of a `C`–`D`-bimodule category `M`: the bimodule category `M` with the
left action `d ⊙ₗ m = m ⊙ᵣ d` of the monoidal opposite of `D` and the right action
`m ⊙ᵣ c = c ⊙ₗ m` of the monoidal opposite of `C`. Its middle associator is the inverse of that of
`M`.

See more: dsps-dualizable-tensor-categories p.47 -/
@[instance_reducible]
def flipBoth : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M where
  middleAssocIso d m c := (BimoduleCategory.middleAssocIso c.unmop m d.unmop).symm
  middleAssocIso_hom_naturality f g h := by
    have e := BimoduleCategory.middleAssocIso_hom_naturality h.unmop g f.unmop
    exact (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 e.symm).trans (Category.assoc _ _ _).symm)
  pentagon_left d d' m c := BimoduleCategory.pentagon_right_inv c.unmop m d'.unmop d.unmop
  pentagon_right d m c c' := by
    change (BimoduleCategory.middleAssocIso (c'.unmop ⊗ c.unmop) m d.unmop).inv ≫
        (αₗ c'.unmop c.unmop m).hom ⊵ᵣ d.unmop =
      (αₗ c'.unmop c.unmop (m ⊙ᵣ d.unmop)).hom ≫
        c'.unmop ⊴ₗ (BimoduleCategory.middleAssocIso c.unmop m d.unmop).inv ≫
          (BimoduleCategory.middleAssocIso c'.unmop (c.unmop ⊙ₗ m) d.unmop).inv
    rw [← Iso.inv_comp_eq, ← BimoduleCategory.pentagon_left_inv_assoc,
      MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]
  triangle_left m c := by
    change (BimoduleCategory.middleAssocIso c.unmop m (𝟙_ D)).inv ≫ (ρᵣ (c.unmop ⊙ₗ m)).hom =
      c.unmop ⊴ₗ (ρᵣ m).hom
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
  triangle_right d m := by
    change (BimoduleCategory.middleAssocIso (𝟙_ C) m d.unmop).inv ≫ (λₗ m).hom ⊵ᵣ d.unmop =
      (λₗ (m ⊙ᵣ d.unmop)).hom
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]

end Published3
