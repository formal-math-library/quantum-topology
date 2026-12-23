/-
The bimodule category of a left module category over a braided category.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Module categories over a braided category as bimodule categories

Over a braided monoidal category `C` a left module category `M` becomes a bimodule category:
`m ⊙ᵣ x = x ⊙ₗ m`, and the braiding gives the associativity constraint of this right action and
the middle associator, as modules over a commutative ring are bimodules.

* `TensorCat.braidedRightAction C M`: the right action.
* `TensorCat.braidedBimoduleCategory C M`: the bimodule category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v u v₁ u₁

section Coherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]

/-- A morphism of `C` acting inside an action, as one morphism of `C` acting. -/
theorem actionHomRight_actionHomLeft (c : C) {x y : C} (f : x ⟶ y) (m : M) :
    c ⊴ₗ (f ⊵ₗ m) = (αₗ c x m).inv ≫ (c ◁ f) ⊵ₗ m ≫ (αₗ c y m).hom := by
  simp

/-- An associator of the action inside an action, as the associator of `C` acting. -/
theorem actionHomRight_assocIso (c a b : C) (m : M) :
    c ⊴ₗ (αₗ a b m).hom = (αₗ c (a ⊗ b) m).inv ≫ (α_ c a b).inv ⊵ₗ m ≫
      (αₗ (c ⊗ a) b m).hom ≫ (αₗ c a (b ⊙ₗ m)).hom := by
  rw [← cancel_epi (αₗ c (a ⊗ b) m).hom, Iso.hom_inv_id_assoc,
    ← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
    Category.id_comp]

/-- An inverse associator of the action inside an action. -/
theorem actionHomRight_assocIso_inv (c a b : C) (m : M) :
    c ⊴ₗ (αₗ a b m).inv = (αₗ c a (b ⊙ₗ m)).inv ≫ (αₗ (c ⊗ a) b m).inv ≫
      (α_ c a b).hom ⊵ₗ m ≫ (αₗ c (a ⊗ b) m).hom := by
  rw [← cancel_epi (c ⊴ₗ (αₗ a b m).hom), ← actionHomRight_comp, Iso.hom_inv_id,
    actionHomRight_id, actionHomRight_assocIso]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, Iso.inv_hom_id,
    id_actionHomLeft, Category.id_comp]

end Coherence

section RightAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction C M]

/-- The right action `m ⊙ᵣ x = x ⊙ₗ m` of a braided monoidal category `C` on a left module
category `M`, with `m ⊙ᵣ (x ⊗ y) ≅ (m ⊙ᵣ x) ⊙ᵣ y` given by the braiding of `x` and `y`.

See more: egno-tensor-categories p.281
Convention: the braiding that exchanges `x` and `y` is `c_{x,y}`, not the inverse of `c_{y,x}`, which gives the right action of the category with the reversed braiding. -/
@[implicit_reducible]
def braidedRightAction : MonoidalRightAction C M where
  actionObj m x := x ⊙ₗ m
  actionHomRight m _ _ g := g ⊵ₗ m
  actionHomLeft f x := x ⊴ₗ f
  actionHom f g := (_ ⊴ₗ f) ≫ g ⊵ₗ _
  actionAssocIso m x y :=
    ((curriedAction C M).flip.obj m).mapIso (β_ x y) ≪≫ αₗ y x m
  actionUnitIso m := λₗ m
  actionHom_def f g := rfl
  actionHom_comp f₁ f₂ g₁ g₂ := by
    simp [action_exchange_assoc]
  actionAssocIso_hom_naturality {d₁ d₂ c₁ c₂ c₃ c₄} f g h := by
    change ((c₁ ⊗ c₃) ⊴ₗ f ≫ (g ⊗ₘ h) ⊵ₗ d₂) ≫ (β_ c₂ c₄).hom ⊵ₗ d₂ ≫ (αₗ c₄ c₂ d₂).hom =
      ((β_ c₁ c₃).hom ⊵ₗ d₁ ≫ (αₗ c₃ c₁ d₁).hom) ≫
        c₃ ⊴ₗ (c₁ ⊴ₗ f ≫ g ⊵ₗ d₂) ≫ h ⊵ₗ (c₂ ⊙ₗ d₂)
    have hα := actionAssocIso_hom_naturality (C := C) h g f
    rw [actionHom_def'] at hα
    rw [Category.assoc, ← comp_actionHomLeft_assoc, BraidedCategory.braiding_naturality,
      comp_actionHomLeft_assoc, Category.assoc, action_exchange_assoc]
    simp only [Category.assoc] at hα
    rw [hα, actionHom_def', actionHom_def']
  actionHomRight_whiskerRight {c' c''} f c d := by
    change (f ▷ c) ⊵ₗ d = ((β_ c' c).hom ⊵ₗ d ≫ (αₗ c c' d).hom) ≫ c ⊴ₗ f ⊵ₗ d ≫
      (αₗ c c'' d).inv ≫ (β_ c'' c).inv ⊵ₗ d
    simp only [actionHomRight_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_actionHomLeft]
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_actionHomLeft c {c' c''} f d := by
    change (c ◁ f) ⊵ₗ d = ((β_ c c').hom ⊵ₗ d ≫ (αₗ c' c d).hom) ≫ f ⊵ₗ (c ⊙ₗ d) ≫
      (αₗ c'' c d).inv ≫ (β_ c c'').inv ⊵ₗ d
    simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_actionHomLeft]
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  actionHom_associator c₁ c₂ c₃ d := by
    change (α_ c₁ c₂ c₃).hom ⊵ₗ d ≫ ((β_ c₁ (c₂ ⊗ c₃)).hom ⊵ₗ d ≫ (αₗ (c₂ ⊗ c₃) c₁ d).hom) ≫
        (β_ c₂ c₃).hom ⊵ₗ (c₁ ⊙ₗ d) ≫ (αₗ c₃ c₂ (c₁ ⊙ₗ d)).hom =
      ((β_ (c₁ ⊗ c₂) c₃).hom ⊵ₗ d ≫ (αₗ c₃ (c₁ ⊗ c₂) d).hom) ≫
        c₃ ⊴ₗ ((β_ c₁ c₂).hom ⊵ₗ d ≫ (αₗ c₂ c₁ d).hom)
    rw [actionHomRight_comp, actionHomRight_assocIso, actionHomRight_actionHomLeft]
    simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_actionHomLeft_assoc]
    congr 2
    rw [← cancel_mono (α_ c₃ c₂ c₁).hom, ← cancel_epi (α_ c₁ c₂ c₃).inv]
    simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact BraidedCategory.yang_baxter c₁ c₂ c₃
  actionHom_leftUnitor c d := by
    change (λ_ c).hom ⊵ₗ d = ((β_ (𝟙_ C) c).hom ⊵ₗ d ≫ (αₗ c (𝟙_ C) d).hom) ≫ c ⊴ₗ (λₗ d).hom
    rw [Category.assoc, ← rightUnitor_actionHom, ← comp_actionHomLeft, braiding_rightUnitor]
  actionHom_rightUnitor c d := by
    change (ρ_ c).hom ⊵ₗ d = ((β_ c (𝟙_ C)).hom ⊵ₗ d ≫ (αₗ (𝟙_ C) c d).hom) ≫ (λₗ (c ⊙ₗ d)).hom
    rw [Category.assoc, ← leftUnitor_actionHom, ← comp_actionHomLeft, braiding_leftUnitor]

end RightAction

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction C M]

/-- The bimodule category of a left module category `M` over a braided monoidal category `C`:
the right action is `braidedRightAction C M` and the middle associator
`d ⊙ₗ (c ⊙ₗ m) ≅ c ⊙ₗ (d ⊙ₗ m)` is given by the braiding of `c` and `d`.

See more: egno-tensor-categories p.281
Convention: the middle associator uses `(c_{c,d})⁻¹`, so that `C` as a module category over itself gives the regular bimodule category up to equivalence; with `c_{d,c}` it would not. -/
@[implicit_reducible]
def braidedBimoduleCategory :
    letI := braidedRightAction C M
    BimoduleCategory C C M :=
  letI := braidedRightAction C M
  { middleAssocIso := fun c m d =>
      (αₗ d c m).symm ≪≫ ((curriedAction C M).flip.obj m).mapIso (β_ c d).symm ≪≫ αₗ c d m
    middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
      change ((d ⊴ₗ (f ⊙ₗₘ g)) ≫ h ⊵ₗ (c' ⊙ₗ m')) ≫ (αₗ d' c' m').inv ≫
          (β_ c' d').inv ⊵ₗ m' ≫ (αₗ c' d' m').hom =
        ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) ≫
          (f ⊙ₗₘ ((d ⊴ₗ g) ≫ h ⊵ₗ m'))
      rw [← actionHom_def', ← actionHom_def', actionAssocIso_inv_naturality_assoc,
        Category.assoc, Category.assoc, ← actionAssocIso_hom_naturality, ← actionHom_id (β_ c' d').inv,
        ← actionHom_comp_assoc, BraidedCategory.braiding_inv_naturality, Category.comp_id,
        ← actionHom_id (β_ c d).inv, ← actionHom_comp_assoc, Category.id_comp]
    pentagon_left := fun c c' m d => by
      change d ⊴ₗ (αₗ c c' m).hom ≫ ((αₗ d c (c' ⊙ₗ m)).inv ≫ (β_ c d).inv ⊵ₗ (c' ⊙ₗ m) ≫
          (αₗ c d (c' ⊙ₗ m)).hom) ≫
          c ⊴ₗ ((αₗ d c' m).inv ≫ (β_ c' d).inv ⊵ₗ m ≫ (αₗ c' d m).hom) =
        ((αₗ d (c ⊗ c') m).inv ≫ (β_ (c ⊗ c') d).inv ⊵ₗ m ≫ (αₗ (c ⊗ c') d m).hom) ≫
          (αₗ c c' (d ⊙ₗ m)).hom
      simp only [Category.assoc]
      rw [← associator_actionHom c c' d m]
      simp only [actionHomRight_comp, actionHomRight_assocIso, actionHomRight_assocIso_inv,
        actionHomRight_actionHomLeft, actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id_assoc]
      simp only [← comp_actionHomLeft_assoc]
      congr 2
      simp [BraidedCategory.braiding_tensor_left_inv]
    pentagon_right := fun c m d d' => by
      change ((αₗ (d ⊗ d') c m).inv ≫ (β_ c (d ⊗ d')).inv ⊵ₗ m ≫ (αₗ c (d ⊗ d') m).hom) ≫
          c ⊴ₗ ((β_ d d').hom ⊵ₗ m ≫ (αₗ d' d m).hom) =
        ((β_ d d').hom ⊵ₗ (c ⊙ₗ m) ≫ (αₗ d' d (c ⊙ₗ m)).hom) ≫
          d' ⊴ₗ ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) ≫
            (αₗ d' c (d ⊙ₗ m)).inv ≫ (β_ c d').inv ⊵ₗ (d ⊙ₗ m) ≫ (αₗ c d' (d ⊙ₗ m)).hom
      simp only [actionHomRight_comp, actionHomRight_assocIso, actionHomRight_assocIso_inv,
        actionHomRight_actionHomLeft, actionHomLeft_action, Category.assoc,
        Iso.hom_inv_id_assoc]
      simp only [← comp_actionHomLeft_assoc]
      congr 3
      rw [← BraidedCategory.braiding_inv_naturality_left_assoc,
        BraidedCategory.braiding_tensor_right_inv]
      simp
    triangle_left := fun m d => by
      change ((αₗ d (𝟙_ C) m).inv ≫ (β_ (𝟙_ C) d).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) d m).hom) ≫
          (λₗ (d ⊙ₗ m)).hom = d ⊴ₗ (λₗ m).hom
      rw [Category.assoc, Category.assoc, ← leftUnitor_actionHom, ← comp_actionHomLeft,
        braiding_inv_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        rightUnitor_actionHom, Iso.inv_hom_id_assoc]
    triangle_right := fun c m => by
      change ((αₗ (𝟙_ C) c m).inv ≫ (β_ c (𝟙_ C)).inv ⊵ₗ m ≫ (αₗ c (𝟙_ C) m).hom) ≫
          c ⊴ₗ (λₗ m).hom = (λₗ (c ⊙ₗ m)).hom
      rw [Category.assoc, Category.assoc, ← rightUnitor_actionHom, ← comp_actionHomLeft,
        braiding_inv_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        leftUnitor_actionHom, Iso.inv_hom_id_assoc] }

end TensorCat
