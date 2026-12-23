import Canon.Published2.TambaraStructure
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Yoneda

/-!
# The Tambara module of a lax module functor

Let a monoidal category `C` act on the categories `M` and `N`, and let `F : N ⥤ M` be a functor. The
Tambara module structures on the profunctor `Hom(-, F -)` are the same as the structures of a lax
module functor on `F`.

## Main definitions

* `Published2.TambaraStructure.homProfunctor F`: the profunctor `Hom(-, F -)`.
* `Published2.TambaraStructure.ofLaxLeftLinear F`: the Tambara module `Hom(-, F -)` of a lax module
  functor `F`.
* `Published2.TambaraStructure.toLaxLeftLinear T`: the lax module functor that belongs to a Tambara
  module of this form.
-/

namespace Published2.TambaraStructure

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The profunctor `Hom(-, F -)` of a functor `F`: its value at `a` and `b` is the set of morphisms
from `a` to `F b`.

See more: standard textbooks -/
abbrev homProfunctor (F : N ⥤ M) : Mᵒᵖ ⥤ N ⥤ Type v₂ :=
  coyoneda ⋙ (Functor.whiskeringLeft N M (Type v₂)).obj F

open Functor.LaxLeftLinear in
/-- The Tambara module `Hom(-, F -)` of a lax module functor `F`: the object `x` of `C` sends a
morphism `f : a ⟶ F b` to `x ⊙ a ⟶ x ⊙ F b ⟶ F (x ⊙ b)`, the composite of `x ⊙ f` and the structure
morphism of `F`.

See more: standard notion (Pastro and Street, Doubles for monoidal categories) -/
def ofLaxLeftLinear (F : N ⥤ M) [F.LaxLeftLinear C] : TambaraStructure C (homProfunctor F) where
  act x _ b f := x ⊴ₗ f ≫ μₗ F x b
  act_map_left x a a' f b e := by
    change x ⊴ₗ (f ≫ e) ≫ μₗ F x b = x ⊴ₗ f ≫ x ⊴ₗ e ≫ μₗ F x b
    simp
  act_map_right x a b b' g e := by
    change x ⊴ₗ (e ≫ F.map g) ≫ μₗ F x b' = (x ⊴ₗ e ≫ μₗ F x b) ≫ F.map (x ⊴ₗ g)
    simp
  act_slide h a b e := by
    change (_ ⊴ₗ e ≫ μₗ F _ b) ≫ F.map (h ⊵ₗ b) = h ⊵ₗ a ≫ _ ⊴ₗ e ≫ μₗ F _ b
    rw [Category.assoc, ← μₗ_naturality_left, action_exchange_assoc]
  act_tensor x y a b e := by
    change ((x ⊗ y) ⊴ₗ e ≫ μₗ F (x ⊗ y) b) ≫ F.map (αₗ x y b).hom =
      (αₗ x y a).hom ≫ x ⊴ₗ (y ⊴ₗ e ≫ μₗ F y b) ≫ μₗ F x (y ⊙ₗ b)
    simp
  act_unit {a b} e := by
    change (𝟙_ C ⊴ₗ e ≫ μₗ F (𝟙_ C) b) ≫ F.map (λₗ b).hom = (λₗ a).hom ≫ e
    simp

/-- The lax module functor structure on `F` that belongs to a Tambara module structure on
`Hom(-, F -)`: the structure morphism `x ⊙ F b ⟶ F (x ⊙ b)` is the image of the identity of `F b`
under the action of `x`.

See more: standard notion (Pastro and Street, Doubles for monoidal categories) -/
@[instance_reducible]
def toLaxLeftLinear {F : N ⥤ M} (T : TambaraStructure C (homProfunctor F)) : F.LaxLeftLinear C where
  μₗ x b := T.act x (𝟙 (F.obj b))
  μₗ_naturality_left {x y} h b := by
    have e := T.act_slide h (𝟙 (F.obj b))
    exact e.symm
  μₗ_naturality_right x b b' g := by
    have e := T.act_map_right x g (𝟙 (F.obj b))
    have e' := T.act_map_left x (F.map g) (𝟙 (F.obj b'))
    change T.act x (𝟙 _ ≫ F.map g) = T.act x (𝟙 _) ≫ F.map (x ⊴ₗ g) at e
    change T.act x (F.map g ≫ 𝟙 _) = x ⊴ₗ F.map g ≫ T.act x (𝟙 _) at e'
    rw [← e, ← e', Category.id_comp, Category.comp_id]
  μₗ_associativity x y b := by
    have e := T.act_tensor x y (𝟙 (F.obj b))
    have e' := T.act_map_left x (T.act y (𝟙 (F.obj b))) (𝟙 (F.obj (y ⊙ₗ b)))
    change T.act x (T.act y (𝟙 _) ≫ 𝟙 _) = x ⊴ₗ T.act y (𝟙 _) ≫ T.act x (𝟙 _) at e'
    rw [← e', Category.comp_id]
    exact e
  μₗ_unitality b := by
    have e := T.act_unit (𝟙 (F.obj b))
    exact ((Category.comp_id _).symm.trans e.symm)

end Published2.TambaraStructure
