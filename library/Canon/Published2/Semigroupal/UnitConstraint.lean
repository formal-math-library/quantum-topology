import Canon.Lemmas.Links2.Semigroupal.Triangle
import Canon.Published2.Semigroupal.Basic

/-!
# Unit constraints of a semigroup category

An object `e` of a semigroup category with an isomorphism `ι : e ⊗ e ≅ e` is a left unit as soon as
tensoring with it on the left is fully faithful, and a right unit as soon as tensoring with it on
the right is fully faithful. The pair `(e, ι)` determines the isomorphisms `e ⊗ X ≅ X` and
`X ⊗ e ≅ X`.

## Main definitions

* `Published2.Semigroupal.leftUnitConstraint e ι`: the natural isomorphism `e ⊗ X ≅ X`.
* `Published2.Semigroupal.rightUnitConstraint e ι`: the natural isomorphism `X ⊗ e ≅ X`.
-/

universe v u

open CategoryTheory
open CategoryTheory.SemigroupCategory (tensor associator associator_naturality map_comp_map
  map_id_id associator_inv_naturality)
open scoped CategoryTheory.Prod

namespace Published2.Semigroupal

variable {C : Type u} [Category.{v} C] [SemigroupCategory C] (e : C) (ι : tensor.obj (e, e) ≅ e)

/-- The **left unit constraint** `l` of an object `e` with an isomorphism `ι : e ⊗ e ≅ e`, when
tensoring with `e` on the left is fully faithful. Its component `l_X : e ⊗ X ≅ X` is the one
morphism with `id_e ⊗ l_X = (ι ⊗ id_X) ∘ a⁻¹ : e ⊗ (e ⊗ X) ⟶ (e ⊗ e) ⊗ X ⟶ e ⊗ X`.

See more: egno-tensor-categories p.39 -/
noncomputable def leftUnitConstraint [(Prod.sectR e C ⋙ tensor).Full]
    [(Prod.sectR e C ⋙ tensor).Faithful] : Prod.sectR e C ⋙ tensor ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X => (Prod.sectR e C ⋙ tensor).preimageIso
      ((associator e e X).symm ≪≫ tensor.mapIso (ι.prod (Iso.refl X))))
    fun {X Y} f => (Prod.sectR e C ⋙ tensor).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        Functor.map_preimage, Functor.map_preimage]
      change tensor.map (𝟙 e ×ₘ tensor.map (𝟙 e ×ₘ f)) ≫ (associator e e Y).inv ≫
        tensor.map (Iso.hom _ ×ₘ 𝟙 Y) = ((associator e e X).inv ≫ tensor.map (Iso.hom _ ×ₘ 𝟙 X)) ≫
          tensor.map (𝟙 e ×ₘ f)
      rw [← Category.assoc, associator_inv_naturality, Category.assoc, Category.assoc,
        map_comp_map, map_comp_map, map_id_id]
      simp)

/-- The **right unit constraint** `r` of an object `e` with an isomorphism `ι : e ⊗ e ≅ e`, when
tensoring with `e` on the right is fully faithful. Its component `r_X : X ⊗ e ≅ X` is the one
morphism with `r_X ⊗ id_e = (id_X ⊗ ι) ∘ a : (X ⊗ e) ⊗ e ⟶ X ⊗ (e ⊗ e) ⟶ X ⊗ e`.

See more: egno-tensor-categories p.39 -/
noncomputable def rightUnitConstraint [(Prod.sectL C e ⋙ tensor).Full]
    [(Prod.sectL C e ⋙ tensor).Faithful] : Prod.sectL C e ⋙ tensor ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X => (Prod.sectL C e ⋙ tensor).preimageIso
      (associator X e e ≪≫ tensor.mapIso ((Iso.refl X).prod ι)))
    fun {X Y} f => (Prod.sectL C e ⋙ tensor).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        Functor.map_preimage, Functor.map_preimage]
      change tensor.map (tensor.map (f ×ₘ 𝟙 e) ×ₘ 𝟙 e) ≫ (associator Y e e).hom ≫
        tensor.map (𝟙 Y ×ₘ Iso.hom _) = ((associator X e e).hom ≫ tensor.map (𝟙 X ×ₘ Iso.hom _)) ≫
          tensor.map (f ×ₘ 𝟙 e)
      rw [← Category.assoc, associator_naturality, Category.assoc, Category.assoc,
        map_comp_map, map_comp_map, map_id_id]
      simp)

end Published2.Semigroupal
