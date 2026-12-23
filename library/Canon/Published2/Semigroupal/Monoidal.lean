import Canon.Published2.Semigroupal.UnitConstraint

/-!
# The monoidal category of a semigroup category with a unit

An object `e` of a semigroup category with an isomorphism `ι : e ⊗ e ≅ e` is a unit as soon as it
can be cancelled, that is, as soon as tensoring with `e` on either side is fully faithful: the
unit constraints and the triangle axiom come for free.

## Main definitions

* `Published2.Semigroupal.monoidalCategory e ι`: the monoidal category with unit `e`.
-/

universe v u

open CategoryTheory
open CategoryTheory.SemigroupCategory (tensor associator associator_naturality map_comp_map
  map_id_id pentagon triangle)
open scoped CategoryTheory.Prod

namespace Published2.Semigroupal

variable {C : Type u} [Category.{v} C] [SemigroupCategory C] (e : C) (ι : tensor.obj (e, e) ≅ e)

/-- The **monoidal category** that a semigroup category becomes with the unit `e`, where `e` is an
object with an isomorphism `ι : e ⊗ e ≅ e` such that tensoring with `e` is fully faithful on either
side. The tensor product and the associativity constraint are those of the semigroup category, the
unitors are the unit constraints of `(e, ι)`.

See more: egno-tensor-categories p.42 -/
@[implicit_reducible]
noncomputable def monoidalCategory [(Prod.sectR e C ⋙ tensor).Full]
    [(Prod.sectR e C ⋙ tensor).Faithful] [(Prod.sectL C e ⋙ tensor).Full]
    [(Prod.sectL C e ⋙ tensor).Faithful] : MonoidalCategory C where
  tensorObj X Y := tensor.obj (X, Y)
  tensorHom f g := tensor.map (f ×ₘ g)
  whiskerLeft X _ _ f := tensor.map (𝟙 X ×ₘ f)
  whiskerRight f Y := tensor.map (f ×ₘ 𝟙 Y)
  tensorUnit := e
  associator := associator
  leftUnitor X := (leftUnitConstraint e ι).app X
  rightUnitor X := (rightUnitConstraint e ι).app X
  tensorHom_def f g := by rw [map_comp_map, Category.comp_id, Category.id_comp]
  id_tensorHom_id := map_id_id
  tensorHom_comp_tensorHom f g f' g' := map_comp_map f f' g g'
  whiskerLeft_id := map_id_id
  id_whiskerRight := map_id_id
  associator_naturality := associator_naturality
  leftUnitor_naturality f := (leftUnitConstraint e ι).hom.naturality f
  rightUnitor_naturality f := (rightUnitConstraint e ι).hom.naturality f
  pentagon := pentagon
  triangle _ Y := triangle ((leftUnitConstraint e ι).app Y)
    ((Prod.sectL C e ⋙ tensor).map_preimage _) ((Prod.sectR e C ⋙ tensor).map_preimage _)

end Published2.Semigroupal
