/-
Translations of a module category by objects of the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter

/-!
# Translations by central objects

Let `z` be an object of the Drinfeld centre of a monoidal category `C`. On a left `C`-module
category `M` the functor `m ↦ z ⊙ₗ m` is a functor of `C`-module categories, and on a
`(C, D)`-bimodule category it is a functor of bimodule categories.

* `Published2.CentreTranslation.moduleStructure M z`: the module structure of `m ↦ z ⊙ₗ m`.
* `Published2.CentreTranslation.bimoduleFunctor M z`: the functor of bimodule categories.
-/

namespace Published2.CentreTranslation

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

section Module

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- For an object `z` of the Drinfeld centre of `C` and a left `C`-module category `M`, the functor
`m ↦ z ⊙ₗ m` is a functor of left `C`-module categories. Its isomorphisms
`z ⊙ₗ (c ⊙ₗ m) ≅ c ⊙ₗ (z ⊙ₗ m)` are given by the half-braiding `z ⊗ c ≅ c ⊗ z` of `z`.

See more: egno-tensor-categories p.226
See more: kong-zheng-center-functor-fully p.15 -/
@[instance_reducible]
def moduleStructure (z : Center C) : (MonoidalLeftAction.actionLeft M z.1).LeftLinear C where
  δₗ c m := (αₗ z.1 c m).inv ≫ (z.2.β c).hom ⊵ₗ m ≫ (αₗ c z.1 m).hom
  δₗ_naturality_left := (centerLeftLinear M z).δₗ_naturality_left
  δₗ_naturality_right := (centerLeftLinear M z).δₗ_naturality_right
  δₗ_associativity := (centerLeftLinear M z).δₗ_associativity
  δₗ_unitality_inv := (centerLeftLinear M z).δₗ_unitality_inv
  μₗ c m := (αₗ c z.1 m).inv ≫ (z.2.β c).inv ⊵ₗ m ≫ (αₗ z.1 c m).hom
  μₗ_naturality_left := centerAction_naturality_left z
  μₗ_naturality_right := centerAction_naturality_right z
  μₗ_associativity := centerAction_associativity z
  μₗ_unitality := centerAction_unitality z
  μₗ_comp_δₗ c m := (centerAction z c m).hom_inv_id
  δₗ_comp_μₗ c m := (centerAction z c m).inv_hom_id

end Module

section Bimodule

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] (D : Type u)
  [Category.{v} D] [MonoidalCategory D] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]

/-- For an object `z` of the Drinfeld centre of `C` and a `(C, D)`-bimodule category `M`, the
functor `m ↦ z ⊙ₗ m` as a functor of bimodule categories. It commutes with the left action through
the half-braiding of `z` and with the right action through the middle associator of `M`.

See more: kong-zheng-center-functor-fully p.15 -/
def bimoduleFunctor (z : Center C)
    (h : IsRightExactLinear k (MonoidalLeftAction.actionLeft M z.1)) :
    BimoduleFunctor k C D M M where
  toFunctor := MonoidalLeftAction.actionLeft M z.1
  leftLinear := moduleStructure M z
  rightLinear := BimoduleCategory.rightLinearActionLeft z.1
  isRightExactLinear := h
  middle := centerAction_middle z

end Bimodule

end Published2.CentreTranslation
