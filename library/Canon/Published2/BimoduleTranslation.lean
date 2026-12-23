import Canon.Lemmas.Links2.ModuleCategory.MiddleAssociator
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Right translations of a bimodule category

In a `C`-`D`-bimodule category `M` the right action of an object of `D` is a functor of left
`C`-module categories.

## Main definitions

* `Published2.BimoduleTranslation.moduleStructure`: the module structure of `m ↦ m ⊙ᵣ d`.
-/

namespace Published2.BimoduleTranslation

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]

private theorem inv_comp_associator (c c' : C) (m : M) (d : D) :
    (middleAssocIso (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d =
      (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (middleAssocIso c' m d).inv ≫
        (middleAssocIso c (c' ⊙ₗ m) d).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, ← pentagon_left]
  simp [← MonoidalLeftAction.actionHomRight_comp]

variable (C M) in
/-- For an object `d` of `D` and a `C`-`D`-bimodule category `M`, the functor `m ↦ m ⊙ᵣ d` is a
functor of left `C`-module categories from `M` to itself. Its isomorphisms
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` are the middle associativity constraints.

See more: dsps-dualizable-tensor-categories p.70
See more: egno-tensor-categories p.150
See more: egno-tensor-categories p.151 -/
@[instance_reducible]
def moduleStructure (d : D) : (MonoidalRightAction.actionRight M d).LeftLinear C where
  δₗ c m := (middleAssocIso c m d).hom
  δₗ_naturality_left f m := MiddleAssociator.naturality_left f m d
  δₗ_naturality_right c _ _ g := MiddleAssociator.naturality_middle c g d
  δₗ_associativity c c' m := (pentagon_left c c' m d).symm
  δₗ_unitality_inv m :=
    (Iso.eq_inv_comp ((MonoidalRightAction.actionRight M d).mapIso (λₗ[C] m))).2
      ((Iso.comp_inv_eq _).2 (triangle_left m d).symm)
  μₗ c m := (middleAssocIso c m d).inv
  μₗ_naturality_left f m := MiddleAssociator.inv_naturality_left f m d
  μₗ_naturality_right c _ _ g := MiddleAssociator.inv_naturality_middle c g d
  μₗ_associativity c c' m := inv_comp_associator c c' m d
  μₗ_unitality m := (Iso.eq_inv_comp (middleAssocIso (𝟙_ C) m d)).2 (triangle_left m d)
  μₗ_comp_δₗ c m := (middleAssocIso c m d).inv_hom_id
  δₗ_comp_μₗ c m := (middleAssocIso c m d).hom_inv_id

end Published2.BimoduleTranslation
