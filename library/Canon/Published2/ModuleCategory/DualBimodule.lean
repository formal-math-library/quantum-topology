/-
The dual of a bimodule category.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.Links2.ModuleCategory.MiddleAssociator
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The dual of a bimodule category

Let a monoidal category `C` act on a category `M` from the left and a monoidal category `D` from the
right. The left duals of `C` and `D` give a left action of `D` and a right action of `C` on the
opposite category of `M`.

* `Published2.DualBimodule.leftAction C M`, `Published2.DualBimodule.rightAction C M`: an action of
  `C` on one side of `M`, moved to the other side of the opposite category.
* `Published2.DualBimodule.bimoduleCategory C D M`: the right dual `M*` of a bimodule category.
-/

namespace Published2.DualBimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
  BimoduleCategory

universe v₁ u₁ v₂ u₂ v u

section Actions

attribute [local instance] endofunctorMonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  (M : Type u₂) [Category.{v₂} M]

/-- The **opposite module category** of a right `C`-module category `M`: the opposite category of
`M` with the left action `c ⊙ₗ op m = op (m ⊙ᵣ ᘁc)`, where `ᘁc` is the left dual of `c`. Its
associativity isomorphisms come from `ᘁ(c ⊗ c') ≅ ᘁc' ⊗ ᘁc`.

See more: standard textbooks
See more: dsps-dualizable-tensor-categories p.48
Convention: the left dual of `c` has the evaluation `c ⊗ ᘁc ⟶ 𝟙_ C`. -/
@[instance_reducible]
def leftAction [MonoidalRightAction C M] : MonoidalLeftAction C Mᵒᵖ :=
  letI := leftDualMonoidal C
  letI := oppositeRightAction C M
  letI := monoidalOppositeLeftAction Cᵒᵖ Mᵒᵖ
  actionOfMonoidalFunctorToEndofunctorMop (leftDualFunctor C ⋙ curriedActionMop (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

/-- The **right dual** `M*` of a left `C`-module category `M`, as a right `C`-module category: the
opposite category of `M` with the right action `op m ⊙ᵣ c = op (ᘁc ⊙ₗ m)`, where `ᘁc` is the left
dual of `c`. Its associativity isomorphisms come from `ᘁ(c ⊗ c') ≅ ᘁc' ⊗ ᘁc`. It is the right dual
of a `(C, D)`-bimodule category on which `D` acts through its unit alone.

See more: dsps-dualizable-tensor-categories p.48
Convention: the left dual of `c` has the evaluation `c ⊗ ᘁc ⟶ 𝟙_ C`. -/
@[instance_reducible]
def rightAction [MonoidalLeftAction C M] : MonoidalRightAction C Mᵒᵖ :=
  letI := leftDualMonoidal C
  letI := oppositeLeftAction C M
  letI := monoidalOppositeRightAction Cᵒᵖ Mᵒᵖ
  actionOfMonoidalFunctorToEndofunctor
    (leftDualFunctor C ⋙ MonoidalRightAction.curriedAction (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

end Actions

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  (D : Type u) [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

attribute [local instance] leftAction rightAction in
/-- The right dual `M*` of a `(C, D)`-bimodule category `M`: the opposite category of `M` as a
`(D, C)`-bimodule category with the actions `d ⊙ₗ op m ⊙ᵣ c = op (ᘁc ⊙ₗ m ⊙ᵣ ᘁd)`. Its middle
associator is the one of `M`, read in the opposite category.

See more: dsps-dualizable-tensor-categories p.48
Convention: the left dual `ᘁc` of `c` has the evaluation `c ⊗ ᘁc ⟶ 𝟙_ C`. -/
@[instance_reducible]
def bimoduleCategory [BimoduleCategory C D M] : BimoduleCategory D C Mᵒᵖ where
  middleAssocIso d m c := (middleAssocIso (ᘁc : C) m.unop (ᘁd : D)).op
  middleAssocIso_hom_naturality {d d' m m' c c'} f g h := by
    have hl {e e' : D} {n n' : Mᵒᵖ} (p : e ⟶ e') (q : n ⟶ n') :
        (p ⊙ₗₘ q).unop = q.unop ⊙ᵣₘ (ᘁp) := by rw [MonoidalRightAction.actionHom_def]; rfl
    have hr {e e' : C} {n n' : Mᵒᵖ} (p : e ⟶ e') (q : n ⟶ n') :
        (q ⊙ᵣₘ p).unop = (ᘁp) ⊙ₗₘ q.unop := by rw [MonoidalLeftAction.actionHom_def]; rfl
    apply Quiver.Hom.unop_inj
    rw [unop_comp, unop_comp, hl, hr, hl, hr]
    exact (middleAssocIso_hom_naturality (ᘁh) g.unop (ᘁf)).symm
  pentagon_left d d' m c := Quiver.Hom.unop_inj
    (MiddleAssociator.tensor_right (ᘁc : C) m.unop (leftDualTensorIso d d').inv).symm
  pentagon_right d m c c' := Quiver.Hom.unop_inj
    (MiddleAssociator.tensor_left (leftDualTensorIso c c').inv m.unop (ᘁd : D))
  triangle_left m c := Quiver.Hom.unop_inj
    (MiddleAssociator.unit_right (ᘁc : C) m.unop (leftDualUnitIso D).inv)
  triangle_right d m := Quiver.Hom.unop_inj
    (MiddleAssociator.unit_left (leftDualUnitIso C).inv m.unop (ᘁd : D))

end Published2.DualBimodule
