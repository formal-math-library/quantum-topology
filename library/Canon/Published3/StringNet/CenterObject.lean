/-
The object of the Drinfeld centre that a bulk excitation of the Levin–Wen model comes from.
-/
import Canon.Lemmas.StringNet.BulkFusion.Representing

/-!
# The object of the Drinfeld centre of a bulk excitation

An excitation in the bulk of the Levin–Wen model of `C` is a bimodule functor of `C`.  When it has a
state `u`, with the label `Z` before and the unit object after it, from which its states with the
unit object after them are got by composition, the strings pulled around `u` from the two sides
give the object `Z` a half-braiding, and so an object of the Drinfeld centre.

## Main definitions

* `Published3.centerObject`: the object of the centre.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory TensorCat StringNet

universe w v u

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] {E : BoundaryExcitation k (C × Cᴹᵒᵖ) C} {Z : C}
  {u : E.obj Z (𝟙_ C)}

/-- A universal state `u` gives `Z` exactly one half-braiding that turns `u` with a string pulled
around it from the left into `u` with the same string pulled around it from the right. -/
theorem existsUnique_halfBraiding
    (hu : ∀ a : C, Function.Bijective fun f : a ⟶ Z => E.mapLeft (𝟙_ C) f u) :
    ∃! β : HalfBraiding Z, ∀ y : C,
      E.mapLeft y (β.β y).hom (E.mapRight _ (ρ_ y).hom (stripLeft E y Z (𝟙_ C) u)) =
        E.mapRight _ (λ_ y).hom (stripRight E y Z (𝟙_ C) u) := by
  let S : BulkFusion.State E := ⟨Z, u, hu⟩
  refine ⟨S.laxHalfBraiding.toHalfBraiding, S.mapLeft_crossing, fun β hβ => ?_⟩
  have h : β.β = S.laxHalfBraiding.toHalfBraiding.β := funext fun y => Iso.ext
    ((S.bijective_mapLeft_left _ y).1 ((hβ y).trans (S.mapLeft_crossing y).symm))
  cases β
  cases h
  rfl

/-- The **object of the Drinfeld centre of a bulk excitation** `E` with a universal state `u`, that
has the label `Z` before and the unit object after it: the object `Z` with the half-braiding
`Z ⊗ y ≅ y ⊗ Z` that turns `u` with the string `y` pulled around it from the left into `u` with the
string pulled around it from the right.

See more: kitaev-kong-models-gapped-boundaries p.14; kitaev-kong-models-gapped-boundaries p.17; egno-tensor-categories p.180
Convention: as for an object `Z` of the centre, the excitation is the bimodule functor `b ↦ b ⊗ Z`, given by its states, the morphisms `a ⟶ b ⊗ Z`; the universal state is the unit constraint `Z ⟶ 𝟙 ⊗ Z`, and `C` is any rigid linear monoidal category in which it is given. -/
def centerObject (hu : ∀ a : C, Function.Bijective fun f : a ⟶ Z => E.mapLeft (𝟙_ C) f u) :
    DrinfeldCenter C :=
  DrinfeldCenter.mk Z (existsUnique_halfBraiding hu).choose

end Published3
