import Canon.Published3.StringNet.CenterExcitation.Sanity
import Canon.Published3.StringNet.CenterObject

/-!
# Tests for the object of the Drinfeld centre of a bulk excitation

* The vacuum gives the unit object of the centre.
* The excitation of an object of the centre gives this object back.
* Every excitation with a universal state is the excitation of its object of the centre.
-/

namespace Published3.CenterObjectSanity

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat DrinfeldCenter StringNet
open CenterExcitationSanity

universe w v u

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]

/-- Characterisation. The half-braiding turns the universal state with a string around it from the
left into the one with the string around it from the right. -/
theorem centerObject_eq_mk {E : BoundaryExcitation k (C × Cᴹᵒᵖ) C} {Z : C} {u : E.obj Z (𝟙_ C)}
    (hu : ∀ a : C, Function.Bijective fun f : a ⟶ Z => E.mapLeft (𝟙_ C) f u) {β : HalfBraiding Z}
    (hβ : ∀ y : C, E.mapLeft y (β.β y).hom (E.mapRight _ (ρ_ y).hom (stripLeft E y Z (𝟙_ C) u)) =
      E.mapRight _ (λ_ y).hom (stripRight E y Z (𝟙_ C) u)) :
    centerObject hu = DrinfeldCenter.mk Z β :=
  congrArg (DrinfeldCenter.mk Z)
    ((existsUnique_halfBraiding hu).unique (existsUnique_halfBraiding hu).choose_spec.1 hβ)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- Value. The vacuum, with the identity of the unit object as universal state, gives the unit
object of the centre. -/
theorem centerObject_vacuum (hu : ∀ a : C, Function.Bijective fun f : a ⟶ 𝟙_ C =>
      (BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C).mapLeft (𝟙_ C) f (𝟙 (𝟙_ C))) :
    centerObject hu = 𝟙_ (DrinfeldCenter C) := by
  refine centerObject_eq_mk (β := Sigma.snd (𝟙_ (Center C))) hu fun y => ?_
  refine (congrArg (fun t => (BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C).mapLeft y _
    ((BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C).mapRight _ (ρ_ y).hom t))
      (BulkFusionSanity.stripLeft_vacuum y (𝟙 (𝟙_ C)))).trans (Eq.trans ?_ (congrArg
        ((BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C).mapRight _ (λ_ y).hom)
          (BulkFusionSanity.stripRight_vacuum y (𝟙 (𝟙_ C)))).symm)
  change ((λ_ y).hom ≫ (ρ_ y).inv) ≫ y ◁ 𝟙 (𝟙_ C) ≫ (ρ_ y).hom = 𝟙 (𝟙_ C) ▷ y ≫ (λ_ y).hom
  simp

/-- Value. The excitation of an object `Z` of the centre, with the unit constraint `Z ⟶ 𝟙 ⊗ Z` as
universal state, gives `Z` back. -/
theorem centerObject_centerExcitation (Z : DrinfeldCenter C)
    (hu : ∀ a : C, Function.Bijective fun f : a ⟶ (forget C).obj Z =>
      (centerExcitation k Z).mapLeft (𝟙_ C) f (λ_ ((forget C).obj Z)).inv) :
    centerObject hu = Z := by
  refine centerObject_eq_mk (β := Sigma.snd (show Center C from Z)) hu fun y => ?_
  refine (congrArg (fun t => (centerExcitation k Z).mapLeft y _
    ((centerExcitation k Z).mapRight _ (ρ_ y).hom t))
      (stripLeft_centerExcitation Z y (λ_ ((forget C).obj Z)).inv)).trans (Eq.trans ?_ (congrArg
        ((centerExcitation k Z).mapRight _ (λ_ y).hom)
          (stripRight_centerExcitation Z y (λ_ ((forget C).obj Z)).inv)).symm)
  change (halfBraiding Z y).hom ≫ (y ◁ (λ_ _).inv ≫ (α_ y (𝟙_ C) _).inv) ≫ (ρ_ y).hom ▷ _ =
    ((λ_ _).inv ▷ y ≫ (α_ (𝟙_ C) _ y).hom ≫ 𝟙_ C ◁ (halfBraiding Z y).hom ≫
      (α_ (𝟙_ C) y _).inv) ≫ (λ_ y).hom ▷ _
  monoidal

/-- Property. An excitation with a universal state is the excitation of its object of the centre. -/
theorem nonempty_centerExcitation_centerObject_iso {E : BoundaryExcitation k (C × Cᴹᵒᵖ) C} {Z : C}
    {u : E.obj Z (𝟙_ C)} (hu : ∀ a : C, Function.Bijective fun f : a ⟶ Z => E.mapLeft (𝟙_ C) f u) :
    Nonempty (centerExcitation k (centerObject hu) ≅ E) := by
  let S : BulkFusion.State E := ⟨Z, u, hu⟩
  have h : centerObject hu = S.centerObj := centerObject_eq_mk hu S.mapLeft_crossing
  rw [h]
  exact ⟨S.iso⟩

end Published3.CenterObjectSanity
