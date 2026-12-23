import Canon.Published2.BimoduleEndofunctor
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEnd

/-!
# Tests for the half-braiding of a bimodule endofunctor

* The identity functor gives the unit object of the Drinfeld centre.
* A bimodule transformation gives a morphism of the centre, so that the construction is a functor
  from the bimodule endofunctors to the centre.
* Every object `z` of the centre comes from a bimodule endofunctor, `z ⊗ -`.
-/

namespace Published2.BimoduleEndofunctor.Sanity

open CategoryTheory MonoidalCategory TensorCat Limits

universe w v u

private theorem comm_aux {C : Type u} [Category.{v} C] {F G : C ⥤ C} (η : F ⟶ G) {X Y : C}
    {A B A' B' : C} (f : X ⟶ Y) (r : A ≅ F.obj X) (r' : A' ≅ G.obj X) {l : F.obj Y ⟶ B}
    {l' : G.obj Y ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} (hr : r.inv ≫ a = η.app X ≫ r'.inv)
    (hl : l ≫ b = η.app Y ≫ l') :
    a ≫ r'.hom ≫ G.map f ≫ l' = (r.hom ≫ F.map f ≫ l) ≫ b := by
  have h : a ≫ r'.hom = r.hom ≫ η.app X := by
    rw [← Iso.inv_comp_eq, reassoc_of% hr, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h, Category.assoc, Category.assoc, hl, NatTrans.naturality_assoc]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

/-- The identity functor gives the unit object of the Drinfeld centre. -/
theorem halfBraiding_id (U : C) :
    ((halfBraiding (BimoduleFunctor.id k C C C)).β U).hom = (λ_ U).hom ≫ (ρ_ U).inv := by
  change 𝟙 (𝟙_ C ⊗ U) ≫ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ 𝟙 (U ⊗ 𝟙_ C) = _
  rw [Category.id_comp, Category.comp_id]

/-- The value at the unit object of a bimodule transformation commutes with the half-braidings: it
is a morphism of the Drinfeld centre. -/
theorem app_unit_comm {F G : BimoduleFunctor k C C C C} (η : F ⟶ G) (U : C) :
    η.1.app (𝟙_ C) ▷ U ≫ ((halfBraiding G).β U).hom =
      ((halfBraiding F).β U).hom ≫ U ◁ η.1.app (𝟙_ C) :=
  comm_aux η.1 ((λ_ U).hom ≫ (ρ_ U).inv) (Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) U)
    (Functor.RightLinear.μᵣIso G.toFunctor (𝟙_ C) U) (η.2.2 (𝟙_ C) U) (η.2.1 U (𝟙_ C))

/-- Every object `z` of the Drinfeld centre comes from a bimodule endofunctor, `z ⊗ -`: the unit
constraint `z ⊗ 𝟙 ≅ z` commutes with the half-braidings. -/
theorem halfBraiding_centerMul [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)] (z : DrinfeldCenter C) (U : C) :
    (ρ_ ((DrinfeldCenter.forget C).obj z)).hom ▷ U ≫ (DrinfeldCenter.halfBraiding z U).hom =
      ((halfBraiding (RegularEnd.centerMul k z)).β U).hom ≫
        U ◁ (ρ_ ((DrinfeldCenter.forget C).obj z)).hom := by
  change _ = ((α_ ((DrinfeldCenter.forget C).obj z) (𝟙_ C) U).hom ≫
    (DrinfeldCenter.forget C).obj z ◁ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (α_ _ _ _).inv ≫
      (DrinfeldCenter.halfBraiding z U).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫ _
  monoidal

end Published2.BimoduleEndofunctor.Sanity
