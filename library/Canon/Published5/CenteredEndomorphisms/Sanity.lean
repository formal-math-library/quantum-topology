/-
Tests for the morphism that sends an object to its right action.
-/
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.ZeroCentered
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Published5.CenteredEndomorphisms

/-!
# Tests for `Published5.CenteredBimodule.toEndomorphisms`

* Example: a cp-rigid central algebra is equivalent, through this morphism, to the category of its
  module endofunctors; in particular the vector spaces are.
* No equivalence in general: for the zero bimodule category the morphism is not faithful.
* Values: `toEndomorphisms hC M hM` on objects and on morphisms; its structure isomorphisms, and
  those of the module functors in its image, are the associators of `M`.
* Property: the unit object goes to the identity functor and a tensor product to the composite.
-/

namespace Published5

namespace CenteredEndomorphismsSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor CocontinuousModuleFunctor
  CenteredBimodule

open Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  (hC : IsCpRigid k C.carrier) (M : CenteredBimod C D)
  (hM : HasEnoughCompactProjectives k M.carrier)

/-- The functor of categories under `toEndomorphisms hC M hM`. -/
noncomputable abbrev toEndFunctor :
    D.carrier ⥤ CocontinuousModuleFunctor M.toBimodCatB M.toBimodCatB :=
  (toEndomorphisms hC M hM).toHom.toBimoduleFunctor.toFunctor

/-- Value: an object `d` of `D` goes to the module functor `m ↦ m ⊙ᵣ d`. -/
theorem toEndFunctor_obj (d : D.carrier) (m : M.carrier) :
    ((toEndFunctor hC M hM).obj d).functor.obj m = m ⊙ᵣ d :=
  rfl

/-- Value: a morphism `f` of `D` goes to the transformation with the components `m ⊴ᵣ f`. -/
theorem toEndFunctor_map {d d' : D.carrier} (f : d ⟶ d') (m : M.carrier) :
    (natTrans ((toEndFunctor hC M hM).map f)).app m = m ⊴ᵣ f :=
  natTrans_actionRightMap_app f m

/-- Value: the isomorphism `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` that makes `m ↦ m ⊙ᵣ d` a `C`-module
functor is the middle associator of `M`. -/
theorem δₗ_toEndFunctor_obj (d : D.carrier) (c : C.carrier) (m : M.carrier) :
    δₗ ((toEndFunctor hC M hM).obj d).functor c m =
      (TensorCat.BimoduleCategory.middleAssocIso c m d).hom :=
  rfl

/-- Value: the isomorphisms that make `d ↦ (m ↦ m ⊙ᵣ d)` a functor of `D`–`D`-bimodule categories
are the associators `m ⊙ᵣ (d ⊗ d') ≅ (m ⊙ᵣ d) ⊙ᵣ d'` of the right action. -/
theorem natTrans_δ_toEndFunctor_app (d d' : D.carrier) (m : M.carrier) :
    let T := (toEndomorphisms hC M hM).toHom.toBimoduleFunctor
    (natTrans (F := (toEndFunctor hC M hM).obj (d ⊗ d'))
        (G := d ⊙ₗ (toEndFunctor hC M hM).obj d') (T.leftLinear.δₗ d d')).app m =
        (αᵣ m d d').hom ∧
      (natTrans (F := (toEndFunctor hC M hM).obj (d ⊗ d'))
        (G := (toEndFunctor hC M hM).obj d ⊙ᵣ d') (T.rightLinear.δᵣ d d')).app m =
        (αᵣ m d d').hom :=
  ⟨natTrans_actionRightTensor_hom_app d d' m, natTrans_actionRightTensor_hom_app d d' m⟩

/-- The unit object goes to the identity functor and a tensor product to the composite. -/
theorem nonempty_toEndFunctor_tensor_iso (d d' : D.carrier) :
    Nonempty ((toEndFunctor hC M hM).obj (𝟙_ D.carrier) ≅ id M.toBimodCatB) ∧
      Nonempty ((toEndFunctor hC M hM).obj (d ⊗ d') ≅
        ((toEndFunctor hC M hM).obj d).comp ((toEndFunctor hC M hM).obj d')) :=
  ⟨⟨actionRightUnit M.toBimodCatB⟩, ⟨actionRightTensor M.toBimodCatB d d'⟩⟩

/-- Example: a cp-rigid central algebra `C` is equivalent to the category of its module
endofunctors. -/
theorem isEquivalence_toEndomorphisms_regular :
    (toEndomorphisms hC (CenteredBimod.regular C)
      hC.hasEnoughCompactProjectives).toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  let E := evalUnitEquivalence (BimodCatB.regular C.toTensCat)
  let e : 𝟭 C.carrier ≅ unitFunctor (BimodCatB.regular C.toTensCat) ⋙ E.functor :=
    NatIso.ofComponents (fun c => (λ_ c).symm) fun {c c'} f => by
      refine (leftUnitor_inv_naturality f).trans (congrArg ((λ_ c).inv ≫ ·) ?_)
      exact (natTrans_actionRightMap_app (M := BimodCatB.regular C.toTensCat) f _).symm
  have : (unitFunctor (BimodCatB.regular C.toTensCat) ⋙ E.functor).IsEquivalence :=
    Functor.isEquivalence_of_iso e
  have := E.isEquivalence_functor
  exact Functor.isEquivalence_of_comp_right (unitFunctor (BimodCatB.regular C.toTensCat)) E.functor

/-- Example: the vector spaces, as a central algebra over themselves, are equivalent to the category
of their module endofunctors, the vector space `V` going to `W ↦ W ⊗ V`. -/
theorem isEquivalence_toEndomorphisms_vect (k : Type u) [Field k] :
    let C := PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)
    let hC : IsCpRigid k C.carrier := PrTensorLemmas.isCpRigid_moduleCat k
    (toEndomorphisms hC (CenteredBimod.regular C)
      hC.hasEnoughCompactProjectives).toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  isEquivalence_toEndomorphisms_regular (PrTensorLemmas.isCpRigid_moduleCat k)

/-- The zero bimodule category has enough compact projectives. -/
theorem hasEnoughCompactProjectives_zero (C D : CentralAlg A B) :
    HasEnoughCompactProjectives k (CenteredBimod.zero C D).carrier :=
  (PrTensorLemmas.isCpRigid_moduleCat_algebra k PUnit.{u + 1}).hasEnoughCompactProjectives

/-- The morphism to the module endofunctors is not an equivalence in general: for the zero bimodule
category it is not faithful, unless `D` is zero. -/
theorem not_faithful_toEndomorphisms_zero (hD : ¬ IsZero (𝟙_ D.carrier)) :
    ¬ (toEndomorphisms hC (CenteredBimod.zero C D)
      (hasEnoughCompactProjectives_zero C D)).toHom.toBimoduleFunctor.toFunctor.Faithful := fun h =>
  hD ((IsZero.iff_id_eq_zero _).2 (h.map_injective
    (CocontinuousModuleFunctor.hom_ext fun _ => (CenteredBimod.isZero_zero C D _).eq_of_tgt _ _)))

end CenteredEndomorphismsSanity

end Published5
