/-
Tests for the right action as a functor to the module endofunctors.
-/
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Published5.CocontinuousModuleFunctor.Unit

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.Unit`

* The functor from `D` to `Fun_C(M, M)` is linear and preserves small colimits.
* It sends `d` to the module functor with the values `m ⊙ᵣ d`, whose isomorphisms are the middle
  associators, the unit object to the identity functor and a tensor product to a composite.
* For a tensor category as a bimodule category over itself it is an equivalence.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The functor is linear and preserves small colimits. -/
theorem isCocontinuousLinear_unitBimoduleFunctor (M : BimodCatB C D) :
    IsCocontinuousLinear k (unitBimoduleFunctor M).toFunctor :=
  isCocontinuousLinear_unitFunctor M

/-- The value at `d` is the module functor that sends `m` to `m ⊙ᵣ d`. -/
theorem nonempty_unitBimoduleFunctor_obj_iso (M : BimodCatB C D) (d : D.carrier) (m : M.carrier) :
    Nonempty (((unitBimoduleFunctor M).toFunctor.obj d).functor.obj m ≅ m ⊙ᵣ d) :=
  ⟨Iso.refl (m ⊙ᵣ d)⟩

/-- The isomorphisms `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` of the value at `d` are the middle associators
of `M`. -/
theorem unitBimoduleFunctor_obj_δₗ (M : BimodCatB C D) (d : D.carrier) (c : C.carrier)
    (m : M.carrier) :
    δₗ ((unitBimoduleFunctor M).toFunctor.obj d).functor c m =
      (TensorCat.BimoduleCategory.middleAssocIso c m d).hom :=
  rfl

/-- The value on a morphism `f` has the components `m ⊴ᵣ f`. -/
theorem natTrans_unitBimoduleFunctor_map_app (M : BimodCatB C D) {d d' : D.carrier} (f : d ⟶ d')
    (m : M.carrier) : (natTrans ((unitBimoduleFunctor M).toFunctor.map f)).app m = m ⊴ᵣ f :=
  natTrans_actionRightMap_app f m

/-- The functor sends the unit object to the identity functor. -/
theorem nonempty_unitBimoduleFunctor_unit_iso (M : BimodCatB C D) :
    Nonempty ((unitBimoduleFunctor M).toFunctor.obj (𝟙_ D.carrier) ≅ id M) :=
  ⟨actionRightUnit M⟩

/-- The functor sends a tensor product to a composite. The isomorphism serves both for the left and
for the right action. -/
theorem unitBimoduleFunctor_δₗ_δᵣ (M : BimodCatB C D) (d d' : D.carrier) :
    (unitBimoduleFunctor M).leftLinear.δₗ d d' = (actionRightTensor M d d').hom ∧
      (unitBimoduleFunctor M).rightLinear.δᵣ d d' = (actionRightTensor M d d').hom :=
  ⟨rfl, rfl⟩

/-- For a tensor category as a bimodule category over itself the functor is an equivalence. -/
theorem isEquivalence_unitBimoduleFunctor_regular (C : TensCat k) :
    (unitBimoduleFunctor (BimodCatB.regular C)).toFunctor.IsEquivalence := by
  let φ (c : C.carrier) : free (N := BimodCatB.regular C) c ≅ actionRight (BimodCatB.regular C) c :=
    isoMk (Iso.refl _) fun c₁ c₂ => by
      change (α_ c₁ c₂ c).hom ≫ c₁ ◁ 𝟙 (c₂ ⊗ c) = 𝟙 ((c₁ ⊗ c₂) ⊗ c) ≫ (α_ c₁ c₂ c).hom
      simp
  have hφ (c c' : C.carrier) : (natTrans (φ c).hom).app c' = 𝟙 (c' ⊗ c) :=
    NatTrans.congr_app (natTrans_homMk (F := free (N := BimodCatB.regular C) c)
      (G := actionRight (BimodCatB.regular C) c) _ _) c'
  let e : (evalUnitEquivalence (BimodCatB.regular C)).inverse ≅
      (unitBimoduleFunctor (BimodCatB.regular C)).toFunctor :=
    NatIso.ofComponents φ fun {c c'} f => by
      change freeMap (N := BimodCatB.regular C) f ≫ (φ c').hom =
        (φ c).hom ≫ actionRightMap (BimodCatB.regular C) f
      ext (x : C.carrier)
      rw [natTrans_comp, natTrans_comp, NatTrans.comp_app, NatTrans.comp_app, hφ, hφ,
        natTrans_freeMap_app, natTrans_actionRightMap_app]
      exact (Category.comp_id (x ◁ f)).trans (Category.id_comp (x ◁ f)).symm
  exact Functor.isEquivalence_of_iso e

end Published5.CocontinuousModuleFunctor
