/-
The right action on a bimodule category as a bimodule functor to its module endofunctors, after
Douglas, Schommer-Pries and Snyder, Dualizable tensor categories.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# The right action as a functor to the module endofunctors

Let `M` be a `C`–`D`-bimodule category in the presentable setting. An object `d` of `D` gives the
`C`-module functor `m ↦ m ⊙ᵣ d` from `M` to itself. This is the functor from `D` to `Fun_C(M, M)`
that underlies the unit of the adjunction between `M` and its functor dual.

## Main definitions

* `Published5.CocontinuousModuleFunctor.unitFunctor M`: the functor `d ↦ (m ↦ m ⊙ᵣ d)`.
* `Published5.CocontinuousModuleFunctor.unitBimoduleFunctor M`: this functor as a functor of
  `D`–`D`-bimodule categories.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C D : TensCat k}

namespace CocontinuousModuleFunctor

/-- The functor from `D` to `Fun_C(M, M)` that sends `d` to the module functor `m ↦ m ⊙ᵣ d`. -/
@[simps]
noncomputable def unitFunctor (M : BimodCatB C D) : D.carrier ⥤ CocontinuousModuleFunctor M M where
  obj d := actionRight M d
  map f := actionRightMap M f
  map_id d := by ext; simp
  map_comp f g := by ext; simp

/-- The functor `d ↦ (m ↦ m ⊙ᵣ d)` is linear and preserves small colimits. -/
theorem isCocontinuousLinear_unitFunctor (M : BimodCatB C D) :
    IsCocontinuousLinear k (unitFunctor M) := by
  refine isCocontinuousLinear_of_evaluation _ fun m => ?_
  let e : (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m ≅
      unitFunctor M ⋙ forget M M ⋙ (evaluation M.carrier M.carrier).obj m :=
    NatIso.ofComponents (fun d => Iso.refl _) fun f => (Category.comp_id _).trans
      ((natTrans_actionRightMap_app f m).symm.trans (Category.id_comp _).symm)
  exact (M.rightAction_bilinear.2 m).of_iso e

/-- The functor `d ↦ (m ↦ m ⊙ᵣ d)` commutes with the left actions of `D`: acting with `d ⊗ d'` is
`d` acting from the left on the module functor `m ↦ m ⊙ᵣ d'`. -/
@[reducible]
noncomputable def unitLeftLinear (M : BimodCatB C D) : (unitFunctor M).LeftLinear D.carrier :=
  TensorCat.leftLinearOfLineator _ (fun d d' => actionRightTensor M d d')
    (fun {d₁ d₂} f d => by
      change actionRightMap M (f ▷ d) ≫ (actionRightTensor M d₂ d).hom =
        (actionRightTensor M d₁ d).hom ≫ f ⊵ₗ actionRight M d
      ext
      simp)
    (fun d {d₁ d₂} f => by
      change actionRightMap M (d ◁ f) ≫ (actionRightTensor M d d₂).hom =
        (actionRightTensor M d d₁).hom ≫ d ⊴ₗ actionRightMap M f
      ext
      simp)
    (fun d₁ d₂ d => by
      change (actionRightTensor M (d₁ ⊗ d₂) d).hom ≫ (αₗ d₁ d₂ (actionRight M d)).hom =
        actionRightMap M (α_ d₁ d₂ d).hom ≫ (actionRightTensor M d₁ (d₂ ⊗ d)).hom ≫
          d₁ ⊴ₗ (actionRightTensor M d₂ d).hom
      ext
      simp)
    (fun d => by
      change (actionRightTensor M (𝟙_ D.carrier) d).hom ≫ (λₗ[D.carrier] (actionRight M d)).hom =
        actionRightMap M (λ_ d).hom
      ext
      simp)

/-- The functor `d ↦ (m ↦ m ⊙ᵣ d)` commutes with the right actions of `D`: acting with `d ⊗ d'` is
`d'` acting from the right on the module functor `m ↦ m ⊙ᵣ d`. -/
@[reducible]
noncomputable def unitRightLinear (M : BimodCatB C D) : (unitFunctor M).RightLinear D.carrier :=
  TensorCat.rightLinearOfLineator _ (fun d d' => actionRightTensor M d d')
    (fun d {d₁ d₂} f => by
      change actionRightMap M (d ◁ f) ≫ (actionRightTensor M d d₂).hom =
        (actionRightTensor M d d₁).hom ≫ actionRight M d ⊴ᵣ f
      ext
      simp)
    (fun {d₁ d₂} f d => by
      change actionRightMap M (f ▷ d) ≫ (actionRightTensor M d₂ d).hom =
        (actionRightTensor M d₁ d).hom ≫ actionRightMap M f ⊵ᵣ d
      ext
      simp)
    (fun d d₁ d₂ => by
      change (actionRightTensor M d (d₁ ⊗ d₂)).hom ≫ (αᵣ (actionRight M d) d₁ d₂).hom =
        actionRightMap M (α_ d d₁ d₂).inv ≫ (actionRightTensor M (d ⊗ d₁) d₂).hom ≫
          (actionRightTensor M d d₁).hom ⊵ᵣ d₂
      ext m
      have h := m ⊴ᵣ (α_ d d₁ d₂).inv ≫= MonoidalRightAction.actionHom_associator d d₁ d₂ m
      rw [MonoidalRightAction.actionHomRight_inv_hom_assoc] at h
      simpa using h)
    (fun d => by
      change (actionRightTensor M d (𝟙_ D.carrier)).hom ≫ (ρᵣ[D.carrier] (actionRight M d)).hom =
        actionRightMap M (ρ_ d).hom
      ext
      simp)

/-- The functor from `D` to `Fun_C(M, M)` that sends `d` to the module functor `m ↦ m ⊙ᵣ d`, as a
functor of `D`–`D`-bimodule categories. It carries the tensor product `d ⊗ d'` to the composite of
acting with `d` and then with `d'`, which is both `d` acting from the left on `- ⊙ᵣ d'` and `d'`
acting from the right on `- ⊙ᵣ d`.

See more: dsps-dualizable-tensor-categories p.70
See more: brochier-jordan-snyder-dualizability p.53 -/
noncomputable def unitBimoduleFunctor (M : BimodCatB C D) :
    TensorCat.BimoduleFunctor k D.carrier D.carrier D.carrier (CocontinuousModuleFunctor M M) where
  toFunctor := unitFunctor M
  leftLinear := unitLeftLinear M
  rightLinear := unitRightLinear M
  isRightExactLinear := (isCocontinuousLinear_unitFunctor M).isRightExactLinear
  middle d₁ d d₂ := by
    change actionRightMap M (α_ d₁ d d₂).hom ≫ (actionRightTensor M d₁ (d ⊗ d₂)).hom ≫
        d₁ ⊴ₗ (actionRightTensor M d d₂).hom =
      (actionRightTensor M (d₁ ⊗ d) d₂).hom ≫ (actionRightTensor M d₁ d).hom ⊵ᵣ d₂ ≫
        (TensorCat.BimoduleCategory.middleAssocIso d₁ (actionRight M d) d₂).hom
    ext
    simp

end CocontinuousModuleFunctor

end Published5
