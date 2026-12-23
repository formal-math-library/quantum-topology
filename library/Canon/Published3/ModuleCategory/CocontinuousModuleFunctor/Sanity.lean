/-
Tests of the actions on the category of cocontinuous module functors.
-/
import Canon.Lemmas.Links3.ModuleCategory.RegularModule
import Canon.Published3.ModuleCategory.CocontinuousModuleFunctor

/-!
# Tests for the actions on cocontinuous module functors
-/

namespace Published3.CocontinuousModuleFunctorSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction PrTensor TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear CocontinuousModuleFunctor

universe u

variable {k : Type u} [Field k]

section Bimodule

variable {C D E : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction E L] [BimoduleCategory C E L]
  (hM : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))
  (hL : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight L e))
  (F : CocontinuousModuleFunctor k C M L)

/-- Property: the left action of `d` is given by `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`. -/
theorem leftAction_obj (d : D) (m : M) :
    ((bimoduleStructure hM hL).leftAction.actionObj d F).obj.toFunctor.obj m =
      F.obj.toFunctor.obj (m ⊙ᵣ d) :=
  rfl

/-- Property: the right action of `e` is given by `(F ⊙ᵣ e) m = F m ⊙ᵣ e`. -/
theorem rightAction_obj (e : E) (m : M) :
    ((bimoduleStructure hM hL).rightAction.actionObj F e).obj.toFunctor.obj m =
      F.obj.toFunctor.obj m ⊙ᵣ e :=
  rfl

/-- Property: the structure isomorphisms of `d ⊙ₗ F` are those of `F` after the middle associativity
constraint of `M`. -/
theorem leftAction_lineator (d : D) (c : C) (m : M) :
    δₗ ((bimoduleStructure hM hL).leftAction.actionObj d F).obj.toFunctor c m =
      F.obj.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
        δₗ F.obj.toFunctor c (m ⊙ᵣ d) :=
  rfl

/-- Property: the structure isomorphisms of `F ⊙ᵣ e` are those of `F` before the middle
associativity constraint of `L`. -/
theorem rightAction_lineator (e : E) (c : C) (m : M) :
    δₗ ((bimoduleStructure hM hL).rightAction.actionObj F e).obj.toFunctor c m =
      δₗ F.obj.toFunctor c m ⊵ᵣ e ≫
        (BimoduleCategory.middleAssocIso c (F.obj.toFunctor.obj m) e).hom :=
  rfl

/-- Property: the associativity constraint of the left action is the image under `F` of that of the
right action on `M`. -/
theorem leftAction_associator (d d' : D) (m : M) :
    ((bimoduleStructure hM hL).leftAction.actionAssocIso d d' F).hom.hom.natTrans.app m =
      F.obj.toFunctor.map (αᵣ m d d').hom :=
  rfl

/-- Property: the associativity constraint of the right action is that of the right action on
`L`. -/
theorem rightAction_associator (e e' : E) (m : M) :
    ((bimoduleStructure hM hL).rightAction.actionAssocIso F e e').hom.hom.natTrans.app m =
      (αᵣ (F.obj.toFunctor.obj m) e e').hom :=
  rfl

/-- Property: the two actions on `Hom_C(M, L)` commute strictly. -/
theorem middle_app (d : D) (e : E) (m : M) :
    ((bimoduleStructure hM hL).middle d F e).hom.hom.natTrans.app m = 𝟙 _ :=
  rfl

/-- Property: a morphism of `D` acts on `F` by the images under `F` of its actions on the objects of
`M`, and it gives the morphisms `m ⊴ᵣ f` from `- ⊙ᵣ d` to `- ⊙ᵣ d'`. -/
theorem actionHomLeft_app {d d' : D} (f : d ⟶ d') (m : M) :
    ((bimoduleStructure hM hL).leftAction.actionHomLeft f F).hom.natTrans.app m =
      F.obj.toFunctor.map (((rightActionFunctor (C := C) hM).map f).hom.natTrans.app m) :=
  rfl

/-- Property: the functor from `D` to `Hom_C(M, M)` sends `d` to `- ⊙ᵣ d`. -/
theorem rightActionFunctor_obj (d : D) (m : M) :
    ((rightActionFunctor (C := C) hM).obj d).obj.toFunctor.obj m = m ⊙ᵣ d :=
  rfl

/-- Property: the structure isomorphisms of `- ⊙ᵣ d` are the middle associativity constraints. -/
theorem rightActionFunctor_lineator (d : D) (c : C) (m : M) :
    δₗ ((rightActionFunctor (C := C) hM).obj d).obj.toFunctor c m =
      (BimoduleCategory.middleAssocIso c m d).hom :=
  rfl

end Bimodule

section Regular

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Property: for the regular bimodule category of a tensor category `C` in the presentable setting
the functor from `C` to `Hom_C(C, C)` is full and faithful. -/
theorem full_and_faithful_rightActionFunctor (h : IsPrTensor k C) :
    let T := rightActionFunctor (k := k) (C := C) (D := C) (M := C)
      h.isCocontinuousBilinear_curriedTensor.2
    T.Full ∧ T.Faithful := by
  refine ⟨⟨fun {x y} η => ?_⟩, ⟨fun {x y} f g hfg => ?_⟩⟩
  · let φ : 𝟙_ C ⊗ x ⟶ 𝟙_ C ⊗ y := η.hom.natTrans.app (𝟙_ C)
    refine ⟨(λ_ x).inv ≫ φ ≫ (λ_ y).hom,
      ObjectProperty.hom_ext _ (moduleNatTrans_ext_unit ?_)⟩
    change 𝟙_ C ◁ ((λ_ x).inv ≫ φ ≫ (λ_ y).hom) = φ
    simp
  · have h₁ : 𝟙_ C ◁ f = 𝟙_ C ◁ g := congrArg (fun η => η.hom.natTrans.app (𝟙_ C)) hfg
    simpa using h₁

end Regular

end Published3.CocontinuousModuleFunctorSanity
