/-
Tests for the bimodule category of cocontinuous module functors.
-/
import Canon.Lemmas.PrTensor.PrComparison
import Canon.Lemmas.Published5.ModuleFunctorPresentable
import Canon.Lemmas.Published5.UnitEvaluation
import Canon.Published5.CocontinuousModuleFunctor.Bimodule
import Canon.Published5.CocontinuousModuleFunctor.Category.Sanity
import Canon.Published5.CocontinuousModuleFunctor.Unit

/-!
# Tests for `Canon.Published5.CocontinuousModuleFunctor.Bimodule`

* The two actions on `Fun_C(M, N)` are linear and preserve small colimits in each variable, and the
  category is locally presentable if `C` is cp-rigid and `M` has enough compact projectives.
* For `M = C` evaluation at the unit object is an equivalence of bimodule categories from
  `Fun_C(C, N)` to `N`.
* On the identity functor of a bimodule category an object acts from the left as it acts from the
  right. The functors `m ↦ m ⊙ᵣ d` are the values of a functor of bimodule categories from `D` to
  `Fun_C(M, M)`.
* The actions and the middle associators are those of the category `LeftModuleFunctor` of right
  exact module functors.
-/

namespace Published5.CocontinuousModuleFunctor

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

section Linear

/-- The left action on `Fun_C(M, N)` is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_leftAction (M : BimodCatB C D) (N : BimodCatB C E) :
    IsCocontinuousBilinear k
      (MonoidalLeftAction.curriedAction D.carrier (CocontinuousModuleFunctor M N)) :=
  leftAction_isCocontinuousBilinear M N

/-- The right action on `Fun_C(M, N)` is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_rightAction (M : BimodCatB C D) (N : BimodCatB C E) :
    IsCocontinuousBilinear k
      (MonoidalRightAction.curriedAction E.carrier (CocontinuousModuleFunctor M N)) :=
  rightAction_isCocontinuousBilinear M N

/-- If `C` is cp-rigid and `M` has enough compact projectives, then `Fun_C(M, N)` is locally
presentable, so that it is again a bimodule category in the presentable setting. -/
theorem isLocallyPresentable_cocontinuousModuleFunctor (M : BimodCatB C D) (N : BimodCatB C E)
    (hC : IsCpRigid k C.carrier) (hM : HasEnoughCompactProjectives k M.carrier) :
    IsLocallyPresentable.{u} (CocontinuousModuleFunctor M N) :=
  isLocallyPresentable hC hM

end Linear

section Examples

/-- For every bimodule category `N` over a tensor category `C`, evaluation at the unit object is an
equivalence of bimodule categories from `Fun_C(C, N)` to `N`. -/
theorem exists_bimoduleFunctor_isEquivalence (N : BimodCatB C E) :
    ∃ Φ : TensorCat.BimoduleFunctor k C.carrier E.carrier
        (CocontinuousModuleFunctor (BimodCatB.regular C) N) N.carrier,
      Φ.toFunctor.IsEquivalence ∧ ∀ F, Φ.toFunctor.obj F = F.functor.obj (𝟙_ C.carrier) :=
  ⟨evalUnitBimoduleFunctor N, inferInstanceAs (evalUnitEquivalence N).functor.IsEquivalence,
    fun _ => rfl⟩

/-- An object acts on the identity functor of a bimodule category from the left in the same way as
from the right. -/
theorem nonempty_leftAction_id_iso_rightAction_id (M : BimodCatB C D) (d : D.carrier) :
    Nonempty (d ⊙ₗ id M ≅ id M ⊙ᵣ d) :=
  ⟨rightUnitor (actionRight M d) ≪≫ (leftUnitor (actionRight M d)).symm⟩

/-- The right action of `D` on `M` is a functor of bimodule categories from `D` to `Fun_C(M, M)`. -/
theorem exists_bimoduleFunctor_obj_obj (M : BimodCatB C D) :
    ∃ Φ : TensorCat.BimoduleFunctor k D.carrier D.carrier D.carrier (CocontinuousModuleFunctor M M),
      ∀ d m, (Φ.toFunctor.obj d).functor.obj m = m ⊙ᵣ d :=
  ⟨unitBimoduleFunctor M, fun _ _ => rfl⟩

end Examples

section RightExact

variable (M : BimodCatB C D) (N : BimodCatB C E)

/-- The middle associators of a bimodule category in the presentable setting, as a bimodule
action. -/
@[reducible]
def bimoduleAction : BimoduleAction C.carrier D.carrier M.carrier :=
  PrTensorLemmas.bimoduleActionOfBimoduleCategory C.carrier D.carrier M.carrier

attribute [local instance] bimoduleAction

/-- Acting with an object from the right is additive. -/
theorem additive_actionRight (d : D.carrier) :
    (MonoidalRightAction.actionRight M.carrier d).Additive :=
  (M.rightAction_bilinear.1 d).1

/-- Acting with an object from the right is linear. -/
theorem linear_actionRight (d : D.carrier) :
    have := additive_actionRight M
    (MonoidalRightAction.actionRight M.carrier d).Linear k :=
  (M.rightAction_bilinear.1 d).2.1

/-- Acting with an object from the right preserves finite colimits. -/
theorem preservesFiniteColimits_actionRight (d : D.carrier) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M.carrier d) :=
  have := (M.rightAction_bilinear.1 d).2.2
  inferInstance

attribute [local instance] additive_actionRight linear_actionRight
  preservesFiniteColimits_actionRight

/-- The inclusion of `Fun_C(M, N)` in the category of right exact module functors is compatible with
the two actions, on objects. -/
theorem toLeftModuleFunctor_obj_action (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (e : E.carrier) :
    (toLeftModuleFunctor M N).obj (d ⊙ₗ F) = d ⊙ₗ (toLeftModuleFunctor M N).obj F ∧
      (toLeftModuleFunctor M N).obj (F ⊙ᵣ e) = (toLeftModuleFunctor M N).obj F ⊙ᵣ e :=
  ⟨rfl, rfl⟩

/-- The inclusion of `Fun_C(M, N)` in the category of right exact module functors is compatible with
the two actions, on morphisms. -/
theorem toLeftModuleFunctor_map_action (d : D.carrier) {F G : CocontinuousModuleFunctor M N}
    (η : F ⟶ G) (e : E.carrier) :
    (toLeftModuleFunctor M N).map (d ⊴ₗ η) = d ⊴ₗ (toLeftModuleFunctor M N).map η ∧
      (toLeftModuleFunctor M N).map (η ⊵ᵣ e) = (toLeftModuleFunctor M N).map η ⊵ᵣ e :=
  ⟨Subtype.ext (NatTrans.ext (funext fun m => natTrans_actionHomRight_app d m η)),
    Subtype.ext (NatTrans.ext (funext fun m => natTrans_rightActionHomLeft_app e m η))⟩

/-- The inclusion of `Fun_C(M, N)` in the category of right exact module functors is compatible with
the middle associators. -/
theorem toLeftModuleFunctor_map_middleAssocIso (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (e : E.carrier) :
    (toLeftModuleFunctor M N).map (TensorCat.BimoduleCategory.middleAssocIso d F e).hom =
      (BimoduleAction.middleAssoc d ((toLeftModuleFunctor M N).obj F) e).hom :=
  Subtype.ext (NatTrans.ext (funext fun m => natTrans_middleAssocIso_hom_app d F e m))

end RightExact

end Published5.CocontinuousModuleFunctor
