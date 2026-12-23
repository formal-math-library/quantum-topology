import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangle
import Canon.PrTensor.Presentation.Proofs.Model.RelativeTransport

/-!
# Triangle collages of composed bimodule categories

A cocontinuous balanced functor of presentable bimodule categories compatible with the outer
actions gives a collage on `[2]` of codes, whose edges are the collages of the three bimodule
categories; it is a Morita diagram when the functor is a balanced Deligne–Kelly product.

## Main definitions

* `BraidedDualizability.TensModel.BimoduleBalancedFunctor.collage`: the triangle collage.

## Main results

* `BraidedDualizability.TensModel.BimoduleBalancedFunctor.isMoritaDiagram_collage`: it is a
  Morita diagram if the balanced functor is universal.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

universe u

/-- A left action is determined by its objects, its action on morphisms of either kind and its
constraints. -/
theorem leftAction_ext_of_heq {C D : Type*} [Category C] [Category D] {P Q : MonoidalCategory C}
    (monoidal : P = Q) {I : @MonoidalLeftAction C D _ _ P}
    {J : @MonoidalLeftAction C D _ _ Q} (obj : I.actionObj = J.actionObj)
    (left : HEq (@I.actionHomLeft) (@J.actionHomLeft))
    (right : HEq (@I.actionHomRight) (@J.actionHomRight))
    (assoc : HEq (@I.actionAssocIso) (@J.actionAssocIso))
    (unit : HEq (@I.actionUnitIso) (@J.actionUnitIso)) : HEq I J := by
  subst monoidal
  obtain @⟨⟨o, hl, hr, h, a, u⟩, d, _⟩ := I
  obtain @⟨⟨o', hl', hr', h', a', u'⟩, d', _⟩ := J
  cases obj; cases left; cases right; cases assoc; cases unit
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact (d f g).trans (d' f g).symm
  rfl

/-- A right action is determined by its objects, its action on morphisms of either kind and its
constraints. -/
theorem rightAction_ext_of_heq {C D : Type*} [Category C] [Category D] {P Q : MonoidalCategory C}
    (monoidal : P = Q) {I : @MonoidalRightAction C D _ _ P}
    {J : @MonoidalRightAction C D _ _ Q} (obj : I.actionObj = J.actionObj)
    (left : HEq (@I.actionHomLeft) (@J.actionHomLeft))
    (right : HEq (@I.actionHomRight) (@J.actionHomRight))
    (assoc : HEq (@I.actionAssocIso) (@J.actionAssocIso))
    (unit : HEq (@I.actionUnitIso) (@J.actionUnitIso)) : HEq I J := by
  subst monoidal
  obtain @⟨⟨o, hr, hl, h, a, u⟩, d, _⟩ := I
  obtain @⟨⟨o', hr', hl', h', a', u'⟩, d', _⟩ := J
  cases obj; cases left; cases right; cases assoc; cases unit
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact (d f g).trans (d' f g).symm
  rfl

namespace Collage

variable {k : Type u} [Field k] {A B C M N R : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [IB : MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalLeftAction A.Obj M.Obj] [IR : MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj] [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [IL : MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj] [IsCocontinuousBimodule B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj] [IsCocontinuousBimodule A.Obj C.Obj R.Obj]
  (F : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj)

attribute [local instance] monoidal leftAction rightAction

/-- The middle composition in the collage of a composite is universal when the balanced functor
is a balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_composite (hc : IsCocontinuousBilinear k F.toFunctor)
    (hF : F.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    ((composite A B C M N R F hc).balanced (i := 0) (j := 1) (l := 2)
      (by decide) (by decide)).IsBalancedDeligneKellyProduct := by
  obtain ⟨⟨f₀, r₁, r₂, b₀, n₁, n₂, n₃, p, t⟩, hF₀, hFe⟩ :
      ∃ F₀ : BalancedFunctor k B.Obj M.Obj N.Obj R.Obj,
        F₀.IsBalancedDeligneKellyProduct ∧ F₀ = F.toBalancedFunctor := ⟨_, hF, rfl⟩
  have key : ∀ (I : MonoidalCategory B.Obj) (J : @MonoidalLeftAction B.Obj N.Obj _ _ I)
      (K : @MonoidalRightAction B.Obj M.Obj _ _ I)
      (G : @BalancedFunctor k _ B.Obj _ I M.Obj _ _ _ K N.Obj _ _ _ J R.Obj _ _ _),
      I = IB → HEq J IL → HEq K IR → G.toFunctor = f₀ → HEq (@G.balance) @b₀ →
      G.IsBalancedDeligneKellyProduct := by
    intro I J K G hI hl hr hf hb
    subst hI
    cases hl; cases hr; cases G; cases hf; cases hb
    exact hF₀
  have hB : (composite A B C M N R F hc).monoidal 1 = IB :=
    monoidalCategory_ext_of_heq rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl
  refine key _ _ _ _ hB ?_ ?_ ?_ ?_
  · exact leftAction_ext_of_heq (J := IL) hB rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  · exact rightAction_ext_of_heq (J := IR) hB rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  · exact (congrArg BalancedFunctor.toFunctor hFe).symm
  · exact (congr_arg_heq (fun G ↦ G.balance) hFe).symm

/-- The collage of a balanced Deligne–Kelly product of coded bimodule categories is a diagram of
the Morita 3-category. -/
theorem isMoritaDiagram_composite (hc : IsCocontinuousBilinear k F.toFunctor)
    (hF : F.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    (composite A B C M N R F hc).IsMoritaDiagram := by
  refine Collage.isMoritaDiagram_of_ne _ fun {i j l} h h' hij hjl ↦ ?_
  obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at *
  exact isBalancedDeligneKellyProduct_composite F hc hF

end Collage

namespace BimoduleBalancedFunctor

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule C D} {N : Canon.TensorCatBimodule D E}
  {R : Canon.TensorCatBimodule C E}
  (B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
  (hc : IsCocontinuousBilinear k B.toFunctor)

/-- The collage on `[2]` of a cocontinuous balanced functor of bimodule categories compatible with
the outer actions. -/
def collage : CollageData k ⦋2⦌ :=
  Collage.composite (TensorCat.code C) (TensorCat.code D) (TensorCat.code E)
    (TensorCatBimodule.code M) (TensorCatBimodule.code N) (TensorCatBimodule.code R) (coded B)
    (isCocontinuousBilinear_coded hc)

/-- The first face of the collage of a balanced functor is that of the first bimodule category. -/
theorem collage_first :
    (collage B hc).pullback (SimplexCategory.δ 2) = TensorCatBimodule.collage M :=
  Collage.composite_pullback_first (TensorCat.code C) (TensorCat.code D) (TensorCat.code E)
    (TensorCatBimodule.code M) (TensorCatBimodule.code N) (TensorCatBimodule.code R) (coded B)
    (isCocontinuousBilinear_coded hc)

/-- The second face of the collage of a balanced functor is that of the second bimodule
category. -/
theorem collage_second :
    (collage B hc).pullback (SimplexCategory.δ 0) = TensorCatBimodule.collage N :=
  Collage.composite_pullback_second (TensorCat.code C) (TensorCat.code D) (TensorCat.code E)
    (TensorCatBimodule.code M) (TensorCatBimodule.code N) (TensorCatBimodule.code R) (coded B)
    (isCocontinuousBilinear_coded hc)

/-- The middle face of the collage of a balanced functor is that of its target. -/
theorem collage_composed :
    (collage B hc).pullback (SimplexCategory.δ 1) = TensorCatBimodule.collage R :=
  Collage.composite_pullback_composed (TensorCat.code C) (TensorCat.code D) (TensorCat.code E)
    (TensorCatBimodule.code M) (TensorCatBimodule.code N) (TensorCatBimodule.code R) (coded B)
    (isCocontinuousBilinear_coded hc)

/-- The collage of a balanced Deligne–Kelly product of bimodule categories is a diagram of the
Morita 3-category. -/
theorem isMoritaDiagram_collage (hB : B.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    (collage B hc).IsMoritaDiagram :=
  Collage.isMoritaDiagram_composite (coded B) (isCocontinuousBilinear_coded hc)
    (isBalancedDeligneKellyProduct_coded B hB)

end BimoduleBalancedFunctor

end BraidedDualizability.TensModel

end
