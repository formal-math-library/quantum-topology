/-
Whiskering by the point of an object.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UnitSurjectiveSnd
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# Whiskering by the point of an object

The point of an object is free of rank one over the object, so whiskering a 2-morphism by it does
not change the category of the 2-morphism. Hence over `RigidBrTens` a 2-morphism between rigid
1-morphisms is rigid when and only when it is so after whiskering by the point of the source.

* `BraidedDualizability.RigidField.isEquivalence_right_point`: the point is free on the unit.
* `BraidedDualizability.RigidField.exists_pointWhisker`: the whiskered 2-morphism.
* `BraidedDualizability.RigidField.isTwo_iff_pointWhisker`: the criterion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne

attribute [local instance] brBraided CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction

variable {k : Type u} [Field k]

/-- The right central functor of the point of an object is an equivalence onto its category. -/
theorem isEquivalence_right_point (X : BrTensCat k) :
    ((algBack (Objects.point X)).right ⋙
      Center.forget (algBack (Objects.point X)).carrier).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 X.carrier)
    (algBackIso (Objects.point X)).rightForget.symm

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀}

/-- Whiskering by the point of the source keeps the category of a 2-morphism. -/
theorem exists_pointWhisker {f g : i ⟶ j}
    (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g)) :
    ∃ Q, pointLabel P C₀ i ◁ twoMor P C₀ M =
        twoMor P C₀ (f := pointLabel P C₀ i ≫ f) (g := pointLabel P C₀ i ≫ g) Q ∧
      ∃ G : M.1.carrier ⥤ Q.1.carrier, G.IsEquivalence ∧ IsCocontinuousLinear k G := by
  obtain ⟨Q, ⟨h⟩, hQ⟩ := exists_whiskerLeft P C₀ (pointLabel P C₀ i) M
  exact ⟨Q, hQ, _, isEquivalence_hcomposite_snd (isEquivalence_right_point i.val.1) h,
    h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 _⟩

/-- Over `RigidBrTens` a 2-morphism between rigid 1-morphisms is rigid when and only when it is
so after whiskering by the point of the source. -/
theorem isTwo_iff_pointWhisker {f g : i ⟶ j}
    (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g))
    (Q : (⊤ : SubBrTens k).Two ((oneLabels P).label C₀ (pointLabel P C₀ i ≫ f))
      ((oneLabels P).label C₀ (pointLabel P C₀ i ≫ g)))
    (hQ : pointLabel P C₀ i ◁ twoMor P C₀ M = twoMor P C₀ Q) :
    HasEnoughCompactProjectives k M.1.carrier ↔ HasEnoughCompactProjectives k Q.1.carrier := by
  obtain ⟨Q', hQ', G, hG, hG'⟩ := exists_pointWhisker P M
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P (M := Q') (N := Q)
    (congrArg ((oneLabels P).cellHom C₀) (hQ'.symm.trans hQ))
  let F : Q'.1.carrier ⥤ Q.1.carrier := e.hom.toHom.toBimoduleFunctor.toFunctor
  let F' : Q.1.carrier ⥤ Q'.1.carrier := e.inv.toHom.toBimoduleFunctor.toFunctor
  let E : Q'.1.carrier ≌ Q.1.carrier := CategoryTheory.Equivalence.mk F F'
    { hom := e.unit.hom.1
      inv := e.unit.inv.1
      hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
    { hom := e.counit.hom.1
      inv := e.counit.inv.1
      hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
      inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }
  have : F.IsEquivalence := E.isEquivalence_functor
  have hF := e.hom.toHom.toBimoduleFunctor.isRightExactLinear
  let W : M.1.carrier ⥤ Q.1.carrier := G ⋙ F
  have hW : W.IsEquivalence := inferInstance
  have hWa : W.Additive :=
    (have := hG'.1; have : F.Additive := hF.1; inferInstanceAs (G ⋙ F).Additive)
  have hWl : W.Linear k :=
    (have := hG'.2.1; have : F.Linear k := hF.2.1; inferInstanceAs ((G ⋙ F).Linear k))
  refine ⟨PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k W, fun h => ?_⟩
  have : W.asEquivalence.functor.Additive := hWa
  have : W.asEquivalence.functor.Linear k := hWl
  have : W.inv.Additive := inferInstanceAs W.asEquivalence.inverse.Additive
  have : W.inv.Linear k := inferInstanceAs (W.asEquivalence.inverse.Linear k)
  exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k W.inv h

end BraidedDualizability.RigidField

end
