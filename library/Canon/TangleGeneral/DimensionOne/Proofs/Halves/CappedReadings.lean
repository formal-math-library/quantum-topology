import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CappedConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ConfigurationValues
import Canon.TangleGeneral.DimensionOne.Proofs.Step

/-!
# Capped configurations of families with minima, read on shapes

Over the signed turns a map out of the curves with minima gives capped configurations: their
configurations are those of its restriction to the curves without horizontal points, their caps
its values on the minima.  So shapes moving in the configurations with two colours or in the cell
are read from the capped configurations, as is a shape glued from such.

## Main definitions

* `TangleGeneral.DimensionOne.shapeReading f y`: a shape in two colours read from capped
  configurations.

## Main results

* `TangleGeneral.DimensionOne.signedFamily_shapeReading`: its values on families with minima.
* `TangleGeneral.DimensionOne.signedFamily_minimaSection_configurations`: the configurations.
* `TangleGeneral.DimensionOne.signedFamily_minimaSection_cap`: the caps.
* `TangleGeneral.DimensionOne.exists_reading_of_isPushout`: readings of glued shapes.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open Canon (mapSpace)
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceMap sectionSpaceMap_ι
  familySection)
open TangleGeneral.Local (Diagram toPairs)
open TangleGeneral.Generation (regularCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {S : SSet.{0}} (f : S ⟶ turns k) {V Z : Diagram (k + (0 + 1))}
  {a : cellBoundary k ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram}
  {j : (regularCurves k).toDiagram ⟶ V}
  {d : HigherCat.representable.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙
    tensorRight (turns k) ⟶ V}
  (h : a ≫ j = Functor.whiskerRight (HigherCat.representableBoundaryι _)
    (tensorRight (turns k)) ≫ d)
  (hv : configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
      (ihom (turns k)).map (extremumEnds k Z true) =
    mapSpace.precomp a Z ≫ (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom)

/-- What follows the configurations of sections is the family of what follows the sections. -/
theorem uncurry_sectionFamily {X Y W T : SSet.{0}} {π : Y ⟶ T} (q : X ⟶ sectionSpace π)
    (u : Y ⟶ W) : sectionFamily q ≫ u = uncurry (q ≫ sectionSpaceι π ≫ (ihom T).map u) := by
  rw [sectionFamily, ← uncurry_natural_right, Category.assoc]

/-- **The configurations of a family with minima** are those of its restriction. -/
theorem signedFamily_minimaSection_configurations :
    signedFamily f (minimaSection hv) (toPairs Z h) ≫ pullback.snd _ _ ≫
        pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫ snd _ _ =
      (f ⊗ₘ mapSpace.precomp j Z) ≫ readConfigurations (markedSlices k) Z := by
  rw [signedFamily, pullback.lift_snd_assoc, Category.assoc, uncurry_sectionFamily,
    (ihom (turns k)).map_comp, minimaSection, pairsSection, Category.assoc,
    reassoc_of% (cappedSection_ι_fst (configSection (markedSlices k) Z) (extremumEnds k Z true)
      (cellCaps k Z))]
  rw [pairsIso, asIso_hom, pullback.map, pullback.lift_fst_assoc, Category.comp_id,
    configSection, Glued.familySection_ι_map]
  have e : toPairs Z h ≫ pullback.fst _ _ = mapSpace.precomp j Z := pullback.lift_fst _ _ _
  rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.lift_snd,
    tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e,
    ← Category.assoc, ← tensorHom_def]

/-- **The caps of a family with minima** are its values on the minima. -/
theorem signedFamily_minimaSection_cap :
    signedFamily f (minimaSection hv) (toPairs Z h) ≫ pullback.snd _ _ ≫
        pullback.snd (extremumEnds k Z true) (cellCaps k Z) =
      valueAt (Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map f) ≫ d) := by
  rw [signedFamily, pullback.lift_snd_assoc, Category.assoc, uncurry_sectionFamily,
    minimaSection, pairsSection, Category.assoc, cappedSection_caps, pairsIso, asIso_hom,
    pullback.map, pullback.lift_snd, ← whiskerRight_valueAt, valueAt,
    Local.tensorEquiv_eq_member, uncurry_natural_left, Local.tensorMapIso, uncurry_curry]
  have e : toPairs Z h ≫ pullback.snd _ _ = mapSpace.precomp d Z := pullback.lift_snd _ _ _
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e]

variable {X : Diagram (k + (0 + 1))} (y : X ⋙ tensorRight S ⟶ timedLabelled (basePlanes k Bool))

variable (Z) in
/-- **A shape moving in two colours, read from capped configurations over parameters.** -/
def shapeReading : pullback f (cappedTurn k Z) ⟶ mapSpace X Z :=
  lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst (extremumEnds k Z true) (cellCaps k Z) ≫
    snd _ _ ≫ twoColoured k Z) ≫ valueAt y

/-- **On a family with minima this reading is the value of the family** on the shape next to its
parameters, labelled by the ends at their turns. -/
theorem signedFamily_shapeReading :
    signedFamily f (minimaSection hv) (toPairs Z h) ≫ shapeReading f Z y =
      valueAt (overParameter y ≫ Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
        ((tensoringRight SSet.{0}).map f) ≫ endsLabelled k ≫ markedSlices k ≫ j) := by
  rw [shapeReading, CartesianMonoidalCategory.comp_lift_assoc,
    reassoc_of% (signedFamily_minimaSection_configurations f h hv)]
  refine Eq.trans ?_ (lift_readConfigurations_valueAt (markedSlices k ≫ j) f y Z)
  refine congrArg (fun t ↦ lift t _ ≫ valueAt y) (pullback.lift_fst _ _ _) |>.trans ?_
  refine congrArg (fun t ↦ lift (fst S (mapSpace V Z)) t ≫ valueAt y) ?_
  simp only [readConfigurations, Canon.mapSpace.precomp_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def]
  exact congrArg (f ▷ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ twoColoured k Z) (Category.assoc _ _ _).symm))

/-- **A glued shape is read by gluing readings.**  If two parts of a shape are read by `γ₁`, `γ₂`
with one value on their overlap, then so is the shape. -/
theorem exists_reading_of_isPushout {J : Type} [SmallCategory J] {Z V A B C P : J ⥤ SSet.{0}}
    {a : A ⟶ B} {b : A ⟶ C} {u : B ⟶ P} {v : C ⟶ P} (sq : IsPushout a b u v) {Q : SSet.{0}}
    {S : SSet.{0}} {e : S ⊗ mapSpace V Z ⟶ Q} (g : P ⋙ tensorRight S ⟶ V)
    {γ₁ : Q ⟶ mapSpace B Z} {γ₂ : Q ⟶ mapSpace C Z}
    (w : γ₁ ≫ mapSpace.precomp a Z = γ₂ ≫ mapSpace.precomp b Z)
    (h₁ : e ≫ γ₁ = valueAt (Functor.whiskerRight u (tensorRight S) ≫ g))
    (h₂ : e ≫ γ₂ = valueAt (Functor.whiskerRight v (tensorRight S) ≫ g)) :
    ∃ γ : Q ⟶ mapSpace P Z, γ ≫ mapSpace.precomp u Z = γ₁ ∧ γ ≫ mapSpace.precomp v Z = γ₂ ∧
      e ≫ γ = mapSpace.tensorEquiv P Z S _ (mapSpace.precomp g Z) := by
  have sq' := Canon.mapSpace.isPullback_precomp sq Z
  refine ⟨sq'.lift γ₁ γ₂ w, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _, sq'.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq'.lift_fst, h₁, ← valueAt_precomp]
    rfl
  · rw [Category.assoc, sq'.lift_snd, h₂, ← valueAt_precomp]
    rfl

end TangleGeneral.DimensionOne
