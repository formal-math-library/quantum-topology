import Canon.TangleGeneral.Assembly.Proofs.BandValues
import Canon.TangleGeneral.Assembly.Proofs.StepLabelPart

/-!
# The squares of a band inside a part of the labels

Theories over the simplices of planes of a band inside a part of the labels are the values over
the part pulled back to the band, and configurations over parameters pull back to the band along
its projection.  A theory read over the part restricts on the band to the band values of its
configurations.

## Main definitions

* `TangleGeneral.bandToPart c π j i`: values on the band as values on the part.

## Main results

* `TangleGeneral.isPullback_bandToPart`: the square of values.
* `TangleGeneral.fibreSection_bandValue_partReading`: configurations read on the band.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Descent (Planes singularSpace valueSpace singPlanes proj planeMembers
  membersBase)
open TangleGeneral.Glued (elementDegree prismMap fibreSection sectionSpaceMap
  sectionSpaceRestrict element)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X : Type} [TopologicalSpace X] (π : C(X, Planes r e n)) {L E : SSet.{0}}
  (j : L ⟶ singularSpace X) (i : E ⟶ L)

/-- The values on the band as values over the labels. -/
def bandToValues : pullback (proj r c) ((i ≫ j) ≫ singPlanes π) ⟶ valueSpace c π :=
  pullback.map _ _ _ _ (𝟙 _) (i ≫ j) (𝟙 _) (by simp) (by simp)

/-- They are the theories over the planes. -/
theorem bandToValues_fst :
    bandToValues c π j i ≫ pullback.fst (proj r c) (singPlanes π) = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The values on the band pull back from those over the labels. -/
theorem isPullback_bandToValues :
    IsPullback (pullback.snd (proj r c) ((i ≫ j) ≫ singPlanes π)) (bandToValues c π j i) (i ≫ j)
      (pullback.snd (proj r c) (singPlanes π)) :=
  (IsPullback.of_right ((bandToValues_fst c π j i).symm ▸ IsPullback.of_hasPullback _ _)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (proj r c) (singPlanes π))).flip

/-- **The values on the band as values on the part.** -/
def bandToPart : pullback (proj r c) ((i ≫ j) ≫ singPlanes π) ⟶
    pullback (pullback.snd (proj r c) (singPlanes π)) j :=
  pullback.lift (bandToValues c π j i) (pullback.snd _ _ ≫ i)
    ((isPullback_bandToValues c π j i).w.symm.trans (Category.assoc _ _ _).symm)

/-- Over the labels they are those on the band. -/
theorem bandToPart_fst : bandToPart c π j i ≫ pullback.fst _ _ = bandToValues c π j i :=
  pullback.lift_fst _ _ _

/-- **The square of values on the band.** -/
theorem isPullback_bandToPart :
    IsPullback (pullback.snd (proj r c) ((i ≫ j) ≫ singPlanes π)) (bandToPart c π j i) i
      (partValues c π j) :=
  IsPullback.of_bot ((bandToPart_fst c π j i).symm ▸ isPullback_bandToValues c π j i)
    (pullback.lift_snd _ _ _).symm (isPullback_partValues c π j)

/-- The section over the part of a theory restricts to its section over the band. -/
theorem partReading_restrict_band :
    partReading c π j ≫ sectionSpaceRestrict (isPullback_bandToPart c π j i) =
      Descent.reading c π ≫ sectionSpaceRestrict (isPullback_bandToValues c π j i) :=
  (Category.assoc _ _ _).trans (congrArg (Descent.reading c π ≫ ·)
    (Glued.sectionSpaceRestrict_comp _ _ _ rfl (bandToPart_fst c π j i)))

variable {T : SSet.{0}} {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n)}
  (α : elementDegree T ⋙ prism (HigherBord.IntN (e + n)) ⟶ P) (q : E ⟶ T)
  (φ : planeMembers ((i ≫ j) ≫ singPlanes π) ⟶ (CategoryOfElements.map q).op ⋙ P)
  (hφ : ∀ s, (membersBase ((i ≫ j) ≫ singPlanes π)).app s ≫ φ.app s =
    α.app ((CategoryOfElements.map q).op.obj s))
  (f : P ⟶ elementDegree T ⋙ prism (Labelled (pathStart π)))
  (hf : α ≫ f = Functor.whiskerLeft (elementDegree T) (prismMap (emptyLabelled (pathStart π))))
  (hφf : ∀ {L' : SimplexCategoryᵒᵖ} (s : E.obj L'),
    φ.app (element s) ≫ f.app (element (q.app L' s)) = Descent.simplexIncl π ((i ≫ j).app L' s))

include hφf in
/-- **Configurations of a theory read on the band** are its section over the part, restricted to
the band. -/
theorem fibreSection_bandValue_partReading :
    fibreSection Z f α hf (SSet.const (X := Δ[0]) (mapSpace.ofHom c)) ≫
        sectionSpaceRestrict (IsPullback.of_hasPullback (configurationsLabel c α) q).flip ≫
        sectionSpaceMap (bandValue c α q ((i ≫ j) ≫ singPlanes π) φ hφ)
          (bandValue_snd c α q _ φ hφ) =
      partReading c π j ≫ sectionSpaceRestrict (isPullback_bandToPart c π j i) := by
  rw [partReading_restrict_band]
  exact fibreSection_bandValue c α q (i ≫ j) φ hφ f hf hφf _ (bandToValues_fst c π j i)

end TangleGeneral
