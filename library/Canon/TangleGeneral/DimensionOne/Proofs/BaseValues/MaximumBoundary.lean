import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CappedConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Origin
import Canon.TangleGeneral.Glued.Proofs.FamilyMembers

/-!
# The attaching map of maxima from configurations over the turns

On the boundary of its cell a maximum is, with zero mark, the labelled slice of its two ends,
each labelled by its vertical.  So over the signed turns the restriction of maps out of the curves
with minima along the attaching map of the maxima only depends on the configurations that they
prescribe over the turns.

## Main results

* `TangleGeneral.DimensionOne.boundaryFamily_reading`: they are read as the attaching map.
* `TangleGeneral.DimensionOne.signedFamily_minimaSection`: on the sections of theories with
  minima the ends over the signed turns are those of the attaching map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HigherBord HigherTangle
open Canon (mapSpace)
open TangleGeneral.Generation (Turn forgetSign regularCurves minimaCurves
  regularCurves_le_minimaCurves)
open TangleGeneral.Glued
open TangleGeneral.Local (Diagram Sub prism prismed graphApp member)
open TangleGeneral.Slices (labelPlane)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- **The ends of the maxima are read as the attaching map.** -/
theorem boundaryFamily_reading {m : SimplexCategory} (s : (signedTurns k).obj (op m)) :
    (boundaryFamily k false).app m ((forgetSign 0 k).app (op m) s) ≫
        timedMap (turnLabels ((forgetSign 0 k).app (op m) s)) (fun _ ↦ rfl) ≫ markedSlices k ≫
          Sub.homOfLE (regularCurves_le_minimaCurves k) =
      simplexOfParams (cellBoundary k) s ≫ maximumAttaching k := by
  induction m using SimplexCategory.rec with | _ m => ?_
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  let θ := SSet.stdSimplex.objEquiv z.2
  let mk : C(ExtSimplex m, Bool) :=
    ContinuousMap.snd.comp (show C(ExtSimplex m, Turn 0 k × Bool) from s.1)
  refine (turnExtremum_boundary ((forgetSign 0 k).app (op ⦋m⦌) s) false mk z).symm.trans ?_
  exact congrArg (Generation.MarkedSimplex.reindex fun i ↦ (z.1.1.down i).toOrderHom)
    ((Generation.maximumFamily k).member_map θ.op s).symm

variable {A R R' Z : Diagram (k + (0 + 1))} {S : SSet.{0}}

/-- **Restriction along a map read by a family over the turns** takes the configurations
prescribed at the turns of the parameters to their values along the family. -/
theorem whiskerRight_readConfigurations_pull (f : S ⟶ turns k)
    (Φ : SimplexFamily (turns k) (prism A) (configFamily k))
    (g : timedLabelled (labelPlane 0 k 0) ⟶ R) (j : R ⟶ R') (v : A ⋙ tensorRight S ⟶ R')
    (h : ∀ m (s : S.obj (op m)), Φ.app m (f.app (op m) s) ≫
      timedMap (turnLabels (f.app (op m) s)) (fun _ ↦ rfl) ≫ g ≫ j = simplexOfParams A s ≫ v) :
    f ▷ mapSpace R' Z ≫ turns k ◁ mapSpace.precomp j Z ≫
        lift (fst (turns k) (mapSpace R Z)) (readConfigurations g Z) ≫ Φ.graph.pull Z =
      mapSpace.tensorEquiv A Z S _ (mapSpace.precomp v Z) := by
  rw [Local.tensorEquiv_eq_member]
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Eq.trans ?_ (member_app l (x.1, (mapSpace.precomp v Z).app l x.2)).symm
  have e : Φ.graph.app l.unop (f.app l x.1) ≫ (turnReading k).app l.unop (f.app l x.1) ≫
      (prismMap g).app l.unop ≫ (prismMap j).app l.unop =
        graphApp (simplexOfParams A (m := l.unop) x.1) ≫ (prismMap v).app l.unop :=
    diagram_hom_ext fun K L z ↦ by
      refine Prod.ext ?_ rfl
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (h l.unop x.1) K) L) z
  have e' := congrArg (· ≫ (x.2 : R' ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z)) e
  exact (by simpa only [Category.assoc] using e' :)

/-- **The boundaries over the signed turns of sections prescribed by curves with minima** are
those of the attaching map of the maxima. -/
theorem signedFamily_extremumEnds {Q X : SSet.{0}} {π : Q ⟶ turns k} (q : X ⟶ sectionSpace π)
    (a : Q ⟶ turns k ⊗ configurations k Z) (r : X ⟶ mapSpace (regularCurves k).toDiagram Z)
    (hq : q ≫ sectionSpaceι π ≫ (ihom (turns k)).map a =
      r ≫ configSection (markedSlices k) Z ≫ sectionSpaceι _)
    (γ : mapSpace (minimaCurves k).toDiagram Z ⟶ X)
    (hγ : γ ≫ r = mapSpace.precomp (Sub.homOfLE (regularCurves_le_minimaCurves k)) Z) :
    signedFamily (forgetSign 0 k) q γ ≫ pullback.snd _ _ ≫ a ≫ extremumEnds k Z false =
      mapSpace.tensorEquiv (cellEdge k) Z (signedTurns k) _
        (mapSpace.precomp (maximumAttaching k) Z) := by
  refine Eq.trans ?_ (whiskerRight_readConfigurations_pull (forgetSign 0 k) (boundaryFamily k false)
    (markedSlices k) _ (maximumAttaching k) fun m s ↦ boundaryFamily_reading s)
  have hv : sectionFamily q ≫ a ≫ extremumEnds k Z false = turns k ◁ r ≫
      lift (fst _ _) (readConfigurations (markedSlices k) Z) ≫ extremumEnds k Z false := by
    rw [sectionFamily, ← uncurry_natural_right, Category.assoc, Functor.map_comp,
      reassoc_of% hq, configSection, familySection_ι_map, uncurry_natural_left, uncurry_curry]
  rw [signedFamily, pullback.lift_snd_assoc, Category.assoc, hv, tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hγ]
  rfl

/-- **The ends of the maxima on the sections of theories with minima** are the boundaries that
the attaching map of the maxima gives over the signed turns. -/
theorem signedFamily_minimaSection
    {a : cellBoundary k ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram}
    (hv : configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
        (ihom (turns k)).map (extremumEnds k Z true) =
      mapSpace.precomp a Z ≫ (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom)
    (γ : mapSpace (minimaCurves k).toDiagram Z ⟶ pullback (mapSpace.precomp a Z)
      (mapSpace.precomp (Functor.whiskerRight
        (HigherCat.representableBoundaryι _) (tensorRight (turns k))) Z))
    (hγ : γ ≫ pullback.fst _ _ =
      mapSpace.precomp (Sub.homOfLE (regularCurves_le_minimaCurves k)) Z) :
    signedFamily (forgetSign 0 k) (minimaSection hv) γ ≫ signedEnds k Z =
      mapSpace.tensorEquiv (cellEdge k) Z (signedTurns k) _
        (mapSpace.precomp (maximumAttaching k) Z) := by
  refine signedFamily_extremumEnds _ _ (pullback.fst _ _) ?_ γ hγ
  rw [minimaSection, pairsSection, Category.assoc, cappedSection_ι_fst, ← Category.assoc, pairsIso,
    asIso_hom, pullback.lift_fst, Category.comp_id]

end TangleGeneral.DimensionOne
