import Canon.TangleGeneral.Assembly.Proofs.BandExtended
import Canon.TangleGeneral.Assembly.Proofs.StepBottom
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedSlices

/-!
# Configurations of caps on a band with intervals of the last time

The boundary of a cap has varying intervals of the last time.  So configurations of caps are maps
out of the tangles labelled on the band with such intervals.  Labels receiving the band send these
to the bottom of the filtration, by absorbing the paths and taking products, so the maps out of
the bottom give sections of configurations, and over an object those constant there on the empty
tangles give sections of configurations constant there.

## Main definitions

* `TangleGeneral.timedBandLabels q π`, `timedBandSpace q π Z`: the band, and its configurations.
* `TangleGeneral.timedBandSection`, `timedFibreSection`: the sections of maps out of the bottom.

## Main results

* `TangleGeneral.fibration_timedBandLabel_timedBandRestrict`, `fibration_timedFibreLabel`.
* `TangleGeneral.timedFibreSection_incl`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (SlicedLabel forgetTime labelPlane absorbPath slicedPlane_absorbPath
  regularSub)
open TangleGeneral.DimensionOne (timedMap timedEmpty suspTimed lastTime constFibre constFibreι)
open TangleGeneral.Higher (Mark markedPart regularToBottom regularAttachedPoint)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]

/-- Maps of labels carry the empty tangles with intervals. -/
theorem timedEmpty_timedMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : C(X, Descent.Planes 0 k n)} {a' : C(Y, Descent.Planes 0 k n)} (f : C(X, Y))
    (hf : ∀ z, a' (f z) = a z) : timedEmpty a ≫ timedMap f hf = timedEmpty a' := by
  refine diagram_hom_ext fun K L I ↦ Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (emptyLabelled_map f hf) ((forgetTime k n).obj K)) L)
    (((DimensionOne.timeInit k n).app K).app L I)

/-- The empty slices with intervals are the empty tangles. -/
theorem timedEmpty_suspTimed :
    timedEmpty (labelPlane 0 k n) ≫ suspTimed k n ≫ (regularSub 0 k n).ι =
      Tang.empty 0 k (n + 1) := by
  refine diagram_hom_ext fun K L I ↦ ?_
  refine (TangSimplex.eq_empty_of_M_eq_empty _ ?_).trans
    (congrArg (TangSimplex.empty 0) (funext fun i ↦ ?_))
  · exact Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1.elim
  · refine Fin.lastCases (n := k + n) ?_ (fun j ↦ ?_) i
    · exact IntSimplex.snocFamily_last (K := fun i : Fin (k + n + 1) ↦ (K.unop i).len) _ _
    · exact IntSimplex.snocFamily_castSucc (K := fun i : Fin (k + n + 1) ↦ (K.unop i).len) _ _ j

variable (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
  (π : C(P × B, Descent.Planes 0 k n))

/-- **The tangles labelled on the band, with intervals of the last time.** -/
abbrev timedBandLabels : (Functor.Elements T)ᵒᵖ ⥤ Diagram (k + (n + 1)) :=
  extBandLabels q π ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n) ⋙
    tensorRight (lastTime k n ⋙ HigherBord.Int)

/-- The action of an operator is that of the map of labels. -/
theorem timedBandLabels_map {x y : (Functor.Elements T)ᵒᵖ} (f : x ⟶ y) :
    (timedBandLabels q π).map f = timedMap (pathMap (extBandAffine B f.unop.val.unop)
      fun z ↦ extBandPlanes_affine q π f.unop.val f.unop.property z) fun _ ↦ rfl :=
  rfl

/-- Its empty tangles. -/
def timedBandBase : (Functor.const _).obj (IntN (k + (n + 1))) ⟶ timedBandLabels q π where
  app x := timedEmpty (pathStart (extBandPlanes q π x.unop.2))
  naturality x y f := by
    rw [timedBandLabels_map]
    exact (Category.id_comp _).trans (timedEmpty_timedMap _ _).symm

/-- **The faces of the band with intervals meet over the empty tangles.** -/
theorem meetsOver_timedBandBase : MeetsOver (baseOver (timedBandBase q π)) := by
  refine meetsOver_baseOver _ (fun x ↦ DimensionOne.mono_timedEmpty _) (fun m s i ↦ ?_)
    (fun m s i K l y ↦ ?_) (fun m i j hij s s' h₁ h₂ K l y y' h ↦ ?_) fun m s i ↦ ?_
  · have : Mono ((extBandLabels q π).map (face s i)) := by
      rw [extBandLabels_map_face]
      exact mono_extFace i _
    exact (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun L ↦
      (mono_iff_injective _).2 fun _ _ h ↦ Prod.ext
        (Local.injective_app_of_mono ((extBandLabels q π).map (face s i)) _ L
          (congrArg Prod.fst h :))
        (congrArg Prod.snd h :)
  · rintro ⟨I, hI⟩
    exact ⟨I, Prod.ext (emptyLabelled_eq_of_map (a' := pathStart (extBandPlanes q π s))
      (pathMap (extFace B i) fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i).op rfl z)
      (fun _ ↦ rfl) y.1 _ (congrArg Prod.fst hI :).symm)
      (congrArg Prod.snd hI :)⟩
  · obtain ⟨z, hz, hz'⟩ := exists_extFace hij
      (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i.castSucc).op rfl z)
      (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ j.succ).op rfl z)
      (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ j).op h₁ z)
      (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i).op h₂ z) y.1 y'.1
      (congrArg Prod.fst h :)
    exact ⟨(z, y.2), Prod.ext hz rfl, Prod.ext hz' (congrArg Prod.snd h :)⟩
  · refine Local.isLocal_of_levelwise fun K ↦ ?_
    exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_extFace i
        (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i).op rfl z)
        ((forgetTime k n).obj K))).whiskerRight _

variable (Z : Diagram (k + (n + 1)))

/-- **The configurations with intervals of the last time.** -/
abbrev timedBandSpace : SSet.{0} :=
  singOver (prismedOver (timedBandLabels q π)) Z

/-- Their parameters. -/
abbrev timedBandLabel : timedBandSpace q π Z ⟶ T :=
  singOverLabel _ _

/-- Their restriction to the empty tangles. -/
abbrev timedBandRestrict : timedBandSpace q π Z ⟶ mapSpace (IntN (k + (n + 1))) Z :=
  singOverValue Z (baseOver (timedBandBase q π))

/-- **The configurations are fibred** over their parameters and their restrictions. -/
theorem fibration_timedBandLabel_timedBandRestrict (hZ : Local.IsTarget Z) :
    Fibration (lift (timedBandLabel q π Z) (timedBandRestrict q π Z)) :=
  (meetsOver_timedBandBase q π).fibration hZ

variable (w : Mark k n) (b : C(P × B, SlicedLabel 0 k n))
  (hb : ∀ z, labelPlane 0 k n (b z) = π z)

/-- Labels receiving the band receive it with intervals naturally. -/
theorem timedBandLabels_map_receive {x y : (Functor.Elements T)ᵒᵖ} (f : x ⟶ y) :
    (timedBandLabels q π).map f ≫
        timedMap (pathMap (b.comp (extBandMap q y.unop.2)) fun _ ↦ hb _) (fun _ ↦ rfl) =
      timedMap (a' := pathStart (labelPlane 0 k n))
        (pathMap (b.comp (extBandMap q x.unop.2)) fun _ ↦ hb _) (fun _ ↦ rfl) :=
  diagram_hom_ext fun _ L z ↦ Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (((extBandReceive q π (labelPlane 0 k n) b hb).naturality f).trans
      (Category.comp_id _)) _) L) z.1 :) rfl

/-- The labels receiving the band send it to the bottom of the filtration. -/
def timedBandReceive :
    timedBandLabels q π ⟶ (Functor.const _).obj (markedPart k n 0).toDiagram where
  app x :=
    timedMap (a' := pathStart (labelPlane 0 k n))
        (pathMap (b.comp (extBandMap q x.unop.2)) fun _ ↦ hb _) (fun _ ↦ rfl) ≫
      timedMap (a' := labelPlane 0 k n) (absorbPath _ _) (slicedPlane_absorbPath _ _) ≫
        suspTimed k n ≫ regularToBottom w
  naturality _ _ f :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (timedBandLabels_map_receive q π b hb f))).trans (Category.comp_id _).symm

/-- The empty tangles go to the empty tangles at the bottom. -/
theorem timedBandBase_receive (x : (Functor.Elements T)ᵒᵖ) :
    (timedBandBase q π).app x ≫ (timedBandReceive q π w b hb).app x =
      pushout.inl _ _ ≫ regularAttachedPoint k n w := by
  change timedEmpty _ ≫ timedMap _ _ ≫ timedMap _ _ ≫ suspTimed k n ≫ regularToBottom w = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (timedEmpty_timedMap _ _))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (timedEmpty_timedMap _ _))).trans ?_
  rw [regularAttachedPoint, pushout.inl_desc]
  refine (cancel_mono (markedPart k n 0).ι).1 ?_
  rw [Category.assoc, Category.assoc, Higher.regularToBottom_ι, Sub.lift_ι]
  refine Eq.trans ?_ (congrArg (· ≫ _) timedEmpty_suspTimed)
  simp only [Category.assoc]

/-- **The sections of maps out of the bottom.** -/
def timedBandSection :
    mapSpace (markedPart k n 0).toDiagram Z ⟶ sectionSpace (timedBandLabel q π Z) :=
  memberSection Z (receiveOver (timedBandReceive q π w b hb))

variable (C : HigherCat.NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **The configurations over an object.** -/
abbrev timedFibre : SSet.{0} :=
  pullback (timedBandRestrict q π (Canon.InjectiveReplacement.obj C))
    (Pointed.constPoint (IntN (k + (n + 1))) C x)

/-- They are configurations. -/
abbrev timedFibreι : timedFibre q π C x ⟶ timedBandSpace q π (Canon.InjectiveReplacement.obj C) :=
  pullback.fst _ _

/-- Their parameters. -/
abbrev timedFibreLabel : timedFibre q π C x ⟶ T :=
  timedFibreι q π C x ≫ timedBandLabel q π _

/-- **The configurations over an object are fibred over their parameters.** -/
theorem fibration_timedFibreLabel (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) : Fibration (timedFibreLabel q π C x) := by
  have := fibration_timedBandLabel_timedBandRestrict q π _ (Local.isTarget_replacement hC hK)
  exact fibration_fibreLabel _

/-- **The sections over an object.** -/
def timedFibreSection :
    constFibre (pushout.inl _ _ ≫ regularAttachedPoint k n w) x ⟶
      sectionSpace (timedFibreLabel q π C x) :=
  fibreSection (g := prismMap (pushout.inl _ _ ≫ regularAttachedPoint k n w)) _
    (receiveOver (timedBandReceive q π w b hb)) (baseOver (timedBandBase q π))
    (baseOver_receiveOver _ _ _ (timedBandBase_receive q π w b hb)) _

/-- They are those of the maps. -/
theorem timedFibreSection_incl :
    timedFibreSection q π w b hb C x ≫ sectionSpaceMap (timedFibreι q π C x) rfl =
      constFibreι (pushout.inl _ _ ≫ regularAttachedPoint k n w) x ≫
        timedBandSection q π (Canon.InjectiveReplacement.obj C) w b hb :=
  fibreSection_incl _ _ _ _ _

end TangleGeneral
