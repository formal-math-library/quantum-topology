import Canon.TangleGeneral.Assembly.Proofs.StepBandTimed
import Canon.TangleGeneral.Glued.Proofs.SingularOverTranspose

/-!
# Configurations on a band with intervals, read in the truncation

Configurations on the band over extended simplices restrict to the band over standard simplices,
with the intervals of the framed point in the last time.  As the maps out of a diagram read in one
more direction are those into the truncation, the configurations over an object give configurations
on the band in the truncation over its constant theory, over the same parameters, and the sections
of a theory on the bottom go to those of its theory on labelled tangles.

## Main definitions

* `TangleGeneral.bandCompare q π C x`: the map of the configurations over an object.

## Main results

* `TangleGeneral.bandCompare_label`: it keeps the parameters.
* `TangleGeneral.timedFibreSection_bandCompare`: compatibility with the sections.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (SlicedLabel forgetTime timeIntervals labelPlane absorbPath
  slicedPlane_absorbPath)
open TangleGeneral.DimensionOne (timedMap suspTimed constFibre constFibreι withPointTime)
open TangleGeneral.Higher (Mark markedPart regularToBottom regularAttachedPoint)
open TangleGeneral.Local (Diagram prism)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ}

/-- A map out of a diagram read in one more direction, on the products with the simplices. -/
def prismRead {A : Diagram (k + n)} {A' : Diagram (k + (n + 1))}
    (u : forgetTime k n ⋙ A ⟶ A') :
    prism A ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n) ⟶ prism A' where
  app m := Functor.whiskerRight u (tensorRight (SSet.stdSimplex.obj m))
  naturality _ _ _ := diagram_hom_ext fun _ _ _ ↦ rfl

/-- The adjunction of reading in one more direction. -/
abbrev readAdjunction (k n : ℕ) :
    (Functor.whiskeringLeft _ _ SSet.{0}).obj (initFunctor (k + n)).op ⊣
      (Functor.whiskeringLeft _ _ SSet.{0}).obj (appendZeroFunctor (k + n) 1).op :=
  (appendInitAdjunction (k + n)).whiskerLeft SSet.{0}

/-- Transposition on the products with the simplices is restriction and the adjunction. -/
theorem singTranspose_prismRead {A : Diagram (k + n)} {A' : Diagram (k + (n + 1))}
    (u : forgetTime k n ⋙ A ⟶ A') (Z : Diagram (k + (n + 1))) :
    singTranspose (readAdjunction k n) (prismRead u) Z =
      mapSpace.precomp u Z ≫ (mapSpace.adjointIso (readAdjunction k n) A Z).inv :=
  rfl

variable {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
  (π : C(P × B, Descent.Planes 0 k n))

/-- **The tangles on the band over standard simplices, with the intervals of the framed point.** -/
def bandMember :
    prismedOver (bandLabels (q ≫ extSing.toSing P) π) ⋙
        (Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n) ⟶
      prismedOver (timedBandLabels q π) where
  app x := Functor.whiskerRight
    (Functor.whiskerLeft (forgetTime k n) ((stdBand q π).app x) ≫ withPointTime _) (tensorRight _)
  naturality x y f := by
    refine diagram_hom_ext fun K L z ↦ Prod.ext (Prod.ext ?_ rfl) rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((stdBand q π).naturality f) ((forgetTime k n).obj K)) L) z.1

/-- It carries the empty tangles to those with the intervals of the framed point. -/
theorem bandMember_base (x : (Functor.Elements T)ᵒᵖ) :
    ((Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n)).map
        ((baseOver (bandBase (q ≫ extSing.toSing P) π)).app x) ≫ (bandMember q π).app x =
      (prismRead (timeIntervals k n)).app ((elementDegree T).obj x) ≫
        (baseOver (timedBandBase q π)).app x := by
  refine diagram_hom_ext fun K L z ↦ Prod.ext ?_ rfl
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (DimensionOne.emptyLabelled_withPointTime (pathStart (extBandPlanes q π x.unop.2))) K) L) z.1)
  exact congrArg (((withPointTime _).app K).app L) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (emptyLabelled_map (pathMap (stdPart B x.unop.1.unop.len)
      fun y ↦ congrArg π (extBandMap_stdPart q x.unop.2 y)) fun _ ↦ rfl)
        ((forgetTime k n).obj K)) L) z.1)

variable (C : NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- The constant map at the object transposes to the constant theory in the truncation. -/
theorem constPoint_singTranspose :
    Pointed.constPoint (IntN (k + (n + 1))) C x ≫
        singTranspose (readAdjunction k n) (prismRead (timeIntervals k n))
          (Canon.InjectiveReplacement.obj C) =
      SSet.const (mapSpace.ofHom (truncatedBase (e := k) (n := n) C x)) := by
  rw [singTranspose_prismRead, Slices.constPoint_eq_const]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((SSet.const_comp _ _).trans
    (congrArg SSet.const ((Canon.mapSpace.precomp_ofHom _ _).trans
      (congrArg mapSpace.ofHom (NUpleSimplicialSpace.comp_constAt _ _))))))).trans ?_
  exact (SSet.const_comp _ _).trans
    (congrArg SSet.const (Slices.adjointIso_inv_ofHom_constAt _ _ _))

/-- **The configurations over an object, in the truncation.** -/
def bandCompare : timedFibre q π C x ⟶
    bandFibre (q ≫ extSing.toSing P) π (truncatedBase (e := k) (n := n) C x) :=
  fibreTranspose (readAdjunction k n) (φ := bandMember q π) _ (baseOver (timedBandBase q π))
    (baseOver (bandBase (q ≫ extSing.toSing P) π)) (bandMember_base q π) _ _
    (constPoint_singTranspose C x)

/-- **It keeps the parameters.** -/
theorem bandCompare_label :
    bandCompare q π C x ≫ bandFibreLabel (q ≫ extSing.toSing P) π _ = timedFibreLabel q π C x :=
  fibreTranspose_label (readAdjunction k n) _ _ _ (bandMember_base q π) _ _
    (constPoint_singTranspose C x)

variable (w : Mark k n) (b : C(P × B, SlicedLabel 0 k n))
  (hb : ∀ z, labelPlane 0 k n (b z) = π z)

/-- The bottom read on labelled tangles with paths before the labels. -/
abbrev bottomRead : forgetTime k n ⋙ Labelled (pathStart (labelPlane 0 k n)) ⟶
    (markedPart k n 0).toDiagram :=
  withPointTime _ ≫
    timedMap (a' := labelPlane 0 k n) (absorbPath _ _) (slicedPlane_absorbPath _ _) ≫
    suspTimed k n ≫ regularToBottom w

/-- It carries what labels receiving the band receive to the bottom. -/
theorem bandMember_receive (x : (Functor.Elements T)ᵒᵖ) :
    ((Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n)).map
          ((receiveOver (bandReceive (q ≫ extSing.toSing P) π (labelPlane 0 k n) b hb)).app x) ≫
        (prismRead (bottomRead w)).app ((elementDegree T).obj x) =
      (bandMember q π).app x ≫ (receiveOver (timedBandReceive q π w b hb)).app x := by
  refine diagram_hom_ext fun K L z ↦ Prod.ext ?_ rfl
  have h := congrArg (fun f ↦ f.app x) (stdBand_receive q π (labelPlane 0 k n) b hb)
  exact congrArg (fun y ↦ ((bottomRead w).app K).app L y) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app h.symm ((forgetTime k n).obj K)) L) z.1)

/-- A theory without critical points on labelled tangles, before transposition. -/
theorem regularLabelled_ι (C : Diagram (k + n + 1)) (x : NUpleSimplicialSpace.Obj C) :
    regularLabelled 0 C x ≫ pullback.fst _ _ =
      constFibreι (Slices.containsBase_regularSub (r := 0) (e := k) (n := n)).lift x ≫
        mapSpace.precomp (Slices.toRegular 0 k n) _ ≫
          mapSpace.precomp (Functor.whiskerLeft (forgetTime k n)
            (Labelled.map (absorbPath _ _) (slicedPlane_absorbPath _ _))) _ ≫
          (mapSpace.adjointIso (readAdjunction k n) _ _).inv := by
  simp only [regularLabelled, Slices.regularFibre, Slices.regularTheories, absorbTheories,
    pullback.congrHom_hom, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc, Category.comp_id]
  refine congrArg (constFibreι _ x ≫ ·) (congrArg (mapSpace.precomp _ _ ≫ ·) ?_)
  exact Slices.adjointIso_inv_precomp_forget _ _

/-- A theory on the bottom on labelled tangles is the transpose of its restriction. -/
theorem bottomLabelled_ι (C : Diagram (k + n + 1)) (x : NUpleSimplicialSpace.Obj C) :
    Higher.bottomLabelled w C x ≫ pullback.fst _ _ =
      constFibreι (C := C) (pushout.inl _ _ ≫ regularAttachedPoint k n w) x ≫
        singTranspose (readAdjunction k n) (prismRead (bottomRead w))
          (Canon.InjectiveReplacement.obj C) := by
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (regularLabelled_ι C x))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (DimensionOne.constFibreMap_ι _ _ _ x)).trans ((Category.assoc _ _ _).trans
      (congrArg (constFibreι _ x ≫ ·) ?_)))
  simp only [← Category.assoc, ← Canon.mapSpace.precomp_comp]
  refine congrArg (fun u ↦ mapSpace.precomp u _ ≫ _) ?_
  exact diagram_hom_ext fun _ _ _ ↦ rfl

/-- The empty tangles on labelled tangles are those at the bottom. -/
theorem emptyLabelled_bottomRead :
    Functor.whiskerLeft (forgetTime k n) (emptyLabelled (pathStart (labelPlane 0 k n))) ≫
        bottomRead w =
      timeIntervals k n ≫ pushout.inl _ _ ≫ regularAttachedPoint k n w := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (DimensionOne.emptyLabelled_withPointTime _))).trans ((Category.assoc _ _ _).trans
      (congrArg (timeIntervals k n ≫ ·) ?_))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (timedEmpty_timedMap _ _))).trans ?_
  rw [regularAttachedPoint, pushout.inl_desc]
  refine (cancel_mono (markedPart k n 0).ι).1 ?_
  rw [Category.assoc, Category.assoc, Higher.regularToBottom_ι, Local.Sub.lift_ι]
  refine Eq.trans ?_ (congrArg (· ≫ _) timedEmpty_suspTimed)
  simp only [Category.assoc]

/-- Restriction along a square read in one more direction commutes with transposition. -/
theorem precomp_square_adjointIso {N : ℕ} {A₀ A : Diagram N} {A₀' A' : Diagram (N + 1)}
    (e : A₀ ⟶ A) (t : (initFunctor N).op ⋙ A₀ ⟶ A₀') (j : A₀' ⟶ A')
    (u : (initFunctor N).op ⋙ A ⟶ A')
    (h : Functor.whiskerLeft (initFunctor N).op e ≫ u = t ≫ j) (Z : Diagram (N + 1)) :
    mapSpace.precomp j Z ≫ mapSpace.precomp t Z ≫
        (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A₀ Z).inv =
      (mapSpace.precomp u Z ≫
        (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A Z).inv) ≫
          mapSpace.precomp e ((appendZeroFunctor N 1).op ⋙ Z) := by
  rw [Category.assoc, Slices.adjointIso_inv_precomp_forget, ← Category.assoc, ← Category.assoc,
    ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, h]

/-- Restriction to the empty tangles commutes with reading on labelled tangles. -/
theorem singMap_bottomRead (Z : Diagram (k + n + 1)) :
    Local.singMap (prismMap (pushout.inl _ _ ≫ regularAttachedPoint k n w)) Z ≫
        singTranspose (readAdjunction k n) (prismRead (timeIntervals k n)) Z =
      singTranspose (readAdjunction k n) (prismRead (bottomRead w)) Z ≫
        Local.singMap (prismMap (emptyLabelled (pathStart (labelPlane 0 k n))))
          ((appendZeroFunctor (k + n) 1).op ⋙ Z) :=
  precomp_square_adjointIso (emptyLabelled (pathStart (labelPlane 0 k n))) (timeIntervals k n)
    (pushout.inl _ _ ≫ regularAttachedPoint k n w) (bottomRead w) (emptyLabelled_bottomRead w) Z

/-- **It carries the sections over an object to the sections of their theories.** -/
theorem timedFibreSection_bandCompare :
    timedFibreSection q π w b hb C x ≫
        sectionSpaceMap (bandCompare q π C x) (bandCompare_label q π C x) =
      Higher.bottomLabelled w C x ≫
        bandFibreSection (q ≫ extSing.toSing P) π (labelPlane 0 k n) b hb _ := by
  have key := fibreSection_fibreTranspose (readAdjunction k n) (Canon.InjectiveReplacement.obj C)
    (φ := bandMember q π) (ψ := prismRead (bottomRead w))
    (g := prismMap (pushout.inl _ _ ≫ regularAttachedPoint k n w))
    (g' := prismMap (emptyLabelled (pathStart (labelPlane 0 k n))))
    (baseOver (timedBandBase q π)) (baseOver (bandBase (q ≫ extSing.toSing P) π))
    (bandMember_base q π) _ _ (constPoint_singTranspose C x)
    (receiveOver (timedBandReceive q π w b hb))
    (receiveOver (bandReceive (q ≫ extSing.toSing P) π (labelPlane 0 k n) b hb))
    (bandMember_receive q π w b hb)
    (baseOver_receiveOver _ _ _ (timedBandBase_receive q π w b hb))
    (baseOver_receiveOver _ _ _ (bandBase_receive _ π (labelPlane 0 k n) b hb))
    (singMap_bottomRead w _)
  refine key.trans (congrArg (· ≫ _) ?_)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (pullback.lift_fst _ _ _).trans (bottomLabelled_ι w C x).symm

end TangleGeneral
