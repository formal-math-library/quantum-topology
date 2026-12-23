import Canon.TangleGeneral.Assembly.Proofs.StepBandTimed
import Canon.TangleGeneral.Glued.Proofs.SingularOverVertex
import Canon.TangleGeneral.Local.Proofs.DiagonalFibre
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeReading

/-!
# Configurations with intervals over a vertex

Over a vertex of the parameters the band over extended simplices projects to the slice there by
weak equivalences, and intervals of the last time are contractible.  So theories on the tangles
labelled on the slice, read in one more direction and constant on the empty ones, give the
configurations with intervals over the vertex by a weak equivalence.

## Main definitions

* `TangleGeneral.timedSliceProjection q π t`: the projection to the slice.
* `TangleGeneral.forgetIntervals a`: forgetting the intervals of the last time.
* `TangleGeneral.poleConfigurations`: theories on the slice as configurations over the vertex.

## Main results

* `TangleGeneral.Glued.isPullback_fibreVertex`: fibres over a value, over one vertex.
* `TangleGeneral.isWeakEquivalence_poleConfigurations`: a weak equivalence.
* `TangleGeneral.poleConfigurations_incl`: their maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime timeIntervals)
open TangleGeneral.DimensionOne (timedLabelled timedMap timedEmpty timeInit lastTime withPointTime)
open TangleGeneral.Values (strictBased)
open TangleGeneral.Local (Diagram prismed sing singMap)
open TangleGeneral.Glued
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Glued

variable {N : ℕ} {T : SSet.{0}} {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N} (Z : Diagram N)
  {G : SimplexCategory ⥤ Diagram N} (α : elementDegree T ⋙ G ⟶ P) {K : SSet.{0}}
  (c : K ⟶ sing G Z)

/-- Maps out of the members at a vertex over a value, among those out of all members over it. -/
abbrev fibreVertex (t : T _⦋0⦌) :
    pullback (singMap (vertexPart α t) Z) c ⟶ pullback (singOverValue Z α) c :=
  pullback.map _ _ _ _ (singVertex P Z t) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (singVertex_value Z α t).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **They are the fibre over the vertex.** -/
theorem isPullback_fibreVertex (t : T _⦋0⦌) :
    IsPullback (fibreVertex Z α c t) (SSet.stdSimplex.isTerminalObj₀.from _)
      (pullback.fst (singOverValue Z α) c ≫ singOverLabel P Z)
      (SSet.const (X := Δ[0]) t) := by
  have top : IsPullback (fibreVertex Z α c t) (pullback.fst (singMap (vertexPart α t) Z) c)
      (pullback.fst (singOverValue Z α) c) (singVertex P Z t) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := singOverValue Z α) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    rw [pullback.lift_snd, Category.comp_id, singVertex_value]
    exact (IsPullback.of_hasPullback _ _).flip
  have h := top.paste_vert (isPullback_singVertex P Z t)
  convert h using 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {c}

/-- Maps out of the members at a vertex over an equal value, as the fibre over the vertex. -/
def toFibreVertex {c' : K ⟶ sing G Z} (hc : c' = c) (t : T _⦋0⦌) :
    pullback (singMap (vertexPart α t) Z) c' ⟶
      pullback (pullback.fst (singOverValue Z α) c ≫ singOverLabel P Z)
        (SSet.const (X := Δ[0]) t) :=
  (pullback.congrHom rfl hc).hom ≫ (isPullback_fibreVertex Z α c t).isoPullback.hom

/-- It is an isomorphism. -/
theorem isIso_toFibreVertex {c' : K ⟶ sing G Z} (hc : c' = c) (t : T _⦋0⦌) :
    IsIso (toFibreVertex Z α hc t) :=
  ((pullback.congrHom rfl hc).trans (isPullback_fibreVertex Z α c t).isoPullback).isIso_hom

/-- It keeps the maps. -/
theorem toFibreVertex_incl {c' : K ⟶ sing G Z} (hc : c' = c) (t : T _⦋0⦌) :
    toFibreVertex Z α hc t ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ singVertex P Z t := by
  subst hc
  rw [toFibreVertex, Category.assoc,
    reassoc_of% (isPullback_fibreVertex Z α c' t).isoPullback_hom_fst, fibreVertex]
  simp [pullback.map, pullback.lift_fst]

end Glued

variable {k n : ℕ}

section Intervals

variable {X : Type} [TopologicalSpace X] (a : C(X, Descent.Planes 0 k n))

/-- Forgetting the intervals of the last time. -/
def forgetIntervals : timedLabelled a ⟶ forgetTime k n ⋙ Labelled a where
  app K := fst ((Labelled a).obj ((forgetTime k n).obj K))
    ((lastTime k n ⋙ HigherBord.Int).obj K)
  naturality _ _ _ := rfl

/-- The empty tangles with intervals forget to empty tangles. -/
theorem timedEmpty_forgetIntervals :
    timedEmpty a ≫ forgetIntervals a =
      timeInit k n ≫ Functor.whiskerLeft (forgetTime k n) (emptyLabelled a) :=
  rfl

variable (Z : Diagram (k + (n + 1))) (z : HigherCat.NUpleSimplicialSpace.Obj Z)

/-- Theories on labelled tangles read in one more direction, with intervals. -/
def addIntervals :
    strictBased (Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)) Z z ⟶
      pullback (mapSpace.precomp (timedEmpty a) Z)
        (SSet.const (X := Δ[0])
          (mapSpace.ofHom (HigherCat.NUpleSimplicialSpace.constAt (IntN (k + (n + 1))) z))) :=
  pullback.map _ _ _ _ (mapSpace.precomp (forgetIntervals a) Z) (𝟙 _)
    (mapSpace.precomp (timeInit k n) Z)
    (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, timedEmpty_forgetIntervals])
    (by rw [Category.id_comp, SSet.const_comp, Values.precomp_constVertex]; rfl)

/-- **Adding intervals is a weak equivalence**, as forgetting them is undone by those of the framed
point. -/
theorem isWeakEquivalence_addIntervals (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsWeakEquivalence (addIntervals a Z z) := by
  have hw : Functor.whiskerLeft (forgetTime k n) (emptyLabelled a) ≫ withPointTime a =
      timeIntervals k n ≫ timedEmpty a := DimensionOne.emptyLabelled_withPointTime a
  let back : pullback (mapSpace.precomp (timedEmpty a) Z)
        (SSet.const (X := Δ[0])
          (mapSpace.ofHom (HigherCat.NUpleSimplicialSpace.constAt (IntN (k + (n + 1))) z))) ⟶
      strictBased (Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)) Z z :=
    pullback.map _ _ _ _ (mapSpace.precomp (withPointTime a) Z) (𝟙 _)
      (mapSpace.precomp (timeIntervals k n) Z)
      (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, hw])
      (by
        rw [Category.id_comp, SSet.const_comp, mapSpace.precomp_ofHom,
          HigherCat.NUpleSimplicialSpace.comp_constAt]
        rfl)
  have : Mono (Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)) :=
    Canon.mono_whiskerLeft _ inferInstance
  have := mapSpace.fibration_precomp (timedEmpty a) hZ
  have := mapSpace.fibration_precomp (Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)) hZ
  have : SSet.KanComplex (mapSpace (IntN (k + (n + 1))) Z) := mapSpace.kanComplex hZ
  have : SSet.KanComplex (mapSpace (forgetTime k n ⋙ IntN (k + n)) Z) := mapSpace.kanComplex hZ
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  have hback : Canon.IsWeakEquivalence back :=
    Canon.IsWeakEquivalence.pullback_map _ _
      (mapSpace.isWeakEquivalence_precomp_of_levelwise (fun K ↦
        (HigherCat.Bridge.isWeakEquivalence_iff _).2
          (DimensionOne.isWeakEquivalence_withPointTime a K)) hZ)
      (.of_isIso (𝟙 _))
      (mapSpace.isWeakEquivalence_precomp_of_levelwise (fun K ↦
        (HigherCat.Bridge.isWeakEquivalence_iff _).2
          (Slices.isWeakEquivalence_timeIntervals K)) hZ)
  refine (Canon.IsWeakEquivalence.comp_iff_left hback).1 ?_
  have e : addIntervals a Z z ≫ back = 𝟙 _ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [addIntervals, back, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rw [← mapSpace.precomp_comp, show withPointTime a ≫ forgetIntervals a = 𝟙 _ from rfl,
      Canon.mapSpace.precomp_id, Category.comp_id, Category.id_comp]
  rw [e]
  exact .of_isIso _

end Intervals

section Slice

variable {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Descent.Planes 0 k n))
  (t : T _⦋0⦌)

/-- The point of the extended simplex of dimension zero, in every one. -/
abbrev extPoint (m : ℕ) : ExtSimplex m :=
  stdSimplexIncl m stdSimplex.barycenter

variable (B) in
/-- The slice at a vertex, in the band. -/
abbrev extSliceMap : C(B, P × B) :=
  (extBandMap q (L := op ⦋0⦌) t).comp
    ((ContinuousMap.const B (extPoint 0)).prodMk (ContinuousMap.id B))

/-- The planes along the slice. -/
abbrev extSlicePlanes : C(B, Descent.Planes 0 k n) :=
  π.comp (extSliceMap B q t)

/-- The planes over the simplices of a vertex are those along the slice. -/
theorem extBandPlanes_vertexSimplex (m : SimplexCategory) (z : ExtSimplex m.len × B) :
    extBandPlanes q π (vertexSimplex t (op m)) z = extSlicePlanes q π t z.2 := by
  refine (extBandPlanes_affine q π (m.const ⦋0⦌ 0).op rfl z).symm.trans ?_
  refine congrArg (fun y ↦ extBandPlanes q π (L := op ⦋0⦌) t (y, z.2)) ?_
  exact Subsingleton.elim _ _

/-- **The projection to the tangles labelled on the slice, with intervals.** -/
def timedSliceProjection : vertexElement t ⋙ timedBandLabels q π ⟶
    (Functor.const _).obj (timedLabelled (pathStart (extSlicePlanes q π t))) where
  app m := timedMap (pathMap ContinuousMap.snd
    fun z ↦ (extBandPlanes_vertexSimplex q π t m z).symm) fun _ ↦ rfl
  naturality _ _ _ :=
    diagram_hom_ext fun _ _ _ ↦ Prod.ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

/-- **It is local in each degree**: the band over a simplex retracts to the slice along lines. -/
theorem isLocal_timedSliceProjection (m : SimplexCategory) :
    Local.IsLocal ((timedSliceProjection q π t).app m) := by
  refine Local.isLocal_of_levelwise fun K ↦
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_).whiskerRight _
  let i : C(B, ExtSimplex m.len × B) :=
    (ContinuousMap.const B (extPoint m.len)).prodMk (ContinuousMap.id B)
  have hi : ∀ y, extBandPlanes q π (vertexSimplex t (op m)) (i y) = extSlicePlanes q π t y :=
    fun y ↦ extBandPlanes_vertexSimplex q π t m (i y)
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_retraction i hi ContinuousMap.snd (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((forgetTime k n).obj K)) ?_
  change HigherCat.IsWeakEquivalence
    ((Labelled.map (a := pathStart (extSlicePlanes q π t))
        (a' := pathStart (extBandPlanes q π (vertexSimplex t (op m)))) (pathMap i hi)
        (fun _ ↦ rfl)).app ((forgetTime k n).obj K) ≫
      (Labelled.map (a' := pathStart (extSlicePlanes q π t)) (pathMap ContinuousMap.snd
        fun z ↦ (extBandPlanes_vertexSimplex q π t m z).symm) (fun _ ↦ rfl)).app
          ((forgetTime k n).obj K))
  rw [← NatTrans.comp_app]
  have e : Labelled.map (a := pathStart (extSlicePlanes q π t))
        (a' := pathStart (extBandPlanes q π (vertexSimplex t (op m)))) (pathMap i hi)
        (fun _ ↦ rfl) ≫
      Labelled.map (a' := pathStart (extSlicePlanes q π t)) (pathMap ContinuousMap.snd
        fun z ↦ (extBandPlanes_vertexSimplex q π t m z).symm) (fun _ ↦ rfl) = 𝟙 _ :=
    diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl
  exact Eq.mpr (congrArg (fun w ↦ HigherCat.IsWeakEquivalence
      (NatTrans.app w ((forgetTime k n).obj K))) e)
    (HigherCat.isWeakEquivalence_id _)

/-- The empty tangles with intervals over the simplices of the vertex. -/
def timedSliceBase : (Functor.const SimplexCategory).obj (IntN (k + (n + 1))) ⟶
    vertexElement t ⋙ timedBandLabels q π where
  app m := (timedBandBase q π).app (element (vertexSimplex t (op m)))
  naturality _ _ f := (timedBandBase q π).naturality (elementMap f.op (vertexSimplex_map t f.op))

/-- The projection carries them to those on the slice. -/
theorem timedSliceBase_projection (m : SimplexCategory) :
    (timedSliceBase q π t).app m ≫ (timedSliceProjection q π t).app m =
      timedEmpty (pathStart (extSlicePlanes q π t)) :=
  timedEmpty_timedMap _ _

variable (C : HigherCat.NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **Theories on the slice as configurations over the vertex.** -/
def poleConfigurations :
    strictBased (Functor.whiskerLeft (forgetTime k n)
        (emptyLabelled (pathStart (extSlicePlanes q π t))))
      (Canon.InjectiveReplacement.obj C)
      (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) t) :=
  addIntervals _ _ _ ≫
    Local.fibreProjection (timedSliceBase q π t) _ (timedSliceProjection q π t)
      (timedSliceBase_projection q π t) ≫
    toFibreVertex (P := prismedOver (timedBandLabels q π))
      (Canon.InjectiveReplacement.obj C) (baseOver (timedBandBase q π))
      (Slices.constPoint_eq_const (IntN (k + (n + 1))) C x).symm t

/-- **It is a weak equivalence.** -/
theorem isWeakEquivalence_poleConfigurations (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (poleConfigurations q π t C x) :=
  (isWeakEquivalence_addIntervals _ _ _
      (Canon.InjectiveReplacement.isInjectivelyFibrant hK)).comp
    ((Local.isWeakEquivalence_fibreProjection _ _ _ _
      (fun _ ↦ DimensionOne.mono_timedEmpty _) (isLocal_timedSliceProjection q π t)
      (Local.isTarget_replacement hC hK)).comp
        (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_toFibreVertex _ _ _ _)))

/-- **Their maps** are those of the theories, read through the projection. -/
theorem poleConfigurations_incl :
    poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ timedFibreι q π C x =
      pullback.fst _ _ ≫
        mapSpace.precomp (forgetIntervals (pathStart (extSlicePlanes q π t)))
          (Canon.InjectiveReplacement.obj C) ≫
        singMap (Local.projection (timedSliceProjection q π t))
          (Canon.InjectiveReplacement.obj C) ≫
        singVertex (prismedOver (timedBandLabels q π)) (Canon.InjectiveReplacement.obj C) t := by
  have h := toFibreVertex_incl (P := prismedOver (timedBandLabels q π))
    (Canon.InjectiveReplacement.obj C) (baseOver (timedBandBase q π))
    (Slices.constPoint_eq_const (IntN (k + (n + 1))) C x).symm t
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h)))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ singVertex _ _ t) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

end Slice

end TangleGeneral
