import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.TangleGeneral.Assembly.Proofs.RegularFibre
import Canon.TangleGeneral.Assembly.Proofs.StepDiscBand
import Canon.TangleGeneral.Assembly.Proofs.StepDiscEquivalences
import Canon.TangleGeneral.Assembly.Proofs.StepDiscMaps
import Canon.TangleGeneral.Assembly.Proofs.StepDiscs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# The discs of caps attached to the labels of slices

Over the families of cap frames with smooth starts, attach the discs along the boundary spheres
of caps to the low starts of paths of planes, which are read as labels of slices by straightening.
The band is then read as the labels of the boundary spheres, the discs project to the frames, and
the space is weakly contractible, as the spheres model the starts of height one half.

## Main definitions

* `TangleGeneral.Higher.lowLabel`: low starts read as labels of slices.
* `TangleGeneral.capDiscs k n`: the space, with parts `capLabPart`, `capDiscPart`, `capBandPart`.
* `TangleGeneral.capDiscsProj`, `capLabelRead`, `capOrigin`, `capBandIso`: the data of a step.

## Main results

* `TangleGeneral.isWeakEquivalence_toUnit_capDiscs`: weak contractibility.
* `TangleGeneral.capBandIso_labelRead`: the band is read as its labels.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite HigherTangle
open CartesianMonoidalCategory (toUnit snd)
open TangleGeneral.Slices (SlicedLabel pointLabel)
open TangleGeneral.PathsTo (StartsAt)
open TangleGeneral.PlaneSides (low high)
open TangleGeneral.Descent (singularSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

/-- A map homotopic to a homotopy equivalence is one. -/
def homotopyEquivOfHomotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) :
    ContinuousMap.HomotopyEquiv X Y where
  toFun := f
  invFun := e.invFun
  left_inv := (ContinuousMap.Homotopic.comp (.refl e.invFun) h).trans e.left_inv
  right_inv := (ContinuousMap.Homotopic.comp h (.refl e.invFun)).trans e.right_inv

/-- A left inverse up to homotopy of a homotopy equivalence is one. -/
def homotopyEquivOfLeftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (f : C(Y, X))
    (h : (f.comp e.toFun).Homotopic (ContinuousMap.id X)) : ContinuousMap.HomotopyEquiv Y X where
  toFun := f
  invFun := e.toFun
  left_inv := by
    have hf : f.Homotopic e.invFun :=
      ((ContinuousMap.Homotopic.comp (.refl f) e.right_inv.symm).trans
        (ContinuousMap.Homotopic.comp h (.refl e.invFun)))
    exact (ContinuousMap.Homotopic.comp (.refl e.toFun) hf).trans e.right_inv
  right_inv := h

namespace Higher

variable (k n : ℕ)

/-- A low start as a regular path. -/
def lowRegularPath : C(StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n))),
    Slices.RegularPaths (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) :=
  ⟨fun γ ↦ ⟨(⟨γ.1.1 0, PlaneSides.low_subset (Slices.norm_lastVec 0 (k + n)) γ.2⟩, γ.1.1),
    rfl, γ.1.2⟩,
    ((((PathsTo.continuous_start.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩

/-- **Low starts read as labels of slices.** -/
def lowLabel : C(StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n))),
    SlicedLabel 0 k n) :=
  (Slices.sliceLabel (Slices.range_inclTime 0 (k + n)) (Slices.norm_lastVec 0 (k + n))).comp
    (lowRegularPath k n)

variable {k n}

/-- **The boundary spheres of caps are read as their labels.** -/
theorem lowLabel_levelStart (p : CapFrames k n × CapSphere n) :
    lowLabel k n (levelStart k n p) = capBandLabel p := by
  refine congrArg (Slices.sliceLabel (Slices.range_inclTime 0 (k + n))
    (Slices.norm_lastVec 0 (k + n))) (Subtype.ext (Prod.ext (Subtype.ext ?_) (levelStart_path p)))
  exact (DFunLike.congr_fun (levelStart_path p) 0).trans (bandRegularPath p).2.1

variable (k n)

/-- Labels of slices are the low starts up to homotopy. -/
def labelLowEquiv : ContinuousMap.HomotopyEquiv (SlicedLabel 0 k n)
    (StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n)))) :=
  (Slices.labelStartsHomeo 0 k n).toHomotopyEquiv.trans
    (PlaneSides.loweringEquiv (Slices.norm_lastVec 0 (k + n)) _)

variable {k n}

/-- A flat start is read as its label, waiting at the start. -/
theorem lowLabel_labelLowEquiv (z : SlicedLabel 0 k n) :
    lowLabel k n (labelLowEquiv k n z) = Slices.delayLabel _ _ (0, z) := by
  have e : lowRegularPath k n (labelLowEquiv k n z) =
      Slices.toRegularPath (Slices.range_inclTime 0 (k + n))
        (Slices.norm_lastVec 0 (k + n)) z :=
    Subtype.ext (Prod.ext (Subtype.ext z.2.1) rfl)
  exact (congrArg (Slices.sliceLabel (Slices.range_inclTime 0 (k + n))
    (Slices.norm_lastVec 0 (k + n))) e).trans (Slices.sliceLabel_include _ _ z)

/-- The framed point waits as itself. -/
theorem delayLabel_pointLabel :
    Slices.delayLabel _ _ ((0 : I), pointLabel 0 k n) = pointLabel 0 k n := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
  change (if _ then _ else _) = _
  split_ifs <;> rfl

variable (k n)

/-- **Reading low starts as labels is a homotopy equivalence.** -/
def lowLabelEquiv : ContinuousMap.HomotopyEquiv
    (StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n)))) (SlicedLabel 0 k n) :=
  homotopyEquivOfLeftInverse (labelLowEquiv k n) (lowLabel k n)
    ⟨ContinuousMap.Homotopy.mk (Slices.delayLabel _ _)
      (fun z ↦ (lowLabel_labelLowEquiv z).symm) fun z ↦ Slices.delayLabel_one z⟩

/-- The shear of the discs shrunk to nothing. -/
def shrunkPoint : C(CapFrames k n × (I × CapDisc n), Fin (n + 1) → ℝ) :=
  ⟨fun q ↦ (q.2.1 : ℝ) • discPoint (q.1, q.2.2), by fun_prop⟩

variable {k n}

/-- Shrunk discs stay high. -/
theorem capShearPath_shrunkPoint_mem (q : CapFrames k n × (I × CapDisc n)) :
    (capShearPath (shrunkPoint k n) q).start ∈ high (Slices.lastVec 0 (k + n)) := by
  have h := capShearPath_discPoint_mem (q.1, q.2.2)
  change 1 / 2 ≤ PlaneSides.height _ _ at h ⊢
  rw [height_capShearPath] at h ⊢
  have h0 : (0 : ℝ) ≤ dirSq q.1 (discPoint (q.1, q.2.2)) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : (q.2.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ q.2.1.2.1 q.2.1.2.2
  refine h.trans ?_
  change _ ≤ (1 + 64 * dirSq q.1 ((q.2.1 : ℝ) • discPoint (q.1, q.2.2)))⁻¹
  rw [dirSq_smul]
  refine inv_anti₀ (by positivity) ?_
  have := mul_le_mul_of_nonneg_right hs h0
  linarith

variable (k n)

/-- The discs are the upright starts of the frames, up to homotopy. -/
theorem homotopic_discStart :
    (discStart k n).Homotopic ((capFramesHighEquiv k n).toFun.comp ContinuousMap.fst) := by
  let π : C(I × (CapFrames k n × CapDisc n), CapFrames k n × (I × CapDisc n)) :=
    ⟨fun q ↦ (q.2.1, (q.1, q.2.2)), by fun_prop⟩
  let F : C(I × (CapFrames k n × CapDisc n),
      StartsAt (basePoint 0 k (n + 1)) (high (Slices.lastVec 0 (k + n)))) :=
    ⟨fun q ↦ ⟨capShearPath (shrunkPoint k n) (π q), capShearPath_shrunkPoint_mem _⟩,
      ((capShearPath (shrunkPoint k n)).continuous.comp π.continuous).subtype_mk _⟩
  refine ⟨(ContinuousMap.Homotopy.mk F (fun p ↦ ?_) fun p ↦ ?_).symm⟩
  · refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    refine normalPlaneOf_congr (L := levelTurn p.1 ((0 : ℝ) • discPoint p) t) (L' := p.1.1 t)
      (hL := injective_levelTurn _ _ _) (hL' := p.1.2.1 t) ?_
    simp [levelTurn, bowlSlope]
  · refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    refine normalPlaneOf_congr (L := levelTurn p.1 ((1 : ℝ) • discPoint p) t)
      (L' := levelTurn p.1 (discPoint p) t) (hL := injective_levelTurn _ _ _)
      (hL' := injective_levelTurn _ _ _) ?_
    rw [one_smul]

/-- Closed discs are contractible. -/
instance contractibleSpace_capDisc : ContractibleSpace (CapDisc n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- **The discs are the high starts**, up to homotopy. -/
def discStartEquiv : ContinuousMap.HomotopyEquiv (CapFrames k n × CapDisc n)
    (StartsAt (basePoint 0 k (n + 1)) (high (Slices.lastVec 0 (k + n)))) :=
  homotopyEquivOfHomotopic
    ((((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv (CapDisc n) Unit).some).trans
        (Homeomorph.prodUnique _ _).toHomotopyEquiv).trans (capFramesHighEquiv k n))
    (discStart k n) (homotopic_discStart k n)

/-- The homotopy from the boundary spheres of caps to the band. -/
def levelToBand : ContinuousMap.Homotopy (levelStart k n)
    ((PathsTo.startsAtIncl (band_subset_low (u := Slices.lastVec 0 (k + n)))).comp
      (bandStart k n)) where
  toContinuousMap := levelHomotopy k n
  map_zero_left _ := rfl
  map_one_left := levelHomotopy_one

end Higher

variable (k n : ℕ)

/-- The band: the boundary spheres over the families of frames. -/
abbrev capBand : SSet.{0} :=
  singularSpace (Higher.CapSphere n) ⊗ (Higher.smoothFrameSet k n : SSet.{0})

/-- The discs over the families of frames. -/
abbrev capDisc : SSet.{0} :=
  singularSpace (Higher.CapDisc n) ⊗ (Higher.smoothFrameSet k n : SSet.{0})

/-- The band in the discs. -/
abbrev capDiscIncl : capBand k n ⟶ capDisc k n :=
  TopCat.toSSet.map (TopCat.ofHom (Higher.sphereIncl (n := n))) ▷ _

/-- It includes. -/
instance mono_capDiscIncl : Mono (capDiscIncl k n) := by
  have : Mono (TopCat.ofHom (Higher.sphereIncl (n := n))) :=
    (TopCat.mono_iff_injective _).2 (Set.inclusion_injective Metric.sphere_subset_closedBall)
  have hm : Mono (TopCat.toSSet.map (TopCat.ofHom (Higher.sphereIncl (n := n)))) := inferInstance
  exact (NatTrans.mono_iff_mono_app _).2 fun L ↦ (mono_iff_injective _).2 fun x y h ↦
    Prod.ext ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm L)
      (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- The boundary spheres of caps among the simplices of low starts. -/
abbrev levelStarts : capBand k n ⟶
    singularSpace (StartsAt (basePoint 0 k (n + 1)) (low (Slices.lastVec 0 (k + n)))) :=
  bandSimplices (frameSimplices k n) (Higher.levelStart k n)

/-- **The discs of caps attached to the labels of slices.** -/
abbrev capDiscs : SSet.{0} :=
  pushout (Glued.cylinderEnd (levelStarts k n)) (capDiscIncl k n)

/-- The part of the labels. -/
abbrev capLabPart : (capDiscs k n).Subcomplex :=
  Glued.labPart (Glued.cylinderEnd (levelStarts k n)) (capDiscIncl k n)

/-- The part of the discs. -/
abbrev capDiscPart : (capDiscs k n).Subcomplex :=
  Glued.discPart (Glued.cylinderEnd (levelStarts k n)) (capDiscIncl k n)

/-- The band. -/
abbrev capBandPart : (capDiscs k n).Subcomplex :=
  Glued.bandPart (Glued.cylinderEnd (levelStarts k n)) (capDiscIncl k n)

/-- The band as spheres over frames. -/
abbrev capBandIso : capBand k n ≅ (capBandPart k n : SSet.{0}) :=
  Glued.bandIso (Glued.cylinderEnd (levelStarts k n)) (capDiscIncl k n)

/-- The discs project to the frames. -/
abbrev capDiscsProj :
    (capDiscPart k n : SSet.{0}) ⟶ (Higher.smoothFrameSet k n : SSet.{0}) :=
  discsProj (levelStarts k n) (capDiscIncl k n) (snd _ _)

/-- The labels are read as labels of slices. -/
abbrev capLabelRead : (capLabPart k n : SSet.{0}) ⟶ singularSpace (SlicedLabel 0 k n) :=
  discsLabelRead (levelStarts k n) (capDiscIncl k n)
    (TopCat.toSSet.map (TopCat.ofHom (Higher.lowLabel k n)))

/-- The label of the origin. -/
def capOrigin : (capLabPart k n : SSet.{0}) _⦋0⦌ :=
  discsOrigin (levelStarts k n) (capDiscIncl k n)
    (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _
      ⟨PathsTo.refl _, PlaneSides.flat_subset_low
        ((Slices.labelStartsHomeo 0 k n (pointLabel 0 k n)).2)⟩))

/-- Reading the labels is a weak equivalence. -/
theorem isWeakEquivalence_capLabelRead : Canon.IsWeakEquivalence (capLabelRead k n) :=
  isWeakEquivalence_discsLabelRead _ _
    (Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
      (Higher.lowLabelEquiv k n))

/-- Discs over the frames are weakly equivalent to the frames. -/
theorem isWeakEquivalence_snd_capDisc :
    Canon.IsWeakEquivalence (snd (singularSpace (Higher.CapDisc n))
      (Higher.smoothFrameSet k n : SSet.{0})) := by
  have h : Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.const (Higher.CapDisc n) ()))) := by
    rw [show ContinuousMap.const (Higher.CapDisc n) () =
      (ContractibleSpace.hequiv (Higher.CapDisc n) Unit).some.toFun from Subsingleton.elim _ _]
    exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _) _
  have : IsIso (snd (singularSpace Unit) (Higher.smoothFrameSet k n : SSet.{0})) :=
    ⟨CartesianMonoidalCategory.lift (SSet.const (((TopCat.of Unit).toSSetObjEquiv (op ⦋0⦌)).symm
      (ContinuousMap.const _ ()))) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _
        (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
          ((TopCat.of Unit).toSSetObjEquiv L).injective (Subsingleton.elim _ _)) (by simp),
      by simp⟩
  rw [← CartesianMonoidalCategory.whiskerRight_snd
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (Higher.CapDisc n) ())))]
  exact (Canon.IsWeakEquivalence.whiskerRight h _).comp (.of_isIso _)

/-- The projection of the discs is a weak equivalence. -/
theorem isWeakEquivalence_capDiscsProj : Canon.IsWeakEquivalence (capDiscsProj k n) :=
  isWeakEquivalence_discsProj _ _ (isWeakEquivalence_snd_capDisc k n)

/-- On the band the projection is that to the frames. -/
theorem capBandIso_proj :
    (capBandIso k n).hom ≫ SSet.Subcomplex.homOfLE (Glued.bandPart_le_discPart _ _) ≫
      capDiscsProj k n = snd _ _ :=
  bandIso_discsProj _ _ (CartesianMonoidalCategory.whiskerRight_snd _ _)

/-- **The band is read as the labels of the boundary spheres.** -/
theorem capBandIso_labelRead :
    (capBandIso k n).hom ≫ SSet.Subcomplex.homOfLE (Glued.bandPart_le_labPart _ _) ≫
      capLabelRead k n = bandSimplices (frameSimplices k n) Higher.capBandLabel := by
  refine (bandIso_discsLabelRead _ _ _).trans ?_
  rw [levelStarts, bandSimplices, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun f ↦ bandPoints (Higher.CapSphere n) (frameSimplices k n) ≫
    TopCat.toSSet.map f) (TopCat.hom_ext (ContinuousMap.ext Higher.lowLabel_levelStart))

/-- The high starts are modelled by the discs over the frames. -/
theorem isWeakEquivalence_discStarts : Canon.IsWeakEquivalence (discStarts k n) := by
  have hq : Canon.IsWeakEquivalence (frameSimplices k n) :=
    Higher.isWeakEquivalence_smoothFrameSet_ι.comp
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_toSing _))
  have hfst : Canon.IsWeakEquivalence (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.fst : C(Higher.CapFrames k n × Higher.CapDisc n, _)))) :=
    Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
        (ContractibleSpace.hequiv (Higher.CapDisc n) Unit).some).trans
          (Homeomorph.prodUnique _ _).toHomotopyEquiv)
  refine Canon.IsWeakEquivalence.comp ((Canon.IsWeakEquivalence.comp_iff_left hfst).1 ?_)
    (Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
      (Higher.discStartEquiv k n))
  rw [show bandPoints (Higher.CapDisc n) (frameSimplices k n) ≫
      TopCat.toSSet.map (TopCat.ofHom ContinuousMap.fst) = snd _ _ ≫ frameSimplices k n from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      ((TopCat.of (Higher.CapFrames k n)).toSSetObjEquiv L).injective
        (ContinuousMap.ext fun _ ↦ rfl)]
  exact (isWeakEquivalence_snd_capDisc k n).comp hq

/-- The starts of height one half are modelled by the band over the frames. -/
theorem isWeakEquivalence_bandStarts : Canon.IsWeakEquivalence (bandStarts k n) := by
  have hq : Canon.IsWeakEquivalence (frameSimplices k n) :=
    Higher.isWeakEquivalence_smoothFrameSet_ι.comp
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_toSing _))
  refine Canon.IsWeakEquivalence.comp ?_ ((Higher.bandStartEquiv_toFun (k := k) (n := n)) ▸
    Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of _) (Y := TopCat.of _)
      (Higher.bandStartEquiv k n))
  -- pairs of simplices are the simplices of pairs
  have : IsIso (bandPoints (P := Higher.CapFrames k n) (Higher.CapSphere n) (𝟙 _)) := by
    have : ∀ L, IsIso ((bandPoints (P := Higher.CapFrames k n) (Higher.CapSphere n) (𝟙 _)).app L) :=
      fun L ↦ by
        refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
        · have e := ((TopCat.of (Higher.CapFrames k n × Higher.CapSphere n)).toSSetObjEquiv L).symm
            |>.injective h
          exact Prod.ext (((TopCat.of (Higher.CapSphere n)).toSSetObjEquiv L).injective
              (ContinuousMap.ext fun t ↦ congrArg Prod.snd (DFunLike.congr_fun e t)))
            (((TopCat.of (Higher.CapFrames k n)).toSSetObjEquiv L).injective
              (ContinuousMap.ext fun t ↦ congrArg Prod.fst (DFunLike.congr_fun e t)))
        · let smp := (TopCat.of (Higher.CapFrames k n × Higher.CapSphere n)).toSSetObjEquiv L s
          exact ⟨(((TopCat.of (Higher.CapSphere n)).toSSetObjEquiv L).symm
              (ContinuousMap.snd.comp smp),
            ((TopCat.of (Higher.CapFrames k n)).toSSetObjEquiv L).symm
              (ContinuousMap.fst.comp smp)),
            ((TopCat.of (Higher.CapFrames k n × Higher.CapSphere n)).toSSetObjEquiv L).injective
              (ContinuousMap.ext fun _ ↦ rfl)⟩
    exact NatIso.isIso_of_isIso_app _
  have e : bandPoints (Higher.CapSphere n) (frameSimplices k n) =
      singularSpace (Higher.CapSphere n) ◁ frameSimplices k n ≫
        bandPoints (P := Higher.CapFrames k n) (Higher.CapSphere n) (𝟙 _) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e]
  exact (Canon.IsWeakEquivalence.tensorHom (.of_isIso (𝟙 _)) hq).comp (.of_isIso _)

/-- **The discs attached to the labels are weakly contractible.** -/
theorem isWeakEquivalence_toUnit_capDiscs :
    HigherCat.IsWeakEquivalence (toUnit (capDiscs k n)) := by
  let hh : TopCat.Homotopy (TopCat.ofHom (Higher.levelStart k n))
      (TopCat.ofHom ((PathsTo.startsAtIncl
        (band_subset_low (u := Slices.lastVec 0 (k + n)))).comp (Higher.bandStart k n))) :=
    Higher.levelToBand k n
  refine isWeakEquivalence_toUnit_planeDiscs (Slices.norm_lastVec 0 (k + n)) (capDiscIncl k n)
    (levelStarts k n) (bandStarts k n) (discStarts k n)
    ((bandPoints (Higher.CapSphere n) (frameSimplices k n) ▷ Δ[1]) ≫ hh.toSSet.h) ?_ ?_
    (bandStarts_discStarts k n) (isWeakEquivalence_bandStarts k n)
    (isWeakEquivalence_discStarts k n)
  · rw [SSet.ι₀_comp_assoc, hh.toSSet.h₀]
  · rw [SSet.ι₁_comp_assoc, hh.toSSet.h₁, TopCat.ofHom_comp, Functor.map_comp]
    exact (Category.assoc _ _ _).symm

/-- **The label of the origin is read as the framed point.** -/
theorem capLabelRead_origin :
    (capLabelRead k n).app _ (capOrigin k n) = originVertex k n := by
  refine (discsLabelRead_origin _ _ _ _).trans
    (((TopCat.of (SlicedLabel 0 k n)).toSSetObjEquiv (op ⦋0⦌)).injective
      (ContinuousMap.ext fun _ ↦ ?_))
  exact (Higher.lowLabel_labelLowEquiv (pointLabel 0 k n)).trans
    Higher.delayLabel_pointLabel

end TangleGeneral
