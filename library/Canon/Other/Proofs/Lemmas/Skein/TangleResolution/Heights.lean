import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing the heights of a vertically framed tangle

A vertically framed tangle is given by its shadow on the surface, its heights and the lengths of
its vectors. New heights and lengths over the same shadow give an isotopic tangle when the heights
keep their order wherever two points have one shadow or lie over one boundary edge: the heights in
between are then an isotopy.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The shadow of a framed point depends smoothly on it. -/
lemma contMDiff_shadow :
    ContMDiff thickeningModel.tangent (𝓡∂ 2) ∞ fun p : FramedPoint F => p.proj.1 :=
  contMDiff_fst.comp (Bundle.contMDiff_proj _)

/-- The height of a framed point depends smoothly on it. -/
lemma contMDiff_height :
    ContMDiff thickeningModel.tangent 𝓘(ℝ) ∞ fun p : FramedPoint F => p.height :=
  contMDiff_snd.comp (Bundle.contMDiff_proj _)

/-- The vertical coordinate of the vector of a framed point depends smoothly on it. -/
lemma contMDiff_vectorSnd :
    ContMDiff thickeningModel.tangent 𝓘(ℝ) ∞ fun p : FramedPoint F => p.vector.2 := by
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp
    (ContMDiff.contMDiff_tangentMap (m := ∞) (contMDiff_snd (I := 𝓡∂ 2) (M := F) (J := 𝓘(ℝ, ℝ))
      (N := ℝ) (n := ∞)) le_rfl)
  refine h.congr fun p => ?_
  show (FramedPoint.vector p).2 =
      (mfderiv thickeningModel 𝓘(ℝ) (Prod.snd : F × ℝ → ℝ) p.proj p.2 : ℝ)
  rw [mfderiv_snd]
  rfl

namespace Tangle

/-- The framing of a tangle points vertically upwards everywhere. -/
structure IsVertical (T : Tangle F) : Prop where
  loop : ∀ i t, ∃ c > (0 : ℝ), (T.loop i t).vector = (0, c)
  arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (T.arc i t).vector = (0, c)

/-- The parameters of a tangle: a parameter on one of its loops or on one of its arcs. -/
abbrev Param (T : Tangle F) : Type := (Fin T.numLoops × ℝ) ⊕ (Fin T.numArcs × Icc (0 : ℝ) 1)

/-- The framed point at a parameter. -/
def pointAt (T : Tangle F) : T.Param → FramedPoint F :=
  Sum.elim (fun p => T.loop p.1 p.2) fun p => T.arc p.1 p.2

/-- An end of a tangle as a parameter. -/
def endParam (T : Tangle F) (p : T.End) : T.Param := .inr (p.1, ⟨endTime p.2, endTime_mem p.2⟩)

lemma pointAt_endParam (T : Tangle F) (p : T.End) : T.pointAt (T.endParam p) = T.endPoint p := rfl

/-- The support of a tangle is the set of its framed points at all parameters. -/
lemma range_pointAt (T : Tangle F) : range T.pointAt = T.support := by
  ext z
  simp only [pointAt, Set.Sum.elim_range, mem_union, mem_range, support, mem_iUnion, mem_image,
    Prod.exists, Subtype.exists]
  exact or_congr Iff.rfl
    ⟨fun ⟨i, t, ht, e⟩ => ⟨i, t, ht, e⟩, fun ⟨i, t, ht, e⟩ => ⟨i, t, ht, e⟩⟩

/-- New heights and lengths of the vertical vectors over the shadow of a tangle, keeping the order
of the heights at common shadows and over each boundary edge. -/
structure Heights (T : Tangle F) where
  /-- The height along each loop. -/
  loopHeight : Fin T.numLoops → ℝ → ℝ
  /-- The length of the vector along each loop. -/
  loopLength : Fin T.numLoops → ℝ → ℝ
  /-- The height along each arc. -/
  arcHeight : Fin T.numArcs → ℝ → ℝ
  /-- The length of the vector along each arc. -/
  arcLength : Fin T.numArcs → ℝ → ℝ
  contDiff_loopHeight : ∀ i, ContDiff ℝ ∞ (loopHeight i)
  contDiff_loopLength : ∀ i, ContDiff ℝ ∞ (loopLength i)
  contDiffOn_arcHeight : ∀ i, ContDiffOn ℝ ∞ (arcHeight i) (Icc 0 1)
  contDiffOn_arcLength : ∀ i, ContDiffOn ℝ ∞ (arcLength i) (Icc 0 1)
  periodic_loopHeight : ∀ i, Function.Periodic (loopHeight i) 1
  periodic_loopLength : ∀ i, Function.Periodic (loopLength i) 1
  loopHeight_mem : ∀ i t, loopHeight i t ∈ Ioo (0 : ℝ) 1
  arcHeight_mem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcHeight i t ∈ Ioo (0 : ℝ) 1
  loopLength_pos : ∀ i t, 0 < loopLength i t
  arcLength_pos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < arcLength i t
  /-- The order of the heights is kept. -/
  mul_pos : ∀ p q : T.Param, (T.pointAt p).proj ≠ (T.pointAt q).proj →
    (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∨
      SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1 →
    0 < ((T.pointAt p).height - (T.pointAt q).height) *
      (Sum.elim (fun a => loopHeight a.1 a.2) (fun a => arcHeight a.1 a.2) p -
        Sum.elim (fun a => loopHeight a.1 a.2) (fun a => arcHeight a.1 a.2) q)

/-- Two numbers of one sign have no convex combination zero. -/
lemma convexComb_ne_zero {a b σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (h : 0 < a * b) :
    (1 - σ) * a + σ * b ≠ 0 := fun e => by
  have h' : ((1 - σ) * a + σ * b) * a = 0 := by rw [e, zero_mul]
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ'
  · simp only [sub_zero, one_mul, zero_mul, add_zero, mul_self_eq_zero] at h'
    simp [h'] at h
  · nlinarith [_root_.mul_pos hσ' h, mul_self_nonneg a, hσ.2,
      mul_nonneg (sub_nonneg.2 hσ.2) (mul_self_nonneg a)]

/-- A convex combination of two positive numbers is positive. -/
lemma convexComb_pos {a b σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - σ) * a + σ * b := by
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ'
  · simpa
  · nlinarith [_root_.mul_pos hσ' hb, mul_nonneg (sub_nonneg.2 hσ.2) ha.le]

/-- A convex combination of two heights in the thickening is one. -/
lemma convexComb_mem {a b σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : (1 - σ) * a + σ * b ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨convexComb_pos hσ ha.1 hb.1, ?_⟩
  linarith [convexComb_pos hσ (sub_pos.2 ha.2) (sub_pos.2 hb.2)]

namespace Heights

variable {T : Tangle F} (H : T.Heights)

/-- The new height at a parameter. -/
def heightAt : T.Param → ℝ :=
  Sum.elim (fun a => H.loopHeight a.1 a.2) fun a => H.arcHeight a.1 a.2

/-- The new length at a parameter. -/
def lengthAt : T.Param → ℝ :=
  Sum.elim (fun a => H.loopLength a.1 a.2) fun a => H.arcLength a.1 a.2

/-- A loop at the stage `σ` between the old heights and lengths and the new ones. -/
def loopStage (σ : ℝ) (i : Fin T.numLoops) (t : ℝ) : FramedPoint F :=
  vertPoint (T.loop i t).proj.1 ((1 - σ) * (T.loop i t).height + σ * H.loopHeight i t)
    ((1 - σ) * (T.loop i t).vector.2 + σ * H.loopLength i t)

/-- An arc at the stage `σ` between the old heights and lengths and the new ones. -/
def arcStage (σ : ℝ) (i : Fin T.numArcs) (t : ℝ) : FramedPoint F :=
  vertPoint (T.arc i t).proj.1 ((1 - σ) * (T.arc i t).height + σ * H.arcHeight i t)
    ((1 - σ) * (T.arc i t).vector.2 + σ * H.arcLength i t)

/-- Every stage is a tangle. -/
lemma isTangleBand_stage (hT : T.IsVertical) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsTangleBand (H.loopStage σ) (H.arcStage σ) := by
  have hx : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (T.loop i t).proj.1 := fun i =>
    contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)
  have hh : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => (T.loop i t).height := fun i =>
    contMDiff_height.comp (T.isTangleBand.loops.smooth i)
  have hc : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => (T.loop i t).vector.2 := fun i =>
    contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i)
  have hy : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => (T.arc i t).proj.1) (Icc 0 1) := fun i =>
    contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)
  have hk : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (T.arc i t).height) (Icc 0 1) := fun i =>
    contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i)
  have hd : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (T.arc i t).vector.2) (Icc 0 1) := fun i =>
    contMDiff_vectorSnd.comp_contMDiffOn (T.isTangleBand.smooth i)
  have hh' : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      fun t => (1 - σ) * (T.loop i t).height + σ * H.loopHeight i t := fun i =>
    ((contDiff_const.mul (contMDiff_iff_contDiff.1 (hh i))).add
      (contDiff_const.mul (H.contDiff_loopHeight i))).contMDiff
  have hk' : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t => (1 - σ) * (T.arc i t).height + σ * H.arcHeight i t) (Icc 0 1) := fun i =>
    ((contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1 (hk i))).add
      (contDiffOn_const.mul (H.contDiffOn_arcHeight i))).contMDiffOn
  have hlpos : ∀ i t, 0 < (1 - σ) * (T.loop i t).vector.2 + σ * H.loopLength i t := fun i t => by
    obtain ⟨c, hc, e⟩ := hT.loop i t
    exact convexComb_pos hσ (by simpa [e] using hc) (H.loopLength_pos i t)
  have hapos : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (1 - σ) * (T.arc i t).vector.2 + σ * H.arcLength i t := fun i t ht => by
    obtain ⟨c, hc, e⟩ := hT.arc i t ht
    exact convexComb_pos hσ (by simpa [e] using hc) (H.arcLength_pos i t ht)
  have inj : ∀ p q : T.Param, (T.pointAt p).proj.1 = (T.pointAt q).proj.1 →
      (1 - σ) * (T.pointAt p).height + σ * H.heightAt p =
        (1 - σ) * (T.pointAt q).height + σ * H.heightAt q →
      (T.pointAt p).proj = (T.pointAt q).proj := fun p q e1 e2 => by
    by_contra hne
    refine convexComb_ne_zero hσ (H.mul_pos p q hne (.inl e1)) ?_
    show (1 - σ) * _ + σ * (H.heightAt p - H.heightAt q) = 0
    linear_combination e2
  refine ⟨⟨fun i => ?_, fun i t => ?_, fun i j s t e => ?_, fun i t => ?_⟩, fun i => ?_,
    fun i j s hs t ht e => ?_, fun i j s t ht e => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i t => T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior,
    T.isTangleBand.end_boundary, fun i b => ?_, fun i t ht => ?_,
    fun i b => ⟨_, hapos i _ (endTime_mem b), rfl⟩, fun p q hpq he e => ?_⟩
  · exact contMDiff_vertPoint (hx i) (hh' i)
      ((contDiff_const.mul (contMDiff_iff_contDiff.1 (hc i))).add
        (contDiff_const.mul (H.contDiff_loopLength i))).contMDiff
  · simp only [loopStage, T.isTangleBand.loops.periodic i t, H.periodic_loopHeight i t,
      H.periodic_loopLength i t]
  · exact T.isTangleBand.loops.injective i j s t
      (inj (.inl (i, s)) (.inl (j, t)) (congrArg (fun z : F × ℝ => z.1) e :)
        (congrArg (fun z : F × ℝ => z.2) e :))
  · refine linearIndependent_vertical ?_ (hlpos i t).ne'
    obtain ⟨c, hc', e⟩ := hT.loop i t
    have h := T.isTangleBand.loops.independent i t
    erw [curveVelocity_prodMk_fst ((hx i).mdifferentiableAt (by simp))
      ((hh' i).mdifferentiableAt (by simp))]
    have hv := curveVelocity_prodMk_fst ((hx i).mdifferentiableAt (x := t) (by simp))
      ((hh i).mdifferentiableAt (x := t) (by simp))
    rw [← hv]
    refine fst_ne_zero_of_linearIndependent hc'.ne' ?_
    rw [← e]
    exact h
  · exact contMDiffOn_vertPoint (hy i) (hk' i)
      ((contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1 (hd i))).add
        (contDiffOn_const.mul (H.contDiffOn_arcLength i))).contMDiffOn
  · exact T.isTangleBand.injective i j s hs t ht
      (inj (.inr (i, ⟨s, hs⟩)) (.inr (j, ⟨t, ht⟩)) (congrArg (fun z : F × ℝ => z.1) e :)
        (congrArg (fun z : F × ℝ => z.2) e :))
  · exact T.isTangleBand.disjoint i j s t ht
      (inj (.inl (i, s)) (.inr (j, ⟨t, ht⟩)) (congrArg (fun z : F × ℝ => z.1) e :)
        (congrArg (fun z : F × ℝ => z.2) e :))
  · exact convexComb_mem hσ (T.isTangleBand.loop_height i t) (H.loopHeight_mem i t)
  · exact convexComb_mem hσ (T.isTangleBand.arc_height i t ht) (H.arcHeight_mem i t ht)
  · have h := T.isTangleBand.transverse i b
    erw [arcVelocity_prodMk_fst (endTime_mem b)
      ((hy i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
      ((hk' i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))]
    erw [← arcVelocity_prodMk_fst (endTime_mem b)
      ((hy i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
      ((hk i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))]
    exact h
  · refine linearIndependent_vertical ?_ (hapos i t ht).ne'
    obtain ⟨c, hc', e⟩ := hT.arc i t ht
    erw [arcVelocity_prodMk_fst ht ((hy i t ht).mdifferentiableWithinAt (by simp))
      ((hk' i t ht).mdifferentiableWithinAt (by simp))]
    rw [← arcVelocity_prodMk_fst ht ((hy i t ht).mdifferentiableWithinAt (by simp))
      ((hk i t ht).mdifferentiableWithinAt (by simp))]
    refine fst_ne_zero_of_linearIndependent hc'.ne' ?_
    rw [← e]
    exact T.isTangleBand.independent i t ht
  · have hne : (T.endPoint p).proj ≠ (T.endPoint q).proj := fun h =>
      T.isTangleBand.heights_ne p q hpq he (congrArg Prod.snd h)
    refine convexComb_ne_zero hσ (H.mul_pos (T.endParam p) (T.endParam q) hne (.inr he)) ?_
    simp only [arcStage, height_vertPoint] at e
    show (1 - σ) * ((T.arc p.1 (endTime p.2)).height - (T.arc q.1 (endTime q.2)).height) +
      σ * (H.arcHeight p.1 (endTime p.2) - H.arcHeight q.1 (endTime q.2)) = 0
    linear_combination e

/-- The tangle with the new heights and lengths. -/
def tangle (hT : T.IsVertical) : Tangle F where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop := H.loopStage 1
  arc := H.arcStage 1
  isTangleBand := H.isTangleBand_stage hT ⟨zero_le_one, le_rfl⟩

/-- The framing of the new tangle is vertical. -/
lemma isVertical_tangle (hT : T.IsVertical) : (H.tangle hT).IsVertical :=
  ⟨fun i t => ⟨_, by simpa using H.loopLength_pos i t, rfl⟩,
    fun i t ht => ⟨_, by simpa using H.arcLength_pos i t ht, rfl⟩⟩

/-- The framed point of the new tangle at a parameter. -/
lemma pointAt_tangle (hT : T.IsVertical) (p : T.Param) :
    (H.tangle hT).pointAt p = vertPoint (T.pointAt p).proj.1 (H.heightAt p) (H.lengthAt p) := by
  rcases p with ⟨i, t⟩ | ⟨i, t⟩ <;>
    simp [tangle, pointAt, loopStage, arcStage, heightAt, lengthAt]

/-- The stages of a loop form a smooth family. -/
lemma contMDiff_loopStage_family (i : Fin T.numLoops) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      fun p : ℝ × ℝ => H.loopStage (Real.smoothTransition p.1) i p.2 := by
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => p.2 := contDiff_snd.contMDiff
  have hσ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine contMDiff_vertPoint ((contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)).comp hw)
    ?_ ?_
  · exact (((contDiff_const.sub hσ').mul ((contMDiff_iff_contDiff.1
      (contMDiff_height.comp (T.isTangleBand.loops.smooth i))).comp contDiff_snd)).add
      (hσ'.mul ((H.contDiff_loopHeight i).comp contDiff_snd))).contMDiff
  · exact (((contDiff_const.sub hσ').mul ((contMDiff_iff_contDiff.1
      (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i))).comp contDiff_snd)).add
      (hσ'.mul ((H.contDiff_loopLength i).comp contDiff_snd))).contMDiff

/-- The stages of an arc form a smooth family. -/
lemma contMDiffOn_arcStage_family (i : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => H.arcStage (Real.smoothTransition p.1) i p.2) (univ ×ˢ Icc 0 1) := by
  have hmap : MapsTo (fun p : ℝ × ℝ => p.2) (univ ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun p hp =>
    hp.2
  have hσ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition p.1)
      (univ ×ˢ Icc (0 : ℝ) 1) := (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  refine contMDiffOn_vertPoint ((contMDiff_shadow.comp_contMDiffOn
    (T.isTangleBand.smooth i)).comp contDiff_snd.contMDiff.contMDiffOn hmap) ?_ ?_
  · exact (((contDiffOn_const.sub hσ').mul ((contMDiffOn_iff_contDiffOn.1
      (contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i))).comp
        contDiff_snd.contDiffOn hmap)).add
      (hσ'.mul ((H.contDiffOn_arcHeight i).comp contDiff_snd.contDiffOn hmap))).contMDiffOn
  · exact (((contDiffOn_const.sub hσ').mul ((contMDiffOn_iff_contDiffOn.1
      (contMDiff_vectorSnd.comp_contMDiffOn (T.isTangleBand.smooth i))).comp
        contDiff_snd.contDiffOn hmap)).add
      (hσ'.mul ((H.contDiffOn_arcLength i).comp contDiff_snd.contDiffOn hmap))).contMDiffOn

/-- The tangle with the new heights is isotopic to the old one, component by component. -/
theorem isotopicVia (hT : T.IsVertical) :
    T.IsotopicVia (H.tangle hT) (Equiv.refl _) fun _ => false := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨Equiv.refl _, fun _ => false,
    fun i p => H.loopStage (Real.smoothTransition p.1) i p.2,
    fun i p => H.arcStage (Real.smoothTransition p.1) i p.2, H.contMDiff_loopStage_family,
    H.contMDiffOn_arcStage_family,
    fun s => H.isTangleBand_stage hT (hσ s), fun i t => ?_, fun i t ht => ?_,
    fun i t => by simp [tangle]; rfl, fun i t _ => by simp [tangle]; rfl⟩
  · obtain ⟨c, -, e⟩ := hT.loop i t
    simp [loopStage, e, ← eq_vertPoint e]
  · obtain ⟨c, -, e⟩ := hT.arc i t ht
    simp [arcStage, e, ← eq_vertPoint e]

/-- The stated tangle with the new heights is isotopic to the old one. -/
theorem isIsotopic (α : StatedTangle F) (H : α.toTangle.Heights) (hT : α.toTangle.IsVertical) :
    α.IsIsotopic ⟨H.tangle hT, α.state⟩ :=
  .rel _ _ ⟨_, _, H.isotopicVia hT, fun i b => by cases b <;> rfl⟩

end Heights

end Tangle

end Canon.Skein

end
