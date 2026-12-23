import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.LevelFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# The middle level after surgery along a band

The zero level of the height on the cylinder surgered along a band is the surface cut along the
band and capped: the two caps are meridian discs of the new solid torus.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery.cutMap`: the cut and capped surface as the zero level.

## Main results

* `Canon.DecoratedSurface.BandSurgery.range_cutMap`
* `Canon.DecoratedSurface.BandSurgery.preservesOrientation_cutMap`
-/

noncomputable section

open Set Filter Function Topology Real Module
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open TQFT (isLocalDiffeomorph_circleExp)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier} (c : γ.CutAndCap)

/-- The cap on one of the two sides. -/
private def capDisc (b : Bool) : EuclideanSpace ℝ (Fin 2) → c.surface.carrier :=
  bif b then c.disc₁ else c.disc₂

/-- The angle of the meridian disc on one of the two sides. -/
private def capAngle (b : Bool) : ℝ := bif b then 0 else π

private lemma isLocalDiffeomorph_capDisc (b : Bool) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (capDisc c b) := by
  cases b
  exacts [c.isLocalDiffeomorph_disc₂, c.isLocalDiffeomorph_disc₁]

private lemma capDisc_ne_centre (b : Bool) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    capDisc c b y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)ᶜ := by
  cases b <;> simp only [capDisc, cond_true, cond_false, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or]
  · exact ⟨(Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨y, rfl⟩).symm,
      c.injective_disc₂.ne hy⟩
  · exact ⟨c.injective_disc₁.ne hy,
      Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨y, rfl⟩ ⟨0, rfl⟩⟩

private lemma band_notMem_range {q : ℝ × ℝ} (hq : q.2 ≠ 0) : c.band q ∉ γ.range := by
  rintro ⟨t, ht⟩
  exact hq ((c.isAnnularBand_band.injective_mod (t, 0) q
    ((c.band_core t).trans ht)).1).symm

/-- Off its centre a cap is one side of the band. -/
private lemma invFun_capDisc (b : Bool) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    c.invFun (capDisc c b y) = c.band ((Complex.orthonormalBasisOneI.repr.symm y).arg / (2 * π),
      ‖y‖ * cos (capAngle b)) := by
  set a := (Complex.orthonormalBasisOneI.repr.symm y).arg / (2 * π)
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  cases b
  · have h := c.toFun_band_neg (a, -‖y‖) (neg_neg_iff_pos.2 hy')
    simp only [neg_neg] at h
    rw [turnPolar_arg] at h
    simp only [capDisc, capAngle, cond_false, cos_pi, mul_neg, mul_one, ← h]
    exact c.leftInvOn (band_notMem_range c (neg_ne_zero.2 hy'.ne'))
  · have h := c.toFun_band_pos (a, ‖y‖) hy'
    rw [turnPolar_arg] at h
    simp only [capDisc, capAngle, cond_true, cos_zero, mul_one, ← h]
    exact c.leftInvOn (band_notMem_range c (q := (a, ‖y‖)) hy'.ne')

private lemma norm_repr_symm (y : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.orthonormalBasisOneI.repr.symm y‖ = ‖y‖ :=
  LinearIsometryEquiv.norm_map _ y

private lemma sin_capAngle (b : Bool) : sin (capAngle b) = 0 := by cases b <;> simp [capAngle]

private lemma cos_capAngle_mul_self (b : Bool) : cos (capAngle b) * cos (capAngle b) = 1 := by
  cases b <;> simp [capAngle]

/-- The middle times increase. -/
private lemma preservesOrientation_middleTime :
    PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.Icc 0 1) middleTime
      (0 : ℝ) := by
  have hv : HasDerivAt (fun t : ℝ => 1 / 2 + arctan t / (2 * π)) (1 / (2 * π)) 0 := by
    simpa using ((hasDerivAt_arctan (0 : ℝ)).div_const (2 * π)).const_add (1 / 2)
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (isOrientationPreserving_intervalVal _) ?_
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    (isLocalDiffeomorph_middleTime.mdifferentiable (by simp) 0)
  have he : (Subtype.val ∘ middleTime) = fun t => 1 / 2 + arctan t / (2 * π) :=
    funext coe_middleTime
  show PreservesOrientation (differential 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ middleTime) 0).toLinearMap
    realOrientation realOrientation
  rw [he, preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
    hv.hasFDerivAt.fderiv]
  rw [LinearMap.det_ring]
  simp [pi_pos]

/-- The cut and capped surface in the surgered cylinder: the middle level off the band core, the
centres of two meridian discs of the new torus on the caps. -/
def cutMap : c.surface.carrier → B.manifold.carrier := fun y =>
  open scoped Classical in
  if y = c.disc₁ 0 then B.newTube 0 (1, 0)
  else if y = c.disc₂ 0 then B.newTube 0 (Circle.exp π, 0)
  else B.glue (c.invFun y, middleTime 0)

variable {B c} (hc : c.band = B.band)

private abbrev centres (c : γ.CutAndCap) : Set c.surface.carrier := {c.disc₁ 0, c.disc₂ 0}

private lemma isOpen_compl_centres : IsOpen (centres c)ᶜ := (toFinite _).isClosed.isOpen_compl

include hc

private lemma mem_exterior_of_notMem {x : S.surface.carrier} (hx : x ∉ γ.range)
    (t : Icc (0 : ℝ) 1) : (x, t) ∈ B.exterior := fun h => by
  obtain ⟨s, hs⟩ := B.mem_coreCircle_tube.1 h
  exact hx ⟨s, ((congrArg Prod.fst hs).trans ((congrFun hc _).symm.trans (c.band_core s))).symm⟩

private lemma cutMap_off {y : c.surface.carrier} (hy : y ∉ centres c) :
    B.cutMap c y = B.glue (c.invFun y, middleTime 0) ∧
      (c.invFun y, middleTime 0) ∈ B.exterior := by
  refine ⟨?_, mem_exterior_of_notMem hc (c.mapsTo_invFun hy) _⟩
  simp only [centres, mem_insert_iff, mem_singleton_iff, not_or] at hy
  simp [cutMap, hy.1, hy.2]

/-- Off the band core the cut and capped surface is the middle level. -/
theorem cutMap_toFun {x : S.surface.carrier} (hx : x ∉ γ.range) :
    B.cutMap c (c.toFun x) = B.glue (x, middleTime 0) := by
  rw [(cutMap_off hc (c.mapsTo_toFun hx)).1, c.leftInvOn hx]

private lemma cutMap_capDisc (b : Bool) (y : EuclideanSpace ℝ (Fin 2)) :
    B.cutMap c (capDisc c b y) =
      B.newTube 0 (Circle.exp (capAngle b), Complex.orthonormalBasisOneI.repr.symm y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · cases b
    · have h := Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
      simp [cutMap, capDisc, capAngle, h.symm]
    · simp [cutMap, capDisc, capAngle]
  · have hC : Complex.orthonormalBasisOneI.repr.symm y ≠ 0 :=
      Complex.orthonormalBasisOneI.repr.symm.map_ne_zero_iff.2 hy
    rw [(cutMap_off hc (capDisc_ne_centre c b hy)).1, invFun_capDisc c b hy,
      (B.newTube_eq_band _ hC).1, norm_repr_symm, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sin_capAngle, mul_zero, mul_zero, hc]

theorem cutMap_disc₁ (y : EuclideanSpace ℝ (Fin 2)) :
    B.cutMap c (c.disc₁ y) = B.newTube 0 (1, Complex.orthonormalBasisOneI.repr.symm y) :=
  (cutMap_capDisc hc true y).trans (by simp [capAngle])

theorem cutMap_disc₂ (y : EuclideanSpace ℝ (Fin 2)) :
    B.cutMap c (c.disc₂ y) =
      B.newTube 0 (Circle.exp π, Complex.orthonormalBasisOneI.repr.symm y) :=
  (cutMap_capDisc hc false y).trans (by simp [capAngle])

private lemma eventuallyEq_cutMap {y : c.surface.carrier} (hy : y ∉ centres c) :
    B.cutMap c =ᶠ[𝓝 y] fun z => B.glue (c.invFun z, middleTime 0) :=
  eventually_of_mem (isOpen_compl_centres.mem_nhds hy) fun _ hz => (cutMap_off hc hz).1

omit hc in
private lemma mdifferentiableAt_invFun {y : c.surface.carrier} (hy : y ∉ centres c) :
    MDifferentiableAt (𝓡 2) (𝓡 2) c.invFun y :=
  (c.contMDiffOn_invFun.contMDiffAt (isOpen_compl_centres.mem_nhds hy)).mdifferentiableAt (by simp)

/-- The cut and capped surface is smoothly mapped. -/
theorem contMDiff_cutMap : ContMDiff (𝓡 2) (collarModel 2) ∞ (B.cutMap c) := fun y => by
  by_cases hy : y ∈ centres c
  · obtain ⟨b, rfl⟩ : ∃ b, y = capDisc c b 0 := by
      rcases hy with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    refine (isLocalDiffeomorph_capDisc c b 0).contMDiffAt_comp_iff_o.1 ?_
    rw [show B.cutMap c ∘ capDisc c b = _ from funext (cutMap_capDisc hc b)]
    exact (B.isSurgery.gluing.newTube_isLocalDiffeomorph 0).contMDiff.comp
      (contMDiff_const.prodMk
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff) 0
  · exact ((B.isLocalDiffeomorphAt_glue (cutMap_off hc hy).2).contMDiffAt.comp y
      ((c.contMDiffOn_invFun.contMDiffAt (isOpen_compl_centres.mem_nhds hy)).prodMk
        contMDiffAt_const)).congr_of_eventuallyEq (eventuallyEq_cutMap hc hy)

/-- The cut and capped surface is mapped injectively. -/
theorem injective_cutMap : Injective (B.cutMap c) := by
  have key : ∀ y, y ∈ centres c ↔ B.cutMap c y ∈ coreCircle (B.newTube 0) := fun y => by
    refine ⟨?_, fun h => by_contra fun hy => ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨1, by simp [cutMap_disc₁ hc]⟩
      · exact ⟨Circle.exp π, by simp [cutMap_disc₂ hc]⟩
    · rw [(cutMap_off hc hy).1] at h
      exact B.glue_notMem_core (cutMap_off hc hy).2 (B.coreCircle_coreTube.ge h)
  intro y z hyz
  by_cases hy : y ∈ centres c
  · have hz : z ∈ centres c := (key z).2 (hyz ▸ (key y).1 hy)
    have h12 : B.newTube 0 (1, 0) ≠ B.newTube 0 (Circle.exp π, 0) := fun h => by
      have := congrArg (fun q : Circle × ℂ => (q.1 : ℂ).re) (B.injective_newTube h)
      norm_num [Circle.coe_exp] at this
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [cutMap_disc₁ hc, cutMap_disc₂ hc, h12, h12.symm] at hyz ⊢
  · have hz : z ∉ centres c := fun hz => hy ((key y).2 (hyz ▸ (key z).1 hz))
    rw [(cutMap_off hc hy).1, (cutMap_off hc hz).1] at hyz
    have hh := congrArg Prod.fst (B.injOn_glue (cutMap_off hc hy).2 (cutMap_off hc hz).2 hyz)
    rw [← c.rightInvOn hy, ← c.rightInvOn hz, show c.invFun y = c.invFun z from hh]

/-- The cut and capped surface is the zero level of the height. -/
theorem range_cutMap : range (B.cutMap c) = B.height ⁻¹' {0} := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y ∈ centres c
    · rcases hy with rfl | rfl
      · show B.height _ = 0
        simp [cutMap_disc₁ hc, height_newTube_core]
      · show B.height _ = 0
        simp [cutMap_disc₂ hc, height_newTube_core, Circle.coe_exp]
    · show B.height _ = 0
      rw [(cutMap_off hc hy).1, B.height_glue_eq_zero_iff (cutMap_off hc hy).2, coe_middleTime]
      simp
  · intro (hq : B.height q = 0)
    by_cases hqc : q ∈ coreCircle (B.newTube 0)
    · obtain ⟨w, rfl⟩ := hqc
      change B.height (B.newTube 0 (w, 0)) = 0 at hq
      rw [height_newTube_core, mul_eq_zero,
        or_iff_right (left_ne_zero_of_mul_eq_one (cast_units_mul_self B.sign))] at hq
      obtain ⟨a, rfl⟩ := Circle.exp_surjective w
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hq
      obtain ⟨m, rfl⟩ := sin_eq_zero_iff.1 hq
      rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · refine ⟨capDisc c true 0, (cutMap_capDisc hc true 0).trans ?_⟩
        rw [show Circle.exp (capAngle true) = Circle.exp (((n + n : ℤ) : ℝ) * π) from
          Circle.exp_eq_exp.2 ⟨-n, by simp [capAngle]; ring⟩]
        simp
      · refine ⟨capDisc c false 0, (cutMap_capDisc hc false 0).trans ?_⟩
        rw [show Circle.exp (capAngle false) = Circle.exp (((2 * n + 1 : ℤ) : ℝ) * π) from
          Circle.exp_eq_exp.2 ⟨-n, by simp [capAngle]; ring⟩]
        simp
    · obtain ⟨hp, hpq⟩ := B.glue_unglue (p := q) (B.coreCircle_coreTube ▸ hqc)
      rw [← hpq, B.height_glue_eq_zero_iff hp] at hq
      have ht : (B.unglue q).2 = middleTime 0 := Subtype.ext (by simpa [coe_middleTime] using hq)
      have hx : (B.unglue q).1 ∉ γ.range := fun ⟨t, hx⟩ => hp (B.mem_coreCircle_tube.2
        ⟨t, Prod.ext (by rw [← hc, c.band_core]; exact hx.symm) ht⟩)
      refine ⟨c.toFun (B.unglue q).1, ?_⟩
      rw [cutMap_toFun hc hx, ← ht]
      exact hpq

omit hc

/-- A curve across each cap, along the core of the new torus in the direction of increasing
height. -/
private def capTransverse (B : S.BandSurgery) (b : Bool) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    B.manifold.carrier :=
  B.newTube 0 (Circle.exp (capAngle b + ((B.sign : ℤ) : ℝ) * cos (capAngle b) * q.2),
    Complex.orthonormalBasisOneI.repr.symm q.1)

private lemma isLocalDiffeomorph_capTransverse (b : Bool) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (capTransverse B b) := fun q => by
  set e : ℝ := ((B.sign : ℤ) : ℝ)
  have hee : e * e = 1 := cast_units_mul_self B.sign
  set C := Complex.orthonormalBasisOneI.repr.symm
  let T : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ) :=
    { toFun := fun q => (capAngle b + e * cos (capAngle b) * q.2, C q.1)
      invFun := fun r => (C.symm r.2, e * cos (capAngle b) * (r.1 - capAngle b))
      left_inv := fun q => Prod.ext (C.symm_apply_apply q.1) (by
        show e * cos (capAngle b) * _ = _
        linear_combination q.2 * (e * e) * cos_capAngle_mul_self b + q.2 * hee)
      right_inv := fun r => Prod.ext (by
        show _ + e * cos (capAngle b) * _ = _
        linear_combination (r.1 - capAngle b) * (e * e) * cos_capAngle_mul_self b +
          (r.1 - capAngle b) * hee) (C.apply_symm_apply r.2)
      contMDiff_toFun := ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_snd).prodMk (C.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_fst)
      contMDiff_invFun := (C.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_snd).prodMk ((contDiff_const.mul (contDiff_id.sub
          contDiff_const)).contMDiff.comp contMDiff_fst) }
  exact ((T.isLocalDiffeomorph q).comp _ _
    ((isLocalDiffeomorph_circleExp _).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _))).comp _ _
    (B.isSurgery.gluing.newTube_isLocalDiffeomorph 0 _)

/-- The velocity of the curve across a cap. -/
private def capVelocity (B : S.BandSurgery) (b : Bool) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
  differential 𝓘(ℝ) (collarModel 2) (fun t => capTransverse B b (y, t)) 0 1

private lemma differential_height_apply {u : ℝ → B.manifold.carrier} {d : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ) (collarModel 2) u 0) (hd : HasDerivAt (B.height ∘ u) d 0) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (u 0)
      (differential 𝓘(ℝ) (collarModel 2) u 0 1) = d := by
  have h1 := DFunLike.congr_fun (differential_comp (B.contMDiff_height.mdifferentiableAt (by simp))
    hu : differential 𝓘(ℝ) 𝓘(ℝ, ℝ) (B.height ∘ u) 0 = _) (1 : ℝ)
  rw [show differential 𝓘(ℝ) 𝓘(ℝ, ℝ) (B.height ∘ u) 0 = fderiv ℝ (B.height ∘ u) 0 from
    mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h1
  simpa using h1.symm

include hc

private lemma capTransverse_zero (b : Bool) (y : EuclideanSpace ℝ (Fin 2)) :
    capTransverse B b (y, 0) = B.cutMap c (capDisc c b y) := by
  simp [capTransverse, cutMap_capDisc hc]

private lemma differential_height_capVelocity (b : Bool) (y : EuclideanSpace ℝ (Fin 2)) :
    0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c (capDisc c b y))
      (capVelocity B b y) := by
  set e : ℝ := ((B.sign : ℤ) : ℝ) with he
  set C := Complex.orthonormalBasisOneI.repr.symm
  have hsin : HasDerivAt (fun t => e * sin (capAngle b + e * cos (capAngle b) * t)) 1 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (e * cos (capAngle b))).const_add
      (capAngle b)).sin.const_mul e
    refine h.congr_deriv ?_
    simp only [id, mul_zero, add_zero, mul_one]
    linear_combination (e * e) * cos_capAngle_mul_self b + cast_units_mul_self B.sign
  have hd : HasDerivAt (B.height ∘ fun t => capTransverse B b (y, t))
      (coreBump (C y) + (1 - coreBump (C y)) * (‖C y‖ / (2 * π))) 0 := by
    rw [show (B.height ∘ fun t => capTransverse B b (y, t)) = fun t => coreBump (C y) *
        (e * sin (capAngle b + e * cos (capAngle b) * t)) + (1 - coreBump (C y)) *
          (arctan (‖C y‖ * (e * sin (capAngle b + e * cos (capAngle b) * t))) / (2 * π)) from
      funext fun t => by
        simp only [capTransverse, height_newTube, tubeHeight, comp_apply, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_im, ← he]; rfl]
    refine ((hsin.const_mul _).add
      (((hsin.const_mul ‖C y‖).arctan.div_const (2 * π)).const_mul _)).congr_deriv ?_
    simp [sin_capAngle]
  have hu : MDifferentiableAt 𝓘(ℝ) (collarModel 2) (fun t => capTransverse B b (y, t)) (0 : ℝ) :=
    ((isLocalDiffeomorph_capTransverse b).mdifferentiable (by simp) _).comp (0 : ℝ)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have := differential_height_apply hu hd
  rw [capTransverse_zero hc] at this
  rw [capVelocity, this]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, coreBump.one_of_mem_closedBall (by simp [coreBump])]
    norm_num
  · have hk : 0 < ‖C y‖ / (2 * π) :=
      div_pos (norm_pos_iff.2 (C.map_ne_zero_iff.2 hy)) two_pi_pos
    rcases (coreBump.le_one (x := C y)).lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos coreBump.nonneg (mul_pos (sub_pos.2 h) hk)
    · simp [h]

/-- The zero level of the height is regular. -/
theorem differential_height_ne_zero (y : c.surface.carrier) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) ≠ 0 := by
  by_cases hy : ∃ b z, capDisc c b z = y
  · obtain ⟨b, z, rfl⟩ := hy
    exact fun h0 => (differential_height_capVelocity hc b z).ne' (by rw [h0]; rfl)
  have hy' : y ∉ centres c := by
    rintro (rfl | rfl)
    exacts [hy ⟨true, 0, rfl⟩, hy ⟨false, 0, rfl⟩]
  set x := c.invFun y
  set u : ℝ → B.manifold.carrier := fun t => B.glue (x, middleTime t)
  have hx : x ∉ range c.band := by
    rintro ⟨q, hq⟩
    have hq0 : q.2 ≠ 0 := fun h0 => c.mapsTo_invFun hy'
      ⟨q.1, (c.band_core q.1).symm.trans (by rw [← h0]; exact hq)⟩
    have h1 := c.rightInvOn hy'
    rw [show c.invFun y = c.band q from hq.symm] at h1
    rcases hq0.lt_or_gt with h | h
    · exact hy ⟨false, _, (c.toFun_band_neg q h).symm.trans h1⟩
    · exact hy ⟨true, _, (c.toFun_band_pos q h).symm.trans h1⟩
  have hτ0 : ∀ t : ℝ, (x, middleTime t) ∉ range B.tube := fun t ⟨p, hp⟩ => by
    refine hx ?_
    rw [hc, ← show (B.tube p).1 = x from congrArg Prod.fst hp]
    exact (B.tube_mem p).1
  have hd : HasDerivAt (B.height ∘ u) (1 / (2 * π)) 0 := by
    rw [show B.height ∘ u = fun t => arctan t / (2 * π) from funext fun t => by
      show B.height (B.glue _) = _
      rw [B.height_glue (hτ0 t), coe_middleTime]
      ring]
    simpa using (hasDerivAt_arctan (0 : ℝ)).div_const (2 * π)
  have hu : MDifferentiableAt 𝓘(ℝ) (collarModel 2) u 0 :=
    ((B.isLocalDiffeomorphAt_glue (cutMap_off hc hy').2).mdifferentiableAt (by simp)).comp (0 : ℝ)
      (mdifferentiableAt_const.prodMk
        (isLocalDiffeomorph_middleTime.mdifferentiable (by simp) 0))
  have := differential_height_apply hu hd
  intro h0
  rw [show u 0 = B.cutMap c y from (cutMap_off hc hy').1.symm, h0] at this
  exact (div_pos one_pos two_pi_pos).ne this

/-- The height is constant on the cut and capped surface. -/
theorem differential_height_cutMap (y : c.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y)
      (differential (𝓡 2) (collarModel 2) (B.cutMap c) y v) = 0 := by
  have h1 : B.height ∘ B.cutMap c = fun _ => 0 :=
    funext fun z => (range_cutMap hc).subset (mem_range_self z)
  have h2 := congrArg (fun u => differential (𝓡 2) 𝓘(ℝ, ℝ) u y v) h1
  rw [differential_comp (B.contMDiff_height.mdifferentiableAt (by simp))
    ((contMDiff_cutMap hc).mdifferentiableAt (by simp))] at h2
  refine h2.trans ?_
  simp only [differential, mfderiv_const]
  rfl

omit hc

/-- The surface followed by the vector `v` gives the orientation of the surgered cylinder. -/
private abbrev CompletesOrientation (B : S.BandSurgery) (c : γ.CutAndCap) (y : c.surface.carrier)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) : Prop :=
  PreservesOrientation
    ((differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
    (prodOrientation (c.surface.orientation.orient y) realOrientation)
    (B.manifold.orientation.orient (B.cutMap c y))

include hc

private lemma exists_completesOrientation {y : c.surface.carrier} (hy : y ∉ centres c) :
    ∃ v₀, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v₀ ∧
      CompletesOrientation B c y v₀ := by
  let K : c.surface.carrier × ℝ → B.manifold.carrier := fun q =>
    B.glue (c.invFun q.1, middleTime q.2)
  have hinv := mdifferentiableAt_invFun hy
  have hx := c.mapsTo_invFun hy
  have hio : PreservesOrientationAt c.surface.orientation S.surface.orientation c.invFun y := by
    have hev : c.toFun ∘ c.invFun =ᶠ[𝓝 y] id := eventually_of_mem
      (isOpen_compl_centres.mem_nhds hy) fun z hz => c.rightInvOn hz
    exact PreservesOrientationAt.of_comp_left (c.preservesOrientationAt _ hx)
      ((preservesOrientationAt_id y).congr hev)
      ((c.contMDiffOn_toFun.contMDiffAt
        (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp)) hinv
  have hmid := isLocalDiffeomorph_middleTime.mdifferentiable (by simp) (0 : ℝ)
  have hpair : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2)
      (Prod.map c.invFun middleTime) (y, (0 : ℝ)) := hinv.prodMap hmid
  have hψp :=
    (B.isLocalDiffeomorphAt_glue (cutMap_off hc hy).2).mdifferentiableAt (n := ∞) (by simp)
  have hKd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) K (y, (0 : ℝ)) :=
    hψp.comp (y, (0 : ℝ)) hpair
  have hKo : PreservesOrientationAt (c.surface.orientation.prod ManifoldOrientation.real)
      B.manifold.orientation K (y, (0 : ℝ)) := by
    refine PreservesOrientationAt.comp (N := S.identityBordism.carrier)
      (B.isSurgery.gluing.orientation _ fun _ => (cutMap_off hc hy).2) ?_ hψp hpair
    show PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) (Prod.map c.invFun middleTime)
        (y, (0 : ℝ))).toLinearMap _ _
    rw [show differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) (Prod.map c.invFun middleTime)
        (y, (0 : ℝ)) = (differential (𝓡 2) (𝓡 2) c.invFun y).prodMap
          (differential 𝓘(ℝ) (𝓡∂ 1) middleTime 0) from mfderiv_prodMap hinv hmid]
    exact PreservesOrientation.prodMap hio preservesOrientation_middleTime
  let u : ℝ → B.manifold.carrier := fun t => B.glue (c.invFun y, middleTime t)
  have hu : MDifferentiableAt 𝓘(ℝ) (collarModel 2) u 0 :=
    hψp.comp (0 : ℝ) (mdifferentiableAt_const.prodMk hmid)
  set v₀ := differential 𝓘(ℝ) (collarModel 2) u 0 1
  have hK : differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) K (y, (0 : ℝ)) =
      (differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v₀) := by
    refine ContinuousLinearMap.ext fun q => ?_
    refine (mfderiv_prod_eq_add_apply hKd).trans ?_
    rw [show differential (𝓡 2) (collarModel 2) (B.cutMap c) y =
      differential (𝓡 2) (collarModel 2) (fun z => K (z, 0)) y from
        (eventuallyEq_cutMap hc hy).mfderiv_eq]
    show _ + _ = _ + q.2 • v₀
    congr 1
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl
  have hpres : CompletesOrientation B c y v₀ := by
    show PreservesOrientation _ _ _
    rw [← hK, (cutMap_off hc hy).1]
    exact hKo
  refine ⟨v₀, lt_of_le_of_ne ?_ fun h0 => differential_height_ne_zero hc y ?_, hpres⟩
  · have hd : HasDerivAt (B.height ∘ u)
        (differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v₀) 0 := by
      have h2 := (mdifferentiableAt_iff_differentiableAt.1
        ((B.contMDiff_height.mdifferentiableAt (by simp)).comp (0 : ℝ) hu)).hasDerivAt
      have h3 := differential_height_apply hu h2
      rw [show u 0 = B.cutMap c y from (cutMap_off hc hy).1.symm] at h3
      rwa [← h3] at h2
    refine ge_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE 0)) ?_
    have hu0 : B.height (u 0) = 0 := (range_cutMap hc).subset ⟨y, (cutMap_off hc hy).1⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hp := mem_exterior_of_notMem hc (c.mapsTo_invFun hy) (middleTime t)
    obtain ⟨k, hk, hk'⟩ := B.exists_height_glue_eq hp
    rw [slope_def_field, comp_apply, comp_apply, hu0, show B.height (u t) = _ from hk',
      coe_middleTime, sub_zero, sub_zero, add_sub_cancel_left]
    have := arctan_pos.2 ht
    positivity
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := hpres.bijective.2 w
    show differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y)
      (differential (𝓡 2) (collarModel 2) (B.cutMap c) y a + s • v₀) = 0
    rw [map_add, map_smul, differential_height_cutMap hc, ← h0, smul_zero, add_zero]

private lemma completesOrientation_of_pos {y : c.surface.carrier}
    {v₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    (h₀ : 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v₀)
    (hp : CompletesOrientation B c y v₀) :
    Injective (differential (𝓡 2) (collarModel 2) (B.cutMap c) y) ∧
      ∀ v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v →
        CompletesOrientation B c y v := by
  have hi : Injective (differential (𝓡 2) (collarModel 2) (B.cutMap c) y) := fun a a' haa => by
    have hs : ((differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v₀)).toLinearMap (a, 0) =
      ((differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v₀)).toLinearMap (a', 0) :=
      congrArg (· + (0 : ℝ) • v₀) haa
    exact congrArg Prod.fst (hp.bijective.1 hs)
  exact ⟨hi, fun v hv => SphereHandle.preservesOrientation_coprod_of_pos hi
    (differential_height_cutMap hc y) h₀ hv hp⟩

private lemma completesOrientation (y : c.surface.carrier) :
    Injective (differential (𝓡 2) (collarModel 2) (B.cutMap c) y) ∧
      ∀ v, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v →
        CompletesOrientation B c y v := by
  by_cases hy : y ∈ centres c
  swap
  · obtain ⟨v₀, h₀, hp⟩ := exists_completesOrientation hc hy
    exact completesOrientation_of_pos hc h₀ hp
  obtain ⟨b, rfl⟩ : ∃ b, y = capDisc c b 0 := by
    rcases hy with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  refine completesOrientation_of_pos hc (differential_height_capVelocity hc b 0) ?_
  set D := capDisc c b
  have hD := isLocalDiffeomorph_capDisc c b
  obtain ⟨o, ho⟩ : ∃ o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ∀ z, PreservesOrientationAt o c.surface.orientation D z := by
    have hb : ∀ z, Bijective (differential (𝓡 2) (𝓡 2) D z) := fun z =>
      bijective_differential (hD z) (by simp)
    exact ⟨c.surface.orientation.comap D (hD.contMDiff.of_le (by simp)) hb,
      ManifoldOrientation.isOrientationPreserving_comap _ _ _ _⟩
  have hV := isLocalDiffeomorph_capTransverse (B := B) b
  have hsplit : ∀ z, differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) (capTransverse B b)
      (z, (0 : ℝ)) = ((differential (𝓡 2) (collarModel 2) (B.cutMap c) (D z)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (capVelocity B b z))).comp
          ((differential (𝓡 2) (𝓡 2) D z).prodMap (ContinuousLinearMap.id ℝ ℝ)) := fun z => by
    refine ContinuousLinearMap.ext fun q => ?_
    refine (mfderiv_prod_eq_add_apply (hV.mdifferentiable (by simp) _)).trans ?_
    rw [show (fun w => capTransverse B b (w, 0)) = B.cutMap c ∘ D from
        funext (capTransverse_zero hc b),
      mfderiv_comp z ((contMDiff_cutMap hc).mdifferentiableAt (by simp))
        ((hD z).mdifferentiableAt (by simp))]
    show _ + _ = _ + q.2 • capVelocity B b z
    congr 1
    rw [capVelocity, ← map_smul, smul_eq_mul, mul_one]
    rfl
  have hequiv : ∀ z, PreservesOrientationAt (o.prod ManifoldOrientation.real)
      B.manifold.orientation (capTransverse B b) (z, (0 : ℝ)) ↔
      CompletesOrientation B c (D z) (capVelocity B b z) := fun z => by
    have hpm := PreservesOrientation.prodMap (ho z) (preservesOrientation_id realOrientation)
    show PreservesOrientation _ _ (B.manifold.orientation.orient (capTransverse B b (z, 0))) ↔ _
    rw [hsplit, capTransverse_zero hc]
    exact ⟨fun h => hpm.of_comp_right h, fun h => hpm.comp h⟩
  refine (hequiv 0).1 (PreservesOrientationAt.of_isPreconnected (s := univ)
    (x := (EuclideanSpace.single 0 1, (0 : ℝ))) isPreconnected_univ
    (fun q _ => (hV.contMDiff.of_le (by simp)) q)
    (fun q _ => bijective_differential (hV q) (by simp)) (mem_univ _) ?_ (mem_univ _))
  refine (hequiv _).2 ?_
  obtain ⟨v₀, h₀, hp⟩ := exists_completesOrientation hc
    (capDisc_ne_centre c b (y := EuclideanSpace.single 0 1) (by simp))
  exact (completesOrientation_of_pos hc h₀ hp).2 _ (differential_height_capVelocity hc b _)

/-- The cut and capped surface is immersed. -/
theorem injective_differential_cutMap (y : c.surface.carrier) :
    Injective (differential (𝓡 2) (collarModel 2) (B.cutMap c) y) :=
  (completesOrientation hc y).1

/-- The cut and capped surface followed by a vector of increasing height gives the orientation of
the surgered cylinder. -/
theorem preservesOrientation_cutMap (y : c.surface.carrier)
    {v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    (hv : 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v) :
    PreservesOrientation
      ((differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (c.surface.orientation.orient y) realOrientation)
      (B.manifold.orientation.orient (B.cutMap c y)) :=
  (completesOrientation hc y).2 v hv

end Canon.DecoratedSurface.BandSurgery

end
