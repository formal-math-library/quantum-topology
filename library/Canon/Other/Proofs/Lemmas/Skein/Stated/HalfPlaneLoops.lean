import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace

/-!
# Closed tangles over the half plane from vertical links in space

Space is carried into the thickening of the half plane by the exponential of the first
coordinate and the height `1/2 + z/2`. A vertically framed link in the slab `|z| < 1` becomes a
tangle without arcs.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open Closure

/-- The plane as the open half plane, by the exponential of the first coordinate. -/
def expChart (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  halfPlanePoint !₂[Real.exp (v 0), v 1, 0]

lemma expChart_eq (v : EuclideanSpace ℝ (Fin 2)) : expChart v = euclideanToHalfSpace v := by
  refine Subtype.ext ?_
  rw [expChart, val_halfPlanePoint (by simp [(Real.exp_pos _).le])]
  ext i
  fin_cases i <;> simp [euclideanToHalfSpace]

lemma isOpenEmbedding_expChart : Topology.IsOpenEmbedding expChart := by
  have h := (euclideanToHalfSpace (n := 2)).isOpenEmbedding_restrict
  have he : expChart = (euclideanToHalfSpace (n := 2)).source.domRestrict euclideanToHalfSpace ∘
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).symm := by
    funext v
    exact expChart_eq v
  rw [he]
  exact h.comp (Homeomorph.Set.univ _).symm.isOpenEmbedding

lemma val_expChart (v : EuclideanSpace ℝ (Fin 2)) :
    (expChart v).1 = !₂[Real.exp (v 0), v 1] := by
  rw [expChart, val_halfPlanePoint (by simp [(Real.exp_pos _).le])]
  simp

/-- The derivative of the exponential chart. -/
def expChartDeriv (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[Real.exp (v 0) * w 0, w 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp] lemma expChartDeriv_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    expChartDeriv v w = !₂[Real.exp (v 0) * w 0, w 1] := rfl

lemma contMDiff_expChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ expChart := by
  refine contMDiff_iff.2 ⟨isOpenEmbedding_expChart.continuous, fun a b => ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
  refine ContDiff.contDiffOn ?_
  rw [show ((𝓡∂ 2) ∘ expChart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
    fun v => !₂[Real.exp (v 0), v 1] from funext val_expChart]
  exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop

lemma hasMFDerivAt_expChart (v : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 2) expChart v (expChartDeriv v) := by
  refine ⟨isOpenEmbedding_expChart.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    mfld_simps]
  refine HasFDerivWithinAt.congr' (f := fun v : EuclideanSpace ℝ (Fin 2) =>
    (!₂[Real.exp (v 0), v 1] : EuclideanSpace ℝ (Fin 2))) ?_ (fun w _ => val_expChart w)
    (mem_univ _)
  refine hasFDerivWithinAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).exp
      |>.hasFDerivWithinAt.congr_fderiv ?_)
    ext w
    simp
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)
      |>.hasFDerivWithinAt.congr_fderiv ?_)
    ext w
    simp

/-- Space in the thickening of the half plane. -/
def spaceToThickening (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (expChart (planePoint p), 1 / 2 + 1 / 2 * p 2)

/-- The projection of space to the plane as a linear map. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := planePoint
      map_add' := fun a b => by ext i; fin_cases i <;> simp [planePoint]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [planePoint] }

@[simp] lemma planeProj_apply (p : EuclideanSpace ℝ (Fin 3)) : planeProj p = planePoint p := rfl

lemma hasMFDerivAt_spaceToThickening (p : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡 3) thickeningModel spaceToThickening p
      (((expChartDeriv (planePoint p)).comp planeProj).prod
        ((1 / 2 : ℝ) • EuclideanSpace.proj (2 : Fin 3))) := by
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 2) planeProj p planeProj :=
    planeProj.hasFDerivAt.hasMFDerivAt
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => 1 / 2 + 1 / 2 * q 2)
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul (1 / 2)).const_add _
  exact ((hasMFDerivAt_expChart (planePoint p)).comp p h1).prodMk h2.hasMFDerivAt

lemma contMDiff_spaceToThickening : ContMDiff (𝓡 3) thickeningModel ∞ spaceToThickening :=
  (contMDiff_expChart.comp planeProj.contDiff.contMDiff).prodMk
    (contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff

lemma spaceToThickening_injective : Function.Injective spaceToThickening := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : planePoint p = planePoint q := isOpenEmbedding_expChart.injective h1
  ext i
  fin_cases i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
  · simp only [spaceToThickening] at h2
    show p 2 = q 2
    linarith

lemma injective_mfderiv_spaceToThickening (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) thickeningModel spaceToThickening p) := by
  rw [(hasMFDerivAt_spaceToThickening p).mfderiv]
  intro a b h
  change EuclideanSpace ℝ (Fin 3) at a b
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have k1 : expChartDeriv (planePoint p) (planePoint a) =
      expChartDeriv (planePoint p) (planePoint b) := h1
  have k2 : 1 / 2 * a 2 = 1 / 2 * b 2 := h2
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) k1
  have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) k1
  simp [planePoint] at h0 h1'
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [h0, h1', show a 2 = b 2 by linarith]

/-- A point of space, framed vertically, in the thickening of the half plane. -/
def spacePoint (p : EuclideanSpace ℝ (Fin 3)) : FramedPoint (EuclideanHalfSpace 2) :=
  ⟨spaceToThickening p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ))⟩

lemma tangentMap_spaceToThickening (p : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) thickeningModel spaceToThickening (Closure.lift p) = spacePoint p := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) thickeningModel spaceToThickening p (EuclideanSpace.single 2 1) = _
  rw [(hasMFDerivAt_spaceToThickening p).mfderiv]
  refine Prod.ext ?_ ?_
  · show expChartDeriv (planePoint p) (planePoint (EuclideanSpace.single 2 (1 : ℝ))) = 0
    ext i
    fin_cases i <;> simp [planePoint]
  · show (1 / 2 : ℝ) * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 / 2
    simp

/-- A vertical link in the slab `|z| < 1` as a stated tangle without arcs. -/
def closedTangle (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hv : IsVertical L)
    (hz : ∀ i t, |(L.band i t).proj 2| < 1) : StatedTangle (EuclideanHalfSpace 2) where
  numLoops := L.numComponents
  numArcs := 0
  loop i t := spacePoint (L.band i t).proj
  arc i := i.elim0
  state p := p.1.elim0
  isTangleBand :=
    { loops := by
        have h := L.isFramedLinkBand.map contMDiff_spaceToThickening spaceToThickening_injective
          injective_mfderiv_spaceToThickening
        convert h using 3 with i t
        rw [hv i t, tangentMap_spaceToThickening]
        rfl
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0
      loop_height := fun i t => by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hz i t)
        show 1 / 2 + 1 / 2 * (L.band i t).proj 2 ∈ Ioo (0 : ℝ) 1
        constructor <;> linarith
      arc_height := fun i => i.elim0
      loop_interior := fun i t => (isInteriorPoint_halfPlane _).2 (by
        show 0 < (expChart (planePoint (L.band i t).proj)).1 0
        rw [val_expChart]
        simp [Real.exp_pos])
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }

lemma support_closedTangle (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hv : IsVertical L) (hz : ∀ i t, |(L.band i t).proj 2| < 1) :
    (closedTangle L hv hz).support = spacePoint '' L.image := by
  ext x
  simp only [Tangle.support, mem_union, mem_iUnion, mem_range, mem_image, FramedLink.mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨i, -⟩)
    exacts [⟨_, ⟨i, t, rfl⟩, rfl⟩, i.elim0]
  · rintro ⟨p, ⟨i, t, rfl⟩, rfl⟩
    exact .inl ⟨i, t, rfl⟩

lemma statedEnds_closedTangle (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hv : IsVertical L) (hz : ∀ i t, |(L.band i t).proj 2| < 1) :
    (closedTangle L hv hz).statedEnds = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => p.1.elim0

namespace Closure

/-- The horizontal circle of radius `1/2` about the origin. -/
def smallCircle : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := 1
  band _ := vband (fun t => (cn t - sn t) / 2) (fun t => (cn t + sn t) / 2) fun _ => 0
  isFramedLinkBand := by
    refine isFramedLinkBand_vband (fun _ => (contDiff_cn.sub contDiff_sn).div_const 2)
      (fun _ => (contDiff_cn.add contDiff_sn).div_const 2) (fun _ => contDiff_const)
      (fun _ t => by simp [sn_add_one, cn_add_one])
      (fun i j s t hu hw _ => ⟨Subsingleton.elim i j,
        exists_eq_add_int (by linarith) (by linarith)⟩) fun _ t => ?_
    have d1 : HasDerivAt (fun t => (cn t - sn t) / 2) _ t :=
      ((hasDerivAt_cn t).sub (hasDerivAt_sn t)).div_const 2
    have d2 : HasDerivAt (fun t => (cn t + sn t) / 2) _ t :=
      ((hasDerivAt_cn t).add (hasDerivAt_sn t)).div_const 2
    rw [d1.deriv, d2.deriv]
    by_contra h
    push Not at h
    have h1 : Real.pi * sn t = 0 := by linarith
    have h2 : Real.pi * cn t = 0 := by linarith
    nlinarith [sn_sq_add_cn_sq t, (mul_eq_zero.1 h1).resolve_left Real.pi_ne_zero,
      (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero]

lemma isVertical_smallCircle : IsVertical smallCircle := fun _ _ => rfl

lemma abs_height_smallCircle : ∀ i t, |(smallCircle.band i t).proj 2| < 1 := fun _ _ => by
  simp [smallCircle, vband, lift]

lemma abs_height_kink : ∀ i t, |(kink.band i t).proj 2| < 1 := fun _ t => by
  simpa [kink, vband, lift] using abs_zcoord_lt t

lemma abs_height_oneCircle : ∀ i t, |(oneCircle.band i t).proj 2| < 1 := fun _ _ => by
  simp [oneCircle, vband, lift]

lemma abs_height_twoCircles : ∀ i t, |(twoCircles.band i t).proj 2| < 1 := fun _ _ => by
  simp [twoCircles, vband, lift]

lemma smallCircle_image :
    smallCircle.image = {p | p 0 ^ 2 + p 1 ^ 2 = 1 / 4 ∧ p 2 = 0} := by
  ext p
  simp only [FramedLink.mem_image, smallCircle, vband, lift, mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    simp only [pt_zero, pt_one, pt_two, and_true]
    nlinarith [sn_sq_add_cn_sq t]
  · rintro ⟨h, h2⟩
    obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := 2 * p 1) (C := 2 * p 0) (by linarith)
    refine ⟨⟨0, Nat.one_pos⟩, t, ?_⟩
    rw [exists_pt p, pt_eq_iff, hs, hc, h2]
    refine ⟨?_, ?_, rfl⟩ <;> ring

end Closure

end Canon.Skein
