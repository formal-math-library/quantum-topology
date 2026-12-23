import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.CollarAction
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Class
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.HandlebodyChart
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.LowCollar
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The diagonal loop in the collar of the upper handlebody

The ellipse round `(-1, -1)` and `(1, 1)` in the four-punctured plane, put into the collar, is in
the coordinates of the handlebody a combination of the outer loop and the product of the inner
loops of the twice-punctured disc.

## Main results

* `Canon.PlatModel.map_layerMap_diagonalCurve`
* `Canon.PlatModel.collarUnion_diagonal_vacuum`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function
open Canon.Skein (twicePuncturedDisc thickeningOrientation)
open Canon.Skein.TwicePuncturedDisc (IsDiscSpaceLink discModel discRegion discToSpace spaceModel
  spaceToDisc spaceFramed discToSpace_spaceToDisc differential_spaceToDisc
  contMDiff_discToSpace differential_discToSpace isOpen_discRegion loopLeft loopRight loopOuter)
open Canon.Skein.Closure (sn cn sn_add_one cn_add_one contDiff_sn contDiff_cn hasDerivAt_sn
  hasDerivAt_cn sn_sq_add_cn_sq exists_eq_add_int)
open Canon.Skein.TwicePuncturedDisc.DiagonalLoop (diagonalPoint isDiscSpaceLink_diagonalPoint
  mk_diagonalLoop)

namespace Canon.Skein.TwicePuncturedDisc

/-- A positive multiple of the framing gives an isotopic link. -/
lemma IsDiscSpaceLink.smul_framing {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ}
    (h : IsDiscSpaceLink V F) {c : ℝ} (hc : c ≠ 0) :
    IsDiscSpaceLink V fun i t => c • F i t := by
  refine ⟨h.smooth, fun i => (h.smooth_framing i).const_smul c, h.mem, h.periodic,
    fun i t => congrArg (c • ·) (h.periodic_framing i t), h.injective, fun i t => ?_⟩
  have h' := h.independent i t
  rw [LinearIndependent.pair_iff] at h' ⊢
  intro a b hab
  obtain ⟨ha, hb⟩ := h' a (b * c) (by rwa [mul_smul])
  exact ⟨ha, (mul_eq_zero.1 hb).resolve_right hc⟩

lemma IsDiscSpaceLink.isIsotopic_smul_framing {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ}
    (h : IsDiscSpaceLink V F) {c : ℝ} (hc : 0 < c) :
    h.link.IsIsotopic (h.smul_framing hc.ne').link := by
  refine h.isIsotopic (h.smul_framing hc.ne') (fun i q => V i q.2)
    (fun i q => (1 + q.1 * (c - 1)) • F i q.2) (fun i => (h.smooth i).comp contDiff_snd)
    (fun i => (contDiff_const.add (contDiff_fst.mul contDiff_const)).smul
      ((h.smooth_framing i).comp contDiff_snd))
    (fun u hu => h.smul_framing (c := 1 + u * (c - 1)) ?_)
        (fun i t => by simp) fun i t => ⟨rfl, by simp⟩
  rcases hu.2.eq_or_lt with e | e
  · rw [e]; simpa using hc.ne'
  · nlinarith [hu.1, mul_nonneg hu.1 hc.le]

end Canon.Skein.TwicePuncturedDisc

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The ellipse round `(-1, -1)` and `(1, 1)` in the plane. -/
def diagonalEllipse (t : ℝ) : ℝ × ℝ := (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t)

lemma diagonalEllipse_notMem (t : ℝ) : diagonalEllipse t ∉ endPoints := by
  rintro ⟨h1, h2⟩
  simp only [diagonalEllipse] at h1 h2
  have hC := sn_sq_add_cn_sq t
  have hc : cn t ^ 2 = (4 / 5) ^ 2 := by linarith
  have hs : sn t ^ 2 = (3 / 5) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with e | e <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with e' | e' <;> rw [e, e'] at h2 <;> norm_num at h2

lemma hasDerivAt_diagonalEllipse (t : ℝ) : HasDerivAt diagonalEllipse
    (5 / 4 * -(2 * π * sn t), 5 / 4 * -(2 * π * sn t) + 1 / 2 * (2 * π * cn t)) t :=
  ((hasDerivAt_cn t).const_mul (5 / 4)).prodMk
    (((hasDerivAt_cn t).const_mul (5 / 4)).add ((hasDerivAt_sn t).const_mul (1 / 2)))

/-- The ellipse round `(-1, -1)` and `(1, 1)` as a curve in the four-punctured plane. -/
def diagonalCurve : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane where
  toFun t := ⟨diagonalEllipse t, diagonalEllipse_notMem t⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1
    (show ContDiff ℝ ∞ diagonalEllipse from (contDiff_const.mul contDiff_cn).prodMk
      ((contDiff_const.mul contDiff_cn).add (contDiff_const.mul contDiff_sn))).contMDiff
  periodic t := Subtype.ext (by simp [diagonalEllipse, cn_add_one, sn_add_one])
  injective_mod s t h := by
    have h' : diagonalEllipse s = diagonalEllipse t := congrArg Subtype.val h
    simp only [diagonalEllipse, Prod.mk.injEq] at h'
    exact exists_eq_add_int (by linarith) (by linarith)
  immersion t h0 := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun t => (⟨diagonalEllipse t, diagonalEllipse_notMem t⟩ : fourPuncturedPlane) :=
      (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1
        (show ContDiff ℝ ∞ diagonalEllipse from (contDiff_const.mul contDiff_cn).prodMk
          ((contDiff_const.mul contDiff_cn).add (contDiff_const.mul contDiff_sn))).contMDiff
    have hd := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp) (x := t))
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) diagonalEllipse t (1 : ℝ) = 0 := by
      rw [show diagonalEllipse = Subtype.val ∘ (fun t =>
        (⟨diagonalEllipse t, diagonalEllipse_notMem t⟩ : fourPuncturedPlane)) from rfl, hd]
      exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Subtype.val
        (⟨diagonalEllipse t, diagonalEllipse_notMem t⟩ : fourPuncturedPlane) w) h0).trans
          (ContinuousLinearMap.map_zero _)
    rw [mfderiv_eq_fderiv] at h1
    replace h1 : deriv diagonalEllipse t = 0 := h1
    rw [(hasDerivAt_diagonalEllipse t).deriv] at h1
    simp only [Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero, pi_ne_zero, OfNat.ofNat_ne_zero,
      false_or, div_eq_zero_iff] at h1
    have hC := sn_sq_add_cn_sq t
    obtain ⟨e1, e2⟩ := h1
    rw [e1] at e2 hC
    simp [pi_ne_zero] at e2
    rw [e2] at hC
    norm_num at hC

lemma coe_diagonalCurve (t : ℝ) : ((diagonalCurve t : fourPuncturedPlane) : ℝ × ℝ) =
    (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t) := rfl

/-- The differential of a map into the upper handlebody is that of the map into space. -/
lemma mfderiv_upperHandlebody_apply {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
    {f : M → upperHandlebody} {x : M} (hf : MDifferentiableAt I (𝓡 3) f x) {g : M → E}
    (hg : ∀ y, (f y : E) = g y) (v : TangentSpace I x) :
    (mfderiv I (𝓡 3) f x v : E) = mfderiv I (𝓡 3) g x v := by
  have h := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hf
  rw [mfderiv_opens_val] at h
  rw [← show Subtype.val ∘ f = g from funext hg]
  exact (DFunLike.congr_fun h v).symm

/-- The coordinates of the handlebody carry framed points by their differential. -/
lemma tangentMap_handlebodyEmbedding {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion)
    (v : (ℝ × ℝ) × ℝ) (q : upperHandlebody) (hq : (q : E) = handlebodyMap p) :
    tangentMap discModel (𝓡 3) handlebodyEmbedding (spaceFramed p v) =
      ⟨q, (fderiv ℝ handlebodyMap p v : E)⟩ := by
  refine Bundle.TotalSpace.ext (Subtype.ext ?_) (heq_of_eq ?_)
  · show handlebodyMap (discToSpace (spaceToDisc p)) = (q : E)
    rw [discToSpace_spaceToDisc hp, hq]
  · show mfderiv discModel (𝓡 3) handlebodyEmbedding (spaceToDisc p)
      (differential spaceModel discModel spaceToDisc p v) = _
    rw [differential_spaceToDisc hp]
    refine (mfderiv_upperHandlebody_apply
      (contMDiff_handlebodyEmbedding.mdifferentiableAt (by simp))
      (g := handlebodyMap ∘ discToSpace) (fun _ => rfl) _).trans ?_
    have hm : DifferentiableAt ℝ handlebodyMap (discToSpace (spaceToDisc p)) := by
      rw [discToSpace_spaceToDisc hp]
      exact (contDiffOn_handlebodyMap.contDiffAt (isOpen_discRegion.mem_nhds hp)).differentiableAt
        (by simp)
    have hd := differential_comp
      hm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (contMDiff_discToSpace.mdifferentiableAt (x := spaceToDisc p) (by simp))
    rw [differential_discToSpace, ContinuousLinearMap.comp_id] at hd
    refine (DFunLike.congr_fun hd _).trans ?_
    show mfderiv spaceModel (𝓡 3) handlebodyMap (discToSpace (spaceToDisc p)) v = _
    rw [mfderiv_eq_fderiv, discToSpace_spaceToDisc hp]
    rfl

/-- In the collar the vertical vector is lifted upwards. -/
lemma tangentMap_layerMap_vertical {a w : ℝ} (h : IsLayer a w) (p : fourPuncturedPlane)
    (z : openUnitInterval) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (layerMap h)
      ⟨(p, z), (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩ =
      ⟨layerMap h (p, z), (EuclideanSpace.single 2 w : E)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (layerMap h) (p, z) _ = _
  refine (mfderiv_upperHandlebody_apply ((contMDiff_layerMap h).mdifferentiableAt (by simp))
    (g := layerSpace a w ∘ planeCoordinates) (fun _ => rfl) _).trans ?_
  have hs : ContDiff ℝ ∞ (layerSpace a w) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [layerSpace] <;> fun_prop
  have hd := differential_comp
    (hs.contMDiff.mdifferentiableAt (x := planeCoordinates (p, z)) (by simp))
    (contMDiff_planeCoordinates.mdifferentiableAt (x := (p, z)) (by simp))
  rw [differential_planeCoordinates, ContinuousLinearMap.comp_id] at hd
  refine (DFunLike.congr_fun hd _).trans ?_
  show mfderiv spaceModel (𝓡 3) (layerSpace a w) (planeCoordinates (p, z)) _ = _
  rw [mfderiv_eq_fderiv]
  set x := planeCoordinates (p, z)
  have hx : HasDerivAt (fun u : ℝ => x + u • (((0, 0), 1) : (ℝ × ℝ) × ℝ)) ((0, 0), 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0, 0), 1) : (ℝ × ℝ) × ℝ)).const_add x
  have e1 := (hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have e2 : HasDerivAt (fun u : ℝ => layerSpace a w (x + u • (((0, 0), 1) : (ℝ × ℝ) × ℝ)))
      (EuclideanSpace.single 2 w) 0 := by
    have : (fun u : ℝ => layerSpace a w (x + u • (((0, 0), 1) : (ℝ × ℝ) × ℝ))) =
        fun u => layerSpace a w x + u • EuclideanSpace.single 2 w := funext fun u => by
      ext i
      fin_cases i <;> simp [layerSpace]
      ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) w)).const_add
      (layerSpace a w x)
  exact e1.unique e2

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The diagonal curve in the collar, in terms of the three loops of the twice-punctured disc. -/
theorem map_layerMap_diagonalCurve :
    SkeinModule.map (o := thickeningOrientation planarOrientation) (o' := upperOrientation) R A
        (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
        (isOrientationPreserving_layerMap _)
        (SkeinAlgebra.mk planarOrientation R A diagonalCurve.flatLift) =
      SkeinModule.map (o := thickeningOrientation Skein.TwicePuncturedDisc.orientation)
        (o' := upperOrientation) R A contMDiff_handlebodyEmbedding injective_handlebodyEmbedding
        isOrientationPreserving_handlebodyEmbedding
        ((-(↑A⁻¹ : R) ^ 4) •
            SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A loopOuter.flatLift +
          (-(↑A⁻¹ : R) ^ 2) •
            (SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A loopLeft.flatLift *
              SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A loopRight.flatLift)) := by
  have hε : (1 / 32 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) := by norm_num
  have h := isDiscSpaceLink_diagonalPoint hε
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  rw [← mk_diagonalLoop A hε,
    SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (h.isIsotopic_smul_framing hc)]
  refine (SkeinModule.map_mk ..).trans (Eq.trans ?_ (SkeinModule.map_mk ..).symm)
  refine SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)
  show tangentMap discModel (𝓡 3) handlebodyEmbedding
      (spaceFramed (handlebodyCoord (diagonalPoint (1 / 32) t))
        ((1 / 16 : ℝ) • fderiv ℝ handlebodyCoord (diagonalPoint (1 / 32) t)
          (EuclideanSpace.single 2 1))) =
    tangentMap _ _ (layerMap isLayer_collar) ⟨(diagonalCurve t, _), (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩
  rw [tangentMap_layerMap_vertical]
  have hz : 0 < diagonalPoint (1 / 32 : ℝ) t 2 := by simp [diagonalPoint]
  have hmap := handlebodyMap_handlebodyCoord hz
  have hpt : (layerMap isLayer_collar (diagonalCurve t, middleHeight) : E) =
      diagonalPoint (1 / 32) t := by
    ext i
    fin_cases i <;> simp [layerMap, layerSpace, diagonalPoint, coe_diagonalCurve,
      middleHeight]
    norm_num
  rw [tangentMap_handlebodyEmbedding (h.mem 0 t) _ _ (hpt.trans hmap.symm)]
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  have hd : DifferentiableAt ℝ handlebodyMap (handlebodyCoord (diagonalPoint (1 / 32) t)) :=
    (contDiffOn_handlebodyMap.contDiffAt (isOpen_discRegion.mem_nhds (h.mem 0 t))).differentiableAt
      (by simp)
  have hg : DifferentiableAt ℝ handlebodyCoord (diagonalPoint (1 / 32) t) :=
    ((Skein.TwicePuncturedDisc.DiagonalLoop.contDiff_shrinkSpace.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).comp _
        ((contDiffAt_stretchedCoord hz).differentiableAt (by simp))
  have hid : handlebodyMap ∘ handlebodyCoord =ᶠ[nhds (diagonalPoint (1 / 32 : ℝ) t)] id := by
    filter_upwards [((isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (show diagonalPoint (1 / 32 : ℝ) t ∈ {q : E | 0 < q 2} from hz))] with q hq
    exact handlebodyMap_handlebodyCoord hq
  have hcomp := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd hg, fderiv_id] at hcomp
  have e : fderiv ℝ handlebodyMap (handlebodyCoord (diagonalPoint (1 / 32) t))
      (fderiv ℝ handlebodyCoord (diagonalPoint (1 / 32) t) (EuclideanSpace.single 2 1)) =
      (EuclideanSpace.single 2 1 : E) := DFunLike.congr_fun hcomp _
  show fderiv ℝ handlebodyMap _ ((1 / 16 : ℝ) • _) = EuclideanSpace.single 2 _
  rw [map_smul, e]
  ext j
  fin_cases j <;> simp

/-- A curve along the diagonal ellipse acts on the empty skein of the handlebody by that
combination of the three loops. -/
theorem collarUnion_diagonal_vacuum (g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (hg : ∀ t, ((g t : fourPuncturedPlane) : ℝ × ℝ) =
      (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t)) :
    collarUnion R A (g.skein planarOrientation R A) (handlebodyVacuum R A) =
      SkeinModule.map (o := thickeningOrientation Skein.TwicePuncturedDisc.orientation)
        (o' := upperOrientation) R A contMDiff_handlebodyEmbedding injective_handlebodyEmbedding
        isOrientationPreserving_handlebodyEmbedding
        ((-(↑A⁻¹ : R) ^ 4) • loopOuter.skein Skein.TwicePuncturedDisc.orientation R A +
          (-(↑A⁻¹ : R) ^ 2) • (loopLeft.skein Skein.TwicePuncturedDisc.orientation R A *
            loopRight.skein Skein.TwicePuncturedDisc.orientation R A)) := by
  obtain rfl : g = diagonalCurve := by
    obtain ⟨f, h1, h2, h3, h4⟩ := g
    obtain rfl : f = fun t => ⟨diagonalEllipse t, diagonalEllipse_notMem t⟩ :=
      funext fun t => Subtype.ext (hg t)
    rfl
  exact (collarUnion_handlebodyVacuum R A _).trans (map_layerMap_diagonalCurve R A)

end Canon.PlatModel

end
