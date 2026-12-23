import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.View

/-!
# A chart of the box of the nested pants

Space squeezed into a cube slightly larger than the cube of the drawing, and then taken back by
the view of the box, is a ball of the nest above the small holes in which the view is, near the
column of the drawing, the identity.

## Main results

* `Canon.RoundPants.exists_box_chart`
* `Canon.RoundPants.restrict_image_column_eq`
-/

noncomputable section

open Set Function Filter Metric Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsPositiveEmbedding RibbonPicture SpacePicture closedBox columnBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map of the line onto an interval inside `(-(501 / 500), 501 / 500)` that fixes
`[-(1001 / 1000), 1001 / 1000]`. -/
private theorem exists_cube_squeeze :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, 0 < deriv s t) ∧
      (∀ t, |t| ≤ 1001 / 1000 → s t = t) ∧ ∀ t, |s t| < 501 / 500 := by
  obtain ⟨f, hf, hd, hfix, hlt⟩ :=
    exists_bounded_squeeze (show (1001 / 1000 : ℝ) < 501 / 500 by norm_num)
  have hD := fun t ↦ (hf.differentiable (by simp) t).hasDerivAt
  have hm : StrictMono f := strictMono_of_deriv_pos hd
  refine ⟨fun t ↦ -f (-f t), (hf.comp hf.neg).neg, fun t ↦ ?_, fun t ht ↦ ?_,
    fun t ↦ abs_lt.2 ⟨?_, ?_⟩⟩
  · rw [show deriv (fun t ↦ -f (-f t)) t = deriv f (-f t) * deriv f t from
      (((hD (-f t)).comp t (hD t).neg).neg.congr_deriv (by ring)).deriv]
    exact mul_pos (hd _) (hd _)
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show -f (-f t) = t
    rw [hfix t h2, hfix (-t) (by linarith), neg_neg]
  · linarith [hlt (-f t)]
  · show -f (-f t) < _
    rcases le_or_gt (-f t) (1001 / 1000) with h | h
    · rw [hfix _ h, neg_neg]
      exact hlt t
    · linarith [hm.monotone h.le, hfix _ le_rfl]

/-- The cube of the drawing is taken back by the view of the box into the nest, above the holes,
so that a positive embedding of space into the nest is near the column of the drawing inverse to
the view. -/
theorem exists_box_chart {δ : ℝ} (h1 : δ ≤ 1 / 2000) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPositiveEmbedding (standardOrientation 3) φ ∧ range φ ⊆ nestDomain.carrier ∧
      (∀ w ∈ closedBox, 0 < φ w 2) ∧
      ∀ w ∈ columnBox (-(1 + δ)) (1 + δ), boxView ∘ φ =ᶠ[𝓝 w] id := by
  obtain ⟨s, hs, hsd, hfix, hbd⟩ := exists_cube_squeeze
  let P : Fin 3 → E3 →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  set S : E3 → E3 := fun w ↦ WithLp.toLp 2 fun i ↦ s (w i)
  have hS : ContDiff ℝ ∞ S := contDiff_piLp' 2 fun i ↦ hs.comp (P i).contDiff
  have hSd : ∀ q, 0 < LinearMap.det (fderiv ℝ S q).toLinearMap := fun q ↦ by
    have he : ∀ i v, fderiv ℝ S q v i = deriv s (q i) * v i := fun i v ↦ by
      simpa [P] using DFunLike.congr_fun
        (((P i).hasFDerivAt.comp q (hS.differentiable (by simp) q).hasFDerivAt).unique
          (HasDerivAt.comp_hasFDerivAt (f := fun z : E3 ↦ z i) q
            (hs.differentiable (by simp) (q i)).hasDerivAt (P i).hasFDerivAt)) v
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, he]
    exact mul_pos (mul_pos (hsd _) (hsd _)) (hsd _)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_bijective contDiff_boxView bijective_boxView fun v ↦
    (LinearMap.equivOfDetNeZero _ (det_fderiv_boxView_pos v).ne').injective
  set φ : E3 → E3 := Φ.symm ∘ S
  have hview : ∀ w, boxView (φ w) = S w := fun w ↦ by
    rw [← hΦ]
    exact Φ.apply_symm_apply _
  have hco : ∀ w, |φ w 0| ≤ 199 / 50 ∧ |φ w 1| ≤ 11 / 100 ∧
      φ w 2 = 38 / 25 - 69 / 50 * s (w 1) := fun w ↦ by
    have c0 : -(20 / 79) * (φ w 0 - boxLean (φ w 0) (φ w 2)) = s (w 0) := by
      simpa [boxView, S] using congrArg (fun v : E3 ↦ v 0) (hview w)
    have c1 : 50 / 69 * (38 / 25 - φ w 2) = s (w 1) := by
      simpa [boxView, S] using congrArg (fun v : E3 ↦ v 1) (hview w)
    have c2 : -(10 * φ w 1) = s (w 2) := by
      simpa [boxView, S] using congrArg (fun v : E3 ↦ v 2) (hview w)
    have b0 := abs_lt.1 (hbd (w 0))
    have b2 := abs_lt.1 (hbd (w 2))
    have bl := abs_le.1 (abs_boxLean_le (φ w 0) (φ w 2))
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := Φ.symm.contMDiff.comp hS.contMDiff
  have hsi : Injective s := (strictMono_of_deriv_pos hsd).injective
  refine ⟨φ, Skein.isPositiveEmbedding_of_isOrientationPreserving hsm
    (Φ.symm.injective.comp fun a b h ↦ PiLp.ext fun i ↦
      hsi (congrArg (fun v : E3 ↦ v i) h)) fun w ↦ ?_, ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv]
    have h := hSd w
    rw [show S = boxView ∘ φ from funext fun u ↦ (hview u).symm,
      fderiv_comp w (contDiff_boxView.differentiable (by simp) _)
        (hsm.contDiff.differentiable (by simp) _),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h
    exact pos_of_mul_pos_right h (det_fderiv_boxView_pos _).le
  · rintro _ ⟨w, rfl⟩
    obtain ⟨a0, a1, a2⟩ := hco w
    obtain ⟨b1, b2⟩ := abs_lt.1 (hbd (w 1))
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      have e2 : |φ w 2| ≤ 2903 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (φ w 0), abs_nonneg (φ w 1), abs_nonneg (φ w 2)]
    · simp only [mem_iUnion, not_exists, mem_ball, not_lt, dist_eq_norm]
      intro i
      refine le_trans ?_ (PiLp.norm_apply_le (φ w - nestCentre i) 2)
      rw [Real.norm_eq_abs, show (φ w - nestCentre i) 2 = φ w 2 by simp [planePoint]]
      exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨b1, b2⟩ := abs_le.1 (hw 1)
    rw [(hco w).2.2, hfix _ (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith
  · have hb : ∀ i, |w i| < 1001 / 1000 := fun i ↦ by
      obtain ⟨c0, c2, c1⟩ := hw
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      exacts [c0.trans_lt (by norm_num), abs_lt.2 ⟨by linarith [c1.1], by linarith [c1.2]⟩,
        c2.trans_lt (by norm_num)]
    filter_upwards [(eventually_all.2 fun i ↦ ((P i).continuous.abs.continuousAt).eventually_lt
      continuousAt_const (hb i))] with u hu
    show boxView (φ u) = u
    rw [hview]
    exact PiLp.ext fun i ↦ hfix _ (le_of_lt (hu i))

/-- A chart that inverts the view of the box near the column carries what is seen there back to
the picture, each coupon being seen wholly inside the column or outside it. -/
theorem restrict_image_column_eq {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {Q : SpacePicture κ Coupon}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hφ : Differentiable ℝ φ)
    (hg : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ), boxView ∘ φ =ᶠ[𝓝 w] id)
    (hQ : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj)
    (hc : ∀ c ∈ Q.coupons, ∀ p q, boxView (c.1 p) ∈ columnBox (-(1 + δ)) (1 + δ) →
      boxView (c.1 q) ∈ columnBox (-(1 + δ)) (1 + δ)) :
    Q.restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) =
      ((Q.map boxView : SpacePicture κ Coupon).restrict
        (columnBox (-(1 + δ)) (1 + δ))).map φ := by
  set U := columnBox (-(1 + δ)) (1 + δ)
  have himage : φ '' U = boxView ⁻¹' U := Subset.antisymm
    (image_subset_iff.2 fun w hw ↦ by
      show boxView (φ w) ∈ U
      rw [show boxView (φ w) = w from (hg w hw).self_of_nhds]
      exact hw)
    fun v hv ↦ ⟨boxView v, hv, bijective_boxView.1 (hg _ hv).self_of_nhds⟩
  have hid : ∀ P : SpacePicture κ Coupon, (P.map (id : E3 → E3) : SpacePicture _ _) = P :=
    fun P ↦ by
      refine Prod.ext ?_ ?_ <;>
        simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id,
          Skein.RibbonPoint.framed, Skein.RibbonPoint.direction, Skein.RibbonPoint.colour]
  have hpts : ∀ z ∈ (Q.restrict (boxView ⁻¹' U)).points, boxView z ∈ U := by
    rintro z (⟨d, hd, rfl⟩ | hz)
    · exact hd.2
    · obtain ⟨c, ⟨hcQ, p, hp⟩, q, rfl⟩ := mem_iUnion₂.1 hz
      exact hc c hcQ p q hp
  rw [himage, RibbonPicture.restrict_map boxView Q U]
  refine (hid _).symm.trans (RibbonPicture.map_map_of_eventuallyEq
    (P := Q.restrict (boxView ⁻¹' U)) (fun d hd ↦ hQ d hd.1)
    (fun z hz ↦ ?_)
    (fun z _ ↦ (contDiff_boxView.contMDiff.mdifferentiable (by simp)) z)
    fun z _ ↦ (hφ _).mdifferentiableAt).symm
  filter_upwards [contDiff_boxView.continuous.continuousAt.eventually (hg _ (hpts z hz))]
    with v hv
  exact bijective_boxView.1 hv

end Canon.RoundPants

end
