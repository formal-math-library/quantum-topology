/-
The shell of the S-move along the three tracks and at the seams.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Shell
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ShellRadial
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.HolePath

/-!
# The shell along the tracks

Along the three tracks the shell is regular and positive.  From the height `3/16` on it is, near
the tracks of the glued holes, the column of the arc, and near that of the first hole the side of
the cylinder in the coordinates of the band.

## Main results

* `BordismPresentation.ModularFunctor.hopfDir_two`, `hopfDir_four`, `hopfDir_first`.
* `BordismPresentation.ModularFunctor.contDiffAt_det3_hopfShell`.
* `BordismPresentation.ModularFunctor.solidPoint_hopfShell_four`, `solidPoint_hopfShell_two`.
* `BordismPresentation.ModularFunctor.hopfShell_first`, `eventually_hopfShell_first`.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter RibbonGraphB Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

section Coordinates

theorem bandMap_half_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1) :
    bandMap (w / 2) ∈ Complex.slitPlane := by
  obtain ⟨h1, h2, -⟩ := bandMap_half_mem hw
  refine Or.inl (not_le.1 fun h0 => ?_)
  have hn := bandRadius_pos.trans h2
  nlinarith [abs_nonneg (bandMap (w / 2)).im,
    Complex.norm_le_abs_re_add_abs_im (bandMap (w / 2)), abs_of_nonpos h0]

theorem half_ne {w : ℂ} (hw : ‖w‖ ≤ 1) :
    w / 2 ≠ (bandZero : ℂ) ∧ w / 2 ≠ (bandPole : ℂ) := by
  have h0 : bandMap (w / 2) ≠ 0 := Complex.slitPlane_ne_zero (bandMap_half_mem_slitPlane hw)
  rw [bandMap_eq] at h0
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 h0
  exact ⟨sub_ne_zero.1 ha, sub_ne_zero.1 hb⟩

theorem contDiffAt_holeCoord {w : ℂ} (hw : ‖w‖ ≤ 1) : ContDiffAt ℝ ∞ holeCoord w := by
  have hb : ContDiffAt ℝ ∞ (fun w : ℂ => bandMap (w / 2)) w := by
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => w / 2) w := contDiffAt_id.div_const 2
    exact ((hd.sub (contDiffAt_const (c := (bandZero : ℂ)))).mul
      ((hd.sub (contDiffAt_const (c := (bandPole : ℂ)))).inv (sub_ne_zero.2 (half_ne hw).2)))
  have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (bandMap (w / 2))) w :=
    ContDiffAt.comp (g := Complex.log) w
      ((Complex.contDiffAt_log (bandMap_half_mem_slitPlane hw)).restrict_scalars ℝ) hb
  have he : holeCoord = fun w => Complex.equivRealProdCLM.symm
      ((Complex.log (bandMap (w / 2))).re / bandWidth,
        (Complex.log (bandMap (w / 2))).im / (2 * Real.pi)) := by
    funext w
    apply Complex.ext <;> simp [holeCoord, Complex.log_re, Complex.log_im]
  rw [he]
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    (((Complex.reCLM.contDiff.contDiffAt.comp w hl).div_const _).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp w hl).div_const _))

theorem holeDir_half {w : ℂ} (hw : ‖w‖ ≤ 1) : holeDir (w / 2) = bandDir (holeCoord w) :=
  holeDir_eq_bandDir (half_ne hw).1 (half_ne hw).2

theorem abs_holeCoord_im_lt {w : ℂ} (hw : ‖w‖ ≤ 1) : |(holeCoord w).im| < 1 / 4 := by
  have h := (holeCoord_mem hw).2.1
  rw [abs_lt] at h ⊢
  constructor <;> nlinarith [Real.pi_gt_three]

/-- The coordinates of the first disc are positive. -/
theorem complexCross_fderiv_holeCoord_pos :
    0 < complexCross (fderiv ℝ holeCoord 0 1) (fderiv ℝ holeCoord 0 Complex.I) := by
  have hB := contDiff_bandDir.differentiable (by simp) (holeCoord 0)
  have hc := (contDiffAt_holeCoord (w := 0) (by simp)).differentiableAt (by simp)
  have hD := contDiff_holeDir.differentiable (by simp) ((0 : ℂ) / 2)
  have hhalf : HasFDerivAt (fun w : ℂ => w / 2) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul_const (2 : ℂ)⁻¹
  have h1 : HasFDerivAt (fun w : ℂ => holeDir (w / 2)) _ 0 :=
    HasFDerivAt.comp (g := holeDir) 0 hD.hasFDerivAt hhalf
  have h2 : HasFDerivAt (fun w : ℂ => holeDir (w / 2)) _ 0 :=
    (hB.hasFDerivAt.comp 0 hc.hasFDerivAt).congr_of_eventuallyEq
      (by filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
          exact holeDir_half (mem_closedBall_zero_iff.1 hw))
  have e := congrArg (fun L : ℂ →L[ℝ] ℝ × ℝ × ℝ =>
    det3 (holeDir ((0 : ℂ) / 2)) (L 1) (L Complex.I)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply] at e
  rw [det3_map_map _ (fderiv ℝ holeDir ((0 : ℂ) / 2)),
    det3_map_map _ (fderiv ℝ bandDir (holeCoord 0))] at e
  have hp := det3_holeDir_pos ((0 : ℂ) / 2)
  have hq := det3_bandDir_pos (holeCoord 0)
  rw [← holeDir_half (w := 0) (by simp)] at hq
  refine pos_of_mul_pos_left (e ▸ mul_pos ?_ hp) hq.le
  simp [complexCross]

end Coordinates

section Directions

variable {Θ : ℝ → ℂ → ℂ}

theorem pullHole_two (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    pullHole s (2 + w / 2) = 2 + w / 2 + ((s * (bandZero - 2) : ℝ) : ℂ) := by
  have h : ‖w / 2‖ ≤ 1 / 4 := by simp; linarith
  have h4 : 1 / 2 ≤ ‖(2 + w / 2) - 4‖ := by
    have := norm_sub_norm_le (2 : ℂ) (w / 2)
    rw [Complex.norm_ofNat] at this
    rw [show (2 + w / 2) - 4 = -(2 - w / 2) by ring, norm_neg]
    linarith
  rw [pullHole, add_sub_cancel_left, pullWeight_of_le h, pullWeight_of_ge h4]
  simp

/-- Near the second hole the directions are those of the pushed point. -/
theorem hopfDir_two (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    hopfDir Θ s ((2 + w / 2 : ℂ) : OnePoint ℂ) =
      holeDir (2 + w / 2 + ((s * (bandZero - 2) : ℝ) : ℂ)) := by
  rw [(hopfDir_of_disc hΘ hs (by simp; linarith)).1, pullHole_two s hw]

/-- Near the third hole the directions are those of the pushed point. -/
theorem hopfDir_four (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    hopfDir Θ s ((4 + w / 2 : ℂ) : OnePoint ℂ) =
      holeDir (4 + w / 2 + ((s * (bandPole - 4) : ℝ) : ℂ)) := by
  have hz : ‖(2 : ℂ) - conj w / 2 - 2‖ ≤ 1 / 2 := by simp; linarith
  obtain ⟨h1, h2⟩ := hopfDir_of_disc hΘ hs hz
  rw [show (4 : ℂ) + w / 2 = 6 - conj (2 - conj w / 2) by
    rw [map_sub, map_div₀, map_ofNat, Complex.conj_conj]; ring, h2, h1, ← holeDir_reflect]
  rw [show (2 : ℂ) - conj w / 2 = 2 + -conj w / 2 by ring,
    pullHole_two s (by rw [norm_neg, Complex.norm_conj]; exact hw)]
  congr 1
  rw [bandPole_sub_four]
  simp only [map_add, map_div₀, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  ring

/-- Near the first hole the directions follow the motion in the coordinates of the band. -/
theorem hopfDir_first (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    hopfDir Θ s ((w / 2 : ℂ) : OnePoint ℂ) = bandDir (Θ s (holeCoord w)) := by
  have far : ∀ c : ℂ, 2 ≤ ‖c‖ → 1 / 2 ≤ ‖w / 2 - c‖ := fun c hc => by
    have := norm_sub_norm_le c (w / 2)
    rw [norm_div, Complex.norm_ofNat] at this
    rw [norm_sub_rev]
    linarith
  have hp : pullHole s (w / 2) = w / 2 :=
    pullHole_of_mem s (far 2 (by simp)) (far 4 (by norm_num))
  have him := abs_holeCoord_im_lt hw
  rw [hopfDir_coe, hp, holeDir_half hw, flowDir, if_pos (bandDir_fst_pos him)]
  obtain ⟨h1, h2⟩ := abs_lt.1 him
  rw [dirCoord_bandDir ⟨by linarith, by linarith⟩]

/-- The middle of the lower face. -/
theorem holeDir_bandZero : holeDir (bandZero : ℂ) = (0, 0, -1) := by
  have hne : (bandZero : ℂ) ≠ (bandPole : ℂ) := fun e =>
    bandZero_lt_bandPole.ne (Complex.ofReal_inj.1 e)
  rw [holeDir_eq hne, bandMap_eq, sub_self, zero_div]
  simp

theorem holeDir_bandPole : holeDir (bandPole : ℂ) = (0, 0, 1) := by
  have h := holeDir_reflect (bandZero : ℂ)
  rw [Complex.conj_ofReal, holeDir_bandZero] at h
  simpa [bandZero, bandPole, show (6 : ℂ) - (3 - limitOffset) = 3 + limitOffset by ring] using h

end Directions

section Regularity

/-- The pressed shell over moving directions. -/
theorem contDiffAt_det3_shell_comp {B : ℂ → ℝ × ℝ × ℝ} {u : ℂ × ℝ → ℂ}
    {F : ℂ × ℝ → ℝ × ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hB : ContDiff ℝ ∞ B)
    (hu : ∀ y, B y ∈ unitDirs)
    (hB' : ∀ y, 0 < det3 (B y) (fderiv ℝ B y 1) (fderiv ℝ B y Complex.I))
    (hd : ContDiffAt ℝ ∞ u (0, t))
    (hJ : 0 < complexCross (fderiv ℝ u (0, t) (1, 0)) (fderiv ℝ u (0, t) (Complex.I, 0)))
    (hax : 1 / 16 ≤ t → (B (u (0, t))).1 = 0 ∧ (B (u (0, t))).2.1 = 0 ∨ (B (u (0, t))).2.2 = 0)
    (hF : F =ᶠ[𝓝 (0, t)] fun q => pressMap (shellRadius q.2 (B (u q)) • B (u q))) :
    ContDiffAt ℝ ∞ F (0, t) ∧ 0 < det3 (fderiv ℝ F (0, t) (1, 0))
      (fderiv ℝ F (0, t) (Complex.I, 0)) (fderiv ℝ F (0, t) (0, 1)) := by
  set y := u (0, t)
  set G : ℂ × ℝ → ℝ × ℝ × ℝ := fun q => pressMap (shellRadius q.2 (B q.1) • B q.1)
  have hG : ContDiffAt ℝ ∞ G (y, t) ∧ 0 < det3 (fderiv ℝ G (y, t) (1, 0))
      (fderiv ℝ G (y, t) (Complex.I, 0)) (fderiv ℝ G (y, t) (0, 1)) := by
    by_cases h8 : t < 1 / 8
    · set R : ℂ × ℝ → ℝ := fun q => (1 + q.2) / 8
      have hR : ContDiff ℝ ∞ R := by fun_prop
      have he : G =ᶠ[𝓝 (y, t)] fun q => id (R q • B q.1) := by
        filter_upwards [(continuous_snd.tendsto (y, t)).eventually
          (Ioo_mem_nhds (show (-1 / 2 : ℝ) < t by linarith [ht.1]) h8)] with q hq
        have hr : shellRadius q.2 (B q.1) = R q := by
          rw [shellRadius, smoothStep_of_le (by norm_num) hq.2.le]
          simp [R]
        have hg := (dirGauge_mem (hu q.1)).2
        have hR0 : 0 ≤ R q := by simp only [R]; linarith [hq.1]
        have hR1 : R q ≤ 4 / 5 := by simp only [R]; linarith [hq.2]
        simp only [G, hr, id_eq]
        refine pressMap_of_inner ?_ ?_
        · rw [axisDist_smul hR0]
          exact (mul_le_of_le_one_right hR0 ((le_max_left _ _).trans hg)).trans hR1
        · rw [faceDist_smul hR0]
          exact (mul_le_of_le_one_right hR0 ((le_max_right _ _).trans hg)).trans hR1
      refine ⟨(ContDiffAt.fun_smul hR.contDiffAt
        (hB.contDiffAt.comp (y, t) contDiffAt_fst)).congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq]
      refine det3_fderiv_radial_pos (p := (y, t)) (a := 1) (b := 1)
        (hB.differentiable (by simp) y) (hR.differentiable (by simp) _) (hB' y) ?_ ?_
        (hasFDerivAt_id _) (fun v => by simp) one_pos one_pos
      · simp only [R]
        linarith [ht.1]
      · rw [fderiv_slice_time (hR.differentiable (by simp) _),
          show (fun s => R (y, s)) = fun s => (1 + s) / 8 from rfl,
          (((hasDerivAt_id' t).const_add 1).div_const 8).deriv]
        norm_num
    · exact contDiffAt_det3_pressed_shell ht hB.contDiffAt (hu y) (hB' y) (hax (by linarith))
  have hc : ContDiffAt ℝ ∞ (fun q => G (u q, q.2)) (0, t) :=
    ContDiffAt.comp (g := G) (0, t) hG.1 (hd.prodMk contDiffAt_snd)
  refine ⟨hc.congr_of_eventuallyEq hF, ?_⟩
  rw [hF.fderiv_eq]
  exact det3_fderiv_shear_pos (hd.differentiableAt (by simp))
    (hG.1.differentiableAt (by simp)) hJ hG.2

variable {Θ : ℝ → ℂ → ℂ}

theorem shellTime_of_ge {t : ℝ} (ht : 1 / 16 ≤ t) : smoothStep (1 / 32) (1 / 16) t = 1 :=
  smoothStep_of_ge (by norm_num) ht

theorem eventually_norm_fst_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∀ᶠ q : ℂ × ℝ in 𝓝 (0, t), ‖q.1‖ ≤ r :=
  (continuous_fst.norm.tendsto ((0 : ℂ), t)).eventually (Iic_mem_nhds (by simpa using hr))

/-- A translated half of the disc, moved along the real axis in time. -/
theorem halfShift_spec (c : ℂ) (δ t : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => c + q.1 / 2 +
        ((smoothStep (1 / 32) (1 / 16) q.2 * δ : ℝ) : ℂ)) (0, t) ∧
      0 < complexCross
        (fderiv ℝ (fun q : ℂ × ℝ => c + q.1 / 2 +
          ((smoothStep (1 / 32) (1 / 16) q.2 * δ : ℝ) : ℂ)) (0, t) (1, 0))
        (fderiv ℝ (fun q : ℂ × ℝ => c + q.1 / 2 +
          ((smoothStep (1 / 32) (1 / 16) q.2 * δ : ℝ) : ℂ)) (0, t) (Complex.I, 0)) := by
  have h : ContDiff ℝ ∞ (fun q : ℂ × ℝ => c + q.1 / 2 +
      ((smoothStep (1 / 32) (1 / 16) q.2 * δ : ℝ) : ℂ)) :=
    (contDiff_const.add (contDiff_fst.div_const 2)).add
      (Complex.ofRealCLM.contDiff.comp
        (((contDiff_smoothStep _ _).comp contDiff_snd).mul contDiff_const))
  refine ⟨h.contDiffAt, ?_⟩
  have hw : HasFDerivAt (fun w : ℂ => c + w / 2 +
      ((smoothStep (1 / 32) (1 / 16) t * δ : ℝ) : ℂ)) _ 0 :=
    (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul_const (2 : ℂ)⁻¹).const_add c).add_const _
  rw [fderiv_slice (h.differentiable (by simp) _), fderiv_slice (h.differentiable (by simp) _),
    hw.fderiv]
  simp [complexCross]

/-- **Along the three tracks the shell is regular and positive.** -/
theorem contDiffAt_det3_hopfShell (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {k : ℕ} (hk : k < 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞
        (fun q : ℂ × ℝ => hopfShell Θ ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) q.2) (0, t) ∧
      0 < det3
        (fderiv ℝ (fun q : ℂ × ℝ => hopfShell Θ ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) q.2)
          (0, t) (1, 0))
        (fderiv ℝ (fun q : ℂ × ℝ => hopfShell Θ ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) q.2)
          (0, t) (Complex.I, 0))
        (fderiv ℝ (fun q : ℂ × ℝ => hopfShell Θ ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) q.2)
          (0, t) (0, 1)) := by
  have hnear := eventually_norm_fst_le (r := 1 / 2) (by norm_num) t
  interval_cases k
  · have hΘu : ContDiff ℝ ∞ (Function.uncurry Θ) := hΘ.1
    set u : ℂ × ℝ → ℂ := fun q => Θ (smoothStep (1 / 32) (1 / 16) q.2) (holeCoord q.1)
    have hu : ContDiffAt ℝ ∞ u (0, t) := hΘu.contDiffAt.comp (0, t)
      ((((contDiff_smoothStep _ _).comp contDiff_snd).contDiffAt).prodMk
        ((contDiffAt_holeCoord (by simp)).comp (0, t) contDiffAt_fst))
    refine contDiffAt_det3_shell_comp ht contDiff_bandDir bandDir_mem det3_bandDir_pos hu ?_
      (fun h => Or.inr ?_) ?_
    · have hs : HasFDerivAt (fun w => u (w, t)) _ 0 :=
        ((hΘ.contDiff (smoothStep (1 / 32) (1 / 16) t)).differentiable (by simp)
          (holeCoord 0)).hasFDerivAt.comp 0
          ((contDiffAt_holeCoord (by simp)).differentiableAt (by simp)).hasFDerivAt
      rw [fderiv_slice (hu.differentiableAt (by simp)),
        fderiv_slice (hu.differentiableAt (by simp)), hs.fderiv]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, complexCross_map]
      exact mul_pos (hΘ.det_fderiv_pos _ _) complexCross_fderiv_holeCoord_pos
    · simp only [u]
      rw [shellTime_of_ge h, hc]
      simp [bandDir]
    · filter_upwards [hnear] with q hq
      simp only [hopfShell, u]
      norm_num [hopfDir_first _ (hq.trans (by norm_num))]
  · refine contDiffAt_det3_shell_comp ht contDiff_holeDir sqRadius_holeDir det3_holeDir_pos
      (halfShift_spec 2 (bandZero - 2) t).1 (halfShift_spec 2 (bandZero - 2) t).2
      (fun h => Or.inl ?_) ?_
    · rw [shellTime_of_ge h, show (2 : ℂ) + ((0 : ℂ), t).1 / 2 +
        ((1 * (bandZero - 2) : ℝ) : ℂ) = bandZero by push_cast; ring, holeDir_bandZero]
      simp
    · filter_upwards [hnear] with q hq
      simp only [hopfShell]
      norm_num [hopfDir_two hΘ (smoothStep_shell_mem _) hq]
  · refine contDiffAt_det3_shell_comp ht contDiff_holeDir sqRadius_holeDir det3_holeDir_pos
      (halfShift_spec 4 (bandPole - 4) t).1 (halfShift_spec 4 (bandPole - 4) t).2
      (fun h => Or.inl ?_) ?_
    · rw [shellTime_of_ge h, show (4 : ℂ) + ((0 : ℂ), t).1 / 2 +
        ((1 * (bandPole - 4) : ℝ) : ℂ) = bandPole by push_cast; ring, holeDir_bandPole]
      simp
    · filter_upwards [hnear] with q hq
      simp only [hopfShell]
      norm_num [hopfDir_four hΘ (smoothStep_shell_mem _) hq]

end Regularity

section Seams

variable {Θ : ℝ → ℂ → ℂ}

theorem nine_tenths_le_profiles {t : ℝ} (ht : 0 ≤ t) :
    9 / 10 ≤ faceProfile t ∧ 9 / 10 ≤ sideProfile t := by
  refine ⟨?_, le_trans (by linarith) (Real.add_one_le_exp _)⟩
  have hv : Real.sinh (bandWidth / 2) = √3 := by
    rw [← sinh_half_bandWidth]
    congr 1
    ring
  set v := bandWidth / 2
  set e := v / 64
  have he0 : 0 < e := by have := bandWidth_pos; positivity
  have he1 : e ≤ 3 / 64 := by
    simp only [e, v]
    linarith [bandWidth_le]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' : 17 / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hc : Real.cosh v = 2 := by
    have h := Real.cosh_sq v
    rw [hv, h3] at h
    nlinarith [Real.cosh_pos v]
  have hs : Real.sinh e ≤ 1 / 20 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp e ≤ 1 / (1 - e) := by
      rw [le_div_iff₀ (by linarith)]
      calc Real.exp e * (1 - e) ≤ Real.exp e * Real.exp (-e) :=
            mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg e) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 := Real.add_one_le_exp (-e)
    have h4 : 1 / (1 - e) ≤ 1 + 21 / 20 * e := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  rw [faceProfile, le_div_iff₀ (by positivity)]
  calc 9 / 10 * √3 ≤ √3 * 1 - 2 * Real.sinh e := by linarith
    _ ≤ √3 * Real.cosh e - 2 * Real.sinh e := by gcongr; exact Real.one_le_cosh e
    _ = Real.sinh (v - e) := by rw [Real.sinh_sub, hv, hc]
    _ ≤ Real.sinh (bandWidth / 2 * (1 - (1 - t) / 64)) :=
      Real.sinh_le_sinh.2 (by simp only [e, v]; nlinarith [bandWidth_pos])

/-- Near the middle of a face the pressed rays are normal to it. -/
theorem pressMap_shellRadius_face {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs)
    (h : axisDist d ≤ faceDist d / 4) {t : ℝ} (ht : 3 / 16 ≤ t) :
    pressMap (shellRadius t d • d) =
      (√3 / |d.2.2| * d.1, √3 / |d.2.2| * d.2.1, √3 * faceProfile t * (d.2.2 / |d.2.2|)) := by
  have hf : 0 < faceDist d := by
    refine (faceDist_nonneg d).lt_of_ne fun h0 => ?_
    have hax : axisDist d = 0 := le_antisymm (by linarith) (axisDist_nonneg d)
    have h1 := sq_axisDist d
    have h2 := sq_faceDist d
    have he : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := hd
    rw [hax] at h1
    rw [← h0] at h2
    linarith
  have hr : shellRadius t d = faceProfile t / faceDist d := by
    rw [shellRadius_of_face (by linarith [axisDist_nonneg d]) hf,
      smoothStep_of_ge (by norm_num) ht]
    ring
  have hp := (nine_tenths_le_profiles (t := t) (by linarith)).1
  have hr0 : 0 ≤ faceProfile t / faceDist d := by positivity
  have hface : faceDist ((faceProfile t / faceDist d) • d) = faceProfile t := by
    rw [faceDist_smul hr0, div_mul_cancel₀ _ hf.ne']
  rw [hr, pressMap_of_face ?_ (by rw [hface]; linarith), hface,
    smoothStep_of_ge (by norm_num) hp]
  · have h3 : √3 / |d.2.2| = (faceDist d)⁻¹ := by rw [faceDist, inv_div]
    have hd3 : d.2.2 ≠ 0 := fun h0 => hf.ne' (by simp [faceDist, h0])
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h3, Prod.mk.injEq, one_mul,
      add_sub_cancel]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · rw [faceDist]
      field_simp
  · rw [axisDist_smul hr0, hface]
    calc faceProfile t / faceDist d * axisDist d
        ≤ faceProfile t / faceDist d * (faceDist d / 4) := mul_le_mul_of_nonneg_left h hr0
      _ = faceProfile t / 4 := by field_simp

/-- The directions near the middle of the lower face. -/
theorem holeDir_near_bandZero {η : ℂ} (hη : ‖η‖ ≤ 3 / 100) :
    axisDist (holeDir (bandZero + η)) ≤ faceDist (holeDir (bandZero + η)) / 4 ∧
      (holeDir (bandZero + η)).2.2 < 0 ∧
      √3 / |(holeDir (bandZero + η)).2.2| * (holeDir (bandZero + η)).1 =
        (facePlace (bandMap (bandZero + η))).re ∧
      √3 / |(holeDir (bandZero + η)).2.2| * (holeDir (bandZero + η)).2.1 =
        (facePlace (bandMap (bandZero + η))).im := by
  have hgap : (bandZero : ℂ) + η - bandPole = η - ((2 * limitOffset : ℝ) : ℂ) := by
    simp only [bandZero, bandPole]
    push_cast
    ring
  have hfar : 3 / 2 ≤ ‖(bandZero : ℂ) + η - bandPole‖ := by
    have h := norm_sub_norm_le ((2 * limitOffset : ℝ) : ℂ) η
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [limitOffset_mem.1]),
      norm_sub_rev, ← hgap] at h
    linarith [limitOffset_mem.1]
  have hne : (bandZero : ℂ) + η ≠ (bandPole : ℂ) := fun e => by
    rw [e, sub_self, norm_zero] at hfar
    norm_num at hfar
  have hW : Complex.normSq (bandMap (bandZero + η)) ≤ 1 / 400 := by
    rw [Complex.normSq_eq_norm_sq, bandMap_eq, add_sub_cancel_left, norm_div]
    calc (‖η‖ / ‖(bandZero : ℂ) + η - bandPole‖) ^ 2 ≤ ((3 / 100) / (3 / 2)) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  rw [holeDir_eq hne]
  set W := bandMap ((bandZero : ℂ) + η)
  set n := Complex.normSq W with hn
  have h0 : 0 ≤ n := Complex.normSq_nonneg _
  have hpos : 0 < (1 + n)⁻¹ := inv_pos.2 (by linarith)
  have hneg : (1 + n)⁻¹ * (n - 1) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
  have habs : |(1 + n)⁻¹ * (n - 1)| = (1 + n)⁻¹ * (1 - n) := by rw [abs_of_neg hneg]; ring
  refine ⟨?_, hneg, ?_, ?_⟩
  · refine (sq_le_sq₀ (axisDist_nonneg _) (div_nonneg (faceDist_nonneg _) (by norm_num))).1 ?_
    rw [sq_axisDist, div_pow, sq_faceDist]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hn' : W.re ^ 2 + W.im ^ 2 = n := by rw [hn, Complex.normSq_apply]; ring
    have e : ((1 + n)⁻¹ * (2 * W.re)) ^ 2 + ((1 + n)⁻¹ * -(2 * W.im)) ^ 2 =
        (1 + n)⁻¹ ^ 2 * (4 * n) := by
      rw [← hn']
      ring
    rw [e, show ((1 + n)⁻¹ * (n - 1)) ^ 2 / 3 / 4 ^ 2 = (1 + n)⁻¹ ^ 2 * ((n - 1) ^ 2 / 48) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, habs, facePlace, Complex.re_ofReal_mul,
      Complex.conj_re, ← hn]
    field_simp
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, habs, facePlace, Complex.im_ofReal_mul,
      Complex.conj_im, ← hn]
    field_simp

theorem hopfShell_of_ge {x : OnePoint ℂ} {t : ℝ} (ht : 1 / 16 ≤ t) :
    hopfShell Θ x t = pressMap (shellRadius t (hopfDir Θ 1 x) • hopfDir Θ 1 x) := by
  rw [hopfShell_eq, shellTime_of_ge ht]

/-- Near the track of the second hole, from `3/16` on, the shell runs straight to the face. -/
theorem hopfShell_two (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {w : ℂ} (hw : ‖w‖ ≤ 3 / 50)
    {t : ℝ} (ht : 3 / 16 ≤ t) :
    hopfShell Θ ((2 + seamReflection w / 2 : ℂ) : OnePoint ℂ) t =
      ((faceValue w).re, (faceValue w).im, -(√3 * faceProfile t)) := by
  have hs : ‖seamReflection w‖ = ‖w‖ := by rw [seamReflection, norm_neg, Complex.norm_conj]
  obtain ⟨h1, h2, h3, h4⟩ := holeDir_near_bandZero (η := seamReflection w / 2)
    (by rw [norm_div, hs, Complex.norm_ofNat]; linarith)
  rw [hopfShell_of_ge (by linarith), hopfDir_two hΘ (right_mem_Icc.2 zero_le_one)
    (by rw [hs]; linarith),
    show (2 : ℂ) + seamReflection w / 2 + ((1 * (bandZero - 2) : ℝ) : ℂ) =
      (bandZero : ℂ) + seamReflection w / 2 by push_cast; ring,
    pressMap_shellRadius_face (sqRadius_holeDir _) h1 ht, h3, h4, abs_of_neg h2, div_neg,
    div_self h2.ne, mul_neg, mul_one]
  rfl

/-- **Near the track of the second hole the shell is the column beyond the seam.** -/
theorem solidPoint_hopfShell_two (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {w : ℂ}
    (hw : ‖w‖ ≤ 3 / 50) {t : ℝ} (ht : 3 / 16 ≤ t) :
    solidPoint (hopfShell Θ ((2 + seamReflection w / 2 : ℂ) : OnePoint ℂ) t) =
      columnPoint (w, 2 - t) := by
  rw [hopfShell_two hΘ hw ht, columnPoint, solidPoint_eq_iff]
  refine ⟨rfl, rfl, 1, ?_⟩
  rw [faceProfile, mul_div_cancel₀ _ (by positivity : √3 ≠ 0), bandHeight_neg]
  simp only [bandHeight, Real.arsinh_sinh]
  have := bandWidth_pos.ne'
  push_cast
  field_simp
  ring

/-- **Near the track of the third hole the shell is the column.** -/
theorem solidPoint_hopfShell_four (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {w : ℂ}
    (hw : ‖w‖ ≤ 3 / 50) {t : ℝ} (ht : 3 / 16 ≤ t) :
    solidPoint (hopfShell Θ ((4 + w / 2 : ℂ) : OnePoint ℂ) t) = columnPoint (w, t) := by
  have hz : ‖(2 : ℂ) + seamReflection w / 2 - 2‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left, seamReflection, norm_div, norm_neg, Complex.norm_conj,
      Complex.norm_ofNat]
    linarith
  rw [show (4 : ℂ) + w / 2 = 6 - conj (2 + seamReflection w / 2) by
      simp only [seamReflection, map_add, map_div₀, map_neg, map_ofNat, Complex.conj_conj]
      ring,
    hopfShell_reflect hΘ t hz, hopfShell_two hΘ hw ht, neg_neg, faceProfile,
    mul_div_cancel₀ _ (by positivity : √3 ≠ 0)]
  rfl

/-- **Near the track of the first hole the shell is the side in the coordinates of the band.** -/
theorem hopfShell_first {w : ℂ} (hw : ‖w‖ ≤ 1)
    {t : ℝ} (ht : 3 / 16 ≤ t)
    (hy : |Real.sinh (bandWidth * (Θ 1 (holeCoord w)).re)| ≤ 1 / 4) :
    hopfShell Θ ((w / 2 : ℂ) : OnePoint ℂ) t = sidePoint (sideProfile t) (Θ 1 (holeCoord w)) := by
  rw [hopfShell_of_ge (by linarith), hopfDir_first 1 hw]
  set y := Θ 1 (holeCoord w)
  have hc := Real.cosh_pos (bandWidth * y.re)
  have hax : axisDist (bandDir y) = (Real.cosh (bandWidth * y.re))⁻¹ := by
    rw [axisDist, ← Real.sqrt_sq (inv_nonneg.2 hc.le)]
    congr 1
    simp only [bandDir, Prod.smul_mk, smul_eq_mul]
    linear_combination (Real.cosh (bandWidth * y.re))⁻¹ ^ 2 *
      Real.cos_sq_add_sin_sq (2 * Real.pi * y.im)
  have h22 : |(bandDir y).2.2| =
      (Real.cosh (bandWidth * y.re))⁻¹ * |Real.sinh (bandWidth * y.re)| := by
    simp only [bandDir, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]
  have hle : |(bandDir y).2.2| ≤ axisDist (bandDir y) / 4 := by
    rw [h22, hax]
    nlinarith [inv_pos.2 hc]
  have hpos : 0 < axisDist (bandDir y) := hax ▸ inv_pos.2 hc
  have hp := (nine_tenths_le_profiles (t := t) (by linarith)).2
  have hr : shellRadius t (bandDir y) = sideProfile t * Real.cosh (bandWidth * y.re) := by
    rw [shellRadius_of_side (by linarith [faceDist_le_abs (bandDir y)]) hpos,
      smoothStep_of_ge (by norm_num) ht, hax, div_inv_eq_mul]
    ring
  have hr0 : 0 ≤ sideProfile t * Real.cosh (bandWidth * y.re) := by positivity
  have hrax : axisDist ((sideProfile t * Real.cosh (bandWidth * y.re)) • bandDir y) =
      sideProfile t := by
    rw [axisDist_smul hr0, hax, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [hr, pressMap_of_side ?_ (by rw [hrax]; linarith), hrax, smoothStep_of_ge (by norm_num) hp]
  · simp only [sidePoint, bandDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp
      ring
  · rw [hrax, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
    calc sideProfile t * Real.cosh (bandWidth * y.re) * |(bandDir y).2.2|
        ≤ sideProfile t * Real.cosh (bandWidth * y.re) * (axisDist (bandDir y) / 4) :=
          mul_le_mul_of_nonneg_left hle hr0
      _ = _ := by rw [hax]; field_simp

/-- About the track of the first hole, from `3/16` on, the shell is a product. -/
theorem eventually_hopfShell_first (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {t : ℝ} (ht : 3 / 16 < t) :
    ∀ᶠ q : ℂ × ℝ in 𝓝 (0, t), hopfShell Θ ((q.1 / 2 : ℂ) : OnePoint ℂ) q.2 =
      sidePoint (sideProfile q.2) (Θ 1 (holeCoord q.1)) := by
  have hg : ContinuousAt
      (fun q : ℂ × ℝ => |Real.sinh (bandWidth * (Θ 1 (holeCoord q.1)).re)|) (0, t) := by
    have h1 : ContinuousAt (fun q : ℂ × ℝ => holeCoord q.1) (0, t) :=
      ContinuousAt.comp (g := holeCoord)
        (contDiffAt_holeCoord (w := (0 : ℂ)) (by simp)).continuousAt
        continuous_fst.continuousAt
    exact ((Real.continuous_sinh.comp (continuous_const.mul
      (Complex.continuous_re.comp (hΘ.contDiff 1).continuous))).abs.continuousAt).comp' h1
  filter_upwards [eventually_norm_fst_le (r := 1) one_pos t,
    (continuous_snd.tendsto ((0 : ℂ), t)).eventually (Ioi_mem_nhds ht),
    hg.eventually_lt continuousAt_const (show _ < (1 / 4 : ℝ) by simp [hc])] with q h1 h2 h3
  exact hopfShell_first h1 h2.le h3.le

end Seams

end BordismPresentation.ModularFunctor

end
