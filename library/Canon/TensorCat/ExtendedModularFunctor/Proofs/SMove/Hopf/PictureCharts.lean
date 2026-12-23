/-
The charts of the picture of the S-move are regular at the points of the picture.
-/
import Canon.Lemmas.RibbonGraph.SmallMeridians
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Charts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfPicture
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ShellTracks

/-!
# The charts of the picture

The slab of a ball, continued by the shell, is a local diffeomorphism into the sphere along the
three tracks up to the top of the shell: the shell is smooth near each track, as its rays point to
the middle of a face or of the side wherever they are pressed, and its frame there is positive.
The columns of the arcs are local diffeomorphisms on the column over the unit square.

## Main results

* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_hopfChart_trackPlace`,
  `isLocalDiffeomorphAt_hopfCochart_trackPlace`.
* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_hopfColumn`,
  `isLocalDiffeomorphAt_hopfCocolumn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric RibbonGraphB
open DGGPR.Spanning (column)
open CGP.UnitBall (flipHeight contDiff_flipHeight flipHeight_flipHeight)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The cones of directions about the middles of the faces and about the equator of the side. -/
def axisCones : Set (ℝ × ℝ × ℝ) :=
  {d | 4 * axisDist d < faceDist d ∨ 4 * |d.2.2| < axisDist d}

theorem isOpen_axisCones : IsOpen axisCones :=
  (isOpen_lt (continuous_const.mul continuous_axisDist) continuous_faceDist).union
    (isOpen_lt (continuous_const.mul continuous_snd.snd.abs) continuous_axisDist)

theorem smul_mem_axisCones {r : ℝ} (hr : 0 < r) {d : ℝ × ℝ × ℝ} (hd : d ∈ axisCones) :
    r • d ∈ axisCones := by
  simp only [axisCones, mem_ofPred_eq, axisDist_smul hr.le, faceDist_smul hr.le,
    Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr] at hd ⊢
  rcases hd with h | h
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)

theorem contDiffAt_pressMap_cones {p : ℝ × ℝ × ℝ} (hp : p ∈ axisCones) :
    ContDiffAt ℝ ∞ pressMap p := by
  rcases hp with h | h
  · have h0 : 0 < faceDist p := by linarith [axisDist_nonneg p]
    have hne : p.2.2 ≠ 0 := fun e => h0.ne' (by simp [faceDist, e])
    have hg := (contDiffAt_pressFactor_one h0).1.comp p (contDiffAt_faceDist hne)
    refine ((hg.mul contDiffAt_fst).prodMk ((hg.mul contDiff_snd.fst.contDiffAt).prodMk
      contDiff_snd.snd.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_axisDist)
      continuous_faceDist).mem_nhds h] with q (hq : 4 * axisDist q < faceDist q)
    exact pressMap_of_face (by linarith) (by linarith [axisDist_nonneg q])
  · have h0 : 0 < axisDist p := by linarith [abs_nonneg p.2.2]
    have hg := (contDiffAt_pressFactor_one h0).1.comp p (contDiffAt_axisDist h0)
    refine (contDiffAt_fst.prodMk (contDiff_snd.fst.contDiffAt.prodMk
      (hg.mul contDiff_snd.snd.contDiffAt))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_snd.snd.abs)
      continuous_axisDist).mem_nhds h] with q (hq : 4 * |q.2.2| < axisDist q)
    exact pressMap_of_side (by linarith) (by linarith [abs_nonneg q.2.2])

theorem contDiffAt_shellRadius {p : ℝ × ℝ × ℝ × ℝ} (hp : p.2 ∈ axisCones) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2) p := by
  have hline : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => (1 + q.1) / 8) p := by fun_prop
  have hc := ((contDiff_smoothStep (1 / 8) (3 / 16)).comp
    (contDiff_fst (E := ℝ) (F := ℝ × ℝ × ℝ))).contDiffAt (x := p)
  rcases hp with h | h
  · have h0 : 0 < faceDist p.2 := by linarith [axisDist_nonneg p.2]
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => faceDist q.2) p :=
      (contDiffAt_faceDist fun e => h0.ne' (by simp [faceDist, e])).comp p contDiffAt_snd
    have hp' : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => faceProfile q.1) := by
      unfold faceProfile
      fun_prop
    refine (((contDiffAt_const (c := (1 : ℝ))).sub hc).mul hline |>.add
      (hc.mul (hp'.contDiffAt.div hd h0.ne'))).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt (continuous_const.mul continuous_axisDist)
      continuous_faceDist).preimage continuous_snd).mem_nhds h] with q
      (hq : 4 * axisDist q.2 < faceDist q.2)
    exact shellRadius_of_face (by linarith [axisDist_nonneg q.2])
      (by linarith [axisDist_nonneg q.2]) q.1
  · have h0 : 0 < axisDist p.2 := by linarith [abs_nonneg p.2.2.2]
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => axisDist q.2) p :=
      (contDiffAt_axisDist h0).comp p contDiffAt_snd
    have hp' : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => sideProfile q.1) := by
      unfold sideProfile
      fun_prop
    refine (((contDiffAt_const (c := (1 : ℝ))).sub hc).mul hline |>.add
      (hc.mul (hp'.contDiffAt.div hd h0.ne'))).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt (continuous_const.mul continuous_snd.snd.abs)
      continuous_axisDist).preimage continuous_snd).mem_nhds h] with q
      (hq : 4 * |q.2.2.2| < axisDist q.2)
    exact shellRadius_of_side (by linarith [faceDist_le_abs q.2, abs_nonneg q.2.2.2])
      (by linarith [abs_nonneg q.2.2.2]) q.1

/-- The pressed shell is smooth near the times before the pressing and near the axes. -/
theorem eventually_contDiffAt_pressedShell {d : ℂ × ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : ∀ᶠ q in 𝓝 ((0 : ℂ), t), ContDiffAt ℝ ∞ d q)
    (hu : ∀ q, d q ∈ unitDirs)
    (hax : 1 / 16 ≤ t → (d (0, t)).1 = 0 ∧ (d (0, t)).2.1 = 0 ∨ (d (0, t)).2.2 = 0) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), t),
      ContDiffAt ℝ ∞ (fun q => pressMap (shellRadius q.2 (d q) • d q)) q := by
  by_cases h8 : t < 1 / 16
  · have he : ∀ᶠ q in 𝓝 ((0 : ℂ), t), pressMap (shellRadius q.2 (d q) • d q) =
        ((1 + q.2) / 8) • d q := by
      filter_upwards [(continuous_snd.tendsto ((0 : ℂ), t)).eventually
        (Ioo_mem_nhds (show (-1 / 2 : ℝ) < t by linarith [ht.1]) h8)] with q hq
      have hg := (dirGauge_mem (hu q)).2
      have hR0 : 0 ≤ (1 + q.2) / 8 := by linarith [hq.1]
      rw [shellRadius, smoothStep_of_le (by norm_num) (by linarith [hq.2]), sub_zero, one_mul,
        zero_mul, add_zero]
      refine pressMap_of_inner ?_ ?_
      · rw [axisDist_smul hR0]
        exact (mul_le_of_le_one_right hR0 ((le_max_left _ _).trans hg)).trans (by linarith [hq.2])
      · rw [faceDist_smul hR0]
        exact (mul_le_of_le_one_right hR0 ((le_max_right _ _).trans hg)).trans (by linarith [hq.2])
    filter_upwards [hd, he.eventually_nhds] with q hq hq'
    exact (ContDiffAt.fun_smul (by fun_prop) hq).congr_of_eventuallyEq hq'
  · have hz : d (0, t) ∈ axisCones := by
      have he : (d (0, t)).1 ^ 2 + (d (0, t)).2.1 ^ 2 + (d (0, t)).2.2 ^ 2 = 1 := hu _
      rcases hax (not_lt.1 h8) with ⟨h1, h2⟩ | h3
      · refine Or.inl ?_
        rw [show axisDist (d (0, t)) = 0 by simp [axisDist, h1, h2], mul_zero]
        refine div_pos (abs_pos.2 fun h0 => ?_) (by positivity)
        norm_num [h1, h2, h0] at he
      · refine Or.inr ?_
        rw [h3, abs_zero, mul_zero]
        rw [h3] at he
        exact Real.sqrt_pos.2 (by linarith)
    have hr : 0 < shellRadius t (d (0, t)) :=
      lt_of_lt_of_le (by norm_num) (shellRadius_mem (hu _) ht).1
    have hrd : ContinuousAt (fun q : ℂ × ℝ => shellRadius q.2 (d q)) ((0 : ℂ), t) :=
      (ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2)
        (f := fun q : ℂ × ℝ => (q.2, d q)) ((0 : ℂ), t) (contDiffAt_shellRadius hz)
        (contDiffAt_snd.prodMk hd.self_of_nhds)).continuousAt
    filter_upwards [hd, hd.self_of_nhds.continuousAt.eventually_mem (isOpen_axisCones.mem_nhds hz),
      continuousAt_const.eventually_lt hrd hr] with q hq hq' hr'
    exact ContDiffAt.comp (g := pressMap) q (contDiffAt_pressMap_cones (smul_mem_axisCones hr' hq'))
      (ContDiffAt.fun_smul (ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2)
        (f := fun q : ℂ × ℝ => (q.2, d q)) q (contDiffAt_shellRadius hq')
        (contDiffAt_snd.prodMk hq)) hq)

variable {Θ : ℝ → ℂ → ℂ}

/-- **Near the three tracks the shell is smooth.** -/
theorem eventually_contDiffAt_hopfShell (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {k : ℕ} (hk : k < 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), t), ContDiffAt ℝ ∞
      (fun q : ℂ × ℝ => hopfShell Θ ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) q.2) q := by
  set s : ℝ → ℝ := smoothStep (1 / 32) (1 / 16)
  have hs : ContDiff ℝ ∞ fun q : ℂ × ℝ => s q.2 := (contDiff_smoothStep _ _).comp contDiff_snd
  suffices h : ∃ d : ℂ × ℝ → ℝ × ℝ × ℝ, (∀ᶠ q in 𝓝 ((0 : ℂ), t), ContDiffAt ℝ ∞ d q) ∧
      (∀ q, d q ∈ unitDirs) ∧
      (1 / 16 ≤ t → (d (0, t)).1 = 0 ∧ (d (0, t)).2.1 = 0 ∨ (d (0, t)).2.2 = 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), t), hopfDir Θ (s q.2) ((2 * k + q.1 / 2 : ℂ) : OnePoint ℂ) = d q by
    obtain ⟨d, hd, hu, hax, he⟩ := h
    filter_upwards [eventually_contDiffAt_pressedShell ht hd hu hax, he.eventually_nhds]
      with q hq hq'
    refine hq.congr_of_eventuallyEq (hq'.mono fun x hx => ?_)
    show pressMap _ = pressMap _
    rw [← hx]
  have hnear := eventually_norm_fst_le (r := 1 / 2) (by norm_num) t
  interval_cases k
  · refine ⟨fun q => bandDir (Θ (s q.2) (holeCoord q.1)), ?_, fun q => bandDir_mem _,
      fun h => Or.inr ?_, ?_⟩
    · filter_upwards [eventually_norm_fst_le (r := 1) one_pos t] with q hq
      exact contDiff_bandDir.contDiffAt.comp q (ContDiffAt.comp (g := Function.uncurry Θ) q
        hΘ.1.contDiffAt (hs.contDiffAt.prodMk ((contDiffAt_holeCoord hq).comp q contDiffAt_fst)))
    · simp only [s]
      rw [shellTime_of_ge h, hc]
      simp [bandDir]
    · filter_upwards [hnear] with q hq
      norm_num [hopfDir_first _ (hq.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))]
  · refine ⟨fun q => holeDir (2 + q.1 / 2 + ((s q.2 * (bandZero - 2) : ℝ) : ℂ)),
      Eventually.of_forall fun q => (contDiff_holeDir.comp (((contDiff_const.add
        (contDiff_fst.div_const 2)).add (Complex.ofRealCLM.contDiff.comp
          (hs.mul contDiff_const))))).contDiffAt,
      fun q => sqRadius_holeDir _, fun h => Or.inl ?_, ?_⟩
    · simp only [s]
      rw [shellTime_of_ge h, show (2 : ℂ) + (0 : ℂ) / 2 + ((1 * (bandZero - 2) : ℝ) : ℂ) =
        bandZero by push_cast; ring, holeDir_bandZero]
      simp
    · filter_upwards [hnear] with q hq
      norm_num [s, hopfDir_two hΘ (smoothStep_shell_mem _) hq]
  · refine ⟨fun q => holeDir (4 + q.1 / 2 + ((s q.2 * (bandPole - 4) : ℝ) : ℂ)),
      Eventually.of_forall fun q => (contDiff_holeDir.comp (((contDiff_const.add
        (contDiff_fst.div_const 2)).add (Complex.ofRealCLM.contDiff.comp
          (hs.mul contDiff_const))))).contDiffAt,
      fun q => sqRadius_holeDir _, fun h => Or.inl ?_, ?_⟩
    · simp only [s]
      rw [shellTime_of_ge h, show (4 : ℂ) + (0 : ℂ) / 2 + ((1 * (bandPole - 4) : ℝ) : ℂ) =
        bandPole by push_cast; ring, holeDir_bandPole]
      simp
    · filter_upwards [hnear] with q hq
      norm_num [s, hopfDir_four hΘ (smoothStep_shell_mem _) hq]

theorem holePlane_trackPlace (k : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) (t : ℝ) :
    holePlane ((trackPlace k (w, t)).1, (trackPlace k (w, t)).2.1) = 2 * (k : ℕ) + w / 2 := by
  rw [holePlane, Homeomorph.symm_apply_eq, faceCoord_trackPlace,
    (wordPlacement 3).planeHomeo_disc k.2 hw]

/-- **The slab of the first ball with the shell is regular along the tracks.** -/
theorem isLocalDiffeomorphAt_hopfChart_trackPlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) (k : Fin 3) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) (trackPlace k (0, t)) := by
  rcases lt_or_ge t (33 / 32) with hlo | hhi
  · exact isLocalDiffeomorphAt_hopfChart hΘ ⟨ht.1, hlo⟩
  set F : ℂ × ℝ → ℝ × ℝ × ℝ := fun q => hopfShell Θ ((2 * (k : ℕ) + q.1 / 2 : ℂ) : OnePoint ℂ) q.2
  have ht' : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  obtain ⟨hF, hdet⟩ := contDiffAt_det3_hopfShell hΘ hc k.2 ht'
  set g : ℂ × ℝ → ℝ × ℝ × ℝ := fun q => F (q.1, q.2 - 1)
  have hshift : ContDiff ℝ ∞ (fun q : ℂ × ℝ => (q.1, q.2 - 1)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hg : ∀ᶠ q in 𝓝 ((0 : ℂ), t), ContDiffAt ℝ ∞ g q :=
    ((hshift.continuous.tendsto ((0 : ℂ), t)).eventually
      (eventually_contDiffAt_hopfShell hΘ hc k.2 ht')).mono
        fun q hq => ContDiffAt.comp (g := F) q hq hshift.contDiffAt
  have hd : HasFDerivAt g (fderiv ℝ F (0, t - 1)) ((0 : ℂ), t) := by
    have h := HasFDerivAt.comp (g := F) (f := fun q : ℂ × ℝ => (q.1, q.2 - 1)) ((0 : ℂ), t)
      ((hF.differentiableAt (by simp)).hasFDerivAt) ((hasFDerivAt_fst (𝕜 := ℝ)
        (p := ((0 : ℂ), t))).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℂ), t))).sub_const
          (1 : ℝ)))
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [F])
  have hinj : Injective (fderiv ℝ g ((0 : ℂ), t)) := by
    rw [hd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    set L := fderiv ℝ F (0, t - 1)
    rw [show ((a, b) : ℂ × ℝ) = a.re • ((1, 0) : ℂ × ℝ) + a.im • (Complex.I, 0) + b • (0, 1) from
      Prod.ext (by apply Complex.ext <;> simp) (by simp), map_add, map_add, map_smul, map_smul,
      map_smul] at h
    have hD : det3 (L (0, 1)) (L (1, 0)) (L (Complex.I, 0)) ≠ 0 := by
      refine ne_of_gt (hdet.trans_eq ?_)
      simp only [det3]
      ring
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_det3_ne_zero hD h
    exact Prod.ext (Complex.ext h1 h2) h3
  have he : hopfChart Θ ∘ trackPlace k =ᶠ[𝓝 ((0 : ℂ), t)] fun q => solidPoint (g q) := by
    filter_upwards [eventually_norm_fst_le (r := 1) one_pos t,
      (continuous_snd.tendsto ((0 : ℂ), t)).eventually (lt_mem_nhds (show (1 : ℝ) < t by linarith))]
      with ⟨w, r⟩ hw (hr : 1 < r)
    refine congrArg solidPoint ?_
    rw [hopfSpace, if_neg (not_le.2 (show 1 < (trackPlace k (w, r)).2.2 from hr)),
      holePlane_trackPlace k hw]
    rfl
  have h := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (isLocalDiffeomorphAt_solidPoint_comp hg hinj) he.symm
  have hs : trackPlace k (0, t) = trackDiffeo k (0, t) := rfl
  rw [hs]
  have hx : (trackDiffeo k).symm (trackDiffeo k (0, t)) = (0, t) :=
    (trackDiffeo k).symm_apply_apply _
  have hfun : hopfChart Θ = (hopfChart Θ ∘ trackPlace k) ∘ (trackDiffeo k).symm :=
    funext fun p => congrArg (hopfChart Θ) ((trackDiffeo k).apply_symm_apply p).symm
  rw [hfun]
  exact IsLocalDiffeomorphAt.comp (hg := hx.symm ▸ h)
    (hf := (trackDiffeo k).symm.isLocalDiffeomorph _)

/-- The reflection of the height as a diffeomorphism of space. -/
def flipDiffeo : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun := flipHeight
  invFun := flipHeight
  left_inv := flipHeight_flipHeight
  right_inv := flipHeight_flipHeight
  contMDiff_toFun := contDiff_flipHeight.contMDiff
  contMDiff_invFun := contDiff_flipHeight.contMDiff

/-- A map into the sphere read at the reflected height and exchanged stays regular. -/
theorem isLocalDiffeomorphAt_swap_comp_flip
    {f : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {p : ℝ × ℝ × ℝ}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f (flipHeight p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      (fun x => Manifold.sphereEquiv swapTori (f (flipHeight x))) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨Manifold.sphereEquiv swapTori, (Manifold.contMDiff_sphereEquiv swapTori).of_le le_top,
      (Manifold.contMDiff_sphereEquiv swapTori.symm).of_le le_top⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (f ∘ flipDiffeo) p :=
    IsLocalDiffeomorphAt.comp (hg := hf) (hf := flipDiffeo.isLocalDiffeomorph p)
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph _) (hf := h1)

/-- **The slab of the second ball with the shell is regular along the tracks.** -/
theorem isLocalDiffeomorphAt_hopfCochart_trackPlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) (k : Fin 3) {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfCochart Θ) (trackPlace k (0, t)) :=
  isLocalDiffeomorphAt_swap_comp_flip (isLocalDiffeomorphAt_hopfChart_trackPlace hΘ hc k
    (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- **The column of the first handle is regular.** -/
theorem isLocalDiffeomorphAt_hopfColumn {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ hopfColumn p :=
  IsLocalDiffeomorphAt.comp (hg := isLocalDiffeomorphAt_columnPoint
      (mem_ball_zero_iff.1 (arcPlace_mem (by norm_num : (0 : ℝ) < 1 / 4) hp).1) _)
    (hf := arcDiffeo.isLocalDiffeomorph p)

/-- **The column of the second handle is regular.** -/
theorem isLocalDiffeomorphAt_hopfCocolumn {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ hopfCocolumn p :=
  isLocalDiffeomorphAt_swap_comp_flip (isLocalDiffeomorphAt_hopfColumn (flipHeight_mem_column hp))

end BordismPresentation.ModularFunctor

end
