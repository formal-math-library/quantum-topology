import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Straightening a Morse function at an end

An adapted Morse function can be changed in a thin strip at either end so that it becomes the
collar coordinate, without changing its critical points or the way it lies with respect to
finitely many given values. The collar coordinate is blended in by a cutoff `β` with `t |β' t|`
uniformly small, so that the derivative along the collar stays positive.

## Main definitions

* `Bordism.IsModification W N T f f'`: `f'` differs from the adapted function `f` only inside
  `N`, has the same critical points and values, and compares with each value in `T` as `f` does.

## Main results

* `Bordism.exists_isModification_eq_coord`: straightening at one end.
-/

open Set Filter Function Canon.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- For every `ε > 0` and `δ > 0` some cutoff is `1` near `0` and `0` from `δ` on, with
`t |β' t| ≤ ε`. -/
theorem exists_slow_cutoff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ β : ℝ → ℝ, (∀ t, 0 ≤ t → ContDiffAt ℝ ∞ β t) ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, δ ≤ t → β t = 0) ∧ (∀ᶠ t in 𝓝 0, β t = 1) ∧
      ∀ t, 0 ≤ t → deriv β t ≤ 0 ∧ t * |deriv β t| ≤ ε := by
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv S x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hS.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ))]
      · simp
      · filter_upwards [gt_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ))]
      · simp
      · filter_upwards [lt_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set k := ε / (C + 1)
  have hk : 0 < k := div_pos hε (by linarith)
  set a := δ * Real.exp (-(2 / k))
  have ha : 0 < a := mul_pos hδ (Real.exp_pos _)
  refine ⟨fun t ↦ S (k * (Real.log δ - Real.log (t + a))), fun t ht ↦ ?_,
    fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht ↦ ?_, ?_,
    fun t ht ↦ ?_⟩
  · exact hS.contDiffAt.comp t (contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_id.add contDiffAt_const).log (by positivity))))
  · refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk.le ?_)
    exact sub_nonpos.2 (Real.log_le_log hδ (by linarith))
  · have h2 : k * (Real.log δ - Real.log (0 + a)) = 2 := by
      rw [zero_add, Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp
      ring
    have hcont : ContinuousAt (fun t ↦ k * (Real.log δ - Real.log (t + a))) 0 :=
      continuousAt_const.mul (continuousAt_const.sub
        ((continuousAt_id.add continuousAt_const).log (by simp [hδ.ne'])))
    filter_upwards [hcont.tendsto.eventually (lt_mem_nhds (show (1 : ℝ) < _ by rw [h2]; norm_num))]
      with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  · have hd := ((hS.differentiable (by simp) _).hasDerivAt.comp t
      ((((hasDerivAt_id t).add_const a).log (by simp; positivity)).const_sub (Real.log δ)
        |>.const_mul k))
    rw [show deriv (fun t ↦ S (k * (Real.log δ - Real.log (t + a)))) t = _ from hd.deriv]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.monotone.deriv_nonneg)
      (mul_nonpos_of_nonneg_of_nonpos hk.le (neg_nonpos.2 (by simp only [id]; positivity))), ?_⟩
    have h1 : t / (t + a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    simp only [id, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hk,
      abs_of_pos (show 0 < t + a by positivity)]
    calc t * (|deriv S (k * (Real.log δ - Real.log (t + a)))| * (k * (1 / (t + a))))
        = |deriv S (k * (Real.log δ - Real.log (t + a)))| * k * (t / (t + a)) := by ring
      _ ≤ C * k * 1 := by gcongr; exact hC _
      _ ≤ ε := by
        rw [mul_one, show C * k = ε * (C / (C + 1)) by simp only [k]; ring]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))

variable {d : ℕ} {Z : ClosedOrientedManifold d}

/-- The derivative of a function on a collar along the collar. -/
def collarDeriv (h : Z.Collar → ℝ) (p : Z.Collar) : ℝ :=
  differential (collarModel d) 𝓘(ℝ, ℝ) h p (0, EuclideanSpace.single 0 1)

/-- The derivative along the collar of a smooth function is continuous. -/
theorem continuous_collarDeriv {h : Z.Collar → ℝ} (hh : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ h) :
    Continuous (collarDeriv h) := by
  have hz : Continuous (Bundle.zeroSection (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) : Z.carrier → Type _)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 d) : Z.carrier → Type _) (IB := 𝓡 d)
        (n := 0)).continuous
  have he : Continuous fun s : EuclideanHalfSpace 1 ↦
      (⟨s, EuclideanSpace.single 0 (1 : ℝ)⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
      (f := fun s ↦ ((s, EuclideanSpace.single 0 (1 : ℝ)) : ModelProd (EuclideanHalfSpace 1) _))
      (continuous_id.prodMk continuous_const)
  have hs := (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 d) (M := Z.carrier)
    (I' := 𝓡∂ 1) (M' := EuclideanHalfSpace 1)).continuous.comp
      ((hz.comp continuous_fst).prodMk (he.comp continuous_snd) : Continuous fun p : Z.Collar ↦ _)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
    ((hh.continuous_tangentMap (by simp)).comp hs))

/-- The collar coordinate has derivative one along the collar. -/
theorem hasMFDerivAt_collarCoord (p : Z.Collar) :
    HasMFDerivAt (collarModel d) 𝓘(ℝ, ℝ) (fun q : Z.Collar ↦ halfLineCoord q.2) p
      ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))) :=
  (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    ).comp p.2 (𝓡∂ 1).hasMFDerivAt).comp p (hasMFDerivAt_snd p)

/-- Differentiating a function of the collar coordinate and of another function along the
collar. -/
theorem collarDeriv_comp₂ {h : Z.Collar → ℝ} {p : Z.Collar}
    (hh : MDifferentiableAt (collarModel d) 𝓘(ℝ, ℝ) h p) {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hG : HasFDerivAt G L (halfLineCoord p.2, h p)) :
    collarDeriv (fun q ↦ G (halfLineCoord q.2, h q)) p = L (1, collarDeriv h p) := by
  have hP : HasMFDerivAt (collarModel d) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ (halfLineCoord q.2, h q)) p
      (((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))).prod
          (mfderiv (collarModel d) 𝓘(ℝ, ℝ) h p)) :=
    ⟨(hasMFDerivAt_collarCoord p).1.prodMk hh.hasMFDerivAt.1,
      (hasMFDerivAt_collarCoord p).2.prodMk hh.hasMFDerivAt.2⟩
  rw [collarDeriv, differential]
  refine (DFunLike.congr_fun (hG.hasMFDerivAt.comp p hP).mfderiv _).trans ?_
  show L (((EuclideanSpace.proj (0 : Fin 1)) (EuclideanSpace.single 0 (1 : ℝ))), collarDeriv h p) =
      _
  simp

/-- A non-negative function which vanishes on the zero section and is not critical there grows
along the collar. -/
theorem collarDeriv_pos {h : Z.Collar → ℝ} (hh : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ h)
    (h0 : ∀ x, h (x, 0) = 0) (hnn : ∀ p, 0 ≤ h p) {x : Z.carrier}
    (hreg : ¬ IsCriticalPoint (collarModel d) h (x, 0)) : 0 < collarDeriv h (x, 0) := by
  have hd : MDifferentiableAt (collarModel d) 𝓘(ℝ, ℝ) h (x, 0) := hh.mdifferentiableAt (by simp)
  have hnonneg : 0 ≤ collarDeriv h (x, 0) := by
    set c := extChartAt (collarModel d) ((x, 0) : Z.Collar)
    have hmin : IsLocalMinOn (h ∘ c.symm) (range (collarModel d)) (c (x, 0)) :=
      .of_forall fun v ↦ by
        show h (c.symm (c (x, 0))) ≤ h (c.symm v)
        rw [c.left_inv (mem_extChartAt_source _), h0]
        exact hnn _
    refine hmin.hasFDerivWithinAt_nonneg hd.hasMFDerivAt.2
      (mem_posTangentConeAt_of_segment_subset ?_)
    refine (collarModel d).convex_range.segment_subset ?_ ?_
    · exact extChartAt_target_subset_range _ (mem_extChartAt_target _)
    · rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, mem_prod]
      refine ⟨mem_univ _, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) ≤ (c (x, 0) + ((0, EuclideanSpace.single 0 1) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))).2 0
      simp [c]
      show (0 : ℝ) ≤ 0 + 1
      norm_num
  refine hnonneg.lt_of_ne fun he ↦ hreg ⟨hd, ?_⟩
  rw [mfderiv_prod_eq_add_comp hd]
  have h1 : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun z ↦ h (z, (0 : EuclideanHalfSpace 1))) x = 0 := by
    rw [show (fun z ↦ h (z, (0 : EuclideanHalfSpace 1))) = fun _ ↦ (0 : ℝ) from funext h0,
      mfderiv_const]
    rfl
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 1),
      mfderiv (collarModel d) 𝓘(ℝ, ℝ) h (x, 0) ((0 : EuclideanSpace ℝ (Fin d)), v) = (0 : ℝ) := by
    intro v
    have hv : ((0 : EuclideanSpace ℝ (Fin d)), v) =
        v 0 • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      refine Prod.ext (by simp) (PiLp.ext fun i ↦ ?_)
      simp [Subsingleton.elim i 0]
    show differential (collarModel d) 𝓘(ℝ, ℝ) h (x, 0) _ = 0
    rw [hv, map_smul]
    exact (congrArg (v 0 • ·) he.symm).trans (smul_zero _)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h3 : mfderiv (collarModel d) 𝓘(ℝ, ℝ) h (x, 0)
      (((0 : EuclideanSpace ℝ (Fin d)), v.2) : TangentSpace (collarModel d) ((x, 0) : Z.Collar)) =
        (0 : ℝ) := h2 v.2
  rw [mfderiv_prod_eq_add_apply (v := (((0 : EuclideanSpace ℝ (Fin d)), v.2) :
    TangentSpace (collarModel d) ((x, 0) : Z.Collar))) hd] at h3
  show mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun z ↦ h (z, (0 : EuclideanHalfSpace 1))) x v.1 +
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t ↦ h (x, t)) 0 v.2 = 0
  rw [h1] at h3 ⊢
  exact h3

/-- Around the zero section a collar contains a strip. -/
theorem exists_strip_subset {U : Set Z.Collar} (hU : IsOpen U)
    (h0 : ∀ x, ((x, 0) : Z.Collar) ∈ U) :
    ∃ δ > (0 : ℝ), ∀ p : Z.Collar, halfLineCoord p.2 ≤ δ → p ∈ U := by
  have hev : ∀ᶠ s in 𝓝 (0 : EuclideanHalfSpace 1), ∀ x ∈ (univ : Set Z.carrier), (x, s) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      (continuous_swap.tendsto (0, x)).eventually (hU.mem_nhds (h0 x))
  have ht : Tendsto halfLineMk (𝓝 0) (𝓝 (0 : EuclideanHalfSpace 1)) := by
    simpa [halfLineMk_of_nonpos le_rfl] using continuous_halfLineMk.tendsto (0 : ℝ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually hev)
  refine ⟨δ / 2, by linarith, fun p hp ↦ ?_⟩
  have := hball (y := halfLineCoord p.2) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]; linarith) p.1 (mem_univ _)
  simpa using this

/-- The blend of a function with the collar coordinate in a thin strip: it is the coordinate near
the zero section, and in the strip neither function has a critical point, both are below a given
bound and both are positive off the zero section. -/
theorem exists_collar_blend {h : Z.Collar → ℝ} (hh : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ h)
    (h0 : ∀ x, h (x, 0) = 0) (hnn : ∀ p, 0 ≤ h p) (hpos : ∀ p, 0 < halfLineCoord p.2 → 0 < h p)
    (hreg : ∀ x, ¬ IsCriticalPoint (collarModel d) h (x, 0)) {U : Set Z.Collar} (hU : IsOpen U)
    (hU0 : ∀ x, ((x, 0) : Z.Collar) ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ (u : Z.Collar → ℝ) (K : Set Z.Collar), ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ u ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ p ∉ K, u p = 0) ∧
      (∀ x, (fun p ↦ h p + u p) =ᶠ[𝓝 (x, 0)] fun p ↦ halfLineCoord p.2) ∧
      ∀ p ∈ K, h p < η ∧ h p + u p < η ∧ ¬ IsCriticalPoint (collarModel d) h p ∧
        ¬ IsCriticalPoint (collarModel d) (fun q ↦ h q + u q) p ∧
        (halfLineCoord p.2 = 0 → h p + u p = 0) ∧ (0 < halfLineCoord p.2 → 0 < h p + u p) := by
  have hD := continuous_collarDeriv hh
  set V : Set Z.Collar :=
    U ∩ {p | 0 < collarDeriv h p} ∩ {p | h p < η} ∩ {p | halfLineCoord p.2 < η}
  have hV : IsOpen V := ((hU.inter (isOpen_lt continuous_const hD)).inter
    (isOpen_lt hh.continuous continuous_const)).inter
      (isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const)
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_subset hV fun x ↦
    ⟨⟨⟨hU0 x, collarDeriv_pos hh h0 hnn (hreg x)⟩, show h (x, 0) < η by rw [h0]; exact hη⟩,
      show halfLineCoord (0 : EuclideanHalfSpace 1) < η by simpa using hη⟩
  set K : Set Z.Collar := univ ×ˢ {s | halfLineCoord s ≤ δ}
  have hKc : IsCompact K := by
    refine isCompact_univ.prod ?_
    have : {s | halfLineCoord s ≤ δ} = halfLineMk '' Icc 0 δ := by
      refine Subset.antisymm
        (fun s hs ↦ ⟨halfLineCoord s, ⟨halfLineCoord_nonneg s, hs⟩, by simp⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      show halfLineCoord (halfLineMk t) ≤ δ
      simpa [ht.1] using ht.2
    rw [this]
    exact isCompact_Icc.image continuous_halfLineMk
  obtain ⟨m, hm, hmD⟩ : ∃ m > (0 : ℝ), ∀ p ∈ K, m ≤ collarDeriv h p :=
    hKc.exists_forall_le' hD.continuousOn fun p hp ↦ (hstrip p hp.2).1.1.2
  obtain ⟨β, hβ, hβI, hβ0, hβ1, hβd⟩ :=
    exists_slow_cutoff (ε := min m 1 / 2) (half_pos (lt_min hm one_pos)) hδ
  set u : Z.Collar → ℝ := fun p ↦ β (halfLineCoord p.2) * (halfLineCoord p.2 - h p)
  have hβ' : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ fun p : Z.Collar ↦ β (halfLineCoord p.2) :=
    fun p ↦ (hβ _ (halfLineCoord_nonneg _)).contMDiffAt.comp p
      ((contMDiff_halfLineCoord.comp contMDiff_snd) p)
  have hu : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ u :=
    hβ'.smul (((contDiff_fst.sub contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ z.1 - z.2).contMDiff
      ).comp ((contMDiff_halfLineCoord.comp contMDiff_snd).prodMk_space hh))
  refine ⟨u, K, hu, hKc, fun p hp ↦ (hstrip p hp.2).1.1.1, fun p hp ↦ ?_, fun x ↦ ?_,
    fun p hp ↦ ?_⟩
  · have : β (halfLineCoord p.2) = 0 := hβ0 _ (not_le.1 fun hle ↦ hp ⟨mem_univ _, hle⟩).le
    simp [u, this]
  · have ht : Tendsto (fun p : Z.Collar ↦ halfLineCoord p.2) (𝓝 (x, 0)) (𝓝 0) := by
      simpa [comp_def] using (continuous_halfLineCoord.comp continuous_snd).tendsto
          ((x, 0) : Z.Collar)
    filter_upwards [ht.eventually hβ1] with p hpβ
    simp [u, hpβ]
  obtain ⟨⟨⟨-, hDp⟩, hhη⟩, htη⟩ := hstrip p hp.2
  have hβp := hβI (halfLineCoord p.2)
  have hconv : h p + u p =
      (1 - β (halfLineCoord p.2)) * h p + β (halfLineCoord p.2) * halfLineCoord p.2 := by
    simp only [u]; ring
  refine ⟨hhη, ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩
  · calc h p + u p ≤ max (h p) (halfLineCoord p.2) := by
          rw [hconv]; nlinarith [le_max_left (h p) (halfLineCoord p.2),
            le_max_right (h p) (halfLineCoord p.2), hβp.1, hβp.2]
      _ < η := max_lt hhη htη
  · have : collarDeriv h p = 0 := DFunLike.congr_fun hc.2 _
    exact hDp.ne' this
  · set t := halfLineCoord p.2
    have hG := (hasFDerivAt_snd (p := (t, h p)) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add
      (((hβ t (halfLineCoord_nonneg _)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
        (t, h p) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, h p))) |>.mul
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, h p))).sub hasFDerivAt_snd))
    have h2 := collarDeriv_comp₂ (hh.mdifferentiableAt (x := p) (by simp)) hG
    have h3 : collarDeriv (fun q ↦ h q + u q) p = 0 := DFunLike.congr_fun hc.2 _
    rw [show (fun q ↦ h q + u q) = fun q : Z.Collar ↦ h q +
      β (halfLineCoord q.2) * (halfLineCoord q.2 - h q) from rfl] at h3
    rw [show collarDeriv (fun q : Z.Collar ↦ h q +
      β (halfLineCoord q.2) * (halfLineCoord q.2 - h q)) p = _ from h2] at h3
    simp only [add_apply, ContinuousLinearMap.coe_snd', smul_apply, comp_apply,
      sub_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply, one_mul, Pi.sub_apply] at h3
    obtain ⟨hd, hd'⟩ := hβd t (halfLineCoord_nonneg _)
    -- the only term of uncertain sign is at most `t |β' t|`
    have hle : -(min m 1 / 2) ≤ deriv β t * (t - h p) := by
      rcases le_total (t - h p) 0 with hth | hth
      · exact le_trans (neg_nonpos.2 (half_pos (lt_min hm one_pos)).le)
          (mul_nonneg_of_nonpos_of_nonpos hd hth)
      · have h1 := mul_le_mul_of_nonneg_right (sub_le_self t (hnn p)) (abs_nonneg (deriv β t))
        have h2 : (t - h p) * |deriv β t| = -(deriv β t * (t - h p)) := by
          rw [abs_of_nonpos hd]; ring
        linarith
    have hmin : min m 1 ≤ (1 - β t) * collarDeriv h p + β t := by
      nlinarith [min_le_left m 1, min_le_right m 1, hmD p hp, hβp.1, hβp.2]
    nlinarith [lt_min hm one_pos]
  · rw [hconv]
    have : h p = 0 := by
      rw [show p = (p.1, 0) from Prod.ext rfl (halfLineCoord_eq_zero.1 ht)]; exact h0 _
    simp [this, show halfLineCoord p.2 = 0 from ht]
  · rw [hconv]
    have := hpos p ht
    rcases hβp.2.lt_or_eq with hlt | heq
    · nlinarith [hβp.1]
    · rw [heq]; linarith

/-- Being critical and being non-degenerate are local. -/
theorem IsNondegenerateCriticalPoint.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → ℝ} {x : M} (h : IsNondegenerateCriticalPoint I f x)
    (he : g =ᶠ[𝓝 x] f) : IsNondegenerateCriticalPoint I g x := by
  obtain ⟨h₁, h₂, ⟨h₃, h₃'⟩, h₄⟩ := h
  refine ⟨h₁, h₂.congr_of_eventuallyEq he, ⟨h₃.congr_of_eventuallyEq he, ?_⟩, fun u hu ↦ ?_⟩
  · rw [he.mfderiv_eq]
    exact h₃'
  · refine h₄ u fun v ↦ ?_
    rw [← hu v, chartHessian, chartHessian]
    have hev : g ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] f ∘ (extChartAt I x).symm :=
      he.comp_tendsto <| by
        have := (continuousAt_extChartAt_symm (I := I) x).tendsto
        rwa [extChartAt_to_inv] at this
    rw [hev.fderiv.fderiv_eq]

/-- Being critical is local. -/
theorem isCriticalPoint_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → ℝ} {x : M} (he : g =ᶠ[𝓝 x] f) :
    IsCriticalPoint I g x ↔ IsCriticalPoint I f x :=
  ⟨fun h ↦ ⟨h.1.congr_of_eventuallyEq he.symm, by rw [← he.mfderiv_eq]; exact h.2⟩,
    fun h ↦ ⟨h.1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact h.2⟩⟩

namespace Bordism

variable {X Y : ClosedOrientedManifold d} {W : Bordism X Y}

/-- `f'` is an adapted Morse function which differs from `f` only inside `N`, has the same
critical points with the same values, and compares with each number in `T` as `f` does. -/
structure IsModification (W : Bordism X Y) (N : Set W.carrier) (T : Set ℝ)
    (f f' : W.carrier → ℝ) : Prop where
  /-- The new function is adapted. -/
  adapted : IsAdaptedMorseFunction (collarModel d) f' W.inBoundary W.outBoundary
  /-- The critical points are the same. -/
  isCriticalPoint_iff (z : W.carrier) :
    IsCriticalPoint (collarModel d) f' z ↔ IsCriticalPoint (collarModel d) f z
  /-- The critical values are the same. -/
  apply_eq {z : W.carrier} : IsCriticalPoint (collarModel d) f z → f' z = f z
  /-- Near each point outside `N` nothing changes. -/
  eventuallyEq : ∀ z ∉ N, f' =ᶠ[𝓝 z] f
  /-- The new function lies on the same side of each number in `T`. -/
  compare : ∀ c ∈ T, ∀ z, (f' z < c ↔ f z < c) ∧ (f' z = c ↔ f z = c)

namespace IsModification

variable {N N' : Set W.carrier} {T : Set ℝ} {f f' f'' : W.carrier → ℝ}

/-- Modifications compose. -/
theorem trans (h : IsModification W N T f f') (h' : IsModification W N T f' f'') :
    IsModification W N T f f'' :=
  ⟨h'.adapted, fun z ↦ (h'.isCriticalPoint_iff z).trans (h.isCriticalPoint_iff z),
    fun hz ↦ (h'.apply_eq ((h.isCriticalPoint_iff _).2 hz)).trans (h.apply_eq hz),
    fun z hz ↦ (h'.eventuallyEq z hz).trans (h.eventuallyEq z hz),
    fun c hc z ↦ ⟨(h'.compare c hc z).1.trans (h.compare c hc z).1,
      (h'.compare c hc z).2.trans (h.compare c hc z).2⟩⟩

/-- A modification inside a set is one inside any larger set. -/
theorem mono (h : IsModification W N T f f') (hN : N ⊆ N') : IsModification W N' T f f' :=
  ⟨h.adapted, h.isCriticalPoint_iff, h.apply_eq, fun z hz ↦ h.eventuallyEq z fun hz' ↦ hz (hN hz'),
    h.compare⟩

/-- A smooth function which agrees with an adapted one off a compact subset of `N`, has the same
critical points, all non-degenerate and of the same values, and compares with `0`, with `1` and
with the numbers in `T` in the same way is a modification. -/
theorem of_compare (hf : IsAdaptedMorseFunction (collarModel d) f W.inBoundary W.outBoundary)
    (hf' : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f') {K : Set W.carrier} (hKN : K ⊆ N)
    (hfar : ∀ z ∉ K, f' =ᶠ[𝓝 z] f)
    (hcrit : ∀ z, IsCriticalPoint (collarModel d) f' z ↔ IsCriticalPoint (collarModel d) f z)
    (hnd : ∀ z, IsCriticalPoint (collarModel d) f z →
      IsNondegenerateCriticalPoint (collarModel d) f' z ∧ f' z = f z)
    (hcmp : ∀ t ∈ insert 0 (insert 1 T), ∀ z, (f' z < t ↔ f z < t) ∧ (f' z = t ↔ f z = t)) :
    IsModification W N T f f' := by
  refine ⟨⟨⟨hf', fun z hz ↦ (hnd z ((hcrit z).1 hz)).1⟩, fun z ↦ ?_, ?_, ?_, hf.boundary_eq,
      hf.finite_criticalPoints.subset fun z hz ↦ (hcrit z).1 hz, ?_, fun {z} hz ↦ ?_⟩,
    hcrit, fun hz ↦ (hnd _ hz).2, fun z hz ↦ hfar z fun h ↦ hz (hKN h),
    fun t ht z ↦ hcmp t (mem_insert_of_mem _ (mem_insert_of_mem _ ht)) z⟩
  · obtain ⟨l0, -⟩ := hcmp 0 (mem_insert _ _) z
    obtain ⟨l1, e1⟩ := hcmp 1 (mem_insert_of_mem _ (mem_insert _ _)) z
    refine ⟨not_lt.1 fun hlt ↦ ((hf.mem_Icc z).1.not_gt (l0.1 hlt)), not_lt.1 fun hlt ↦ ?_⟩
    rcases (hf.mem_Icc z).2.lt_or_eq with e | e
    · linarith [l1.2 e]
    · linarith [e1.2 e]
  · rw [← hf.preimage_zero]
    ext z
    exact (hcmp 0 (mem_insert _ _) z).2
  · rw [← hf.preimage_one]
    ext z
    exact (hcmp 1 (mem_insert_of_mem _ (mem_insert _ _)) z).2
  · intro p hp q hq e
    rw [(hnd p ((hcrit p).1 hp)).2, (hnd q ((hcrit q).1 hq)).2] at e
    exact hf.injOn_criticalPoints ((hcrit p).1 hp) ((hcrit q).1 hq) e
  · rw [(hnd z ((hcrit z).1 hz)).2]
    exact hf.criticalValue_mem_Ioo ((hcrit z).1 hz)

end IsModification

/-- Straightening at the end with collar `c`, where the function takes the value `a` and moves
away from it in the direction of `s`. -/
theorem exists_isModification_eq_coord {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel d) f W.inBoundary W.outBoundary)
    {c : Z.Collar → W.carrier} (hce : Topology.IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) {a s : ℝ}
    (has : a = 0 ∧ s = 1 ∨ a = 1 ∧ s = -1) (ha : ∀ p, f (c p) = a ↔ p.2 = 0)
    {N : Set W.carrier} (hN : IsOpen N) (hN0 : ∀ x, c (x, 0) ∈ N) {T : Set ℝ} (hT : T.Finite) :
    ∃ f', IsModification W N T f f' ∧
      ∀ x, (fun p ↦ f' (c p)) =ᶠ[𝓝 (x, 0)] fun p ↦ a + s * halfLineCoord p.2 := by
  have hs : s * s = 1 := by rcases has with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  set h : Z.Collar → ℝ := fun p ↦ s * (f (c p) - a)
  have hh : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ h :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const) :
      ContDiff ℝ ∞ fun y : ℝ ↦ s * (y - a)).contMDiff.comp
      (hf.isMorse.1.comp hcd.contMDiff))
  have hzero : ∀ p, h p = 0 ↔ p.2 = 0 := fun p ↦ by
    rw [← ha p]
    constructor
    · intro h0
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rw [h0] at hs; norm_num at hs
      · linarith
    · intro h0; simp [h, h0]
  have hnn : ∀ p, 0 ≤ h p := fun p ↦ by
    have := hf.mem_Icc (c p)
    rcases has with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h] <;> linarith [this.1, this.2]
  have hbd : ∀ x, c (x, 0) ∈ (collarModel d).boundary W.carrier := fun x ↦ by
    rw [hf.boundary_eq, ← hf.preimage_zero, ← hf.preimage_one]
    have := (ha (x, 0)).2 rfl
    rcases has with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl this, Or.inr this]
  have hreg : ∀ x, ¬ IsCriticalPoint (collarModel d) h (x, 0) := fun x hc ↦ by
    have hcrit : IsCriticalPoint (collarModel d) f (c (x, 0)) := by
      refine ⟨hf.isMorse.1.mdifferentiableAt (by simp), ?_⟩
      have hd := (hcd (x, 0)).mfderivToContinuousLinearEquiv (by simp)
      have h1 : mfderiv (collarModel d) 𝓘(ℝ, ℝ) h (x, 0) =
          (s • ContinuousLinearMap.id ℝ ℝ).comp
            (mfderiv (collarModel d) 𝓘(ℝ, ℝ) (f ∘ c) (x, 0)) := by
        exact ((((hasFDerivAt_id (f (c (x, 0)))).sub_const a).const_mul s).hasMFDerivAt.comp (x, 0)
          ((hf.isMorse.1.comp hcd.contMDiff).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [hc.2, mfderiv_comp _ (hf.isMorse.1.mdifferentiableAt (by simp))
        ((hcd (x, 0)).mdifferentiableAt (by simp))] at h1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      obtain ⟨w, rfl⟩ := ((hcd (x, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective v
      have h2 : (0 : ℝ) = s * differential (collarModel d) 𝓘(ℝ, ℝ) f (c (x, 0))
          (differential (collarModel d) (collarModel d) c (x, 0) w) := DFunLike.congr_fun h1 w
      rcases mul_eq_zero.1 h2.symm with h2 | h2
      · rw [h2] at hs; norm_num at hs
      · exact h2
    exact (collarModel d).disjoint_interior_boundary.le_bot
      ⟨(hf.isMorse.2 _ hcrit).1, hbd x⟩
  obtain ⟨η, hη, hη1, hηT⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧
      ∀ t ∈ insert 0 (insert 1 T), t ≠ a → η ≤ |t - a| := by
    have hfin : ((fun t ↦ |t - a|) '' {t ∈ insert 0 (insert 1 T) | t ≠ a}).Finite :=
      (((hT.insert 1).insert 0).subset (sep_subset _ _)).image _
    refine ⟨(insert 1 hfin.toFinset).min' (Finset.insert_nonempty _ _), ?_,
      Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun t ht hne ↦ Finset.min'_le _ _
        (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 ⟨t, ⟨ht, hne⟩, rfl⟩))⟩
    refine (Finset.lt_min'_iff _ _).2 fun b hb ↦ ?_
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact one_pos
    · obtain ⟨t, ⟨-, hne⟩, rfl⟩ := hfin.mem_toFinset.1 hb
      exact abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨u, K, hu, hK, hKN, hu0, huend, huK⟩ := exists_collar_blend hh
    (fun x ↦ (hzero (x, 0)).2 rfl) hnn
    (fun p hp ↦ (hnn p).lt_of_ne fun he ↦ hp.ne' (by rw [(hzero p).1 he.symm, halfLineCoord_zero]))
    hreg (hN.preimage hce.continuous) hN0 hη
  set f' : W.carrier → ℝ := fun z ↦ f z + s * Function.extend c u (fun _ ↦ (0 : ℝ)) z
  have hf's : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f' :=
    hf.isMorse.1.add ((contDiff_const.mul contDiff_id :
      ContDiff ℝ ∞ fun y : ℝ ↦ s * y).contMDiff.comp (contMDiff_extend_zero hce hcd hu hK hu0))
  have hcp : ∀ p, f' (c p) = a + s * (h p + u p) := fun p ↦ by
    simp only [f', hce.injective.extend_apply, h]
    linear_combination (-(f (c p) - a)) * hs
  have hfar : ∀ z ∉ c '' K, f' =ᶠ[𝓝 z] f := fun z hz ↦ by
    filter_upwards [(hK.image hce.continuous).isClosed.isOpen_compl.mem_nhds hz] with y hy
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      simp [f', hce.injective.extend_apply, hu0 p fun hp ↦ hy (mem_image_of_mem c hp)]
    · simp [f', Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hyc ⟨p, hp⟩]
  have hnc : ∀ p ∈ K, ¬ IsCriticalPoint (collarModel d) f (c p) ∧
      ¬ IsCriticalPoint (collarModel d) f' (c p) := fun p hp ↦ by
    obtain ⟨-, -, hn, hn', -, -⟩ := huK p hp
    have key : ∀ (g : W.carrier → ℝ) (k : Z.Collar → ℝ), k = (fun q ↦ s * (g (c q) - a)) →
        IsCriticalPoint (collarModel d) g (c p) → IsCriticalPoint (collarModel d) k p := by
      rintro g k rfl hg
      have hA : HasFDerivAt (fun y : ℝ ↦ s * (y - a)) (s • ContinuousLinearMap.id ℝ ℝ) (g (c p)) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (g (c p))).sub_const a).const_mul s
      have hcomp := hA.hasMFDerivAt.comp p
        (hg.1.hasMFDerivAt.comp p ((hcd p).mdifferentiableAt (by simp)).hasMFDerivAt)
      refine ⟨hcomp.mdifferentiableAt, hcomp.mfderiv.trans ?_⟩
      rw [hg.2]
      ext v
      exact mul_zero s
    refine ⟨fun hc ↦ hn (key f h rfl hc), fun hc ↦ hn' (key f' _ (funext fun q ↦ ?_) hc)⟩
    rw [hcp q]
    linear_combination (-(h q + u q)) * hs
  have hcrit : ∀ z, IsCriticalPoint (collarModel d) f' z ↔ IsCriticalPoint (collarModel d) f z :=
    fun z ↦ by
    by_cases hz : z ∈ c '' K
    · obtain ⟨p, hp, rfl⟩ := hz
      exact iff_of_false (hnc p hp).2 (hnc p hp).1
    · exact isCriticalPoint_congr (hfar z hz)
  have hnotK : ∀ {z}, IsCriticalPoint (collarModel d) f z → z ∉ c '' K := by
    rintro _ hz ⟨p, hp, rfl⟩
    exact (hnc p hp).1 hz
  have hcmp : ∀ t ∈ insert 0 (insert 1 T), ∀ z, (f' z < t ↔ f z < t) ∧ (f' z = t ↔ f z = t) := by
    intro t ht z
    by_cases hz : z ∈ c '' K
    swap
    · rw [(hfar z hz).eq_of_nhds]
      exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨h1, h2, -, -, h5, h6⟩ := huK p hp
    have hnn' : 0 ≤ h p + u p := by
      rcases (halfLineCoord_nonneg p.2).eq_or_lt with e | e
      exacts [(h5 e.symm).ge, (h6 e).le]
    have hz0 : h p + u p = 0 ↔ h p = 0 := by
      rw [hzero]
      refine ⟨fun e ↦ ?_, fun e ↦ h5 (by rw [e, halfLineCoord_zero])⟩
      rcases (halfLineCoord_nonneg p.2).eq_or_lt with e' | e'
      exacts [halfLineCoord_eq_zero.1 e'.symm, absurd e (h6 e').ne']
    have hf_eq : f (c p) = a + s * h p := by
      simp only [h]; linear_combination (-(f (c p) - a)) * hs
    rw [hcp, hf_eq]
    by_cases hta : t = a
    · subst hta
      rcases has with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨iff_of_false (by linarith) (by linarith [hnn p]), ?_⟩
        simpa using hz0
      · refine ⟨?_, by
          refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
          · linarith [hz0.1 (by linarith)]
          · linarith [hz0.2 (by linarith)]⟩
        constructor <;> intro hlt
        · have : h p ≠ 0 := fun e ↦ by rw [hz0.2 e] at hlt; simp at hlt
          linarith [(hnn p).lt_of_ne (Ne.symm this)]
        · have : h p + u p ≠ 0 := fun e ↦ by rw [hz0.1 e] at hlt; simp at hlt
          linarith [hnn'.lt_of_ne (Ne.symm this)]
    · have hd := hηT t ht hta
      rcases has with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases lt_or_gt_of_ne hta with hlt | hlt
      · rw [abs_of_neg (by linarith)] at hd
        exact ⟨iff_of_false (by linarith) (by linarith [hnn p]),
          iff_of_false (by linarith) (by linarith [hnn p])⟩
      · rw [abs_of_pos (by linarith)] at hd
        exact ⟨iff_of_true (by linarith) (by linarith),
          iff_of_false (by linarith) (by linarith)⟩
      · rw [abs_of_neg (by linarith)] at hd
        exact ⟨iff_of_false (by linarith) (by linarith),
          iff_of_false (by linarith) (by linarith)⟩
      · rw [abs_of_pos (by linarith)] at hd
        exact ⟨iff_of_true (by linarith) (by linarith [hnn p]),
          iff_of_false (by linarith) (by linarith [hnn p])⟩
  refine ⟨f', IsModification.of_compare hf hf's
    (fun z hz ↦ by obtain ⟨p, hp, rfl⟩ := hz; exact hKN hp) hfar hcrit
    (fun z hz ↦ ⟨(hf.isMorse.2 z hz).congr (hfar z (hnotK hz)),
      (hfar z (hnotK hz)).eq_of_nhds⟩) hcmp, fun x ↦ ?_⟩
  filter_upwards [huend x] with p hp
  rw [hcp p, hp]

end Bordism

end Canon
