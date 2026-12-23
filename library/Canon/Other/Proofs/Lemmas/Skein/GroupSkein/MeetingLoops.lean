import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.BasedLoops
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PairHits

/-!
# Two loops meeting once

Two elements of the fundamental group of a three-manifold are represented by smooth closed curves
that are in general position except for one common point, and are the time zero of a family that
moves the first curve regularly through the second one there.
-/

noncomputable section

open Set Filter Bundle Function Module MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [PathConnectedSpace M] {x₀ : M}

omit [FiniteDimensional ℝ E] [PathConnectedSpace M] in
/-- The coordinate velocity at an interior chart of a curve given in the chart. -/
lemma mfderiv_extChartAt_curveVelocity_symm {x : M} {γ : ℝ → M} {c : ℝ → E} {c' : E} {t : ℝ}
    (hc : HasDerivAt c c' t) (hct : c t ∈ interior (extChartAt I x).target)
    (hγ : ∀ᶠ u in 𝓝 t, γ u = (extChartAt I x).symm (c u)) :
    γ t ∈ (extChartAt I x).source ∧ I.IsInteriorPoint (γ t) ∧
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t) (curveVelocity I γ t) = c' := by
  have hsrc : γ t ∈ (extChartAt I x).source :=
    hγ.self_of_nhds ▸ (extChartAt I x).map_target (interior_subset hct)
  have hint : I.IsInteriorPoint (γ t) := by
    rw [isInteriorPoint_iff_extChartAt hsrc, hγ.self_of_nhds,
      (extChartAt I x).right_inv (interior_subset hct)]
    exact interior_mono (extChartAt_target_subset_range x) hct
  have hd : MDifferentiableAt 𝓘(ℝ) I γ t := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hγ
    exact ((((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hct))).mdifferentiableAt (by simp)).comp t
        hc.differentiableAt.mdifferentiableAt
  refine ⟨hsrc, hint, ?_⟩
  rw [mfderiv_extChartAt_curveVelocity hd hsrc]
  refine (hc.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hγ, hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hct)] with u hu hm
  rw [comp_apply, hu, (extChartAt I x).right_inv (interior_subset hm)]

variable [T2Space M]

/-- **Two loops through one point.** Two elements are represented, up to one common conjugation,
by the curves at time zero of a family that has a single coincidence near that time, at the
parameters zero, with the second curve at rest near it and met regularly. -/
theorem exists_meeting_loops (hE : finrank ℝ E = 3) (g : Fin 2 → FundamentalGroup M x₀) :
    ∃ (Φ : Fin 2 → ℝ × ℝ → TangentBundle I M) (w : FundamentalGroup M x₀) (ε r : ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ i s, Periodic (fun t => Φ i (s, t)) 1) ∧ 0 < ε ∧ 0 < r ∧
      (∀ i t, curveVelocity I (fun t => (Φ i (0, t)).proj) t ≠ 0) ∧
      (Φ 0 (0, 0)).proj = (Φ 1 (0, 0)).proj ∧
      (∀ s u, |u| < r → (Φ 1 (s, u)).proj = (Φ 1 (0, u)).proj) ∧
      IsRegularHit I (Φ 0) (fun u => (Φ 1 (0, u)).proj) (0, 0, 0) ∧
      (∀ i j s t u, |s| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
        (i = j ∧ ∃ k : ℤ, u = t + k) ∨
          (s = 0 ∧ i ≠ j ∧ (∃ k : ℤ, t = k) ∧ ∃ k : ℤ, u = k)) ∧
      ∀ (i : Fin 2) (c : C(ℝ, M)), (∀ t, c t = (Φ i (0, t)).proj) →
        transport (MonoidHom.id (FundamentalGroup M x₀)) c 0 1 = w⁻¹ * g i * w := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaarMeasure (Module.finBasis ℝ E).parallelepiped
  set ι := MonoidHom.id (FundamentalGroup M x₀)
  set e := extChartAt I x₀
  obtain ⟨z, hz⟩ := interior_extChartAt_target_nonempty (I := I) x₀
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hz)
  choose f rf hf hfper hrf hrest hft using fun i => exists_smooth_based_loop I (e.symm z) (g i)
  -- two directions and a displacement off both of them and off the curves
  let b := Module.finBasisOfFinrankEq ℝ E hE
  let v : Fin 2 → E := fun i => b i.castSucc
  obtain ⟨d, hd, hd'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) (R / 4))
    Metric.isOpen_ball (Metric.nonempty_ball.2 (by linarith))
    (B := (fun p : ℝ × ℝ => p.1 • v 0 + p.2 • v 1) '' univ ∪
      ⋃ i, (fun t => e (f i t) - z) '' {t | f i t ∈ e.source})
    (measure_union_null (null_image_of_finrank_lt μ (by simp [hE]) _
        fun p _ => (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 • v 0 + p.2 • v 1) p))
      (measure_iUnion_null fun i => null_image_of_finrank_lt μ (by simp [hE]) _ fun t ht => by
        have ht' : f i t ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
        exact ((contMDiffAt_iff_contDiffAt.1
          ((contMDiffAt_extChartAt' (n := ∞) ht').comp t (hf i t))).differentiableAt
            (by simp)).sub_const z))
  have hind : ∀ x y y' : ℝ, x • d + y • v 0 + y' • v 1 = 0 → x = 0 ∧ y = 0 ∧ y' = 0 := by
    intro x y y' h
    have hx : x = 0 := by
      by_contra hx
      refine hd' (.inl ⟨(-(x⁻¹ * y), -(x⁻¹ * y')), trivial, ?_⟩)
      have := congrArg (fun q : E => x⁻¹ • q) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero] at this
      simp only [neg_smul]
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]
      abel
    have h2 := Fintype.linearIndependent_iff.1 b.linearIndependent ![y, y', 0] (by
      simpa [Fin.sum_univ_three, hx, v] using h)
    exact ⟨hx, by simpa using h2 0, by simpa using h2 1⟩
  -- space around the displaced point that the curves miss at time zero
  have hK : IsClosed (⋃ i, f i '' Icc (0 : ℝ) 1) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (f i).continuous).isClosed
  have hrange : ∀ i t, f i t ∈ ⋃ i, f i '' Icc (0 : ℝ) 1 := fun i t => mem_iUnion.2
    ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      simpa using (hfper i).sub_int_mul_eq (x := t) ⌊t⌋⟩
  have hdn : ‖d‖ < R / 4 := by simpa using hd
  have hzd : z + d ∈ Metric.ball z R := by simpa [Metric.mem_ball] using by linarith
  have hfree : e.symm (z + d) ∉ ⋃ i, f i '' Icc (0 : ℝ) 1 := fun h => by
    obtain ⟨i, t, -, ht⟩ := mem_iUnion.1 h
    have hs : f i t ∈ e.source := ht ▸ e.map_target (interior_subset (hball hzd))
    refine hd' (.inr (mem_iUnion.2 ⟨i, t, hs, ?_⟩))
    show e (f i t) - z = d
    rw [ht, e.right_inv (interior_subset (hball hzd)), add_sub_cancel_left]
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1
    ((((continuousOn_extChartAt_symm (I := I) x₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hK.isOpen_compl).mem_nhds ⟨hball hzd, hfree⟩)
  set ε := min δ (R / 2) / (‖v 0‖ + ‖v 1‖ + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεv : ∀ (i : Fin 2) (p : ℝ), |p| ≤ 1 → ‖(ε * p) • v i‖ < min δ (R / 2) := by
    intro i p hp
    have hv : ‖v i‖ < ‖v 0‖ + ‖v 1‖ + 1 := by
      fin_cases i
      · simp only [Fin.zero_eta]; linarith [norm_nonneg (v 1)]
      · simp only [Fin.mk_one]; linarith [norm_nonneg (v 0)]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    calc ε * |p| * ‖v i‖ ≤ ε * ‖v i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le hp) (norm_nonneg _)
      _ < ε * (‖v 0‖ + ‖v 1‖ + 1) := mul_lt_mul_of_pos_left hv hε
      _ = min δ (R / 2) := div_mul_cancel₀ _ (by positivity)
  -- the displacement, switched on near the integers
  set a := min (min (rf 0) (rf 1)) (1 / 4) with hadef
  have ha : 0 < a := lt_min (lt_min (hrf 0) (hrf 1)) (by norm_num)
  have ha4 : a ≤ 1 / 4 := min_le_right _ _
  set ρ := a / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  let ψ : ℝ → ℝ := fun t => squareBump 0 0 ρ hρ (0, t)
  have hψc : ContDiff ℝ ∞ ψ := (contDiff_squareBump hρ).comp (by fun_prop)
  have hψ01 : ∀ t, ψ t ∈ Icc (0 : ℝ) 1 := fun t => squareBump_mem_Icc hρ _
  have hψ1 : ∀ t, |Real.sin (Real.pi * t)| ≤ ρ → ψ t = 1 := fun t ht =>
    squareBump_eq_one hρ ⟨by simp [hρ.le], by simpa using ht⟩
  have hψs : ∀ t ∈ tsupport ψ, |Real.sin (Real.pi * t)| ≤ 2 * ρ := fun t ht => by
    have : ((0 : ℝ), t) ∈ periodicSquare 0 0 (2 * ρ) := tsupport_squareBump_subset hρ
      (tsupport_comp_subset_preimage (squareBump 0 0 ρ hρ) (f := fun t => ((0 : ℝ), t))
        (by fun_prop) ht)
    simpa using this.2
  have hzone : ∀ i t, |Real.sin (Real.pi * t)| < a → f i t = e.symm z := fun i t ht => by
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le (a := 0) (r := a) (t := t)
      (show |Real.sin (Real.pi * (t - 0))| ≤ a by simpa using ht.le)
    refine hrest i t k (le_trans (by simpa using hk) ?_)
    fin_cases i
    exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  let η : Fin 2 → ℝ := ![1, 0]
  let disp : Fin 2 → ℝ × ℝ → E := fun i p =>
    (1 + η i * Real.sin p.1) • d + (ε * phaseSin 0 p.2) • v i
  let coord : Fin 2 → ℝ → ℝ × ℝ → E := fun i l p => z + (l * ψ p.2) • disp i p
  have hdisp : ∀ i p, ‖disp i p‖ < R := fun i p => by
    refine (norm_add_le _ _).trans_lt ?_
    have h1 : ‖(1 + η i * Real.sin p.1) • d‖ ≤ 2 * ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (norm_nonneg _)
      fin_cases i <;> simp only [η] <;> constructor <;>
        norm_num <;> linarith [Real.neg_one_le_sin p.1, Real.sin_le_one p.1]
    linarith [hεv i _ (Real.abs_sin_le_one (2 * Real.pi * (p.2 - 0))), min_le_right δ (R / 2),
      show ‖(ε * phaseSin 0 p.2) • v i‖ = ‖(ε * Real.sin (2 * Real.pi * (p.2 - 0))) • v i‖ from rfl]
  have hcoord : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, ∀ p, coord i l p ∈ interior e.target := by
    refine fun i l hl p => hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hl.1 (hψ01 _).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ hl.2 (hψ01 _).1 (hψ01 _).2)).trans_lt (hdisp i p)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let pt : Fin 2 → ℝ → ℝ × ℝ → M := fun i l p =>
    if ψ p.2 = 0 then f i p.2 else e.symm (coord i l p)
  have hptz : ∀ i l p, |Real.sin (Real.pi * p.2)| < a → pt i l p = e.symm (coord i l p) := by
    intro i l p hp
    simp only [pt]
    split_ifs with h
    · simp [coord, h, hzone i p.2 hp]
    · rfl
  have hptf : ∀ i l p, p.2 ∉ tsupport ψ → pt i l p = f i p.2 := fun i l p hp =>
    if_pos (notMem_support.1 fun h => hp (subset_closure h))
  have hcover : ∀ t, t ∈ tsupport ψ → |Real.sin (Real.pi * t)| < a := fun t ht =>
    (hψs t ht).trans_lt (by simp only [hρdef]; linarith)
  have hopen : IsOpen {t : ℝ | |Real.sin (Real.pi * t)| < a} :=
    isOpen_lt (by fun_prop) continuous_const
  have hcd : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => coord i q.1 q.2 := fun i => by
    have := hψc.comp (contDiff_snd.comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ) (n := ∞)))
    simp only [coord, disp, phaseSin]
    fun_prop
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (pt i 1) := fun i p => by
    by_cases hp : p.2 ∈ tsupport ψ
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun p => e.symm (coord i 1 p)) ?_ ?_
      · exact ((contMDiffOn_extChartAt_symm (n := ∞) x₀).comp_contMDiff
          ((hcd i).comp (contDiff_const.prodMk contDiff_id)).contMDiff
          fun p => interior_subset (hcoord i 1 h1 p)) p
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (hcover _ hp))] with q hq using hptz i 1 q hq
    · refine (((hf i).comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hp)] with q hq using hptf i 1 q hq
  have hψper : ∀ t, ψ (t + 1) = ψ t := fun t => periodic_squareBump hρ 0 t
  have hphase : ∀ t, phaseSin 0 (t + 1) = phaseSin 0 t := fun t => by
    simp [phaseSin, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
  have hptper : ∀ i l s t, pt i l (s, t + 1) = pt i l (s, t) := fun i l s t => by
    simp only [pt, coord, disp, hψper, hphase, hfper i t]
  let Φ : Fin 2 → ℝ × ℝ → TangentBundle I M := fun i p => zeroSection E (TangentSpace I) (pt i 1 p)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := fun i =>
    (Bundle.contMDiff_zeroSection ℝ _).comp (hsm i)
  have hΦper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1 := fun i s t =>
    congrArg (zeroSection E (TangentSpace I)) (hptper i 1 s t)
  -- the transports at time zero
  let clamp : ℝ → ℝ := fun l => (projIcc 0 1 zero_le_one l : ℝ)
  let σ : C(ℝ, M) := ⟨fun l => e.symm (z + clamp l • d),
    ((continuousOn_extChartAt_symm x₀).comp_continuous (by fun_prop) fun l =>
      interior_subset (hball (by
        have : clamp l ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one l).2
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg this.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) this.2).trans_lt (by linarith))))⟩
  set w := transport ι σ 0 1
  have hP : ∀ (i : Fin 2) (c : C(ℝ, M)), (∀ t, c t = (Φ i (0, t)).proj) →
      transport ι c 0 1 = w⁻¹ * g i * w := by
    intro i c hc
    have hFc : Continuous fun p : ℝ × ℝ => pt i (clamp p.1) (0, p.2) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      have hcl : ∀ q : ℝ × ℝ, clamp q.1 ∈ Icc (0 : ℝ) 1 := fun q => (projIcc 0 1 zero_le_one q.1).2
      by_cases hp : p.2 ∈ tsupport ψ
      · refine ContinuousAt.congr
          (f := fun q : ℝ × ℝ => e.symm (coord i (clamp q.1) (0, q.2))) ?_ ?_
        · exact ((continuousOn_extChartAt_symm x₀).comp_continuous
            (((hcd i).continuous).comp (f := fun q : ℝ × ℝ => (clamp q.1, (0 : ℝ), q.2))
              (by fun_prop)) fun q => interior_subset (hcoord i _ (hcl q) _)).continuousAt
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            (hopen.mem_nhds (hcover _ hp))] with q hq using (hptz i _ (0, q.2) hq).symm
      · refine ((f i).continuous.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hp)] with q hq
        exact (hptf i _ (0, q.2) hq).symm
    rw [← hft i, transport_eq_conj_of_homotopy ⟨_, hFc⟩ (fun s t => hptper i _ 0 t)
      (c := f i) (c' := c) (σ := σ)]
    · intro t
      show f i t = pt i (clamp 0) (0, t)
      simp only [pt, clamp, projIcc_left, coord, zero_mul, zero_smul, add_zero]
      split_ifs with h
      · rfl
      · exact hzone i t (hcover t (subset_closure h))
    · intro t
      show c t = pt i (clamp 1) (0, t)
      simp only [hc t, clamp, projIcc_right]
      rfl
    · intro s
      show e.symm (z + clamp s • d) = pt i (clamp s) (0, 0)
      rw [hptz i _ (0, 0) (by simpa using ha)]
      simp [coord, disp, phaseSin, hψ1 0 (by simpa using hρ.le)]
  -- the family near the integers at time zero
  have hp1 : ∀ t, |phaseSin 0 t| ≤ 1 := fun t => Real.abs_sin_le_one _
  have hval : ∀ i s t, |Real.sin (Real.pi * t)| ≤ ρ →
      (Φ i (s, t)).proj = e.symm (z + disp i (s, t)) := fun i s t ht => by
    show pt i 1 (s, t) = _
    rw [hptz i 1 (s, t) (ht.trans_lt (by simp only [hρdef]; linarith))]
    simp [coord, hψ1 t ht]
  have hphase0 : ∀ {t u : ℝ}, |Real.sin (Real.pi * t)| ≤ 1 / 4 →
      |Real.sin (Real.pi * u)| ≤ 1 / 4 → phaseSin 0 t = phaseSin 0 u → ∃ k : ℤ, u = t + k :=
    fun ht hu => exists_int_of_phaseSin_eq le_rfl
      (by simpa [periodicInterval] using ht) (by simpa [periodicInterval] using hu)
  have hpartner : ∀ i j t u, |Real.sin (Real.pi * t)| ≤ ρ →
      (Φ i (0, t)).proj = (Φ j (0, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (i ≠ j ∧ (∃ k : ℤ, t = k) ∧ ∃ k : ℤ, u = k) := by
    intro i j t u ht h
    have hout : e.symm (z + disp i (0, t)) ∉ ⋃ i, f i '' Icc (0 : ℝ) 1 := by
      refine (hδball ?_).2
      rw [Metric.mem_ball, dist_eq_norm,
        show z + disp i (0, t) - (z + d) = (ε * phaseSin 0 t) • v i by simp [disp]]
      exact (hεv i _ (hp1 t)).trans_le (min_le_left _ _)
    rw [hval i 0 t ht] at h
    by_cases hu : u ∈ tsupport ψ
    swap
    · refine absurd (hrange j u) ?_
      rw [← hptf j 1 (0, u) hu]
      rw [h] at hout
      exact hout
    have h' : z + disp i (0, t) = coord j 1 (0, u) := by
      have e1 : z + disp i (0, t) ∈ e.target := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hdisp i _
      refine e.symm.injOn e1 (interior_subset (hcoord j 1 h1 _)) ?_
      rw [h, show (Φ j (0, u)).proj = pt j 1 (0, u) from rfl, hptz j 1 (0, u) (hcover u hu)]
    simp only [coord, one_mul, add_right_inj, disp, Real.sin_zero, mul_zero, add_zero, one_smul,
      smul_add, smul_smul] at h'
    have hint : ∀ {t : ℝ}, |Real.sin (Real.pi * t)| ≤ 1 / 4 → phaseSin 0 t = 0 →
        ∃ k : ℤ, t = k := fun {t} ht h0 => by
      obtain ⟨k, hk⟩ := hphase0 (t := 0) (by norm_num) ht (by rw [h0]; simp [phaseSin])
      exact ⟨k, by simpa using hk⟩
    have ht' : |Real.sin (Real.pi * t)| ≤ 1 / 4 := ht.trans (by simp only [hρdef]; linarith)
    have hu' : |Real.sin (Real.pi * u)| ≤ 1 / 4 :=
      (hψs u hu).trans (by simp only [hρdef]; linarith)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h' ⊢
    · obtain ⟨hψu, hp, -⟩ := hind (1 - ψ u) (ε * phaseSin 0 t - ψ u * (ε * phaseSin 0 u)) 0 (by
        linear_combination (norm := module) h')
      rw [← sub_eq_zero.1 hψu, one_mul, ← mul_sub, mul_eq_zero] at hp
      exact .inl ⟨trivial, hphase0 ht' hu' (sub_eq_zero.1 (hp.resolve_left hε.ne'))⟩
    · obtain ⟨hψu, hp, hq⟩ := hind (1 - ψ u) (ε * phaseSin 0 t) (-(ψ u * (ε * phaseSin 0 u))) (by
        linear_combination (norm := module) h')
      rw [← sub_eq_zero.1 hψu, one_mul, neg_eq_zero] at hq
      exact .inr ⟨by decide, hint ht' ((mul_eq_zero.1 hp).resolve_left hε.ne'),
        hint hu' ((mul_eq_zero.1 hq).resolve_left hε.ne')⟩
    · obtain ⟨hψu, hp, hq⟩ := hind (1 - ψ u) (-(ψ u * (ε * phaseSin 0 u))) (ε * phaseSin 0 t) (by
        linear_combination (norm := module) h')
      rw [← sub_eq_zero.1 hψu, one_mul, neg_eq_zero] at hp
      exact .inr ⟨by decide, hint ht' ((mul_eq_zero.1 hq).resolve_left hε.ne'),
        hint hu' ((mul_eq_zero.1 hp).resolve_left hε.ne')⟩
    · obtain ⟨hψu, -, hp⟩ := hind (1 - ψ u) 0 (ε * phaseSin 0 t - ψ u * (ε * phaseSin 0 u)) (by
        linear_combination (norm := module) h')
      rw [← sub_eq_zero.1 hψu, one_mul, ← mul_sub, mul_eq_zero] at hp
      exact .inl ⟨trivial, hphase0 ht' hu' (sub_eq_zero.1 (hp.resolve_left hε.ne'))⟩
  -- velocities there
  have hsinc : ∀ {c : ℝ}, IsOpen {t : ℝ | |Real.sin (Real.pi * t)| < c} := fun {c} =>
    isOpen_lt (by fun_prop) continuous_const
  have hvel_t : ∀ i t, |Real.sin (Real.pi * t)| < ρ →
      (Φ i (0, t)).proj ∈ e.source ∧
      mfderiv I 𝓘(ℝ, E) e (Φ i (0, t)).proj (curveVelocity I (fun t => (Φ i (0, t)).proj) t) =
        (ε * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) • v i := by
    intro i t ht
    have hc : HasDerivAt (fun u => z + disp i (0, u))
        ((ε * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) • v i) t := by
      have hs : HasDerivAt (fun u : ℝ => phaseSin 0 u)
          (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
        simpa [phaseSin] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
      simpa [disp] using (((hs.const_mul ε).smul_const (v i)).const_add d).const_add z
    have := mfderiv_extChartAt_curveVelocity_symm (x := x₀)
      (γ := fun t => (Φ i (0, t)).proj) hc
      (hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdisp i _))
      (Filter.eventually_of_mem (hsinc.mem_nhds ht) fun u hu => hval i 0 u hu.le)
    exact ⟨this.1, this.2.2⟩
  have himm0 : ∀ i t, |Real.sin (Real.pi * t)| < ρ →
      curveVelocity I (fun t => (Φ i (0, t)).proj) t ≠ 0 := by
    intro i t ht h0
    have h := (hvel_t i t ht).2
    rw [h0, map_zero] at h
    replace h : (ε * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) • v i = 0 := h.symm
    rw [smul_eq_zero] at h
    have hcos : Real.cos (2 * Real.pi * t) ≠ 0 := by
      simpa using cos_phase_ne_zero (a := 0) (r := 1 / 4) le_rfl (t := t)
        (show |Real.sin (Real.pi * (t - 0))| ≤ 1 / 4 by
          simpa using ht.le.trans (by simp only [hρdef]; linarith))
    exact h.elim (mul_ne_zero hε.ne' (mul_ne_zero hcos (by positivity))) (b.ne_zero _)
  -- general position away from the integers
  have hfractsin : ∀ t, |Real.sin (Real.pi * Int.fract t)| = |Real.sin (Real.pi * t)| := fun t => by
    rw [Int.fract, mul_sub, mul_comm Real.pi (⌊t⌋ : ℝ), Real.sin_sub_int_mul_pi, abs_mul,
      abs_neg_one_zpow, one_mul]
  set F : Set (ℝ × ℝ) := {p | |Real.sin (Real.pi * p.2)| ≤ ρ / 4}
  have h00 : ∀ l : ℝ, (l, (0 : ℝ)) ∈ F := fun l => by simpa [F] using by positivity
  obtain ⟨Ψ, hΨ, hΨper, hΨF, hΨP, -, hΨemb⟩ := exists_general_family hE hΦ hΦper (D := ∅)
    isCompact_empty (fun _ h => h.elim)
    (D' := univ ×ˢ {0} ×ˢ (Icc 0 1 ∩
      {t | ρ / 4 ≤ |Real.sin (Real.pi * t)| ∧ |Real.sin (Real.pi * t)| ≤ ρ / 2}))
    (isCompact_univ.prod (isCompact_singleton.prod (isCompact_Icc.inter_right
      ((isClosed_le (f := fun _ => ρ / 4) (g := fun t => |Real.sin (Real.pi * t)|)
        continuous_const (by fun_prop)).inter (isClosed_le
          (f := fun t => |Real.sin (Real.pi * t)|) (g := fun _ => ρ / 2) (by fun_prop)
          continuous_const)))))
    (s₀ := 0) (fun x hx _ => by
      obtain ⟨i, s, t⟩ := x
      obtain ⟨-, rfl, -, ht1, ht2⟩ := hx
      refine ⟨himm0 i t (by linarith), fun j u h => ?_⟩
      rcases hpartner i j t u (by linarith) h with h' | ⟨-, ⟨k, rfl⟩, -⟩
      · exact h'
      · rw [mul_comm, Real.sin_int_mul_pi, abs_zero] at ht1
        linarith)
    (C := univ ×ˢ {0} ×ˢ (Icc 0 1 ∩ {t | ρ / 2 ≤ |Real.sin (Real.pi * t)|}))
    (isCompact_univ.prod (isCompact_singleton.prod (isCompact_Icc.inter_right
      (isClosed_le continuous_const (by fun_prop)))))
    (F := fun _ => F) (fun _ => isClosed_le (by fun_prop) continuous_const)
    (fun _ p k hp => by
      simp only [F, mem_ofPred_eq] at hp ⊢
      rwa [mul_add, mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi, abs_mul,
        abs_neg_one_zpow, one_mul])
    (fun x hx h => by
      linarith [show ρ / 2 ≤ |Real.sin (Real.pi * x.2.2)| from hx.2.2.2,
        show |Real.sin (Real.pi * x.2.2)| ≤ ρ / 4 from h])
    (P := fun Ψ => ∀ (i : Fin 2) (c : C(ℝ, M)), (∀ t, c t = (Ψ i (0, t)).proj) →
      transport ι c 0 1 = w⁻¹ * g i * w) hP
    (fun Ψ₀ Ψ₁ G hGper hG0 hG1 hGF hP₀ i c hc => by
      let K : C(ℝ × ℝ, M) := (G i).comp ⟨fun q => (q.1, (0 : ℝ), q.2), by fun_prop⟩
      rw [← hP₀ i (K.comp ⟨fun t => (0, t), by fun_prop⟩) fun t => hG0 i (0, t)]
      exact (transport_eq_of_based_homotopy K (fun s t => hGper i s 0 t)
        (fun s => (hGF i s _ (h00 0)).trans (hGF i 0 _ (h00 0)).symm) (fun t => rfl)
        fun t => (hc t).trans (hG1 i (0, t)).symm).symm)
  have hΨval : ∀ i s t, |Real.sin (Real.pi * t)| ≤ ρ / 4 →
      (Ψ i (s, t)).proj = e.symm (z + disp i (s, t)) := fun i s t ht => by
    rw [hΨF i (s, t) ht, hval i s t (by linarith)]
  have hΨemb' : ∀ i t, ρ / 4 ≤ |Real.sin (Real.pi * t)| → IsEmbeddedAt I Ψ (i, 0, t) := by
    intro i t ht
    have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hemb := hΨemb (i, 0, Int.fract t) (by
      by_cases h : |Real.sin (Real.pi * t)| ≤ ρ / 2
      · exact .inl ⟨trivial, rfl, hfr, by simpa [hfractsin] using ⟨ht, h⟩⟩
      · exact .inr ⟨trivial, rfl, hfr, by simpa [hfractsin] using (not_le.1 h).le⟩) rfl
    have hper' : Ψ i (0, Int.fract t) = Ψ i (0, t) := by
      simpa using (hΨper i 0).sub_int_mul_eq (x := t) ⌊t⌋
    refine ⟨fun h => hemb.1 ?_, fun j u h => ?_⟩
    · have := curveVelocity_add_intCast (I := I) (contMDiff_slice (hΨ i) 0)
        (fun t => congrArg TotalSpace.proj (hΨper i 0 t)) (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at this
      exact this.symm.trans h
    · obtain ⟨hij, k, hk⟩ := hemb.2 j u (by rw [← h]; exact congrArg _ hper')
      exact ⟨hij, k - ⌊t⌋, by simp only [Int.fract] at hk ⊢; push_cast; linarith⟩
  have hΨimm : ∀ i t, curveVelocity I (fun t => (Ψ i (0, t)).proj) t ≠ 0 := by
    intro i t
    by_cases ht : ρ / 4 ≤ |Real.sin (Real.pi * t)|
    · exact (hΨemb' i t ht).1
    have hev : (fun t => (Ψ i (0, t)).proj) =ᶠ[𝓝 t] fun t => (Φ i (0, t)).proj :=
      Filter.eventually_of_mem (hsinc.mem_nhds (not_le.1 ht))
        fun u hu => congrArg _ (hΨF i (0, u)
          (le_of_lt (show |Real.sin (Real.pi * u)| < ρ / 4 from hu)))
    intro h0
    unfold curveVelocity at h0
    rw [hev.mfderiv_eq] at h0
    exact himm0 i t (by linarith) h0
  have honly0 : ∀ i j t u, (Ψ i (0, t)).proj = (Ψ j (0, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (i ≠ j ∧ (∃ k : ℤ, t = k) ∧ ∃ k : ℤ, u = k) := by
    intro i j t u h
    by_cases ht : ρ / 4 ≤ |Real.sin (Real.pi * t)|
    · exact .inl ((hΨemb' i t ht).2 j u h)
    by_cases hu : ρ / 4 ≤ |Real.sin (Real.pi * u)|
    · obtain ⟨rfl, k, rfl⟩ := (hΨemb' j u hu).2 i t h.symm
      exact .inl ⟨rfl, -k, by push_cast; ring⟩
    refine hpartner i j t u (by linarith) ?_
    rwa [hval i 0 t (by linarith), ← hΨval i 0 t (not_le.1 ht).le, hval j 0 u (by linarith),
      ← hΨval j 0 u (not_le.1 hu).le]
  -- the meeting is regular
  have hsin0 : |Real.sin (Real.pi * (0 : ℝ))| ≤ ρ / 4 := by simpa using by positivity
  have hhit : (Ψ 0 (0, 0)).proj = (Ψ 1 (0, 0)).proj := by
    rw [hΨval 0 0 0 hsin0, hΨval 1 0 0 hsin0]
    simp [disp, phaseSin]
  have hreg : IsRegularPair I (Ψ 0) (Ψ 1) (0, 0, 0) := by
    intro _
    have hs : ∀ i : Fin 2, (Ψ i (0, 0)).proj ∈ e.source ∧ I.IsInteriorPoint (Ψ i (0, 0)).proj ∧
        mfderiv I 𝓘(ℝ, E) e (Ψ i (0, 0)).proj (curveVelocity I (fun s => (Ψ i (s, 0)).proj) 0) =
          η i • d := fun i => by
      refine mfderiv_extChartAt_curveVelocity_symm (x := x₀)
        (γ := fun s => (Ψ i (s, 0)).proj) (c := fun s => z + disp i (s, 0)) ?_
        (hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdisp i _))
        (.of_forall fun s => hΨval i s 0 hsin0)
      simpa [disp, phaseSin] using
        ((((Real.hasDerivAt_sin 0).const_mul (η i)).const_add 1).smul_const d).const_add z
    have ht : ∀ i : Fin 2, mfderiv I 𝓘(ℝ, E) e (Ψ i (0, 0)).proj
        (curveVelocity I (fun t => (Ψ i (0, t)).proj) 0) = (ε * (2 * Real.pi)) • v i := fun i => by
      have hev : (fun t => (Ψ i (0, t)).proj) =ᶠ[𝓝 0] fun t => (Φ i (0, t)).proj :=
        Filter.eventually_of_mem (hsinc.mem_nhds (show |Real.sin (Real.pi * (0 : ℝ))| < ρ / 4 by
          simpa using by positivity)) fun u hu => congrArg _ (hΨF i (0, u)
            (le_of_lt (show |Real.sin (Real.pi * u)| < ρ / 4 from hu)))
      have he : (Ψ i (0, 0)).proj = (Φ i (0, 0)).proj := hev.self_of_nhds
      unfold curveVelocity
      rw [hev.mfderiv_eq, he]
      have h := (hvel_t i 0 (by simpa using hρ)).2
      simp only [mul_zero, Real.cos_zero, one_mul] at h
      exact h
    refine ⟨(hs 0).2.1, ?_⟩
    refine (linearIndependent_extChartAt_iff (x := x₀) (hs 0).1 _).1 ?_
    have h1s := (hs 1).2.2
    have h1t := ht 1
    rw [← hhit] at h1s h1t
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hc
    erw [map_sub, (hs 0).2.2, h1s, ht 0, h1t] at hc
    have hc' : c 0 • ((1 : ℝ) • d - (0 : ℝ) • d) + c 1 • (ε * (2 * Real.pi)) • v 0 +
        c 2 • (ε * (2 * Real.pi)) • v 1 = (0 : E) := hc
    obtain ⟨c0, c1, c2⟩ := hind (c 0) (c 1 * (ε * (2 * Real.pi))) (c 2 * (ε * (2 * Real.pi))) (by
      linear_combination (norm := module) hc')
    intro i
    fin_cases i
    exacts [c0, (mul_eq_zero.1 c1).resolve_right (by positivity),
      (mul_eq_zero.1 c2).resolve_right (by positivity)]
  have hstatic : ∀ s u, |Real.sin (Real.pi * u)| ≤ ρ / 4 →
      (Ψ 1 (s, u)).proj = (Ψ 1 (0, u)).proj := fun s u hu => by
    rw [hΨval 1 s u hu, hΨval 1 0 u hu]
    simp [disp, η]
  -- no other coincidences near time zero
  let G : Fin 2 → ℝ × ℝ × ℝ → TangentBundle I M := fun i q => Ψ i q.2
  have hG : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I.tangent ∞ (G i) (univ ×ˢ univ) := fun i =>
    ((hΨ i).comp contDiff_snd.contMDiff).contMDiffOn
  have hreg' : ∀ i j t u, IsPairHit Ψ (i, j, 0, t, u) →
      IsRegularPair I (Ψ i) (Ψ j) (0, t, u) := by
    rintro i j t u ⟨h, hne⟩
    obtain ⟨hij, ⟨k, rfl⟩, m, rfl⟩ := (honly0 i j t u h).resolve_left hne
    have h01 := ((((hreg.add_intCast (hΨ 1) (hΨper 1) m).symm).add_intCast (hΨ 0) (hΨper 0) k)).symm
    have h10 := ((((hreg.symm.add_intCast (hΨ 0) (hΨper 0) m).symm).add_intCast (hΨ 1) (hΨper 1)
      k)).symm
    simp only [zero_add] at h01 h10
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, h10, absurd rfl hij]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsPairHit Ψ (i, j, s, q.1, q.2) → s = 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, u⟩ -
    by_cases hh : IsPairHit Ψ (i, j, 0, t, u)
    · have hl : Continuous fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q, ((0 : ℝ), t, u)) := by fun_prop
      filter_upwards [(hl.tendsto' (0, t, u) (0, (0, t, u), (0, t, u)) rfl).eventually
        (eventually_pair_unique isOpen_univ (hG i) (hG j) trivial (hreg' i j t u hh) hh.1)]
        with q hq h'
      exact congrArg Prod.fst (hq h'.1 hh.1)
    · have hl : Continuous fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q) := by fun_prop
      filter_upwards [(hl.tendsto' (0, t, u) (0, 0, t, u) rfl).eventually
        (eventually_not_isPairHit isOpen_univ hG (fun i _ _ => hΨper i) trivial (q := (0, t, u))
          (hΨimm i t) hh)] with q hq h' using absurd h' hq
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨Ψ, w, ε' / 2, ρ / 16, hΨ, hΨper, half_pos hε', by positivity, hΨimm, hhit,
    fun s u hu => hstatic s u ?_, hreg.isRegularHit ?_, fun i j s t u hs h => ?_, hΨP⟩
  · refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg u]
  · refine Filter.eventually_of_mem ((hsinc (c := ρ / 4)).preimage continuous_snd |>.mem_nhds
      (show |Real.sin (Real.pi * (0 : ℝ))| < ρ / 4 by simpa using by positivity))
      fun p hp => hstatic p.1 p.2 hp.le
  · by_cases hij : i = j ∧ ∃ k : ℤ, u = t + k
    · exact .inl hij
    have hs0 : s = 0 := hball' (show dist s 0 < ε' by rw [Real.dist_eq, sub_zero]; linarith) i j
      (Int.fract t, Int.fract u) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩⟩
      (by simpa [Int.fract, sub_eq_add_neg] using
        (show IsPairHit Ψ (i, j, s, t, u) from ⟨h, hij⟩).add_intCast hΨper (-⌊t⌋) (-⌊u⌋))
    subst hs0
    exact .inr ⟨rfl, (honly0 i j t u h).resolve_left hij⟩

end Canon.Skein
