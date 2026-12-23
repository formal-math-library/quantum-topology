import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Field
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.CrossingChart

/-!
# Charts along the shadow at times without crossings

Around a time of a component at which its shadow has no crossing, small charts of the surface have
the shadow as their second axis, run at a given speed, and a given transverse field as the first
coordinate vector along it; their squares meet the rest of the shadow nowhere.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- The times of a component that lie, up to periods, within `η` of `t₀` on the component `k`. -/
def nearTimes (k : Fin T.numLoops ⊕ Fin T.numArcs) (t₀ η : ℝ)
    (k' : Fin T.numLoops ⊕ Fin T.numArcs) : Set ℝ :=
  {t | k' = k ∧ ∃ m : ℤ, |t - t₀ - m| < η}

variable [T2Space F]

/-- Away from the times near a crossing-free one, the shadow stays away from its point there. -/
lemma exists_nhds_shadow {k : Fin T.numLoops ⊕ Fin T.numArcs} {t₀ : ℝ} (ht₀ : t₀ ∈ times k)
    (hfree : (T.compPath k t₀).proj.1 ∉ T.shadowCrossings) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 (T.compPath k t₀).proj.1, ∀ k', ∀ t ∈ times k',
      (T.compPath k' t).proj.1 ∈ U → t ∈ nearTimes k t₀ η k' := by
  set R := ⋃ k', (fun t => (T.compPath k' t).proj.1) '' (Icc 0 1 \ nearTimes k t₀ η k')
  have hsub : ∀ k' : Fin T.numLoops ⊕ Fin T.numArcs, Icc (0 : ℝ) 1 ⊆ times k' := fun k' => by
    cases k'
    exacts [subset_univ _, subset_rfl]
  have hopen : ∀ k', IsOpen (nearTimes k t₀ η k') := fun k' => by
    by_cases h : k' = k
    · have : nearTimes k t₀ η k' = ⋃ m : ℤ, {t | |t - t₀ - m| < η} := by
        ext t; simp [nearTimes, h]
      rw [this]
      exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
    · simp [nearTimes, h]
  have hR : IsClosed R := by
    refine isClosed_iUnion_of_finite fun k' => (IsCompact.image_of_continuousOn
      (isCompact_Icc.diff (hopen k')) ?_).isClosed
    exact ((contMDiff_fst.comp_contMDiffOn (T.contMDiffOn_compCurve k')).continuousOn).mono
      (sdiff_subset.trans (hsub k'))
  have himg : ∀ k', ∀ t ∈ times k', (T.compPath k' t).proj ∈ T.image := fun k' t ht => by
    refine mem_image_iff_componentImage.2 ⟨k', ?_⟩
    rcases k' with i | i
    exacts [mem_range_self t, mem_image_of_mem _ ht]
  refine ⟨Rᶜ, hR.isOpen_compl.mem_nhds fun hx => ?_, fun k' t ht htR => ?_⟩
  · obtain ⟨k', t, ⟨ht, hn⟩, e⟩ := mem_iUnion.1 hx
    have he : (T.compPath k' t).proj = (T.compPath k t₀).proj := by
      by_contra hne
      exact hfree ⟨_, himg _ _ (hsub k' ht), _, himg _ _ ht₀, hne, e, rfl⟩
    obtain ⟨rfl, m, hm, -⟩ := T.isTangle_strands.sameTime_of_proj_eq (hsub k' ht) ht₀ he
    exact hn ⟨rfl, -m, by rw [hm]; simpa using hη⟩
  · by_contra hn
    rcases k' with i | i
    · refine htR (mem_iUnion.2 ⟨.inl i, Int.fract t,
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, ?_⟩)
      · rintro ⟨h, m, hm⟩
        refine hn ⟨h, m + ⌊t⌋, ?_⟩
        rw [Int.fract] at hm
        push_cast
        rwa [show t - t₀ - (m + ⌊t⌋) = t - ⌊t⌋ - t₀ - m by ring]
      · have := (T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
        rw [mul_one] at this
        exact congrArg (fun z : FramedPoint F => z.proj.1) this
    · exact htR (mem_iUnion.2 ⟨.inr i, t, ⟨ht, hn⟩, rfl⟩)

variable {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- At a crossing-free time, small charts have the shadow as second axis and `σ` times the field
as first coordinate vector along it, both at speed `δ`, and meet the shadow there only. -/
theorem exists_windowChart (hν : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k))
    (hli : ∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t])
    {k : Fin T.numLoops ⊕ Fin T.numArcs} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hfree : (T.compPath k t₀).proj.1 ∉ T.shadowCrossings) {N : Set F}
    (hN : N ∈ 𝓝 (T.compPath k t₀).proj.1) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ χ, IsPlaneChartMap χ ∧ range χ ⊆ N ∧
      (∀ s : ℝ, |s| ≤ 1 → χ !₂[0, s] = (T.compPath k (t₀ + δ * s)).proj.1 ∧
        mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, s] (EuclideanSpace.single 0 1) =
          (δ * σ) • ν k (t₀ + δ * s)) ∧
      ∀ k', ∀ t ∈ times k', (T.compPath k' t).proj.1 ∈ χ '' (planePoint '' modelBox) →
        k' = k ∧ ∃ m : ℤ, |t - t₀ - m| < δ := by
  set x := (T.compPath k t₀).proj.1 with hx
  set e := extChartAt (𝓡∂ 2) x
  have hsrc : x ∈ e.source := mem_extChartAt_source x
  set γ : ℝ → F := fun t => (T.compPath k t).proj.1
  set G : ℝ → TangentBundle (𝓡∂ 2) F := fun t => ⟨γ t, ν k t⟩
  have hnhds : times k ∈ 𝓝 t₀ := by
    rcases k with i | i
    exacts [univ_mem, Icc_mem_nhds ht₀.1 ht₀.2]
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t₀ :=
    (contMDiff_fst.comp_contMDiffOn (T.contMDiffOn_compCurve k)).contMDiffAt hnhds
  have hx' : (𝓡∂ 2).IsInteriorPoint x := by
    rcases k with i | i
    exacts [T.isTangleBand.loop_interior i t₀, T.isTangleBand.arc_interior i t₀ ht₀]
  have hG : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2).tangent ∞ G t ∧ γ t ∈ e.source := by
    refine (eventually_nhds_iff.2 ⟨interior (times k), fun t ht => ?_, isOpen_interior,
      mem_interior_iff_mem_nhds.2 hnhds⟩).and
      (hγ.continuousAt.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hsrc))
    exact ((contMDiff_fst.comp contMDiff_equivTangentBundleProd).comp_contMDiffOn
      (hν k)).contMDiffAt (mem_interior_iff_mem_nhds.1 ht)
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (tangentCoord (𝓡∂ 2) x (G t)).1
  set d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (tangentCoord (𝓡∂ 2) x (G t)).2
  have hcd : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ d t := by
    filter_upwards [hG] with t ht
    exact ⟨(contDiffAt_tangentCoord ht.1 ht.2).fst, (contDiffAt_tangentCoord ht.1 ht.2).snd⟩
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => c (t₀ + w 1) + (σ * w 0) • d (t₀ + w 1) with hP
  have hc1 : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) => t₀ + w 1) (𝓝 0) (𝓝 t₀) :=
    (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).tendsto' 0 t₀
      (by simp)
  have hsm : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ P w := by
    filter_upwards [hc1.eventually hcd] with w hw
    have hp : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => t₀ + v 1) w :=
      contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
    exact (hw.1.comp w hp).add ((contDiffAt_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).smul (hw.2.comp w hp))
  have hP0 : P 0 = e x := by simp [P, c, G, γ, x, e, tangentCoord]
  have hbij : Bijective (fderiv ℝ P 0) := by
    have hvel : (T.compVelocity k t₀).1 = curveVelocity (𝓡∂ 2) γ t₀ := by
      have hd := ((T.contMDiffOn_compCurve k).contMDiffAt hnhds).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      rw [compVelocity, mfderivWithin_of_mem_nhds hnhds]
      exact curveVelocity_prodMk_fst (hγ.mdifferentiableAt (by simp))
        ((contMDiff_snd.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)).comp t₀ hd)
    have hc' : HasDerivAt c (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
        (curveVelocity (𝓡∂ 2) γ t₀)) t₀ := by
      rw [hx, mfderiv_extChartAt_curveVelocity (γ := γ) (hγ.mdifferentiableAt (by simp)) hsrc]
      exact (hcd.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    have hind := (linearIndependent_extChartAt_pair_iff (x := x) hsrc
      (curveVelocity (𝓡∂ 2) γ t₀ : TangentSpace (𝓡∂ 2) x) (ν k t₀)).2 (by
        have := hli k t₀ (mem_of_mem_nhds hnhds)
        rwa [hvel] at this)
    set v₁ : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
      (curveVelocity (𝓡∂ 2) γ t₀)
    have hder : HasFDerivAt P ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₁ +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (σ • d t₀)) 0 := by
      have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => t₀ + v 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_add t₀
      have a := HasFDerivAt.comp (g := c) (0 : EuclideanSpace ℝ (Fin 2))
        (by simpa using hc'.hasFDerivAt) hp
      have b := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul σ
        (x := (0 : EuclideanSpace ℝ (Fin 2)))).smul (HasFDerivAt.comp (g := d) 0
          (by simpa using (hcd.self_of_nhds.2.differentiableAt (by simp)).hasDerivAt.hasFDerivAt)
          hp)
      refine (a.add b).congr_fderiv ?_
      ext v
      simp [v₁, smul_smul, mul_comm]
      rfl
    have hd0 : d t₀ = mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x (ν k t₀) := rfl
    have hi : Injective (fderiv ℝ P 0) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hder.fderiv] at hv
      obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 hind (v 1) (v 0 * σ) (by
        rw [← hd0, ← smul_smul]; simpa using hv)
      ext i; fin_cases i <;> simp_all
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ P 0).toLinearMap) hi⟩
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_of_bijective_fderiv hsm.self_of_nhds hbij
  have hbij' : ∀ᶠ w in 𝓝 0, Bijective (fderiv ℝ P w) := by
    have hcont : ContinuousAt (fderiv ℝ P) 0 :=
      (hsm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofBijective (fderiv ℝ P 0).toLinearMap hbij).toContinuousLinearEquiv
    filter_upwards [hcont.eventually_mem ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2))).mem_nhds
        ⟨L, by ext v; rfl⟩)] with w ⟨L', hL'⟩
    rw [← hL']; exact L'.bijective
  obtain ⟨η, hη, hshort⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ w in 𝓝 0, w ∈ U from hU).and (hc1.eventually hG))
  obtain ⟨η', hη', hη'η, hη'0, hη'1⟩ : ∃ η', 0 < η' ∧ η' ≤ η ∧ η' ≤ t₀ ∧ η' ≤ 1 - t₀ :=
    ⟨min η (min t₀ (1 - t₀)), lt_min hη (lt_min ht₀.1 (sub_pos.2 ht₀.2)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨M, hM, hfar⟩ := exists_nhds_shadow (T := T) (mem_of_mem_nhds hnhds) hfree hη'
  have hgood : ∀ᶠ w in 𝓝 0, w ∈ U ∧ ContDiffAt ℝ ∞ P w ∧ Bijective (fderiv ℝ P w) ∧
      P w ∈ interior e.target ∧ e.symm (P w) ∈ N ∩ M := by
    have hint : interior e.target ∈ 𝓝 (e x) := by
      refine interior_mem_nhds.2 ?_
      rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx')]
      exact extChartAt_target_mem_nhdsWithin x
    have hN' : e.symm ⁻¹' (N ∩ M) ∩ interior e.target ∈ 𝓝 (e x) := inter_mem
      (((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.continuousAt
        (mem_of_superset hint interior_subset)).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact inter_mem hN hM)) hint
    filter_upwards [hU, hsm, hbij', hsm.self_of_nhds.continuousAt.preimage_mem_nhds
      (by rw [hP0]; exact hN')] with w a b c d using ⟨a, b, c, d.2, d.1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hgood.and (hc1.eventually hG))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 18 by positivity)] with δ hδ
  have hin : ∀ w, dist (squashPlane δ w) 0 < ε := fun w => by
    rw [dist_zero_right]
    linarith [norm_squashPlane_le hδ.1 w, hδ.2]
  set f := P ∘ squashPlane δ with hf
  have hfs : ∀ w, ContDiffAt ℝ ∞ f w := fun w =>
    (hball (hin w)).1.2.1.comp w (contDiff_squashPlane δ).contDiffAt
  have hft : ∀ w, f w ∈ interior e.target := fun w => (hball (hin w)).1.2.2.2.1
  have hψs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (e.symm ∘ f) := fun w =>
    contMDiffAt_symm_comp (hfs w) (hft w)
  have hinj : Injective (e.symm ∘ f) := fun v w h => by
    refine squashPlane_injective hδ.1.ne' (hUinj (hball (hin v)).1.1 (hball (hin w)).1.1 ?_)
    have := congrArg e h
    rwa [comp_apply, comp_apply, e.right_inv (interior_subset (hft v)),
      e.right_inv (interior_subset (hft w))] at this
  have hb : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) (e.symm ∘ f) w) := fun w => by
    refine bijective_mfderiv_symm_comp (hfs w) (hft w) ?_
    rw [hf, fderiv_comp w ((hball (hin w)).1.2.1.differentiableAt (by simp))
      ((contDiff_squashPlane δ).differentiable (by simp) w)]
    exact (hball (hin w)).1.2.2.1.comp (bijective_fderiv_squashPlane hδ.1.ne' w)
  have hχ : IsPlaneChartMap (e.symm ∘ f) :=
    ⟨.of_continuous_injective_isOpenMap hψs.continuous hinj
      (isOpenMap_of_bijective_mfderiv (hψs.of_le (by simp)) hb), hψs, hb⟩
  refine ⟨_, hχ, range_subset_iff.2 fun w => (hball (hin w)).1.2.2.2.2.1, fun s hs => ?_,
    fun k' t ht ⟨w, ⟨p, hp, hpw⟩, hwt⟩ => ?_⟩
  · have hsq : ∀ u : ℝ, |u| ≤ 1 → squashPlane δ !₂[u, s] = !₂[δ * u, δ * s] := fun u hu => by
      rw [squashPlane_eq fun i => by fin_cases i <;> simp <;> linarith]
      ext i; fin_cases i <;> simp
    have hm := (hball (hin !₂[0, s])).2
    rw [hsq 0 (by simp), mul_zero] at hm
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
    have h0 : f !₂[0, s] = e (γ (t₀ + δ * s)) := by
      rw [hf, comp_apply, hsq 0 (by simp)]
      simp [P, c, G, e, tangentCoord]
    have hpt : (e.symm ∘ f) !₂[0, s] = γ (t₀ + δ * s) := by
      rw [comp_apply, h0, e.left_inv hm.2]
    refine ⟨hpt, ?_⟩
    have hline : HasDerivAt (fun u : ℝ => f (!₂[0, s] + u • EuclideanSpace.single 0 1))
        ((δ * σ) • d (t₀ + δ * s)) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => c (t₀ + δ * s) + (σ * (δ * u)) • d (t₀ + δ * s))
          ((δ * σ) • d (t₀ + δ * s)) 0 := by
        simpa [mul_comm] using
          ((((hasDerivAt_id (0 : ℝ)).const_mul δ).const_mul σ).smul_const
            (d (t₀ + δ * s))).const_add (c (t₀ + δ * s))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      rw [show !₂[0, s] + u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = !₂[u, s] by
        ext i; fin_cases i <;> simp, hf, comp_apply, hsq u hu.le]
      simp [P]
    have hfd : fderiv ℝ f !₂[0, s] (EuclideanSpace.single 0 1) = (δ * σ) • d (t₀ + δ * s) := by
      have hl : HasDerivAt (fun u : ℝ => !₂[0, s] + u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add !₂[0, s]
      have hF : HasFDerivAt f (fderiv ℝ f !₂[0, s])
          (!₂[0, s] + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        rw [zero_smul, add_zero]
        exact ((hfs !₂[0, s]).differentiableAt (by simp)).hasFDerivAt
      exact (hF.comp_hasDerivAt (0 : ℝ) hl).unique hline
    have hsrc' : γ (t₀ + δ * s) ∈ e.source := hm.2
    refine (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (x := x) hsrc').injective ?_
    have hc := congrArg Prod.snd (tangentCoord_tangentMap_symm_comp (I := 𝓡∂ 2) (x := x)
      (hfs !₂[0, s]) (hft !₂[0, s]) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    rw [hfd] at hc
    refine Eq.trans ?_ (hc.trans ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e
      (γ (t₀ + δ * s))).map_smul (δ * σ) (ν k (t₀ + δ * s))).symm)
    show _ = mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e ((e.symm ∘ f) !₂[0, s]) _
    rw [hpt]
    rfl
  · have hw : ∀ i, |w i| < 1 := fun i => by
      rw [← hpw]; fin_cases i
      exacts [hp 0, hp 1]
    obtain ⟨rfl, m, hm⟩ := hfar k' t ht (hwt ▸ (hball (hin w)).1.2.2.2.2.2)
    refine ⟨rfl, m, ?_⟩
    set t' := t - t₀ - m
    have hper : γ (t₀ + t') = (T.compPath k' t).proj.1 := by
      show (T.compPath k' (t₀ + t')).proj.1 = _
      rcases k' with i | i
      · rw [show t₀ + t' = t - m * 1 by simp [t']; ring]
        exact congrArg (fun z : FramedPoint F => z.proj.1)
          ((T.isTangleBand.loops.periodic i).sub_int_mul_eq m)
      · obtain rfl : m = 0 := by
          have h1 := abs_lt.1 hm
          have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1]
          have h3 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
          have := Int.cast_lt.1 h2
          have := Int.cast_lt.1 h3
          omega
        simp [t']
    have hv : dist !₂[0, t'] (0 : EuclideanSpace ℝ (Fin 2)) < η := by
      rw [dist_zero_right, show !₂[0, t'] = EuclideanSpace.single (1 : Fin 2) t' by
        ext i; fin_cases i <;> simp, PiLp.norm_single, Real.norm_eq_abs]
      exact hm.trans_le hη'η
    obtain ⟨hvU, -, hvsrc⟩ := hshort hv
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hvsrc
    have heq : squashPlane δ w = !₂[0, t'] := by
      refine hUinj (hball (hin w)).1.1 hvU ?_
      have h := congrArg e hwt
      rw [comp_apply, e.right_inv (interior_subset (hft w)), ← hper] at h
      rw [← show f w = P (squashPlane δ w) from rfl, h]
      simp [P, c, G, e, tangentCoord]
    rw [squashPlane_eq fun i => (hw i).le.trans (by norm_num)] at heq
    have h1 : δ * w 1 = t' := by simpa using congrArg (fun v => v 1) heq
    rw [← h1, abs_mul, abs_of_pos hδ.1]
    exact mul_lt_of_lt_one_right hδ.1 (hw 1)

end Canon.Skein.Tangle

end
