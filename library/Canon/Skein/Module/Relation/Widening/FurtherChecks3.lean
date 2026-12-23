import Canon.Skein.Module.Relation


noncomputable section

open Set Metric Topology unitInterval
open scoped Manifold ContDiff

namespace RelationFurtherChecks2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)]

theorem exists_mem_orientedCharts_range_subset [T2Space M] (o : ManifoldOrientation 𝓜 M)
    {W : Set M} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ β ∈ SkeinCube.orientedCharts o, range β ⊆ W := by
  classical
  obtain ⟨sb, hsb⟩ : ∃ sb : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      Canon.Skein.StandardBall.orientation = sb.orientation := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ := hne
  have h3 : Module.finrank ℝ E = 3 := Fact.out
  have hV := o.eventually_det_pos x₁
  have hS : (extChartAt 𝓜 x₁).target ∩ (extChartAt 𝓜 x₁).symm ⁻¹'
      ({y | ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun y →
        0 < b.det fun i ↦ mfderiv 𝓜 𝓘(ℝ, E) (extChartAt 𝓜 x₁) y (b' i)} ∩ W)
      ∈ 𝓝[range 𝓜] (extChartAt 𝓜 x₁ x₁) := by
    apply Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₁)
    apply mem_nhdsWithin_of_mem_nhds
    have hc : ContinuousAt (extChartAt 𝓜 x₁).symm (extChartAt 𝓜 x₁ x₁) :=
      continuousAt_extChartAt_symm x₁
    apply hc.preimage_mem_nhds
    rw [extChartAt_to_inv]
    exact Filter.inter_mem hV (hW.mem_nhds hx₁)
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.mp hS
  have hcl : extChartAt 𝓜 x₁ x₁ ∈ closure (interior (range 𝓜)) :=
    𝓜.range_subset_closure_interior (mem_range_self _)
  obtain ⟨w₀, hw₀O, hw₀I⟩ := mem_closure_iff.mp hcl O hO hxO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.inter isOpen_interior) w₀ ⟨hw₀O, hw₀I⟩
  have : Nonempty (Fin (Module.finrank ℝ E)) := by rw [h3]; infer_instance
  let b₁ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (Module.finBasis ℝ E).adjustToOrientation (o.toFun x₁)
  have hb₁ : b₁.orientation = o.toFun x₁ := Module.Basis.orientation_adjustToOrientation _ _
  let τ : Fin 3 ≃ Fin (Module.finrank ℝ E) := (finCongr h3).symm
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] E := (sb.equiv b₁ τ).toContinuousLinearEquiv
  have hL : ∀ i, L (sb i) = b₁ (τ i) := fun i => Module.Basis.equiv_apply _ _ _ _
  set ε : ℝ := r / (‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ + 1) with hε
  have hεpos : 0 < ε := by positivity
  let A : ℝ × ℝ × ℝ → E := fun p => w₀ + ε • L p
  have hAcont : Continuous A := by fun_prop
  let U : Set (ℝ × ℝ × ℝ) := A ⁻¹' ball w₀ r
  have hUopen : IsOpen U := isOpen_ball.preimage hAcont
  let T : ℝ × ℝ × ℝ → M := fun p => (extChartAt 𝓜 x₁).symm (A p)
  have hcube : ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 → v ∈ U := by
    intro v hv
    change w₀ + ε • L v ∈ ball w₀ r
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
    have h1 : ‖L v‖ ≤ ‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ * 1 :=
      ((L : (ℝ × ℝ × ℝ) →L[ℝ] E).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have h2 : ε * (‖(L : (ℝ × ℝ × ℝ) →L[ℝ] E)‖ + 1) = r := by
      rw [hε]; field_simp
    nlinarith [norm_nonneg (L : (ℝ × ℝ × ℝ) →L[ℝ] E), norm_nonneg (L v)]
  have hU : ∀ p ∈ U, A p ∈ (extChartAt 𝓜 x₁).target ∧ A p ∈ interior (range 𝓜) ∧
      (∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun (T p) →
        0 < b.det fun i ↦ mfderiv 𝓜 𝓘(ℝ, E) (extChartAt 𝓜 x₁) (T p) (b' i)) ∧ T p ∈ W := by
    intro p hp
    have h1 := hball hp
    have h2 := hOS ⟨h1.1, interior_subset h1.2⟩
    exact ⟨h2.1, h1.2, h2.2.1, h2.2.2⟩
  have hTsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓜 ∞ T U := by
    refine (contMDiffOn_extChartAt_symm x₁).comp (?_ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ A U)
      (fun p hp => (hU p hp).1)
    rw [contMDiffOn_iff_contDiffOn]
    fun_prop
  have hTinj : InjOn T U := by
    intro p hp p' hp' hpp'
    have h1 : A p = A p' := (extChartAt 𝓜 x₁).symm.injOn (hU p hp).1 (hU p' hp').1 hpp'
    have h2 : ε • L p = ε • L p' := add_left_cancel h1
    exact L.injective (smul_right_injective E hεpos.ne' h2)
  have hder : ∀ p ∈ U, ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E) = fderiv ℝ (fun y ↦ extChartAt 𝓜 (T p) (T y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          (o.toFun (T p)) := by
    intro p hp
    obtain ⟨hApt, hApi, hor, -⟩ := hU p hp
    set z := T p with hz
    have hzs : z ∈ (extChartAt 𝓜 x₁).source := (extChartAt 𝓜 x₁).map_target hApt
    have hzc : z ∈ (chartAt H x₁).source := by rwa [extChartAt_source] at hzs
    have : IsManifold 𝓜 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hmd : MDifferentiableAt 𝓜 𝓘(ℝ, E) (extChartAt 𝓜 x₁) z :=
      mdifferentiableAt_extChartAt hzc
    let D : E →L[ℝ] E := mfderiv 𝓜 𝓘(ℝ, E) (extChartAt 𝓜 x₁) z
    have hD : HasFDerivWithinAt (fun y => extChartAt 𝓜 x₁ ((extChartAt 𝓜 z).symm y)) D
        (range 𝓜) (extChartAt 𝓜 z z) := hmd.hasMFDerivAt.2
    let g : ℝ × ℝ × ℝ → E := fun y ↦ extChartAt 𝓜 z (T y)
    have hTp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓜 ∞ T p :=
      hTsmooth.contMDiffAt (hUopen.mem_nhds hp)
    have hgs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ g p :=
      ContMDiffAt.comp p (contMDiffAt_extChartAt (x := z)) hTp
    have hgd : DifferentiableAt ℝ g p :=
      (contMDiffAt_iff_contDiffAt.mp hgs).differentiableAt (by simp)
    have hG := hgd.hasFDerivAt
    have hcomp : HasFDerivAt ((fun y => extChartAt 𝓜 x₁ ((extChartAt 𝓜 z).symm y)) ∘ g)
        (D ∘L fderiv ℝ g p) p :=
      HasFDerivWithinAt.comp_hasFDerivAt p hD hG
        (Filter.Eventually.of_forall fun y => mem_range_self _)
    have heq : A =ᶠ[𝓝 p] (fun y => extChartAt 𝓜 x₁ ((extChartAt 𝓜 z).symm y)) ∘ g := by
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ U := hUopen.mem_nhds hp
      have h2 : ∀ᶠ y in 𝓝 p, T y ∈ (extChartAt 𝓜 z).source :=
        hTp.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z)
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [Function.comp_apply, g]
      rw [(extChartAt 𝓜 z).left_inv hy2]
      exact ((extChartAt 𝓜 x₁).right_inv (hU y hy1).1).symm
    have hA : HasFDerivAt A (ε • (L : (ℝ × ℝ × ℝ) →L[ℝ] E)) p :=
      ((L : (ℝ × ℝ × ℝ) →L[ℝ] E).hasFDerivAt.const_smul ε).const_add w₀
    have hDG : D ∘L fderiv ℝ g p = ε • (L : (ℝ × ℝ × ℝ) →L[ℝ] E) :=
      (hcomp.congr_of_eventuallyEq heq).unique hA
    have hDG' : ∀ v, D (fderiv ℝ g p v) = ε • L v := fun v => by
      have := congrArg (fun f : (ℝ × ℝ × ℝ) →L[ℝ] E => f v) hDG
      simpa using this
    have hGinj : Function.Injective (fderiv ℝ g p) := by
      intro v v' hvv'
      have h1 : ε • L v = ε • L v' := by rw [← hDG', ← hDG', hvv']
      exact L.injective (smul_right_injective E hεpos.ne' h1)
    have hfr : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by
      rw [h3]; simp
    let el : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E :=
      LinearMap.linearEquivOfInjective (fderiv ℝ g p : (ℝ × ℝ × ℝ) →ₗ[ℝ] E) hGinj hfr
    let e : (ℝ × ℝ × ℝ) ≃L[ℝ] E := el.toContinuousLinearEquiv
    have he : ∀ v, e v = fderiv ℝ g p v := fun v => rfl
    have hDsurj : Function.Surjective D := by
      intro w
      obtain ⟨v, hv⟩ := L.surjective (ε⁻¹ • w)
      refine ⟨fderiv ℝ g p v, ?_⟩
      rw [hDG', hv, smul_inv_smul₀ hεpos.ne']
    have hDinj : Function.Injective D :=
      (LinearMap.injective_iff_surjective (f := (D : E →ₗ[ℝ] E))).mpr hDsurj
    let Dl : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) ⟨hDinj, hDsurj⟩
    let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := (sb.map el).reindex τ
    have hb' : ∀ j, D (b' j) = ε • b₁ j := by
      intro j
      simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply]
      change D (fderiv ℝ g p (sb (τ.symm j))) = _
      rw [hDG', hL, Equiv.apply_symm_apply]
    have hb'or : b'.orientation = o.toFun z := by
      let c := b'.adjustToOrientation (o.toFun z)
      have hc : c.orientation = o.toFun z := Module.Basis.orientation_adjustToOrientation _ _
      have hpos := hor b₁ c hb₁ hc
      have h1 : (c.map Dl).orientation = b₁.orientation := by
        symm
        rw [Module.Basis.orientation_eq_iff_det_pos]
        exact hpos
      have h2 : (b'.map Dl).orientation = b₁.orientation := by
        symm
        rw [Module.Basis.orientation_eq_iff_det_pos]
        have : (⇑(b'.map Dl) : Fin (Module.finrank ℝ E) → E) = fun j => ε • b₁ j := by
          funext j
          rw [Module.Basis.map_apply]
          exact hb' j
        rw [this, AlternatingMap.map_smul_univ, Module.Basis.det_self]
        simp only [Finset.prod_const, smul_eq_mul, mul_one]
        positivity
      rw [Module.Basis.orientation_map] at h1 h2
      rw [hc] at h1
      exact (Orientation.map _ Dl).injective (h2.trans h1.symm)
    refine ⟨e, ?_, ?_⟩
    · exact ContinuousLinearMap.ext he
    · rw [hsb, ← hb'or, ← Module.Basis.orientation_map,
        ← Module.Basis.orientation_reindex]
      congr 1
      ext i
      simp only [b', τ, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_symm]
      rfl
  let β : C(SkeinCube, M) := ⟨fun q => T q.1,
    hTsmooth.continuousOn.comp_continuous continuous_subtype_val
      (fun q => hcube _ (SkeinCube.norm_le_one_of_mem_cube _ q.2))⟩
  refine ⟨β, ⟨‹T2Space M›, U, T, hUopen, ?_, hTsmooth, hTinj, hder, fun q => rfl⟩, ?_⟩
  · intro q
    exact hcube _ (SkeinCube.norm_le_one_of_mem_cube _ (SkeinCube.ofStandardBall q).2)
  · rintro _ ⟨q, rfl⟩
    exact (hU _ (hcube _ (SkeinCube.norm_le_one_of_mem_cube _ q.2))).2.2.2

theorem continuous_band : Continuous FramedLink.band := by
  unfold FramedLink.band
  exact Continuous.subtype_mk (by fun_prop) _

theorem exists_isUnionUnknot [T2Space M] [Nonempty M] (o : ManifoldOrientation 𝓜 M)
    (L : FramedLink M) : ∃ L' : FramedLink M, L.IsUnionUnknot o L' := by
  classical
  have hhalf : FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ =
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) :=
    Subtype.ext (by norm_num [FramedLink.band])
  have hband_le : ∀ s : I, ((FramedLink.band s : I) : ℝ) ≤ 3 / 4 := fun s => by
    show (1 + 2 * (s : ℝ)) / 4 ≤ 3 / 4
    linarith [s.2.2]
  have hband_inj : Function.Injective FramedLink.band := fun s t h => by
    have h' : (1 + 2 * (s : ℝ)) / 4 = (1 + 2 * (t : ℝ)) / 4 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)
  have hcubeabs : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
      (a, b, c) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    intro a b c ha hb hc
    rw [abs_le] at ha hb hc
    simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one]
    exact ⟨⟨ha.1, hb.1, hc.1⟩, ha.2, hb.2, hc.2⟩
  have hmem : ∀ q : Circle × I × I, (((q.2.1 : ℝ) / 2 + 1 / 8) * (q.1 : ℂ).re,
      ((q.2.1 : ℝ) / 2 + 1 / 8) * (q.1 : ℂ).im, ((q.2.2 : ℝ) - 1 / 2) / 2) ∈
        Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    rintro ⟨θ, t, u⟩
    have hre := (Complex.abs_re_le_norm (θ : ℂ)).trans (Circle.norm_coe θ).le
    have him := (Complex.abs_im_le_norm (θ : ℂ)).trans (Circle.norm_coe θ).le
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hr : 0 < (t : ℝ) / 2 + 1 / 8 := by linarith
    refine hcubeabs _ _ _ ?_ ?_ ?_
    · rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg (θ : ℂ).re]
    · rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg (θ : ℂ).im]
    · exact abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  obtain ⟨uk, huk⟩ : ∃ uk : C(Circle × I × I, SkeinCube), ∀ q, (uk q : ℝ × ℝ × ℝ) =
      (((q.2.1 : ℝ) / 2 + 1 / 8) * (q.1 : ℂ).re, ((q.2.1 : ℝ) / 2 + 1 / 8) * (q.1 : ℂ).im,
        ((q.2.2 : ℝ) - 1 / 2) / 2) :=
    ⟨⟨fun q => ⟨_, hmem q⟩, Continuous.subtype_mk (by fun_prop) _⟩, fun _ => rfl⟩
  have huk_inj : Function.Injective uk := by
    rintro ⟨θ, t, u⟩ ⟨θ', t', u'⟩ h
    have h' := congrArg Subtype.val h
    change (uk _ : ℝ × ℝ × ℝ) = (uk _ : ℝ × ℝ × ℝ) at h'
    rw [huk, huk] at h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have hn := Circle.normSq_coe θ
    have hn' := Circle.normSq_coe θ'
    rw [Complex.normSq_apply] at hn hn'
    have ht0 := t.2.1
    have ht0' := t'.2.1
    have hr : 0 < (t : ℝ) / 2 + 1 / 8 := by linarith
    have hr' : 0 < (t' : ℝ) / 2 + 1 / 8 := by linarith
    have e1 : ((t : ℝ) / 2 + 1 / 8) ^ 2 = (((t : ℝ) / 2 + 1 / 8) * (θ : ℂ).re) ^ 2 +
        (((t : ℝ) / 2 + 1 / 8) * (θ : ℂ).im) ^ 2 := by
      linear_combination (-((t : ℝ) / 2 + 1 / 8) ^ 2) * hn
    have e2 : ((t' : ℝ) / 2 + 1 / 8) ^ 2 = (((t' : ℝ) / 2 + 1 / 8) * (θ' : ℂ).re) ^ 2 +
        (((t' : ℝ) / 2 + 1 / 8) * (θ' : ℂ).im) ^ 2 := by
      linear_combination (-((t' : ℝ) / 2 + 1 / 8) ^ 2) * hn'
    have hsq : ((t : ℝ) / 2 + 1 / 8) ^ 2 = ((t' : ℝ) / 2 + 1 / 8) ^ 2 := by
      rw [e1, e2, h1, h2]
    have hrr : (t : ℝ) / 2 + 1 / 8 = (t' : ℝ) / 2 + 1 / 8 :=
      le_antisymm (by nlinarith) (by nlinarith)
    obtain rfl : t = t' := Subtype.ext (by linarith)
    obtain rfl : u = u' := Subtype.ext (by linarith)
    obtain rfl : θ = θ' := Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' h1)
      (mul_left_cancel₀ hr.ne' h2))
    rfl
  set S : Set M := ⋃ k : L.ι, range fun q : Circle × I × I =>
    L.toFun k (q.1, q.2.1, FramedLink.band q.2.2) with hS
  have hSc : IsCompact S := isCompact_iUnion fun k => isCompact_range (by
    have := continuous_band
    fun_prop)
  have hWne : Sᶜ.Nonempty := by
    by_cases hι : Nonempty L.ι
    · obtain ⟨k⟩ := hι
      refine ⟨L.toFun k ((1 : Circle), (0 : I), (1 : I)), ?_⟩
      simp only [hS, mem_compl_iff, mem_iUnion, mem_range, not_exists]
      intro k' q hq
      have hinj := L.injective (a₁ := (k', (q.1, q.2.1, FramedLink.band q.2.2)))
        (a₂ := (k, ((1 : Circle), (0 : I), (1 : I)))) hq
      have h : ((FramedLink.band q.2.2 : I) : ℝ) = ((1 : I) : ℝ) :=
        congrArg (fun p : L.ι × (Circle × I × I) => ((p.2.2.2 : I) : ℝ)) hinj
      have h1 : ((1 : I) : ℝ) = 1 := rfl
      linarith [hband_le q.2.2]
    · obtain ⟨x⟩ := ‹Nonempty M›
      refine ⟨x, ?_⟩
      simp only [hS, mem_compl_iff, mem_iUnion, not_exists]
      intro k
      exact (hι ⟨k⟩).elim
  obtain ⟨β, hβ, hβW⟩ :=
    exists_mem_orientedCharts_range_subset o hSc.isClosed.isOpen_compl hWne
  have hβinj : Function.Injective β := by
    obtain ⟨T', hT', hβT'⟩ := SkeinCube.isTameBall_of_mem_orientedCharts o hβ
    intro p q hpq
    rw [hβT', ContinuousMap.comp_apply, ContinuousMap.comp_apply] at hpq
    have h1 := hT'.injective hpq
    have h2 : (1 / 2 : ℝ) • p.1 = (1 / 2 : ℝ) • q.1 := congrArg Subtype.val h1
    exact Subtype.ext (smul_right_injective (ℝ × ℝ × ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) h2)
  obtain ⟨sh, hsh⟩ : ∃ sh : C(Circle × I × I, Circle × I × I),
      ∀ q, sh q = (q.1, q.2.1, FramedLink.band q.2.2) :=
    ⟨⟨fun q => (q.1, q.2.1, FramedLink.band q.2.2), by have := continuous_band; fun_prop⟩,
      fun _ => rfl⟩
  have hshS : ∀ k q, L.toFun k (sh q) ∈ S := fun k q =>
    mem_iUnion.2 ⟨k, q, by rw [hsh]⟩
  let F : Option L.ι → C(Circle × I × I, M) := fun j =>
    Option.elim j (β.comp uk) fun k => (L.toFun k).comp sh
  have hF : Function.Injective fun p : Option L.ι × (Circle × I × I) => F p.1 p.2 := by
    rintro ⟨_ | k, q⟩ ⟨_ | k', q'⟩ h
    · have h' : β (uk q) = β (uk q') := h
      rw [huk_inj (hβinj h')]
    · have h' : β (uk q) = L.toFun k' (sh q') := h
      exact ((hβW ⟨uk q, rfl⟩) (h' ▸ hshS k' q')).elim
    · have h' : L.toFun k (sh q) = β (uk q') := h
      exact ((hβW ⟨uk q', rfl⟩) (h' ▸ hshS k q)).elim
    · have h' : L.toFun k (sh q) = L.toFun k' (sh q') := h
      have hinj := L.injective (a₁ := (k, sh q)) (a₂ := (k', sh q')) h'
      simp only [Prod.mk.injEq, hsh] at hinj
      obtain ⟨rfl, h1, h2, h3⟩ := hinj
      have h3' := hband_inj h3
      obtain ⟨θ, t, u⟩ := q
      obtain ⟨θ', t', u'⟩ := q'
      simp only at h1 h2 h3'
      subst h1 h2 h3'
      rfl
  refine ⟨⟨Option L.ι, F, hF⟩, β, hβ, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun x hx hxL => hβW hx ?_
    obtain ⟨k, θ, s, rfl⟩ := hxL
    refine mem_iUnion.2 ⟨k, (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩
    show L.toFun k (θ, FramedLink.band s, FramedLink.band _) = _
    rw [hhalf]
  · ext x
    constructor
    · rintro ⟨_ | k, θ, s, rfl⟩
      · right
        refine ⟨uk (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩), ?_, rfl⟩
        have hq := huk (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)
        have hn := Circle.normSq_coe θ
        rw [Complex.normSq_apply] at hn
        have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl
        have hs0 := s.2.1
        have hs1 := s.2.2
        simp only [Kauffman.unknotRibbon, mem_ofPred_eq, hq, hb]
        have e : (((1 + 2 * (s : ℝ)) / 4 / 2 + 1 / 8) * (θ : ℂ).re) ^ 2 +
            (((1 + 2 * (s : ℝ)) / 4 / 2 + 1 / 8) * (θ : ℂ).im) ^ 2 =
              ((1 + 2 * (s : ℝ)) / 4 / 2 + 1 / 8) ^ 2 := by
          linear_combination ((1 + 2 * (s : ℝ)) / 4 / 2 + 1 / 8) ^ 2 * hn
        refine ⟨by norm_num, ?_, ?_⟩
        · rw [e]; nlinarith
        · rw [e]; nlinarith
      · left
        refine ⟨k, θ, s, ?_⟩
        show _ = L.toFun k (sh _)
        rw [hsh, hhalf]
    · rintro (⟨k, θ, s, rfl⟩ | ⟨p, hp, rfl⟩)
      · refine ⟨some k, θ, s, ?_⟩
        show L.toFun k (sh _) = _
        rw [hsh, hhalf]
      · obtain ⟨hz, h16, h14⟩ := hp
        set r := √(p.1.1 ^ 2 + p.1.2.1 ^ 2) with hr
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        have hr2 : r ^ 2 = p.1.1 ^ 2 + p.1.2.1 ^ 2 := Real.sq_sqrt (by positivity)
        have hrlo : 1 / 4 ≤ r := by nlinarith
        have hrhi : r ≤ 1 / 2 := by nlinarith
        have hrne : r ≠ 0 := by positivity
        let w : ℂ := ⟨p.1.1 / r, p.1.2.1 / r⟩
        have hw : ‖w‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, div_mul_div_comm, div_mul_div_comm,
            ← add_div, ← sq, ← sq, ← sq, ← hr2, div_self (pow_ne_zero 2 hrne),
            Real.sqrt_one]
        let θ : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
        let s : I := ⟨4 * r - 1, by linarith, by linarith⟩
        refine ⟨none, θ, s, ?_⟩
        show β (uk (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)) = β p
        congr 1
        apply Subtype.ext
        rw [huk]
        have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (4 * r - 1)) / 4 := rfl
        have hrr : (1 + 2 * (4 * r - 1)) / 4 / 2 + 1 / 8 = r := by ring
        have hθre : (θ : ℂ).re = p.1.1 / r := rfl
        have hθim : (θ : ℂ).im = p.1.2.1 / r := rfl
        simp only [hb, hrr, hθre, hθim]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact mul_div_cancel₀ _ hrne
        · exact mul_div_cancel₀ _ hrne
        · rw [hz]; norm_num

theorem forall_exists_isUnionUnknot_iff (o : ManifoldOrientation 𝓜 M) :
    (∀ L : FramedLink M, ∃ L' : FramedLink M, L.IsUnionUnknot o L') ↔
      T2Space M ∧ Nonempty M := by
  constructor
  · intro h
    obtain ⟨_, β, hβ, -, -⟩ := h (FramedLink.empty M)
    obtain ⟨hT2, -⟩ := hβ
    exact ⟨hT2, ⟨β SkeinCube.center⟩⟩
  · rintro ⟨h1, h2⟩ L
    exact exists_isUnionUnknot o L

end RelationFurtherChecks2
