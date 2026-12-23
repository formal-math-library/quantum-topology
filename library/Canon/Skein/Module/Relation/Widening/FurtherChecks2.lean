import Canon.Skein.Module.Relation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg


noncomputable section

section UnionUnknot

open Set Metric Topology unitInterval
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

theorem SkeinCube.exists_mem_orientedCharts_range_subset [T2Space M]
    (o : ManifoldOrientation IM M) {W : Set M} (hW : IsOpen W) {x₁ : M} (hx₁ : x₁ ∈ W) :
    ∃ β ∈ SkeinCube.orientedCharts o, range β ⊆ W := by
  classical
  obtain ⟨sb, hsb⟩ : ∃ sb : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      Canon.Skein.StandardBall.orientation = sb.orientation := ⟨_, rfl⟩
  have h3 : Module.finrank ℝ E = 3 := Fact.out
  have hV := o.eventually_det_pos x₁
  have hS : (extChartAt IM x₁).target ∩ (extChartAt IM x₁).symm ⁻¹'
      ({y | ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun y →
        0 < b.det fun i ↦ mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) y (b' i)} ∩ W)
      ∈ 𝓝[range IM] (extChartAt IM x₁ x₁) := by
    apply Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₁)
    apply mem_nhdsWithin_of_mem_nhds
    have hc : ContinuousAt (extChartAt IM x₁).symm (extChartAt IM x₁ x₁) :=
      continuousAt_extChartAt_symm x₁
    apply hc.preimage_mem_nhds
    rw [extChartAt_to_inv]
    exact Filter.inter_mem hV (hW.mem_nhds hx₁)
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.mp hS
  have hcl : extChartAt IM x₁ x₁ ∈ closure (interior (range IM)) :=
    IM.range_subset_closure_interior (mem_range_self _)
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
  let T : ℝ × ℝ × ℝ → M := fun p => (extChartAt IM x₁).symm (A p)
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
  have hU : ∀ p ∈ U, A p ∈ (extChartAt IM x₁).target ∧ A p ∈ interior (range IM) ∧
      ∀ b b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        b.orientation = o.toFun x₁ → b'.orientation = o.toFun (T p) →
        0 < b.det fun i ↦ mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) (T p) (b' i) := by
    intro p hp
    have h1 := hball hp
    have h2 := hOS ⟨h1.1, interior_subset h1.2⟩
    exact ⟨h2.1, h1.2, h2.2.1⟩
  have hUW : ∀ p ∈ U, T p ∈ W := fun p hp =>
    (hOS ⟨(hball hp).1, interior_subset (hball hp).2⟩).2.2
  have hTsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ T U := by
    refine (contMDiffOn_extChartAt_symm x₁).comp (?_ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ A U)
      (fun p hp => (hU p hp).1)
    rw [contMDiffOn_iff_contDiffOn]
    fun_prop
  have hTinj : InjOn T U := by
    intro p hp p' hp' hpp'
    have h1 : A p = A p' := (extChartAt IM x₁).symm.injOn (hU p hp).1 (hU p' hp').1 hpp'
    have h2 : ε • L p = ε • L p' := add_left_cancel h1
    exact L.injective (smul_right_injective E hεpos.ne' h2)
  have hder : ∀ p ∈ U, ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E) = fderiv ℝ (fun y ↦ extChartAt IM (T p) (T y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          (o.toFun (T p)) := by
    intro p hp
    obtain ⟨hApt, hApi, hor⟩ := hU p hp
    set z := T p with hz
    have hzs : z ∈ (extChartAt IM x₁).source := (extChartAt IM x₁).map_target hApt
    have hzc : z ∈ (chartAt H x₁).source := by rwa [extChartAt_source] at hzs
    have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hmd : MDifferentiableAt IM 𝓘(ℝ, E) (extChartAt IM x₁) z :=
      mdifferentiableAt_extChartAt hzc
    let D : E →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (extChartAt IM x₁) z
    have hD : HasFDerivWithinAt (fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) D
        (range IM) (extChartAt IM z z) := hmd.hasMFDerivAt.2
    let g : ℝ × ℝ × ℝ → E := fun y ↦ extChartAt IM z (T y)
    have hTp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) IM ∞ T p :=
      hTsmooth.contMDiffAt (hUopen.mem_nhds hp)
    have hgs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ g p :=
      ContMDiffAt.comp p (contMDiffAt_extChartAt (x := z)) hTp
    have hgd : DifferentiableAt ℝ g p :=
      (contMDiffAt_iff_contDiffAt.mp hgs).differentiableAt (by simp)
    have hG := hgd.hasFDerivAt
    have hcomp : HasFDerivAt ((fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) ∘ g)
        (D ∘L fderiv ℝ g p) p :=
      HasFDerivWithinAt.comp_hasFDerivAt p hD hG
        (Filter.Eventually.of_forall fun y => mem_range_self _)
    have heq : A =ᶠ[𝓝 p] (fun y => extChartAt IM x₁ ((extChartAt IM z).symm y)) ∘ g := by
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ U := hUopen.mem_nhds hp
      have h2 : ∀ᶠ y in 𝓝 p, T y ∈ (extChartAt IM z).source :=
        hTp.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z)
      filter_upwards [h1, h2] with y hy1 hy2
      simp only [Function.comp_apply, g]
      rw [(extChartAt IM z).left_inv hy2]
      exact ((extChartAt IM x₁).right_inv (hU y hy1).1).symm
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
    exact hUW _ (hcube _ (SkeinCube.norm_le_one_of_mem_cube _ q.2))

theorem FramedLink.exists_isUnionUnknot [T2Space M] [Nonempty M]
    (o : ManifoldOrientation IM M) (L : FramedLink M) :
    ∃ L' : FramedLink M, L.IsUnionUnknot o L' := by
  classical
  let g : Circle × I × I → Circle × I × I := fun x =>
    (x.1, x.2.1, ⟨1 / 4 + (x.2.2 : ℝ) / 2, by linarith [x.2.2.2.1], by linarith [x.2.2.2.2]⟩)
  have hg : Continuous g := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (Continuous.subtype_mk (by fun_prop) _))
  have hginj : Function.Injective g := by
    rintro ⟨θ, a, u⟩ ⟨θ', a', u'⟩ h
    have h1 : θ = θ' := congrArg Prod.fst h
    have h2 : a = a' := congrArg (fun x => x.2.1) h
    have h3 : 1 / 4 + (u : ℝ) / 2 = 1 / 4 + (u' : ℝ) / 2 :=
      congrArg (fun x : Circle × I × I => (x.2.2 : ℝ)) h
    have hu : u = u' := Subtype.ext (by linarith)
    rw [h1, h2, hu]
  have hgh : ∀ (θ : Circle) (a : I),
      g (θ, a, ⟨1 / 2, by norm_num, by norm_num⟩) = (θ, a, ⟨1 / 2, by norm_num, by norm_num⟩) :=
    fun θ a => Prod.ext rfl (Prod.ext rfl (Subtype.ext (by norm_num)))
  let K : Set M := ⋃ k, range fun x => L.toFun k (g x)
  have hKc : IsCompact K :=
    isCompact_iUnion fun k => isCompact_range ((L.toFun k).continuous.comp hg)
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ ∉ K := by
    rcases isEmpty_or_nonempty L.ι with hι | ⟨⟨k₀⟩⟩
    · obtain ⟨x⟩ := ‹Nonempty M›
      refine ⟨x, ?_⟩
      simp only [K, mem_iUnion, mem_range, not_exists]
      exact fun k => isEmptyElim k
    · refine ⟨L.toFun k₀ (1, 0, 0), ?_⟩
      simp only [K, mem_iUnion, mem_range, not_exists]
      intro k x hx
      have h := @L.injective (k, g x) (k₀, (1, 0, 0)) hx
      have h2 : 1 / 4 + (x.2.2 : ℝ) / 2 = ((0 : I) : ℝ) :=
        congrArg (fun p : L.ι × Circle × I × I => ((p.2.2.2 : I) : ℝ)) h
      rw [Set.Icc.coe_zero] at h2
      linarith [x.2.2.2.1]
  obtain ⟨β, hβ, hβW⟩ :=
    SkeinCube.exists_mem_orientedCharts_range_subset o hKc.isClosed.isOpen_compl hx₁
  have hβinj : Function.Injective β := by
    obtain ⟨T, hT, hTβ⟩ := SkeinCube.isTameBall_of_mem_orientedCharts o hβ
    intro p q hpq
    rw [hTβ] at hpq
    have h : SkeinCube.halfBall p = SkeinCube.halfBall q := hT.injective hpq
    have h' : (1 / 2 : ℝ) • p.1 = (1 / 2 : ℝ) • q.1 := congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h')
  have hn : ∀ θ : Circle, (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := fun θ => by
    have := Circle.normSq_coe θ
    rw [Complex.normSq_apply] at this
    nlinarith
  let c : Circle × I × I → SkeinCube := fun x =>
    ⟨((1 / 8 + (x.2.1 : ℝ) / 2) * (x.1 : ℂ).re, (1 / 8 + (x.2.1 : ℝ) / 2) * (x.1 : ℂ).im,
      ((x.2.2 : ℝ) - 1 / 2) / 2), by
      have e := hn x.1
      have hre : -1 ≤ (x.1 : ℂ).re ∧ (x.1 : ℂ).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have him : -1 ≤ (x.1 : ℂ).im ∧ (x.1 : ℂ).im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have a0 := x.2.1.2.1
      have a1 := x.2.1.2.2
      have u0 := x.2.2.2.1
      have u1 := x.2.2.2.2
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;>
        nlinarith [hre.1, hre.2, him.1, him.2]⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hcinj : Function.Injective c := by
    rintro ⟨θ, a, u⟩ ⟨θ', a', u'⟩ h
    have h1 : (1 / 8 + (a : ℝ) / 2) * (θ : ℂ).re = (1 / 8 + (a' : ℝ) / 2) * (θ' : ℂ).re :=
      congrArg (fun p : SkeinCube => p.1.1) h
    have h2 : (1 / 8 + (a : ℝ) / 2) * (θ : ℂ).im = (1 / 8 + (a' : ℝ) / 2) * (θ' : ℂ).im :=
      congrArg (fun p : SkeinCube => p.1.2.1) h
    have h3 : ((u : ℝ) - 1 / 2) / 2 = ((u' : ℝ) - 1 / 2) / 2 :=
      congrArg (fun p : SkeinCube => p.1.2.2) h
    have hu : u = u' := Subtype.ext (by linarith)
    have hsq : (1 / 8 + (a : ℝ) / 2) ^ 2 = (1 / 8 + (a' : ℝ) / 2) ^ 2 := by
      calc (1 / 8 + (a : ℝ) / 2) ^ 2
          = ((1 / 8 + (a : ℝ) / 2) * (θ : ℂ).re) ^ 2 +
            ((1 / 8 + (a : ℝ) / 2) * (θ : ℂ).im) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, hn θ, mul_one]
        _ = ((1 / 8 + (a' : ℝ) / 2) * (θ' : ℂ).re) ^ 2 +
            ((1 / 8 + (a' : ℝ) / 2) * (θ' : ℂ).im) ^ 2 := by rw [h1, h2]
        _ = (1 / 8 + (a' : ℝ) / 2) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, hn θ', mul_one]
    have hr : (1 / 8 + (a : ℝ) / 2) = 1 / 8 + (a' : ℝ) / 2 :=
      (pow_left_inj₀ (by linarith [a.2.1]) (by linarith [a'.2.1]) two_ne_zero).1 hsq
    have ha : a = a' := Subtype.ext (by linarith)
    have hr0 : (1 / 8 + (a : ℝ) / 2) ≠ 0 := by linarith [a.2.1]
    rw [← hr] at h1 h2
    have hθ : θ = θ' := Circle.ext (Complex.ext (mul_left_cancel₀ hr0 h1) (mul_left_cancel₀ hr0 h2))
    rw [hθ, ha, hu]
  have hcu : ∀ (θ : Circle) (s : I),
      c (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ Kauffman.unknotRibbon := by
    intro θ s
    have hb : ((FramedLink.band s : I) : ℝ) = (1 + 2 * (s : ℝ)) / 4 := rfl
    have e := hn θ
    have s0 := s.2.1
    have s1 := s.2.2
    refine ⟨?_, ?_, ?_⟩
    · show ((1 / 2 : ℝ) - 1 / 2) / 2 = 0
      norm_num
    · show 1 / 16 ≤ ((1 / 8 + ((FramedLink.band s : I) : ℝ) / 2) * (θ : ℂ).re) ^ 2 +
        ((1 / 8 + ((FramedLink.band s : I) : ℝ) / 2) * (θ : ℂ).im) ^ 2
      rw [mul_pow, mul_pow, ← mul_add, e, mul_one, hb]
      nlinarith
    · show ((1 / 8 + ((FramedLink.band s : I) : ℝ) / 2) * (θ : ℂ).re) ^ 2 +
        ((1 / 8 + ((FramedLink.band s : I) : ℝ) / 2) * (θ : ℂ).im) ^ 2 ≤ 1 / 4
      rw [mul_pow, mul_pow, ← mul_add, e, mul_one, hb]
      nlinarith
  have hcs : ∀ p ∈ Kauffman.unknotRibbon, ∃ (θ : Circle) (s : I),
      c (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) = p := by
    rintro p ⟨hz0, h1, h2⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨p.1.1, p.1.2.1⟩ := ⟨_, rfl⟩
    have hzn : ‖z‖ ^ 2 = p.1.1 ^ 2 + p.1.2.1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      ring
    have hρ0 := norm_nonneg z
    have hρ1 : 1 / 4 ≤ ‖z‖ := by nlinarith
    have hρ2 : ‖z‖ ≤ 1 / 2 := by nlinarith
    refine ⟨Circle.exp (Complex.arg z), ⟨4 * ‖z‖ - 1, by linarith, by linarith⟩, ?_⟩
    have hr : (1 / 8 : ℝ) + ((1 + 2 * (4 * ‖z‖ - 1)) / 4) / 2 = ‖z‖ := by ring
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show ((1 / 8 : ℝ) + ((1 + 2 * (4 * ‖z‖ - 1)) / 4) / 2) *
        (Complex.exp (↑(Complex.arg z) * Complex.I)).re = p.1.1
      rw [Complex.exp_ofReal_mul_I_re, hr, Complex.norm_mul_cos_arg, hz]
    · show ((1 / 8 : ℝ) + ((1 + 2 * (4 * ‖z‖ - 1)) / 4) / 2) *
        (Complex.exp (↑(Complex.arg z) * Complex.I)).im = p.1.2.1
      rw [Complex.exp_ofReal_mul_I_im, hr, Complex.norm_mul_sin_arg, hz]
    · show ((1 / 2 : ℝ) - 1 / 2) / 2 = p.1.2.2
      rw [hz0]
      norm_num
  refine ⟨{ ι := L.ι ⊕ Unit
            toFun := Sum.elim (fun k => (L.toFun k).comp ⟨g, hg⟩) fun _ => β.comp ⟨c, hc⟩
            injective := ?_ }, β, hβ, ?_, ?_⟩
  · rintro ⟨k | ⟨⟩, x⟩ ⟨k' | ⟨⟩, y⟩ h
    · have h' : L.toFun k (g x) = L.toFun k' (g y) := h
      have h'' := @L.injective (k, g x) (k', g y) h'
      rw [Prod.mk.injEq] at h''
      rw [h''.1, hginj h''.2]
    · have h' : L.toFun k (g x) = β (c y) := h
      exact (hβW (⟨c y, h'.symm⟩ : L.toFun k (g x) ∈ range β) (mem_iUnion.2 ⟨k, x, rfl⟩)).elim
    · have h' : β (c x) = L.toFun k' (g y) := h
      exact (hβW (⟨c x, h'⟩ : L.toFun k' (g y) ∈ range β) (mem_iUnion.2 ⟨k', y, rfl⟩)).elim
    · have h' : β (c x) = β (c y) := h
      rw [hcinj (hβinj h')]
  · refine Set.disjoint_left.2 fun x hx hxL => hβW hx ?_
    obtain ⟨k, θ, s, rfl⟩ := hxL
    exact mem_iUnion.2 ⟨k, (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩),
      congrArg (L.toFun k) (hgh θ (FramedLink.band s))⟩
  · ext x
    simp only [FramedLink.ribbon, mem_ofPred_eq, mem_union, mem_image]
    constructor
    · rintro ⟨k | ⟨⟩, θ, s, rfl⟩
      · exact Or.inl ⟨k, θ, s, (congrArg (L.toFun k) (hgh θ (FramedLink.band s))).symm⟩
      · exact Or.inr ⟨c (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩), hcu θ s, rfl⟩
    · rintro (⟨k, θ, s, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨Sum.inl k, θ, s, congrArg (L.toFun k) (hgh θ (FramedLink.band s))⟩
      · obtain ⟨θ, s, hθs⟩ := hcs p hp
        exact ⟨Sum.inr (), θ, s, congrArg β hθs⟩

end UnionUnknot
