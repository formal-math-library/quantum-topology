import Canon.Skein.SolidTorus.Smooth
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

open Set
open scoped Manifold ContDiff

namespace SolidTorusSmoothSanity

/-- The open annulus is a smooth surface on `OpenAnnulus.model`. -/
theorem isManifold_openAnnulus :
    IsManifold OpenAnnulus.model ∞ (Circle × Ioo (-1 : ℝ) 1) := inferInstance

/-- The open annulus is second countable. -/
theorem secondCountable_openAnnulus : SecondCountableTopology (Circle × Ioo (-1 : ℝ) 1) :=
  inferInstance

/-- The open solid torus `(S¹ × (-1,1)) × (-1,1)` is a smooth 3-manifold on the product model. -/
theorem isManifold_openSolidTorus :
    IsManifold (OpenAnnulus.model.prod 𝓘(ℝ, ℝ)) ∞
      ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) := inferInstance

/-- The model space of the open annulus has dimension `2`, read from the instance. -/
theorem finrank_openAnnulus : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := Fact.out

/-- The model space of the open annulus does not have dimension `3`: the surface hypothesis is not
met by accident of a wrong count. -/
theorem finrank_openAnnulus_ne_three : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) ≠ 3 := by
  rw [finrank_openAnnulus]; norm_num

/-- The model space of the open solid torus has dimension `3`, through
`fact_finrank_openThickening` applied to `fact_finrank_openAnnulus`. -/
theorem finrank_openSolidTorus :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := Fact.out

/-- `S¹ × S²` is a smooth 3-manifold on `CircleTimesSphere.model`. -/
theorem isManifold_circleTimesSphere :
    IsManifold CircleTimesSphere.model ∞
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance

/-- `S¹ × S²` is second countable. -/
theorem secondCountable_circleTimesSphere :
    SecondCountableTopology (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  inferInstance

/-- `S¹ × S²` is compact. -/
theorem compactSpace_circleTimesSphere :
    CompactSpace (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance

/-- The model space of `S¹ × S²` has dimension `3`, read from the instance. -/
theorem finrank_circleTimesSphere :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := Fact.out

/-- The model space of `S¹ × S²` does not have dimension `2` or `4`. -/
theorem finrank_circleTimesSphere_ne :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≠ 2 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≠ 4 := by
  rw [finrank_circleTimesSphere]; norm_num

/-- The ambient space of `S²` has dimension `3`. -/
theorem finrank_ambient_sphere : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
  (Fact.out : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)

namespace OpenSolidTorus

open scoped Topology

/-- The manifold derivative of a map from a vector space, as the derivative of the map read in
the chart at the image point. -/
lemma mfderiv_eq_fderiv_chart {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : E' → M) (p : E') (hf : MDifferentiableAt 𝓘(ℝ, E') I f p) :
    mfderiv 𝓘(ℝ, E') I f p = fderiv ℝ (fun q => extChartAt I (f p) (f q)) p := by
  rw [hf.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- identification `ℝ¹ ≃ ℝ` -/
noncomputable def kap : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- the curve `exp` read in the chart at `x` -/
noncomputable def gam (x : Circle) (s : ℝ) : ℝ := kap (extChartAt (𝓡 1) x (Circle.exp s))

/-- its derivative -/
noncomputable def g (x : Circle) (t : ℝ) : ℝ := deriv (gam x) t

lemma isOpen_src (x : Circle) :
    IsOpen (Circle.exp ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :=
  (chartAt (EuclideanSpace ℝ (Fin 1)) x).open_source.preimage Circle.exp.continuous

lemma contDiffOn_gam (x : Circle) :
    ContDiffOn ℝ ∞ (gam x) (Circle.exp ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) := by
  have h1 : ContMDiffOn (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (extChartAt (𝓡 1) x)
      (chartAt (EuclideanSpace ℝ (Fin 1)) x).source := contMDiffOn_extChartAt
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp
      (Circle.exp ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :=
    contMDiff_circleExp.contMDiffOn
  have h3 := h1.comp h2 (fun t ht => ht)
  have h4 : ContDiffOn ℝ ∞ ((extChartAt (𝓡 1) x) ∘ Circle.exp)
      (Circle.exp ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :=
    contMDiffOn_iff_contDiffOn.1 h3
  exact kap.contDiff.comp_contDiffOn h4

lemma hasDerivAt_gam (x : Circle) (t : ℝ)
    (h : Circle.exp t ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :
    HasDerivAt (gam x) (g x t) t := by
  have h1 : ContDiffAt ℝ ∞ (gam x) t :=
    (contDiffOn_gam x).contDiffAt ((isOpen_src x).mem_nhds h)
  exact (h1.differentiableAt (by simp)).hasDerivAt

lemma continuousAt_g (x : Circle) (t : ℝ)
    (h : Circle.exp t ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :
    ContinuousAt (g x) t := by
  have h1 : ContinuousOn (deriv (gam x))
      (Circle.exp ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 1)) x).source) :=
    (contDiffOn_gam x).continuousOn_deriv_of_isOpen (isOpen_src x) (by simp)
  exact h1.continuousAt ((isOpen_src x).mem_nhds h)

lemma gam_periodic (x : Circle) (m : ℤ) (s : ℝ) : gam x (s + m * (2 * Real.pi)) = gam x s := by
  unfold gam
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

lemma g_periodic (x : Circle) (m : ℤ) (t : ℝ) : g x (t + m * (2 * Real.pi)) = g x t := by
  unfold g
  rw [← deriv_comp_add_const]
  congr 1
  funext s
  exact gam_periodic x m s

/-- The derivative of `t ↦ exp (i t)`. -/
lemma hasDerivAt_cexp (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
    (Complex.exp (t * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact h1.cexp

/-- The inclusion `Circle → ℂ` is differentiable. -/
lemma mdiff_val (x : Circle) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x := by
  have := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Metric.sphere (0 : ℂ) 1 => (z : ℂ)) :=
    contMDiff_coe_sphere
  exact (h x).mdifferentiableAt (by simp)

/-- The curve `exp`, read in the chart at `exp t`, has nonzero derivative at `t`. -/
lemma g_ne_zero (t : ℝ) : g (Circle.exp t) t ≠ 0 := by
  intro h0
  have hsrc : Circle.exp t ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (Circle.exp t)).source :=
    mem_chart_source _ _
  have hgam := hasDerivAt_gam (Circle.exp t) t hsrc
  rw [h0] at hgam
  have hc : HasDerivAt (fun s => extChartAt (𝓡 1) (Circle.exp t) (Circle.exp s)) 0 t := by
    have := (kap.symm.hasFDerivAt (x := gam (Circle.exp t) t)).comp_hasDerivAt t hgam
    simpa [gam, Function.comp_def] using this
  have hc' : fderiv ℝ (fun s => extChartAt (𝓡 1) (Circle.exp t) (Circle.exp s)) t = 0 := by
    rw [hc.hasFDerivAt.fderiv]
    ext
    simp
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := ∞) t).mdifferentiableAt (by simp)
  have hval := mdiff_val (Circle.exp t)
  have hcomp := mfderiv_comp t hval hexp
  rw [mfderiv_eq_fderiv] at hcomp
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t = 0 := by
    rw [mfderiv_eq_fderiv_chart _ _ hexp]
    exact hc'
  have h2 : fderiv ℝ ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t = 0 := by
    rw [hcomp, h1]
    exact ContinuousLinearMap.comp_zero _
  have h3 := (hasDerivAt_cexp t).hasFDerivAt.fderiv
  have h4 : ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) =
      (fun s : ℝ => Complex.exp (s * Complex.I)) := by
    funext s; simp
  rw [h4, h3] at h2
  have h5 := congrArg (fun (L : ℝ →L[ℝ] ℂ) => L 1) h2
  simp at h5

/-- Near `x`, the derivative of `exp` read in the chart at `x` keeps the sign it has at `arg x`. -/
lemma g_sign (x : Circle) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ, Circle.exp t = y → 0 < g x t * g x (Complex.arg x) := by
  set t₀ := Complex.arg (x : ℂ) with ht₀
  have hx : Circle.exp t₀ = x := Circle.exp_arg x
  have hsrc : Circle.exp t₀ ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x).source := by
    rw [hx]; exact mem_chart_source _ _
  have hne : g x t₀ ≠ 0 := by
    have := g_ne_zero t₀
    rwa [hx] at this
  have hcont : ContinuousAt (fun t => g x t * g x t₀) t₀ :=
    (continuousAt_g x t₀ hsrc).mul continuousAt_const
  have hpos : 0 < g x t₀ * g x t₀ := mul_self_pos.2 hne
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < g x t * g x t₀ := hcont.eventually (lt_mem_nhds hpos)
  have hmap : Filter.map Circle.exp (𝓝 t₀) = 𝓝 x := by
    rw [isLocalHomeomorph_circleExp.map_nhds_eq t₀, hx]
  rw [← hmap, Filter.eventually_map]
  filter_upwards [hev] with t' ht' t ht
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
  rw [hm, g_periodic]
  exact ht'

/-- `t` as a point of `(-1, 1)`, when it is one (and `0` otherwise). -/
noncomputable def clamp (t : ℝ) : Ioo (-1 : ℝ) 1 :=
  if h : t ∈ Ioo (-1 : ℝ) 1 then ⟨t, h⟩ else ⟨0, by norm_num⟩

lemma clamp_val {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 1) : (clamp t : ℝ) = t := by
  simp [clamp, h]

/-- The charts of the interval are defined everywhere. -/
lemma chartAt_Ioo_source (x : Ioo (-1 : ℝ) 1) : (chartAt ℝ x).source = univ := by
  change ((chartAt ℝ (x : ℝ)).subtypeRestr (s := OpenInterval.opens (-1) 1) ⟨x⟩).source = univ
  simp [chartAt_self_eq]

/-- A smooth function with values in `(-1, 1)` is smooth as a map into the manifold `(-1, 1)`. -/
lemma contMDiffOn_clamp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E' → ℝ)
    (s : Set E') (hf : ContDiffOn ℝ ∞ f s) (hs : ∀ p ∈ s, f p ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ (fun p => clamp (f p)) s := by
  intro p hp
  have := (ContMDiffWithinAt.subtypeVal_comp_iff (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, ℝ))
    (OpenInterval.opens (-1) 1) (fun p => clamp (f p)) s p).1
  apply this
  have h2 : ContMDiffWithinAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ f s p := (hf p hp).contMDiffWithinAt
  refine h2.congr (fun q hq => ?_) ?_
  · exact clamp_val (hs q hq)
  · exact clamp_val (hs p hp)

abbrev E3 : Type := ℝ × ℝ × ℝ
abbrev EM : Type := (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ
abbrev HM : Type := ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) ℝ
abbrev MM : Type := (Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1
noncomputable abbrev IM : ModelWithCorners ℝ EM HM :=
  OpenAnnulus.model.prod 𝓘(ℝ, ℝ)

/-- The parametrisation `(a, b, c) ↦ ((exp (i a), b / 2), c / 2)`. -/
noncomputable def T (p : E3) : MM := ((Circle.exp p.1, clamp (p.2.1 / 2)), clamp (p.2.2 / 2))

/-- `T` read in the chart at `x`. -/
lemma extChartAt_T (x : MM) (q : E3) : extChartAt IM x (T q) =
    ((extChartAt (𝓡 1) x.1.1 (Circle.exp q.1), (clamp (q.2.1 / 2) : ℝ)), (clamp (q.2.2 / 2) : ℝ)) :=
  rfl

/-- The chart at `x` is defined at `y` as soon as the chart of the circle at `x.1.1` is defined
at `y.1.1`. -/
lemma mem_chart_source_iff (x y : MM) : y ∈ (chartAt HM x).source ↔
    y.1.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x.1.1).source := by
  simp [prodChartedSpace_chartAt, chartAt_Ioo_source]

/-- The open set on which `T` is smooth. -/
def V : Set E3 := {p | p.2.1 ∈ Ioo (-2 : ℝ) 2 ∧ p.2.2 ∈ Ioo (-2 : ℝ) 2}

lemma isOpen_V : IsOpen V := by
  apply IsOpen.inter
  · exact isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  · exact isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)

lemma contMDiffOn_T : ContMDiffOn 𝓘(ℝ, E3) IM ∞ T V := by
  have h1 : ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ (fun p : E3 => Circle.exp p.1) V :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p : E3 => clamp (p.2.1 / 2)) V :=
    contMDiffOn_clamp _ _ (by fun_prop) (fun p hp => by
      have := hp.1; simp only [mem_Ioo] at this ⊢; constructor <;> linarith)
  have h3 : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun p : E3 => clamp (p.2.2 / 2)) V :=
    contMDiffOn_clamp _ _ (by fun_prop) (fun p hp => by
      have := hp.2; simp only [mem_Ioo] at this ⊢; constructor <;> linarith)
  exact (h1.prodMk h2).prodMk h3

/-- the model isomorphism -/
noncomputable def Lm : EM ≃L[ℝ] E3 :=
  ((kap.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)

lemma Lm_symm_apply (a b c : ℝ) : Lm.symm (a, b, c) = ((kap.symm a, b), c) := rfl

/-- diagonal map -/
noncomputable def diag (α β γ : ℝ) : E3 →L[ℝ] E3 :=
  (α • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((β • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (γ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

lemma diag_apply (α β γ : ℝ) (p : E3) : diag α β γ p = (α * p.1, β * p.2.1, γ * p.2.2) := rfl

lemma det_diag (α β γ : ℝ) : LinearMap.det (diag α β γ : E3 →ₗ[ℝ] E3) = α * β * γ := by
  have : (diag α β γ : E3 →ₗ[ℝ] E3) = LinearMap.prodMap (α • LinearMap.id)
      (LinearMap.prodMap (β • LinearMap.id) (γ • LinearMap.id)) := by
    ext <;> simp [diag]
  rw [this, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_ring, LinearMap.det_ring,
    LinearMap.det_ring]
  simp
  ring

/-- The derivative of `T` read in the chart at `x`. -/
lemma hasFDerivAt_chart_T (x : MM) (p : E3) (hp : p ∈ V)
    (hx : Circle.exp p.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x.1.1).source) :
    HasFDerivAt (fun q => extChartAt IM x (T q))
      ((Lm.symm : E3 →L[ℝ] EM).comp (diag (g x.1.1 p.1) (1 / 2) (1 / 2))) p := by
  have h1 : HasFDerivAt (fun q : E3 => ((gam x.1.1 q.1, q.2.1 / 2, q.2.2 / 2) : E3))
      (diag (g x.1.1 p.1) (1 / 2) (1 / 2)) p := by
    have ha : HasFDerivAt (fun q : E3 => gam x.1.1 q.1)
        (g x.1.1 p.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
      refine ((hasDerivAt_gam x.1.1 p.1 hx).hasFDerivAt.comp p
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv ?_
      ext <;> simp [mul_comm]
    have hb : HasFDerivAt (fun q : E3 => q.2.1 / 2)
        ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
      have := ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)
      convert this using 1
      funext q
      simp
      ring
    have hc : HasFDerivAt (fun q : E3 => q.2.2 / 2)
        ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
      have := ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)
      convert this using 1
      funext q
      simp
      ring
    exact ha.prodMk (hb.prodMk hc)
  have h2 : HasFDerivAt (fun q : E3 => Lm.symm ((gam x.1.1 q.1, q.2.1 / 2, q.2.2 / 2) : E3))
      ((Lm.symm : E3 →L[ℝ] EM).comp (diag (g x.1.1 p.1) (1 / 2) (1 / 2))) p :=
    Lm.symm.hasFDerivAt.comp p h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_V.mem_nhds hp] with q hq
  have hq1 : q.2.1 / 2 ∈ Ioo (-1 : ℝ) 1 := by
    have := hq.1; simp only [mem_Ioo] at this ⊢; constructor <;> linarith
  have hq2 : q.2.2 / 2 ∈ Ioo (-1 : ℝ) 1 := by
    have := hq.2; simp only [mem_Ioo] at this ⊢; constructor <;> linarith
  rw [extChartAt_T, Lm_symm_apply, clamp_val hq1, clamp_val hq2]
  simp [gam]

/-- derivative of the chart at `x`, at the point `y` -/
noncomputable def chartDeriv (x y : MM) : EM →L[ℝ] EM :=
  mfderiv IM 𝓘(ℝ, EM) (extChartAt IM x) y

/-- The chain rule for the chart at `x` after `T`, at a point `p` with `T p = y`. -/
lemma chain (x y : MM) (p : E3) (hp : p ∈ V) (hy : T p = y)
    (hx : y ∈ (chartAt HM x).source) :
    (chartDeriv x y).comp
      ((Lm.symm : E3 →L[ℝ] EM).comp (diag (g y.1.1 p.1) (1 / 2) (1 / 2)))
      = (Lm.symm : E3 →L[ℝ] EM).comp (diag (g x.1.1 p.1) (1 / 2) (1 / 2)) := by
  subst hy
  have hT : MDifferentiableAt 𝓘(ℝ, E3) IM T p :=
    (contMDiffOn_T.contMDiffAt (isOpen_V.mem_nhds hp)).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt IM 𝓘(ℝ, EM) (extChartAt IM x) (T p) :=
    mdifferentiableAt_extChartAt hx
  have hcomp := mfderiv_comp p hchart hT
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv_chart _ _ hT] at hcomp
  rw [(hasFDerivAt_chart_T (T p) p hp (mem_chart_source _ _)).fderiv] at hcomp
  have h2 := (hasFDerivAt_chart_T x p hp ((mem_chart_source_iff x (T p)).1 hx)).fderiv
  exact hcomp.symm.trans h2

/-- The determinant of the derivative at `y = T p` of the chart at `x`. -/
lemma det_chart (x y : MM) (p : E3) (hp : p ∈ V) (hy : T p = y)
    (hx : y ∈ (chartAt HM x).source) :
    LinearMap.det (chartDeriv x y : EM →ₗ[ℝ] EM) * g y.1.1 p.1 = g x.1.1 p.1 := by
  have h := chain x y p hp hy hx
  have h2 : ((Lm.toLinearEquiv : EM →ₗ[ℝ] E3) ∘ₗ (chartDeriv x y : EM →ₗ[ℝ] EM) ∘ₗ
      (Lm.toLinearEquiv.symm : E3 →ₗ[ℝ] EM)) ∘ₗ (diag (g y.1.1 p.1) (1 / 2) (1 / 2) : E3 →ₗ[ℝ] E3)
      = (diag (g x.1.1 p.1) (1 / 2) (1 / 2) : E3 →ₗ[ℝ] E3) := by
    apply LinearMap.ext
    intro v
    have := congrArg (fun (F : E3 →L[ℝ] EM) => Lm (F v)) h
    simpa using this
  have h3 := congrArg LinearMap.det h2
  rw [LinearMap.det_comp, LinearMap.det_conj, det_diag, det_diag] at h3
  linarith

lemma finrank_EM : Module.finrank ℝ EM = 3 := Fact.out

/-- reference orientation on `EM` indexed by `Fin 3` -/
noncomputable def o1 : Orientation ℝ EM (Fin 3) :=
  Orientation.map (Fin 3) Lm.symm.toLinearEquiv Canon.Skein.StandardBall.orientation

/-- reference orientation on `EM` -/
noncomputable def o0 : Orientation ℝ EM (Fin (Module.finrank ℝ EM)) :=
  (Orientation.reindex ℝ EM (finCongr finrank_EM)).symm o1

/-- the sign function -/
noncomputable def delta (m : MM) : ℝ := g m.1.1 (Complex.arg (m.1.1 : ℂ))

lemma delta_ne_zero (m : MM) : delta m ≠ 0 := by
  have := g_ne_zero (Complex.arg (m.1.1 : ℂ))
  rwa [Circle.exp_arg] at this

/-- the orientation -/
noncomputable def ofun (m : MM) : Orientation ℝ EM (Fin (Module.finrank ℝ EM)) :=
  if 0 < delta m then o0 else -o0

/-- Two bases whose orientations are `± o` according to the signs of `dx` and `dy`: the sign of
their determinant is that of `dx * dy`. -/
lemma orient_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (o : Orientation ℝ EM ι)
    (b b' : Module.Basis ι ℝ EM) (dx dy : ℝ) (hx : dx ≠ 0) (hy : dy ≠ 0)
    (hb : b.orientation = if 0 < dx then o else -o)
    (hb' : b'.orientation = if 0 < dy then o else -o) :
    0 < b.det b' * dx * dy := by
  have hne : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  have hiff := b.orientation_eq_iff_det_pos b'
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [if_neg (not_lt.2 hx'.le)] at hb
    rw [if_neg (not_lt.2 hy'.le)] at hb'
    have h1 : 0 < b.det b' := hiff.1 (hb.trans hb'.symm)
    have h2 : 0 < dx * dy := mul_pos_of_neg_of_neg hx' hy'
    have := mul_pos h1 h2
    linarith
  · rw [if_neg (not_lt.2 hx'.le)] at hb
    rw [if_pos hy'] at hb'
    have h1 : ¬ (0 < b.det b') := fun h => by
      have := hiff.2 h
      rw [hb, hb'] at this
      exact (Module.Ray.ne_neg_self o) this.symm
    have h2 : b.det b' < 0 := lt_of_le_of_ne (not_lt.1 h1) hne
    have h3 : 0 < b.det b' * dx := mul_pos_of_neg_of_neg h2 hx'
    exact mul_pos h3 hy'
  · rw [if_pos hx'] at hb
    rw [if_neg (not_lt.2 hy'.le)] at hb'
    have h1 : ¬ (0 < b.det b') := fun h => by
      have := hiff.2 h
      rw [hb, hb'] at this
      exact (Module.Ray.ne_neg_self o) this
    have h2 : b.det b' < 0 := lt_of_le_of_ne (not_lt.1 h1) hne
    have h3 : 0 < b.det b' * dy := mul_pos_of_neg_of_neg h2 hy'
    have := mul_pos h3 hx'
    linarith
  · rw [if_pos hx'] at hb
    rw [if_pos hy'] at hb'
    have h1 : 0 < b.det b' := hiff.1 (hb.trans hb'.symm)
    exact mul_pos (mul_pos h1 hx') hy'

/-- A point of `V` above `y`. -/
lemma T_section (y : MM) :
    ((Complex.arg (y.1.1 : ℂ), 2 * (y.1.2 : ℝ), 2 * (y.2 : ℝ)) : E3) ∈ V ∧
    T (Complex.arg (y.1.1 : ℂ), 2 * (y.1.2 : ℝ), 2 * (y.2 : ℝ)) = y := by
  have h1 := y.1.2.2
  have h2 := y.2.2
  simp only [mem_Ioo] at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mem_Ioo]; constructor <;> linarith
  · simp only [mem_Ioo]; constructor <;> linarith
  · unfold T
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact Circle.exp_arg _
    · apply Subtype.ext
      rw [clamp_val]
      · simp
      · simp only [mem_Ioo]; constructor <;> linarith
    · apply Subtype.ext
      rw [clamp_val]
      · simp
      · simp only [mem_Ioo]; constructor <;> linarith

/-- `ofun` is locally constant when read in the charts. -/
lemma orient_evt (x : MM) : ∀ᶠ y in 𝓝 x,
    ∀ b b' : Module.Basis (Fin (Module.finrank ℝ EM)) ℝ EM,
    b.orientation = ofun x → b'.orientation = ofun y →
      0 < b.det fun i ↦ mfderiv IM 𝓘(ℝ, EM) (extChartAt IM x) y (b' i) := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ t : ℝ, Circle.exp t = y.1.1 →
      0 < g x.1.1 t * g x.1.1 (Complex.arg (x.1.1 : ℂ)) :=
    (continuous_fst.comp continuous_fst).continuousAt.eventually (g_sign x.1.1)
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ (chartAt HM x).source := chart_source_mem_nhds HM x
  filter_upwards [h1, h2] with y hy1 hy2 b b' hb hb'
  obtain ⟨hpV, hTp⟩ := T_section y
  have hdet := det_chart x y _ hpV hTp hy2
  have hs := hy1 (Complex.arg (y.1.1 : ℂ)) (Circle.exp_arg _)
  have hsign := orient_sign o0 b b' (delta x) (delta y) (delta_ne_zero x) (delta_ne_zero y) hb hb'
  have key : (b.det fun i ↦ mfderiv IM 𝓘(ℝ, EM) (extChartAt IM x) y (b' i)) =
      LinearMap.det (chartDeriv x y : EM →ₗ[ℝ] EM) * b.det b' :=
    b.det_comp (chartDeriv x y : EM →ₗ[ℝ] EM) b'
  rw [key]
  have h5 : 0 < (LinearMap.det (chartDeriv x y : EM →ₗ[ℝ] EM) * b.det b') *
      (delta x * delta y) ^ 2 := by
    have := mul_pos hs hsign
    simp only at hdet
    rw [← hdet] at this
    unfold delta at this ⊢
    linarith
  have hsq : 0 < (delta x * delta y) ^ 2 := by
    have := mul_ne_zero (delta_ne_zero x) (delta_ne_zero y)
    positivity
  exact (mul_pos_iff_of_pos_right hsq).1 h5

/-- the orientation of the open solid torus -/
noncomputable def orient : ManifoldOrientation IM MM where
  toFun := ofun
  eventually_det_pos := orient_evt

/-- the domain of the chart -/
def U : Set E3 :=
  {p | p.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2.1 ∈ Ioo (-2 : ℝ) 2 ∧ p.2.2 ∈ Ioo (-2 : ℝ) 2}

lemma U_subset_V : U ⊆ V := fun _ hp => hp.2

lemma isOpen_U : IsOpen U := by
  apply IsOpen.inter
  · exact isOpen_Ioo.preimage continuous_fst
  · exact isOpen_V

lemma injOn_T : InjOn T U := by
  intro p hp q hq h
  have h1 : Circle.exp p.1 = Circle.exp q.1 := congrArg (fun m : MM => m.1.1) h
  have h2 : clamp (p.2.1 / 2) = clamp (q.2.1 / 2) := congrArg (fun m : MM => m.1.2) h
  have h3 : clamp (p.2.2 / 2) = clamp (q.2.2 / 2) := congrArg (fun m : MM => m.2) h
  have hp1 := hp.1
  have hp2 := hp.2.1
  have hp3 := hp.2.2
  have hq1 := hq.1
  have hq2 := hq.2.1
  have hq3 := hq.2.2
  simp only [mem_Ioo] at hp1 hp2 hp3 hq1 hq2 hq3
  have e1 : p.1 = q.1 := by
    have this : Complex.arg (Circle.exp p.1 : ℂ) = Complex.arg (Circle.exp q.1 : ℂ) := by
      rw [h1]
    rwa [Circle.arg_exp hp1.1 hp1.2.le, Circle.arg_exp hq1.1 hq1.2.le] at this
  have e2 : p.2.1 = q.2.1 := by
    have := congrArg Subtype.val h2
    rw [clamp_val (by simp only [mem_Ioo]; constructor <;> linarith),
      clamp_val (by simp only [mem_Ioo]; constructor <;> linarith)] at this
    linarith
  have e3 : p.2.2 = q.2.2 := by
    have := congrArg Subtype.val h3
    rw [clamp_val (by simp only [mem_Ioo]; constructor <;> linarith),
      clamp_val (by simp only [mem_Ioo]; constructor <;> linarith)] at this
    linarith
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- the diagonal equivalence -/
noncomputable def diagEquiv (α : ℝ) (hα : α ≠ 0) : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse (diag α (1 / 2) (1 / 2)) (diag α⁻¹ 2 2)
    (fun v => by simp [diag_apply, hα]) (fun v => by simp [diag_apply, hα])

/-- `Orientation.map` of a composition. -/
lemma map_trans {ι : Type*} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup M₃] [Module ℝ M₃]
    (e₁ : M₁ ≃ₗ[ℝ] M₂) (e₂ : M₂ ≃ₗ[ℝ] M₃) (o : Orientation ℝ M₁ ι) :
    Orientation.map ι (e₁.trans e₂) o = Orientation.map ι e₂ (Orientation.map ι e₁ o) := by
  induction o using Module.Ray.ind with | h v hv =>
  rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]
  rfl

/-- The diagonal equivalence preserves the standard orientation exactly when `0 < α`. -/
lemma map_diagEquiv (α : ℝ) (hα : α ≠ 0) :
    Orientation.map (Fin 3) (diagEquiv α hα).toLinearEquiv Canon.Skein.StandardBall.orientation =
      if 0 < α then Canon.Skein.StandardBall.orientation
      else -Canon.Skein.StandardBall.orientation := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by
    rw [Fintype.card_fin]; exact (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3).symm
  have hdet : LinearMap.det ((diagEquiv α hα).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      α * (1 / 2) * (1 / 2) :=
    det_diag α (1 / 2) (1 / 2)
  split_ifs with h
  · rw [Orientation.map_eq_iff_det_pos _ _ hcard, hdet]
    positivity
  · rw [Orientation.map_eq_neg_iff_det_neg _ _ hcard, hdet]
    have : α < 0 := lt_of_le_of_ne (not_lt.1 h) hα
    linarith

lemma mem_U_of_cube (q : Canon.Skein.StandardBall) :
    (((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) : E3) ∈ U := by
  have h1 := q.1.2
  have h2 := q.2.1.2
  have h3 := q.2.2.2
  simp only [mem_Icc] at h1 h2 h3
  have := Real.two_le_pi
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_Ioo] <;> constructor <;> linarith

lemma mem_U_of_skeinCube (q : SkeinCube) : (q : E3) ∈ U := by
  obtain ⟨⟨a, b, c⟩, ⟨h1, h2⟩⟩ := q
  have h1a : (-1 : ℝ) ≤ a := h1.1
  have h1b : (-1 : ℝ) ≤ b := h1.2.1
  have h1c : (-1 : ℝ) ≤ c := h1.2.2
  have h2a : a ≤ 1 := h2.1
  have h2b : b ≤ 1 := h2.2.1
  have h2c : c ≤ 1 := h2.2.2
  have := Real.two_le_pi
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_Ioo] <;> constructor <;> linarith

lemma continuous_beta : Continuous (fun q : SkeinCube => T (q : E3)) :=
  (contMDiffOn_T.continuousOn.mono U_subset_V).comp_continuous continuous_subtype_val
    mem_U_of_skeinCube

/-- At each point of `U`, the derivative of `T` read in the chart at the image point is an
isomorphism carrying the standard orientation to the orientation `orient`. -/
lemma chart_orient (p : E3) (hp : p ∈ U) : ∃ e : E3 ≃L[ℝ] EM,
    (e : E3 →L[ℝ] EM) = fderiv ℝ (fun y ↦ extChartAt IM (T p) (T y)) p ∧
    Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
      Orientation.reindex ℝ EM (finCongr (Fact.out : Module.finrank ℝ EM = 3))
        (orient.toFun (T p)) := by
  have hα : g (Circle.exp p.1) p.1 ≠ 0 := g_ne_zero p.1
  refine ⟨(diagEquiv _ hα).trans Lm.symm, ?_, ?_⟩
  · rw [(hasFDerivAt_chart_T (T p) p (U_subset_V hp) (mem_chart_source _ _)).fderiv]
    rfl
  · have hp1 := hp.1
    simp only [mem_Ioo] at hp1
    have hdelta : delta (T p) = g (Circle.exp p.1) p.1 := by
      unfold delta
      show g (Circle.exp p.1) (Complex.arg (Circle.exp p.1 : ℂ)) = _
      rw [Circle.arg_exp hp1.1 hp1.2.le]
    show Orientation.map (Fin 3) ((diagEquiv _ hα).toLinearEquiv.trans Lm.symm.toLinearEquiv) _ =
      Orientation.reindex ℝ EM (finCongr _) (ofun (T p))
    rw [map_trans, map_diagEquiv]
    unfold ofun
    rw [hdelta]
    split_ifs with h
    · show o1 = _
      unfold o0
      rw [Equiv.apply_symm_apply]
    · rw [Orientation.map_neg, Orientation.reindex_neg]
      unfold o0
      rw [Equiv.apply_symm_apply]
      rfl

end OpenSolidTorus

/-- The open solid torus has an orientation with an oriented cube chart: the orientation
`OpenSolidTorus.orient` and the restriction to the cube of
`OpenSolidTorus.T (a, b, c) = ((exp (i a), b / 2), c / 2)`. -/
theorem exists_orientation_openSolidTorus :
    ∃ o : ManifoldOrientation (OpenAnnulus.model.prod 𝓘(ℝ, ℝ))
        ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1),
      (SkeinCube.orientedCharts o).Nonempty := by
  refine ⟨OpenSolidTorus.orient,
    ⟨fun q => OpenSolidTorus.T (q : OpenSolidTorus.E3), OpenSolidTorus.continuous_beta⟩, ?_⟩
  exact ⟨inferInstance, OpenSolidTorus.U, OpenSolidTorus.T, OpenSolidTorus.isOpen_U,
    OpenSolidTorus.mem_U_of_cube, OpenSolidTorus.contMDiffOn_T.mono OpenSolidTorus.U_subset_V,
    OpenSolidTorus.injOn_T, OpenSolidTorus.chart_orient, fun q => rfl⟩

namespace CircleTimesSphere

open Metric Module
open scoped Topology ComplexConjugate

section LemmaA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A basis `b` is positively oriented for the ray of a nonzero alternating form `η` iff
`0 < η b`. -/
theorem orientation_eq_ray_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (η : E [⋀^ι]→ₗ[ℝ] ℝ) (hη : η ≠ 0) :
    b.orientation = rayOfNeZero ℝ η hη ↔ 0 < η b := by
  have h1 : η = η b • b.det := η.eq_smul_basis_det b
  have h2 : η b ≠ 0 := fun h => hη (by rw [h1, h, zero_smul])
  unfold Basis.orientation
  rw [ray_eq_iff]
  conv_lhs => rw [h1]
  exact sameRay_smul_right_iff_of_ne b.det_ne_zero h2

/-- The chain rule for `J` read in the chart at `x`. -/
theorem mfderiv_eq_fderiv_comp_chart [IsManifold I 1 M] [I.Boundaryless]
    (J : M → F) (hJ : ContMDiff I 𝓘(ℝ, F) 1 J) (x : M) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    mfderiv I 𝓘(ℝ, F) J y =
      (fderiv ℝ (J ∘ (extChartAt I x).symm) (extChartAt I x y)).comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) y :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
  have hg : ContDiffOn ℝ 1 (J ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.1 (hJ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hg' : DifferentiableAt ℝ (J ∘ (extChartAt I x).symm) (extChartAt I x y) :=
    (hg.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_extChartAt_target x).mem_nhds ((extChartAt I x).map_source hy))
  have h1 : J =ᶠ[𝓝 y] (J ∘ (extChartAt I x).symm) ∘ (extChartAt I x) := by
    filter_upwards [extChartAt_source_mem_nhds' hy] with z hz
    show J z = J ((extChartAt I x).symm (extChartAt I x z))
    rw [(extChartAt I x).left_inv hz]
  rw [h1.mfderiv_eq, mfderiv_comp y hg'.mdifferentiableAt hφ, mfderiv_eq_fderiv]
  rfl

/-- The determinant with respect to a basis is continuous. -/
theorem continuous_basis_det {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ V]
    (c : Basis ι ℝ V) : Continuous (fun v : ι → V => c.det v) := by
  have : (fun v : ι → V => c.det v) = fun v => (c.toMatrix v).det := by
    funext v; rw [Basis.det_apply]
  rw [this]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h := (c.coord i).continuous_of_finiteDimensional.comp
    (continuous_apply (A := fun _ : ι => V) j)
  exact h

/-- A continuous family of injective linear maps `Λ p ∘ dJ_p : E → V`, with `V` of the
dimension of `E`, gives an orientation of `M`. -/
theorem exists_orientation_of_framing [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [IsManifold I 1 M] [I.Boundaryless]
    (c : Basis (Fin (finrank ℝ E)) ℝ V)
    (J : M → F) (hJ : ContMDiff I 𝓘(ℝ, F) 1 J)
    (Λ : M → F →L[ℝ] V) (hΛ : Continuous Λ)
    (hinj : ∀ p, Function.Injective (fun v : E => Λ p (mfderiv I 𝓘(ℝ, F) J p v))) :
    Nonempty (ManifoldOrientation I M) := by
  classical
  let L : M → E →ₗ[ℝ] V := fun p =>
    (((Λ p).comp (mfderiv I 𝓘(ℝ, F) J p : E →L[ℝ] F) : E →L[ℝ] V) : E →ₗ[ℝ] V)
  let w : M → E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun p => c.det.compLinearMap (L p)
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := finBasis ℝ E
  have hVE : finrank ℝ E = finrank ℝ V := by
    rw [finrank_eq_card_basis c, Fintype.card_fin]
  have hw : ∀ p, w p b₀ ≠ 0 := by
    intro p
    let e : E ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveOfFinrankEq (L p) (hinj p) hVE
    exact (c.isUnit_det (b₀.map e)).ne_zero
  have hw' : ∀ p, w p ≠ 0 := fun p h => hw p (by rw [h]; rfl)
  refine ⟨⟨fun p => rayOfNeZero ℝ (w p) (hw' p), ?_⟩⟩
  intro x
  set φ := extChartAt I x
  let G : M → E →L[ℝ] F := fun y => fderiv ℝ (J ∘ φ.symm) (φ y)
  let g : M → ℝ := fun y => c.det (fun i => Λ y (G y (b₀ i)))
  have hgcont : ContinuousAt g x := by
    have hg : ContDiffOn ℝ 1 (J ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.1 (hJ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
    have h1 : ContinuousOn (fderiv ℝ (J ∘ φ.symm)) φ.target :=
      hg.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x) le_rfl
    have h2 : ContinuousAt G x :=
      ContinuousAt.comp (f := φ) (g := fderiv ℝ (J ∘ φ.symm))
        (h1.continuousAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
        (continuousAt_extChartAt x)
    have h3 : ContinuousAt (fun y => (fun i => Λ y (G y (b₀ i)) : Fin (finrank ℝ E) → V)) x := by
      refine continuousAt_pi.2 fun i => ?_
      exact hΛ.continuousAt.clm_apply (h2.clm_apply continuousAt_const)
    exact (continuous_basis_det c).continuousAt.comp h3
  have hgx : g x = w x b₀ := by
    show c.det (fun i => Λ x (G x (b₀ i))) = c.det (fun i => L x (b₀ i))
    congr 1
    funext i
    show Λ x (G x (b₀ i)) = Λ x (mfderiv I 𝓘(ℝ, F) J x (b₀ i))
    rw [mfderiv_eq_fderiv_comp_chart J hJ x (mem_extChartAt_source x), mfderiv_extChartAt_self]
    rfl
  have hpos : ∀ᶠ y in 𝓝 x, 0 < g y * w x b₀ := by
    have h1 : ContinuousAt (fun y => g y * w x b₀) x := hgcont.mul continuousAt_const
    have h2 : 0 < g x * w x b₀ := by
      rw [hgx]; exact mul_self_pos.2 (hw x)
    exact h1.eventually (lt_mem_nhds h2)
  filter_upwards [hpos, extChartAt_source_mem_nhds (I := I) x] with y hy hys b b' hb hb'
  have hbx : 0 < w x b := (orientation_eq_ray_iff b (w x) (hw' x)).1 hb
  have hby : 0 < w y b' := (orientation_eq_ray_iff b' (w y) (hw' y)).1 hb'
  let Ly : E →ₗ[ℝ] V := (((Λ y).comp (G y) : E →L[ℝ] V) : E →ₗ[ℝ] V)
  let η : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := c.det.compLinearMap Ly
  have hη : η = η b • b.det := η.eq_smul_basis_det b
  have hwx : w x = w x b • b.det := (w x).eq_smul_basis_det b
  have e1 : g y = η b * b.det b₀ := by
    have : g y = η b₀ := rfl
    rw [this]
    conv_lhs => rw [hη]
    rfl
  have e2 : w x b₀ = w x b * b.det b₀ := by
    conv_lhs => rw [hwx]
    rfl
  have e3 : w y b' = η b * b.det (fun i => mfderiv I 𝓘(ℝ, E) φ y (b' i)) := by
    have : w y b' = η (fun i => mfderiv I 𝓘(ℝ, E) φ y (b' i)) := by
      show c.det (fun i => L y (b' i)) = c.det (fun i => Ly (mfderiv I 𝓘(ℝ, E) φ y (b' i)))
      congr 1
      funext i
      show Λ y (mfderiv I 𝓘(ℝ, F) J y (b' i)) = Λ y (G y (mfderiv I 𝓘(ℝ, E) φ y (b' i)))
      rw [mfderiv_eq_fderiv_comp_chart J hJ x hys]
      rfl
    rw [this]
    conv_lhs => rw [hη]
    rfl
  have hηb : 0 < η b := by
    rw [e1, e2] at hy
    have h5 : 0 < (η b * w x b) * (b.det b₀ * b.det b₀) := by nlinarith
    have h6 : 0 < b.det b₀ * b.det b₀ := by
      rcases lt_trichotomy (b.det b₀) 0 with h | h | h
      · exact mul_pos_of_neg_of_neg h h
      · rw [h] at h5; simp at h5
      · exact mul_pos h h
    have h7 : 0 < η b * w x b := (pos_iff_pos_of_mul_pos h5).2 h6
    exact (pos_iff_pos_of_mul_pos h7).2 hbx
  rw [e3] at hby
  exact (pos_iff_pos_of_mul_pos hby).1 hηb

end LemmaA

section LemmaB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [Fact (finrank ℝ E = 3)]

/-- The cube `[-1,1]³` lies in the open ball of radius `2` for the sup norm. -/
theorem cube_norm_le (q : ℝ × ℝ × ℝ) (h : q ∈ Icc (-1 : ℝ × ℝ × ℝ) 1) : ‖q‖ < 2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b, c⟩ := q
  simp only [Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2
  obtain ⟨ha1, hb1, hc1⟩ := h1
  obtain ⟨ha2, hb2, hc2⟩ := h2
  simp only [Prod.norm_def, Real.norm_eq_abs]
  have ha : |a| ≤ 1 := abs_le.2 ⟨ha1, ha2⟩
  have hb : |b| ≤ 1 := abs_le.2 ⟨hb1, hb2⟩
  have hc : |c| ≤ 1 := abs_le.2 ⟨hc1, hc2⟩
  have := max_le ha (max_le hb hc)
  linarith

/-- Any orientation of a Hausdorff 3-manifold without boundary has an oriented cube chart
around any point. -/
theorem exists_orientedChart [I.Boundaryless] [T2Space M] (o : ManifoldOrientation I M) (p₀ : M) :
    (SkeinCube.orientedCharts o).Nonempty := by
  classical
  have h3 : finrank ℝ E = 3 := Fact.out
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  set φ := extChartAt I p₀
  have hN := o.eventually_det_pos p₀
  have htend : Filter.Tendsto φ.symm (𝓝 (φ p₀)) (𝓝 p₀) := by
    have := (continuousAt_extChartAt_symm (I := I) p₀).tendsto
    rwa [extChartAt_to_inv] at this
  have hN' := (htend.eventually hN).and (extChartAt_target_mem_nhds (I := I) p₀)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN'
  let b₁ : Basis (Fin (finrank ℝ E)) ℝ E := (finBasis ℝ E).adjustToOrientation (o.toFun p₀)
  have hb₁ : b₁.orientation = o.toFun p₀ := Basis.orientation_adjustToOrientation _ _
  let bs : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
    Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))
  let e₀ : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E := bs.equiv b₁ (finCongr h3.symm)
  have hpre : (fun q : ℝ × ℝ × ℝ => e₀ q) ⁻¹' ball 0 r ∈ 𝓝 (0 : ℝ × ℝ × ℝ) := by
    have hc : Continuous (fun q : ℝ × ℝ × ℝ => e₀ q) :=
      e₀.toLinearMap.continuous_of_finiteDimensional
    apply hc.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact ball_mem_nhds 0 hr
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hpre
  have hs : (0 : ℝ) < δ / 2 := by positivity
  let E₂ : (ℝ × ℝ × ℝ) ≃L[ℝ] E :=
    ((LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ × ℝ) (δ / 2) hs.ne').trans e₀).toContinuousLinearEquiv
  have hE₂ : ∀ q, E₂ q = e₀ ((δ / 2) • q) := fun q => rfl
  let A : ℝ × ℝ × ℝ → E := fun q => φ p₀ + E₂ q
  let T : ℝ × ℝ × ℝ → M := fun q => φ.symm (A q)
  let U : Set (ℝ × ℝ × ℝ) := {q | ‖q‖ < 2}
  have hUopen : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hUA : ∀ q ∈ U, A q ∈ ball (φ p₀) r := by
    intro q hq
    have h1 : (δ / 2) • q ∈ ball (0 : ℝ × ℝ × ℝ) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have : ‖q‖ < 2 := hq
      nlinarith
    have h2 := hδsub h1
    rw [mem_preimage, mem_ball_zero_iff] at h2
    rw [mem_ball, dist_eq_norm]
    show ‖φ p₀ + E₂ q - φ p₀‖ < r
    rw [add_sub_cancel_left, hE₂]
    exact h2
  have hUtarget : ∀ q ∈ U, A q ∈ φ.target := fun q hq => (hball (A q) (hUA q hq)).2
  have hUP : ∀ q ∈ U, ∀ b b' : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = o.toFun p₀ →
      b'.orientation = o.toFun (T q) →
      0 < b.det fun i => mfderiv I 𝓘(ℝ, E) φ (T q) (b' i) :=
    fun q hq => (hball (A q) (hUA q hq)).1
  have hAsmooth : ContDiff ℝ ∞ A := contDiff_const.add E₂.contDiff
  have hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ T U :=
    (contMDiffOn_extChartAt_symm p₀).comp hAsmooth.contMDiff.contMDiffOn hUtarget
  have hTinj : InjOn T U := by
    intro q hq q' hq' h
    have h1 : A q = A q' := φ.symm.injOn (hUtarget q hq) (hUtarget q' hq') h
    have h2 : E₂ q = E₂ q' := add_left_cancel h1
    exact E₂.injective h2
  have hcube : ∀ q : ℝ × ℝ × ℝ, q ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 → q ∈ U := fun q hq => cube_norm_le q hq
  let β : C(SkeinCube, M) :=
    ⟨fun q => T q.1, hT.continuousOn.comp_continuous continuous_subtype_val
      (fun q => hcube q.1 q.2)⟩
  refine ⟨β, inferInstance, U, T, hUopen, ?_, hT, hTinj, ?_, fun q => rfl⟩
  · intro q
    exact hcube _ ⟨⟨q.1.2.1, q.2.1.2.1, q.2.2.2.1⟩, ⟨q.1.2.2, q.2.1.2.2, q.2.2.2.2⟩⟩
  · intro q hq
    have hys : T q ∈ φ.source := φ.map_target (hUtarget q hq)
    have hTmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I T q :=
      (hT.contMDiffAt (hUopen.mem_nhds hq)).mdifferentiableAt (by simp)
    have hφmd : MDifferentiableAt I 𝓘(ℝ, E) φ (T q) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
    have hX : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I T q =
        fderiv ℝ (fun q' => extChartAt I (T q) (T q')) q := by
      rw [hTmd.mfderiv]
      simp [writtenInExtChartAt]
      rfl
    have hcomp : (mfderiv I 𝓘(ℝ, E) φ (T q)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I T q) =
        (E₂ : (ℝ × ℝ × ℝ) →L[ℝ] E) := by
      rw [← mfderiv_comp q hφmd hTmd]
      have h1 : (φ ∘ T) =ᶠ[𝓝 q] A := by
        filter_upwards [hUopen.mem_nhds hq] with q' hq'
        exact φ.right_inv (hUtarget q' hq')
      rw [h1.mfderiv_eq, mfderiv_eq_fderiv]
      exact (E₂.hasFDerivAt.const_add (φ p₀)).fderiv
    obtain ⟨Ay, hAy⟩ := isInvertible_mfderiv_extChartAt (I := I) hys
    have hAy' : ∀ v : E, (Ay : E → E) v = mfderiv I 𝓘(ℝ, E) φ (T q) v := fun v => by
      rw [← hAy]; rfl
    let e : (ℝ × ℝ × ℝ) ≃L[ℝ] E := E₂.trans (Ay.symm : E ≃L[ℝ] E)
    have hAe : ∀ v, mfderiv I 𝓘(ℝ, E) φ (T q) (e v) = E₂ v := by
      intro v
      rw [← hAy' (e v)]
      exact Ay.apply_symm_apply (E₂ v)
    have hcomp' : ∀ v, mfderiv I 𝓘(ℝ, E) φ (T q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I T q v) = E₂ v :=
      fun v => congrArg (fun f : (ℝ × ℝ × ℝ) →L[ℝ] E => f v) hcomp
    refine ⟨e, ?_, ?_⟩
    · rw [← hX]
      refine ContinuousLinearMap.ext fun v => ?_
      apply Ay.injective
      exact ((hAy' (e v)).trans (hAe v)).trans ((hAy' _).trans (hcomp' v)).symm
    · have hstd : Canon.Skein.StandardBall.orientation = bs.orientation := rfl
      rw [hstd, ← Basis.orientation_map]
      let B : Basis (Fin (finrank ℝ E)) ℝ E := (bs.map e.toLinearEquiv).reindex (finCongr h3).symm
      have hB : B.orientation = o.toFun (T q) := by
        let b' : Basis (Fin (finrank ℝ E)) ℝ E := B.adjustToOrientation (o.toFun (T q))
        have hb' : b'.orientation = o.toFun (T q) := Basis.orientation_adjustToOrientation _ _
        have hpos := hUP q hq b₁ b' hb₁ hb'
        let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (T q)
        let η : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := b₁.det.compLinearMap (D : E →ₗ[ℝ] E)
        have hη : η = η B • B.det := η.eq_smul_basis_det B
        have h1 : η b' = η B * B.det b' := by
          conv_lhs => rw [hη]
          rfl
        have h2 : η B = (δ / 2) ^ (finrank ℝ E) := by
          show b₁.det (fun i => D (B i)) = _
          have hAe' : ∀ v, D (e v) = E₂ v := hAe
          have hBi : (fun i => D (B i)) = fun i => (δ / 2) • b₁ i := by
            funext i
            have hBi' : B i = e (bs (finCongr h3 i)) := by simp [B]
            rw [hBi', hAe', hE₂, map_smul]
            simp [e₀]
          rw [hBi, AlternatingMap.map_smul_univ, Basis.det_self, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have h3' : 0 < η B := by rw [h2]; positivity
        have h4 : 0 < B.det b' := by
          have h5 : 0 < η B * B.det b' := h1 ▸ hpos
          exact (pos_iff_pos_of_mul_pos h5).1 h3'
        rw [← hb']
        exact (Basis.orientation_eq_iff_det_pos B b').2 h4
      rw [← hB, ← Basis.orientation_reindex]
      congr 1
      ext i
      simp [B]

end LemmaB

section Application

/-- The embedding of `S¹ × S²` in `ℂ × ℝ³`. -/
noncomputable def Jmap (p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ℂ × EuclideanSpace ℝ (Fin 3) :=
  ((p.1 : ℂ), (p.2 : EuclideanSpace ℝ (Fin 3)))

/-- The inclusion of the circle in `ℂ` is smooth. -/
theorem contMDiff_circle_coe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  @contMDiff_coe_sphere ℂ _ _ ∞ 1 finrank_real_complex_fact'

/-- The embedding of `S¹ × S²` in `ℂ × ℝ³` is smooth. -/
theorem contMDiff_Jmap :
    ContMDiff CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞ Jmap := by
  have h1 : ContMDiff CircleTimesSphere.model 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (p.1 : ℂ)) :=
    contMDiff_circle_coe.comp contMDiff_fst
  have h2 : ContMDiff CircleTimesSphere.model 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (p.2 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  exact h1.prodMk_space h2

/-- The first component of the derivative of the embedding. -/
theorem mfderiv_Jmap_fst (p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p v).1 =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1 v.1 := by
  have hJ : MDifferentiableAt CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p :=
    (contMDiff_Jmap p).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ)
      (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))) (Jmap p) :=
    (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))).mdifferentiableAt
  have h1 := mfderiv_comp p hfst hJ
  have hι : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1 :=
    (contMDiff_circle_coe p.1).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp p hι (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓡 2))
  rw [ContinuousLinearMap.mfderiv_eq] at h1
  rw [mfderiv_fst] at h2
  have h3 : (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))) ∘ Jmap =
      (fun z : Circle => (z : ℂ)) ∘ Prod.fst := rfl
  rw [h3, h2] at h1
  have := congrArg (fun f => f v) h1
  exact this.symm

/-- The second component of the derivative of the embedding. -/
theorem mfderiv_Jmap_snd (p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p v).2 =
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3)))
        p.2 v.2 := by
  have hJ : MDifferentiableAt CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p :=
    (contMDiff_Jmap p).mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3))) (Jmap p) :=
    (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3))).mdifferentiableAt
  have h1 := mfderiv_comp p hsnd hJ
  have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) p.2 :=
    (contMDiff_coe_sphere (m := ∞) p.2).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp p hι (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓡 2))
  rw [ContinuousLinearMap.mfderiv_eq] at h1
  rw [mfderiv_snd] at h2
  have h3 : (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3))) ∘ Jmap =
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) ∘
        Prod.snd := rfl
  rw [h3, h2] at h1
  have := congrArg (fun f => f v) h1
  exact this.symm

/-- The linear map `(c, y) ↦ Im (conj z * c) • x + y` from `ℂ × ℝ³` to `ℝ³`. -/
noncomputable def Lam (z : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    ℂ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj z)) ∘L
      ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))).smulRight x
    + ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3))

theorem Lam_apply (z : ℂ) (x : EuclideanSpace ℝ (Fin 3)) (c : ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    Lam z x (c, y) = (conj z * c).im • x + y := by
  simp [Lam]

theorem continuous_Lam : Continuous (fun p : ℂ × EuclideanSpace ℝ (Fin 3) => Lam p.1 p.2) := by
  unfold Lam
  fun_prop

/-- The framing `Λ p ∘ dJ_p` of `S¹ × S²` is injective at every point. -/
theorem injective_Lam_mfderiv (p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
      Lam (p.1 : ℂ) (p.2 : EuclideanSpace ℝ (Fin 3))
        (mfderiv CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p v)) := by
  have range_coe : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
      [Fact (Module.finrank ℝ E = n + 1)] (v : sphere (0 : E) 1),
      (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) v :
        TangentSpace (𝓡 n) v →L[ℝ] E).range = (ℝ ∙ (v : E))ᗮ := by
    intro E _ _ n _ v
    convert! range_mvfderiv_subtypeVal v
  have injective_coe : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
      [Fact (Module.finrank ℝ E = n + 1)] (v : sphere (0 : E) 1),
      Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) v) := by
    intro E _ _ n _ v
    convert! injective_mvfderiv_subtypeVal_sphere v
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (ℂ × EuclideanSpace ℝ (Fin 3)) :=
    mfderiv CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p
  have hlin : (fun v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
      Lam (p.1 : ℂ) (p.2 : EuclideanSpace ℝ (Fin 3))
        (mfderiv CircleTimesSphere.model 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) Jmap p v)) =
      ⇑((Lam (p.1 : ℂ) (p.2 : EuclideanSpace ℝ (Fin 3))).comp D) := rfl
  rw [hlin]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨z, x⟩ := p
  obtain ⟨u, w⟩ := v
  have hDv : D (u, w) = ((D (u, w)).1, (D (u, w)).2) := rfl
  have hc' : (D (u, w)).1 = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z u :=
    mfderiv_Jmap_fst (z, x) (u, w)
  have hy' : (D (u, w)).2 = mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) x w :=
    mfderiv_Jmap_snd (z, x) (u, w)
  have hcz : inner ℝ (z : ℂ) (D (u, w)).1 = 0 := by
    rw [hc']
    have hr := @range_coe ℂ _ _ 1 finrank_real_complex_fact' z
    have hm : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z u ∈ (ℝ ∙ (z : ℂ))ᗮ := by
      rw [← hr]
      exact LinearMap.mem_range_self _ u
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm
  have hyx : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (D (u, w)).2 = 0 := by
    rw [hy']
    have hr := @range_coe _ _ _ 2 _ x
    have hm : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) x w ∈
        (ℝ ∙ (x : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [← hr]
      exact LinearMap.mem_range_self _ w
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm
  have hL : (conj (z : ℂ) * (D (u, w)).1).im • (x : EuclideanSpace ℝ (Fin 3)) +
      (D (u, w)).2 = 0 := by
    have h : Lam (z : ℂ) (x : EuclideanSpace ℝ (Fin 3)) (D (u, w)) = 0 := hv
    rwa [hDv, Lam_apply] at h
  have hxx : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
    norm_num
  have him : (conj (z : ℂ) * (D (u, w)).1).im = 0 := by
    have h := congrArg (fun t => inner ℝ (x : EuclideanSpace ℝ (Fin 3)) t) hL
    simp only [inner_add_right, inner_smul_right, hyx, hxx, inner_zero_right, mul_one,
      add_zero] at h
    exact h
  have hy0 : (D (u, w)).2 = 0 := by
    rw [him, zero_smul, zero_add] at hL
    exact hL
  have hre : (conj (z : ℂ) * (D (u, w)).1).re = 0 := by
    rw [Complex.inner] at hcz
    rwa [mul_comm]
  have hc0 : (D (u, w)).1 = 0 := by
    have h : conj (z : ℂ) * (D (u, w)).1 = 0 := Complex.ext hre him
    have hz : conj (z : ℂ) ≠ 0 := by
      simp
    exact (mul_eq_zero.1 h).resolve_left hz
  let D1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z
  let D2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3))) x
  have hinj1 : Function.Injective D1 :=
    @injective_coe ℂ _ _ 1 finrank_real_complex_fact' z
  have hinj2 : Function.Injective D2 := @injective_coe _ _ _ 2 _ x
  have hu : u = 0 := hinj1 ((hc'.symm.trans hc0).trans (map_zero D1).symm)
  have hw : w = 0 := hinj2 ((hy'.symm.trans hy0).trans (map_zero D2).symm)
  rw [hu, hw]
  rfl

theorem circleTimesSphere_solution :
    ∃ o : ManifoldOrientation CircleTimesSphere.model
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (SkeinCube.orientedCharts o).Nonempty := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := Fact.out
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h3.symm)
  have hΛ : Continuous (fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Lam (p.1 : ℂ) (p.2 : EuclideanSpace ℝ (Fin 3))) := by
    have h1 : Continuous (fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (p.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (p.2 : EuclideanSpace ℝ (Fin 3))) :=
      continuous_subtype_val.comp continuous_snd
    have h4 := continuous_Lam.comp (h1.prodMk h2)
    exact h4
  obtain ⟨o⟩ := exists_orientation_of_framing (I := CircleTimesSphere.model) c Jmap
    (contMDiff_Jmap.of_le (by simp)) _ hΛ injective_Lam_mfderiv
  have hmem : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp
  let p₀ : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (1, ⟨EuclideanSpace.single 0 1, hmem⟩)
  have hne : (SkeinCube.orientedCharts o).Nonempty := exists_orientedChart o p₀
  exact ⟨o, hne⟩

end Application

end CircleTimesSphere

/-- `S¹ × S²` has an orientation with an oriented cube chart: the pull-back of the orientation of
the standard basis of `ℝ³` along the framing of the embedding `S¹ × S² ⊆ ℂ × ℝ³`
(`CircleTimesSphere.exists_orientation_of_framing`, obtained from an existence statement, not
named), with a chart about the point `(1, e₀)` (`CircleTimesSphere.exists_orientedChart`). -/
theorem exists_orientation_circleTimesSphere :
    ∃ o : ManifoldOrientation CircleTimesSphere.model
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (SkeinCube.orientedCharts o).Nonempty :=
  CircleTimesSphere.circleTimesSphere_solution

end SolidTorusSmoothSanity
