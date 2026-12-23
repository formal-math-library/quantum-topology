/-
Tests for the Cauchy-Riemann operator on a strip with boundary punctures.
-/
import Canon.FloerAnalysis.CauchyRiemann
import Canon.Published2.PuncturedStrip.CauchyRiemann
import Canon.Published2.PuncturedStrip.Sanity

/-!
# Tests for `Published2.PuncturedStrip.cauchyRiemann`

* `exists_eq`: the value in terms of the weak derivatives of the section.
* `coeFn_frameJet`: the value on a `C^1` map with compact support that vanishes at the punctures.
* `exists_coordinate`: on the strip with a puncture at the origin, a section that is the coordinate
  `s + i t` near a point is sent to zero there.
* `exists_const`: with a negative weight the constant maps are in the kernel.
* `cauchyRiemann_empty`: without punctures and without weight it is the operator on the strip.
* `exists_weight`: the product with the weight carries the operator to one with a term of order
  zero.
-/

namespace Published2.PuncturedStrip.CauchyRiemannSanity

open FloerAnalysis MeasureTheory Set Sanity StripModel Metric
open scoped ENNReal ContDiff

variable {P₀ P₁ : Finset ℝ} {ρ : ℝ × ℝ → ℝ} {hρ : HasStripLikeEnds P₀ P₁ ρ}
  {σ : ExponentialWeight P₀ P₁} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] {F₀ F₁ : ℝ → Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator in terms of the derivatives in the directions of the frame. -/
theorem coeFn_cauchyRiemann (ξ : sections hρ σ F₀ F₁ p) :
    cauchyRiemann hρ σ F₀ F₁ p ξ =ᵐ[area P₀ P₁ ρ] fun x =>
      (ξ.1 x).2.1 + Complex.I • (ξ.1 x).2.2 :=
  ContinuousLinearMap.coeFn_compLp
    ((ContinuousLinearMap.fst ℝ V V + Complex.I • ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) ξ.1

/-- **The operator** takes a section `u` to `ρ⁻¹ (∂_s u + i ∂_t u)`, and both are multiplied with
the weight. -/
theorem exists_eq (ξ : sections hρ σ F₀ F₁ p) :
    ∃ u u₀ u₁ : ℝ × ℝ → V, HasWeakPartial (domain P₀ P₁) (1, 0) u u₀ ∧
      HasWeakPartial (domain P₀ P₁) (0, 1) u u₁ ∧
      (∀ᵐ x ∂area P₀ P₁ ρ, (ξ.1 x).1 = Real.exp (σ x) • u x) ∧
      cauchyRiemann hρ σ F₀ F₁ p ξ =ᵐ[area P₀ P₁ ρ] fun x =>
        Real.exp (σ x) • (ρ x)⁻¹ • (u₀ x + Complex.I • u₁ x) := by
  obtain ⟨u, u₀, u₁, -, h₀, h₁, h, -⟩ := ξ.2
  have h : ∀ᵐ x ∂area P₀ P₁ ρ, ξ.1 x = _ := area_absolutelyContinuous.ae_le h
  refine ⟨u, u₀, u₁, h₀, h₁, h.mono fun x hx => congrArg Prod.fst hx, ?_⟩
  filter_upwards [coeFn_cauchyRiemann ξ, h] with x h₁ h₂
  rw [h₁, h₂]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_add, smul_comm Complex.I]

omit [Fact (1 ≤ p)] in
theorem frameJet_mem_sections {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hm : MemLp (frameJet ρ f) p (area P₀ P₁ ρ)) (hF₀ : ∀ t, f (0, t) ∈ F₀ t)
    (hF₁ : ∀ t, f (1, t) ∈ F₁ t) : hm.toLp _ ∈ sections hρ 0 F₀ F₁ p := by
  have hw : ∀ v, HasWeakPartial (domain P₀ P₁) v f fun x =>
      ρ x • (ρ x)⁻¹ • fderiv ℝ f x v := fun v =>
    (SobolevStripSanity.hasWeakPartial_fderiv hf _ _).congr .rfl
      ((ae_restrict_mem measurableSet_domain).mono fun x hx =>
        (smul_inv_smul₀ (hρ.pos x hx).ne' _).symm)
  exact (toLp_mem_sections hm).2
    ⟨hw _, hw _, f, hf.continuous.continuousOn, .rfl, fun t _ => hF₀ t, fun t _ => hF₁ t⟩

/-- The value on a `C^1` map with compact support that vanishes at the punctures. -/
theorem coeFn_frameJet {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h₀ : ∀ t ∈ P₀, f (0, t) = 0) (h₁ : ∀ t ∈ P₁, f (1, t) = 0) (hF₀ : ∀ t, f (0, t) ∈ F₀ t)
    (hF₁ : ∀ t, f (1, t) ∈ F₁ t) (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ ξ : sections hρ 0 F₀ F₁ p, ξ.1 =ᵐ[area P₀ P₁ ρ] frameJet ρ f ∧
      cauchyRiemann hρ 0 F₀ F₁ p ξ =ᵐ[area P₀ P₁ ρ] fun x =>
        (ρ x)⁻¹ • (fderiv ℝ f x (1, 0) + Complex.I • fderiv ℝ f x (0, 1)) := by
  have hm := memLp_frameJet hρ hf hc h₀ h₁ hp hp'
  refine ⟨⟨_, frameJet_mem_sections hf hm hF₀ hF₁⟩, hm.coeFn_toLp, ?_⟩
  filter_upwards [coeFn_cauchyRiemann ⟨_, frameJet_mem_sections hf hm hF₀ hF₁⟩, hm.coeFn_toLp]
    with x hx hx'
  rw [hx, hx', frameJet, smul_add, smul_comm _ Complex.I]

/-- A bump function inside the strip. -/
noncomputable def bump : ContDiffBump ((1 / 2, 0) : ℝ × ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

theorem bump_edge {x : ℝ × ℝ} (hx : x.1 = 0 ∨ x.1 = 1) : bump x = 0 := by
  refine bump.zero_of_le_dist (le_trans ?_ (le_max_left _ _))
  rcases hx with hx | hx <;> rw [hx, Real.dist_eq] <;> norm_num [bump, abs_le]

theorem ball_subset_domain : ball ((1 / 2, 0) : ℝ × ℝ) (1 / 8) ⊆ domain {0} ∅ := fun x hx => by
  have h := abs_lt.1 (show |x.1 - 1 / 2| < 1 / 8 from (le_max_left _ _).trans_lt hx)
  refine ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
  rintro (h0 | h0)
  · linarith [show x.1 = 0 from h0.1]
  · simp at h0

/-- On the strip with a puncture at the origin, a section that is the coordinate `s + i t` near a
point is sent to zero there. -/
theorem exists_coordinate (hρ : HasStripLikeEnds {0} ∅ ρ) :
    ∃ ξ : sections hρ 0 (fun _ => (⊤ : Submodule ℝ ℂ)) (fun _ => ⊤) 2,
      ξ.1 =ᵐ[volume.restrict (ball (1 / 2, 0) (1 / 8))] (fun x =>
        (x.1 + x.2 * Complex.I, (ρ x)⁻¹, (ρ x)⁻¹ * Complex.I)) ∧
      cauchyRiemann hρ 0 (fun _ => ⊤) (fun _ => ⊤) 2 ξ
        =ᵐ[volume.restrict (ball (1 / 2, 0) (1 / 8))] 0 := by
  let f (x : ℝ × ℝ) : ℂ := bump x • Complex.equivRealProdCLM.symm x
  have hf : ContDiff ℝ 1 f := bump.contDiff.smul Complex.equivRealProdCLM.symm.contDiff
  have h0 : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → f x = 0 := fun x hx => by simp [f, bump_edge hx]
  obtain ⟨ξ, h1, h2⟩ := coeFn_frameJet (hρ := hρ) (F₀ := fun _ => ⊤) (F₁ := fun _ => ⊤)
    (p := 2) hf bump.hasCompactSupport.smul_right (fun t _ => h0 (0, t) (.inl rfl)) (by simp)
    (fun _ => trivial) (fun _ => trivial) le_rfl (by simp)
  have h3 : ∀ᵐ x ∂area {0} ∅ ρ, x ∈ ball (1 / 2, 0) (1 / 8) →
      ξ.1 x = (x.1 + x.2 * Complex.I, ((ρ x)⁻¹ : ℂ), (ρ x)⁻¹ * Complex.I) ∧
        cauchyRiemann hρ 0 (fun _ => ⊤) (fun _ => ⊤) 2 ξ x = 0 := by
    filter_upwards [h1, h2] with x h1 h2 hx
    have h4 : f =ᶠ[nhds x] (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
      (bump.eventuallyEq_one_of_mem_ball hx).mono fun y hy => by simp [f, hy]
    rw [h1, h2, frameJet, h4.fderiv_eq, h4.eq_of_nhds, ContinuousLinearMap.fderiv]
    simp [Complex.equivRealProdCLM_symm_apply]
  have h4 := ae_restrict_of_ae_restrict_of_subset ball_subset_domain (hρ.ae_restrict_of_area h3)
  have h5 := ae_restrict_mem (μ := volume)
    (measurableSet_ball (x := ((1 / 2, 0) : ℝ × ℝ)) (ε := 1 / 8))
  exact ⟨ξ, (h4.and h5).mono fun x hx => (hx.1 hx.2).1, (h4.and h5).mono fun x hx => (hx.1 hx.2).2⟩

/-- **Constant maps.** On the strip with a negative weight the constant maps that satisfy the
boundary conditions are in the kernel. -/
theorem exists_const {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) {δ : ℝ}
    (hδ : δ < 0) (hp' : p ≠ ⊤) {v : V} (h₀ : ∀ t, v ∈ F₀ t) (h₁ : ∀ t, v ∈ F₁ t) :
    ∃ ξ : sections hasStripLikeEnds_empty (stripWeight hτ hτ' δ) F₀ F₁ p,
      (fun x => (ξ.1 x).1) =ᵐ[volume.restrict strip] (fun x => Real.exp (δ * τ x.2) • v) ∧
      cauchyRiemann hasStripLikeEnds_empty (stripWeight hτ hτ' δ) F₀ F₁ p ξ = 0 := by
  obtain ⟨ξ, hξ, h⟩ := exists_mem_const hτ hτ' hδ hp' h₀ h₁
  refine ⟨⟨ξ, hξ⟩, h.mono fun x hx => congrArg Prod.fst hx, Lp.ext ?_⟩
  have h2 := area_absolutelyContinuous (P₀ := ∅) (P₁ := ∅) (ρ := fun _ => 1)
  rw [show domain ∅ ∅ = strip by simp [domain]] at h2
  filter_upwards [coeFn_cauchyRiemann ⟨ξ, hξ⟩, h2.ae_le h, Lp.coeFn_zero V p (area ∅ ∅ fun _ => 1)]
    with x k₁ k₂ k₃
  rw [k₁, k₂, k₃]
  simp

/-- Without punctures and without weight the operator is the one of the strip, up to the term of
order zero. -/
theorem cauchyRiemann_empty {d : ℕ} {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hD : IsCauchyRiemannOperator A D) (ξ : sections hasStripLikeEnds_empty 0 F₀ F₁ p)
    (η : stripBoundarySpace F₀ F₁ p) (h : ξ.1 =ᵐ[volume.restrict strip] η.1) :
    (fun x => cauchyRiemann hasStripLikeEnds_empty 0 F₀ F₁ p ξ x + A x (η.1 x).1)
      =ᵐ[volume.restrict strip] D η := by
  have h1 := hasStripLikeEnds_empty.ae_restrict_of_area (coeFn_cauchyRiemann ξ)
  rw [show domain ∅ ∅ = strip by simp [domain]] at h1
  filter_upwards [h1, hD η, h] with x h1 h2 h3
  rw [h1, h2, h3]

omit [NormedSpace ℂ V] in
/-- The product rule for a weak derivative of a continuous map and a function that is smooth inside
the domain. -/
theorem hasWeakPartial_smul [NormedSpace ℝ V] {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (interior U)) (hf : ContinuousOn f (interior U))
    (h : HasWeakPartial U v f g) :
    HasWeakPartial U v (fun x => φ x • f x) fun x => φ x • g x + fderiv ℝ φ x v • f x := by
  intro w hw hc hs
  have hφ' : ∀ x ∈ interior U, ContDiffAt ℝ ∞ φ x := fun x hx =>
    hφ.contDiffAt (isOpen_interior.mem_nhds hx)
  have h0 : ContDiff ℝ ∞ fun x => w x * φ x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport w
    · exact hw.contDiffAt.mul (hφ' x (hs hx))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  obtain ⟨h1, h2, h3⟩ := h _ h0 hc.mul_right ((tsupport_mul_subset_left).trans hs)
  have h4 : ∀ x, fderiv ℝ (fun y => w y * φ y) x v • f x =
      fderiv ℝ w x v • φ x • f x + w x • fderiv ℝ φ x v • f x := fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [fderiv_fun_mul (hw.differentiable (by simp) x)
        ((hφ' x (hs hx)).differentiableAt (by simp))]
      simp only [add_apply, smul_apply, smul_eq_mul, smul_smul, ← add_smul]
      ring_nf
    · have h5 := notMem_tsupport_iff_eventuallyEq.1 hx
      have h6 : (fun y => w y * φ y) =ᶠ[nhds x] fun _ => 0 := h5.mono fun y hy => by simp [hy]
      rw [h6.fderiv_eq, h5.fderiv_eq, h5.eq_of_nhds]
      simp
  have h5 : IntegrableOn (fun x => w x • fderiv ℝ φ x v • f x) U := by
    refine (((hw.continuous.continuousOn.smul (ContinuousOn.smul (fun x hx => ?_)
      (hf.mono hs))).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
      fun x hx => ?_).integrableOn
    · exact (((hφ' x (hs hx)).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).continuousWithinAt
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h6 : IntegrableOn (fun x => fderiv ℝ w x v • φ x • f x) U :=
    (h2.sub h5).congr (ae_of_all _ fun x => by simp [h4])
  refine ⟨(h1.add h5).congr (ae_of_all _ fun x => by simp [smul_smul]), h6, ?_⟩
  have h7 := integral_add h6 h5
  simp only [← h4] at h7
  simp only [smul_add, smul_smul] at h1 h3 h5 h7 ⊢
  rw [integral_add h1 h5, h3, h7]
  abel

/-- **The weight as a term of order zero**: the operator with the weight `e^σ` takes a section `u`
to `∂̄ η - (∂̄ σ) η` for the product `η = e^σ u`. -/
theorem exists_weight (ξ : sections hρ σ F₀ F₁ p) :
    ∃ η η₀ η₁ : ℝ × ℝ → V, HasWeakPartial (domain P₀ P₁) (1, 0) η η₀ ∧
      HasWeakPartial (domain P₀ P₁) (0, 1) η η₁ ∧ (∀ᵐ x ∂area P₀ P₁ ρ, (ξ.1 x).1 = η x) ∧
      cauchyRiemann hρ σ F₀ F₁ p ξ =ᵐ[area P₀ P₁ ρ] fun x =>
        (ρ x)⁻¹ • (η₀ x + Complex.I • η₁ x -
          (fderiv ℝ σ x (1, 0) + fderiv ℝ σ x (0, 1) * Complex.I) • η x) := by
  obtain ⟨u, u₀, u₁, hu, h₀, h₁, h, -⟩ := ξ.2
  have h : ∀ᵐ x ∂area P₀ P₁ ρ, ξ.1 x = _ := area_absolutelyContinuous.ae_le h
  have hσ : ContDiffOn ℝ ∞ σ (interior (domain P₀ P₁)) := σ.contDiffOn.mono interior_subset
  have hw := fun {v : ℝ × ℝ} {g : ℝ × ℝ → V} (h : HasWeakPartial (domain P₀ P₁) v u g) =>
    hasWeakPartial_smul hσ.exp (hu.mono interior_subset) h
  refine ⟨_, _, _, hw h₀, hw h₁, h.mono fun x hx => congrArg Prod.fst hx, ?_⟩
  have hd : ∀ᵐ x ∂volume.restrict (domain P₀ P₁), ∀ v,
      fderiv ℝ (fun x => Real.exp (σ x)) x v = Real.exp (σ x) * fderiv ℝ σ x v := by
    have h : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) =ᵐ[volume] Icc 0 1 ×ˢ univ :=
      Measure.set_prod_ae_eq Ioo_ae_eq_Icc .rfl
    have h' : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), x ∈ Ioo 0 1 ×ˢ univ :=
      Measure.restrict_congr_set h ▸ ae_restrict_mem (measurableSet_Ioo.prod .univ)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset h'] with x hx v
    have hx' : x ∈ interior (domain P₀ P₁) := by
      refine interior_maximal (fun y hy => ?_) (isOpen_Ioo.prod isOpen_univ) hx
      have h2 := hy.1.1
      have h3 := hy.1.2
      simp [domain, h2.le, h3.le, h2.ne', h3.ne]
    have h2 := ((hσ.contDiffAt (isOpen_interior.mem_nhds hx')).differentiableAt
      (by simp)).hasFDerivAt.exp.fderiv
    simpa using congrArg (· v) h2
  filter_upwards [coeFn_cauchyRiemann ξ, h, area_absolutelyContinuous.ae_le hd] with x k₁ k₂ k₃
  rw [k₁, k₂]
  simp only [k₃, Prod.smul_snd, Prod.smul_fst, ← Complex.coe_smul, Complex.ofReal_mul]
  module

end Published2.PuncturedStrip.CauchyRiemannSanity
