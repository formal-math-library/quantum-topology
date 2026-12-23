import Canon.AlgebraicGeometry.DModule.Tempered
import Canon.AlgebraicGeometry.DModule.Tempered.Sanity
import Canon.AlgebraicGeometry.DModule.Transfer


open scoped Manifold ContDiff Distributions
open TopologicalSpace CategoryTheory Opposite Set

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.DModule.Tempered

section MulTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

def mulTestFun (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (f : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨fun z => a z * f z, by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ Ω
    · exact (ha.contDiffAt (Ω.isOpen.mem_nhds hz)).mul (f.contDiff.contDiffAt)
    · have hf : (f : E → ℝ) =ᶠ[nhds z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hz (f.tsupport_subset h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hf] with y hy
      simp only [hy, Pi.zero_apply, mul_zero],
    f.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans f.tsupport_subset⟩

@[simp]
theorem mulTestFun_apply (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (f : 𝓓(Ω, ℝ)) (z : E) :
    mulTestFun a ha f z = a z * f z :=
  rfl

def mulSupportedCLM (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (K : Compacts E)
    (hK : (K : Set E) ⊆ Ω) : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓_{K}(E, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f z => a z * f z)
    (fun f g z => by simp only [FunLike.coe_add, Pi.add_apply, mul_add])
    (fun c f z => by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun f => (mulTestFun a ha (TestFunction.ofSupportedIn hK f)).contDiff)
    (fun f z hz => by simp only [f.zero_on_compl hz, mul_zero, Pi.zero_apply])
    (fun i _ => by
      have hu : UniqueDiffOn ℝ (Ω : Set E) := Ω.isOpen.uniqueDiffOn
      have hb : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ (K : Set E),
          ‖iteratedFDerivWithin ℝ j a Ω x‖ ≤ B := fun j => by
        obtain ⟨B, hB⟩ := K.isCompact.exists_bound_of_continuousOn
          (f := iteratedFDerivWithin ℝ j a Ω)
          ((ha.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hu).mono hK)
        exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
      choose B hB0 hB using hb
      refine ⟨Finset.range (i + 1), ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B j,
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hB0 j), fun f x hx => ?_⟩
      have hxΩ : x ∈ (Ω : Set E) := hK hx
      have hfΩ : ContDiffOn ℝ ∞ (f : E → ℝ) Ω := f.contDiff.contDiffOn
      rw [← iteratedFDerivWithin_of_isOpen i Ω.isOpen hxΩ]
      refine (norm_iteratedFDerivWithin_mul_le ha hfΩ hu hxΩ (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [iteratedFDerivWithin_of_isOpen (i - j) Ω.isOpen hxΩ]
      have h₁ := hB j x hx
      have h₂ : ‖iteratedFDeriv ℝ (i - j) (f : E → ℝ) x‖ ≤
          ((Finset.range (i + 1)).sup fun k => N[ℝ]_{K, k}) f :=
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
          (Seminorm.le_finset_sup_apply
            (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le i j))))
      gcongr
      exact mul_nonneg (Nat.cast_nonneg _) (hB0 j))

def mulTestCLM (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  TestFunction.mkCLM ℝ (mulTestFun a ha)
    (fun f g => TestFunction.ext fun z => by simp only [mulTestFun_apply,
      FunLike.coe_add, Pi.add_apply, mul_add])
    (fun c f => TestFunction.ext fun z => by
      simp only [mulTestFun_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun K hK => by
      have : mulTestFun a ha ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedIn hK ∘ mulSupportedCLM a ha K hK := rfl
      rw [this]
      exact (TestFunction.continuous_ofSupportedIn hK).comp (mulSupportedCLM a ha K hK).continuous)

@[simp]
theorem mulTestCLM_apply (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (f : 𝓓(Ω, ℝ)) (z : E) :
    mulTestCLM a ha f z = a z * f z :=
  rfl

end MulTest

section MulDist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

def mulDist (a b : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun u := (mulTestCLM a ha).precompCompactConvergenceCLM ℂ u +
    Complex.I • (mulTestCLM b hb).precompCompactConvergenceCLM ℂ u
  map_add' u v := DFunLike.ext _ _ fun χ => by
    change u (mulTestCLM a ha χ) + v (mulTestCLM a ha χ) +
        Complex.I * (u (mulTestCLM b hb χ) + v (mulTestCLM b hb χ)) =
      u (mulTestCLM a ha χ) + Complex.I * u (mulTestCLM b hb χ) +
        (v (mulTestCLM a ha χ) + Complex.I * v (mulTestCLM b hb χ))
    ring
  map_smul' c u := DFunLike.ext _ _ fun χ => by
    change c * u (mulTestCLM a ha χ) + Complex.I * (c * u (mulTestCLM b hb χ)) =
      c * (u (mulTestCLM a ha χ) + Complex.I * u (mulTestCLM b hb χ))
    ring

theorem mulDist_apply (a b : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (u : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℝ)) :
    mulDist a b ha hb u χ = u (mulTestCLM a ha χ) + Complex.I * u (mulTestCLM b hb χ) :=
  rfl

end MulDist

section Density

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

open scoped Classical in
def densExt {U : Opens M} (ρ : U → ℂ) (w : M) : ℂ :=
  if h : w ∈ U then ρ ⟨w, h⟩ else 0

def densChart {U : Opens M} (ρ : U → ℂ) (x : M) (z : E) : ℂ :=
  densExt ρ ((extChartAt I x).symm z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem tangentCoordChange_det_ne_zero {y y' : M} (h : y' ∈ (extChartAt I y).source) :
    (tangentCoordChange I y y' y').det ≠ 0 := by
  have hs : y' ∈ (extChartAt I y').source := mem_extChartAt_source y'
  have hc : (tangentCoordChange I y y' y' : E →ₗ[ℝ] E) ∘ₗ
      (tangentCoordChange I y' y y' : E →ₗ[ℝ] E) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    rw [tangentCoordChange_comp (I := I) ⟨⟨hs, h⟩, hs⟩, tangentCoordChange_self hs]
  have := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, LinearMap.det_id] at this
  exact left_ne_zero_of_mul_eq_one this

variable (M) in
abbrev idDensity (U : Opens M) :=
  relativeDensitySections I M I M (ContinuousMap.id M) U

theorem densChart_contDiffOn {U : Opens M} (ρ : idDensity I M U) (x : M) :
    ContDiffOn ℝ ∞ (densChart I ρ.1 x) (distributionChartDomain I M x U) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hzt, hzU⟩ := hz
  set y := (extChartAt I x).symm z with hy
  obtain ⟨g, hg, hev⟩ := ρ.2 ⟨y, hzU⟩
  have hys : y ∈ (extChartAt I x).source := (extChartAt I x).map_target hzt
  have hev' : ∀ᶠ y' in nhds y, y' ∈ (extChartAt I y).source → ∀ hy' : y' ∈ U,
      ρ.1 ⟨y', hy'⟩ = g (extChartAt I y y') := by
    filter_upwards [hev] with y' h hy'src hy'
    have h' := h hy'
    simp only [ContinuousMap.id_apply] at h'
    rw [div_self (abs_ne_zero.2 (tangentCoordChange_det_ne_zero I hy'src)), Complex.ofReal_one,
      mul_one] at h'
    exact h'
  have hsrc : ((extChartAt I x).symm ≫ extChartAt I y).source ∈ nhds z := by
    rw [PartialEquiv.trans_source]
    refine ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (isOpen_extChartAt_source y)).mem_nhds ⟨hzt, mem_extChartAt_source y⟩
  have htr : ContDiffAt ℝ ∞ (extChartAt I y ∘ (extChartAt I x).symm) z :=
    ((contDiffOn_ext_coord_change (n := ω) y x).contDiffAt hsrc).of_le le_top
  have hgz : ContDiffAt ℝ ∞ g ((extChartAt I y ∘ (extChartAt I x).symm) z) :=
    hg.contDiffAt.of_le le_top
  refine (hgz.comp z htr).congr_of_eventuallyEq ?_
  have hsymm : Filter.Tendsto (extChartAt I x).symm (nhds z) (nhds y) :=
    (continuousAt_extChartAt_symm'' hzt)
  have hU : ∀ᶠ z' in nhds z, (extChartAt I x).symm z' ∈ U :=
    hsymm.eventually (U.isOpen.mem_nhds hzU)
  have hS : ∀ᶠ z' in nhds z, (extChartAt I x).symm z' ∈ (extChartAt I y).source :=
    hsymm.eventually ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
  filter_upwards [hsymm.eventually hev', hU, hS] with z' h1 h2 h3
  simp only [densChart, densExt, dif_pos h2, Function.comp_apply]
  exact h1 h3 h2

def densRe {U : Opens M} (ρ : idDensity I M U) (x : M) (z : E) : ℝ := (densChart I ρ.1 x z).re

def densIm {U : Opens M} (ρ : idDensity I M U) (x : M) (z : E) : ℝ := (densChart I ρ.1 x z).im

theorem densRe_contDiffOn {U : Opens M} (ρ : idDensity I M U) (x : M) :
    ContDiffOn ℝ ∞ (densRe I ρ x) (distributionChartDomain I M x U) :=
  Complex.reCLM.contDiff.comp_contDiffOn (densChart_contDiffOn I ρ x)

theorem densIm_contDiffOn {U : Opens M} (ρ : idDensity I M U) (x : M) :
    ContDiffOn ℝ ∞ (densIm I ρ x) (distributionChartDomain I M x U) :=
  Complex.imCLM.contDiff.comp_contDiffOn (densChart_contDiffOn I ρ x)

end Density

section DensMul

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

def densMul (U : Opens M) (ρ : idDensity I M U) :
    distributionSections I M U →ₗ[ℂ] distributionSections I M U where
  toFun u := ⟨fun x => mulDist (densRe I ρ x) (densIm I ρ x) (densRe_contDiffOn I ρ x)
      (densIm_contDiffOn I ρ x) (u.1 x), by
    intro x y χ ψ h₁ h₂ h₃
    have hag : ∀ (g : ℂ → ℝ) (z : E), z ∈ distributionChartDomain I M x U →
        (extChartAt I x).symm z ∈ (chartAt H y).source →
        g (densChart I ρ.1 y (extChartAt I y ((extChartAt I x).symm z))) =
          g (densChart I ρ.1 x z) := fun g z _ hzy => by
      simp only [densChart]
      rw [(extChartAt I y).left_inv (by rwa [extChartAt_source])]
    have key : ∀ (a : M → E → ℝ) (ha : ∀ w, ContDiffOn ℝ ∞ (a w) (distributionChartDomain I M w U)),
        (∀ z, z ∈ distributionChartDomain I M x U →
          (extChartAt I x).symm z ∈ (chartAt H y).source →
          a y (extChartAt I y ((extChartAt I x).symm z)) = a x z) →
        u.1 y (mulTestCLM (a y) (ha y) χ) = u.1 x (mulTestCLM (a x) (ha x) ψ) := by
      intro a ha hA
      refine u.2 x y _ _ ((tsupport_mul_subset_right (f := a y) (g := ⇑χ)).trans h₁)
        ((tsupport_mul_subset_right (f := a x) (g := ⇑ψ)).trans h₂) fun z hz hzy => ?_
      simp only [mulTestCLM_apply, h₃ z hz hzy, hA z hz hzy]
      ring
    rw [mulDist_apply, mulDist_apply,
      key (densRe I ρ) (densRe_contDiffOn I ρ) fun z hz hzy => hag Complex.re z hz hzy,
      key (densIm I ρ) (densIm_contDiffOn I ρ) fun z hz hzy => hag Complex.im z hz hzy]⟩
  map_add' u v := Subtype.ext <| funext fun x => map_add _ (u.1 x) (v.1 x)
  map_smul' c u := Subtype.ext <| funext fun x => map_smul _ c (u.1 x)

theorem densMul_apply (U : Opens M) (ρ : idDensity I M U) (u : distributionSections I M U) (x : M)
    (χ : 𝓓(distributionChartDomain I M x U, ℝ)) :
    (densMul I U ρ u).1 x χ = u.1 x (mulTestCLM (densRe I ρ x) (densRe_contDiffOn I ρ x) χ) +
      Complex.I * u.1 x (mulTestCLM (densIm I ρ x) (densIm_contDiffOn I ρ x) χ) :=
  rfl

variable {I} in
def densRestrict {U V : Opens M} (h : V ≤ U) (ρ : idDensity I M U) : idDensity I M V :=
  ⟨fun x => ρ.1 ⟨x.1, h x.2⟩,
    (relativeDensityLocalPredicate I M I M (ContinuousMap.id M)).res (homOfLE h) ρ.1 ρ.2⟩

theorem restrict_apply {U V : Opens M} (h : V ≤ U) (u : distributionSections I M U) (x : M)
    (χ : 𝓓(distributionChartDomain I M x V, ℝ)) :
    (distributionRestrict h u).1 x χ = u.1 x (TestFunction.monoCLM ℝ χ) :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem mulTest_mono {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) (a₁ a₂ : E → ℝ) (ha₁ : ContDiffOn ℝ ∞ a₁ Ω₁)
    (ha₂ : ContDiffOn ℝ ∞ a₂ Ω₂) (hag : ∀ z ∈ Ω₁, a₁ z = a₂ z) (χ : 𝓓(Ω₁, ℝ)) :
    mulTestCLM a₂ ha₂ (TestFunction.monoCLM ℝ χ) =
      TestFunction.monoCLM ℝ (mulTestCLM a₁ ha₁ χ) := by
  refine TestFunction.ext fun z => ?_
  simp only [mulTestCLM_apply, TestFunction.monoCLM_apply, h, le_refl, and_self, if_true]
  by_cases hz : z ∈ Ω₁
  · rw [hag z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (χ.tsupport_subset h'), mul_zero,
      mul_zero]

theorem densMul_restrict {U V : Opens M} (h : V ≤ U) (ρ : idDensity I M U)
    (u : distributionSections I M U) :
    distributionRestrict h (densMul I U ρ u) =
      densMul I V (densRestrict h ρ) (distributionRestrict h u) := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have hle : distributionChartDomain I M x V ≤ distributionChartDomain I M x U :=
    fun z hz => ⟨hz.1, h hz.2⟩
  have hag : ∀ (g : ℂ → ℝ), ∀ z ∈ distributionChartDomain I M x V,
      g (densChart I (densRestrict h ρ).1 x z) = g (densChart I ρ.1 x z) := fun g z hz => by
    have hz2 : (extChartAt I x).symm z ∈ V := hz.2
    simp only [densChart, densExt, dif_pos hz2, dif_pos (h hz2)]
    rfl
  rw [restrict_apply, densMul_apply, densMul_apply, restrict_apply, restrict_apply,
    mulTest_mono hle (densRe I (densRestrict h ρ) x) (densRe I ρ x) _ _ (hag Complex.re),
    mulTest_mono hle (densIm I (densRestrict h ρ) x) (densIm I ρ x) _ _ (hag Complex.im)]

omit [IsManifold I ω M] [I.Boundaryless] in
theorem densExt_add {U : Opens M} (ρ ρ' : U → ℂ) (w : M) :
    densExt (ρ + ρ') w = densExt ρ w + densExt ρ' w := by
  simp only [densExt]
  split_ifs <;> simp

omit [IsManifold I ω M] [I.Boundaryless] in
theorem densExt_smul {U : Opens M} (c : ℂ) (ρ : U → ℂ) (w : M) :
    densExt (c • ρ) w = c * densExt ρ w := by
  simp only [densExt]
  split_ifs <;> simp

theorem densMul_add {U : Opens M} (ρ ρ' : idDensity I M U) (u : distributionSections I M U) :
    densMul I U (ρ + ρ') u = densMul I U ρ u + densMul I U ρ' u := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have hR : mulTestCLM (densRe I (ρ + ρ') x) (densRe_contDiffOn I (ρ + ρ') x) χ =
      mulTestCLM (densRe I ρ x) (densRe_contDiffOn I ρ x) χ +
        mulTestCLM (densRe I ρ' x) (densRe_contDiffOn I ρ' x) χ := TestFunction.ext fun z => by
    simp only [mulTestCLM_apply, densRe, densChart, Submodule.coe_add, densExt_add,
      Complex.add_re, FunLike.coe_add, Pi.add_apply]
    ring
  have hI : mulTestCLM (densIm I (ρ + ρ') x) (densIm_contDiffOn I (ρ + ρ') x) χ =
      mulTestCLM (densIm I ρ x) (densIm_contDiffOn I ρ x) χ +
        mulTestCLM (densIm I ρ' x) (densIm_contDiffOn I ρ' x) χ := TestFunction.ext fun z => by
    simp only [mulTestCLM_apply, densIm, densChart, Submodule.coe_add, densExt_add,
      Complex.add_im, FunLike.coe_add, Pi.add_apply]
    ring
  change _ = (densMul I U ρ u).1 x χ + (densMul I U ρ' u).1 x χ
  rw [densMul_apply, densMul_apply, densMul_apply, hR, hI, map_add, map_add]
  ring

theorem densMul_smul {U : Opens M} (c : ℂ) (ρ : idDensity I M U)
    (u : distributionSections I M U) :
    densMul I U (c • ρ) u = c • densMul I U ρ u := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have hR : mulTestCLM (densRe I (c • ρ) x) (densRe_contDiffOn I (c • ρ) x) χ =
      c.re • mulTestCLM (densRe I ρ x) (densRe_contDiffOn I ρ x) χ -
        c.im • mulTestCLM (densIm I ρ x) (densIm_contDiffOn I ρ x) χ :=
    TestFunction.ext fun z => by
      simp only [mulTestCLM_apply, densRe, densIm, densChart, Submodule.coe_smul_of_tower,
        densExt_smul, Complex.mul_re, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  have hI : mulTestCLM (densIm I (c • ρ) x) (densIm_contDiffOn I (c • ρ) x) χ =
      c.re • mulTestCLM (densIm I ρ x) (densIm_contDiffOn I ρ x) χ +
        c.im • mulTestCLM (densRe I ρ x) (densRe_contDiffOn I ρ x) χ :=
    TestFunction.ext fun z => by
      simp only [mulTestCLM_apply, densRe, densIm, densChart, Submodule.coe_smul_of_tower,
        densExt_smul, Complex.mul_im, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  change _ = c * (densMul I U ρ u).1 x χ
  rw [densMul_apply, densMul_apply, hR, hI, map_sub, map_add, map_smul, map_smul, map_smul,
    map_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  set A := u.1 x (mulTestCLM (densRe I ρ x) (densRe_contDiffOn I ρ x) χ)
  set B := u.1 x (mulTestCLM (densIm I ρ x) (densIm_contDiffOn I ρ x) χ)
  conv_rhs => rw [← Complex.re_add_im c]
  linear_combination (-(c.im : ℂ) * B) * Complex.I_sq

theorem densMul_tempered {W V : Opens M} (hV : V ≤ W) (hcl : closure (V : Set M) ⊆ W)
    (ρ : idDensity I M W) (u : distributionSections I M V) (hu : IsTemperedDistribution u) :
    IsTemperedDistribution (densMul I V (densRestrict hV ρ) u) := by
  intro p
  by_cases hp : p ∈ W
  · obtain ⟨W₀, hp₀, v, e⟩ := hu p
    refine ⟨W₀ ⊓ W, ⟨hp₀, hp⟩, densMul I (W₀ ⊓ W) (densRestrict inf_le_right ρ)
      (distributionRestrict inf_le_left v), ?_⟩
    have hle : V ⊓ (W₀ ⊓ W) ≤ V ⊓ W₀ := inf_le_inf_left V inf_le_left
    have e' := congrArg (distributionRestrict hle) e
    rw [restrict_restrict, restrict_restrict] at e'
    rw [densMul_restrict, densMul_restrict, restrict_restrict, e']
    rfl
  · exact tempered_of_notMem_closure I _ fun h => hp (hcl h)

end DensMul

section Integration

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

def idIntegrateFun (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) (W : Opens M)
    (ρ : idDensity I M W) (φ : temperedHomSections I F W) :
    temperedHomSections I
      ((TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.id M))).obj F) W :=
  ⟨fun V => densMul I V.1 (densRestrict V.2 ρ) ∘ₗ φ.1 V,
    fun V W₀ hV hW s => by
      change densMul I W₀ (densRestrict (hW.trans hV) ρ)
          (φ.1 ⟨W₀, hW.trans hV⟩ ((F.map (homOfLE hW).op).hom s)) =
        distributionRestrict hW (densMul I V (densRestrict hV ρ) (φ.1 ⟨V, hV⟩ s))
      exact (congrArg (densMul I W₀ (densRestrict (hW.trans hV) ρ)) (φ.2.1 V W₀ hV hW s)).trans
        (densMul_restrict I hW (densRestrict hV ρ) (φ.1 ⟨V, hV⟩ s)).symm,
    fun V h₁ h₂ h₃ s => densMul_tempered I V.2 h₂ ρ _ (φ.2.2 V h₁ h₂ h₃ s)⟩

def idIntegrate (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) (W : Opens M) :
    idDensity I M W →ₗ[ℂ] temperedHomSections I F W →ₗ[ℂ]
      temperedHomSections I
        ((TopCat.Presheaf.pushforward _ (TopCat.ofHom (ContinuousMap.id M))).obj F) W :=
  LinearMap.mk₂ ℂ (idIntegrateFun I F W)
    (fun ρ ρ' φ => Subtype.ext <| funext fun V => LinearMap.ext fun s => by
      change densMul I V.1 (densRestrict V.2 (ρ + ρ')) (φ.1 V s) =
        densMul I V.1 (densRestrict V.2 ρ) (φ.1 V s) +
          densMul I V.1 (densRestrict V.2 ρ') (φ.1 V s)
      exact densMul_add I (densRestrict V.2 ρ) (densRestrict V.2 ρ') (φ.1 V s))
    (fun c ρ φ => Subtype.ext <| funext fun V => LinearMap.ext fun s =>
      densMul_smul I c (densRestrict V.2 ρ) (φ.1 V s))
    (fun ρ φ ψ => Subtype.ext <| funext fun V => LinearMap.ext fun s =>
      map_add (densMul I V.1 (densRestrict V.2 ρ)) (φ.1 V s) (ψ.1 V s))
    (fun c ρ φ => Subtype.ext <| funext fun V => LinearMap.ext fun s =>
      map_smul (densMul I V.1 (densRestrict V.2 ρ)) c (φ.1 V s))

end Integration

section One

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

def oneDensity (U : Opens M) : idDensity I M U :=
  ⟨fun _ => 1, fun x => ⟨fun _ => 1, analyticAt_const, by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x.1] with y hy _
    simp only [ContinuousMap.id_apply]
    rw [div_self (abs_ne_zero.2 (tangentCoordChange_det_ne_zero I hy)), Complex.ofReal_one,
      mul_one]⟩⟩

theorem densMul_one (U : Opens M) (u : distributionSections I M U) :
    densMul I U (oneDensity I U) u = u := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have h1 : mulTestCLM (densRe I (oneDensity I U) x) (densRe_contDiffOn I _ x) χ = χ :=
    TestFunction.ext fun z => by
      by_cases hz : z ∈ distributionChartDomain I M x U
      · have hz2 : (extChartAt I x).symm z ∈ U := hz.2
        simp only [mulTestCLM_apply, densRe, densChart, densExt, dif_pos hz2, oneDensity,
          Complex.one_re, one_mul]
      · rw [mulTestCLM_apply, image_eq_zero_of_notMem_tsupport fun h' => hz (χ.tsupport_subset h'),
          mul_zero]
  have h0 : mulTestCLM (densIm I (oneDensity I U) x) (densIm_contDiffOn I _ x) χ = 0 :=
    TestFunction.ext fun z => by
      simp only [mulTestCLM_apply, densIm, densChart, densExt, oneDensity]
      split_ifs <;> simp
  rw [densMul_apply, h1, h0, map_zero, mul_zero, add_zero]

end One

end RT.Witnesses.AlgebraicGeometry.DModule.Tempered
