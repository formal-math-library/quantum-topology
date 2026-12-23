/-
Tests for real linear Cauchy-Riemann operators.
-/
import Canon.Published2.CauchyRiemannType
import Canon.FloerAnalysis.CauchyRiemann
import Canon.FloerAnalysis.SobolevStrip.Sanity
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.FloerAnalysis.StripModel.StripJets
import Mathlib.MeasureTheory.Function.Holder

/-!
# Tests for real linear Cauchy-Riemann operators

* For the constant structure `i` and the strip with boundary conditions the operator is the one of
  `FloerAnalysis.IsCauchyRiemannOperator`.
* It is determined by its coefficients, it exists when they are bounded and measurable, and on a
  differentiable map with compact support it is the classical one.
* It satisfies the Leibniz rule.
* A value: for the structure `-i` and the term `A = 1` the coordinate `s + i t` is sent to
  `2 + s + i t`.
* Non-examples: an operator with `J = 0`; an operator on a space of triples that are not a map and
  its derivatives.
-/

noncomputable section

namespace Published2.CauchyRiemannTypeSanity

open CauchyRiemannType FloerAnalysis FloerAnalysis.StripModel MeasureTheory Set SobolevStripSanity

open scoped ContDiff ENNReal

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {U : Set (ℝ × ℝ)} {S : Submodule ℝ (Lp (V × V × V) p (volume.restrict U))}
  {J A : ℝ × ℝ → V →L[ℝ] V}

/-- There is at most one operator with given coefficients. -/
theorem isRealCauchyRiemann_unique {D D' : S →L[ℝ] Lp V p (volume.restrict U)}
    (h : IsRealCauchyRiemann J A D) (h' : IsRealCauchyRiemann J A D') : D = D' :=
  ContinuousLinearMap.ext fun ξ => Lp.ext ((h.2.2 ξ).trans (h'.2.2 ξ).symm)

/-- For bounded measurable coefficients the operator exists. -/
theorem exists_isRealCauchyRiemann (hS : S ≤ sobolevSpace V U p)
    (hJ : ∀ x ∈ U, ∀ v, J x (J x v) = -v) (hJm : AEStronglyMeasurable J (volume.restrict U))
    (hAm : AEStronglyMeasurable A (volume.restrict U)) (hU : MeasurableSet U) {C : ℝ}
    (hC : ∀ x ∈ U, ‖J x‖ ≤ C ∧ ‖A x‖ ≤ C) :
    ∃ D : S →L[ℝ] Lp V p (volume.restrict U), IsRealCauchyRiemann J A D := by
  have hJ' := memLp_top_of_bound hJm C ((ae_restrict_mem hU).mono fun x hx => (hC x hx).1)
  have hA' := memLp_top_of_bound hAm C ((ae_restrict_mem hU).mono fun x hx => (hC x hx).2)
  let B := ContinuousLinearMap.id ℝ (V →L[ℝ] V)
  let μ := volume.restrict U
  let D₁ := ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ
  let D₂ := ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ
  let D₀ := (ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ
  refine ⟨(D₁ + (B.holderL μ ∞ p p (hJ'.toLp J)).comp D₂ +
    (B.holderL μ ∞ p p (hA'.toLp A)).comp D₀).comp S.subtypeL, hS, hJ, fun ξ => ?_⟩
  filter_upwards [Lp.coeFn_add (D₁ ξ.1 + B.holderL μ ∞ p p (hJ'.toLp J) (D₂ ξ.1))
      (B.holderL μ ∞ p p (hA'.toLp A) (D₀ ξ.1)),
    Lp.coeFn_add (D₁ ξ.1) (B.holderL μ ∞ p p (hJ'.toLp J) (D₂ ξ.1)),
    ContinuousLinearMap.coeFn_compLp ((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) ξ.1,
    ContinuousLinearMap.coeFn_compLp ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) ξ.1,
    ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.fst ℝ V (V × V)) ξ.1,
    B.coeFn_holder (r := p) (hJ'.toLp J) (D₂ ξ.1), B.coeFn_holder (r := p) (hA'.toLp A) (D₀ ξ.1),
    hJ'.coeFn_toLp, hA'.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine h₁.trans (congrArg₂ (· + ·) (h₂.trans (congrArg₂ (· + ·) h₃ ?_)) ?_)
  · exact h₆.trans (by rw [h₈]; exact congrArg (J x) h₄)
  · exact h₇.trans (by rw [h₉]; exact congrArg (A x) h₅)

/-- On a differentiable map with compact support the operator is the classical one. -/
theorem apply_jet {D : S →L[ℝ] Lp V p (volume.restrict U)} (h : IsRealCauchyRiemann J A D) (ξ : S)
    {f : ℝ × ℝ → V}
    (hξ : ⇑(ξ : Lp (V × V × V) p (volume.restrict U)) =ᵐ[volume.restrict U] jet f) :
    ⇑(D ξ) =ᵐ[volume.restrict U] fun x =>
      fderiv ℝ f x (1, 0) + J x (fderiv ℝ f x (0, 1)) + A x (f x) := by
  filter_upwards [h.2.2 ξ, hξ] with x hx hx'
  rw [hx, hx', jet]

/-- The condition `J ^ 2 = -1` is part of the notion: `ξ ↦ ∂ξ/∂s + A ξ` is no such operator. -/
theorem not_isRealCauchyRiemann_zero [Nontrivial V] (hU : U.Nonempty)
    (D : S →L[ℝ] Lp V p (volume.restrict U)) : ¬ IsRealCauchyRiemann 0 A D := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (neg_eq_zero.1 (h x hx v).symm)

/-- **The Leibniz rule.**  For a smooth real function `f` with compact support, `D (f ξ)` is
`f D ξ + (∂f/∂s) ξ + (∂f/∂t) J ξ`. -/
theorem leibniz (hU : MeasurableSet U) {D : sobolevSpace V U p →L[ℝ] Lp V p (volume.restrict U)}
    (h : IsRealCauchyRiemann J A D) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ξ : sobolevSpace V U p) : ∃ η : sobolevSpace V U p,
      (fun x => ((η : Lp (V × V × V) p (volume.restrict U)) x).1) =ᵐ[volume.restrict U]
          (fun x => f x • ((ξ : Lp (V × V × V) p (volume.restrict U)) x).1) ∧
        ⇑(D η) =ᵐ[volume.restrict U] fun x => f x • D ξ x +
          (fderiv ℝ f x (1, 0) • ((ξ : Lp (V × V × V) p (volume.restrict U)) x).1 +
            fderiv ℝ f x (0, 1) • J x ((ξ : Lp (V × V × V) p (volume.restrict U)) x).1) := by
  have hd (v : ℝ × ℝ) : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C₀, h₀⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, h₁⟩ := (hd (1, 0)).bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨C₂, h₂⟩ := (hd (0, 1)).bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) _)
  let g := (ξ : Lp (V × V × V) p (volume.restrict U))
  have hg : MemLp g p (volume.restrict U) := Lp.memLp g
  have hg₀ := continuous_fst.comp_aestronglyMeasurable hg.1
  have hg₁ := (continuous_fst.comp continuous_snd).comp_aestronglyMeasurable hg.1
  have hg₂ := (continuous_snd.comp continuous_snd).comp_aestronglyMeasurable hg.1
  have hm : MemLp (fun x => (f x • (g x).1, f x • (g x).2.1 + fderiv ℝ f x (1, 0) • (g x).1,
      f x • (g x).2.2 + fderiv ℝ f x (0, 1) • (g x).1)) p (volume.restrict U) := by
    refine hg.of_le_mul (c := C₀ + C₁ + C₂) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hf.continuous.aestronglyMeasurable.smul hg₀).prodMk
        (((hf.continuous.aestronglyMeasurable.smul hg₁).add
          ((hd _).aestronglyMeasurable.smul hg₀)).prodMk
          ((hf.continuous.aestronglyMeasurable.smul hg₂).add
            ((hd _).aestronglyMeasurable.smul hg₀)))
    · have n₀ : ‖(g x).1‖ ≤ ‖g x‖ := norm_fst_le _
      have n₁ : ‖(g x).2.1‖ ≤ ‖g x‖ := (norm_fst_le _).trans (norm_snd_le _)
      have n₂ : ‖(g x).2.2‖ ≤ ‖g x‖ := (norm_snd_le _).trans (norm_snd_le _)
      have b (a : ℝ) (C : ℝ) (v : V) (ha : ‖a‖ ≤ C) (hv : ‖v‖ ≤ ‖g x‖) : ‖a • v‖ ≤ C * ‖g x‖ := by
        rw [norm_smul]
        gcongr
        exact (norm_nonneg a).trans ha
      have p₁ : 0 ≤ C₁ * ‖g x‖ := mul_nonneg ((norm_nonneg _).trans (h₁ x)) (norm_nonneg _)
      have p₂ : 0 ≤ C₂ * ‖g x‖ := mul_nonneg ((norm_nonneg _).trans (h₂ x)) (norm_nonneg _)
      have q₀ := b _ _ _ (h₀ x) n₀
      have q₁ := b _ _ _ (h₀ x) n₁
      have q₂ := b _ _ _ (h₀ x) n₂
      have r₁ := b _ _ _ (h₁ x) n₀
      have r₂ := b _ _ _ (h₂ x) n₀
      rw [add_mul, add_mul]
      refine norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · exact (norm_add_le _ _).trans (by linarith)
      · exact (norm_add_le _ _).trans (by linarith)
  have hl : LocallyIntegrable (fun x => (g x).1) (volume.restrict U) :=
    (hg.of_le hg₀ (Filter.Eventually.of_forall fun x => norm_fst_le _)).locallyIntegrable Fact.out
  have hw (v : ℝ × ℝ) (g' : ℝ × ℝ → V) (hv : HasWeakPartial U v (fun x => (g x).1) g') :
      HasWeakPartial U v (fun x => f x • (g x).1) fun x => f x • g' x + fderiv ℝ f x v • (g x).1 :=
    LP.hasWeakPartial_smul hU subset_rfl isClosed_univ (by simp) hf (by simp) hl hv
  have he := hm.coeFn_toLp
  have hη : hm.toLp _ ∈ sobolevSpace V U p :=
    ⟨(hw _ _ ξ.2.1).congr (he.mono fun x hx => congrArg Prod.fst hx.symm)
        (he.mono fun x hx => congrArg (fun q => q.2.1) hx.symm),
      (hw _ _ ξ.2.2).congr (he.mono fun x hx => congrArg Prod.fst hx.symm)
        (he.mono fun x hx => congrArg (fun q => q.2.2) hx.symm)⟩
  refine ⟨⟨_, hη⟩, he.mono fun x hx => congrArg Prod.fst hx, ?_⟩
  filter_upwards [h.2.2 ⟨_, hη⟩, h.2.2 ξ, he] with x h₃ h₄ h₅
  rw [h₃, h₄, h₅]
  simp only [map_add, map_smul, smul_add]
  abel

end General

/-- The library's operator.  For the constant structure `i` on `ℂ^d` and the strip with boundary
conditions this is `FloerAnalysis.IsCauchyRiemannOperator`. -/
theorem isRealCauchyRiemann_I_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D : stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)} :
    IsRealCauchyRiemann (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) A D ↔
      IsCauchyRiemannOperator A D := by
  refine ⟨fun h => h.2.2, fun h => ⟨fun ξ hξ => hξ.1, fun _ _ v => ?_, h⟩⟩
  simp [smul_smul]

/-- For the conjugate structure `-i` of the plane and the term `A = 1`, the coordinate `s + i t` is
sent to `2 + s + i t` where it is not cut off. -/
theorem exists_value {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ (ξ : sobolevSpace ℂ strip p)
      (D : sobolevSpace ℂ strip p →L[ℝ] Lp ℂ p (volume.restrict strip)),
      ⇑(ξ : Lp (ℂ × ℂ × ℂ) p (volume.restrict strip)) =ᵐ[volume.restrict strip]
          jet (fun x => bump 0 x • Complex.equivRealProdCLM.symm x) ∧
        IsRealCauchyRiemann (fun _ => (-Complex.I) • ContinuousLinearMap.id ℝ ℂ)
          (fun _ => ContinuousLinearMap.id ℝ ℂ) D ∧
        ⇑(D ξ) =ᵐ[volume.restrict box] fun x => 2 + Complex.equivRealProdCLM.symm x := by
  obtain ⟨hg, hc⟩ := contDiff_bump_smul 0
    (Complex.equivRealProdCLM.symm.contDiff : ContDiff ℝ ∞ Complex.equivRealProdCLM.symm)
  obtain ⟨ξ, hξ, he⟩ := exists_mem_sobolevSpace_of_contDiff hg hc strip p
  obtain ⟨D, hD⟩ := exists_isRealCauchyRiemann (S := sobolevSpace ℂ strip p) (C := 1) le_rfl
    (J := fun _ => (-Complex.I) • ContinuousLinearMap.id ℝ ℂ)
    (A := fun _ => ContinuousLinearMap.id ℝ ℂ) (fun _ _ v => by simp [← mul_assoc])
    aestronglyMeasurable_const aestronglyMeasurable_const
    (measurableSet_Icc.prod MeasurableSet.univ) (fun x _ => ⟨by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le⟩)
  refine ⟨⟨ξ, hξ⟩, D, he, hD, ?_⟩
  have h := ae_restrict_of_ae_restrict_of_subset
    (box_subset_interior_strip.trans interior_subset) (apply_jet hD ⟨ξ, hξ⟩ he)
  filter_upwards [h, ae_restrict_mem isOpen_box.measurableSet] with x hx hm
  rw [hx, fderiv_bump_smul _ hm, bump_eq_one hm, one_smul, ContinuousLinearEquiv.fderiv]
  simp [Complex.equivRealProdCLM_symm_apply]
  norm_num

/-- The recorded derivatives are weak derivatives: there is no such operator on the space of all
triples in `L^p`. -/
theorem not_isRealCauchyRiemann_top {p : ℝ≥0∞} [Fact (1 ≤ p)] {J A : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (D : (⊤ : Submodule ℝ (Lp (ℂ × ℂ × ℂ) p (volume.restrict strip))) →L[ℝ]
      Lp ℂ p (volume.restrict strip)) : ¬ IsRealCauchyRiemann J A D := by
  rintro ⟨h, -⟩
  obtain ⟨w, hw, hc, hs, hpos⟩ := exists_test
  have hm : MemLp (fun x : ℝ × ℝ => ((0 : ℂ), ((bump 0 x : ℝ) : ℂ), (0 : ℂ))) p
      (volume.restrict strip) :=
    MemLp.restrict _ (Continuous.memLp_of_hasCompactSupport
      (continuous_const.prodMk ((Complex.continuous_ofReal.comp (bump 0).continuous).prodMk
        continuous_const)) ((bump 0).hasCompactSupport.comp_left
          (g := fun r : ℝ => ((0 : ℂ), (r : ℂ), (0 : ℂ))) rfl))
  have h1 : HasWeakPartial strip (1, 0) (fun _ => (0 : ℂ)) fun x => ((bump 0 x : ℝ) : ℂ) :=
    (h (Submodule.mem_top (x := hm.toLp _))).1.congr
      (hm.coeFn_toLp.mono fun x hx => congrArg Prod.fst hx)
      (hm.coeFn_toLp.mono fun x hx => congrArg (fun q => q.2.1) hx)
  have h2 := (h1 w hw hc (hs.trans box_subset_interior_strip)).2.2
  have h3 : ∀ x, w x • ((bump 0 x : ℝ) : ℂ) = (w x : ℂ) := fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [bump_eq_one (hs hx), Complex.ofReal_one, Complex.real_smul, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [setIntegral_smul_eq (hs.trans (box_subset_interior_strip.trans interior_subset)),
    integral_congr_ae (Filter.Eventually.of_forall h3), integral_complex_ofReal] at h2
  simp only [smul_zero, integral_zero, neg_zero, Complex.ofReal_eq_zero] at h2
  exact hpos.ne' h2

end Published2.CauchyRiemannTypeSanity

end
