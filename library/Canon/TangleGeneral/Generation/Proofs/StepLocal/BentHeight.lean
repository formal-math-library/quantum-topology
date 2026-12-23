import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints

/-!
# The height near bent points which are not horizontal

At a bent point the sign of the derivative of the slope does not depend on the parameter, so a
horizontal bent point is level for one of the two signs.  Near a point of a family with slope not
zero the height is injective on each member.

## Main results

* `TangleGeneral.Generation.isLevelAt_one_or_neg_one`: horizontal bent points are level.
* `TangleGeneral.Generation.exists_injOn_height`: injective height off the horizontal points.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- **A horizontal bent point is level** for one of the two signs. -/
theorem isLevelAt_one_or_neg_one (hS : IsFibrewiseSubmanifold 1 S) {y w : Fin (k + 1) → ℝ}
    {ξ : Fin k → ℝ} {s : P} (hy : (y, s) ∈ S) (hb : IsBentAt (fibreSet S s) y w ξ)
    (h : IsLevelAt 0 (fibreSet S s) y) :
    IsLevelAt 1 (fibreSet S s) y ∨ IsLevelAt (-1) (fibreSet S s) y := by
  obtain ⟨O, W, g, τ, hO, -, hyW, hg, -, -, hback, hfac⟩ := exists_lineChart hS hy
  have hq := (hback _ hyW hy).1
  have key : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, c t ∈ fibreSet S s) → ∃ d : ℝ,
        deriv (pathSlope c) 0 = |d| * deriv (pathSlope fun a ↦ g (a, s)) (τ y) :=
    fun c hc h0 hd hA ↦ by
      obtain ⟨hα, hα1, he⟩ := hfac _ hyW hy c hc h0 hd hA
      have hG : ContDiffAt ℝ ∞ (fun a ↦ g (a, s)) (τ y) := hg.1 (τ y, s) hq
      have hh : horizontalCoords (deriv (fun a ↦ g (a, s)) (τ y)) ≠ 0 := fun h0' ↦ by
        have hv := he.deriv_eq.trans (((hG.differentiableAt (by simp)).hasDerivAt.scomp_of_eq
          (0 : ℝ) (hα.differentiableAt (by simp)).hasDerivAt (congrArg τ h0).symm).deriv)
        have hpos := (hb c hc h0 hd hA).1
        rw [hv, show horizontalCoords (deriv (fun t ↦ τ (c t)) 0 •
            deriv (fun a ↦ g (a, s)) (τ y)) = deriv (fun t ↦ τ (c t)) 0 •
            horizontalCoords (deriv (fun a ↦ g (a, s)) (τ y)) from rfl, h0', smul_zero,
          dotProduct_zero, mul_zero] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨-, -, e₃, -⟩ := pathSlope_data_of_comp hG hh hα (congrArg τ h0) hα1 he
      exact ⟨_, e₃⟩
  rcases le_total 0 (deriv (pathSlope fun a ↦ g (a, s)) (τ y)) with hs | hs
  · refine Or.inl fun c hc h0 hd hA ↦ ⟨(h c hc h0 hd hA).1, ?_⟩
    obtain ⟨d, e⟩ := key c hc h0 hd hA
    rw [one_mul, e]
    exact mul_nonneg (abs_nonneg d) hs
  · refine Or.inr fun c hc h0 hd hA ↦ ⟨(h c hc h0 hd hA).1, ?_⟩
    obtain ⟨d, e⟩ := key c hc h0 hd hA
    rw [neg_one_mul, e, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg d) hs

/-- **Injective height off the horizontal points.** Near a point of a family at which the slope is
not zero each member meets every height at most once. -/
theorem exists_injOn_height (hS : IsFibrewiseSubmanifold 1 S) {y : Fin (k + 1) → ℝ} {s : P}
    (hy : (y, s) ∈ S) (h : ¬ IsLevelAt 0 (fibreSet S s) y) :
    ∃ V ∈ 𝓝 (y, s), ∀ p ∈ V, ∀ p' ∈ V, p ∈ S → p' ∈ S → p.2 = p'.2 →
      p.1 (Fin.last k) = p'.1 (Fin.last k) → p = p' := by
  obtain ⟨O, W, g, τ, hO, hW, hyW, hg, hτ, -, hback, hfac⟩ := exists_lineChart hS hy
  have hq := (hback _ hyW hy).1
  let v : ℝ × P → ℝ := fun q ↦ fibreDeriv g q 1 (Fin.last k)
  have hv : ContinuousOn v O := (continuous_apply (Fin.last k)).comp_continuousOn
    ((hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))).continuousOn
  have hgd : ∀ q ∈ O, HasDerivAt (fun a ↦ g (a, q.2) (Fin.last k)) (v q) q.1 := fun q hq ↦
    hasDerivAt_pi.1 (hg.hasFDerivAt hq).hasDerivAt (Fin.last k)
  have h0 : v (τ y, s) ≠ 0 := fun hz ↦ h fun c hc h0 hd hA ↦ by
    obtain ⟨hα, -, he⟩ := hfac _ hyW hy c hc h0 hd hA
    have hv' := he.deriv_eq.trans (((hg.hasFDerivAt hq).hasDerivAt.scomp_of_eq
      (0 : ℝ) (hα.differentiableAt (by simp)).hasDerivAt (congrArg τ h0).symm).deriv)
    refine ⟨?_, by rw [zero_mul]⟩
    change deriv c 0 (Fin.last k) /
      √(horizontalCoords (deriv c 0) ⬝ᵥ horizontalCoords (deriv c 0)) = 0
    rw [hv', Pi.smul_apply]
    simp only [v] at hz
    rw [hz, smul_zero, zero_div]
  obtain ⟨I, hI, N, hN, hIN⟩ :=
    mem_nhds_prod_iff.1 ((hv.isOpen_inter_preimage hO isOpen_ne).mem_nhds
      (show (τ y, s) ∈ O ∩ v ⁻¹' {a | a ≠ 0} from ⟨hq, h0⟩))
  obtain ⟨δ, hδ, hδI⟩ := Metric.nhds_basis_ball.mem_iff.1 hI
  rw [Real.ball_eq_Ioo] at hδI
  refine ⟨(W ∩ (fun p ↦ τ p.1) ⁻¹' Ioo (τ y - δ) (τ y + δ)) ∩ Prod.snd ⁻¹' N,
    inter_mem ((hW.inter (isOpen_Ioo.preimage (hτ.comp continuous_fst))).mem_nhds
      ⟨hyW, by simp [hδ]⟩) (continuous_snd.continuousAt.preimage_mem_nhds hN), ?_⟩
  rintro ⟨y₁, s₁⟩ ⟨⟨hW₁, hI₁⟩, hN₁⟩ ⟨y₂, s₂⟩ ⟨⟨hW₂, hI₂⟩, -⟩ hS₁ hS₂ hs heq
  obtain rfl : s₁ = s₂ := hs
  have hin : ∀ t ∈ Ioo (τ y - δ) (τ y + δ), (t, s₁) ∈ O ∩ v ⁻¹' {a | a ≠ 0} := fun t ht ↦
    hIN (mk_mem_prod (hδI ht) hN₁)
  have hinj : InjOn (fun t ↦ g (t, s₁) (Fin.last k)) (Ioo (τ y - δ) (τ y + δ)) := by
    intro a ha b hb he
    wlog hab : a ≤ b generalizing a b
    · exact (this hb ha he.symm (le_of_not_ge hab)).symm
    by_contra hne
    have hsub : Icc a b ⊆ Ioo (τ y - δ) (τ y + δ) := fun t ht ↦
      ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (hab.lt_of_ne hne)
      (fun t ht ↦ (hgd (t, s₁) (hin t (hsub ht)).1).continuousAt.continuousWithinAt) he
      fun t ht ↦ hgd (t, s₁) (hin t (hsub (Ioo_subset_Icc_self ht))).1
    exact (hin c (hsub (Ioo_subset_Icc_self hc))).2 hc0
  have e₁ : g (τ y₁, s₁) = y₁ := (hback _ hW₁ hS₁).2
  have e₂ : g (τ y₂, s₁) = y₂ := (hback _ hW₂ hS₂).2
  have := hinj hI₁ hI₂ (show g (τ y₁, s₁) (Fin.last k) = g (τ y₂, s₁) (Fin.last k) by
    rw [e₁, e₂]; exact heq)
  exact Prod.ext (e₁.symm.trans ((congrArg (fun t ↦ g (t, s₁)) this).trans e₂)) rfl

end TangleGeneral.Generation
