import Canon.TangleGeneral.Generation.Proofs.StepLocal.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Families of curves near a forward point

A curve is forward at a point for a horizontal covector when the covector vanishes on none of its
velocities there.  Near such a point of a family the sign of the slope in the forward sense is
that of a continuous function, the covector is injective on each member, and nearby members take
all nearby values of it at points close to the point.

## Main results

* `TangleGeneral.Generation.exists_forwardWindow`: the three properties.
-/

open Filter Set Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- The value of a horizontal covector on the horizontal part is continuous. -/
theorem continuous_dotProduct_horizontalCoords (ξ : Fin k → ℝ) :
    Continuous fun y : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ horizontalCoords y :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i.castSucc)

/-- The derivative of a horizontal covector along a parameter. -/
theorem hasDerivAt_dotProduct_horizontalCoords {c : ℝ → Fin (k + 1) → ℝ} {u : Fin (k + 1) → ℝ}
    {t : ℝ} (h : HasDerivAt c u t) (ξ : Fin k → ℝ) :
    HasDerivAt (fun t ↦ ξ ⬝ᵥ horizontalCoords (c t)) (ξ ⬝ᵥ horizontalCoords u) t :=
  HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1 h i.castSucc).const_mul (ξ i)

/-- **Near a forward point** the sign of the forward slope is that of a continuous function, the
covector is injective on each member, and all nearby values of it are taken nearby. -/
theorem exists_forwardWindow (hS : IsFibrewiseSubmanifold 1 S) {p₀ : (Fin (k + 1) → ℝ) × P}
    (hp₀ : p₀ ∈ S) {ξ : Fin k → ℝ}
    (hξ : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p₀.1 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, (c t, p₀.2) ∈ S) → ξ ⬝ᵥ horizontalCoords (deriv c 0) ≠ 0) :
    ∃ V ∈ 𝓝 p₀, ∃ g₀ : (Fin (k + 1) → ℝ) × P → ℝ, ContinuousWithinAt g₀ S p₀ ∧
      (∀ p ∈ V, p ∈ S → ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p.1 →
        deriv c 0 ≠ 0 → (∀ᶠ t in 𝓝 0, (c t, p.2) ∈ S) →
          ∃ d > 0, pathSlope c 0 * (ξ ⬝ᵥ horizontalCoords (deriv c 0)) = d * g₀ p) ∧
      (∀ p ∈ V, ∀ p' ∈ V, p ∈ S → p' ∈ S → p.2 = p'.2 →
        ξ ⬝ᵥ horizontalCoords p.1 = ξ ⬝ᵥ horizontalCoords p'.1 → p.1 = p'.1) ∧
      ∀ U ∈ 𝓝 p₀.1, ∀ᶠ z in 𝓝 (ξ ⬝ᵥ horizontalCoords p₀.1, p₀.2), ∃ y ∈ U,
        (y, z.2) ∈ S ∧ ξ ⬝ᵥ horizontalCoords y = z.1 := by
  obtain ⟨O, W, g, τ, hO, hW, hpW, hg, hτ, hgS, hback, hfac⟩ := exists_lineChart hS hp₀
  let φ : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ ξ ⬝ᵥ horizontalCoords y
  have hφ : Continuous φ := continuous_dotProduct_horizontalCoords ξ
  let v : ℝ × P → Fin (k + 1) → ℝ := fun q ↦ fibreDeriv g q 1
  have hv : IsSmoothAlongFibres v O :=
    (hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))
  have hgd : ∀ q ∈ O, HasDerivAt (fun a ↦ g (a, q.2)) (v q) q.1 := fun q hq ↦
    (hg.hasFDerivAt hq).hasDerivAt
  set a₀ := τ p₀.1
  set s₀ := p₀.2
  obtain ⟨ha₀, hga₀⟩ := hback p₀ hpW hp₀
  have hne : φ (v (a₀, s₀)) ≠ 0 := by
    have hcont : Continuous fun t : ℝ ↦ ((a₀ + t, s₀) : ℝ × P) := by fun_prop
    have hd : deriv (fun t ↦ g (a₀ + t, s₀)) 0 = v (a₀, s₀) := by
      rw [deriv_comp_const_add (fun a ↦ g (a, s₀)), add_zero]
      exact (hgd _ ha₀).deriv
    have := hξ (fun t ↦ g (a₀ + t, s₀))
      (ContDiffAt.comp (g := fun a ↦ g (a, s₀)) (0 : ℝ) (by rw [add_zero]; exact hg.1 _ ha₀)
        (contDiffAt_const.add contDiffAt_id))
      (by simpa using hga₀) (hd ▸ (hgS _ ha₀).2)
      ((hcont.continuousAt.eventually (hO.mem_nhds (by simpa using ha₀))).mono
        fun t ht ↦ (hgS _ ht).1)
    rwa [hd] at this
  -- the times at which the covector does not vanish
  let O' : Set (ℝ × P) := O ∩ v ⁻¹' (φ ⁻¹' {0}ᶜ)
  have hO' : IsOpen O' := hv.continuousOn.isOpen_inter_preimage hO
    (isOpen_compl_singleton.preimage hφ)
  have hq₀ : (a₀, s₀) ∈ O' := ⟨ha₀, hne⟩
  have hhor : ∀ q ∈ O', horizontalCoords (v q) ≠ 0 := fun q hq e ↦
    hq.2 (show ξ ⬝ᵥ horizontalCoords (v q) = 0 by rw [e, dotProduct_zero])
  let f : ℝ × P → ℝ := fun q ↦ vectorSlope (v q)
  have hf : IsSmoothAlongFibres f O' :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) isOpen_horizontalCoords_ne_zero
      contDiffOn_vectorSlope
      (W := {u : Fin (k + 1) → ℝ | horizontalCoords u ≠ 0} ×ˢ univ) fun q hq ↦ hq.1).comp
        (hv.mono inter_subset_left) hO' (isOpen_horizontalCoords_ne_zero.prod isOpen_univ)
        fun q hq ↦ ⟨hhor q hq, trivial⟩
  let Q : (Fin (k + 1) → ℝ) × P → ℝ × P := fun p ↦ (τ p.1, p.2)
  have hQ : Continuous Q := (hτ.comp continuous_fst).prodMk continuous_snd
  obtain ⟨I, hI, N, hN, hIN⟩ := mem_nhds_prod_iff.1 (hO'.mem_nhds hq₀)
  obtain ⟨δ, hδ, hδI⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hI
  rw [Real.closedBall_eq_Icc] at hδI
  have hin : ∀ t ∈ Icc (a₀ - δ) (a₀ + δ), ∀ s ∈ N, (t, s) ∈ O' := fun t ht s hs ↦
    hIN (mk_mem_prod (hδI ht) hs)
  have hder : ∀ t ∈ Icc (a₀ - δ) (a₀ + δ), ∀ s ∈ N,
      HasDerivAt (fun a ↦ φ (g (a, s))) (φ (v (t, s))) t := fun t ht s hs ↦
    hasDerivAt_dotProduct_horizontalCoords (hgd (t, s) (hin t ht s hs).1) ξ
  have hinj : ∀ s ∈ N, InjOn (fun a ↦ φ (g (a, s))) (Icc (a₀ - δ) (a₀ + δ)) := by
    intro s hs a ha b hb e
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero h
        (fun t ht ↦
          (hder t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ s hs).continuousAt.continuousWithinAt)
        e
      have ht' : t ∈ Icc (a₀ - δ) (a₀ + δ) := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
      exact (hin t ht' s hs).2 ((hder t ht' s hs).deriv.symm.trans h0)
    · obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero h
        (fun t ht ↦
          (hder t ⟨hb.1.trans ht.1, ht.2.trans ha.2⟩ s hs).continuousAt.continuousWithinAt)
        e.symm
      have ht' : t ∈ Icc (a₀ - δ) (a₀ + δ) := ⟨hb.1.trans ht.1.le, ht.2.le.trans ha.2⟩
      exact (hin t ht' s hs).2 ((hder t ht' s hs).deriv.symm.trans h0)
  refine ⟨W ∩ Q ⁻¹' O' ∩ (fun p ↦ τ p.1) ⁻¹' Icc (a₀ - δ) (a₀ + δ) ∩ Prod.snd ⁻¹' N, ?_,
    fun p ↦ φ (v (Q p)) * f (Q p), ?_, ?_, ?_, fun U hU ↦ ?_⟩
  · exact inter_mem (inter_mem (inter_mem (hW.mem_nhds hpW) ((hO'.preimage hQ).mem_nhds hq₀))
      ((hτ.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))))
      (continuous_snd.continuousAt.preimage_mem_nhds hN)
  · have hσ : ContinuousAt (fun q ↦ φ (v q) * f q) (a₀, s₀) :=
      (hφ.continuousAt.comp (hv.continuousOn.continuousAt (hO.mem_nhds ha₀))).mul
        (hf.continuousOn.continuousAt (hO'.mem_nhds hq₀))
    exact (ContinuousAt.comp (f := Q) (x := p₀) hσ hQ.continuousAt).continuousWithinAt
  · rintro p ⟨⟨⟨hpW', hpO⟩, -⟩, -⟩ hpS c hc hc0 hd hA
    obtain ⟨hα, hα1, he⟩ := hfac p hpW' hpS c hc hc0 hd hA
    have hdv : deriv (fun a ↦ g (a, p.2)) (τ p.1) = v (Q p) := (hgd _ hpO.1).deriv
    obtain ⟨e₁, e₂, -, -⟩ := pathSlope_data_of_comp (G := fun a ↦ g (a, p.2)) (a := τ p.1)
      (hg.1 _ hpO.1) (hdv.symm ▸ hhor _ hpO) hα (congrArg τ hc0) hα1 he
    rw [show pathSlope (fun a ↦ g (a, p.2)) (τ p.1) = f (Q p) from congrArg vectorSlope hdv] at e₂
    refine ⟨|deriv (fun t ↦ τ (c t)) 0|, abs_pos.2 hα1, ?_⟩
    rw [e₁, e₂, hdv, show horizontalCoords (deriv (fun t ↦ τ (c t)) 0 • v (Q p)) =
      deriv (fun t ↦ τ (c t)) 0 • horizontalCoords (v (Q p)) from rfl, dotProduct_smul,
      smul_eq_mul]
    have h₀ := abs_ne_zero.2 hα1
    field_simp
    rw [sq_abs]
  · rintro p ⟨⟨⟨hpW', -⟩, hpI⟩, hpN⟩ p' ⟨⟨⟨hpW₂, -⟩, hpI'⟩, -⟩ hpS hpS' hs e
    have h₁ : g (τ p.1, p.2) = p.1 := (hback p hpW' hpS).2
    have h₂ : g (τ p'.1, p.2) = p'.1 := hs ▸ (hback p' hpW₂ hpS').2
    have : τ p.1 = τ p'.1 := hinj p.2 hpN hpI hpI' (by simpa only [h₁, h₂] using e)
    exact h₁.symm.trans ((congrArg (fun a ↦ g (a, p.2)) this).trans h₂)
  · obtain ⟨I', hI', N', hN', hIN'⟩ := mem_nhds_prod_iff.1
      ((hg.continuousOn.continuousAt (hO.mem_nhds ha₀)).preimage_mem_nhds (hga₀.symm ▸ hU))
    obtain ⟨ε, hε, hεI⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hI'
    rw [Real.closedBall_eq_Icc] at hεI
    set ρ := min δ ε
    have hρ : 0 < ρ := lt_min hδ hε
    have hsub : Icc (a₀ - ρ) (a₀ + ρ) ⊆ Icc (a₀ - δ) (a₀ + δ) ∩ I' := fun t ht ↦
      ⟨⟨by linarith [ht.1, min_le_left δ ε], by linarith [ht.2, min_le_left δ ε]⟩,
        hεI ⟨by linarith [ht.1, min_le_right δ ε], by linarith [ht.2, min_le_right δ ε]⟩⟩
    have hNs : s₀ ∈ N := mem_of_mem_nhds hN
    set ψ : ℝ × P → ℝ := fun q ↦ φ (g q)
    have hψ : ∀ t ∈ Icc (a₀ - ρ) (a₀ + ρ), ContinuousAt ψ (t, s₀) := fun t ht ↦
      hφ.continuousAt.comp
        (hg.continuousOn.continuousAt (hO.mem_nhds (hin t (hsub ht).1 s₀ hNs).1))
    have hl : a₀ - ρ ∈ Icc (a₀ - ρ) (a₀ + ρ) := left_mem_Icc.2 (by linarith)
    have hr : a₀ + ρ ∈ Icc (a₀ - ρ) (a₀ + ρ) := right_mem_Icc.2 (by linarith)
    have hmid : φ p₀.1 ∈ uIoo (ψ (a₀ - ρ, s₀)) (ψ (a₀ + ρ, s₀)) := by
      rw [show φ p₀.1 = ψ (a₀, s₀) from (congrArg φ hga₀).symm]
      have hcont : ContinuousOn (fun a ↦ ψ (a, s₀)) (Icc (a₀ - ρ) (a₀ + ρ)) := fun t ht ↦
        (hder t (hsub ht).1 s₀ hNs).continuousAt.continuousWithinAt
      have hm : a₀ ∈ Ioo (a₀ - ρ) (a₀ + ρ) := ⟨by linarith, by linarith⟩
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont
        ((hinj s₀ hNs).mono fun t ht ↦ (hsub ht).1) with hm' | hm'
      · exact mem_uIoo_of_lt (hm' hl (Ioo_subset_Icc_self hm) hm.1)
          (hm' (Ioo_subset_Icc_self hm) hr hm.2)
      · exact mem_uIoo_of_gt (hm' (Ioo_subset_Icc_self hm) hr hm.2)
          (hm' hl (Ioo_subset_Icc_self hm) hm.1)
    have hL : ContinuousAt (fun z : ℝ × P ↦ ψ (a₀ - ρ, z.2)) (φ p₀.1, s₀) :=
      ContinuousAt.comp (g := ψ) (f := fun z : ℝ × P ↦ (a₀ - ρ, z.2)) (hψ _ hl) (by fun_prop)
    have hR : ContinuousAt (fun z : ℝ × P ↦ ψ (a₀ + ρ, z.2)) (φ p₀.1, s₀) :=
      ContinuousAt.comp (g := ψ) (f := fun z : ℝ × P ↦ (a₀ + ρ, z.2)) (hψ _ hr) (by fun_prop)
    have hbtw : ∀ᶠ z in 𝓝 (φ p₀.1, s₀), z.1 ∈ uIoo (ψ (a₀ - ρ, z.2)) (ψ (a₀ + ρ, z.2)) :=
      ((hL.inf hR).eventually_lt continuousAt_fst hmid.1).and
        (continuousAt_fst.eventually_lt (hL.sup hR) hmid.2)
    filter_upwards [hbtw, continuousAt_snd.preimage_mem_nhds (inter_mem hN hN')] with z hz hzN
    obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (f := fun a ↦ ψ (a, z.2))
      (a := a₀ - ρ) (b := a₀ + ρ) (fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        exact (hder t (hsub ht).1 z.2 hzN.1).continuousAt.continuousWithinAt)
      (uIoo_subset_uIcc_self hz)
    rw [uIcc_of_le (by linarith)] at ht
    exact ⟨g (t, z.2), hIN' (mk_mem_prod (hsub ht).2 hzN.2),
      (hgS _ (hin t (hsub ht).1 z.2 hzN.1).1).1, e⟩

end TangleGeneral.Generation
