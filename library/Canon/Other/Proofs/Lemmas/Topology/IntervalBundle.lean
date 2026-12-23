import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval

/-!
# Bundles of intervals over a contractible space

A map that is locally a projection with intervals as fibres, over a compact metric space, is a
homotopy equivalence: a finite sequence of moves along the intervals to their midpoints makes a
self-map, homotopic to the identity, that is constant on every fibre.

## Main results

* `Canon.contractibleSpace_of_interval_charts`
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Canon

variable {P D : Type*} [TopologicalSpace P] [MetricSpace D] {π : C(P, D)} {O : Set D} {τ : P → ℝ}
  {Y : D × ℝ → P}

/-- Moving along the intervals over a neighbourhood to their midpoints over a ball. -/
theorem exists_move_to_midpoint (hO : IsOpen O) (hτc : ContinuousOn τ (π ⁻¹' O))
    (hYc : ContinuousOn Y (O ×ˢ Ioo 0 1))
    (hτ : ∀ q, π q ∈ O → τ q ∈ Ioo 0 1 ∧ Y (π q, τ q) = q)
    (hY : ∀ d ∈ O, ∀ t ∈ Ioo (0 : ℝ) 1, π (Y (d, t)) = d) {c : D} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall c (2 * ρ) ⊆ O) :
    ∃ h : C(P, P), h.Homotopic (ContinuousMap.id P) ∧ (∀ q, π (h q) = π q) ∧
      ∀ q, π q ∈ ball c ρ → h q = Y (π q, 1 / 2) := by
  classical
  let χ : D → ℝ := fun d => min 1 (max 0 (2 - dist d c / ρ))
  have hχ : ∀ d, χ d ∈ Icc (0 : ℝ) 1 := fun d =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hχc : Continuous χ := continuous_const.min
    (continuous_const.max (continuous_const.sub
      ((continuous_id.dist continuous_const).div_const _)))
  have hzero : ∀ d, d ∉ closedBall c (2 * ρ) → χ d = 0 := fun d hd => by
    have : 2 - dist d c / ρ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hρ]
      exact (not_le.1 hd).le
    simp only [χ, max_eq_left this, min_eq_right zero_le_one]
  let t : I × P → ℝ := fun v => (1 - v.1 * χ (π v.2)) * τ v.2 + v.1 * χ (π v.2) * (1 / 2)
  have ht : ∀ v : I × P, π v.2 ∈ O → t v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    convex_Ioo (0 : ℝ) 1 (hτ _ hv).1 ⟨by norm_num, by norm_num⟩
      (sub_nonneg.2 (mul_le_one₀ v.1.2.2 (hχ _).1 (hχ _).2)) (mul_nonneg v.1.2.1 (hχ _).1)
      (sub_add_cancel _ _)
  let m : I × P → P := fun v => if π v.2 ∈ O then Y (π v.2, t v) else v.2
  have hπ : ∀ v, π (m v) = π v.2 := fun v => by
    by_cases hv : π v.2 ∈ O
    · simp only [m, if_pos hv, hY _ hv _ (ht v hv)]
    · simp only [m, if_neg hv]
  have hc : Continuous m := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have hπ₂ : Continuous fun v : I × P => π v.2 := π.continuous.comp continuous_snd
    by_cases hv : π v.2 ∈ O
    · have hχv : Continuous fun v : I × P => (v.1 : ℝ) * χ (π v.2) :=
        (continuous_subtype_val.comp continuous_fst).mul (hχc.comp hπ₂)
      have htc : ContinuousOn t {v | π v.2 ∈ O} :=
        ((continuous_const.sub hχv).continuousOn.mul (hτc.comp continuous_snd.continuousOn
          fun v hv => hv)).add (hχv.mul continuous_const).continuousOn
      exact ((hYc.comp (hπ₂.continuousOn.prodMk htc) fun v hv => ⟨hv, ht v hv⟩).congr
        fun v hv => if_pos hv).continuousAt ((hO.preimage hπ₂).mem_nhds hv)
    · refine (continuousAt_snd (p := v)).congr ?_
      filter_upwards [(isClosed_closedBall.isOpen_compl.preimage hπ₂).mem_nhds
        fun h => hv (hball h)] with w hw
      by_cases hwO : π w.2 ∈ O
      · simp [m, if_pos hwO, t, hzero _ hw, (hτ _ hwO).2]
      · simp only [m, if_neg hwO]
  refine ⟨⟨fun q => m (1, q), hc.comp (by fun_prop)⟩, .symm ⟨⟨⟨m, hc⟩, fun q => ?_, fun q => rfl⟩⟩,
    fun q => hπ _, fun q hq => ?_⟩
  · by_cases hqO : π q ∈ O
    · simp [m, if_pos hqO, t, (hτ _ hqO).2]
    · simp [m, if_neg hqO]
  · have hqO : π q ∈ O := hball (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hq))
    have h1 : (1 : ℝ) ≤ 2 - dist (π q) c / ρ := by
      rw [le_sub_comm, div_le_iff₀ hρ]
      linarith [mem_ball.1 hq]
    simp only [ContinuousMap.coe_mk, m, if_pos hqO, t, χ,
      max_eq_right (zero_le_one.trans h1), min_eq_left h1, Icc.coe_one]
    norm_num

/-- A space mapping with intervals as fibres, locally trivially, to a contractible compact metric
space is contractible. -/
theorem contractibleSpace_of_interval_charts [CompactSpace D] [ContractibleSpace D] (π : C(P, D))
    (hchart : ∀ d, ∃ (O : Set D) (τ : P → ℝ) (Y : D × ℝ → P), IsOpen O ∧ d ∈ O ∧
      ContinuousOn τ (π ⁻¹' O) ∧ ContinuousOn Y (O ×ˢ Ioo 0 1) ∧
      (∀ q, π q ∈ O → τ q ∈ Ioo 0 1 ∧ Y (π q, τ q) = q) ∧
      ∀ d ∈ O, ∀ t ∈ Ioo (0 : ℝ) 1, π (Y (d, t)) = d) : ContractibleSpace P := by
  classical
  choose O τ Y hO hdO hτc hYc hτ hY using hchart
  have hρ : ∀ d, ∃ ρ > 0, closedBall d (2 * ρ) ⊆ O d := fun d => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hO d) d (hdO d)
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
  choose ρ hρ hball using hρ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun d => ball d (ρ d))
    (fun d => isOpen_ball) fun d _ => mem_iUnion.2 ⟨d, mem_ball_self (hρ d)⟩
  -- composing the moves gives a map homotopic to the identity and constant on fibres
  have key : ∀ s : Finset D, ∃ H : C(P, P), H.Homotopic (ContinuousMap.id P) ∧
      (∀ q, π (H q) = π q) ∧ ∀ q q', π q = π q' → π q ∈ ⋃ c ∈ s, ball c (ρ c) → H q = H q' := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨.id P, .refl _, fun q => rfl, fun q q' _ h => by simp at h⟩
    | insert a s _ ih =>
      obtain ⟨H, hH, hHπ, hHeq⟩ := ih
      obtain ⟨h, hh, hhπ, hheq⟩ := exists_move_to_midpoint (hO a) (hτc a) (hYc a) (hτ a) (hY a)
        (hρ a) (hball a)
      refine ⟨H.comp h, by simpa using hH.comp hh, fun q => (hHπ _).trans (hhπ q), ?_⟩
      intro q q' hqq' hmem
      simp only [Finset.set_biUnion_insert] at hmem
      rcases hmem with hmem | hmem
      · simp only [ContinuousMap.comp_apply, hheq q hmem, hheq q' (hqq' ▸ hmem), hqq']
      · exact hHeq _ _ (by rw [hhπ, hhπ, hqq']) (by rwa [hhπ])
  obtain ⟨H, hH, hHπ, hHeq⟩ := key s
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let sect : D → P := fun d => H (Y d (d, 1 / 2))
  have hsect : Continuous sect := continuous_iff_continuousAt.2 fun d => by
    refine ContinuousAt.congr ?_ (Filter.eventually_of_mem ((hO d).mem_nhds (hdO d)) fun e he =>
      hHeq (Y d (e, 1 / 2)) (Y e (e, 1 / 2))
        (by rw [hY d e he _ hhalf, hY e e (hdO e) _ hhalf])
        (by rw [hY d e he _ hhalf]; exact hs trivial))
    exact H.continuous.continuousAt.comp (((hYc d).comp
      (continuous_id.prodMk continuous_const).continuousOn fun e he => ⟨he, hhalf⟩).continuousAt
      ((hO d).mem_nhds (hdO d)))
  have hπsect : ∀ d, π (sect d) = d := fun d => (hHπ _).trans (hY d d (hdO d) _ hhalf)
  have hsectπ : ∀ q, sect (π q) = H q := fun q =>
    hHeq _ _ (hY _ _ (hdO _) _ hhalf) (hs trivial)
  let e : ContinuousMap.HomotopyEquiv P D :=
    { toFun := π
      invFun := ⟨sect, hsect⟩
      left_inv := by
        rw [show (⟨sect, hsect⟩ : C(D, P)).comp π = H from ContinuousMap.ext hsectπ]
        exact hH
      right_inv := by
        rw [show π.comp (⟨sect, hsect⟩ : C(D, P)) = .id D from ContinuousMap.ext hπsect] }
  exact e.contractibleSpace

end Canon

end
