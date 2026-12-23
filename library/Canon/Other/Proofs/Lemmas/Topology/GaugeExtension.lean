import Canon.Other.Proofs.Lemmas.Topology.GaugeFilling
import Canon.Other.Proofs.Lemmas.Topology.GaugeWinding
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Potentials across circles in a space

A potential off a set that separates no small neighbourhood extends over it. In particular a
potential on the open piece of a space filled by solid tori gives one on the filled space.

## Main results

* `Canon.LocalGauges.exists_potential_of_thin`
* `Canon.LocalGauges.exists_potential_filled`
-/

noncomputable section

open Topology Filter Set

namespace Canon.LocalGauges

variable {X N G κ ι : Type*} [TopologicalSpace X] [TopologicalSpace N] [Group G]

/-- A potential on an open subspace whose complement separates no small neighbourhood extends. -/
theorem exists_potential_of_thin (L : LocalGauges N G κ) {j : C(X, N)} (hj : IsOpenEmbedding j)
    {s : X → G} (hs : (L.comap j).IsPotential s)
    (hthin : ∀ y ∉ range j, ∀ U ∈ 𝓝 y, ∃ W ⊆ U, W ∈ 𝓝 y ∧ IsPreconnected (j ⁻¹' W) ∧
      (j ⁻¹' W).Nonempty) :
    ∃ S, L.IsPotential S := by
  classical
  -- on a small neighbourhood the potential is a constant times each gauge
  have hconst : ∀ {k : κ} {W : Set N}, W ⊆ L.baseSet k → IsPreconnected (j ⁻¹' W) →
      ∀ x ∈ j ⁻¹' W, ∀ x' ∈ j ⁻¹' W,
        s x * (L.gauge k (j x))⁻¹ = s x' * (L.gauge k (j x'))⁻¹ := by
    intro k W hW hc x hx x' hx'
    have : PreconnectedSpace ↥(j ⁻¹' W) := Subtype.preconnectedSpace hc
    have hl : IsLocallyConstant fun z : ↥(j ⁻¹' W) => s z * (L.gauge k (j z))⁻¹ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
        continuous_subtype_val.continuousAt.eventually (hs k z (hW z.2))
    exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x', hx'⟩
  let Adm : N → κ × Set N × X → Prop := fun y t =>
    t.2.1 ⊆ L.baseSet t.1 ∧ t.2.1 ∈ 𝓝 y ∧ IsPreconnected (j ⁻¹' t.2.1) ∧ j t.2.2 ∈ t.2.1
  let val : N → κ × Set N × X → G := fun y t =>
    s t.2.2 * (L.gauge t.1 (j t.2.2))⁻¹ * L.gauge t.1 y
  have hex : ∀ y ∉ range j, ∃ t, Adm y t := fun y hy => by
    obtain ⟨k, hk⟩ := L.exists_mem y
    obtain ⟨W, hW, hn, hc, x, hx⟩ := hthin y hy _ ((L.isOpen_baseSet k).mem_nhds hk)
    exact ⟨(k, W, x), hW, hn, hc, hx⟩
  have huniq : ∀ y ∉ range j, ∀ t t', Adm y t → Adm y t' → val y t = val y t' := by
    rintro y hy ⟨k, W, x⟩ ⟨k', W', x'⟩ ⟨hW, hn, hc, hx⟩ ⟨hW', hn', hc', hx'⟩
    obtain ⟨W₁, hW₁, -, -, x₁, hx₁⟩ := hthin y hy _ (inter_mem (inter_mem hn hn')
      (L.eventually_eq k k' y ⟨hW (mem_of_mem_nhds hn), hW' (mem_of_mem_nhds hn')⟩))
    obtain ⟨⟨h₁, h₁'⟩, he⟩ := hW₁ hx₁
    have e₁ := hconst hW hc x hx x₁ h₁
    have e₂ := hconst hW' hc' x' hx' x₁ h₁'
    change L.gauge k (j x₁) * (L.gauge k' (j x₁))⁻¹ = L.gauge k y * (L.gauge k' y)⁻¹ at he
    show s x * (L.gauge k (j x))⁻¹ * L.gauge k y = s x' * (L.gauge k' (j x'))⁻¹ * L.gauge k' y
    rw [e₁, e₂, mul_assoc, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul, ← mul_assoc, he,
      inv_mul_cancel_right]
  let S : N → G := fun y =>
    if h : y ∈ range j then s h.choose else val y (hex y h).choose
  have hS₁ : ∀ x, S (j x) = s x := fun x => by
    simp only [S, dif_pos (mem_range_self (f := j) x)]
    exact congrArg s (hj.injective (mem_range_self (f := j) x).choose_spec)
  refine ⟨S, fun k y hy => ?_⟩
  by_cases hyj : y ∈ range j
  · obtain ⟨x, rfl⟩ := hyj
    rw [← hj.map_nhds_eq, eventually_map]
    filter_upwards [hs k x hy] with z hz
    simp only [hS₁]
    exact hz
  obtain ⟨W, hW, hn, hc, x, hx⟩ := hthin y hyj _ ((L.isOpen_baseSet k).mem_nhds hy)
  have hval : ∀ y' ∈ interior W, S y' * (L.gauge k y')⁻¹ = s x * (L.gauge k (j x))⁻¹ := by
    intro y' hy'
    by_cases h : y' ∈ range j
    · obtain ⟨x', rfl⟩ := h
      rw [hS₁]
      exact hconst hW hc x' (interior_subset (s := W) hy') x hx
    · simp only [S, dif_neg h]
      rw [huniq y' h _ (k, W, x) (hex y' h).choose_spec
        ⟨hW, mem_interior_iff_mem_nhds.1 hy', hc, hx⟩]
      exact mul_inv_cancel_right _ _
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hn)] with y' hy'
  rw [hval y' hy', hval y (mem_interior_iff_mem_nhds.2 hn)]

/-- A potential on the open piece of a space filled by solid tori gives one on the space. -/
theorem exists_potential_filled (L : LocalGauges N G κ) {j : C(X, N)} (hj : IsOpenEmbedding j)
    {s : X → G} (hs : (L.comap j).IsPotential s) {σ : ι → Circle × ℂ → N}
    (hσ : ∀ i, IsOpenEmbedding (σ i)) (hcover : ∀ y, y ∈ range j ∨ ∃ i z, y = σ i (z, 0))
    (hcore : ∀ i z, σ i (z, 0) ∉ range j)
    (he : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → σ i p ∈ range j) :
    ∃ S, L.IsPotential S := by
  refine exists_potential_of_thin L hj hs fun y hy U hU => ?_
  obtain ⟨i, z, rfl⟩ := (hcover y).resolve_left hy
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  let C : C(ℝ × ℂ, Circle × ℂ) := ⟨fun p => (Circle.exp p.1, p.2), by fun_prop⟩
  have hC : C ⁻¹' (σ i ⁻¹' U) ∈ 𝓝 (a, (0 : ℂ)) :=
    C.continuous.continuousAt.preimage_mem_nhds
      ((hσ i).continuous.continuousAt.preimage_mem_nhds hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hC
  rw [← ball_prod_same] at hball
  refine ⟨σ i '' ((Circle.exp '' Metric.ball a δ) ×ˢ Metric.ball (0 : ℂ) δ), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨w, v⟩, ⟨⟨b, hb, rfl⟩, hv⟩, rfl⟩
    exact hball (show (b, v) ∈ Metric.ball a δ ×ˢ Metric.ball (0 : ℂ) δ from ⟨hb, hv⟩)
  · exact (hσ i).isOpenMap.image_mem_nhds (prod_mem_nhds
      (Circle.isCoveringMap_exp.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds a hδ))
      (Metric.ball_mem_nhds 0 hδ))
  · -- the punctured box is an image of a box of coordinates
    have hb : IsPreconnected ((fun y => σ i (puncturedCoords y).1) ''
        (Metric.ball a δ ×ˢ (univ ×ˢ Iio (Real.log δ)))) :=
      ((convex_ball a δ).isPreconnected.prod (isPreconnected_univ.prod isPreconnected_Iio)).image _
        ((hσ i).continuous.comp
          (continuous_subtype_val.comp puncturedCoords.continuous)).continuousOn
    have he' : σ i '' ((Circle.exp '' Metric.ball a δ) ×ˢ Metric.ball (0 : ℂ) δ) ∩ range j =
        (fun y => σ i (puncturedCoords y).1) ''
          (Metric.ball a δ ×ˢ (univ ×ˢ Iio (Real.log δ))) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨w, v⟩, ⟨⟨b, hb, rfl⟩, hv⟩, rfl⟩, hr⟩
        have hv0 : v ≠ 0 := fun h => hcore i _ (h ▸ hr)
        refine ⟨(b, Complex.arg v, Real.log ‖v‖),
          ⟨hb, mem_univ _, Real.log_lt_log (norm_pos_iff.2 hv0) (mem_ball_zero_iff.1 hv)⟩,
          congrArg (σ i) (Prod.ext rfl ?_)⟩
        show (Real.exp (Real.log ‖v‖) : ℂ) * (Circle.exp _ : ℂ) = v
        rw [Real.exp_log (norm_pos_iff.2 hv0), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      · rintro _ ⟨⟨b, θ, u⟩, ⟨hb, -, hu⟩, rfl⟩
        refine ⟨⟨_, ⟨⟨b, hb, rfl⟩, ?_⟩, rfl⟩, he i _ (puncturedCoords _).2⟩
        rw [mem_ball_zero_iff]
        simp only [puncturedCoords, ContinuousMap.coe_mk, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.abs_exp, Circle.norm_coe, mul_one]
        rw [← Real.exp_log hδ]
        exact Real.exp_lt_exp.2 hu
    refine hj.isInducing.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_inter_range, he']
  · obtain ⟨x, hx⟩ := he i (Circle.exp a, ((δ / 2 : ℝ) : ℂ)) (by simpa using hδ.ne')
    refine ⟨x, ?_⟩
    rw [mem_preimage, hx]
    refine mem_image_of_mem _ ⟨mem_image_of_mem _ (Metric.mem_ball_self hδ), ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith

end Canon.LocalGauges
