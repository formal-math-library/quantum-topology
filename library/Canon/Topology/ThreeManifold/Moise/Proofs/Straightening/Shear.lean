import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.Rays
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Opening a bend to a straight line

A shear along a hyperplane, linear on either side of it, makes two independent rays opposite. A
map which carries the two rays of a set at a point to opposite rays makes the set straight near
the point.

## Main results

* `Canon.exists_shear`
* `Canon.eventually_mem_iff_of_opposite_rays`
-/

open Set Filter Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A shear `z ↦ z - |ξ z| • e` makes two different rays opposite. -/
theorem exists_shear {D₁ D₂ : V} (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0) (h : ¬ SameRay ℝ D₁ D₂) :
    ∃ (ξ : V →L[ℝ] ℝ) (e : V), ξ e = 0 ∧ D₁ - |ξ D₁| • e ≠ 0 ∧
      ∃ k : ℝ, 0 < k ∧ D₂ - |ξ D₂| • e = -(k • (D₁ - |ξ D₁| • e)) := by
  by_cases hli : LinearIndependent ℝ ![D₁, D₂]
  · let b := Module.Basis.span hli
    obtain ⟨L, hL⟩ := (b.constr ℝ ![(1 : ℝ), -1]).exists_extend
    have hb : ∀ i, L (![D₁, D₂] i) = ![(1 : ℝ), -1] i := fun i => by
      have := LinearMap.congr_fun hL (b i)
      rw [LinearMap.comp_apply, Module.Basis.constr_basis] at this
      simpa [b, Module.Basis.span_apply] using this
    have e₁ : L D₁ = 1 := hb 0
    have e₂ : L D₂ = -1 := hb 1
    refine ⟨LinearMap.toContinuousLinearMap L, (1 / 2 : ℝ) • (D₁ + D₂),
      by simp [e₁, e₂], fun h0 => ?_, 1, one_pos, ?_⟩
    · have := congrArg L h0
      simp [e₁, e₂] at this
    · simp only [LinearMap.coe_toContinuousLinearMap', e₁, e₂, abs_neg, abs_one, one_smul]
      module
  · rw [LinearIndependent.pair_iff' h₁] at hli
    push Not at hli
    obtain ⟨a, rfl⟩ := hli
    have ha : a ≠ 0 := fun h0 => h₂ (by rw [h0, zero_smul])
    refine ⟨0, 0, by simp, by simpa using h₁, -a, neg_pos.2 ?_, by simp⟩
    exact (lt_or_gt_of_ne ha).resolve_right fun hpos =>
      h ((sameRay_smul_right_iff_of_ne h₁ ha).2 hpos)

omit [FiniteDimensional ℝ V] in
/-- A shear along a vector in its hyperplane is injective. -/
theorem shear_injective (ξ : V →L[ℝ] ℝ) {e : V} (he : ξ e = 0) :
    Function.Injective fun z => z - |ξ z| • e := fun z z' h => by
  have hξ : ξ z = ξ z' := by simpa [he] using congrArg ξ h
  simpa [hξ] using h

omit [FiniteDimensional ℝ V] in
/-- A shear commutes with scaling by a number not negative. -/
theorem shear_smul (ξ : V →L[ℝ] ℝ) (e : V) {t : ℝ} (ht : 0 ≤ t) (z : V) :
    t • z - |ξ (t • z)| • e = t • (z - |ξ z| • e) := by
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht, smul_sub, mul_smul]

omit [FiniteDimensional ℝ V] in
/-- A map injective near a point which carries the two rays of a set there to opposite rays makes
the set straight near the point. -/
theorem eventually_mem_iff_of_opposite_rays {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A X : Set E} (hAX : A ⊆ X) {u d₁ d₂ : E} {D : E → V} {D₀ c₀ : V} {k : ℝ} (hk : 0 < k)
    (hD₀ : D₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h : ∀ᶠ y in 𝓝 u, y ∈ A ↔ (∃ t : ℝ, 0 ≤ t ∧ y = u + t • d₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = u + t • d₂)
    (hD : ∀ᶠ t : ℝ in 𝓝[≥] 0, D (u + t • d₁) = c₀ + t • D₀ ∧ D (u + t • d₂) = c₀ - (t * k) • D₀)
    (hcont : ContinuousWithinAt D X u) {N : Set E} (hN : N ∈ 𝓝[X] u) (hinj : InjOn D N) :
    ∀ᶠ y in 𝓝[X] u, y ∈ A ↔ ∃ r : ℝ, D y = c₀ + r • D₀ := by
  obtain ⟨ε, hε, hball⟩ := (nhdsGE_basis (0 : ℝ)).eventually_iff.1
    ((eventually_add_smul_mem h).and hD)
  have hDu : D u = c₀ := by simpa using (hball ⟨le_rfl, hε⟩).2.1
  have hray : ∀ d : E, d ≠ 0 → ∀ᶠ y in 𝓝 u, ∀ t : ℝ, 0 ≤ t → y = u + t • d → t < ε := by
    intro d hd
    filter_upwards [Metric.ball_mem_nhds u (mul_pos hε (norm_pos_iff.2 hd))] with y hy t ht hyt
    rw [hyt, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht] at hy
    exact lt_of_mul_lt_mul_right hy (norm_nonneg d)
  have htend : Tendsto (fun y => ‖D y - c₀‖) (𝓝[X] u) (𝓝 0) := by
    simpa [hDu] using (hcont.sub (continuousWithinAt_const (b := c₀))).norm.tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝[≥] 0, u + t • d₁ ∈ N ∧ u + t • d₂ ∈ N := by
    have ht : ∀ d : E, (∀ᶠ t : ℝ in 𝓝[≥] 0, u + t • d ∈ A) → ∀ᶠ t : ℝ in 𝓝[≥] 0, u + t • d ∈ N :=
      fun d hdA => (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ =>
        u + t • d).tendsto' 0 u (by simp)).mono_left nhdsWithin_le_nhds,
        hdA.mono fun t h => hAX h⟩).eventually hN
    exact (ht d₁ ((eventually_add_smul_mem h).mono fun t h => h.1)).and
      (ht d₂ ((eventually_add_smul_mem h).mono fun t h => h.2))
  obtain ⟨ε', hε', hball'⟩ := (nhdsGE_basis (0 : ℝ)).eventually_iff.1 hev
  have hD₀' : 0 < ‖D₀‖ := norm_pos_iff.2 hD₀
  filter_upwards [nhdsWithin_le_nhds ((h.and (hray d₁ hd₁)).and (hray d₂ hd₂)), hN,
    htend.eventually_lt_const (show 0 < min (min ε ε') (k * min ε ε') * ‖D₀‖ from
      mul_pos (lt_min (lt_min hε hε') (mul_pos hk (lt_min hε hε'))) hD₀')]
    with y ⟨⟨hy, hy₁⟩, hy₂⟩ hyN hsmall
  refine ⟨fun hyA => ?_, fun ⟨r, hr⟩ => ?_⟩
  · obtain ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ := hy.1 hyA
    · exact ⟨t, (hball ⟨ht, hy₁ t ht rfl⟩).2.1⟩
    · exact ⟨-(t * k), by rw [(hball ⟨ht, hy₂ t ht rfl⟩).2.2, neg_smul, sub_eq_add_neg]⟩
  · rw [hr, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hsmall
    have hr' := lt_of_mul_lt_mul_right hsmall hD₀'.le
    rcases le_total 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0] at hr'
      have hlt : r < min ε ε' := hr'.trans_le (min_le_left _ _)
      obtain ⟨⟨hA, -⟩, hval, -⟩ := hball ⟨hr0, hlt.trans_le (min_le_left _ _)⟩
      rwa [hinj hyN (hball' ⟨hr0, hlt.trans_le (min_le_right _ _)⟩).1 (hr.trans hval.symm)]
    · rw [abs_of_nonpos hr0] at hr'
      have hlt : -r / k < min ε ε' := by
        rw [div_lt_iff₀ hk, mul_comm]
        exact hr'.trans_le (min_le_right _ _)
      have h0 : 0 ≤ -r / k := div_nonneg (neg_nonneg.2 hr0) hk.le
      obtain ⟨⟨-, hA⟩, -, hval⟩ := hball ⟨h0, hlt.trans_le (min_le_left _ _)⟩
      rwa [hinj hyN (hball' ⟨h0, hlt.trans_le (min_le_right _ _)⟩).2 (hr.trans ?_)]
      rw [hval, div_mul_cancel₀ _ hk.ne', neg_smul, sub_neg_eq_add]

end Canon
