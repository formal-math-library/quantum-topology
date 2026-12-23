import Canon.Published2.Dynamics.GradientLike
import Canon.Published2.Dynamics.Stability
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Lyapunov stability: examples and first properties

A sink and a centre are stable, a saddle is not. The point at infinity of the translation flow
attracts every orbit without being stable. Lyapunov's theorem: a strict local minimum of a strict
Lyapunov function is stable.
-/

namespace Published2.Dynamics.StabilitySanity

open Filter Set Topology

section General

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {p : X}

/-- A stable point of a space with closed points is a rest point. -/
theorem mem_restPoints [T1Space X] (h : IsLyapunovStable φ p) : p ∈ restPoints φ := by
  have hpos : ∀ t ≥ 0, φ t p = p := fun t ht ↦ by
    by_contra hne
    obtain ⟨V, hV, -, hVt⟩ := h {φ t p}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
    exact hVt p (mem_of_mem_nhds hV) t ht rfl
  intro t
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have := φ.map_add t (-t) p
    rw [hpos (-t) (by linarith), add_neg_cancel, φ.map_zero_apply] at this
    exact this.symm

/-- Stability in a metric space, in terms of distances. -/
theorem iff_dist {X : Type*} [PseudoMetricSpace X] {φ : Flow ℝ X} {p : X} :
    IsLyapunovStable φ p ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, dist x p < δ → ∀ t ≥ 0, dist (φ t x) p < ε := by
  constructor
  · intro h ε hε
    obtain ⟨V, hV, -, hVt⟩ := h _ (Metric.ball_mem_nhds p hε)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨δ, hδ, fun x hx t ht ↦ hVt x (hδV hx) t ht⟩
  · intro h U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ, hδ, hδt⟩ := h ε hε
    refine ⟨Metric.ball p δ ∩ U, inter_mem (Metric.ball_mem_nhds p hδ) hU, inter_subset_right,
      fun x hx t ht ↦ hεU (hδt x hx.1 t ht)⟩

/-- **Lyapunov's theorem.** In a locally compact Hausdorff space, a point where a continuous
function that never increases along forward orbits has a strict local minimum is stable. -/
theorem of_strict_localMin [LocallyCompactSpace X] [T2Space X] {f : X → ℝ} (hf : Continuous f)
    (hφ : ∀ x, ∀ t ≥ 0, f (φ t x) ≤ f x) (hp : ∀ᶠ x in 𝓝[≠] p, f p < f x) :
    IsLyapunovStable φ p := by
  intro U hU
  rw [eventually_nhdsWithin_iff] at hp
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (inter_mem hU hp)
  have hKcl := hKc.isClosed
  have hfr : IsCompact (frontier K) := hKc.of_isClosed_subset isClosed_frontier hKcl.frontier_subset
  have hpK : p ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have hlt : ∀ x ∈ frontier K, f p < f x := fun x hx ↦
    (hKU (hKcl.frontier_subset hx)).2 fun h ↦ hx.2 (h ▸ hpK)
  obtain ⟨c, hc, hcf⟩ : ∃ c, f p < c ∧ ∀ x ∈ frontier K, c ≤ f x := by
    rcases (frontier K).eq_empty_or_nonempty with h | h
    · exact ⟨f p + 1, by linarith, by simp [h]⟩
    · obtain ⟨y, hy, hmin⟩ := hfr.exists_isMinOn h hf.continuousOn
      exact ⟨f y, hlt y hy, fun x hx ↦ hmin hx⟩
  refine ⟨interior K ∩ {x | f x < c}, inter_mem (isOpen_interior.mem_nhds hpK)
    ((isOpen_lt hf continuous_const).mem_nhds hc), fun x hx ↦ (hKU (interior_subset hx.1)).1,
    fun x hx t ht ↦ (hKU (interior_subset (?_ : φ t x ∈ interior K))).1⟩
  by_contra hn
  have hconn : IsPreconnected ((fun s ↦ φ s x) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (φ.continuous continuous_id continuous_const).continuousOn
  have hmiss : ∀ y ∈ (fun s ↦ φ s x) '' Icc 0 t, y ∉ frontier K := by
    rintro _ ⟨s, hs, rfl⟩ hsf
    exact absurd (hcf _ hsf) (not_le.2 ((hφ x s hs.1).trans_lt hx.2))
  have hcover : (fun s ↦ φ s x) '' Icc 0 t ⊆ interior K ∪ Kᶜ := fun y hy ↦
    (em (y ∈ K)).imp (fun hyK ↦ by_contra fun hi ↦ hmiss y hy ⟨subset_closure hyK, hi⟩) id
  exact hn (hconn.subset_left_of_subset_union isOpen_interior hKcl.isOpen_compl
    (disjoint_compl_right_iff_subset.2 interior_subset) hcover
    ⟨x, ⟨0, ⟨le_rfl, ht⟩, φ.map_zero_apply x⟩, hx.1⟩ ⟨t, ⟨ht, le_rfl⟩, rfl⟩)

/-- A strict local minimum of a strict Lyapunov function is stable. -/
theorem of_isStrictLyapunov [LocallyCompactSpace X] [T2Space X] {f : X → ℝ}
    (hf : IsStrictLyapunov φ f) (hp : ∀ᶠ x in 𝓝[≠] p, f p < f x) : IsLyapunovStable φ p := by
  refine of_strict_localMin hf.continuous (fun x t ht ↦ ?_) hp
  by_cases hx : x ∈ restPoints φ
  · rw [hx t]
  · simpa only [φ.map_zero_apply] using (hf.strictAnti x hx).antitone ht

end General

/-! ### Linear flows -/

/-- The flow on the line that shrinks all numbers at unit rate. -/
noncomputable def sink : Flow ℝ ℝ where
  toFun t x := Real.exp (-t) * x
  cont' := by fun_prop
  map_zero' x := by simp
  map_add' s t x := by rw [neg_add, Real.exp_add, mul_assoc]

/-- A sink is stable. -/
theorem isLyapunovStable_sink : IsLyapunovStable sink 0 := by
  refine iff_dist.2 fun ε hε ↦ ⟨ε, hε, fun x hx t ht ↦ lt_of_le_of_lt ?_ hx⟩
  rw [Real.dist_0_eq_abs, Real.dist_0_eq_abs]
  show |Real.exp (-t) * x| ≤ |x|
  rw [abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_left (abs_nonneg x) (Real.exp_le_one_iff.2 (by linarith))

/-- A source is not stable. -/
theorem not_isLyapunovStable_source : ¬ IsLyapunovStable sink.reverse 0 := by
  rw [iff_dist]
  intro h
  obtain ⟨δ, hδ, h⟩ := h 1 one_pos
  have h₁ := h (δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)]; linarith)
    (2 / δ) (by positivity)
  rw [Real.dist_0_eq_abs] at h₁
  change |Real.exp (- -(2 / δ)) * (δ / 2)| < 1 at h₁
  rw [neg_neg, abs_of_pos (by positivity)] at h₁
  have h₂ := Real.add_one_le_exp (2 / δ)
  have h₃ : (2 / δ) * (δ / 2) = 1 := by field_simp
  nlinarith

/-- The rotation of the plane about the origin at unit speed. -/
noncomputable def centre : Flow ℝ ℂ where
  toFun t z := Complex.exp (t * Complex.I) * z
  cont' := by fun_prop
  map_zero' z := by simp
  map_add' s t z := by rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

/-- The centre of a rotation is stable, although it attracts no other point. -/
theorem isLyapunovStable_centre : IsLyapunovStable centre 0 ∧
    ∀ z ≠ 0, ¬ Tendsto (centre · z) atTop (𝓝 0) := by
  have hn : ∀ t z, ‖centre t z‖ = ‖z‖ := fun t z ↦ by
    show ‖Complex.exp (t * Complex.I) * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨iff_dist.2 fun ε hε ↦ ⟨ε, hε, fun x hx t _ ↦ ?_⟩, fun z hz h ↦ hz ?_⟩
  · rwa [dist_zero_right, hn, ← dist_zero_right]
  · have := h.norm
    simp only [hn, norm_zero, tendsto_const_nhds_iff, norm_eq_zero] at this
    exact this

/-! ### A point that attracts everything without being stable -/

/-- The flow on the circle `ℝ ∪ {∞}` that translates the line at unit speed. -/
noncomputable def translation : Flow ℝ (OnePoint ℝ) where
  toFun t := OnePoint.map (t + ·)
  cont' := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
      have hK' : IsCompact ((fun q : ℝ × ℝ ↦ q.2 - q.1) '' Icc (s - 1) (s + 1) ×ˢ K) :=
        (isCompact_Icc.prod hK.2).image (by fun_prop)
      filter_upwards [prod_mem_nhds (Icc_mem_nhds (sub_one_lt s) (lt_add_one s))
        (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK'.isClosed, hK'⟩)]
      rintro ⟨t, _⟩ ⟨ht, ⟨y, hy, rfl⟩ | rfl⟩
      · exact Or.inl ⟨t + y, fun h ↦ hy ⟨(t, t + y), ⟨ht, h⟩, add_sub_cancel_left t y⟩, rfl⟩
      · exact Or.inr rfl
    | coe x =>
      have h : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.1 + q.2 : ℝ) : OnePoint ℝ)) (s, x) :=
        (OnePoint.continuous_coe.comp continuous_add).continuousAt
      rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, ← map_id (f := 𝓝 s), prod_map_map_eq,
        tendsto_map'_iff]
      rwa [ContinuousAt, nhds_prod_eq] at h
  map_zero' x := by induction x using OnePoint.rec <;> simp
  map_add' s t x := by induction x using OnePoint.rec <;> simp [add_assoc]

/-- The translation flow carries every point to the point at infinity. -/
theorem tendsto_translation (x : OnePoint ℝ) :
    Tendsto (translation · x) atTop (𝓝 OnePoint.infty) := by
  induction x using OnePoint.rec with
  | infty => exact tendsto_const_nhds
  | coe x =>
    have h : Tendsto (fun t : ℝ ↦ t + x) atTop (coclosedCompact ℝ) := by
      rw [coclosedCompact_eq_cocompact]
      exact (tendsto_atTop_add_const_right atTop x tendsto_id).mono_right atTop_le_cocompact
    rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff] at h
    exact h

/-- The point at infinity attracts every orbit of the translation flow, but it is not stable: points
that start close to it on the negative side pass through the middle of the line. -/
theorem not_isLyapunovStable_translation : ¬ IsLyapunovStable translation OnePoint.infty := by
  intro h
  obtain ⟨V, hV, -, hVt⟩ := h _ (OnePoint.hasBasis_nhds_infty.mem_of_mem
    ⟨isClosed_singleton (x := (0 : ℝ)), isCompact_singleton⟩)
  have hV' : ((↑) : ℝ → OnePoint ℝ) ⁻¹' V ∈ cocompact ℝ := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact preimage_mem_comap hV
  obtain ⟨x, hx, hx0⟩ := (Eventually.and (atBot_le_cocompact hV') (eventually_le_atBot 0)).exists
  obtain ⟨y, hy, hxy⟩ | h := hVt x hx (-x) (neg_nonneg.2 hx0)
  · have h₀ : (y : OnePoint ℝ) = (-x + x : ℝ) := hxy
    rw [neg_add_cancel, OnePoint.coe_eq_coe] at h₀
    exact hy h₀
  · exact OnePoint.coe_ne_infty (-x + x) h

end Published2.Dynamics.StabilitySanity
