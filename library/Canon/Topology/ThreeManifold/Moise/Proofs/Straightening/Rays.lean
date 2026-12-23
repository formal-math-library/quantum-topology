import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Ray

/-!
# Sets with two rays at each point

A polygonal link is a set which near each of its points is the union of two different rays at the
point.  Where the set holds a segment through a point the two rays are opposite, and the set is
the line of the segment nearby; hence the simplices in it have at most two vertices.

## Main definitions

* `Canon.IsLocallyTwoRays`

## Main results

* `Canon.IsLocallyTwoRays.eventually_mem_iff_line`
* `Canon.IsLocallyTwoRays.card_le_two`
-/

open Set Filter Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set which near each of its points is the union of two different rays at the point. -/
def IsLocallyTwoRays (A : Set E) : Prop :=
  ∀ x ∈ A, ∃ d₁ d₂ : E, d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ ¬ SameRay ℝ d₁ d₂ ∧
    ∀ᶠ y in 𝓝 x, y ∈ A ↔ (∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₂

variable {A : Set E} {x d d₁ d₂ : E}

/-- From a point of an open simplex small steps in its directions stay in it. -/
theorem eventually_add_smul_mem_openFace {s : Finset E} (hx : x ∈ openFace s)
    (hd : d ∈ vectorSpan ℝ (s : Set E)) : ∀ᶠ r : ℝ in 𝓝 0, x + r • d ∈ openFace s := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  obtain ⟨c, hc₀, rfl⟩ : ∃ c : E → ℝ, ∑ y ∈ s, c y = 0 ∧ ∑ y ∈ s, c y • y = d := by
    rw [vectorSpan_def] at hd
    induction hd using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hv
      refine ⟨fun y => (if y = p then 1 else 0) - if y = q then 1 else 0, ?_, ?_⟩
      · simp [Finset.sum_sub_distrib, Finset.mem_coe.1 hp, Finset.mem_coe.1 hq]
      · simp [vsub_eq_sub, sub_smul, Finset.sum_sub_distrib, ite_smul, Finset.mem_coe.1 hp,
          Finset.mem_coe.1 hq]
    | zero => exact ⟨0, by simp, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨cu, hu₀, rfl⟩ := hu
      obtain ⟨cv, hv₀, rfl⟩ := hv
      exact ⟨cu + cv, by simp [Finset.sum_add_distrib, hu₀, hv₀],
        by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul k v _ hv =>
      obtain ⟨c, hc₀, rfl⟩ := hv
      exact ⟨k • c, by simp [← Finset.mul_sum, hc₀],
        by simp [mul_smul, Finset.smul_sum]⟩
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ s, 0 < w y + r * c y := by
    rw [Finset.eventually_all]
    intro y hy
    exact (by fun_prop : Continuous fun r : ℝ => w y + r * c y).continuousAt.eventually
      (eventually_gt_nhds (by simpa using hw y hy))
  filter_upwards [hev] with r hr
  refine ⟨fun y => w y + r * c y, hr, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hc₀, mul_zero, add_zero]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Small steps along either ray stay in the set. -/
theorem eventually_add_smul_mem
    (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ (∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₂) :
    ∀ᶠ t : ℝ in 𝓝[≥] 0, x + t • d₁ ∈ A ∧ x + t • d₂ ∈ A := by
  have ht : ∀ v : E, Tendsto (fun t : ℝ => x + t • v) (𝓝[≥] 0) (𝓝 x) := fun v =>
    ((by fun_prop : Continuous fun t : ℝ => x + t • v).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [(ht d₁).eventually h, (ht d₂).eventually h, self_mem_nhdsWithin]
    with t h₁ h₂ ht0
  exact ⟨h₁.2 (Or.inl ⟨t, ht0, rfl⟩), h₂.2 (Or.inr ⟨t, ht0, rfl⟩)⟩

/-- Where small steps along a line in both senses stay in the set, the rays lie on that line. -/
theorem exists_smul_of_segment
    (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ (∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₁) ∨ ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d₂)
    (hd : d ≠ 0) (hA : ∀ᶠ r : ℝ in 𝓝 0, x + r • d ∈ A) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d₁ = a • d ∧ d₂ = -(b • d)) ∨
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d₂ = a • d ∧ d₁ = -(b • d) := by
  have ht : Tendsto (fun r : ℝ => x + r • d) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun r : ℝ => x + r • d).tendsto' 0 x (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hA.and (ht.eventually h))
  have key : ∀ r : ℝ, r ≠ 0 → |r| < ε →
      ∃ a : ℝ, 0 < a * r ∧ (d₁ = a • d ∨ d₂ = a • d) := by
    intro r hr hrε
    obtain ⟨hmem, hiff⟩ := hball (show dist r 0 < ε by simpa [Real.dist_eq] using hrε)
    have haux : ∀ t : ℝ, 0 ≤ t → ∀ v : E, x + r • d = x + t • v →
        ∃ a : ℝ, 0 < a * r ∧ v = a • d := fun t ht0 v hte => by
      have he := add_left_cancel hte
      have ht' : 0 < t := ht0.lt_of_ne fun h => smul_ne_zero hr hd (by rw [he, ← h, zero_smul])
      exact ⟨t⁻¹ * r, by nlinarith [inv_pos.2 ht', mul_self_pos.2 hr],
        by rw [mul_smul, he, inv_smul_smul₀ ht'.ne']⟩
    obtain ⟨t, ht0, hte⟩ | ⟨t, ht0, hte⟩ := hiff.1 hmem
    · exact (haux t ht0 d₁ hte).imp fun a ha => ⟨ha.1, Or.inl ha.2⟩
    · exact (haux t ht0 d₂ hte).imp fun a ha => ⟨ha.1, Or.inr ha.2⟩
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  obtain ⟨a, ha, ha'⟩ := key (ε / 2) (half_pos hε).ne' hε2
  obtain ⟨b, hb, hb'⟩ := key (-(ε / 2)) (by linarith) (by rwa [abs_neg])
  have ha0 : 0 < a := by
    by_contra! hle
    nlinarith
  have hb0 : b < 0 := by
    by_contra! hle
    nlinarith
  have hne : a • d ≠ b • d := fun h => by
    have := smul_left_injective ℝ hd h
    linarith
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact absurd (ha'.symm.trans hb') hne
  · exact Or.inl ⟨a, -b, ha0, neg_pos.2 hb0, ha', by rw [hb', neg_smul, neg_neg]⟩
  · exact Or.inr ⟨a, -b, ha0, neg_pos.2 hb0, ha', by rw [hb', neg_smul, neg_neg]⟩
  · exact absurd (ha'.symm.trans hb') hne

namespace IsLocallyTwoRays

/-- Near a point through which it holds a segment the set is the line of the segment. -/
theorem eventually_mem_iff_line (h : IsLocallyTwoRays A) (hx : x ∈ A) (hd : d ≠ 0)
    (hA : ∀ᶠ r : ℝ in 𝓝 0, x + r • d ∈ A) :
    ∀ᶠ y in 𝓝 x, y ∈ A ↔ ∃ r : ℝ, y = x + r • d := by
  obtain ⟨d₁, d₂, -, -, -, hnh⟩ := h x hx
  refine hnh.mono fun y hy => hy.trans ?_
  rcases exists_smul_of_segment hnh hd hA with ⟨a, b, ha, hb, rfl, rfl⟩ | ⟨a, b, ha, hb, rfl, rfl⟩
  all_goals
    refine ⟨?_, fun ⟨r, hr⟩ => ?_⟩
    · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
      all_goals first
        | (refine ⟨t * a, ?_⟩; rw [mul_smul]; done)
        | (refine ⟨-(t * b), ?_⟩; rw [neg_smul, mul_smul, smul_neg])
    · subst hr
      have hpos : 0 ≤ r → r • d = (r / a) • (a • d) := fun _ => by
        rw [smul_smul, div_mul_cancel₀ r ha.ne']
      have hneg : r ≤ 0 → r • d = (-r / b) • -(b • d) := fun _ => by
        rw [smul_neg, smul_smul, div_mul_cancel₀ (-r) hb.ne', neg_smul, neg_neg]
      rcases le_total 0 r with hr | hr
      · first
          | exact Or.inl ⟨r / a, div_nonneg hr ha.le, by rw [← hpos hr]⟩
          | exact Or.inr ⟨r / a, div_nonneg hr ha.le, by rw [← hpos hr]⟩
      · first
          | exact Or.inl ⟨-r / b, div_nonneg (neg_nonneg.2 hr) hb.le, by rw [← hneg hr]⟩
          | exact Or.inr ⟨-r / b, div_nonneg (neg_nonneg.2 hr) hb.le, by rw [← hneg hr]⟩

/-- A simplex in the set has at most two vertices. -/
theorem card_le_two (h : IsLocallyTwoRays A) {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) (hsA : convexHull ℝ (s : Set E) ⊆ A) : s.card ≤ 2 := by
  classical
  by_contra! hc
  obtain ⟨c, hc'⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
  have hcA := hsA (openFace_subset_convexHull s hc')
  obtain ⟨d₁, d₂, hd₁, -, -, hnh⟩ := h c hcA
  have hspan : ∀ v ∈ vectorSpan ℝ (s : Set E), ∃ r : ℝ, r • d₁ = v := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨0, zero_smul _ _⟩
    have hmem : ∀ᶠ r : ℝ in 𝓝 0, c + r • v ∈ A := by
      exact (eventually_add_smul_mem_openFace hc' hv).mono fun r hr =>
        hsA (openFace_subset_convexHull s hr)
    rcases exists_smul_of_segment hnh hv0 hmem with ⟨a, b, ha, hb, h1, -⟩ | ⟨a, b, ha, hb, -, h1⟩
    · exact ⟨a⁻¹, by rw [h1, inv_smul_smul₀ ha.ne']⟩
    · exact ⟨-b⁻¹, by rw [h1, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hb.ne']⟩
  have hle : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) ≤ 1 :=
    (Submodule.finrank_mono (show vectorSpan ℝ (s : Set E) ≤ ℝ ∙ d₁ from fun v hv => by
      obtain ⟨r, rfl⟩ := hspan v hv
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self d₁))).trans
      (finrank_span_singleton hd₁).le
  have hcard : Fintype.card s = (s.card - 1) + 1 := by
    rw [Fintype.card_coe]
    omega
  have hfin := (K.indep hs).finrank_vectorSpan hcard
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at hfin
  omega

end IsLocallyTwoRays

end Canon
