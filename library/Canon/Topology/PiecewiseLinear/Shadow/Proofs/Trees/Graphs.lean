/-
Polyhedral graphs described by their germs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LinkInvariance

/-!
# Graphs with at most three edges at a point

A graph is described here by its germs: near each of its points it consists of finitely many half
lines in different directions.  This description is unchanged by subdivision and is carried along
by piecewise-linear embeddings, so no triangulation of a graph has to be followed.

## Main definitions

* `HandleCalculus.Shadow.IsStarAt`: near a point a set is a star of half lines.
* `HandleCalculus.Shadow.IsLeafedGraph`: a graph of valence at most three with given leaves.

## Main results

* `HandleCalculus.Shadow.IsStarAt.union`, `HandleCalculus.Shadow.IsLeafedGraph.union`.
* `HandleCalculus.Shadow.IsStarAt.image`, `HandleCalculus.Shadow.IsLeafedGraph.image`: transport.
* `HandleCalculus.Shadow.isLeafedGraph_segment`: a segment.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Γ Γ' : Set E} {x : E}

/-- The half lines from `x` in the directions in `D`. -/
def rayStar (x : E) (D : Set E) : Set E :=
  {y | ∃ δ ∈ D, ∃ t : ℝ, 0 ≤ t ∧ x + t • δ = y}

/-- Near `x` the set `Γ` consists of half lines in the directions in `D`, no two of them equal. -/
def IsStarAt (Γ : Set E) (x : E) (D : Finset E) : Prop :=
  IsRadialBase (0 : E) (D : Set E) ∧ ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ y ∈ rayStar x (D : Set E)

/-- A compact graph with at most three edges at a point, in which the points of `R` are leaves. -/
def IsLeafedGraph (Γ R : Set E) : Prop :=
  IsCompactPolyhedron Γ ∧ R ⊆ Γ ∧ ∀ x ∈ Γ, ∃ D : Finset E,
    IsStarAt Γ x D ∧ D.Nonempty ∧ D.card ≤ 3 ∧ (x ∈ R → D.card = 1)

/-- A star depends on the germ only. -/
theorem IsStarAt.congr {D : Finset E} (h : IsStarAt Γ x D) (he : ∀ᶠ y in 𝓝 x, y ∈ Γ' ↔ y ∈ Γ) :
    IsStarAt Γ' x D :=
  ⟨h.1, (he.and h.2).mono fun _ hy => hy.1.trans hy.2⟩

/-- A short step in one of its directions stays in a star. -/
theorem IsStarAt.eventually_mem {D : Finset E} (h : IsStarAt Γ x D) {δ : E} (hδ : δ ∈ D) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • δ ∈ Γ := by
  have hc : Tendsto (fun s : ℝ => x + s • δ) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually h.2, self_mem_nhdsWithin] with s hs hs0
  exact hs.2 ⟨δ, hδ, s, le_of_lt hs0, rfl⟩

/-- Two stars with only their centre in common make up a star. -/
theorem IsStarAt.union [DecidableEq E] {D D' : Finset E} (h : IsStarAt Γ x D)
    (h' : IsStarAt Γ' x D') (hx : ∀ᶠ y in 𝓝 x, y ∈ Γ → y ∈ Γ' → y = x) :
    IsStarAt (Γ ∪ Γ') x (D ∪ D') ∧ Disjoint D D' := by
  have key : ∀ δ ∈ D, ∀ δ' ∈ D', ∀ t : ℝ, 0 < t → δ' ≠ t • δ := by
    intro δ hδ δ' hδ' t ht e
    have hc : Tendsto (fun s : ℝ => x + s • δ') (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hxs, hs'⟩, hy, hs0⟩ := ((hc.eventually (hx.and h.2)).and
      ((h'.eventually_mem hδ').and self_mem_nhdsWithin)).exists
    have hs0' : (0 : ℝ) < s := hs0
    have hmem : x + s • δ' ∈ rayStar x (D : Set E) :=
      ⟨δ, hδ, s * t, by positivity, by rw [e, smul_smul]⟩
    have he := hxs (hs'.2 hmem) hy
    rw [add_eq_left, smul_eq_zero] at he
    exact h'.1.1 (he.resolve_left hs0'.ne' ▸ hδ')
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.disjoint_left.2 fun δ hδ hδ' =>
    key δ hδ δ hδ' 1 one_pos (one_smul ℝ δ).symm⟩
  · rw [Finset.coe_union]
    exact fun h0 => h0.elim h.1.1 h'.1.1
  · intro b hb b' hb' t ht e
    simp only [sub_zero, Finset.coe_union, mem_union, Finset.mem_coe] at e hb hb'
    rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    · exact h.1.2 b hb b' hb' t ht (by simpa using e)
    · exact absurd e (key b hb b' hb' t ht)
    · refine absurd ?_ (key b' hb' b hb t⁻¹ (inv_pos.2 ht))
      rw [e, inv_smul_smul₀ ht.ne']
    · exact h'.1.2 b hb b' hb' t ht (by simpa using e)
  · filter_upwards [h.2, h'.2] with y hy hy'
    rw [mem_union, hy, hy']
    simp only [rayStar, Finset.coe_union, mem_union, mem_ofPred_eq]
    grind

/-- A segment at one of its ends. -/
theorem isStarAt_segment_left {a b : E} (hab : a ≠ b) :
    IsStarAt (segment ℝ a b) a {b - a} := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  refine ⟨⟨by simpa using hne.symm, fun u hu u' hu' _ _ _ => ?_⟩, ?_⟩
  · simp only [Finset.coe_singleton, mem_singleton_iff] at hu hu'
    rw [hu, hu']
  · filter_upwards [Metric.ball_mem_nhds a (norm_pos_iff.2 hne)] with y hy
    simp only [segment_eq_image', rayStar, Finset.coe_singleton, mem_singleton_iff, exists_eq_left,
      mem_image, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht, -⟩, e⟩
      exact ⟨t, ht, e⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht] at hy
      exact ⟨t, ⟨ht, le_of_lt (by nlinarith [norm_pos_iff.2 hne])⟩, rfl⟩

/-- A segment at one of its inner points. -/
theorem isStarAt_segment_interior [DecidableEq E] {a b p : E} (hp : p ∈ openSegment ℝ a b)
    (hab : a ≠ b) : IsStarAt (segment ℝ a b) p {b - a, a - b} ∧ ({b - a, a - b} : Finset E).card = 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hopp : b - a ≠ a - b := fun e => hne (by
    have : (2 : ℝ) • (b - a) = 0 := by rw [two_smul]; nth_rw 2 [e]; abel
    simpa using this)
  rw [openSegment_eq_image'] at hp
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
  have hneg : a - b = (-1 : ℝ) • (b - a) := by rw [neg_one_smul, neg_sub]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.card_pair hopp⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    rintro (e | e)
    · exact hne e.symm
    · exact hne (by rw [← neg_sub, ← e, neg_zero])
  · intro u hu u' hu' t ht e
    simp only [sub_zero, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, hneg] at e hu hu'
    have hzero : ∀ c : ℝ, c • (b - a) = 0 → c = 0 := fun c hc =>
      (smul_eq_zero.1 hc).resolve_right hne
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
    · rfl
    · have := hzero (-1 - t) (by rw [sub_smul, e, sub_self])
      linarith
    · have := hzero (1 + t) (by
        rw [add_smul, one_smul]; nth_rw 1 [e]
        rw [smul_smul, ← add_smul]; simp)
      linarith
    · rfl
  · have hr : 0 < min s (1 - s) * ‖b - a‖ :=
      mul_pos (lt_min hs0 (sub_pos.2 hs1)) (norm_pos_iff.2 hne)
    filter_upwards [Metric.ball_mem_nhds _ hr] with y hy
    simp only [segment_eq_image', rayStar, mem_image, mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      mem_Icc, hneg]
    constructor
    · rintro ⟨t, -, rfl⟩
      rcases le_total s t with h | h
      · exact Or.inl ⟨t - s, sub_nonneg.2 h, by module⟩
      · exact Or.inr ⟨s - t, sub_nonneg.2 h, by module⟩
    · intro hy'
      obtain ⟨c, rfl⟩ : ∃ c : ℝ, a + s • (b - a) + c • (b - a) = y := by
        rcases hy' with ⟨t, -, e⟩ | ⟨t, -, e⟩
        · exact ⟨t, e⟩
        · exact ⟨-t, by rw [← e]; module⟩
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs] at hy
      have hc := abs_lt.1 (lt_of_mul_lt_mul_right hy (norm_nonneg _))
      exact ⟨s + c, ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩,
        by module⟩

/-- A segment is a graph with its ends as leaves. -/
theorem isLeafedGraph_segment [FiniteDimensional ℝ E] {a b : E} (hab : a ≠ b) :
    IsLeafedGraph (segment ℝ a b) {a, b} := by
  classical
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · rw [← convexHull_pair]
    exact Canon.GluingSpines.isCompactPolyhedron_convexHull ((finite_singleton b).insert a)
  · exact insert_subset (left_mem_segment ℝ a b)
      (singleton_subset_iff.2 (right_mem_segment ℝ a b))
  · rcases (insert_endpoints_openSegment ℝ a b).symm ▸ hp with rfl | rfl | hp
    · exact ⟨_, isStarAt_segment_left hab, Finset.singleton_nonempty _, by simp, fun _ => by simp⟩
    · refine ⟨_, segment_symm ℝ p a ▸ isStarAt_segment_left (Ne.symm hab),
        Finset.singleton_nonempty _, by simp, fun _ => by simp⟩
    · obtain ⟨h, hc⟩ := isStarAt_segment_interior hp hab
      refine ⟨_, h, Finset.insert_nonempty _ _, by omega, ?_⟩
      rintro (rfl | rfl)
      · exact absurd (left_mem_openSegment_iff.1 hp) hab
      · exact absurd (right_mem_openSegment_iff.1 hp) hab

/-- Two graphs that meet in common leaves only make up a graph, whose leaves are leaves of one of
them that are not in the other. -/
theorem IsLeafedGraph.union [FiniteDimensional ℝ E] {R R' R'' : Set E} (h : IsLeafedGraph Γ R)
    (h' : IsLeafedGraph Γ' R') (hm : Γ ∩ Γ' ⊆ R ∩ R') (hfin : (Γ ∩ Γ').Finite)
    (hR : R'' ⊆ (R \ Γ') ∪ (R' \ Γ)) : IsLeafedGraph (Γ ∪ Γ') R'' := by
  classical
  have hcl := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.1).isClosed
  have hcl' := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h'.1).isClosed
  refine ⟨Canon.GluingSpines.isCompactPolyhedron_union h.1 h'.1, fun y hy => ?_, fun x hx => ?_⟩
  · exact (hR hy).imp (fun hy => h.2.1 hy.1) fun hy => h'.2.1 hy.1
  by_cases hxΓ : x ∈ Γ
  · obtain ⟨D, hD, hne, hc, hleaf⟩ := h.2.2 x hxΓ
    by_cases hx' : x ∈ Γ'
    · obtain ⟨D', hD', hne', -, hleaf'⟩ := h'.2.2 x hx'
      have hcl'' : IsClosed ((Γ ∩ Γ') \ {x}) := (hfin.subset sdiff_subset).isClosed
      have hev : ∀ᶠ y in 𝓝 x, y ∈ Γ → y ∈ Γ' → y = x := by
        filter_upwards [hcl''.isOpen_compl.mem_nhds (fun hy => hy.2 rfl)] with y hy hy1 hy2
        by_contra hne
        exact hy ⟨⟨hy1, hy2⟩, hne⟩
      obtain ⟨hu, hdis⟩ := hD.union hD' hev
      refine ⟨_, hu, hne.mono Finset.subset_union_left, ?_, fun hxR => ?_⟩
      · rw [Finset.card_union_of_disjoint hdis, hleaf (hm ⟨hxΓ, hx'⟩).1,
          hleaf' (hm ⟨hxΓ, hx'⟩).2]
        norm_num
      · exact ((hR hxR).elim (fun hy => hy.2 hx') fun hy => hy.2 hxΓ).elim
    · refine ⟨D, hD.congr ?_, hne, hc, fun hxR => hleaf ?_⟩
      · filter_upwards [hcl'.isOpen_compl.mem_nhds hx'] with y hy using or_iff_left hy
      · exact (hR hxR).elim (fun hy => hy.1) fun hy => absurd hxΓ hy.2
  · have hx' : x ∈ Γ' := hx.resolve_left hxΓ
    obtain ⟨D, hD, hne, hc, hleaf⟩ := h'.2.2 x hx'
    refine ⟨D, hD.congr ?_, hne, hc, fun hxR => hleaf ?_⟩
    · filter_upwards [hcl.isOpen_compl.mem_nhds hxΓ] with y hy using or_iff_right hy
    · exact (hR hxR).elim (fun hy => absurd hx' hy.2) fun hy => hy.1

/-- An injective piecewise-affine map of a compact polyhedron carries stars to stars, with as many
directions. -/
theorem IsStarAt.image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {D : Finset E}
    (h : IsStarAt Γ x D) (hx : x ∈ Γ) (hΓ : IsCompactPolyhedron Γ) {f : E → F}
    (hf : Canon.IsPiecewiseAffineOn f Γ) (hinj : InjOn f Γ) :
    ∃ D' : Finset F, IsStarAt (f '' Γ) (f x) D' ∧ D'.card = D.card := by
  classical
  obtain ⟨K, hK, rfl⟩ := hΓ
  obtain ⟨K', hK', hsub, haff⟩ := Canon.exists_subdivision_affineOn hK hf
  have hcomp : IsCompact K.space := hK.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  -- each direction has a step on which the map is affine
  have hstep : ∀ δ ∈ D, ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ δ' : F, ∀ t ∈ Icc 0 s₀,
      x + t • δ ∈ K.space ∧ f (x + t • δ) = f x + t • δ' := by
    intro δ hδ
    obtain ⟨u, hu, hmem⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_mem hδ)
    have hfre : ∃ c ∈ K'.faces, ∃ᶠ s in 𝓝[>] (0 : ℝ), x + s • δ ∈ convexHull ℝ (c : Set E) := by
      by_contra hcon
      simp only [not_exists, not_and, not_frequently] at hcon
      obtain ⟨s, hs, hsK⟩ := ((hK'.eventually_all.2 hcon).and (h.eventually_mem hδ)).exists
      rw [← hsub.space_eq] at hsK
      obtain ⟨c, hc, hsc⟩ := mem_space_iff.1 hsK
      exact hs c hc hsc
    obtain ⟨c, hc, hfre⟩ := hfre
    have hclc : IsClosed (convexHull ℝ (c : Set E)) :=
      (c.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hxc : x ∈ convexHull ℝ (c : Set E) := hclc.mem_of_frequently_of_tendsto hfre
      ((Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds)
    obtain ⟨s₀, hs₀c, hs₀⟩ := (hfre.and_eventually self_mem_nhdsWithin).exists
    have hs₀' : (0 : ℝ) < s₀ := hs₀
    obtain ⟨g, hg⟩ := haff c hc
    refine ⟨s₀, hs₀', g.contLinear δ, fun t ht => ?_⟩
    have htc : x + t • δ ∈ convexHull ℝ (c : Set E) := by
      have h' := (convex_convexHull ℝ (c : Set E)).add_smul_sub_mem hxc hs₀c
        (t := t / s₀) ⟨div_nonneg ht.1 hs₀'.le, (div_le_one hs₀').2 ht.2⟩
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs₀'.ne'] at h'
    refine ⟨hsub.space_eq ▸ K'.convexHull_subset_space hc htc, ?_⟩
    rw [hg htc, hg hxc, add_comm x, ← vadd_eq_add, g.map_vadd, vadd_eq_add, map_smul, add_comm]
  choose! s₀ hs₀ δ' hδ' using hstep
  have hne : ∀ δ ∈ D, δ' δ ≠ 0 := fun δ hδ e => by
    obtain ⟨hm, hf'⟩ := hδ' δ hδ (s₀ δ) (right_mem_Icc.2 (hs₀ δ hδ).le)
    rw [e, smul_zero, add_zero] at hf'
    have hδ0 := hinj hm hx hf'
    rw [add_eq_left, smul_eq_zero] at hδ0
    exact h.1.1 (hδ0.resolve_left (hs₀ δ hδ).ne' ▸ hδ)
  have hpar : ∀ δ ∈ D, ∀ η ∈ D, ∀ t : ℝ, 0 < t → δ' η = t • δ' δ → η = δ := by
    intro δ hδ η hη t ht e
    set r := min (s₀ η) (s₀ δ / t) with hr
    have hr0 : 0 < r := lt_min (hs₀ η hη) (div_pos (hs₀ δ hδ) ht)
    obtain ⟨hm, hf'⟩ := hδ' η hη r ⟨hr0.le, min_le_left _ _⟩
    obtain ⟨hn, hg'⟩ := hδ' δ hδ (r * t) ⟨by positivity,
      (le_div_iff₀ ht).1 (min_le_right _ _)⟩
    have he := hinj hm hn (by rw [hf', hg', e, smul_smul])
    rw [add_right_inj, mul_smul] at he
    exact h.1.2 δ hδ η hη t ht (by simpa using smul_right_injective E hr0.ne' he)
  have hinjD : InjOn δ' (D : Set E) := fun δ hδ η hη e =>
    (hpar δ hδ η hη 1 one_pos (by rw [one_smul, e])).symm
  refine ⟨D.image δ', ⟨⟨?_, ?_⟩, ?_⟩, Finset.card_image_of_injOn hinjD⟩
  · rw [Finset.coe_image]
    rintro ⟨δ, hδ, e⟩
    exact hne δ hδ e
  · rw [Finset.coe_image]
    rintro _ ⟨δ, hδ, rfl⟩ _ ⟨η, hη, rfl⟩ t ht e
    rw [sub_zero, sub_zero] at e
    rw [hpar δ hδ η hη t ht e]
  · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 h.2
    obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ δ ∈ D, ε ≤ min ρ (s₀ δ * ‖δ‖) := by
      have hpos : ∀ δ ∈ D, 0 < min ρ (s₀ δ * ‖δ‖) := fun δ hδ =>
        lt_min hρ (mul_pos (hs₀ δ hδ) (norm_pos_iff.2 fun e => h.1.1 (e ▸ hδ)))
      rcases D.eq_empty_or_nonempty with rfl | hD
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨δ, hδ, hmin⟩ := D.exists_min_image (fun δ => min ρ (s₀ δ * ‖δ‖)) hD
        exact ⟨_, hpos δ hδ, hmin⟩
    have hfar : f x ∉ f '' (K.space \ Metric.ball x ε) := by
      rintro ⟨y, ⟨hy, hy'⟩, e⟩
      exact hy' (hinj hy hx e ▸ Metric.mem_ball_self hε)
    have hclfar : IsClosed (f '' (K.space \ Metric.ball x ε)) :=
      ((hcomp.diff Metric.isOpen_ball).image_of_continuousOn
        (hf.1.mono sdiff_subset)).isClosed
    have hnear : ∀ δ ∈ D, ∀ᶠ z in 𝓝 (f x), ∀ t : ℝ, 0 ≤ t → f x + t • δ' δ = z → t ≤ s₀ δ := by
      intro δ hδ
      have hpos : 0 < s₀ δ * ‖δ' δ‖ := mul_pos (hs₀ δ hδ) (norm_pos_iff.2 (hne δ hδ))
      filter_upwards [Metric.ball_mem_nhds (f x) hpos] with z hz t ht e
      rw [Metric.mem_ball, ← e, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht] at hz
      exact (lt_of_mul_lt_mul_right hz (norm_nonneg _)).le
    filter_upwards [hclfar.isOpen_compl.mem_nhds hfar, (Finset.eventually_all D).2 hnear]
      with z hz hz'
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyb : y ∈ Metric.ball x ε := by
        by_contra hy'
        exact hz (mem_image_of_mem f ⟨hy, hy'⟩)
      by_cases hD : D = ∅
      · have := (hball (Metric.ball_subset_ball le_rfl (Metric.mem_ball_self hρ))).1 hx
        simp [hD, rayStar] at this
      obtain ⟨δ₁, hδ₁⟩ := Finset.nonempty_iff_ne_empty.2 hD
      have hρ' : y ∈ Metric.ball x ρ :=
        Metric.ball_subset_ball ((hεD δ₁ hδ₁).trans (min_le_left _ _)) hyb
      obtain ⟨δ, hδ, t, ht, rfl⟩ := (hball hρ').1 hy
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht] at hyb
      have hts : t ≤ s₀ δ := (lt_of_mul_lt_mul_right
        (hyb.trans_le ((hεD δ hδ).trans (min_le_right _ _))) (norm_nonneg _)).le
      exact ⟨δ' δ, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hδ), t, ht,
        ((hδ' δ hδ t ⟨ht, hts⟩).2).symm⟩
    · rintro ⟨d, hd, t, ht, e⟩
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨hm, hf'⟩ := hδ' δ hδ t ⟨ht, hz' δ hδ t ht e⟩
      exact ⟨_, hm, hf'.trans e⟩

/-- An injective piecewise-affine map carries graphs to graphs. -/
theorem IsLeafedGraph.image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R : Set E}
    (h : IsLeafedGraph Γ R) {f : E → F} (hf : Canon.IsPiecewiseAffineOn f Γ)
    (hinj : InjOn f Γ) : IsLeafedGraph (f '' Γ) (f '' R) := by
  refine ⟨Canon.GluingSpines.isCompactPolyhedron_image h.1 hf, image_mono h.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨D, hD, hne, hc, hleaf⟩ := h.2.2 x hx
  obtain ⟨D', hD', hcard⟩ := hD.image hx h.1 hf hinj
  refine ⟨D', hD', Finset.card_pos.1 (hcard ▸ hne.card_pos), hcard ▸ hc, ?_⟩
  rintro ⟨r, hr, e⟩
  rw [hcard, hleaf (hinj (h.2.1 hr) hx e ▸ hr)]

end HandleCalculus.Shadow
