/-
Branch points and arcs of graphs made of segments.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Graphs
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen

/-!
# Branch points and arcs

The number of half lines of a graph at a point depends on the germ only, so a piecewise-affine
bijection of graphs carries branch points to branch points.  If the graphs consist of arcs with
ends at the branch points and otherwise disjoint, it then carries arcs to arcs.

## Main results

* `HandleCalculus.Shadow.IsStarAt.card_eq`: the valence is well defined.
* `HandleCalculus.IsEmbeddedGraph.branchPoints_eq`: the branch points of a graph of segments.
* `HandleCalculus.image_branchPoints`: branch points go to branch points.
* `HandleCalculus.exists_arc_perm`: arcs go to arcs.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

open Shadow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Γ : Set E}

/-- A star has at least as many directions as half lines which start inside the graph. -/
theorem Shadow.IsStarAt.le_card {x : E} {D D' : Finset E} (h' : IsStarAt Γ x D')
    (h : IsRadialBase (0 : E) (D : Set E))
    (hmem : ∀ δ ∈ D, ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • δ ∈ Γ) : D.card ≤ D'.card := by
  have hmap : ∀ δ ∈ D, ∃ δ' ∈ D', ∃ t : ℝ, 0 < t ∧ δ = t • δ' := fun δ hδ ↦ by
    have hc : Tendsto (fun s : ℝ ↦ x + s • δ) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs, hiff⟩, hs0⟩ := (((hmem δ hδ).and (hc.eventually h'.2)).and
      self_mem_nhdsWithin).exists
    obtain ⟨δ', hδ', t, ht, he⟩ := hiff.1 hs
    have hs0' : (0 : ℝ) < s := hs0
    have he' : t • δ' = s • δ := add_left_cancel he
    rcases ht.eq_or_lt with rfl | ht0
    · rw [zero_smul] at he'
      exact absurd ((smul_eq_zero.1 he'.symm).resolve_left hs0'.ne' ▸ hδ) h.1
    · exact ⟨δ', hδ', t / s, div_pos ht0 hs0', by
        rw [div_eq_inv_mul, mul_smul, he', inv_smul_smul₀ hs0'.ne']⟩
  choose! f hf t ht he using hmap
  refine Finset.card_le_card_of_injOn f hf fun δ hδ η hη e ↦ ?_
  refine (h.2 δ hδ η hη (t η / t δ) (div_pos (ht η hη) (ht δ hδ)) ?_).symm
  have h2 : (t η / t δ) • (t δ • f δ) = η := by
    rw [smul_smul, div_mul_cancel₀ _ (ht δ hδ).ne', e, ← he η hη]
  rw [← he δ hδ] at h2
  rw [sub_zero, sub_zero, h2]

/-- The valence is well defined. -/
theorem Shadow.IsStarAt.card_eq {x : E} {D D' : Finset E} (h : IsStarAt Γ x D)
    (h' : IsStarAt Γ x D') : D.card = D'.card :=
  le_antisymm (h'.le_card h.1 fun _ ↦ h.eventually_mem)
    (h.le_card h'.1 fun _ ↦ h'.eventually_mem)

/-- The points at which three half lines of a graph meet. -/
def branchPoints (Γ : Set E) : Set E :=
  {x ∈ Γ | ∃ D : Finset E, IsStarAt Γ x D ∧ D.card = 3}

/-- An injective piecewise-affine map carries branch points to branch points. -/
theorem mapsTo_branchPoints [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Γ' : Set F}
    (hΓ : IsCompactPolyhedron Γ) {φ : E → F} (hφ : IsPiecewiseAffineBijOn φ Γ Γ') :
    MapsTo φ (branchPoints Γ) (branchPoints Γ') := fun x ⟨hx, D, hD, hc⟩ ↦ by
  obtain ⟨D', hD', hc'⟩ := hD.image hx hΓ hφ.isPiecewiseAffineOn hφ.bijOn.injOn
  exact ⟨hφ.bijOn.mapsTo hx, D', hφ.bijOn.image_eq ▸ hD', hc'.trans hc⟩

/-- A piecewise-affine bijection of graphs carries branch points onto branch points. -/
theorem image_branchPoints [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Γ' : Set F}
    (hΓ : IsCompactPolyhedron Γ) (hΓ' : IsCompactPolyhedron Γ') {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ Γ Γ') : φ '' branchPoints Γ = branchPoints Γ' := by
  obtain ⟨K, hK, rfl⟩ := hΓ
  obtain ⟨ψ, hψ, hi⟩ := exists_symm_space hK hφ
  refine Subset.antisymm (mapsTo_branchPoints ⟨K, hK, rfl⟩ hφ).image_subset fun y hy ↦ ?_
  exact ⟨ψ y, mapsTo_branchPoints hΓ' hψ hy, hi.2 hy.1⟩

section Segments

variable {κ ι : Type*} [Fintype ι] [DecidableEq κ] {p : κ → E} {ends : ι → κ × κ}

/-- The graph made of the segments between the named points. -/
def segmentGraph (p : κ → E) (ends : ι → κ × κ) : Set E :=
  ⋃ e, segment ℝ (p (ends e).1) (p (ends e).2)

/-- The segments have different ends, each named point is an end, and two segments meet only in
ends. -/
def IsEmbeddedGraph (p : κ → E) (ends : ι → κ × κ) : Prop :=
  Function.Injective p ∧ (∀ e, (ends e).1 ≠ (ends e).2) ∧
    (∀ k, ∃ e, k = (ends e).1 ∨ k = (ends e).2) ∧
    ∀ e e', e ≠ e' → ∀ y ∈ segment ℝ (p (ends e).1) (p (ends e).2),
      y ∈ segment ℝ (p (ends e').1) (p (ends e').2) → y = p (ends e).1 ∨ y = p (ends e).2

omit [DecidableEq κ] in
/-- A graph of finitely many segments is a compact polyhedron. -/
theorem isCompactPolyhedron_segmentGraph [FiniteDimensional ℝ E] (p : κ → E) (ends : ι → κ × κ) :
    IsCompactPolyhedron (segmentGraph p ends) :=
  GluingSpines.isCompactPolyhedron_iUnion fun e ↦ by
    rw [← convexHull_pair]
    exact GluingSpines.isCompactPolyhedron_convexHull (toFinite _)

omit [DecidableEq κ] in
/-- Near a point only the segments through it are seen. -/
theorem eventually_mem_segmentGraph (x : E) : ∀ᶠ y in 𝓝 x, y ∈ segmentGraph p ends ↔
    ∃ e, x ∈ segment ℝ (p (ends e).1) (p (ends e).2) ∧
      y ∈ segment ℝ (p (ends e).1) (p (ends e).2) := by
  have h : ∀ e, ∀ᶠ y in 𝓝 x, y ∈ segment ℝ (p (ends e).1) (p (ends e).2) →
      x ∈ segment ℝ (p (ends e).1) (p (ends e).2) := fun e ↦ by
    by_cases hx : x ∈ segment ℝ (p (ends e).1) (p (ends e).2)
    · exact Eventually.of_forall fun _ _ ↦ hx
    · have hcl : IsClosed (segment ℝ (p (ends e).1) (p (ends e).2)) := by
        rw [← convexHull_pair]
        exact (toFinite _).isClosed_convexHull ℝ
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy using fun h ↦ absurd h hy
  filter_upwards [eventually_all.2 h] with y hy
  exact ⟨fun hm ↦ (mem_iUnion.1 hm).imp fun e he ↦ ⟨hy e he, he⟩,
    fun ⟨e, _, he⟩ ↦ mem_iUnion.2 ⟨e, he⟩⟩

/-- At a vertex of an embedded graph the valence is the number of segments ending there. -/
theorem IsEmbeddedGraph.isStarAt_vertex (hG : IsEmbeddedGraph p ends) (k : κ) :
    ∃ D : Finset E, IsStarAt (segmentGraph p ends) (p k) D ∧
      D.card = (Finset.univ.filter fun e ↦ k = (ends e).1 ∨ k = (ends e).2).card := by
  classical
  obtain ⟨hp, hne, hcov, hint⟩ := hG
  obtain ⟨e₀, he₀⟩ := hcov k
  set I := Finset.univ.filter fun e ↦ k = (ends e).1 ∨ k = (ends e).2
  let o : ι → E := fun e ↦ if k = (ends e).1 then p (ends e).2 else p (ends e).1
  have hseg : ∀ e ∈ I, segment ℝ (p (ends e).1) (p (ends e).2) = segment ℝ (p k) (o e) ∧
      (p k = p (ends e).1 ∧ o e = p (ends e).2 ∨ p k = p (ends e).2 ∧ o e = p (ends e).1) ∧
      o e - p k ≠ 0 := fun e he ↦ by
    have hne' : p (ends e).1 ≠ p (ends e).2 := fun h ↦ hne e (hp h)
    rcases (Finset.mem_filter.1 he).2 with h | h
    · have ho : o e = p (ends e).2 := if_pos h
      exact ⟨by rw [ho, h], .inl ⟨by rw [h], ho⟩, sub_ne_zero.2 (by rw [ho, h]; exact hne'.symm)⟩
    · have ho : o e = p (ends e).1 := if_neg fun h' : k = (ends e).1 ↦ hne e (h'.symm.trans h)
      exact ⟨by rw [ho, h, segment_symm], .inr ⟨by rw [h], ho⟩,
        sub_ne_zero.2 (by rw [ho, h]; exact hne')⟩
  have hall : ∀ e, p k ∈ segment ℝ (p (ends e).1) (p (ends e).2) → e ∈ I := fun e hm ↦ by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩
    rcases eq_or_ne e e₀ with rfl | hee
    · exact he₀
    · refine (hint e e₀ hee _ hm ?_).imp (fun h ↦ hp h) fun h ↦ hp h
      rw [(hseg e₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀⟩)).1]
      exact left_mem_segment ℝ _ _
  have hpar : ∀ e ∈ I, ∀ e' ∈ I, ∀ t : ℝ, 0 < t → o e' - p k = t • (o e - p k) → e' = e := by
    intro e he e' he' t ht h
    by_contra hee
    set s := min (2⁻¹ : ℝ) (2⁻¹ / t) with hs
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by norm_num) ht)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hy' : p k + s • (o e' - p k) ∈ segment ℝ (p k) (o e') := by
      rw [segment_eq_image']
      exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
    have hy : p k + s • (o e' - p k) ∈ segment ℝ (p k) (o e) := by
      rw [segment_eq_image', h, smul_smul]
      refine ⟨s * t, ⟨by positivity, ?_⟩, rfl⟩
      have := (le_div_iff₀ ht).1 (min_le_right (2⁻¹ : ℝ) (2⁻¹ / t))
      rw [← hs] at this
      linarith
    rw [← (hseg e he).1] at hy
    rw [← (hseg e' he').1] at hy'
    have hend := hint e' e hee _ hy' hy
    have hk : p k + s • (o e' - p k) ≠ p k := fun h' ↦ by
      rw [add_eq_left, smul_eq_zero] at h'
      exact (hseg e' he').2.2 (h'.resolve_left hs0.ne')
    have hoe : p k + s • (o e' - p k) ≠ o e' := fun h' ↦ by
      rw [← eq_sub_iff_add_eq'] at h'
      have : (s - 1) • (o e' - p k) = 0 := by rw [sub_smul, one_smul, h', sub_self]
      exact (hseg e' he').2.2 ((smul_eq_zero.1 this).resolve_left (by linarith))
    rcases (hseg e' he').2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hend with h' | h'
    exacts [hk (h'.trans h1.symm), hoe (h'.trans h2.symm), hoe (h'.trans h2.symm),
      hk (h'.trans h1.symm)]
  refine ⟨I.image fun e ↦ o e - p k, ⟨⟨?_, ?_⟩, ?_⟩, Finset.card_image_of_injOn fun e he e' he' h ↦
    (hpar e he e' he' 1 one_pos (by rw [one_smul]; exact h.symm)).symm⟩
  · rw [Finset.coe_image]
    exact fun ⟨e, he, h⟩ ↦ (hseg e he).2.2 h
  · rw [Finset.coe_image]
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ t ht h
    rw [sub_zero, sub_zero] at h
    obtain rfl := hpar e he e' he' t ht h
    rfl
  · have hsmall : ∀ e ∈ I, ∀ᶠ y in 𝓝 (p k), ∀ t : ℝ, 0 ≤ t → p k + t • (o e - p k) = y → t ≤ 1 :=
      fun e he ↦ by
      filter_upwards [Metric.ball_mem_nhds (p k) (norm_pos_iff.2 (hseg e he).2.2)] with y hy t ht h
      rw [Metric.mem_ball, ← h, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht] at hy
      exact (lt_of_mul_lt_mul_right (a := ‖o e - p k‖) (by rwa [one_mul]) (norm_nonneg _)).le
    filter_upwards [eventually_mem_segmentGraph (p := p) (ends := ends) (p k),
      (Finset.eventually_all I).2 hsmall] with y hy hys
    rw [hy]
    simp only [rayStar, Finset.coe_image, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, hye⟩
      rw [(hseg e (hall e he)).1, segment_eq_image'] at hye
      obtain ⟨t, ht, rfl⟩ := hye
      exact ⟨_, ⟨e, hall e he, rfl⟩, t, ht.1, rfl⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, t, ht, h⟩
      refine ⟨e, ?_, ?_⟩ <;> rw [(hseg e he).1]
      · exact left_mem_segment ℝ _ _
      · rw [segment_eq_image']
        exact ⟨t, ⟨ht, hys e he t ht h⟩, h⟩

omit [DecidableEq κ] in
/-- Between the vertices an embedded graph has two half lines. -/
theorem IsEmbeddedGraph.exists_isStarAt_two (hG : IsEmbeddedGraph p ends) {y : E}
    (hy : y ∈ segmentGraph p ends) (hk : y ∉ range p) :
    ∃ D : Finset E, IsStarAt (segmentGraph p ends) y D ∧ D.card = 2 := by
  classical
  obtain ⟨e, he⟩ := mem_iUnion.1 hy
  have hne : p (ends e).1 ≠ p (ends e).2 := fun h ↦ hG.2.1 e (hG.1 h)
  have hends : ∀ e', y ∈ segment ℝ (p (ends e').1) (p (ends e').2) → e' = e := fun e' he' ↦ by
    by_contra hee
    rcases hG.2.2.2 e e' (Ne.symm hee) y he he' with h | h <;> exact hk ⟨_, h.symm⟩
  have hopen : y ∈ openSegment ℝ (p (ends e).1) (p (ends e).2) := by
    refine mem_openSegment_of_ne_left_right ?_ ?_ he <;> exact fun h ↦ hk ⟨_, h⟩
  obtain ⟨hstar, hcard⟩ := isStarAt_segment_interior hopen hne
  refine ⟨_, hstar.congr ?_, hcard⟩
  filter_upwards [eventually_mem_segmentGraph (p := p) (ends := ends) y] with z hz
  rw [hz]
  exact ⟨fun ⟨e', h1, h2⟩ ↦ hends e' h1 ▸ h2, fun h ↦ ⟨e, he, h⟩⟩

/-- An embedded graph with at most three segments at each vertex has at most three half lines at
each of its points. -/
theorem IsEmbeddedGraph.exists_isStarAt_le_three (hG : IsEmbeddedGraph p ends)
    (h3 : ∀ k, (Finset.univ.filter fun e ↦ k = (ends e).1 ∨ k = (ends e).2).card ≤ 3) :
    ∀ y ∈ segmentGraph p ends, ∃ D : Finset E, IsStarAt (segmentGraph p ends) y D ∧ D.card ≤ 3 := by
  intro y hy
  by_cases hk : y ∈ range p
  · obtain ⟨k, rfl⟩ := hk
    obtain ⟨D, hD, hc⟩ := hG.isStarAt_vertex k
    exact ⟨D, hD, hc.trans_le (h3 k)⟩
  · obtain ⟨D, hD, hc⟩ := hG.exists_isStarAt_two hy hk
    exact ⟨D, hD, by omega⟩

/-- The branch points of an embedded graph of segments. -/
theorem IsEmbeddedGraph.branchPoints_eq [Finite κ] (hG : IsEmbeddedGraph p ends) :
    branchPoints (segmentGraph p ends) =
      p '' {k | (Finset.univ.filter fun e ↦ k = (ends e).1 ∨ k = (ends e).2).card = 3} := by
  refine Subset.antisymm (fun y ⟨hy, D, hD, hc⟩ ↦ ?_) ?_
  · by_cases hk : y ∈ range p
    · obtain ⟨k, rfl⟩ := hk
      obtain ⟨D', hD', hc'⟩ := hG.isStarAt_vertex k
      exact ⟨k, by simpa [← hc', ← hD.card_eq hD'] using hc, rfl⟩
    obtain ⟨D', hD', hc'⟩ := hG.exists_isStarAt_two hy hk
    have := hD.card_eq hD'
    omega
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨D, hD, hc⟩ := hG.isStarAt_vertex k
    obtain ⟨e, he⟩ := hG.2.2.1 k
    refine ⟨mem_iUnion.2 ⟨e, ?_⟩, D, hD, hc.trans hk⟩
    rcases he with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

end Segments

section Arcs

variable {ι : Type*}

/-- A graph made of arcs, each joining two distinct points of a finite set and otherwise off it,
two arcs meeting only there. -/
def IsArcFamily (Γ V : Set E) (γ : ι → ℝ → E) : Prop :=
  (∀ e, ContinuousOn (γ e) (Icc (-1) 1)) ∧
    (∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, γ e t ∈ V ↔ t = -1 ∨ t = 1) ∧
    (∀ e e', e ≠ e' → ∀ s ∈ Ioo (-1 : ℝ) 1, γ e s ∉ γ e' '' Icc (-1) 1) ∧
    Γ = ⋃ e, γ e '' Icc (-1) 1

omit [NormedSpace ℝ E] in
/-- The ends of an arc are its points among the vertices. -/
theorem IsArcFamily.image_inter {V : Set E} {γ : ι → ℝ → E} (h : IsArcFamily Γ V γ) (e : ι) :
    γ e '' Icc (-1) 1 ∩ V = {γ e (-1), γ e 1} := by
  ext y
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hV⟩
    rcases (h.2.1 e t ht).1 hV with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨mem_image_of_mem _ (by simp), (h.2.1 e _ (by simp)).2 (.inl rfl)⟩
    · exact ⟨mem_image_of_mem _ (by simp), (h.2.1 e _ (by simp)).2 (.inr rfl)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A continuous bijection of two graphs of equally many arcs which carries the vertices to the
vertices carries arcs to arcs. -/
theorem exists_arc_perm [Finite ι] {Γ' V' : Set F} {V : Set E} {γ : ι → ℝ → E} {γ' : ι → ℝ → F}
    (h : IsArcFamily Γ V γ) (h' : IsArcFamily Γ' V' γ') {φ : E → F} (hφc : ContinuousOn φ Γ)
    (hφ : BijOn φ Γ Γ') (hVΓ : V ⊆ Γ) (hV : φ '' V = V') :
    ∃ π : Equiv.Perm ι, ∀ e, φ '' (γ e '' Icc (-1) 1) = γ' (π e) '' Icc (-1) 1 ∧
      ({φ (γ e (-1)), φ (γ e 1)} : Set F) = {γ' (π e) (-1), γ' (π e) 1} := by
  obtain ⟨hc, hend, hdis, hΓ⟩ := h
  obtain ⟨hc', hend', hdis', hΓ'⟩ := h'
  have hsub : ∀ e, γ e '' Icc (-1) 1 ⊆ Γ := fun e ↦ hΓ ▸ subset_iUnion (fun e ↦ γ e '' Icc (-1) 1) e
  have hsub' : ∀ e, γ' e '' Icc (-1) 1 ⊆ Γ' := fun e ↦
    hΓ' ▸ subset_iUnion (fun e ↦ γ' e '' Icc (-1) 1) e
  have hclosed : ∀ e, IsClosed (γ' e '' Icc (-1 : ℝ) 1) := fun e ↦
    (isCompact_Icc.image_of_continuousOn (hc' e)).isClosed
  have hcφ : ∀ e, ContinuousOn (φ ∘ γ e) (Icc (-1) 1) := fun e ↦
    hφc.comp (hc e) fun t ht ↦ hsub e (mem_image_of_mem _ ht)
  have hoff : ∀ e, ∀ t ∈ Ioo (-1 : ℝ) 1, φ (γ e t) ∉ V' := fun e t ht hm ↦ by
    obtain ⟨v, hv, hve⟩ := hV.symm ▸ hm
    have := hφ.injOn (hVΓ hv) (hsub e (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) hve
    rcases (hend e t (Ioo_subset_Icc_self ht)).1 (this ▸ hv) with rfl | rfl
    exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  -- the image of an open arc lies in one arc
  have hone : ∀ e, ∃ e', MapsTo (φ ∘ γ e) (Icc (-1) 1) (γ' e' '' Icc (-1) 1) := fun e ↦ by
    obtain ⟨e', he'⟩ := mem_iUnion.1
      (hΓ' ▸ hφ.mapsTo (hsub e (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by simp))))
    have hP : IsPreconnected ((φ ∘ γ e) '' Ioo (-1) 1) :=
      isPreconnected_Ioo.image _ ((hcφ e).mono Ioo_subset_Icc_self)
    have hA : (φ ∘ γ e) '' Ioo (-1) 1 ⊆ γ' e' '' Icc (-1) 1 := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hP _ _ (hclosed e')
        ((toFinite ({e'}ᶜ : Set ι)).isClosed_biUnion fun i _ ↦ hclosed i) ?_ ?_).resolve_right ?_
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1
          (hΓ' ▸ hφ.mapsTo (hsub e (mem_image_of_mem _ (Ioo_subset_Icc_self ht))))
        rcases eq_or_ne i e' with rfl | hie
        exacts [.inl hi, .inr (mem_biUnion (show i ∈ ({e'}ᶜ : Set ι) from hie) hi)]
      · refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨t, ht, rfl⟩, ⟨s, hs, hse⟩, hrest⟩
        obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1 hrest
        have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hs.1 fun h0 ↦ ?_, lt_of_le_of_ne hs.2 fun h0 ↦ ?_⟩
          · exact hoff e t ht (show (φ ∘ γ e) t ∈ V' from hse ▸ (hend' e' s hs).2 (.inl h0.symm))
          · exact hoff e t ht (show (φ ∘ γ e) t ∈ V' from hse ▸ (hend' e' s hs).2 (.inr h0))
        exact hdis' e' i (Ne.symm hi) s hs' (hse ▸ hmem)
      · intro hcon
        obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.1
          (hcon (mem_image_of_mem _ (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)))
        obtain ⟨s, hs, hse⟩ := he'
        have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
          have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
          refine ⟨lt_of_le_of_ne hs.1 fun h' ↦ hoff e 0 h0 ?_,
            lt_of_le_of_ne hs.2 fun h' ↦ hoff e 0 h0 ?_⟩
          · exact hse ▸ (hend' e' s hs).2 (.inl h'.symm)
          · exact hse ▸ (hend' e' s hs).2 (.inr h')
        exact hdis' e' i (Ne.symm hi) s hs' (hse ▸ hmem)
    refine ⟨e', fun t ht ↦ (hclosed e').closure_subset_iff.2 hA ?_⟩
    exact ((hcφ e t ht).mono Ioo_subset_Icc_self).mem_closure_image
      (by rwa [closure_Ioo (by norm_num)])
  choose π hπ using hone
  have hsurj : Function.Surjective π := fun e' ↦ by
    obtain ⟨x, hx, hxe⟩ := hφ.surjOn (hsub' e' (mem_image_of_mem _
      (show (0 : ℝ) ∈ Icc (-1) 1 by simp)))
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hΓ ▸ hx)
    refine ⟨e, by_contra fun hne ↦ hdis' e' (π e) (Ne.symm hne) 0 (by simp) ?_⟩
    exact hxe ▸ hπ e ht
  have hbij : Function.Bijective π := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective π hbij, fun e ↦ ?_⟩
  have himg : φ '' (γ e '' Icc (-1) 1) = γ' (π e) '' Icc (-1) 1 := by
    refine Subset.antisymm (by rw [← image_comp]; exact (hπ e).image_subset) ?_
    have hcl : IsClosed (φ '' (γ e '' Icc (-1 : ℝ) 1)) := by
      rw [← image_comp]; exact (isCompact_Icc.image_of_continuousOn (hcφ e)).isClosed
    rintro _ ⟨t, ht, rfl⟩
    suffices hs : γ' (π e) '' Ioo (-1) 1 ⊆ φ '' (γ e '' Icc (-1) 1) from
      hcl.closure_subset_iff.2 hs (((hc' (π e) t ht).mono Ioo_subset_Icc_self).mem_closure_image
        (by rwa [closure_Ioo (by norm_num)]))
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hφ.surjOn (hsub' _ (mem_image_of_mem _ (Ioo_subset_Icc_self hs)))
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 (hΓ ▸ hx)
    have : π i = π e := by_contra fun hne ↦
      hdis' (π e) (π i) (Ne.symm hne) s hs (hxe ▸ hπ i hu)
    exact ⟨_, mem_image_of_mem _ hu, (hbij.1 this) ▸ hxe⟩
  refine ⟨himg, ?_⟩
  have h1 := IsArcFamily.image_inter ⟨hc', hend', hdis', hΓ'⟩ (π e)
  rw [← himg, ← hV, ← hφ.injOn.image_inter (hsub e) hVΓ,
    IsArcFamily.image_inter ⟨hc, hend, hdis, hΓ⟩ e, image_pair] at h1
  exact h1

end Arcs

end HandleCalculus
