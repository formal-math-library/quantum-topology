/-
The edges of a subdivision that make up a union of circles of edges.
-/
import Canon.Bridge.Proofs.PL.FaceHull
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap

/-!
# A circle of edges in a subdivision

In a subdivision of a complex a union of edges, two at each of their ends, is again a union of
edges with exactly two at each vertex on it, and is met by the open star of such an edge or vertex
only in these edges.

## Main result

* `SpineCalculus.exists_linkNeighbours`
-/

noncomputable section

open Set Filter Topology Geometry Manifold3 Manifold3.Weights
open Canon

namespace SpineCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive combination of two points lies in the open face on them. -/
theorem mem_openFace_pair [DecidableEq E] {p q : E} (h : p ≠ q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : a • p + b • q ∈ openFace ({p, q} : Finset E) := by
  refine ⟨fun y => if y = p then a else b, fun y _ => by dsimp only; split_ifs <;> assumption,
    ?_, ?_⟩ <;>
  simp [Finset.sum_pair h, h.symm, hab]

/-- A face of a subdivision in the hull of a pair has at most two vertices. -/
theorem card_le_two_of_subset_segment {R : SimplicialComplex ℝ E} {c e : Finset E}
    (hc : c ∈ R.faces) (he : e.card = 2) (h : (c : Set E) ⊆ convexHull ℝ (e : Set E)) :
    c.card ≤ 2 :=
  he ▸ (R.indep hc).card_le_card_of_subset_affineSpan (h.trans (convexHull_subset_affineSpan _))

/-- At a vertex of a subdivision on a segment of the complex exactly one edge leaves towards either
end of the segment. -/
theorem exists_unique_edge_towards [DecidableEq E] {K R : SimplicialComplex ℝ E}
    (hR : ∀ s ∈ R.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hRfin : R.faces.Finite) (hsp : R.space = K.space) {o v : E}
    (he : ({o, v} : Finset E) ∈ K.faces)
    (hov : o ≠ v) {u : E} (hu : ({u} : Finset E) ∈ R.faces) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ < 1)
    (hus : u = o + s₀ • (v - o)) :
    ∃ w, w ≠ u ∧ ({u, w} : Finset E) ∈ R.faces ∧
      w ∈ convexHull ℝ (({o, v} : Finset E) : Set E) ∧ (∃ s, s₀ < s ∧ w = o + s • (v - o)) ∧
      ∀ w', ({u, w'} : Finset E) ∈ R.faces → (∃ s, s₀ < s ∧ w' = o + s • (v - o)) → w' = w := by
  set γ : ℝ → E := fun s => o + s • (v - o)
  have hγ : Function.Injective γ := fun a b h =>
    smul_left_injective ℝ (sub_ne_zero.2 hov.symm) (add_left_cancel h)
  have hhull : convexHull ℝ (({o, v} : Finset E) : Set E) = γ '' Icc 0 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
  have hcomb : ∀ a b s : ℝ, a + b = 1 → a • u + b • γ s = γ (a * s₀ + b * s) := fun a b s hab => by
    rw [hus, eq_sub_of_add_eq hab]
    simp only [γ]
    module
  obtain ⟨U, hU, huU, hstar⟩ := exists_star_nhds hRfin hu (x := u) (by simp [openFace_singleton])
  obtain ⟨s₁, hs₁U, hs₁, hs₁'⟩ : ∃ s₁, γ s₁ ∈ U ∧ s₀ < s₁ ∧ s₁ < 1 :=
    (((show Continuous γ by fun_prop).continuousAt.eventually_mem
      (hU.mem_nhds (show γ s₀ ∈ U by rw [show γ s₀ = u from hus.symm]; exact huU))).filter_mono
        nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT h1)).exists
  have hγK : γ s₁ ∈ convexHull ℝ (({o, v} : Finset E) : Set E) :=
    hhull ▸ mem_image_of_mem γ ⟨h0.trans hs₁.le, hs₁'.le⟩
  obtain ⟨c, hc, huc, hxc⟩ := hstar _ ⟨hsp.symm ▸ K.convexHull_subset_space he hγK, hs₁U⟩
  obtain ⟨r, hr, hcr⟩ := hR c hc
  have hce : (c : Set E) ⊆ convexHull ℝ (({o, v} : Finset E) : Set E) :=
    (subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_mem hr he hcr hxc hγK)
  obtain ⟨w, hwc, hwu⟩ : ∃ w ∈ c, w ≠ u := by
    by_contra h
    push Not at h
    rw [(Finset.subset_singleton_iff'.2 h).antisymm huc, openFace_singleton] at hxc
    exact hs₁.ne' (hγ ((mem_singleton_iff.1 hxc).trans hus))
  have hcw : c = {u, w} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (Finset.singleton_subset_iff.1 huc) (Finset.singleton_subset_iff.2 hwc))
    ((card_le_two_of_subset_segment hc (Finset.card_pair hov) hce).trans
      (Finset.card_pair hwu.symm).ge)).symm
  obtain ⟨s, -, hs⟩ : w ∈ γ '' Icc 0 1 := hhull ▸ hce hwc
  have hss : s₀ < s := by
    obtain ⟨μ, hμ, hμ1, hμx⟩ := hcw ▸ hxc
    rw [Finset.sum_pair hwu.symm] at hμ1 hμx
    have e := hcomb _ _ s hμ1
    rw [hs, hμx] at e
    nlinarith [hγ e, hμ w (by simp), hμ u (by simp)]
  refine ⟨w, hwu, hcw ▸ hc, hce hwc, ⟨s, hss, hs.symm⟩, fun w' hf' ⟨s', hs', hw'⟩ => ?_⟩
  -- both open edges contain the points just beyond the vertex
  have hw'u : w' ≠ u := fun h => hs'.ne' (hγ (hw'.symm.trans (h.trans hus)))
  set m := (s₀ + min s s') / 2
  have hpoint : ∀ t, s₀ < t → m < t → γ m ∈ openFace ({u, γ t} : Finset E) := fun t ht hmt => by
    have hm : s₀ < m := by
      have := lt_min hss hs'
      simp only [m]; linarith
    set b := (m - s₀) / (t - s₀)
    have hb : 0 < b := div_pos (sub_pos.2 hm) (sub_pos.2 ht)
    have hb1 : b < 1 := (div_lt_one (sub_pos.2 ht)).2 (by linarith)
    have hbm : b * (t - s₀) = m - s₀ := div_mul_cancel₀ _ (sub_pos.2 ht).ne'
    have h := mem_openFace_pair (p := u) (q := γ t) (fun h => ht.ne' (hγ (h.symm.trans hus)))
      (sub_pos.2 hb1) hb (sub_add_cancel 1 b)
    rwa [hcomb _ _ _ (sub_add_cancel 1 b), show (1 - b) * s₀ + b * t = m by linarith] at h
  have hm : m < s ∧ m < s' := by
    have := lt_min hss hs'
    have := min_le_left s s'
    have := min_le_right s s'
    constructor <;> simp only [m] <;> linarith
  have hw'γ : γ s' = w' := hw'.symm
  have h := face_eq_of_mem_openFace hf' (hcw ▸ hc) (hw'γ ▸ hpoint s' hs' hm.2)
    (hs ▸ hpoint s hss hm.1)
  have hmem : w' ∈ ({u, w} : Finset E) := h ▸ by simp
  simpa [hw'u] using hmem

variable [DecidableEq E] {M : Type*} [TopologicalSpace M]

/-- **Edges of a union of circles in a subdivision.**  In weights of a subdivision a union of edges
of the complex, two at each of their ends, consists of edges: two at each vertex on it, and one
through each other point, with no further point of it near them. -/
theorem exists_linkNeighbours {K R : SimplicialComplex ℝ E} {f : E → M} (hK : K.faces.Finite)
    (hbij : BijOn f K.space univ) (hR : R.IsSubdivisionOf K) {W : Weights M E}
    (hWf : W.faces = R.faces) (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x)
    {H : Set (Finset E)} (hH : H ⊆ K.faces) (hcard : ∀ e ∈ H, e.card = 2)
    (h2 : ∀ e ∈ H, ∀ v ∈ e, {e' ∈ H | v ∈ e'}.ncard = 2) :
    (∀ u p, W.carrier p = {u} → p ∈ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) →
      ∃ w₁ w₂, w₁ ≠ u ∧ w₂ ≠ u ∧ w₁ ≠ w₂ ∧ ({u, w₁} : Finset E) ∈ W.faces ∧
        ({u, w₂} : Finset E) ∈ W.faces ∧
        W.closedFace {u, w₁} ∪ W.closedFace {u, w₂} ⊆ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) ∧
        ∀ q ∈ W.openStar {u}, q ∈ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) →
          q ∈ W.closedFace {u, w₁} ∪ W.closedFace {u, w₂}) ∧
    ∀ p ∈ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)), (∀ u, W.carrier p ≠ {u}) →
      ∃ u w, w ≠ u ∧ ({u, w} : Finset E) ∈ W.faces ∧ W.carrier p = {u, w} ∧
        W.closedFace {u, w} ⊆ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) ∧
        ∀ q ∈ W.openStar {u, w}, q ∈ f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) →
          q ∈ W.closedFace {u, w} := by
  set L := f '' (⋃ e ∈ H, convexHull ℝ (e : Set E))
  have hRK : ∀ s ∈ R.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun s hs => (hR.2.1 s hs).imp fun t ht => ⟨ht.1, (subset_convexHull ℝ _).trans ht.2⟩
  have hRfin : R.faces.Finite := (hK.biUnion fun t ht => hR.2.2 t ht).subset fun s hs => by
    obtain ⟨t, ht, hst⟩ := hR.2.1 s hs
    exact mem_biUnion ht ⟨hs, hst⟩
  -- a point of the link lies in an open face inside an edge of it
  have hpt : ∀ q ∈ L, ∃ e ∈ H, (W.carrier q : Set E) ⊆ convexHull ℝ (e : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    have hxR : x ∈ R.space := hR.1.symm ▸ K.convexHull_subset_space (hH he) hxe
    obtain ⟨c, hc, hxc⟩ := exists_face_mem_openFace R hxR
    have hcar : W.carrier (f x) = c := Finset.ext fun v => by
      rw [W.mem_carrier, hWw v x hxR, bary_pos_iff hc hxc]
    obtain ⟨r, hr, hcr⟩ := hRK c hc
    exact ⟨e, he, hcar ▸ (subset_convexHull ℝ _).trans
      (convexHull_subset_of_openFace_mem hr (hH he) hcr hxc hxe)⟩
  have hface : ∀ {s : Finset E} {e}, s ∈ R.faces → e ∈ H →
      (s : Set E) ⊆ convexHull ℝ (e : Set E) → W.closedFace s ⊆ L := by
    intro s e hs he hse q hq
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn (mem_univ q)
    have hxR : x ∈ R.space := hR.1.symm ▸ hx
    obtain ⟨c, hc, hxc⟩ := exists_face_mem_openFace R hxR
    have hcs : c ⊆ s := fun v hv => hq (W.mem_carrier.2 (by
      rw [hWw v x hxR]; exact (bary_pos_iff hc hxc v).2 hv))
    exact mem_image_of_mem f (mem_iUnion₂.2 ⟨e, he, convexHull_min
      ((Finset.coe_subset.2 hcs).trans hse) (convex_convexHull ℝ _)
      (openFace_subset_convexHull c hxc)⟩)
  -- two edges of the link meet only in common ends
  have hmeet : ∀ {e e'}, e ∈ H → e' ∈ H → e ≠ e' → ∀ x ∈ convexHull ℝ (e : Set E),
      x ∈ convexHull ℝ (e' : Set E) → x ∈ e ∧ x ∈ e' := by
    intro e e' he he' hne x hx hx'
    have h := K.inter_subset_convexHull (hH he) (hH he') ⟨hx, hx'⟩
    rw [← Finset.coe_inter] at h
    have h1 : (e ∩ e').card ≤ 1 := by
      by_contra h1
      refine hne ?_
      rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : e ∩ e' ⊆ e)
        (by rw [hcard e he]; omega)]
      exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard e' he']; omega)
    have hsub : ((e ∩ e' : Finset E) : Set E).Subsingleton := fun a ha b hb =>
      Finset.card_le_one.1 h1 a ha b hb
    rw [hsub.convex.convexHull_eq] at h
    exact Finset.mem_inter.1 h
  refine ⟨fun u p hp hpL => ?_, fun p hpL hp => ?_⟩
  · obtain ⟨e₀, he₀, hue₀⟩ := hpt p hpL
    rw [hp, Finset.coe_singleton, singleton_subset_iff] at hue₀
    have hu : ({u} : Finset E) ∈ R.faces := hWf ▸ hp ▸ W.carrier_mem p
    -- what the two edges have to cover
    suffices H₂ : ∃ w₁ w₂, w₁ ≠ u ∧ w₂ ≠ u ∧ w₁ ≠ w₂ ∧ ({u, w₁} : Finset E) ∈ R.faces ∧
        ({u, w₂} : Finset E) ∈ R.faces ∧ (∃ e ∈ H, u ∈ convexHull ℝ (e : Set E) ∧
          w₁ ∈ convexHull ℝ (e : Set E)) ∧ (∃ e ∈ H, u ∈ convexHull ℝ (e : Set E) ∧
          w₂ ∈ convexHull ℝ (e : Set E)) ∧ ∀ w', w' ≠ u → ({u, w'} : Finset E) ∈ R.faces →
          (∃ e ∈ H, u ∈ convexHull ℝ (e : Set E) ∧ w' ∈ convexHull ℝ (e : Set E)) →
            w' = w₁ ∨ w' = w₂ by
      obtain ⟨w₁, w₂, hw₁, hw₂, hw, hf₁, hf₂, ⟨e₁, he₁, hu₁, hwe₁⟩, ⟨e₂, he₂, hu₂, hwe₂⟩,
        hall⟩ := H₂
      refine ⟨w₁, w₂, hw₁, hw₂, hw, hWf.symm ▸ hf₁, hWf.symm ▸ hf₂, union_subset
        (hface hf₁ he₁ (by simp [insert_subset_iff, hu₁, hwe₁]))
        (hface hf₂ he₂ (by simp [insert_subset_iff, hu₂, hwe₂])), fun q hq hqL => ?_⟩
      obtain ⟨e, he, hqe⟩ := hpt q hqL
      have huq : u ∈ W.carrier q := hq (Finset.mem_singleton_self u)
      have hcq : W.carrier q ∈ R.faces := hWf ▸ W.carrier_mem q
      by_cases hsingle : W.carrier q ⊆ {u}
      · exact .inl (hsingle.trans (by simp))
      obtain ⟨w', hw', hw'u⟩ := Finset.not_subset.1 hsingle
      rw [Finset.mem_singleton] at hw'u
      have heq : W.carrier q = {u, w'} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset huq (Finset.singleton_subset_iff.2 hw'))
        ((card_le_two_of_subset_segment hcq (hcard e he) hqe).trans
          (Finset.card_pair (Ne.symm hw'u)).ge)).symm
      rcases hall w' hw'u (heq ▸ hcq) ⟨e, he, hqe huq, hqe hw'⟩ with rfl | rfl
      exacts [.inl heq.le, .inr heq.le]
    -- on an edge from the vertex, the edge of the subdivision towards its end
    by_cases hend : ∃ e ∈ H, u ∈ e
    · obtain ⟨e, he, hue⟩ := hend
      obtain ⟨e₁, e₂, hne, hset⟩ := ncard_eq_two.1 (h2 e he u hue)
      have he₁ : e₁ ∈ H ∧ u ∈ e₁ := hset.ge (mem_insert e₁ _)
      have he₂ : e₂ ∈ H ∧ u ∈ e₂ := hset.ge (mem_insert_of_mem _ rfl)
      have hray : ∀ {e : Finset E}, e ∈ H → u ∈ e → ∃ w, w ≠ u ∧ ({u, w} : Finset E) ∈ R.faces ∧
          w ∈ convexHull ℝ (e : Set E) ∧ ∀ w', w' ≠ u → ({u, w'} : Finset E) ∈ R.faces →
            w' ∈ convexHull ℝ (e : Set E) → w' = w := by
        intro e he hue
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hcard e he)
        obtain ⟨v, huv, heq⟩ : ∃ v, u ≠ v ∧ ({a, b} : Finset E) = {u, v} := by
          rcases Finset.mem_insert.1 hue with rfl | h
          · exact ⟨b, hab, rfl⟩
          · obtain rfl := Finset.mem_singleton.1 h
            exact ⟨a, hab.symm, Finset.pair_comm a u⟩
        rw [heq] at he ⊢
        obtain ⟨w, hwu, hwf, hwe, -, huniq⟩ := exists_unique_edge_towards hRK hRfin hR.1 (hH he)
          huv hu le_rfl one_pos (by simp)
        refine ⟨w, hwu, hwf, hwe, fun w' hw'u hw'f hw'e => huniq w' hw'f ?_⟩
        rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hw'e
        obtain ⟨s, hs, rfl⟩ := hw'e
        exact ⟨s, hs.1.lt_of_ne fun h => hw'u (by simp [← h]), rfl⟩
      obtain ⟨w₁, hw₁, hf₁, hwe₁, huniq₁⟩ := hray he₁.1 he₁.2
      obtain ⟨w₂, hw₂, hf₂, hwe₂, huniq₂⟩ := hray he₂.1 he₂.2
      refine ⟨w₁, w₂, hw₁, hw₂, fun h => hw₁ ?_, hf₁, hf₂,
        ⟨e₁, he₁.1, subset_convexHull ℝ _ he₁.2, hwe₁⟩,
        ⟨e₂, he₂.1, subset_convexHull ℝ _ he₂.2, hwe₂⟩, fun w' hw' hf' ⟨e', he', hue', hwe'⟩ => ?_⟩
      · have hm := hmeet he₁.1 he₂.1 hne w₁ hwe₁ (h ▸ hwe₂)
        have h1 : (e₁ ∩ e₂).card ≤ 1 := by
          by_contra h1
          refine hne ?_
          rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : e₁ ∩ e₂ ⊆ e₁)
            (by rw [hcard e₁ he₁.1]; omega)]
          exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hcard e₂ he₂.1]; omega)
        exact Finset.card_le_one.1 h1 w₁ (Finset.mem_inter.2 hm) u
          (Finset.mem_inter.2 ⟨he₁.2, he₂.2⟩)
      · have hue'' : u ∈ e' := by
          by_cases h : e' = e₁
          · exact h ▸ he₁.2
          · exact (hmeet he' he₁.1 h u hue' (subset_convexHull ℝ _ he₁.2)).1
        rcases hset.le ⟨he', hue''⟩ with rfl | rfl
        exacts [.inl (huniq₁ w' hw' hf' hwe'), .inr (huniq₂ w' hw' hf' hwe')]
    · push Not at hend
      obtain ⟨o, v, hov, rfl⟩ := Finset.card_eq_two.1 (hcard e₀ he₀)
      have hue := hue₀
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hue
      obtain ⟨s₀, hs₀, hus : o + s₀ • (v - o) = u⟩ := hue
      have hs0 : 0 < s₀ := hs₀.1.lt_of_ne fun h => hend _ he₀ (by simp [← hus, ← h])
      have hs1 : s₀ < 1 := hs₀.2.lt_of_ne fun h => hend _ he₀ (by simp [← hus, h])
      have hback : ∀ s : ℝ, o + s • (v - o) = v + (1 - s) • (o - v) := fun s => by module
      obtain ⟨w₁, hw₁, hf₁, hwe₁, ⟨t₁, ht₁, hwt₁⟩, huniq₁⟩ :=
        exists_unique_edge_towards hRK hRfin hR.1 (hH he₀) hov hu hs0.le hs1 hus.symm
      obtain ⟨w₂, hw₂, hf₂, hwe₂, ⟨t₂, ht₂, hwt₂⟩, huniq₂⟩ :=
        exists_unique_edge_towards hRK hRfin hR.1 (Finset.pair_comm o v ▸ hH he₀) hov.symm hu
          (sub_nonneg.2 hs1.le) (sub_lt_self 1 hs0) (hus.symm.trans (hback s₀))
      rw [Finset.pair_comm v o] at hwe₂
      refine ⟨w₁, w₂, hw₁, hw₂, fun h => ?_, hf₁, hf₂, ⟨_, he₀, hue₀, hwe₁⟩,
        ⟨_, he₀, hue₀, hwe₂⟩, fun w' hw' hf' ⟨e', he', hue', hwe'⟩ => ?_⟩
      · rw [hwt₁, hwt₂, hback, add_right_inj] at h
        linarith [smul_left_injective ℝ (sub_ne_zero.2 hov) h]
      · obtain rfl : e' = {o, v} := by
          by_contra h
          exact hend e' he' (hmeet he' he₀ h u hue' hue₀).1
        rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hwe'
        obtain ⟨s, -, hws : o + s • (v - o) = w'⟩ := hwe'
        rcases lt_trichotomy s₀ s with h | rfl | h
        · exact .inl (huniq₁ w' hf' ⟨s, h, hws.symm⟩)
        · exact absurd (hws.symm.trans hus) hw'
        · exact .inr (huniq₂ w' hf' ⟨1 - s, by linarith, hws.symm.trans (hback s)⟩)
  · obtain ⟨e, he, hpe⟩ := hpt p hpL
    have hc : W.carrier p ∈ R.faces := hWf ▸ W.carrier_mem p
    have hle := card_le_two_of_subset_segment hc (hcard e he) hpe
    have hpos := (W.carrier_nonempty p).card_pos
    have htwo : (W.carrier p).card = 2 := by
      rcases Nat.lt_or_ge (W.carrier p).card 2 with h | h
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (by omega : (W.carrier p).card = 1)
        exact absurd hu (hp u)
      · omega
    obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.1 htwo
    refine ⟨u, w, huw.symm, hWf.symm ▸ heq ▸ hc, heq,
      hface (heq ▸ hc) he (heq ▸ hpe), fun q hq hqL => ?_⟩
    obtain ⟨e', he', hqe⟩ := hpt q hqL
    exact (Finset.eq_of_subset_of_card_le hq
      ((card_le_two_of_subset_segment (hWf ▸ W.carrier_mem q) (hcard e' he') hqe).trans
        (Finset.card_pair huw).ge)).ge

end SpineCalculus

end
