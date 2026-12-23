import Canon.Lemmas.SimplicialComplex.UnitSegmentLocal
import Canon.Published2.DualBlock
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join

/-!
# Tests for dual blocks

The blocks of the unit segment, the blocks of the vertices cover the polyhedron, the block of a face
is the cone from its barycentre over the boundary of the block, and the boundary of a block consists
of the blocks of the larger faces. The interiors of the simplices of a block lie on a dual cell.
-/

namespace Published2.DualBlock.Sanity

open DefectTQFT Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}

private theorem centroid_eq {s : Finset E} (hs : s.Nonempty) :
    s.centroid ℝ id = ∑ v ∈ s, (s.card : ℝ)⁻¹ • v := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hs)]
  rfl

private theorem centroid_mem {s t : Finset E} (hs : s.Nonempty) (hst : s ⊆ t) :
    s.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
  convexHull_mono (Finset.coe_subset.2 hst) (s.centroid_mem_convexHull hs)

private theorem exists_chain (n : ℕ) : ∀ u : Finset E, u.card = n → u.Nonempty → ∀ w : E → ℝ,
    (∀ v ∈ u, 0 ≤ w v) → ∑ v ∈ u, w v = 1 → ∃ c : Finset (Finset E), c.Nonempty ∧
      (∀ t ∈ c, t.Nonempty ∧ t ⊆ u) ∧ IsChain (· ⊆ ·) (c : Set (Finset E)) ∧
        ∑ v ∈ u, w v • v ∈ convexHull ℝ ((fun s => s.centroid ℝ id) '' (c : Set (Finset E))) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hne w hw hsum
    obtain ⟨v₀, hv₀, hmin⟩ := u.exists_min_image w hne
    have hcard : (0 : ℝ) < u.card := Nat.cast_pos.2 hne.card_pos
    have hle : u.card * w v₀ ≤ 1 := by
      rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hmin
    have hsplit : ∑ v ∈ u, w v • v =
        (u.card * w v₀) • u.centroid ℝ id + ∑ v ∈ u, (w v - w v₀) • v := by
      rw [centroid_eq hne, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    have hrest : ∑ v ∈ u, (w v - w v₀) = 1 - u.card * w v₀ := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul]
    rcases hle.eq_or_lt with h1 | h1
    · refine ⟨{u}, Finset.singleton_nonempty u, fun t ht => ?_, ?_, ?_⟩
      · rw [Finset.mem_singleton.1 ht]
        exact ⟨hne, subset_rfl⟩
      · rw [Finset.coe_singleton]
        exact Set.subsingleton_singleton.isChain
      · have hzero : ∀ v ∈ u, w v - w v₀ = 0 := by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.2 (hmin v hv)).1 ?_
          rw [hrest, h1, sub_self]
        rw [hsplit, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
          add_zero]
        exact subset_convexHull ℝ _ ⟨u, Finset.mem_coe.2 (Finset.mem_singleton_self u), rfl⟩
    · have hpos : 0 < 1 - u.card * w v₀ := sub_pos.2 h1
      have hne' : (u.erase v₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [← Finset.sum_erase u (sub_self (w v₀)), h, Finset.sum_empty] at hrest
        exact hpos.ne hrest
      obtain ⟨c, hc, hcu, hchain, hmem⟩ := ih (u.erase v₀).card
        (hu ▸ Finset.card_erase_lt_of_mem hv₀) (u.erase v₀) rfl hne'
        (fun v => (w v - w v₀) / (1 - u.card * w v₀))
        (fun v hv => div_nonneg (sub_nonneg.2 (hmin v (Finset.mem_of_mem_erase hv))) hpos.le) (by
          rw [← Finset.sum_div, Finset.sum_erase u (sub_self (w v₀)), hrest, div_self hpos.ne'])
      refine ⟨insert u c, Finset.insert_nonempty u c, fun t ht => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · exact ⟨hne, subset_rfl⟩
        · exact ⟨(hcu t ht).1, (hcu t ht).2.trans (Finset.erase_subset v₀ u)⟩
      · rw [Finset.coe_insert]
        exact hchain.insert fun t ht _ => .inr ((hcu t ht).2.trans (Finset.erase_subset v₀ u))
      · rw [hsplit, Finset.coe_insert, Set.image_insert_eq]
        have h2 : ∑ v ∈ u, (w v - w v₀) • v = (1 - u.card * w v₀) •
            ∑ v ∈ u.erase v₀, ((w v - w v₀) / (1 - u.card * w v₀)) • v := by
          rw [Finset.smul_sum, ← Finset.sum_erase u (by rw [sub_self, zero_smul])]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
        rw [h2]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert _ _))
          (convexHull_mono (Set.subset_insert _ _) hmem)
          (mul_nonneg hcard.le (hw v₀ hv₀)) hpos.le (add_sub_cancel _ _)

private theorem mem_spannedBy {S : Set (Finset E)} {x : E} : x ∈ spannedBy K S ↔
    ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧
      IsChain (· ⊆ ·) (c : Set (Finset E)) ∧ (∀ s ∈ c, s ∈ S) ∧
        x ∈ convexHull ℝ ((fun s => s.centroid ℝ id) '' (c : Set (Finset E))) := by
  simp only [spannedBy, Set.mem_iUnion₂]
  constructor
  · rintro ⟨c, ⟨hc, hS⟩, hx⟩
    exact ⟨c, hc.1, hc.2.1, hc.2.2, hS, hx⟩
  · rintro ⟨c, h1, h2, h3, hS, hx⟩
    exact ⟨c, ⟨⟨h1, h2, h3⟩, hS⟩, hx⟩

/-- Property. The barycentric subdivision covers the polyhedron. -/
theorem spannedBy_univ : spannedBy K Set.univ = K.space := by
  ext x
  rw [mem_spannedBy, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨c, hne, hc, hchain, -, hx⟩
    obtain ⟨t, ht, hmax⟩ := c.exists_max_image Finset.card hne
    refine ⟨t, hc t ht, convexHull_min ?_ (convex_convexHull ℝ _) hx⟩
    rintro _ ⟨s, hs, rfl⟩
    refine centroid_mem (K.nonempty_of_mem_faces (hc s hs)) ?_
    rcases hchain.total hs ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax s hs)).ge
  · rintro ⟨t, ht, hx⟩
    obtain ⟨w, hw, hsum, rfl⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨c, hne, hc, hchain, hmem⟩ :=
      exists_chain t.card t rfl (K.nonempty_of_mem_faces ht) w hw hsum
    exact ⟨c, hne, fun s hs => K.down_closed ht (hc s hs).2 (hc s hs).1, hchain,
      fun _ _ => Set.mem_univ _, hmem⟩

/-- Property. The polyhedron is the union of the blocks dual to the vertices. -/
theorem iUnion_block : ⋃ v ∈ K.vertices, block K {v} = K.space := by
  rw [← spannedBy_univ]
  ext x
  simp only [Set.mem_iUnion₂, block, mem_spannedBy]
  constructor
  · rintro ⟨v, -, c, h1, h2, h3, -, hx⟩
    exact ⟨c, h1, h2, h3, fun _ _ => Set.mem_univ _, hx⟩
  · rintro ⟨c, h1, h2, h3, -, hx⟩
    obtain ⟨t, ht, hmin⟩ := c.exists_min_image Finset.card h1
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (h2 t ht)
    refine ⟨v, K.down_closed (h2 t ht) (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), c, h1, h2, h3, fun s hs => ?_, hx⟩
    refine Finset.singleton_subset_iff.2 ?_
    rcases h3.total ht hs with h | h
    · exact h hv
    · exact (Finset.eq_of_subset_of_card_le h (hmin s hs)).ge hv

/-- Property. The boundary of a block consists of the blocks dual to the larger faces. -/
theorem blockBoundary_eq_iUnion (s : Finset E) :
    blockBoundary K s = ⋃ t ∈ {t ∈ K.faces | s ⊂ t}, block K t := by
  ext x
  simp only [Set.mem_iUnion₂, blockBoundary, block, mem_spannedBy]
  constructor
  · rintro ⟨c, h1, h2, h3, h4, hx⟩
    obtain ⟨t, ht, hmin⟩ := c.exists_min_image Finset.card h1
    refine ⟨t, ⟨h2 t ht, h4 t ht⟩, c, h1, h2, h3, fun u hu => ?_, hx⟩
    rcases h3.total ht hu with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin u hu)).ge
  · rintro ⟨t, ⟨-, ht⟩, c, h1, h2, h3, h4, hx⟩
    exact ⟨c, h1, h2, h3, fun u hu => ht.trans_subset (h4 u hu), hx⟩

/-- Property. The block dual to a maximal face is its barycentre. -/
theorem block_of_maximal {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) : block K s = {s.centroid ℝ id} := by
  ext x
  simp only [block, mem_spannedBy]
  constructor
  · rintro ⟨c, h1, h2, h3, h4, hx⟩
    obtain rfl : c = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨h1, fun t ht => hmax t (h2 t ht) (h4 t ht)⟩
    rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hx
    exact hx
  · rintro rfl
    refine ⟨{s}, Finset.singleton_nonempty s, by simpa using hs, ?_, by simp, ?_⟩
    · rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.isChain
    · exact subset_convexHull ℝ _ ⟨s, Finset.mem_coe.2 (Finset.mem_singleton_self s), rfl⟩

/-- Property. A block is the cone over its boundary with the barycentre of the face as its apex. -/
theorem block_eq_convexJoin {s : Finset E} (hs : s ∈ K.faces) (h : (blockBoundary K s).Nonempty) :
    block K s = convexJoin ℝ {s.centroid ℝ id} (blockBoundary K s) := by
  classical
  ext x
  rw [mem_convexJoin]
  constructor
  · intro hx
    obtain ⟨c, h1, h2, h3, h4, hx⟩ := mem_spannedBy.1 hx
    refine ⟨_, rfl, ?_⟩
    rcases (c.erase s).eq_empty_or_nonempty with hc | hc
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, hb, ?_⟩
      obtain rfl : c = {s} :=
        (Finset.erase_eq_empty_iff c s).1 hc |>.resolve_left h1.ne_empty
      rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hx
      rw [Set.mem_singleton_iff.1 hx]
      exact left_mem_segment ℝ _ b
    · have hx' : x ∈ convexHull ℝ (insert (s.centroid ℝ id)
          ((fun s => s.centroid ℝ id) '' ((c.erase s : Finset (Finset E)) : Set (Finset E)))) := by
        refine convexHull_mono ?_ hx
        rintro _ ⟨t, ht, rfl⟩
        by_cases hts : t = s
        · exact .inl (hts ▸ rfl)
        · exact .inr ⟨t, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hts, ht⟩), rfl⟩
      rw [convexHull_insert ((Finset.coe_nonempty.2 hc).image _)] at hx'
      obtain ⟨_, rfl, b, hb, hxb⟩ := mem_convexJoin.1 hx'
      refine ⟨b, mem_spannedBy.2 ⟨c.erase s, hc, fun t ht => h2 t (Finset.mem_of_mem_erase ht),
        h3.mono (Finset.coe_subset.2 (Finset.erase_subset s c)), fun t ht => ?_, hb⟩, hxb⟩
      exact (h4 t (Finset.mem_of_mem_erase ht)).ssubset_of_ne (Finset.ne_of_mem_erase ht).symm
  · rintro ⟨_, rfl, b, hb, hxb⟩
    obtain ⟨c, h1, h2, h3, h4, hb⟩ := mem_spannedBy.1 hb
    refine mem_spannedBy.2 ⟨insert s c, Finset.insert_nonempty s c, ?_, ?_, ?_, ?_⟩
    · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hs, h2⟩
    · rw [Finset.coe_insert]
      exact h3.insert fun t ht _ => .inl (subset_of_ssubset (h4 t ht))
    · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨Finset.Subset.refl s, fun t ht => (h4 t ht).1⟩
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (convexHull_mono (Set.subset_insert _ _) hb) hxb

/-- Link. The block dual to a face `s` is the union of the simplices of the barycentric subdivision
whose interiors lie on the dual cell `DefectTQFT.dualCell` of `s`. -/
theorem block_eq_iUnion_dualCell [DecidableEq E] {s : Finset E} (hs : s ∈ K.faces) :
    block K s =
      ⋃ c ∈ {c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces | dualCell c = s},
        convexHull ℝ ((fun t => t.centroid ℝ id) '' (c : Set (Finset E))) := by
  ext x
  rw [block, mem_spannedBy, Set.mem_iUnion₂]
  constructor
  · rintro ⟨c, h1, h2, h3, h4, hx⟩
    have hc : (c : Set (Finset E)) ⊆ (insert s c : Finset (Finset E)) :=
      Finset.coe_subset.2 (Finset.subset_insert s c)
    refine ⟨insert s c, ⟨⟨Finset.insert_nonempty s c, Finset.forall_mem_insert _ _ _ |>.2 ⟨hs, h2⟩,
      ?_⟩, ?_⟩, convexHull_mono (Set.image_mono hc) hx⟩
    · rw [Finset.coe_insert]
      exact h3.insert fun t ht _ => .inl (h4 t ht)
    · rw [dualCell, dif_pos (Finset.insert_nonempty s c)]
      exact (Finset.inf'_le id (Finset.mem_insert_self s c)).antisymm
        (Finset.le_inf' _ _ (Finset.forall_mem_insert _ _ _ |>.2 ⟨le_rfl, h4⟩))
  · rintro ⟨c, ⟨⟨h1, h2, h3⟩, rfl⟩, hx⟩
    refine ⟨c, h1, h2, h3, fun t ht => ?_, hx⟩
    rw [dualCell, dif_pos h1]
    exact Finset.inf'_le id ht

/-- Example. In the segment from `0` to `1` the block dual to the end `0` is the half of the segment
next to it, with the midpoint as its boundary, and the block dual to the edge is the midpoint. -/
theorem block_unitSegment :
    block SimplicialComplex.unitSegment {0} = Set.Icc 0 (1 / 2) ∧
      blockBoundary SimplicialComplex.unitSegment {0} = {1 / 2} ∧
        block SimplicialComplex.unitSegment {0, 1} = {1 / 2} := by
  have hedge : {0, 1} ∈ SimplicialComplex.unitSegment.faces :=
    SimplicialComplex.mem_faces_unitSegment.2 ⟨Finset.insert_nonempty _ _, subset_rfl⟩
  have hend : {0} ∈ SimplicialComplex.unitSegment.faces :=
    SimplicialComplex.mem_faces_unitSegment.2 ⟨Finset.singleton_nonempty _, by simp⟩
  have hmid : ({0, 1} : Finset ℝ).centroid ℝ id = 1 / 2 := by
    rw [centroid_eq (Finset.insert_nonempty _ _), Finset.sum_pair zero_ne_one,
      Finset.card_pair zero_ne_one]
    norm_num
  have h1 : block SimplicialComplex.unitSegment {0, 1} = {1 / 2} := by
    rw [block_of_maximal hedge fun t ht h =>
      (SimplicialComplex.mem_faces_unitSegment.1 ht).2.antisymm h, hmid]
  have h2 : blockBoundary SimplicialComplex.unitSegment {0} = {1 / 2} := by
    rw [blockBoundary_eq_iUnion, ← h1]
    have hset : {t ∈ SimplicialComplex.unitSegment.faces | {0} ⊂ t} = {{0, 1}} := by
      ext t
      constructor
      · rintro ⟨ht, h0⟩
        have ht' := (SimplicialComplex.mem_faces_unitSegment.1 ht).2
        refine Finset.eq_of_subset_of_card_le ht' ?_
        rw [Finset.card_pair zero_ne_one]
        exact Finset.card_lt_card h0
      · rintro rfl
        exact ⟨hedge, by simp, fun h => one_ne_zero (Finset.mem_singleton.1
          (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))))⟩
    rw [hset, Set.biUnion_singleton]
  refine ⟨?_, h2, h1⟩
  rw [block_eq_convexJoin hend (h2 ▸ Set.singleton_nonempty _), h2, Finset.centroid_singleton,
    convexJoin_singletons, segment_eq_Icc (by norm_num)]
  rfl

end Published2.DualBlock.Sanity
