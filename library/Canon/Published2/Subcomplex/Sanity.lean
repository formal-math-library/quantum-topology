import Canon.Published2.Subcomplex
import Canon.Lemmas.DefectTQFT.PL.FullSubcomplexRefinement
import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Lemmas.SimplicialComplex.UnitSegmentLocal

/-!
# Tests for subcomplexes and their underlying spaces

A subcomplex is determined by its underlying space: it consists of the simplices that lie there. A
subset of the polyhedron is the space of a subcomplex when it contains every closed simplex whose
interior it meets, so that unions and intersections of such sets are such sets again. If a complex
is subdivided, the new simplices that lie in the space of a subcomplex subdivide this subcomplex.
-/

namespace Published2.SubcomplexTests

open Geometry Subcomplex SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {X Y : Set E}

/-- The simplices of `K` that lie in `X` form the largest subcomplex of `K` inside `X`. -/
theorem le_simplicesIn_iff : L ≤ simplicesIn K X ↔ L ≤ K ∧ L.space ⊆ X := by
  refine ⟨fun h => ⟨fun s hs => (h hs).1, fun x hx => ?_⟩, fun h s hs =>
    ⟨h.1 hs, (convexHull_subset_space hs).trans h.2⟩⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact (h hs).2 hxs

/-- A set is the space of a subcomplex when the simplices in it cover it. -/
theorem isSubcomplexSpace_iff : IsSubcomplexSpace K X ↔ (simplicesIn K X).space = X := by
  refine ⟨?_, fun h => ⟨simplicesIn K X, fun s hs => hs.1, h⟩⟩
  rintro ⟨L, hL, rfl⟩
  refine (le_simplicesIn_iff.1 le_rfl).2.antisymm fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact mem_space_iff.2 ⟨s, ⟨hL hs, convexHull_subset_space hs⟩, hxs⟩

/-- A simplex has an interior point: its centre. -/
theorem exists_interior_point {s : Finset E} (hs : s ∈ K.faces) :
    ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧
      ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.2 (nonempty_of_mem_faces hs).card_pos
  have h1 : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  exact ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hpos, h1, (convex_convexHull ℝ _).sum_mem
    (fun v _ => (inv_pos.2 hpos).le) h1 fun v hv => subset_convexHull ℝ _ hv⟩

/-- A subcomplex consists of the simplices that lie in its underlying space. -/
theorem simplicesIn_space (h : L ≤ K) : simplicesIn K L.space = L := by
  refine le_antisymm (fun s hs => ?_) (le_simplicesIn_iff.2 ⟨h, le_rfl⟩)
  obtain ⟨w, hw, h1, hx⟩ := exists_interior_point hs.1
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hs.2 hx)
  exact L.down_closed ht (subset_of_pos_weights hs.1 (h ht) hw h1 hxt) (nonempty_of_mem_faces hs)

/-- A set is the space of at most one subcomplex. -/
theorem existsUnique_subcomplex (h : IsSubcomplexSpace K X) : ∃! L, L ≤ K ∧ L.space = X := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L, ⟨hL, rfl⟩, fun M hM => by rw [← simplicesIn_space hM.1, hM.2, simplicesIn_space hL]⟩

/-- A subset of the polyhedron is the space of a subcomplex exactly when it contains each closed
simplex `s` that has an interior point, a combination of all vertices of `s` with positive weights,
in the set. -/
theorem isSubcomplexSpace_iff_interior :
    IsSubcomplexSpace K X ↔ X ⊆ K.space ∧ ∀ s ∈ K.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 < w v) →
      ∑ v ∈ s, w v = 1 → ∑ v ∈ s, w v • v ∈ X → convexHull ℝ (s : Set E) ⊆ X := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun x hx => ?_, fun s hs w hw h1 hx => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      exact mem_space_iff.2 ⟨s, hL hs, hxs⟩
    · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
      exact convexHull_subset_space
        (L.down_closed ht (subset_of_pos_weights hs (hL ht) hw h1 hxt) (nonempty_of_mem_faces hs))
  · rintro ⟨hX, h⟩
    refine isSubcomplexSpace_iff.2 ((le_simplicesIn_iff.1 le_rfl).2.antisymm fun x hx => ?_)
    obtain ⟨c, ⟨hc, h0, h1⟩, rfl⟩ := mem_space_iff_exists_weights.1 (hX hx)
    have hsub := h c.support hc c
      (fun v hv => (h0 v).lt_of_ne (Finsupp.mem_support_iff.1 hv).symm)
      (by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h1) hx
    exact mem_space_iff.2 ⟨c.support, ⟨hc, hsub⟩,
      mem_convexHull_iff_exists_finsupp.2 ⟨c, subset_rfl, h0, h1, rfl⟩⟩

/-- Unions and intersections of spaces of subcomplexes are spaces of subcomplexes. -/
theorem isSubcomplexSpace_union_inter (hX : IsSubcomplexSpace K X) (hY : IsSubcomplexSpace K Y) :
    IsSubcomplexSpace K (X ∪ Y) ∧ IsSubcomplexSpace K (X ∩ Y) := by
  rw [isSubcomplexSpace_iff_interior] at hX hY ⊢
  rw [isSubcomplexSpace_iff_interior]
  refine ⟨⟨Set.union_subset hX.1 hY.1, fun s hs w hw h1 h => h.elim
    (fun h => (hX.2 s hs w hw h1 h).trans Set.subset_union_left)
    fun h => (hY.2 s hs w hw h1 h).trans Set.subset_union_right⟩,
    Set.inter_subset_left.trans hX.1, fun s hs w hw h1 h =>
      Set.subset_inter (hX.2 s hs w hw h1 h.1) (hY.2 s hs w hw h1 h.2)⟩

/-- **The induced subdivision.** If `K'` subdivides `K`, then the simplices of `K'` that lie in the
space of a subcomplex of `K` subdivide this subcomplex. -/
theorem isSubdivisionOf_simplicesIn {K' : SimplicialComplex ℝ E} (h : K'.IsSubdivisionOf K)
    (hL : L ≤ K) : (simplicesIn K' L.space).IsSubdivisionOf L := by
  classical
  obtain ⟨hspace, hsub, hfin⟩ := h
  -- a simplex of `K'` with an interior point in a simplex of `L` lies in a simplex of `L`
  have key : ∀ s ∈ K'.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 < w v) → ∑ v ∈ s, w v = 1 →
      ∑ v ∈ s, w v • v ∈ L.space → ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ t := by
    intro s hs w hw h1 hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨u, hu, hsu⟩ := hsub s hs
    exact ⟨t, ht, convexHull_min (fun v hv =>
      subset_convexHull_of_sum_mem (hL ht) hu hsu hw h1 hxt hv) (convex_convexHull ℝ _)⟩
  refine ⟨isSubcomplexSpace_iff.1 (isSubcomplexSpace_iff_interior.2 ⟨?_, ?_⟩), ?_, fun t ht => ?_⟩
  · rw [hspace]
    exact (isSubcomplexSpace_iff_interior.1 ⟨L, hL, rfl⟩).1
  · intro s hs w hw h1 hx
    obtain ⟨t, ht, hst⟩ := key s hs w hw h1 hx
    exact hst.trans (convexHull_subset_space ht)
  · intro s hs
    obtain ⟨w, hw, h1, hx⟩ := exists_interior_point hs.1
    exact key s hs.1 w hw h1 (hs.2 hx)
  · exact (hfin t (hL ht)).subset fun s hs => ⟨hs.1.1, hs.2⟩

/-- The ends of the segment `[0, 1]` are simplices that lie in the set `{0, 1}`, the segment itself
is none. -/
theorem mem_simplicesIn_unitSegment :
    {0} ∈ (simplicesIn unitSegment {0, 1}).faces ∧
      {0, 1} ∉ (simplicesIn unitSegment {0, 1}).faces := by
  refine ⟨⟨mem_faces_unitSegment.2 (by simp), by simp⟩, fun h => ?_⟩
  have h1 : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) := h.2 (by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]
    norm_num)
  norm_num at h1

/-- In the segment `[0, 1]` the end `0` is a subcomplex and the half segment `[0, 1/2]` is none. -/
theorem isSubcomplexSpace_unitSegment :
    IsSubcomplexSpace unitSegment {0} ∧ ¬ IsSubcomplexSpace unitSegment (Set.Icc 0 (1 / 2)) := by
  constructor
  · refine isSubcomplexSpace_iff.2 ((le_simplicesIn_iff.1 le_rfl).2.antisymm ?_)
    rintro _ rfl
    exact mem_space_iff.2 ⟨{0}, ⟨mem_faces_unitSegment.2 (by simp), by simp⟩, by simp⟩
  · intro h
    have h2 := (isSubcomplexSpace_iff_interior.1 h).2 {0, 1} (mem_faces_unitSegment.2 (by simp))
      (fun x => if x = 0 then 3 / 4 else 1 / 4) (fun v _ => by split_ifs <;> norm_num)
      (by rw [Finset.sum_pair zero_ne_one]; norm_num)
      (by rw [Finset.sum_pair zero_ne_one]; norm_num)
    have h3 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := h2 (subset_convexHull ℝ _ (by simp))
    norm_num at h3

end Published2.SubcomplexTests
