import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.UnitSegmentLocal
import Canon.Published2.DerivedSubdivision.Sanity
import Canon.Published2.OpenStar
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for open stars

The interior of a simplex is that of Mathlib.  The open stars in the unit segment; the open star
consists of the points of the polyhedron that lie in no simplex without the given face, so it is
open; its closure is the closed star; and in the standard realisation of an abstract complex it is
given by positive barycentric coordinates.
-/

namespace Published2.OpenStar.Sanity

open Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}

/-- Example. The interior of a vertex is this point. -/
theorem simplexInterior_singleton (v : E) : simplexInterior {v} = {v} := by
  simp [simplexInterior]

/-- Link. The interior of a simplex of positive dimension is that of Mathlib. -/
theorem simplexInterior_eq_interior {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ E n) :
    simplexInterior (Finset.univ.map ⟨s.points, s.independent.injective⟩) = s.interior := by
  rw [← Set.sdiff_sdiff_cancel_left s.interior_subset_closedInterior, s.closedInterior_sdiff_interior,
    ← Affine.Simplex.convexHull_eq_closedInterior, simplexInterior]
  congr 1
  · simp
  refine subset_antisymm (Set.iUnion₂_subset fun u hu => ?_) (Set.iUnion_subset fun i => ?_)
  · obtain ⟨v, hv, hvu⟩ := Finset.exists_of_ssubset hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
    refine Set.subset_iUnion_of_subset i ?_
    rw [← Affine.Simplex.convexHull_eq_closedInterior, s.range_faceOpposite_points]
    refine convexHull_mono fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (hu.1 hx)
    exact ⟨j, fun h => hvu (h ▸ hx), rfl⟩
  · rw [← Affine.Simplex.convexHull_eq_closedInterior, s.range_faceOpposite_points]
    refine Set.subset_iUnion₂_of_subset ((Finset.univ.erase i).map ⟨s.points, s.independent.injective⟩)
      ?_ ?_
    · exact Finset.map_ssubset_map.2 (Finset.erase_ssubset (Finset.mem_univ i))
    · refine convexHull_mono ?_
      rintro _ ⟨j, hj, rfl⟩
      exact Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- Property. Every point of the polyhedron lies in the interior of a simplex, which is a face of
every simplex that contains the point. -/
theorem exists_mem_simplexInterior {x : E} (hx : x ∈ K.space) :
    ∃ t ∈ K.faces, x ∈ simplexInterior t ∧
      ∀ u ∈ K.faces, x ∈ convexHull ℝ (u : Set E) → t ⊆ u := by
  classical
  obtain ⟨t₀, ht₀, hx₀⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨t, ⟨ht, hxt⟩, hmin⟩ := WellFounded.has_min (measure (Finset.card (α := E))).wf
    {t | t ∈ K.faces ∧ x ∈ convexHull ℝ (t : Set E)} ⟨t₀, ht₀, hx₀⟩
  have hne (u : Finset E) (hxu : x ∈ convexHull ℝ (u : Set E)) : u.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨x, hxu⟩
  have hsub (u : Finset E) (hu : u ∈ K.faces) (hxu : x ∈ convexHull ℝ (u : Set E)) : t ⊆ u := by
    have h1 : x ∈ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull ht hu ⟨hxt, hxu⟩
    have h2 := hmin (t ∩ u) ⟨K.down_closed ht Finset.inter_subset_left (hne _ h1), h1⟩
    exact Finset.inter_eq_left.1
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (not_lt.1 h2))
  refine ⟨t, ht, ⟨hxt, fun h => ?_⟩, hsub⟩
  obtain ⟨u, hut, hxu⟩ := Set.mem_iUnion₂.1 h
  exact hut.2 (hsub u (K.down_closed ht hut.1 (hne u hxu)) hxu)

/-- Property. The open star of `s` consists of the points of the polyhedron that lie in no simplex
without the face `s`. -/
theorem mem_openStar_iff {s : Finset E} {x : E} : x ∈ openStar K s ↔
    x ∈ K.space ∧ ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
  constructor
  · intro h
    obtain ⟨t, ⟨ht, hst⟩, hxt, hxt'⟩ := Set.mem_iUnion₂.1 h
    have hx := K.convexHull_subset_space ht hxt
    refine ⟨hx, fun u hu hxu => ?_⟩
    obtain ⟨r, hr, hxr, hmin⟩ := exists_mem_simplexInterior hx
    obtain rfl : r = t := by
      by_contra hne
      exact hxt' (Set.mem_iUnion₂.2 ⟨r, (hmin t ht hxt).ssubset_of_ne hne, hxr.1⟩)
    exact hst.trans (hmin u hu hxu)
  · rintro ⟨hx, h⟩
    obtain ⟨t, ht, hxt, -⟩ := exists_mem_simplexInterior hx
    exact Set.mem_iUnion₂.2 ⟨t, ⟨ht, h t ht hxt.1⟩, hxt⟩

/-- Property. The open star of a simplex of a finite complex is open in the polyhedron. -/
theorem isOpen_openStar [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (hK : K.faces.Finite) (s : Finset E) :
    IsOpen ((↑) ⁻¹' openStar K s : Set K.space) := by
  have hclosed : IsClosed (⋃ t ∈ {t ∈ K.faces | ¬ s ⊆ t}, convexHull ℝ (t : Set E)) :=
    (hK.subset (Set.sep_subset _ _)).isClosed_biUnion fun t _ =>
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  convert hclosed.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ K.space))) using 1
  ext x
  simp only [Set.mem_preimage, mem_openStar_iff, Set.mem_compl_iff, Set.mem_iUnion₂, not_exists]
  exact ⟨fun h t ht hxt => ht.2 (h.2 t ht.1 hxt),
    fun h => ⟨x.2, fun t ht hxt => not_not.1 fun hst => h t ⟨ht, hst⟩ hxt⟩⟩

/-- Property. The closure of the open star of a simplex of a finite complex is its closed star, the
union of the simplices that have it as a face. -/
theorem closure_openStar [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (hK : K.faces.Finite) (s : Finset E) :
    closure (openStar K s) = ⋃ t ∈ starFaces K s, convexHull ℝ (t : Set E) := by
  have hfin : (starFaces K s).Finite := hK.subset (Set.sep_subset _ _)
  rw [openStar, hfin.closure_biUnion]
  refine Set.iUnion₂_congr fun t ht => subset_antisymm
    (closure_minimal Set.sdiff_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed) fun x hx => ?_
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hn : (0 : ℝ) < t.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces ht.1).card_pos
  refine segment_subset_closure_openSegment.trans (closure_mono ?_)
    (left_mem_segment ℝ _ (∑ v ∈ t, (t.card : ℝ)⁻¹ • v))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h := DerivedSubdivisionTests.mem_simplexInterior (w := fun v => a * w v + b * (t.card : ℝ)⁻¹)
    ht.1 (fun v hv => add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hw0 v hv))
      (mul_pos hb (inv_pos.2 hn))) (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, mul_inv_cancel₀ hn.ne', mul_one, mul_one, hab])
  simpa only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum] using h

/-- Link. In the standard realisation of an abstract complex the open star of a simplex consists of
the points whose barycentric coordinates at its vertices are positive. -/
theorem mem_openStar_realization_iff {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) (s : Finset V) (x : V →₀ ℝ) :
    x ∈ openStar P.realization (s.image fun v => Finsupp.single v 1) ↔
      x ∈ P.realization.space ∧ ∀ v ∈ s, 0 < x v := by
  rw [mem_openStar_iff]
  refine and_congr_right fun hx => ⟨fun h v hv => ?_, fun h t ht hxt => ?_⟩
  · obtain ⟨u, hu, h0, h1, hu'⟩ := (SimplicialComplex.mem_space_onFinsupp P x).1 hx
    have hsupp : x.support ⊆ u := fun i hi => by
      by_contra hiu
      exact Finsupp.mem_support_iff.1 hi (hu' i hiu)
    have hsum : ∑ i ∈ x.support, x i = 1 := by
      rw [← h1]
      exact Finset.sum_subset hsupp fun i _ hi => Finsupp.notMem_support_iff.1 hi
    have hne : x.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hstar := h _ ((SimplicialComplex.image_single_mem_faces_onFinsupp P x.support).2
      ((P.isRelLowerSet_faces hu).2 hsupp hne))
      ((SimplicialComplex.mem_convexHull_image_single x.support x).2
        ⟨h0, hsum, fun i hi => Finsupp.notMem_support_iff.1 hi⟩)
    have hv' := (Finset.image_subset_image_iff SimplicialComplex.single_one_injective).1 hstar hv
    exact lt_of_le_of_ne (h0 v) (Finsupp.mem_support_iff.1 hv').symm
  · obtain ⟨u, hu, rfl⟩ := SimplicialComplex.exists_image_single_eq_of_mem_faces_onFinsupp ht
    refine Finset.image_subset_image fun v hv => ?_
    by_contra hvu
    exact (h v hv).ne' (((SimplicialComplex.mem_convexHull_image_single u x).1 hxt).2.2 v hvu)

/-- Property. Fewer simplices contain a larger face, and all contain the empty set. -/
theorem starFaces_anti {s t : Finset E} (h : s ⊆ t) :
    starFaces K t ⊆ starFaces K s ∧ starFaces K ∅ = K.faces :=
  ⟨fun _ hu => ⟨hu.1, h.trans hu.2⟩, Set.ext fun _ => ⟨fun hu => hu.1, fun hu => ⟨hu, by simp⟩⟩⟩

/-- Example. In the segment from `0` to `1` the simplices with the end `0` are this end and the
edge. -/
theorem starFaces_unitSegment :
    starFaces SimplicialComplex.unitSegment {0} = {{0}, {0, 1}} := by
  ext t
  constructor
  · rintro ⟨ht, h0⟩
    have ht' := (SimplicialComplex.mem_faces_unitSegment.1 ht).2
    by_cases h1 : (1 : ℝ) ∈ t
    · exact .inr (ht'.antisymm (Finset.insert_subset_iff.2
        ⟨Finset.singleton_subset_iff.1 h0, Finset.singleton_subset_iff.2 h1⟩))
    · refine .inl (Finset.Subset.antisymm (fun x hx => ?_) h0)
      rcases Finset.mem_insert.1 (ht' hx) with rfl | hx'
      · exact Finset.mem_singleton_self 0
      · exact absurd (Finset.mem_singleton.1 hx' ▸ hx) h1
  · rintro (rfl | rfl)
    · exact ⟨SimplicialComplex.mem_faces_unitSegment.2 ⟨Finset.singleton_nonempty 0, by simp⟩,
        Finset.Subset.refl _⟩
    · exact ⟨SimplicialComplex.mem_faces_unitSegment.2 ⟨Finset.insert_nonempty _ _,
        Finset.Subset.refl _⟩, by simp⟩

/-- Example. In the segment from `0` to `1` the open star of the end `0` is the half-open interval
without the other end, and the open star of the edge is the open interval. -/
theorem openStar_unitSegment :
    openStar SimplicialComplex.unitSegment {0} = Set.Ico 0 1 ∧
      openStar SimplicialComplex.unitSegment {0, 1} = Set.Ioo 0 1 := by
  have hvertex (a b : ℝ) (hb : b ∈ ({0, 1} : Finset ℝ))
      (hab : ∀ c ∈ ({0, 1} : Finset ℝ), c ≠ a → c = b) (hne : a ≠ b) (x : ℝ) :
      (∀ t ∈ SimplicialComplex.unitSegment.faces, x ∈ convexHull ℝ (t : Set ℝ) → a ∈ t) ↔
        x ≠ b := by
    constructor
    · rintro h rfl
      refine hne (Finset.mem_singleton.1 (h {x} (SimplicialComplex.mem_faces_unitSegment.2
        ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.2 hb⟩) ?_))
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self x))
    · intro h t ht hxt
      obtain ⟨hne', ht⟩ := SimplicialComplex.mem_faces_unitSegment.1 ht
      by_contra hat
      have htb : t = {b} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨hne', fun c hc => hab c (ht hc) fun hca => hat (hca ▸ hc)⟩
      rw [htb, Finset.coe_singleton, convexHull_singleton] at hxt
      exact h hxt
  have h0 := hvertex 0 1 (by simp) (by simp) zero_ne_one
  have h1 := hvertex 1 0 (by simp) (by simp) one_ne_zero
  constructor
  · ext x
    simp only [mem_openStar_iff, SimplicialComplex.space_unitSegment, Finset.singleton_subset_iff,
      h0, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩⟩
  · ext x
    have hsplit : (∀ t ∈ SimplicialComplex.unitSegment.faces, x ∈ convexHull ℝ (t : Set ℝ) →
        {0, 1} ⊆ t) ↔ x ≠ 1 ∧ x ≠ 0 := by
      rw [← h0 x, ← h1 x]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨fun t ht hx => (h t ht hx).1, fun t ht hx => (h t ht hx).2⟩,
        fun h t ht hx => ⟨h.1 t ht hx, h.2 t ht hx⟩⟩
    rw [mem_openStar_iff, hsplit, SimplicialComplex.space_unitSegment]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 h.2.2.symm, lt_of_le_of_ne h.1.2 h.2.1⟩,
      fun h => ⟨⟨h.1.le, h.2.le⟩, h.2.ne, h.1.ne'⟩⟩

end Published2.OpenStar.Sanity
