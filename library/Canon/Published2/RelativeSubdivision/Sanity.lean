/-
Tests for relative subdivisions.
-/
import Canon.Published2.RelativeSubdivision
import Canon.Published2.Subcomplex.Sanity
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity

/-!
# Tests for relative subdivisions

Breaking an interval at its midpoint is a subdivision relative to its two end points, but not
relative to the whole interval.  In general a relative subdivision induces on the subcomplex the
subcomplex itself.
-/

namespace Published2.RelativeSubdivisionSanity

open Geometry SimplicialComplex RelativeSubdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K' K L : SimplicialComplex ℝ E}

/-- Property. A subdivision relative to the empty complex is any subdivision. -/
theorem isSubdivisionRel_bot_iff : IsSubdivisionRel K' K ⊥ ↔ K'.IsSubdivisionOf K := by
  simp [IsSubdivisionRel]

/-- Property. Relative to the whole complex only the complex itself is a subdivision. -/
theorem isSubdivisionRel_self_iff : IsSubdivisionRel K' K K ↔ K' = K := by
  refine ⟨fun ⟨h, _, hK⟩ => (le_antisymm hK fun s hs => ?_).symm, ?_⟩
  · obtain ⟨t, ht, hst⟩ := h.2.1 s hs
    refine K.down_closed ht (fun v hv => ?_) (nonempty_of_mem_faces hs)
    exact (vertex_mem_convexHull_iff (K'.down_closed hs (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)) (hK ht)).1 (hst (subset_convexHull ℝ _ hv))
  · rintro rfl
    exact ⟨LocallyFiniteSanity.isSubdivisionOf_refl K', le_rfl, le_rfl⟩

/-- Property. The subdivision induces on the subcomplex the subcomplex itself: the simplices of `K'`
in the space of `L` are those of `L`. -/
theorem simplicesIn_of_isSubdivisionRel (h : IsSubdivisionRel K' K L) :
    Subcomplex.simplicesIn K' L.space = L :=
  isSubdivisionRel_self_iff.1 ⟨SubcomplexTests.isSubdivisionOf_simplicesIn h.1 h.2.1, le_rfl,
    fun _ hs => ⟨h.2.2 hs, convexHull_subset_space hs⟩⟩

/-- Example. Breaking the interval `[0, 1]` at its midpoint is a subdivision relative to the two end
points. -/
theorem isSubdivisionRel_endpoints :
    IsSubdivisionRel (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
      (realSegment 0 1 zero_lt_one) (realPoints {0, 1}) := by
  refine ⟨LocallyFiniteSanity.isSubdivisionOf_midpoint, ?_, ?_⟩ <;> rintro _ ⟨x, rfl | rfl, rfl⟩ <;>
    exact ⟨Finset.singleton_nonempty _, by simp⟩

/-- Non-example. It is no subdivision relative to the whole interval. -/
theorem not_isSubdivisionRel_segment :
    ¬IsSubdivisionRel (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
      (realSegment 0 1 zero_lt_one) (realSegment 0 1 zero_lt_one) := fun h => by
  have h1 := h.2.2 (pair_mem_faces_realSegment zero_lt_one)
  rcases h1.2 with h2 | h2
  · have := h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    norm_num at this
  · have := h2 (Finset.mem_insert_self 0 {1})
    norm_num at this

/-- Non-example. Nor is it one relative to the broken interval, which is no subcomplex of the
interval. -/
theorem not_isSubdivisionRel_broken :
    ¬IsSubdivisionRel (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
      (realSegment 0 1 zero_lt_one)
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one) := fun h => by
  have h1 := h.2.1 (show {1 / 2} ∈ (realBrokenSegment 0 (1 / 2) 1 _ _).faces from
    ⟨Finset.singleton_nonempty _, by simp⟩)
  have := h1.2 (Finset.mem_singleton_self _)
  norm_num at this

end Published2.RelativeSubdivisionSanity
