import Canon.Published2.InducedSubcomplex
import Canon.Published2.OpenStar
import Canon.Published2.SimplicialDeletion
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Tests for the deletion of a vertex

The deletion is the full subcomplex on the other vertices.  Together with the star of the vertex it
gives the complex back, and the two meet in the link.  Its polyhedron is the complement of the open
star.  A tetrahedron without a vertex is the opposite triangle.
-/

namespace Published2.SimplicialDeletionTests

open Geometry SimplicialDeletion

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {v : E}

/-- The deletion is the full subcomplex spanned by the other vertices. -/
theorem deletion_eq_inducedSubcomplex :
    (deletion K v).toPreAbstractSimplicialComplex =
      inducedSubcomplex K.toPreAbstractSimplicialComplex {v}ᶜ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  rw [Set.subset_compl_singleton_iff, Finset.mem_coe]

/-- The vertices of the deletion are the other vertices. -/
theorem vertices_deletion : (deletion K v).vertices = K.vertices \ {v} := by
  ext w
  exact and_congr_right fun _ => by rw [Finset.mem_singleton, Set.mem_singleton_iff, eq_comm]

/-- The star of the vertex and the deletion together are the complex, and they meet in the link. -/
theorem star_deletion [DecidableEq E] :
    (K.star {v}).faces ∪ (deletion K v).faces = K.faces ∧
      (K.star {v}).faces ∩ (deletion K v).faces = (K.link {v}).faces := by
  constructor
  · ext s
    refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => ?_⟩
    by_cases hs : v ∈ s
    · exact Or.inl ⟨h, by rwa [← Finset.insert_eq, Finset.insert_eq_of_mem hs]⟩
    · exact Or.inr ⟨h, hs⟩
  · ext s
    exact ⟨fun h => ⟨h.1.1, Finset.disjoint_singleton_left.2 h.2.2, h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.2⟩, h.1, Finset.disjoint_singleton_left.1 h.2.1⟩⟩

/-- The polyhedron of the deletion is the complement of the open star of the vertex. -/
theorem space_deletion : (deletion K v).space = K.space \ OpenStar.openStar K {v} := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨s, ⟨hs, hvs⟩, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    refine ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩, fun h => ?_⟩
    obtain ⟨t, ⟨ht, hvt⟩, hxt, hxt'⟩ := Set.mem_iUnion₂.1 h
    refine hxt' (Set.mem_iUnion₂.2 ⟨s ∩ t, ?_, ?_⟩)
    · exact ⟨Finset.inter_subset_right, fun h =>
        hvs (Finset.mem_of_mem_inter_left (h (Finset.singleton_subset_iff.1 hvt)))⟩
    · rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hs ht ⟨hx, hxt⟩
  · rintro ⟨h, h'⟩
    obtain ⟨s, ⟨hs, hx⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Finset E))
      {s | s ∈ K.faces ∧ x ∈ convexHull ℝ (s : Set E)} (SimplicialComplex.mem_space_iff.1 h)
    refine SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, fun hv => h' (Set.mem_iUnion₂.2
      ⟨s, ⟨hs, Finset.singleton_subset_iff.2 hv⟩, hx, fun hx' => ?_⟩)⟩, hx⟩
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx'
    have hn : t.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxt⟩)
    exact hmin t ⟨K.down_closed hs ht.1 hn, hxt⟩ ht

/-- Example.  The boundary of a simplex without one vertex is the opposite facet. -/
theorem space_deletion_stdSimplexBoundary (n : ℕ) (k : Fin (n + 2)) :
    (deletion (SimplicialComplex.stdSimplexBoundary (n + 1)) (Finsupp.single k 1)).space =
      convexHull ℝ ((fun i => Finsupp.single i 1) '' {k}ᶜ) := by
  classical
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨⟨u, hu, rfl⟩, hk⟩, hx⟩
    refine convexHull_mono (fun y hy => ?_) hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨i, fun h => hk (Finset.mem_image.2 ⟨i, hi, by rw [Set.mem_singleton_iff.1 h]⟩), rfl⟩
  · intro hx
    refine ⟨_, ⟨⟨{k}ᶜ, ⟨?_, fun h => ?_⟩, rfl⟩, fun h => ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := exists_ne k
      exact ⟨i, Finset.mem_compl.2 (Finset.notMem_singleton.2 hi)⟩
    · exact Finset.notMem_compl.2 (Finset.mem_singleton_self k) (h ▸ Finset.mem_univ k)
    · obtain ⟨i, hi, h⟩ := Finset.mem_image.1 h
      exact Finset.mem_compl.1 hi
        (Finset.mem_singleton.2 (Finsupp.single_left_injective one_ne_zero h))
    · rwa [Finset.coe_image, Finset.coe_compl, Finset.coe_singleton]

end Published2.SimplicialDeletionTests
