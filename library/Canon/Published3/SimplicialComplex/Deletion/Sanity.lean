import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published3.SimplicialComplex.Deletion
import Canon.SimplicialComplex.StarLink
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Tests for the deletion of a vertex

The deletion is the largest subcomplex without the vertex. Together with the closed star of the
vertex it makes up the complex, and the two meet in the link. Deleting a corner of the boundary of a
triangle leaves the opposite edge.
-/

namespace Published3.SimplicialComplex.DeletionSanity

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {v : V}

omit [DecidableEq V] in
/-- The deletion is the largest subcomplex that does not have the vertex. -/
theorem le_deletion_iff {L : PreAbstractSimplicialComplex V} :
    L ≤ deletion K v ↔ L ≤ K ∧ {v} ∉ L.faces := by
  refine ⟨fun h => ⟨fun s hs => (h hs).1, fun hv => (h hv).2 (by simp)⟩, fun ⟨h, hv⟩ s hs =>
    ⟨h hs, fun hvs => hv ?_⟩⟩
  exact (L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hvs)
    (Finset.singleton_nonempty v)

omit [DecidableEq V] in
/-- Deleting something that is no vertex changes nothing. -/
theorem deletion_eq_self (hv : {v} ∉ K.faces) : deletion K v = K :=
  le_antisymm (fun _ hs => hs.1) (le_deletion_iff.2 ⟨le_rfl, hv⟩)

/-- A complex is the union of the deletion of a vertex and its closed star. -/
theorem deletion_sup_simplexStar (hv : {v} ∈ K.faces) :
    deletion K v ⊔ K.simplexStar ⟨{v}, hv⟩ = K := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, fun hs => ?_⟩)
  · rintro (hs | ⟨hne, u, hu, -, hsu⟩)
    exacts [hs.1, (K.isRelLowerSet_faces hu).2 hsu hne]
  · by_cases h : v ∈ s
    · exact .inr ⟨(K.isRelLowerSet_faces hs).1, s, hs, Finset.singleton_subset_iff.2 h, subset_rfl⟩
    · exact .inl ⟨hs, h⟩

/-- The deletion of a vertex meets its closed star in its link. -/
theorem deletion_inf_simplexStar (hv : {v} ∈ K.faces) :
    deletion K v ⊓ K.simplexStar ⟨{v}, hv⟩ = K.simplexLink ⟨{v}, hv⟩ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨hs, hs'⟩
    exact ⟨hs', Finset.disjoint_singleton_right.2 hs.2⟩
  · rintro ⟨⟨hne, u, hu, hvu, hsu⟩, hd⟩
    exact ⟨⟨(K.isRelLowerSet_faces hu).2 hsu hne, Finset.disjoint_singleton_right.1 hd⟩,
      hne, u, hu, hvu, hsu⟩

/-- The polyhedron of the deletion consists of the points of the polyhedron of the complex whose
coordinate at the vertex vanishes. -/
theorem space_deletion :
    (deletion K v).realization.space = {x ∈ K.realization.space | x v = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support]
  constructor
  · rintro ⟨h0, h1, hs⟩
    exact ⟨⟨h0, h1, hs.1⟩, Finsupp.notMem_support_iff.1 hs.2⟩
  · rintro ⟨⟨h0, h1, hs⟩, hv⟩
    exact ⟨h0, h1, hs, Finsupp.notMem_support_iff.2 hv⟩

/-- The boundary of a triangle. -/
def triangleBoundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2 (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩

/-- Deleting a corner of the boundary of a triangle leaves the opposite edge with its two ends. -/
theorem mem_deletion_triangleBoundary_iff (s : Finset (Fin 3)) :
    s ∈ (deletion triangleBoundary 0).faces ↔ s = {1} ∨ s = {2} ∨ s = {1, 2} := by
  change (s.Nonempty ∧ s ≠ Finset.univ) ∧ 0 ∉ s ↔ _
  revert s
  decide

end Published3.SimplicialComplex.DeletionSanity
