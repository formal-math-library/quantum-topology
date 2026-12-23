import Canon.Published.SimplicialComplex.DerivedNeighbourhood

/-!
# Tests for derived neighbourhoods

* The derived neighbourhood consists of the closed simplices of the barycentric subdivision that
  meet the subdivided full subcomplex on `S`; for one vertex it is the closed star.
* A simplex of the subdivision has no corner in the derived neighbourhood exactly when it lies in
  the full subcomplex on the other vertices.
* The derived neighbourhood of no vertex is empty and that of all vertices is the subdivision.
* In an edge the derived neighbourhood of one end is the half of the edge at that end. In the
  boundary of a triangle that of two vertices consists of the edge between them and the adjacent
  halves of the two other edges.
-/

namespace Published.SimplicialComplex.DerivedNeighbourhoodSanity

open DefectTQFT

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (S : Set V)

/-- The derived neighbourhood is the union of the closed simplices of the barycentric subdivision
that meet the full subcomplex on `S`: its simplices are the faces of the simplices `d` of the
subdivision with a corner at the barycentre of a simplex with all vertices in `S`. -/
theorem mem_faces_iff (c : Finset (Finset V)) :
    c ∈ (derivedNeighbourhood K S).faces ↔ c.Nonempty ∧
      ∃ d ∈ (barycentricSubdivision K).faces, c ⊆ d ∧ ∃ s ∈ d, (s : Set V) ⊆ S := by
  classical
  constructor
  · rintro ⟨⟨hne, hK, hc⟩, hS⟩
    refine ⟨hne, ?_⟩
    obtain ⟨m, hm⟩ := c.exists_minimal hne
    have hle : ∀ t ∈ c, m ⊆ t := fun t ht => by
      rcases hc.total hm.1 ht with h | h
      · exact h
      · exact hm.2 ht h
    obtain ⟨v, hv, hvS⟩ := hS m hm.1
    refine ⟨insert {v} c, ⟨c.insert_nonempty _, ?_, ?_⟩, c.subset_insert _, {v},
      c.mem_insert_self _, by simpa using hvS⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact (K.isRelLowerSet_faces (hK m hm.1)).2 (Finset.singleton_subset_iff.2 hv)
          (Finset.singleton_nonempty v)
      · exact hK s hs
    · rw [Finset.coe_insert]
      exact hc.insert fun t ht _ => Or.inl (Finset.singleton_subset_iff.2 (hle t ht hv))
  · rintro ⟨hne, d, hd, hcd, s, hs, hsS⟩
    refine ⟨((barycentricSubdivision K).isRelLowerSet_faces hd).2 hcd hne, fun t ht => ?_⟩
    rcases hd.2.2.total hs (hcd ht) with h | h
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (hd.2.1 s hs)).1
      exact ⟨v, h hv, hsS hv⟩
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (hd.2.1 t (hcd ht))).1
      exact ⟨v, hv, hsS (h hv)⟩

/-- The derived neighbourhood of one vertex `v` is its closed star in the barycentric
subdivision. -/
theorem mem_faces_singleton_iff [DecidableEq V] (v : V) (c : Finset (Finset V)) :
    c ∈ (derivedNeighbourhood K {v}).faces ↔
      c.Nonempty ∧ insert {v} c ∈ (barycentricSubdivision K).faces := by
  rw [mem_faces_iff]
  refine and_congr_right fun hne => ⟨?_, fun h => ⟨_, h, c.subset_insert _, {v},
    c.mem_insert_self _, by simp⟩⟩
  rintro ⟨d, hd, hcd, s, hs, hsv⟩
  have h : s = {v} := by
    obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces (hd.2.1 s hs)).1
    have hwv : w = v := hsv hw
    exact Finset.Subset.antisymm (fun x hx => Finset.mem_singleton.2 (hsv hx))
      (Finset.singleton_subset_iff.2 (hwv ▸ hw))
  exact ((barycentricSubdivision K).isRelLowerSet_faces hd).2
    (Finset.insert_subset (h ▸ hs) hcd) (c.insert_nonempty _)

/-- A simplex of the barycentric subdivision has no corner in the derived neighbourhood of `S`
exactly when all its corners are barycentres of simplices without a vertex in `S`. -/
theorem forall_notMem_iff {c : Finset (Finset V)} (hc : c ∈ (barycentricSubdivision K).faces) :
    (∀ s ∈ c, {s} ∉ (derivedNeighbourhood K S).faces) ↔ ∀ s ∈ c, (s : Set V) ⊆ Sᶜ := by
  refine forall₂_congr fun s hs => ?_
  have h : {s} ∈ (barycentricSubdivision K).faces :=
    ((barycentricSubdivision K).isRelLowerSet_faces hc).2 (Finset.singleton_subset_iff.2 hs)
      (Finset.singleton_nonempty s)
  constructor
  · exact fun hn v hv hvS => hn ⟨h, by simpa using ⟨v, hv, hvS⟩⟩
  · rintro hS ⟨-, hn⟩
    obtain ⟨v, hv, hvS⟩ := hn s (Finset.mem_singleton_self s)
    exact hS hv hvS

/-- The derived neighbourhood of the empty set is empty. -/
theorem derivedNeighbourhood_empty : derivedNeighbourhood K ∅ = ⊥ := by
  refine PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem ?_)
  rintro c ⟨⟨⟨s, hs⟩, -⟩, h⟩
  obtain ⟨v, -, hv⟩ := h s hs
  exact hv

/-- The derived neighbourhood of the set of all vertices is the barycentric subdivision. -/
theorem derivedNeighbourhood_univ :
    derivedNeighbourhood K Set.univ = barycentricSubdivision K := by
  refine PreAbstractSimplicialComplex.ext (Set.Subset.antisymm (fun c hc => hc.1) fun c hc =>
    ⟨hc, fun s hs => ?_⟩)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (hc.2.1 s hs)).1
  exact ⟨v, hv, Set.mem_univ v⟩

/-- In an edge with the ends `0` and `1` the derived neighbourhood of `0` is the half of the edge
at `0`: its simplices are spanned by the point `0` and the midpoint. -/
theorem derivedNeighbourhood_edge :
    (derivedNeighbourhood (⊤ : PreAbstractSimplicialComplex (Fin 2)) {0}).faces =
      {c | c.Nonempty ∧ c ⊆ {{0}, {0, 1}}} := by
  have h₁ : ∀ s : Finset (Fin 2), (∃ v ∈ s, v = 0) → s ∈ ({{0}, {0, 1}} : Finset _) := by decide
  have h₂ : ∀ s ∈ ({{0}, {0, 1}} : Finset (Finset (Fin 2))), ∃ v ∈ s, v = 0 := by decide
  have h₃ : ∀ s ∈ ({{0}, {0, 1}} : Finset (Finset (Fin 2))), ∀ t ∈ ({{0}, {0, 1}} : Finset _),
    s ⊆ t ∨ t ⊆ s := by decide
  refine Set.ext fun c => ⟨fun h => ⟨h.1.1, fun s hs => h₁ s (h.2 s hs)⟩, fun h =>
    ⟨⟨h.1, fun s hs => ?_, fun s hs t ht _ => h₃ s (h.2 hs) t (h.2 ht)⟩, fun s hs =>
      h₂ s (h.2 hs)⟩⟩
  obtain ⟨v, hv, -⟩ := h₂ s (h.2 hs)
  exact ⟨v, hv⟩

/-- The boundary of a triangle with the vertices `0`, `1` and `2`. -/
def triangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun h => hs.2 (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩

/-- In the boundary of a triangle the derived neighbourhood of the vertices `0` and `1` has five
vertices: `0` and `1` and the midpoints of the three edges. The vertex `2` is missing. -/
theorem triangle_vertices (s : Finset (Fin 3)) :
    {s} ∈ (derivedNeighbourhood triangle {0, 1}).faces ↔
      s ∈ ({{0}, {1}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
  have h : {s} ∈ (derivedNeighbourhood triangle {0, 1}).faces ↔
      (s.Nonempty ∧ s ≠ Finset.univ) ∧ ∃ v ∈ s, v = 0 ∨ v = 1 := by
    refine ⟨fun h => ⟨h.1.2.1 s (Finset.mem_singleton_self s), h.2 s (Finset.mem_singleton_self s)⟩,
      fun h => ⟨⟨Finset.singleton_nonempty s, ?_, ?_⟩, ?_⟩⟩
    · exact fun t ht => Finset.mem_singleton.1 ht ▸ h.1
    · simp
    · exact fun t ht => Finset.mem_singleton.1 ht ▸ h.2
  rw [h]
  clear h
  revert s
  decide

end Published.SimplicialComplex.DerivedNeighbourhoodSanity
