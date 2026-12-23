import Canon.Lemmas.SimplicialComplex.StellarEuler
import Canon.Published2.SimplicialComplex.Generated
import Canon.Published2.StellarMove.Basic
import Canon.Topology.PiecewiseLinear.SimplicialManifold

/-!
# Tests for stellar moves
-/

namespace Published2.StellarMoveTests

open Published2.SimplicialComplex Published2.StellarMove

variable {V : Type*} [DecidableEq V] {K L L' : PreAbstractSimplicialComplex V} {m : Move V}

/-- An edge is subdivided at a new vertex `2`: the result is the path of the edges from `0` to `2`
and from `2` to `1`. -/
theorem takes_subdivide_edge :
    (Move.subdivide {0, 1} 2).Takes (generatedBy {({0, 1} : Finset (Fin 3))})
      (generatedBy {{0, 2}, {1, 2}}) := by
  refine ⟨⟨by simp, _, rfl, subset_rfl⟩, ?_, ?_⟩
  · rintro ⟨-, t, rfl, ht⟩
    simp at ht
  · ext t
    simp only [generatedBy, PreAbstractSimplicialComplex.stellarSubdivisionB, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left, exists_eq_or_imp]
    revert t
    decide

/-- The weld at the middle vertex `2` of that path gives the edge back. -/
theorem takes_weld_path :
    (Move.weld {0, 1} 2).Takes (generatedBy {({0, 2} : Finset (Fin 3)), {1, 2}})
      (generatedBy {{0, 1}}) :=
  takes_subdivide_edge

/-- Two triangles with a common edge are subdivided on this edge: each becomes two triangles. -/
theorem takes_subdivide_common_edge :
    (Move.subdivide {0, 1} 4).Takes (generatedBy {({0, 1, 2} : Finset (Fin 5)), {0, 1, 3}})
      (generatedBy {{0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}}) := by
  refine ⟨⟨by simp, {0, 1, 2}, by simp, by decide⟩, ?_, ?_⟩
  · rintro ⟨-, t, rfl | rfl, ht⟩ <;> simp at ht
  · ext t
    simp only [generatedBy, PreAbstractSimplicialComplex.stellarSubdivisionB, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left, exists_eq_or_imp]
    revert t
    decide

/-- The boundary of a triangle cannot be welded at the vertex `2` so that the opposite edge is
restored: this edge is there already. -/
theorem not_takes_weld_triangle (L : PreAbstractSimplicialComplex (Fin 3)) :
    ¬ (Move.weld {0, 1} 2).Takes (generatedBy {{0, 1}, {0, 2}, {1, 2}}) L := by
  rintro ⟨-, -, h⟩
  have h1 : ({0, 1} : Finset (Fin 3)) ∈ (L.stellarSubdivisionB {0, 1} 2).faces :=
    h ▸ ⟨by simp, {0, 1}, by simp, subset_rfl⟩
  rcases h1 with h1 | h1
  · exact h1.2 subset_rfl
  · exact absurd h1.1 (by decide)

/-- A vertex of the complex is not new, so there is no subdivision with it. -/
theorem not_takes_subdivide_of_mem_vertices {s : Finset V} {a : V} (ha : a ∈ K.vertices) :
    ¬ (Move.subdivide s a).Takes K L :=
  fun h => h.2.1 ha

/-- No stellar move leaves a complex as it is: the vertex `a` is in only one of the two
complexes. -/
theorem not_takes_self (m : Move V) (K : PreAbstractSimplicialComplex V) : ¬ m.Takes K K := by
  suffices H : ∀ {s : Finset V} {a : V}, s ∈ K.faces → a ∉ K.vertices →
      K ≠ K.stellarSubdivisionB s a by
    rintro h
    cases m <;> exact H h.1 h.2.1 h.2.2
  intro s a hs ha h
  refine ha (show {a} ∈ K.faces from h ▸ Or.inr ⟨by simp, ?_, by simpa using hs⟩)
  simpa [Finset.subset_empty] using (K.isRelLowerSet_faces hs).1.ne_empty

/-- **Every stellar move can be undone** by another one. -/
theorem exists_inverse (m : Move V) : ∃ m' : Move V, ∀ K L, m'.Takes L K ↔ m.Takes K L := by
  cases m with
  | subdivide s a => exact ⟨.weld s a, fun _ _ => Iff.rfl⟩
  | weld s a => exact ⟨.subdivide s a, fun _ _ => Iff.rfl⟩

private theorem mem_faces_of_eq {s : Finset V} {a : V} (ha : a ∉ L.vertices) (hs : s ∈ L'.faces)
    (ha' : a ∉ L'.vertices) (h : L.stellarSubdivisionB s a = L'.stellarSubdivisionB s a)
    {t : Finset V} (ht : t ∈ L.faces) : t ∈ L'.faces := by
  have hat : a ∉ t := fun h => ha ((L.isRelLowerSet_faces ht).2 (by simpa using h) (by simp))
  by_cases hst : s ⊆ t
  · obtain ⟨x, hx⟩ := (L'.isRelLowerSet_faces hs).1
    have hu : insert a (t.erase x) ∈ (L'.stellarSubdivisionB s a).faces := by
      rw [← h]
      refine Or.inr ⟨by simp, ?_, ?_⟩
      · rw [Finset.erase_insert (fun h => hat (Finset.mem_of_mem_erase h))]
        exact fun h => Finset.notMem_erase x t (h hx)
      · rw [Finset.erase_insert (fun h => hat (Finset.mem_of_mem_erase h))]
        convert ht using 1
        ext y
        by_cases hy : y = x
        · subst hy; simp [hx, hst hx]
        · simp only [Finset.mem_union, Finset.mem_erase, hy, ne_eq, not_false_eq_true, true_and]
          exact ⟨fun h => h.elim id (fun h => hst h), Or.inl⟩
    rcases hu with ⟨hu, -⟩ | ⟨-, -, hu⟩
    · exact absurd ((L'.isRelLowerSet_faces hu).2 (by simp) (by simp)) ha'
    · rw [Finset.erase_insert (fun h => hat (Finset.mem_of_mem_erase h))] at hu
      convert hu using 1
      ext y
      by_cases hy : y = x
      · subst hy; simp [hx, hst hx]
      · simp only [Finset.mem_union, Finset.mem_erase, hy, ne_eq, not_false_eq_true, true_and]
        exact ⟨Or.inl, fun h => h.elim id (fun h => hst h)⟩
  · have : t ∈ (L'.stellarSubdivisionB s a).faces := h ▸ Or.inl ⟨ht, hst⟩
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hat

/-- **A stellar move has only one result**: in particular the weld is determined by the simplex and
the vertex. -/
theorem takes_unique (h : m.Takes K L) (h' : m.Takes K L') : L = L' := by
  cases m with
  | subdivide s a => exact h.2.2.trans h'.2.2.symm
  | weld s a =>
    ext t
    exact ⟨mem_faces_of_eq h.2.1 h'.1 h'.2.1 (h.2.2.symm.trans h'.2.2),
      mem_faces_of_eq h'.2.1 h.1 h.2.1 (h'.2.2.symm.trans h.2.2)⟩

omit [DecidableEq V] in
private theorem notMem_vertices_iff {a : V} : a ∉ K.vertices ↔ ∀ t ∈ K.faces, a ∉ t :=
  ⟨fun h _ ht hat => h ((K.isRelLowerSet_faces ht).2 (by simpa using hat) (by simp)),
    fun h ha => h _ ha (by simp)⟩

private theorem stellarSubdivisionB_eq {s : Finset V} {a : V} (ha : ∀ t ∈ K.faces, a ∉ t) :
    K.stellarSubdivisionB s a = K.stellarSubdivision s a := by
  ext t
  refine or_congr Iff.rfl ⟨fun ⟨h, hs, ht⟩ => ⟨t.erase a, ⟨?_, hs⟩, Finset.insert_erase h⟩, ?_⟩
  · rwa [Finset.union_comm]
  · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
    have hau : a ∉ u := fun h => ha _ hu (Finset.mem_union_right _ h)
    refine ⟨Finset.mem_insert_self a u, ?_, ?_⟩ <;> rw [Finset.erase_insert hau]
    · exact hs
    · rwa [Finset.union_comm]

/-- The library's earlier relation between complexes that differ by a stellar move holds exactly
when some move takes one to the other. -/
theorem exists_takes_iff : (∃ m : Move V, m.Takes K L) ↔ K.IsStellarMove L := by
  constructor
  · rintro ⟨s | s, hs, ha, rfl⟩ <;> rw [notMem_vertices_iff] at ha
    · exact .inl ⟨s, hs, _, ha, stellarSubdivisionB_eq ha⟩
    · exact .inr ⟨s, hs, _, ha, stellarSubdivisionB_eq ha⟩
  · rintro (⟨s, hs, a, ha, rfl⟩ | ⟨s, hs, a, ha, rfl⟩)
    · exact ⟨.subdivide s a, hs, notMem_vertices_iff.2 ha, (stellarSubdivisionB_eq ha).symm⟩
    · exact ⟨.weld s a, hs, notMem_vertices_iff.2 ha, (stellarSubdivisionB_eq ha).symm⟩

/-- **The Euler characteristic** of a finite complex is unchanged by a stellar move. -/
theorem euler_eq (hK : K.faces.Finite) (hL : L.faces.Finite) (h : m.Takes K L) :
    ∑ᶠ t ∈ L.faces, (-1 : ℤ) ^ (t.card + 1) = ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1) := by
  cases m with
  | subdivide s a =>
    obtain ⟨hs, ha, rfl⟩ := h
    exact PreAbstractSimplicialComplex.finsum_faces_stellarSubdivision hK hs ha
  | weld s a =>
    obtain ⟨hs, ha, rfl⟩ := h
    exact (PreAbstractSimplicialComplex.finsum_faces_stellarSubdivision hL hs ha).symm

end Published2.StellarMoveTests
