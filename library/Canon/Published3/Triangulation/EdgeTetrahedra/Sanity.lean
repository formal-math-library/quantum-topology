/-
Tests for the three tetrahedra around an edge.
-/
import Canon.Published3.Triangulation.EdgeTetrahedra
import Canon.ThreeDIndex.Moves

/-!
# Tests for the tetrahedra of a 2–3 move

* For five different vertices they are three different sets of four vertices.
* Any two have one triangle in common, with the new edge on it, and all three have just the edge.
* The triangles that lie on only one of them are those that lie on only one of the two old
  tetrahedra: the six outer sides of the bipyramid.
* In the bipyramid with poles `0`, `4` they are the tetrahedra `T₁`, `T₂`, `T₃` of the 2–3 move of
  the library.
-/

namespace Published3.EdgeTetrahedraSanity

open Finset

/-- The tetrahedra of the bipyramid with poles `0`, `4`: each misses one vertex of the equator. -/
theorem edgeTetrahedron_bipyramid : ∀ i : Fin 3,
    edgeTetrahedron 0 4 ![1, 2, 3] i = {TuraevViro.GluedTetrahedra.missedNew i}ᶜ := by
  decide

variable {V : Type*} [DecidableEq V] {a b : V} {c : Fin 3 → V}

/-- The three sets. -/
theorem edgeTetrahedron_values : edgeTetrahedron a b c 0 = {a, b, c 1, c 2} ∧
    edgeTetrahedron a b c 1 = {a, b, c 0, c 2} ∧ edgeTetrahedron a b c 2 = {a, b, c 0, c 1} := by
  have h : (univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp [edgeTetrahedron, h, Finset.erase_insert_eq_erase,
    Finset.erase_insert_of_ne] <;> tauto

/-- The bipyramid on five different vertices is an image of the standard one. -/
private theorem map_edgeTetrahedron (h : Function.Injective ![a, c 0, c 1, c 2, b]) (i : Fin 3) :
    edgeTetrahedron a b c i =
      (edgeTetrahedron 0 4 ![1, 2, 3] i).map ⟨![a, c 0, c 1, c 2, b], h⟩ := by
  fin_cases i <;> simp [edgeTetrahedron_values, Finset.map_insert]

/-- Each has four vertices. -/
theorem card_edgeTetrahedron (h : Function.Injective ![a, c 0, c 1, c 2, b]) (i : Fin 3) :
    (edgeTetrahedron a b c i).card = 4 := by
  rw [map_edgeTetrahedron h, card_map]
  exact (by decide : ∀ i : Fin 3, (edgeTetrahedron (0 : Fin 5) 4 ![1, 2, 3] i).card = 4) i

/-- Two of them meet in a triangle that has the new edge and one vertex of the old triangle. -/
theorem edgeTetrahedron_inter (h : Function.Injective ![a, c 0, c 1, c 2, b]) :
    edgeTetrahedron a b c 0 ∩ edgeTetrahedron a b c 1 = {a, b, c 2} ∧
      edgeTetrahedron a b c 0 ∩ edgeTetrahedron a b c 2 = {a, b, c 1} ∧
      edgeTetrahedron a b c 1 ∩ edgeTetrahedron a b c 2 = {a, b, c 0} := by
  simp only [map_edgeTetrahedron h, ← map_inter]
  refine ⟨?_, ?_, ?_⟩
  · rw [show edgeTetrahedron (0 : Fin 5) 4 ![1, 2, 3] 0 ∩ edgeTetrahedron 0 4 ![1, 2, 3] 1 =
      {0, 4, 3} by decide]
    simp [map_insert]
  · rw [show edgeTetrahedron (0 : Fin 5) 4 ![1, 2, 3] 0 ∩ edgeTetrahedron 0 4 ![1, 2, 3] 2 =
      {0, 4, 2} by decide]
    simp [map_insert]
  · rw [show edgeTetrahedron (0 : Fin 5) 4 ![1, 2, 3] 1 ∩ edgeTetrahedron 0 4 ![1, 2, 3] 2 =
      {0, 4, 1} by decide]
    simp [map_insert]

/-- The two old tetrahedra in the standard bipyramid. -/
private theorem map_insert_triangle (h : Function.Injective ![a, c 0, c 1, c 2, b]) (j : Fin 2) :
    insert (![a, b] j) (univ.image c) =
      (insert (![0, 4] j) {1, 2, 3} : Finset (Fin 5)).map ⟨![a, c 0, c 1, c 2, b], h⟩ := by
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := rfl
  fin_cases j <;> simp [hu, map_insert]

/-- **The outer sides.** A set of three vertices lies in just one of the three new tetrahedra when
it lies in just one of the two old ones. -/
theorem existsUnique_subset_edgeTetrahedron (h : Function.Injective ![a, c 0, c 1, c 2, b])
    {t : Finset V} (ht : t.card = 3) : (∃! i, t ⊆ edgeTetrahedron a b c i) ↔
      ∃! j : Fin 2, t ⊆ insert (![a, b] j) (univ.image c) := by
  simp only [map_edgeTetrahedron h, map_insert_triangle h]
  have key : ∀ s : Finset (Fin 5), s.card = 3 →
      ((∃! i, s ⊆ edgeTetrahedron 0 4 ![1, 2, 3] i) ↔
        ∃! j : Fin 2, s ⊆ insert (![0, 4] j) {1, 2, 3}) := by
    unfold ExistsUnique
    decide
  by_cases hs : ∃ s : Finset (Fin 5), s.map ⟨![a, c 0, c 1, c 2, b], h⟩ = t
  · obtain ⟨s, rfl⟩ := hs
    simpa only [map_subset_map] using key s (by rwa [card_map] at ht)
  · have hno : ∀ S : Finset (Fin 5), ¬ t ⊆ S.map ⟨![a, c 0, c 1, c 2, b], h⟩ := fun S hS => by
      obtain ⟨s, -, e⟩ := subset_map_iff.1 hS
      exact hs ⟨s, e.symm⟩
    exact ⟨fun ⟨i, hi, _⟩ => (hno _ hi).elim, fun ⟨i, hi, _⟩ => (hno _ hi).elim⟩

end Published3.EdgeTetrahedraSanity
