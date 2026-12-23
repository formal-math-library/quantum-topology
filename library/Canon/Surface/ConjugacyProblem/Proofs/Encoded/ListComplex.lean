/-
The geometric complex that a list of simplices writes.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# The complex of a list of simplices

A list of simplices on the labels `0, …, n` writes a complex in `ℝ^(n+1)` whose vertices are
the unit vectors; its space is `Manifold3.tetrahedraSpace`.

## Main definitions

* `NormalSurfaces.Conjugacy.listComplex c`: the complex that `c` writes.
-/

open Set Manifold3 AbstractSimplicialComplex

namespace NormalSurfaces.Conjugacy

variable (c : ℕ × List (List ℕ))

/-- The complex that `c` writes: its simplices are the nonempty sets of vertices with labels in
one member of the list. -/
noncomputable def listComplex : Geometry.SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ) :=
  spanComplex {q | ∃ l ∈ c.2, q = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l}

/-- The complex has finitely many simplices. -/
theorem finite_faces_listComplex : (listComplex c).faces.Finite :=
  finite_faces_spanComplex

/-- Its space is the space of the list. -/
theorem space_listComplex : (listComplex c).space = tetrahedraSpace c :=
  space_spanComplex_members

/-- The simplices are the nonempty sets of unit vectors with labels in one member. -/
theorem mem_faces_listComplex {s : Finset (Fin (c.1 + 1))} :
    s.map Canon.unitVertex ∈ (listComplex c).faces ↔
      s.Nonempty ∧ ∃ l ∈ c.2, ∀ i ∈ s, (i : ℕ) ∈ l := by
  rw [listComplex, map_mem_faces_spanComplex]
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, hs⟩
    exact ⟨l, hl, fun i hi => (Finset.mem_filter.1 (hs hi)).2⟩
  · rintro ⟨l, hl, hs⟩
    exact ⟨_, ⟨l, hl, rfl⟩, fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hs i hi⟩⟩

/-- Every simplex is the set of unit vectors of some labels. -/
theorem exists_map_eq_of_mem_faces {f : Finset (Fin (c.1 + 1) → ℝ)}
    (hf : f ∈ (listComplex c).faces) :
    ∃ s : Finset (Fin (c.1 + 1)), s.map Canon.unitVertex = f := by
  obtain ⟨s, -, rfl⟩ := hf
  exact ⟨s, rfl⟩

end NormalSurfaces.Conjugacy
