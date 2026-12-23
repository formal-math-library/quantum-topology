import Canon.Topology.Knot.FiniteType.JacobiDegree
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Sanity

/-!
# Tests for the degree of a Jacobi diagram

The number of vertices of a uni-trivalent graph is even, so the degree is exactly half of it,
and it agrees with `UniTrivalentGraph.degree`, which counts the vertices through the half-edges.
The moves of the AS and IHX relations keep the vertices, hence the degree.

Values: the chord, the edge with a free end and the theta graph have two vertices and degree
`1`; the tripod has four vertices and degree `2`, although it has three edges; the graph without
half-edges has degree `0`.  The edge with a free end is not strict, and the theta graph is a
trivalent graph with no vertex on the line.
-/

namespace UniTrivalentGraph.JacobiDegreeSanity

open UniTrivalentGraph.Sanity

section General

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The vertices are the orbits of the half-edges under the cyclic order. -/
theorem vertexFinset_eq_vertices : D.vertexFinset = vertices D :=
  rfl

/-- A half-edge lies at exactly the vertex which is its own orbit. -/
theorem mem_vertexFinset_iff (v : Finset D.HalfEdge) :
    v ∈ D.vertexFinset ↔ ∃ h, v = vertexOf D h := by
  simp only [vertexFinset, Finset.mem_image, Finset.mem_univ, true_and, vertexOf, eq_comm]

/-- Every vertex has valence one or three. -/
theorem card_eq_one_or_three_of_mem {v : Finset D.HalfEdge} (hv : v ∈ D.vertexFinset) :
    v.card = 1 ∨ v.card = 3 := by
  obtain ⟨h, rfl⟩ := (mem_vertexFinset_iff D v).1 hv
  exact card_vertexOf D h

/-- The number of vertices is even, so that halving it loses nothing. -/
theorem two_mul_diagramDegree : 2 * D.diagramDegree = D.vertexFinset.card :=
  Nat.two_mul_div_two_of_even (even_card_vertices D)

/-- The degree is the degree `UniTrivalentGraph.degree`, which counts the half-edges fixed by
the cyclic order and a third of the others. -/
theorem diagramDegree_eq_degree : D.diagramDegree = D.degree := by
  rw [diagramDegree, vertexFinset_eq_vertices, card_vertices, degree]

/-- Moving the legs between slots keeps the vertices and the degree. -/
theorem diagramDegree_conjPair (τ : Equiv.Perm D.HalfEdge) :
    (D.conjPair τ).diagramDegree = D.diagramDegree :=
  rfl

/-- The move of the AS relation keeps the degree. -/
theorem diagramDegree_asMove (h : D.HalfEdge) : (D.asMove h).diagramDegree = D.diagramDegree :=
  rfl

/-- The move of the IHX relation keeps the degree. -/
theorem diagramDegree_ihxMove (u : D.HalfEdge) : (D.ihxMove u).diagramDegree = D.diagramDegree :=
  rfl

end General

section Values

/-- The chord on the real line: one edge, with its two univalent vertices at the points `0` and
`1`. -/
abbrev chordGraph : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => some (if h then 1 else 0)
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a
    cases h <;> cases h' <;> simp <;> rintro rfl <;> simp

/-- The tripod on the real line: one trivalent vertex joined by three edges to univalent
vertices at the points `0`, `1` and `2`. -/
abbrev tripodGraph : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.2 then some ((p.1 : ℕ) : ℝ) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl h
    exact (Fin.ext (by exact_mod_cast h)).symm

/-- The chord has two vertices, both univalent, and degree `1`. -/
theorem diagramDegree_chordGraph : chordGraph.diagramDegree = 1 := by
  decide

/-- The tripod has four vertices, three univalent and one trivalent. -/
theorem card_vertexFinset_tripodGraph : tripodGraph.vertexFinset.card = 4 := by
  decide

/-- The tripod has degree `2`. -/
theorem diagramDegree_tripodGraph : tripodGraph.diagramDegree = 2 := by
  decide

/-- The degree is not half the number of half-edges: the tripod has three edges. -/
theorem diagramDegree_tripodGraph_ne_card_edges :
    tripodGraph.diagramDegree ≠ Fintype.card tripodGraph.HalfEdge / 2 := by
  decide

/-- The edge with a free end, which is not strict, has degree `1`. -/
theorem diagramDegree_freeChord : freeChord.diagramDegree = 1 := by
  decide

/-- The theta graph, a trivalent graph with no vertex on the line, has degree `1`. -/
theorem diagramDegree_theta : theta.diagramDegree = 1 := by
  decide

/-- The graph without half-edges has degree `0`. -/
theorem diagramDegree_empty (α : Type*) : (empty α).diagramDegree = 0 := by
  rw [diagramDegree_eq_degree, degree_empty]

end Values

end UniTrivalentGraph.JacobiDegreeSanity
