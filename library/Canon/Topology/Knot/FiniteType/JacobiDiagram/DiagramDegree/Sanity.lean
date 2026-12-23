/-
Tests for the degree of a Jacobi diagram.
-/
import Canon.Topology.Knot.FiniteType.JacobiDiagram.DiagramDegree
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Sanity

/-!
# Tests for `UniTrivalentGraph.jacobiDiagramDegree`

The first part checks the set of vertices on which the degree rests: every half-edge lies at
exactly one vertex, every vertex has valence one or three, the valences add up to the number of
half-edges, and the vertices are counted by the univalent and the trivalent ones.

The second part gives the properties of the degree: the number of vertices is even, so the degree
is exactly half of it; the degree agrees with `UniTrivalentGraph.degree` of the library; a chord
diagram has as many chords as its degree; a trivalent graph has three times as many edges as its
degree; and the degree does not depend on the names of the half-edges.

The third part computes the degree of the small graphs of the tests of `UniTrivalentGraph`: the
chord, the tripod, the lollipop, the theta graph and others.
-/

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-! ### The vertices -/

/-- A set of half-edges is a vertex exactly when it is the set of the half-edges at the vertex of
some half-edge. -/
theorem mem_vertices {v : Finset D.HalfEdge} :
    v ∈ D.vertices ↔ ∃ h, {h, D.rot h, D.rot (D.rot h)} = v := by
  simp [vertices]

/-- A half-edge at the vertex of `h` has the same vertex as `h`. -/
theorem vertex_eq_of_mem {h x : D.HalfEdge}
    (hx : x ∈ ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)) :
    ({x, D.rot x, D.rot (D.rot x)} : Finset D.HalfEdge) = {h, D.rot h, D.rot (D.rot h)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hx with rfl | rfl | rfl
  · rfl
  · simp only [D.rot_rot_rot]; tauto
  · simp only [D.rot_rot_rot]; tauto

/-- Every half-edge lies at exactly one vertex: the vertices partition the half-edges. -/
theorem existsUnique_mem_vertices (h : D.HalfEdge) : ∃! v, v ∈ D.vertices ∧ h ∈ v := by
  refine ⟨{h, D.rot h, D.rot (D.rot h)}, ⟨(mem_vertices D).2 ⟨h, rfl⟩, by simp⟩, ?_⟩
  rintro v ⟨hv, hh⟩
  obtain ⟨x, rfl⟩ := (mem_vertices D).1 hv
  exact (vertex_eq_of_mem D hh).symm

/-- Every vertex is univalent or trivalent: one or three half-edges lie at it. -/
theorem card_eq_one_or_three_of_mem_vertices {v : Finset D.HalfEdge} (hv : v ∈ D.vertices) :
    v.card = 1 ∨ v.card = 3 := by
  obtain ⟨h, rfl⟩ := (mem_vertices D).1 hv
  exact Sanity.card_vertexOf D h

/-- The valences of the vertices add up to the number of half-edges, twice the number of
edges. -/
theorem sum_card_vertices : ∑ v ∈ D.vertices, v.card = Fintype.card D.HalfEdge := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image
    (fun h : D.HalfEdge => ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)) Finset.univ]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  obtain ⟨h, rfl⟩ := (mem_vertices D).1 hv
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx => vertex_eq_of_mem D hx, fun hx => ?_⟩
  rw [← hx]
  simp

/-- The univalent vertices correspond to the half-edges fixed by the cyclic order. -/
theorem card_filter_rot_eq :
    (Finset.univ.filter fun h => D.rot h = h).card =
      (D.vertices.filter fun v => v.card = 1).card := by
  refine Finset.card_bij (fun h _ => {h, D.rot h, D.rot (D.rot h)}) (fun h hh => ?_)
    (fun h hh h' hh' e => ?_) (fun v hv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact Finset.mem_filter.2
      ⟨(mem_vertices D).2 ⟨h, rfl⟩, (Sanity.card_vertexOf_eq_one_iff D h).2 hh⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hh'
    simp only [hh, hh', Finset.insert_eq_of_mem, Finset.mem_singleton,
      Finset.singleton_inj] at e
    exact e
  · obtain ⟨hv, hc⟩ := Finset.mem_filter.1 hv
    obtain ⟨h, rfl⟩ := (mem_vertices D).1 hv
    exact ⟨h, by simpa using (Sanity.card_vertexOf_eq_one_iff D h).1 hc, rfl⟩

/-- The half-edges are counted by the vertices: one for each univalent vertex and three for each
trivalent vertex. -/
theorem card_halfEdge_eq :
    Fintype.card D.HalfEdge = (D.vertices.filter fun v => v.card = 1).card +
      3 * (D.vertices.filter fun v => ¬ v.card = 1).card := by
  rw [← sum_card_vertices, ← Finset.sum_filter_add_sum_filter_not D.vertices (fun v => v.card = 1)]
  congr 1
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
  · rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hv, hc⟩ := Finset.mem_filter.1 hv
    rcases card_eq_one_or_three_of_mem_vertices D hv with h | h
    · exact absurd h hc
    · omega

/-- The number of vertices is the number of univalent vertices, the half-edges fixed by the
cyclic order, plus the number of trivalent vertices, a third of the other half-edges. -/
theorem card_vertices :
    D.vertices.card = (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card / 3 := by
  have h1 := card_halfEdge_eq D
  have h2 := card_filter_rot_eq D
  have h3 := Finset.card_filter_add_card_filter_not (s := D.vertices) (fun v => v.card = 1)
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.HalfEdge))
    (fun h => D.rot h = h)
  rw [Finset.card_univ] at h4
  simp only [ne_eq]
  omega

/-! ### The degree -/

/-- A uni-trivalent graph has an even number of vertices. -/
theorem even_card_vertices : Even D.vertices.card := by
  have h := Nat.even_iff.1 (Sanity.even_card_halfEdge D)
  have h1 := card_halfEdge_eq D
  have h3 := Finset.card_filter_add_card_filter_not (s := D.vertices) (fun v => v.card = 1)
  rw [Nat.even_iff]
  omega

/-- Twice the degree is the number of vertices: the division by two is exact. -/
theorem two_mul_jacobiDiagramDegree : 2 * D.jacobiDiagramDegree = D.vertices.card :=
  Nat.mul_div_cancel' (even_card_vertices D).two_dvd

/-- The degree is the degree of the uni-trivalent graph in the library. -/
theorem jacobiDiagramDegree_eq_degree : D.jacobiDiagramDegree = D.degree := by
  rw [jacobiDiagramDegree, degree, card_vertices]

/-- A chord diagram, a graph all of whose vertices are univalent, has twice as many half-edges
as its degree: its degree is the number of its chords. -/
theorem two_mul_jacobiDiagramDegree_of_rot_eq (hD : ∀ h, D.rot h = h) :
    2 * D.jacobiDiagramDegree = Fintype.card D.HalfEdge := by
  rw [two_mul_jacobiDiagramDegree, card_vertices, Finset.filter_true_of_mem fun h _ => hD h,
    Finset.filter_false_of_mem fun h _ => not_not.2 (hD h), Finset.card_univ, Finset.card_empty,
    Nat.zero_div, add_zero]

/-- A trivalent graph, a graph without univalent vertices, has six times as many half-edges as
its degree: its degree is a third of the number of its edges. -/
theorem six_mul_jacobiDiagramDegree_of_rot_ne (hD : ∀ h, D.rot h ≠ h) :
    6 * D.jacobiDiagramDegree = Fintype.card D.HalfEdge := by
  have h1 := two_mul_jacobiDiagramDegree D
  have h2 := card_halfEdge_eq D
  have h3 := Finset.card_filter_add_card_filter_not (s := D.vertices) (fun v => v.card = 1)
  have h4 : (D.vertices.filter fun v => v.card = 1).card = 0 := by
    rw [← card_filter_rot_eq, Finset.filter_false_of_mem fun h _ => hD h, Finset.card_empty]
  omega

/-- The degree does not depend on the names of the half-edges: graphs whose half-edges
correspond, compatibly with the cyclic orders, have the same degree. -/
theorem jacobiDiagramDegree_congr {β : Type*} {D' : UniTrivalentGraph β}
    (e : D.HalfEdge ≃ D'.HalfEdge) (he : ∀ h, D'.rot (e h) = e (D.rot h)) :
    D'.jacobiDiagramDegree = D.jacobiDiagramDegree := by
  have key : D'.vertices = D.vertices.image (Finset.map e.toEmbedding) := by
    ext v
    simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, ← he]
    exact ⟨fun ⟨h, hh⟩ => ⟨e.symm h, by simpa using hh⟩, fun ⟨h, hh⟩ => ⟨e h, hh⟩⟩
  rw [jacobiDiagramDegree, jacobiDiagramDegree, key,
    Finset.card_image_of_injective _ (Finset.map_injective _)]

/-! ### Examples -/

/-- The chord, one edge between two univalent vertices, has degree one. -/
theorem jacobiDiagramDegree_chord : Sanity.chord.jacobiDiagramDegree = 1 := by decide

/-- The degree counts every univalent vertex, whether or not it is given a point of the line: the
chord with one free end has degree one. -/
theorem jacobiDiagramDegree_freeChord : Sanity.freeChord.jacobiDiagramDegree = 1 := by decide

/-- The tripod, a trivalent vertex joined to three univalent vertices, has four vertices and
degree two; it has three edges, so the degree is not the number of edges. -/
theorem jacobiDiagramDegree_tripod :
    Sanity.tripod.vertices.card = 4 ∧ Sanity.tripod.jacobiDiagramDegree = 2 ∧
      Fintype.card Sanity.tripod.HalfEdge = 6 := by
  decide

/-- The lollipop, a loop at a trivalent vertex joined to a univalent vertex, has degree one. -/
theorem jacobiDiagramDegree_lollipop : Sanity.lollipop.jacobiDiagramDegree = 1 := by decide

/-- The theta graph, a trivalent graph on the empty 1-manifold with two vertices and three
edges, has degree one. -/
theorem jacobiDiagramDegree_theta : Sanity.theta.jacobiDiagramDegree = 1 := by decide

/-- The disjoint union of a chord and a theta graph has degree two. -/
theorem jacobiDiagramDegree_chordTheta : Sanity.chordTheta.jacobiDiagramDegree = 2 := by decide

/-- The empty graph has degree zero. -/
theorem jacobiDiagramDegree_empty : (Sanity.empty α).jacobiDiagramDegree = 0 := by
  simp [jacobiDiagramDegree, vertices]

end UniTrivalentGraph
