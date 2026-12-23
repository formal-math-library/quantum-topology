import Canon.Triangulation.Basic

/-!
# Links in the 1-skeleton of a triangulation

## Main definitions

* `Published2.Triangulation.RealizesLink T H L`: the edges in `H` of the triangulation `T` form the
  link `L`.
* `Published2.Triangulation.IsDistinguished T H L`: they also meet all vertices, so `(T, H)` is a
  distinguished triangulation for `L`.
-/

namespace Published2.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- The set `H` of edges of the triangulation `T` **realizes the link** `L` in the triangulated
space: the edges in `H` cover exactly `L`, and they form closed curves without self-intersections,
that is, each vertex of the triangulation is an end of two of them or of none.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.24
Convention: `H` may miss vertices of the triangulation; the Hamiltonian subcomplexes of the source are those that contain all vertices. -/
structure RealizesLink (T : TriangulationB X) (H : Finset (Finset (Fin T.numVertices)))
    (L : Set X) : Prop where
  /-- The members of `H` are edges. -/
  isEdge : ∀ e ∈ H, e ∈ T.faces ∧ e.card = 2
  /-- Two edges or none meet at each vertex. -/
  card_vertex : ∀ v, {e ∈ H | v ∈ e}.card = 2 ∨ {e ∈ H | v ∈ e}.card = 0
  /-- The edges cover the link. -/
  iUnion_eq : ⋃ e ∈ H, T.simplex e = L

/-- The triangulation `T` with the set `H` of its edges is a **distinguished triangulation** for the
link `L`: the edges in `H` form this link, and every vertex of `T` lies on one of them.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.24
Convention: the triangulated space need not be a three-manifold. -/
structure IsDistinguished (T : TriangulationB X) (H : Finset (Finset (Fin T.numVertices)))
    (L : Set X) : Prop extends RealizesLink T H L where
  /-- The edges are Hamiltonian: they contain all vertices. -/
  exists_mem (v : Fin T.numVertices) : ∃ e ∈ H, v ∈ e

end Published2.Triangulation
