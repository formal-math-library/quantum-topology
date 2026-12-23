/-
The boundary of chains of edges in a closed surface glued from triangles.
-/
import Canon.Lemmas.Links2.TriangleGluing.Count
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The boundary of chains of edges

In a closed surface glued from finitely many triangles the boundary modulo 2 takes chains of
triangles to chains of edges, `Published2.TriangleGluing.boundary`, and chains of edges to chains of
vertices.

## Main definitions

* `Published2.TriangleGluing.edgeBoundary`: the boundary modulo 2 of a chain of edges.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

open Classical in
/-- The number of ends of an edge at a vertex, modulo 2. -/
noncomputable def endCount (v : g.Vertex) (e : g.Edge) : ZMod 2 :=
  Quotient.lift (s := g.edgeSetoid) (fun s => (if g.vertexAt (s.1, s.2 + 1) = v then 1 else 0) +
    if g.vertexAt (s.1, s.2 + 2) = v then 1 else 0) (by
      rintro s s' (rfl | rfl)
      · rfl
      · rcases g.ends_partner s with h | h
        · rw [h.1, h.2]
        · rw [h.1, h.2, add_comm]) e

/-- The **boundary modulo 2** of chains of edges, in a surface glued from finitely many triangles.
A chain gives each edge a value modulo 2; the value of its boundary at a vertex is the sum of the
values of the edges that end there.  So the boundary of an edge is the sum of its two ends, which is
zero for a loop.

See more: dklp-topological-quantum-memory p.7 -/
noncomputable def edgeBoundary [Finite τ] : (g.Edge → ZMod 2) →ₗ[ZMod 2] g.Vertex → ZMod 2 where
  toFun c v := ∑ᶠ e, c e * g.endCount v e
  map_add' c d := funext fun v => by
    have := g.finite_edge
    simp only [Pi.add_apply, add_mul]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  map_smul' a c := funext fun v => by
    have := g.finite_edge
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact (mul_finsum _ _).symm

end Published2.TriangleGluing
