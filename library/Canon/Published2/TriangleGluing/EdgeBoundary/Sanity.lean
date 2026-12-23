/-
Tests for the boundary of chains of edges in a gluing of triangles.
-/
import Canon.Lemmas.Links2.TriangleGluing.EdgeBoundary
import Canon.Lemmas.Links2.TriangleGluing.Examples
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Tests for the boundary of chains of edges

* The boundary of an edge is the sum of its two ends.  It is zero exactly for a loop.
* The boundaries of chains of triangles are cycles.
* In the torus with one vertex all chains of edges are cycles, and not all are boundaries.  In the
  boundary of a tetrahedron no edge is a cycle.
-/

namespace Published2.TriangleGluingSanity

open TriangleGluing

section General

variable {τ : Type*} [Finite τ] (g : TriangleGluing τ)

/-- **The boundary of an edge is the sum of its two ends.** -/
theorem edgeBoundary_single [DecidableEq g.Edge] [DecidableEq g.Vertex] (s : τ × Fin 3) :
    g.edgeBoundary (Pi.single (g.edgeAt s) 1) =
      Pi.single (g.vertexAt (s.1, s.2 + 1)) 1 + Pi.single (g.vertexAt (s.1, s.2 + 2)) 1 := by
  have := g.finite_edge
  have := Fintype.ofFinite g.Edge
  funext v
  rw [edgeBoundary_apply, Finset.sum_eq_single (g.edgeAt s), Pi.single_eq_same, one_mul,
    endCount_edgeAt, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  · simp only [eq_comm (a := v)]
  · exact fun e _ he => by rw [Pi.single_eq_of_ne he, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- An edge is a cycle exactly when it is a loop. -/
theorem edgeBoundary_single_eq_zero_iff [DecidableEq g.Edge] (s : τ × Fin 3) :
    g.edgeBoundary (Pi.single (g.edgeAt s) 1) = 0 ↔ g.IsLoop s := by
  classical
  rw [edgeBoundary_single]
  constructor
  · intro h
    by_contra hn
    have h1 := congrFun h (g.vertexAt (s.1, s.2 + 1))
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hn] at h1
    exact one_ne_zero ((add_zero _).symm.trans h1)
  · intro h
    rw [h, ← Pi.single_add, CharTwo.add_self_eq_zero, Pi.single_zero]

/-- **Boundaries are cycles.** -/
theorem range_boundary_le : LinearMap.range g.boundary ≤ LinearMap.ker g.edgeBoundary := by
  rintro _ ⟨z, rfl⟩
  exact g.edgeBoundary_boundary z

end General

section Examples

/-- In the torus with one vertex every chain of edges is a cycle, and no edge alone is a boundary.
-/
theorem edgeBoundary_torus [DecidableEq torus.Edge] (s : Bool × Fin 3) : torus.edgeBoundary = 0 ∧
    ∀ z, torus.boundary z ≠ Pi.single (torus.edgeAt s) 1 := by
  classical
  have := torus.finite_edge
  have := Fintype.ofFinite torus.Edge
  refine ⟨LinearMap.ext fun c => funext fun v => ?_, fun z h => ?_⟩
  · rw [edgeBoundary_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    obtain ⟨s, rfl⟩ := torus.edgeAt_surjective e
    rw [endCount_edgeAt, (vertexAt_torus (s.1, s.2 + 1) (s.1, s.2 + 2)).2 rfl,
      CharTwo.add_self_eq_zero, mul_zero]
  · have h1 : torus.boundary z (torus.edgeAt s) = torus.boundary z (torus.edgeAt (s.1, s.2 + 1)) :=
      rfl
    rw [h, Pi.single_eq_same, Pi.single_eq_of_ne] at h1
    · exact one_ne_zero h1
    · rw [Ne, edgeAt_eq_iff]
      clear h h1
      revert s
      decide

/-- In the boundary of a tetrahedron no edge is a cycle. -/
theorem edgeBoundary_tetrahedron [DecidableEq tetrahedron.Edge] (s : Fin 4 × Fin 3) :
    tetrahedron.edgeBoundary (Pi.single (tetrahedron.edgeAt s) 1) ≠ 0 := by
  rw [Ne, edgeBoundary_single_eq_zero_iff, IsLoop, vertexAt_tetrahedron]
  revert s
  decide

end Examples

end Published2.TriangleGluingSanity
