/-
Decorations of glued tetrahedra by vectors of the plane.
-/
import Canon.Hyperbolic.ShapeParameter
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Decorations of glued tetrahedra by vectors

An ideal tetrahedron of hyperbolic space has its vertices on the projective line `ℂ ∪ {∞}`.  A
horosphere at a vertex is recorded, with a little more, by a vector of `ℂ²` on the line of that
vertex, up to sign.  If the tetrahedra of a triangulation are placed in hyperbolic space one by one,
such vectors describe a representation in `PSL(2, ℂ)` together with a decoration.

## Main definitions

* `Published2.VertexDecoration g`: decorations of the gluing `g` of tetrahedra by vectors.
* `Published2.VertexDecoration.HasShapes d z`: the tetrahedra have the shapes `z`.
-/

open Matrix
open scoped MatrixGroups

namespace Published2

universe u

variable {τ : Type u}

/-- A **decoration of the gluing `g` of tetrahedra by vectors**: a vector of `ℂ²` at every vertex of
every tetrahedron, and for every face a matrix of `SL(2, ℂ)` that carries the vectors at the three
vertices of the face, up to sign, to the vectors at the vertices glued to them.  The vectors at two
vertices of a tetrahedron are linearly independent.

See more: standard notion (C. Zickert, The volume and Chern–Simons invariant of a representation) -/
structure VertexDecoration (g : TetrahedralGluing τ) where
  /-- The vector at a vertex of a tetrahedron. -/
  vector : τ → Fin 4 → Fin 2 → ℂ
  /-- The matrix that belongs to the passage through a face. -/
  transition : τ × Fin 4 → SL(2, ℂ)
  /-- The vectors at glued vertices correspond up to sign. -/
  transition_mulVec (f : τ × Fin 4) (i : Fin 4) (h : i ≠ f.2) :
    (transition f).1 *ᵥ vector f.1 i = vector (g.partner f).1 (g.vertexMap f i) ∨
      (transition f).1 *ᵥ vector f.1 i = -vector (g.partner f).1 (g.vertexMap f i)
  /-- The vectors at two vertices of a tetrahedron are linearly independent. -/
  det_ne_zero (t : τ) (i j : Fin 4) (h : i ≠ j) : (of ![vector t i, vector t j]).det ≠ 0

namespace VertexDecoration

variable {g : TetrahedralGluing τ} (d : VertexDecoration g)

/-- The vectors of a decoration are not zero. -/
theorem vector_ne_zero (t : τ) (i : Fin 4) : d.vector t i ≠ 0 := fun h =>
  d.det_ne_zero t i (i + 1) (by fin_cases i <;> decide) (by rw [h, det_fin_two]; simp)

/-- The vertex of a tetrahedron as a point of `ℂ ∪ {∞}`: the line through its vector. -/
noncomputable def point (t : τ) (i : Fin 4) : OnePoint ℂ :=
  (OnePoint.equivProjectivization ℂ).symm (.mk ℂ (d.vector t i) (d.vector_ne_zero t i))

/-- The decorated tetrahedra **have the shapes** `z`: the number `z t` is the shape parameter of the
ideal tetrahedron whose vertices are the lines through the vectors at the vertices of `t`.

See more: standard notion (W. Thurston, The Geometry and Topology of Three-Manifolds, chapter 4) -/
def HasShapes (z : τ → ℂ) : Prop :=
  ∀ t, Hyperbolic.shapeParameter (d.point t) = z t

end VertexDecoration

end Published2
