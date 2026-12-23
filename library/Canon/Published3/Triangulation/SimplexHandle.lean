/-
The handles that a triangulation of a 3-manifold gives.
-/
import Canon.NormalSurface.Gluing

/-!
# Handles of a triangulation

The simplices of a triangulated 3-manifold, thickened, make up a handle decomposition of it: balls
around the vertices, beams along the edges, plates on the triangles, and what is left of the
tetrahedra.

## Main definitions

* `Published3.simplexHandle`: the handle of a simplex of a triangulation.
-/

namespace Published3

/-- The part in one tetrahedron of the handle of its face with the corners `F`: the points close to
that face and to no smaller face of it.  The distance of a point from a face is the sum of its
coordinates at the other corners, and a point is close to a face with `k` corners when this distance
is at most `4⁻ᵏ`. -/
def handlePart (F : Finset (Fin 4)) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∑ i ∈ Fᶜ, (y : Fin 4 → ℝ) i ≤ (1 / 4) ^ F.card ∧
    ∀ E ⊂ F, (1 / 4) ^ E.card ≤ ∑ i ∈ Eᶜ, (y : Fin 4 → ℝ) i}

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The handle of a simplex in the handle decomposition that a triangulation of a 3-manifold gives.
The simplex is the face of the tetrahedron `t` with the corners in `F`; its handle is the simplex
thickened, less the handles of the vertices and edges on its boundary.  The handles of vertices,
edges, triangles and tetrahedra have index 0, 1, 2 and 3.

See more: standard textbooks
Convention: explicit sizes: within `4⁻ᵏ` of a simplex with `k` corners, not of its faces; collected from all tetrahedra at the simplex; `F` is not empty; defined for any gluing, where it need not be a ball. -/
def simplexHandle (t : τ) (F : Finset (Fin 4)) : Set g.space :=
  {p | ∃ s E, g.simplexSet s E = g.simplexSet t F ∧
    ∃ y ∈ handlePart E, Quot.mk g.Glued ⟨s, y⟩ = p}

end Published3
