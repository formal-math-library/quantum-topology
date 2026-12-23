/-
The spine dual to a triangulation of a 3-dimensional space by glued tetrahedra.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# The spine dual to a triangulation

A triangulation by glued tetrahedra has a dual spine: a 2-dimensional complex that meets each
tetrahedron in one and the same piece, the butterfly.

## Main definitions

* `Published2.DualSpine.butterfly v`: the butterfly in the tetrahedron with corners `v`.
* `Published2.DualSpine.dualSpine g`: the dual spine in the space of a gluing of tetrahedra.
-/

namespace Published2.DualSpine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The butterfly in the tetrahedron with corners `v 0, v 1, v 2, v 3`: the union of the triangles
of its first barycentric subdivision that contain none of the corners.

See more: rst-traversing-three-manifold p.17 -/
def butterfly (v : Fin 4 → E) : Set E :=
  ⋃ c ∈ {c ∈ (DefectTQFT.barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces |
      c.card = 3 ∧ ∀ i, {i} ∉ c},
    convexHull ℝ ((fun s : Finset (Fin 4) => s.centroid ℝ v) '' (c : Set (Finset (Fin 4))))

variable {τ : Type*}

/-- The spine dual to a triangulation by glued tetrahedra: the union, in the space of the gluing,
of the butterflies of all tetrahedra.

See more: rst-traversing-three-manifold p.17 -/
def dualSpine (g : TetrahedralGluing τ) : Set g.space :=
  Quot.mk g.Glued '' {x | (x.2 : Fin 4 → ℝ) ∈ butterfly fun i => Pi.single i 1}

end Published2.DualSpine
