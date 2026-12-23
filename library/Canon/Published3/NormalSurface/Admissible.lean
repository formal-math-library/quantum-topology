/-
Admissible vectors of normal coordinates.
-/
import Canon.NormalSurfaces.Counting

/-!
# Admissible vectors

A normal surface in a triangulated 3-manifold has seven normal coordinates in each tetrahedron: the
numbers of its triangles and quadrilaterals of each type.

## Main definitions

* `Published3.NormalSurface.IsAdmissible G x`: the vector `x` belongs to a normal surface.
-/

namespace Published3.NormalSurface

/-- A vector of numbers of normal discs is **admissible** when it gives the normal coordinates of a
normal surface: in every tetrahedron `t` the surface consists of disjoint normal discs, and `x (t,
k)` of them have the type `k`. By Haken's theorem these are the vectors that satisfy the matching
equations and have at most one type of quadrilateral in each tetrahedron.

See more: hass-lagarias-pippenger-complexity p.11
Convention: the entries are natural numbers, so the source's condition of nonnegativity is built in; the triangulation is a gluing of tetrahedra along some of their faces, and the glued space need not be a manifold. -/
def IsAdmissible {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) : Prop :=
  ∃ S : Set G.space, NormalSurfaces.HasNormalCoordinates G S x

end Published3.NormalSurface
