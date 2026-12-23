/-
Triangulated polyhedra cut along normal surfaces.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# Cutting along a normal surface

A triangulated polyhedron is given by the vertices of its tetrahedra, and a normal surface in it by
the numbers of its discs of each type in each tetrahedron.  The surface can be drawn with flat
discs, and the polyhedron is cut along it.

## Main definitions

* `Published3.IsNormalDiscVector x`: the quadrilateral conditions.
* `Published3.IsAdmissibleVector V x`: the numbers belong to a normal surface.
* `Published3.cutPolyhedron V x`: the polyhedron cut along this surface.

The types of discs are numbered as in `TetrahedralGluing.HasPieceCoordinates`: `0` to `3` are the
triangles at the corners, `4`, `5`, `6` the squares that separate the corners `0, 1`, `0, 2`, `0, 3`
from the other two, and the others octagons.
-/

namespace Published3

variable {τ : Type} {N : ℕ}

/-- The vector `x`, with an entry for each type of discs in each tetrahedron, is a **vector of
normal discs**: it satisfies the quadrilateral conditions, that squares of at most one type occur in
each tetrahedron, and octagons do not occur.

See more: hass-lagarias-pippenger-complexity p.12
Convention: the source has entries for triangles and squares only; the entries for octagons, which belong to almost normal surfaces, are asked to be `0`. -/
def IsNormalDiscVector (x : τ × Fin 10 → ℕ) : Prop :=
  NormalSurfaces.Retriangulate.IsDiscNumbers x

/-- The vector `x` is an **admissible vector** for the polyhedron whose tetrahedra `t` have the
vertices `V t 0, …, V t 3`: it has the numbers of discs of a normal surface.  The vertices of a
tetrahedron are different, and different tetrahedra have different sets of vertices.  The vector
satisfies the quadrilateral conditions, and tetrahedra with a common edge have equally many points
of their discs on it.

See more: hass-lagarias-pippenger-complexity p.11
See more: hass-lagarias-pippenger-complexity p.12
Convention: the source asks that two tetrahedra with a common face have equally many arcs around each of its corners; the numbers of points on its edges determine these, and are in turn the same for all tetrahedra at an edge that are joined through common faces, hence for all of them in a manifold. -/
def IsAdmissibleVector (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Prop :=
  NormalSurfaces.Retriangulate.IsLabelledNumbers V x

/-- The polyhedron **cut along the normal surface** with the admissible vector `x`.  The tetrahedra
lie in the space of weights on the vertices: the tetrahedron `t` is the simplex spanned by the unit
vectors at `V t 0, …, V t 3`.  The discs are flat, and the points of the surface on an edge divide
the edge into equal parts: the discs of one type in a tetrahedron are the sets where an affine
function has the values `1, 2, …`.  Around each disc the open band is removed in which the value of
the function differs by less than `1 / 4` from that of the disc.

See more: schleimer-sphere-recognition-lies p.9
Convention: the pieces of the source are closures of the components of the complement of the surface; here an open neighbourhood of the surface is removed, which keeps the two sides apart. -/
def cutPolyhedron (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Set (Fin N → ℝ) :=
  NormalSurfaces.Retriangulate.cutComplement V x

end Published3
