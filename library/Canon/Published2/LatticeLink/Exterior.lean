/-
The exterior of a lattice link in a region made of unit cubes, and the meridians of the link.
-/
import Canon.Published2.Triangulation.KuhnComplex
import Mathlib.Data.List.Cycle

/-!
# The exterior of a lattice link

A lattice link is moved by the vector `(1/2, 1/2, 1/2)`, so that it runs through the centres of the
unit cubes whose lowest corners are its vertices.  These cubes form a tube around the link.  The
other cubes of a box, or of any region made of unit cubes, form the exterior of the link there; it
is triangulated by the Kuhn triangulation.  At each edge of the link two cubes of the tube share a
square, which is a meridian disc of the tube, and its rim is a meridian of the link.

The links are given as in `Published2.LatticeLink.IsLatticeLink`, by the cyclic lists of their
vertices.

## Main definitions

* `Published2.LatticeLink.exterior c C`: the exterior of the link `c` in the region made of the
  cubes with lowest corners in `C`.
* `Published2.LatticeLink.meridian a b`: the meridian at the edge from `a` to `b`.
-/

namespace Published2.LatticeLink

/-- The **exterior** of the lattice link `c`, as a simplicial complex, in the region of `ℝ³` that
consists of the unit cubes with lowest corners in `C`: the Kuhn triangulation of those of the cubes
that do not belong to the tube around the link.  The tube consists of the cubes whose lowest corners
are the vertices of the link.

See more: standard textbooks
Convention: the link runs through the centres of the cubes of the tube; the tube is a regular neighbourhood of it when the cubes of two vertices meet only if the vertices are at most two steps apart, which a refinement of the lattice achieves. -/
def exterior {n : ℕ} (c : Fin n → Cycle (Fin 3 → ℤ)) (C : Set (Fin 3 → ℤ)) :
    PreAbstractSimplicialComplex (Fin 3 → ℤ) :=
  Kuhn.complex (C \ {p | ∃ i, p ∈ c i})

/-- The **meridian** of a lattice link at its edge from `a` to `b`: the rim of the unit square that
is common to the cubes with the lowest corners `a` and `b`, run round the edge by the right-hand
rule. If the edge has the direction of the coordinate axis `i`, then the square has the lowest
corner `max a b` and the sides `e (i + 1)` and `e (i + 2)`, the indices taken modulo three.

See more: standard textbooks
Convention: a closed walk with four vertices and without starting point; the formula is meant for `a` and `b` that differ by one in a single coordinate. -/
def meridian (a b : Fin 3 → ℤ) : Cycle (Fin 3 → ℤ) :=
  let m := a ⊔ b
  let u := fun i => |b (i + 2) - a (i + 2)|
  let v := fun i => |b (i + 1) - a (i + 1)|
  if ∀ i, a i ≤ b i then ([m, m + u, m + u + v, m + v] : List (Fin 3 → ℤ))
  else ([m, m + v, m + u + v, m + u] : List (Fin 3 → ℤ))

end Published2.LatticeLink
