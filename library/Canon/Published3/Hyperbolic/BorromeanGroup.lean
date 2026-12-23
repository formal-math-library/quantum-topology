/-
The group of the hyperbolic structure on the complement of the Borromean rings.
-/
import Canon.Published3.Hyperbolic.OrientedPlane
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The group of the Borromean rings

The Borromean rings can be placed in `S³` so that the reflections in three orthogonal great spheres
preserve them.  The great spheres cut `S³` into eight balls.  Each ball is bounded by three pieces
of the spheres, and each of these pieces is cut into two faces by an arc of the rings.  In the
hyperbolic structure on the complement of the rings the ball becomes a polyhedron with six faces
and right angles, in which the three arcs are ideal vertices.  In the upper half-space one such
polyhedron lies over the unit square, outside of the two hemispheres of radius `1` with the centres
`0` and `1 + i`.

* `Published3.Hyperbolic.borromeanFace`: the planes of the six faces.
* `Published3.Hyperbolic.borromeanGroup`: the group of the Borromean rings.
-/

noncomputable section

open Complex

namespace Published3.Hyperbolic

/-- The planes of the six faces of the polyhedron.  The two planes `borromeanFace (c, _)` belong to
the same great sphere `c`: they are `Re z = 0` and `Re z = 1` for the first sphere, `Im z = 0` and
`|z - 1 - i|² + t² = 1` for the second, and `Im z = 1` and `|z|² + t² = 1` for the third. -/
def borromeanFace : Fin 3 × Fin 2 → OrientedPlane
  | (0, 0) => ⟨0, 1, 0, by simp⟩
  | (0, 1) => ⟨0, 1, -2, by simp⟩
  | (1, 0) => ⟨0, I, 0, by simp⟩
  | (1, 1) => ⟨1, -1 - I, 1, by simp [normSq_apply]⟩
  | (2, 0) => ⟨0, I, -2, by simp⟩
  | (2, 1) => ⟨1, 0, -1, by simp⟩

/-- The **group of the Borromean rings**: a discrete group of isometries of hyperbolic 3-space whose
quotient is the complement of the Borromean rings.  It consists of the products of reflections in
the six planes `borromeanFace` in which each of the three great spheres occurs an even number of
times, so that its quotient is an eight-fold cover of the polyhedron with mirrors on its faces.

See more: thurston-gt3m-notes p.354
See more: thurston-gt3m-notes p.355
Convention: the source has elliptic axes of orders `k`, `l`, `m`; this is the case where all three orders are infinite and the axes are cusps. -/
def borromeanGroup :
    Subgroup (_root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace) :=
  (FreeGroup.lift fun i : Fin 3 × Fin 2 => (Pi.mulSingle i.1 (-1) : Fin 3 → ℤˣ)).ker.map
    (FreeGroup.lift fun i => (borromeanFace i).reflection)

end Published3.Hyperbolic
