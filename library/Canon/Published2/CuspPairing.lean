/-
Intersection numbers of cycles on the cusps of an ideal triangulation.
-/
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Intersection numbers on the cusps of an ideal triangulation

The 1-cycles on the cusp tori of an ideal triangulation are given by their fluxes out of the sides
of the truncation triangles, `TuraevViro.GluedTetrahedra.peripheralCycles`.

## Main definitions

* `Published2.CuspPairing.intersection`: the intersection number of two cycles.
-/

namespace Published2.CuspPairing

open Equiv Finset TuraevViro

variable {M K : Type*} [TopologicalSpace M] [Field K]

/-- The algebraic intersection number of two 1-cycles on the cusp tori of an oriented ideal
triangulation, given by their fluxes out of the sides of the truncation triangles.  Every triangle
contributes half the determinant of the fluxes of the two cycles out of two of its sides, the same
for each two sides that follow each other anticlockwise.

See more: standard textbooks
Convention: the tori are oriented as seen from the cusp: for an even ordering `(a, b, c, d)` the sides in the faces opposite to `b`, `d`, `c` go anticlockwise around the triangle at `a`; the three pairs of sides are averaged, which matters only off cycles; characteristic zero is meant. -/
def intersection (T : GluedTetrahedra M) (φ ψ : T.Tet → Fin 4 → Fin 4 → K) : K :=
  (∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
    (φ t (π 0) (π 1) * ψ t (π 0) (π 3) - φ t (π 0) (π 3) * ψ t (π 0) (π 1))) / 6

end Published2.CuspPairing
