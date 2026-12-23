/-
The quiver of an `m`-triangulated triangle: the arrows inside the triangle and along its sides.
-/
import Canon.QuantumTrace.SLn.NTriangulation
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The two parts of the quiver of an `m`-triangulated triangle

An ideal triangle is cut into `m²` small triangles by three families of parallel lines.  The edges
inside the triangle are the arrows of Fock and Goncharov's quiver.  Before triangles are glued, the
edges along the sides count too, each for half an arrow inside the triangle; those of two glued
sides cancel or add up.

## Main definitions

* `Published3.triangleExchange`: the exchange matrix of the arrows inside the triangle.
* `Published3.sideExchange`: the exchange matrix of the arrows along one side.
-/

namespace Published3

open Surface

/-- The **exchange matrix of an `m`-triangulated triangle**.  At the vertices `v`, `w` of the
`m`-triangulation it is the number of oriented internal edges from `v` to `w` less the number of
those from `w` to `v`.  An edge is internal if it does not lie on a side of the triangle, and it is
oriented like the side that it is parallel to.

See more: fock-goncharov-moduli-local-systems p.29
See more: fock-goncharov-moduli-local-systems p.28
Convention: this is the function of (1.28) for a surface that is one triangle; the three corners are left out, as no internal edge ends there; the corners `0, 1, 2` follow each other counterclockwise, and a side runs from the corner `k` to the corner `k + 1`. -/
def triangleExchange (m : ℕ) : Matrix (SmallVertex m) (SmallVertex m) ℤ :=
  Matrix.of Surface.triangleExchange

/-- The **exchange matrix of the arrows along the side `k`** of an `m`-triangulated triangle.  From
each vertex on the side to the next one there is an arrow of weight `1`, in the direction of the
side, from the corner `k` to the corner `k + 1`.  The entry at `(v, w)` is the weight of the arrow
from `v` to `w` less that of the arrow from `w` to `v`.  In the weighted quiver of the triangle the
arrows inside the triangle have the weight `2`.

See more: le-yu-quantum-traces-sl p.53
See more: schrader-shapiro-cluster-realization-u p.6
Convention: the part defined is the arrows along one side, without those inside the triangle; the corners are no vertices. Schrader and Shapiro draw all arrows of the triangle in the opposite direction and with half of these weights. -/
def sideExchange (m : ℕ) (k : Fin 3) : Matrix (SmallVertex m) (SmallVertex m) ℤ :=
  Matrix.of fun v w =>
    (if v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) = 0 then 1 else 0) -
      if w.IsArrow k v ∧ (w.1 (k + 2) : ℕ) = 0 then 1 else 0

end Published3
