/-
The lattice of the differences of integral charges on a triangulation.
-/
import Canon.KnotResurgence.CuspLoop

/-!
# The lattice of integral charges

An integral charge gives an integer to each edge of each tetrahedron of a triangulation, such that
the sums at the corners of the tetrahedra and around the edges of the triangulation have given
values. Neumann found a lattice of changes that keep these sums: every edge of the triangulation has
a vector, and integral combinations of these vectors are added to the charges.

## Main definitions

* `Published2.ChargeLattice.chargeChange`: the combinations of the vectors of the edges.
-/

namespace Published2.ChargeLattice

open TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The change `∑ₑ l(e) w(e)` of the charges of a triangulation that is made by integers `l(e)` on
its edges, where `w(e)` is Neumann's vector of the edge `e`. The three pairs of opposite edges of an
oriented tetrahedron have a cyclic order. The charge of an edge `x` of the tetrahedron `t` grows by
the sum of the integers on the next pair and falls by the sum of those on the pair after it.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.27
See more: neumann-extended-bloch-group p.26
Convention: the orientation of `t` is `s t`, which is `1` if the numbering of its vertices is positive; the source writes the vectors in the two independent charges of each tetrahedron. -/
def chargeChange (s : T.Tet → ℤˣ) (l : T.Edge → ℤ) (t : T.Tet) (x : TetEdge) : ℤ :=
  s t * (∑ y with y.parameterIndex = x.parameterIndex + 1, l (T.edge t y) -
    ∑ y with y.parameterIndex = x.parameterIndex + 2, l (T.edge t y))

end Published2.ChargeLattice
