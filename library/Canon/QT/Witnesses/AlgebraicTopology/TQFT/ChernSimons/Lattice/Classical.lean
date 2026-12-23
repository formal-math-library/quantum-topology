import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-- The oriented links of the tetrahedron: ordered pairs `(x, y)` of distinct vertices, the link
from `x` to `y`. -/
abbrev TetrahedronLink : Type := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- The graph of the triangulation of the sphere by the boundary of a tetrahedron: vertices
`Fin 4`, the link `(x, y)` points towards `y`, and its reverse is `(y, x)`. -/
def tetrahedron : LinkGraph (Fin 4) TetrahedronLink where
  reverse p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  reverse_reverse _ := rfl
  reverse_ne p h := p.2 (congrArg (fun q : TetrahedronLink => q.1.2) h)
  target p := p.1.2

/-- Every vertex of the tetrahedron is the target of exactly three links. -/
theorem tetrahedron_target_card (x : Fin 4) :
    (Finset.univ.filter fun i : TetrahedronLink => tetrahedron.target i = x).card = 3 := by
  revert x; decide

/-- The source of the link `(x, y)` is `x`. -/
theorem tetrahedron_source (p : TetrahedronLink) : tetrahedron.source p = p.1.1 := rfl

end QT.Witnesses.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
