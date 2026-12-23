import Canon.CombinatorialMap.SquareTorus
import Canon.Combinatorics.SourceTargetQuiver

/-!
# The two lattices of the toric code as quivers

The toric code on the `L × L` square lattice on the torus has a qubit on each link, a star operator
at each site and a plaquette operator at each face. The plaquette operators sit at the sites of the
dual lattice, whose links cross the links of the lattice, so the qubits are on the links of both
lattices. Here the lattice and the dual lattice are given as quivers, that is, by the first and the
second end of each link.

## Main definitions

* `Published.ToricCode.torusLattice`: the square lattice on the torus.
* `Published.ToricCode.dualTorusLattice`: its dual lattice.
-/

namespace Published.ToricCode

open CombinatorialMapB

variable (L : ℕ) [NeZero L]

/-- The **square lattice on the torus** as a quiver, for the toric code of size `L`. Its sites are
the vertices and its links the edges of the combinatorial map `CombinatorialMapB.squareTorus L`; a
link starts at the vertex of its dart of the same name and ends at the vertex of the other dart. So
`(x, y, 0)` runs from `(x, y)` to `(x + 1, y)` and `(x, y, 1)` from `(x, y)` to `(x, y + 1)`.

See more: dklp-topological-quantum-memory p.6
Convention: the source's links have no direction; here they run in the positive directions. -/
abbrev torusLattice : SourceTargetQuiver where
  I₀ := ZMod L × ZMod L
  I₁ := ZMod L × ZMod L × Fin 2
  s e := (squareTorus L).vert (e.1, e.2.1, e.2.2.castAdd 2)
  t e := (squareTorus L).vert ((squareTorus L).flip (e.1, e.2.1, e.2.2.castAdd 2))

/-- The **dual lattice** of the square lattice on the torus as a quiver. Its sites are the faces of
the lattice, named by their lower left corners, and its links are named by the links of the lattice
that they cross: the link `e` runs from the face on the left of the directed link `e` of
`torusLattice L` to the face on its right. So `(x, y, 0)` runs from the face `(x, y)` to the face
`(x, y - 1)`, and `(x, y, 1)` from the face `(x - 1, y)` to the face `(x, y)`.

See more: dklp-topological-quantum-memory p.8
Convention: the source's links have no direction; here a dual link crosses its link from left to right. -/
abbrev dualTorusLattice : SourceTargetQuiver where
  I₀ := ZMod L × ZMod L
  I₁ := ZMod L × ZMod L × Fin 2
  s e := (squareTorus L).dual.vert (e.1, e.2.1, e.2.2.castAdd 2)
  t e := (squareTorus L).dual.vert ((squareTorus L).dual.flip (e.1, e.2.1, e.2.2.castAdd 2))

end Published.ToricCode
