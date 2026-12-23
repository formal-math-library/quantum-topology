import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# The faces and the Euler characteristic of a fat graph

A fat graph lies on a closed oriented surface that it cuts into discs, its faces. They are read off
the fat graph: the boundary of a face is walked by turning, at each vertex, from the link on which
one arrives to the next one.

## Main definitions

* `Published2.FatGraph.Face Γ`: the faces.
* `Published2.FatGraph.faceOf Γ i`: the face whose boundary runs along the oriented link `i`.
* `Published2.FatGraph.eulerChar Γ`: the Euler characteristic.
-/

namespace Published2.FatGraph

variable {V L : Type*}

/-- The faces of a fat graph: the orbits of the permutation of the oriented links that carries a
link to the one after it on the boundary of a face, which is the reversal of the next link at its
end. A vertex without links is alone on a sphere and has one face, the complement of the point.

See more: dfkls-jones-polynomial-graphs p.3
Convention: any number of vertices without links is allowed, each with a face of its own; the source has only the point, as a ribbon graph without half-edges. -/
def Face (Γ : FatGraph V L) : Type _ := Γ.Plaquette

/-- The face of a fat graph whose boundary runs along the oriented link `i`. A link and its reversal
have the faces on the two sides of their edge.

See more: dfkls-jones-polynomial-graphs p.3 -/
def faceOf (Γ : FatGraph V L) (i : L) : Face Γ := Γ.plaquetteOf i

/-- The Euler characteristic of a fat graph: the number of its vertices, minus the number of its
edges, plus the number of its faces. An edge is a link together with its reversal.

See more: dfkls-jones-polynomial-graphs p.3 -/
noncomputable def eulerChar (Γ : FatGraph V L) : ℤ := Γ.eulerChar

end Published2.FatGraph
