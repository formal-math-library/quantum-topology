import Canon.CombinatorialMap.Homology

/-!
# Coboundaries, cocycles and boundaries of faces modulo 2

A cell decomposition of a closed oriented surface, given as a combinatorial map, has chains modulo
2 of vertices, of edges and of faces. The toric code of the decomposition has a qubit on each edge;
products of its vertex operators correspond to the coboundaries of chains of vertices, products of
its face operators to the boundaries of chains of faces, and the basis vectors fixed by all face
operators to the cocycles.

The boundary of a chain of edges is `CombinatorialMapB.boundary`. In the dual map vertices and
faces are exchanged, so `M.dual.boundary` is the coboundary map from chains of edges to chains of
faces: its value at a face is the sum of the chain over the sides of the face.

## Main definitions

* `Published.ToricCode.coboundary`: the coboundary map from chains of vertices to chains of edges.
* `Published.ToricCode.faceBoundary`: the boundary map from chains of faces to chains of edges.
* `Published.ToricCode.cocycles`: the chains of edges that sum to zero around every face.
-/

namespace Published.ToricCode

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D]

/-- The *coboundary map* modulo 2 from chains of vertices to chains of edges of a combinatorial
map: the coboundary of a single vertex is its star, the sum of the edges that meet it, and the
value of the coboundary of `c` at an edge is the sum of the values of `c` at its two ends. A loop
gets the value `0`.

See more: kitaev-fault-tolerant-quantum p.4 -/
noncomputable def coboundary [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) : (V → ZMod 2) →ₗ[ZMod 2] E → ZMod 2 :=
  Fintype.linearCombination (ZMod 2) M.star

/-- The *boundary map* modulo 2 from chains of faces (2-chains) to chains of edges (1-chains) of a
combinatorial map: the boundary of a single face is the sum of its sides, and the value of the
boundary of `c` at an edge is the sum of the values of `c` at the faces on its two sides. An edge
with the same face on both sides gets the value `0`.

See more: dklp-topological-quantum-memory p.7 -/
noncomputable def faceBoundary [Fintype F] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) : (F → ZMod 2) →ₗ[ZMod 2] E → ZMod 2 :=
  Fintype.linearCombination (ZMod 2) M.dual.star

/-- The space of *1-cocycles* modulo 2 of a combinatorial map: the labellings of the edges by `0`
and `1` whose sum over the sides of every face vanishes.

See more: kitaev-fault-tolerant-quantum p.4 -/
noncomputable def cocycles [Fintype E] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) : Submodule (ZMod 2) (E → ZMod 2) :=
  LinearMap.ker M.dual.boundary

end Published.ToricCode
