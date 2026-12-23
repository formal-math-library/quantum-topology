import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Ordered oriented combinatorial manifolds

An ordered oriented combinatorial `n`-manifold is a combinatorial `n`-manifold, with or without
boundary, with an orientation and a total order on its vertices; the order and the orientation
are independent of each other. The case of the source is `n = 4`: the boundary of the
`5`-simplex, and the two pieces into which a bistellar move cuts it.

* `Geometry.SimplicialComplex.OrderedOrientedCombinatorialManifold`: such a structure on a
  simplicial complex `K`.
-/

universe u

namespace Geometry.SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The structure of an ordered oriented combinatorial `n`-manifold `K^o` on a simplicial complex
`K`: the complex is a combinatorial `n`-manifold, with or without boundary
(`Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary`), and it carries an
orientation in dimension `n` (`Geometry.SimplicialComplex.Orientation`) and a total order `o` on
the set `K₀` of its vertices. No relation between the order and the orientation is asked. For
`n = 4` these are the ordered oriented combinatorial `4`-manifolds.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.62
See more: douglas-reutter-fusion-2-categories-4-manifolds p.62
See more: douglas-reutter-fusion-2-categories-4-manifolds p.85
Convention: the manifold may have a boundary, as the source's pieces `I` and `J` of the boundary of the `5`-simplex have; the closed ones are those whose vertex links are all spheres, `Geometry.SimplicialComplex.IsCombinatorialManifold`. -/
structure OrderedOrientedCombinatorialManifold (K : SimplicialComplex ℝ E) (n : ℕ) where
  /-- The complex is a combinatorial `n`-manifold, with or without boundary. -/
  isCombinatorialManifoldWithBoundary : K.IsCombinatorialManifoldWithBoundary n
  /-- The orientation of the manifold. -/
  orientation : K.Orientation n
  /-- The total order on the vertices. -/
  order : LinearOrder K.vertices

end Geometry.SimplicialComplex
