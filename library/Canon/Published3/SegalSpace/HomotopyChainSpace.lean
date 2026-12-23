import Canon.HigherCat.VertexFibre

/-!
# Chains through given objects as homotopy fibres

The chains of a Segal space through given objects are the simplices with these objects as their
vertices. They form the fibre of the map that takes the vertices of a simplex. This file has the
homotopy fibre, which makes sense without a fibrancy condition: a chain is a simplex with a path in
the space of objects between each of its vertices and the given object. The strict fibre is
`Published3.SegalSpace.chainSpace`.

## Main definitions

* `Published3.SegalSpace.homotopyChainSpace X x`: the chains of `X` through the objects `x`.
-/

universe u

open HigherCat

namespace Published3.SegalSpace

/-- The mapping space `map_X(x_0, …, x_a)` of an (n+1)-uple simplicial space `X` through `a + 1`
objects, formed up to homotopy: the n-uple simplicial space whose level `k` is the homotopy fibre,
over the degenerate images of `x_0, …, x_a`, of the map `X_{a, k} ⟶ X_{0, k} × ⋯ × X_{0, k}` taking
the vertices of a simplex in the first direction. For two objects it is the space of arrows from
`x_0` to `x_1`.

See more: rezk-model-homotopy-theory p.12
Convention: the homotopy fibre, in the path-space model, for the source's fibre; for the source's Reedy fibrant Segal spaces, the case n = 0, the two are weakly equivalent. Stated for every (n+1)-uple simplicial space, level by level. -/
noncomputable def homotopyChainSpace {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) {a : ℕ}
    (x : Fin (a + 1) → X.Obj) : NUpleSimplicialSpace.{u} n :=
  X.vertexFibre x

end Published3.SegalSpace
