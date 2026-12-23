/-
Labelings of the oriented edges of a cell decomposition by objects of a rigid monoidal category.
-/
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Labelings of the oriented edges of a cell decomposition

Every 1-cell of a cell decomposition gives two oriented edges, one for each of its orientations.
A labeling, or coloring, gives an object of a rigid monoidal category to every oriented edge, in
such a way that the label of every oriented edge is the dual of the label of the same edge with
the other orientation. Such labelings index the summands of the state sum of Turaev and Viro.

## Main definitions

* `Topology.CellDecomposition.OrientedLabeling S C`: the labelings of the oriented edges of `S`
  by objects of `C`.
-/

open CategoryTheory MonoidalCategory Set

universe v u₁ u

namespace Topology.CellDecomposition

variable {M : Type u} [TopologicalSpace M]

/-- A *labeling* (or coloring) of the cell decomposition `S` by objects of `C`: an object
`obj e` of `C` for every oriented edge `e`, such that for every oriented edge the label of the
reversed edge is the dual of its label. The oriented edges are the pairs `(c, b)` of a 1-cell
`c` of `S` and one of its two orientations `b`, and the reversed edge of `(c, b)` is `(c, !b)`.
The law holds for both orientations of every 1-cell, so every label is equal to its double
dual. Wider than the source, which takes the polytope decomposition of a combinatorial
3-manifold and a spherical fusion category in which every object is equal to its double dual:
here `S` is any cell decomposition and `C` any left rigid monoidal category.

See more: kirillov-balsam-turaev-viro-extended-tqft p.15
See more: kirillov-balsam-turaev-viro-extended-tqft p.15
Convention: an oriented edge is a pair `(c, b)`, the 1-cell `c` with the orientation of its characteristic map for `b = true` and reversed for `b = false`; `X*` is the left dual `ᘁX`, with `X ⊗ X* ⟶ 𝟙` as in (1.4). Labels equal their double duals: the source takes `C` strict pivotal (p. 2). -/
structure OrientedLabeling (S : CellDecomposition M) (C : Type u₁) [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] where
  /-- The label of an oriented edge: of the 1-cell `c` with the orientation of its characteristic
  map for `(c, true)`, with the reversed orientation for `(c, false)`. -/
  obj : @CWComplex.cell M _ univ S 1 × Bool → C
  /-- The label of the reversed edge is the dual of the label of the edge, for every oriented
  edge. -/
  obj_reversed : ∀ (c : @CWComplex.cell M _ univ S 1) (b : Bool),
    obj (c, !b) = (ᘁ(obj (c, b)) : C)

end Topology.CellDecomposition
