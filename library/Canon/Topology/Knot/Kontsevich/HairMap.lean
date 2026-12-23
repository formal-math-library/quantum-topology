import Canon.Topology.Knot.Kontsevich.Basic

/-!
# The hair map

The edges of a Jacobi diagram may carry rational functions of a variable `t`. The hair map sets
`t = e ^ h` and turns the powers of `h` into legs, so that a diagram with labels becomes a series of
open Jacobi diagrams.

## Main definition

* `LabeledJacobiSpace.HairMap`: the hair map of a rational function `A(t)`.
-/

/-- The hair map of `A(t)`, where `A(t) = A(t⁻¹)` and `A(1) = 1`: the linear map from the space of
Jacobi diagrams with labels in `ℚ[t, t⁻¹, 1 / A(t)]` to the completed space of open Jacobi
diagrams that replaces a label `f(t)` by `f(e ^ h)`.  With `f(e ^ h) = ∑ c_k h ^ k`, an edge with
the label `f(t)` becomes the sum over `k` of `c_k` times the edge with `k` legs attached on one
side.

See more: standard textbooks
See more: ohtsuki-problems-invariants p.70
Convention: the legs are on the right of the edge run in the direction of its label, with counterclockwise orders at the vertices; the components of an open diagram need not have legs, so that a graph with all labels `1` is sent to itself. -/
structure LabeledJacobiSpace.HairMap (A : RatFunc ℚ) where
  invert_A : RatFunc.invert ℚ A = A
  eval_A : A.eval (RingHom.id ℚ) 1 = 1
  /-- The map. -/
  toLinearMap : LabeledJacobiSpace ℚ (RatFunc.laurentAdjoinInv A) →ₗ[ℚ]
    Jacobi.FullOpenSpace.Completed ℚ
  map_mk {D : RatLabeledJacobiDiagram ℚ (RatFunc.laurentAdjoinInv A)}
    {M : Jacobi.MarkedOpenDiagram ℚ} (h : ComplementaryLemmas.IsExpansion D M) :
    toLinearMap (Submodule.Quotient.mk (.single D 1)) = ComplementaryLemmas.fullExpand M
