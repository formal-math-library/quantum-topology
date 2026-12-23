/-
Universal coverings of pointed spaces.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Universal coverings

A universal covering of a pointed space `(X, x₀)` is a covering map `p : E → X` whose total space
is simply connected, together with a point `e₀` of `E` over `x₀`.  Over a locally path-connected
base any two universal coverings of `(X, x₀)` are related by a unique homeomorphism over `X`
matching the base points, so one speaks of the universal covering space of `(X, x₀)`.

## Main definitions

* `IsUniversalCovering p e₀ x₀`: the map `p : E → X` with the base point `e₀ : E` is a universal
  covering of the pointed space `(X, x₀)`.
-/

/-- The map `p : E → X`, with the base point `e₀` of `E`, is a universal covering of the pointed
space `(X, x₀)`: it is a covering map, its total space `E` is simply connected, and it maps
`e₀` to `x₀`.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 7.4; Friedl,
Algebraic topology I-VI; Vakil and Wickelgren, Universal covering spaces and fundamental groups in
algebraic geometry as schemes, arXiv:0902.3464, Definition 6
Convention: the base is not assumed path-connected, and the map then covers the path component of `x₀` only; over a path-connected base it is onto. -/
def IsUniversalCovering {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X)
    (e₀ : E) (x₀ : X) : Prop :=
  IsCoveringMap p ∧ SimplyConnectedSpace E ∧ p e₀ = x₀
