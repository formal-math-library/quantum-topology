/-
Shadows of 4-dimensional 2-handlebodies.
-/
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.HandleDecomposition
import Canon.Topology.PiecewiseLinear.LocallyFlat
import Canon.Topology.PiecewiseLinear.SimplePolyhedron

/-!
# Existence of shadows

A compact oriented PL 4-manifold with handles of index at most two collapses onto a locally flat
simple polyhedron, boundary allowed.

## Main statements

* `Geometry.SimplicialComplex.exists_isPLSimplePolyhedron_polyhedronCollapses`: existence of
  shadows.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Existence of shadows** (Turaev).  A compact oriented PL 4-manifold `W`, possibly with
boundary, that has a handle decomposition with handles of index `0`, `1` and `2` only contains a
simple polyhedron that is locally flat in it and onto which it collapses.

Catalogue: qt-thm-w-existence-of-shadows-for-4-dimensional-2-handleb
Convention: `W` is a combinatorial manifold in a real normed space with a coherent choice of signs of its 4-simplices as orientation; it is nonempty, as a simple polyhedron is.
First proved or stated (we believe): Turaev (1991), Topology of shadows [preprint]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem exists_isPLSimplePolyhedron_polyhedronCollapses (W : SimplicialComplex ℝ E)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hne : W.space.Nonempty)
    (_ω : W.Orientation 4) (hI : HasHandleDecomposition W 4 {0, 1, 2}) :
    ∃ X : Set E, X ⊆ W.space ∧ IsPLSimplePolyhedron X ∧ IsLocallyFlatInHyperplane X W.space ∧
      PolyhedronCollapses W.space X := sorry

end Geometry.SimplicialComplex
