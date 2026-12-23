/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.ManifoldSpace
import Canon.Published3.Hyperbolic.BoundaryAction
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Hyperbolic vertices of the tree of a torus decomposition

## Main definition

* `Published3.BassSerre.IsHyperbolicVertex G T v`: the vertex `v` of the tree `T` belongs to a
  hyperbolic piece.
-/

namespace Published3.BassSerre

open Hyperbolic HyperboloidModel MulAction

/-- The vertex `v` of a tree `T` with an action of the group `G` is a **hyperbolic vertex**: its
stabiliser is the group `Γ` of a complete hyperbolic 3-manifold `H³/Γ` of finite volume, and `Γ`
permutes the edges at `v` in the same way as the points at infinity that are fixed by parabolic
elements of `Γ`.

The fundamental group of a closed 3-manifold that is cut along incompressible tori acts on the
Bass–Serre tree.  A vertex has the group of a piece as stabiliser, and the edges at the vertex are
the boundary components of the universal cover of this piece.  If the piece is hyperbolic, they are
its cusps.

See more: standard notion (Wilton and Zalesskii, Distinguishing geometries using finite quotients)
Convention: the cut manifold is closed, so every boundary torus of a piece has edges; an edge at `v` is given by its other end. -/
def IsHyperbolicVertex (G : Type*) {V : Type*} [Group G] [MulAction G V] (T : SimpleGraph V)
    (v : V) : Prop :=
  ∃ (M : FiniteVolumeManifold) (e : stabilizer G v ≃* M.hyperbolicStructure.Γ)
    (c : T.neighborSet v ≃ {p : OnePoint ℂ // IsParabolicFixedPoint M.hyperbolicStructure.Γ p}),
    ∀ (k : stabilizer G v) (a b : T.neighborSet v), k • (a : V) = b ↔
      boundaryAction (e k) (c a) = c b

end Published3.BassSerre
