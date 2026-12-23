/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Seifert.BorderedGroup
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.Coprime.Basic

/-!
# Seifert vertices of the tree of a torus decomposition

## Main definition

* `Published3.BassSerre.IsSeifertVertex T v t`: the vertex `v` of the tree `T` belongs to a Seifert
  fibred piece with the regular fibre `t`.
-/

namespace Published3.BassSerre

open MulAction Seifert Seifert.BorderedGroup

/-- The vertex `v` of a tree `T` with an action of the group `G` is a **Seifert vertex** with the
regular fibre `t ∈ G`: its stabiliser is the group of a Seifert fibre space with boundary over a
hyperbolic orbifold, `t` is the class of a regular fibre, and the stabiliser permutes the edges at
`v` in the same way as the cosets of the subgroups of the boundary tori.

The fundamental group of a closed 3-manifold that is cut along incompressible tori acts on the
Bass–Serre tree.  A vertex has the group of a piece as stabiliser, and the edges at the vertex are
the boundary components of the universal cover of this piece.

See more: standard notion (Wilton and Zalesskii, Profinite properties of graph manifolds)
Convention: the cut manifold is closed, so every boundary torus of a piece has edges; an edge at `v` is given by its other end; the base is hyperbolic, so the twisted interval bundle over the Klein bottle is no such piece. -/
def IsSeifertVertex {G V : Type*} [Group G] [MulAction G V] (T : SimpleGraph V) (v : V) (t : G) :
    Prop :=
  ∃ (orientable : Bool) (g n r : ℕ) (p : Fin r → ℕ × ℤ)
    (e : stabilizer G v ≃* BorderedGroup orientable g n p)
    (c : T.neighborSet v ≃ Σ j : Fin n, BorderedGroup orientable g n p ⧸ boundarySubgroup j),
    n ≠ 0 ∧ (orientable = false → g ≠ 0) ∧ IsHyperbolicOrbifold orientable g n (fun i => (p i).1) ∧
      (∀ i, (p i).1.AtLeastTwo ∧ IsCoprime ((p i).1 : ℤ) (p i).2) ∧ e.symm fibre = t ∧
      ∀ (k : stabilizer G v) (a b : T.neighborSet v), k • (a : V) = b ↔ e k • c a = c b

end Published3.BassSerre
