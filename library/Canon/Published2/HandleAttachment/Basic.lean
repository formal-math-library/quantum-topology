/-
Attaching handles to a space.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Attaching handles

A `k`-handle of dimension `n` is the product `D^k × D^(n-k)` of two balls. It is attached to a space
along its attaching region `S^(k-1) × D^(n-k)`. The remaining part `D^k × S^(n-k-1)` of its boundary
then takes the place of the attaching region in the boundary of the space.

## Main definitions

* `Published2.HandleAttachment.IsAttachment φ b η N`: the maps `b` and `η i` exhibit a space as the
  result of attaching handles along the maps `φ i` to the boundary `N`.
* `Published2.HandleAttachment.newBoundary φ b η N`: the boundary after attaching the handles.
-/

open Metric Set Topology

namespace Published2.HandleAttachment

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {B X : Type*} {n : ℕ}

/-- The maps `b` and `η i` exhibit the space `X` as the result of **attaching `n` handles**
`D^k × D^m` to the space `B` with the boundary `N`. The attaching regions `S^(k-1) × D^m` are mapped
to `N` by the maps `φ i`. The space `X` is the union of a closed copy of `B` and of closed copies of
the handles, which are disjoint from each other and meet `B` in their attaching regions only, and
there they are glued to `B` by `φ i`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: barenz-barrett-dichromatic-state-sum p.18 ; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, Section 1.7.5; Bärenz–Barrett, Dichromatic state sum models for four-manifolds
from pivotal functors, arXiv:1601.03580; Benedetti, Lectures on Differential Topology,
arXiv:1907.10297
Convention: the balls `D^k` and `D^m` are the closed unit balls of normed spaces `V` and `W`, for the sources `ℝ^k` and `ℝ^m`; the space `B` and its subset `N` may be any ones, for the sources `B` is a manifold and `N` is its boundary. -/
structure IsAttachment [TopologicalSpace B] [TopologicalSpace X]
    (φ : Fin n → sphere (0 : V) 1 × closedBall (0 : W) 1 → B) (b : B → X)
    (η : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X) (N : Set B) : Prop where
  /-- The space `B` is embedded as a closed subspace. -/
  isClosedEmbedding_base : IsClosedEmbedding b
  /-- The handles are embedded as closed subspaces. -/
  isClosedEmbedding_handle : ∀ i, IsClosedEmbedding (η i)
  /-- The attaching regions are mapped to the boundary. -/
  mem_boundary : ∀ i p, φ i p ∈ N
  /-- The attaching regions are glued to `B` by the maps `φ i`. -/
  glue : ∀ (i : Fin n) (x : sphere (0 : V) 1) (y : closedBall (0 : W) 1),
    η i (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ i (x, y))
  /-- The handles meet `B` in their attaching regions only. -/
  norm_eq_one : ∀ i p z, η i p = b z → ‖(p.1 : V)‖ = 1
  /-- The handles are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (η i)) (range (η j))
  /-- The space `B` and the handles cover `X`. -/
  union : range b ∪ ⋃ i, range (η i) = univ

/-- The **boundary after attaching handles** to a space with boundary `N`: the part of `N` outside
the interiors `φ i (S^(k-1) × int D^m)` of the attaching regions, together with the parts
`D^k × S^(m-1)` of the handles.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: barenz-barrett-dichromatic-state-sum p.18 ; Friedl, Algebraic topology I-VI, Proposition
103.1(3)
Convention: the boundary is given as a subset of the space. -/
def newBoundary (φ : Fin n → sphere (0 : V) 1 × closedBall (0 : W) 1 → B) (b : B → X)
    (η : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X) (N : Set B) : Set X :=
  b '' (N \ ⋃ i, φ i '' {p | ‖(p.2 : W)‖ < 1}) ∪ ⋃ i, η i '' {p | ‖(p.2 : W)‖ = 1}

end Published2.HandleAttachment
