/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Convex polyhedra in the Klein model of hyperbolic space

The points of hyperbolic space in the Klein model are the points of the open unit ball of a
Euclidean space, and its planes are the intersections of the ball with Euclidean planes.  A pair
`(a, c)` of a vector and a real number stands for the half-space `{x | ⟪a, x⟫ ≤ c}`, which is
bounded by the plane `{x | ⟪a, x⟫ = c}`.

## Main definitions

* `Published3.KleinModel.polyhedron A`: the intersection of the half-spaces in `A`.
* `Published3.KleinModel.IsPolyhedron A`: this intersection is a convex polyhedron, cut out by a
  locally finite set of half-spaces.
* `Published3.KleinModel.HasCompactFaces A`: moreover its proper faces are compact.
-/

namespace Published3.KleinModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **intersection of half-spaces** of hyperbolic space in the Klein model: the points of the
open unit ball with `⟪a, x⟫ ≤ c` for every pair `(a, c)` in `A`.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Egorov and Vesnin, The minimal covolume right-angled Coxeter group in hyperbolic 3-space,
arXiv:2509.09261 -/
def polyhedron (A : Set (E × ℝ)) : Set E :=
  {x | ‖x‖ < 1 ∧ ∀ q ∈ A, inner ℝ q.1 x ≤ q.2}

/-- The half-spaces in `A` cut a **convex polyhedron** out of hyperbolic space: their intersection
is not empty, each of them is bounded by a plane of hyperbolic space, and every ball of radius
less than one about the centre of the model meets only finitely many of these planes.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Egorov and Vesnin, The minimal covolume right-angled Coxeter group in hyperbolic 3-space,
arXiv:2509.09261
Convention: the polyhedron is given by half-spaces, not all of which need to contribute a side. The pairs `(a, c)` are counted, so only finitely many of them may stand for one half-space. -/
structure IsPolyhedron (A : Set (E × ℝ)) : Prop where
  /-- The polyhedron has a point. -/
  nonempty : (polyhedron A).Nonempty
  /-- The vector of a half-space is not zero. -/
  ne_zero : ∀ q ∈ A, q.1 ≠ 0
  /-- The plane that bounds a half-space meets the open unit ball. -/
  meets_ball : ∀ q ∈ A, ∃ x, ‖x‖ < 1 ∧ inner ℝ q.1 x = q.2
  /-- Only finitely many of the planes meet a smaller ball. -/
  finite_meets : ∀ r < 1, {q ∈ A | ∃ x, ‖x‖ ≤ r ∧ inner ℝ q.1 x = q.2}.Finite

/-- The half-spaces in `A` cut a convex polyhedron out of hyperbolic space whose **proper faces are
compact**: the part of the polyhedron on a bounding plane is compact, unless it is the whole
polyhedron.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Egorov and Vesnin, The minimal covolume right-angled Coxeter group in hyperbolic 3-space,
arXiv:2509.09261
Convention: the condition is also asked of half-spaces that contribute no side. Their planes meet the polyhedron in a face of one of its sides, or not at all. -/
structure HasCompactFaces (A : Set (E × ℝ)) : Prop extends IsPolyhedron A where
  /-- A face that is not the whole polyhedron is compact. -/
  isCompact_face : ∀ q ∈ A, (∃ x ∈ polyhedron A, inner ℝ q.1 x ≠ q.2) →
    IsCompact {x ∈ polyhedron A | inner ℝ q.1 x = q.2}

end Published3.KleinModel
