/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Simple and special polyhedra

A simple polyhedron is a compact space that looks near each point like a disc, like three half
discs meeting along an interval, or like the cone on the edges of a tetrahedron.  It is special
when its regions are open discs and the edges of its singular graph are open intervals.  Special
polyhedra are the spines that are dual to triangulations of 3-manifolds.

## Main definitions

* `SpineModel.disc`, `SpineModel.tripleLine`, `SpineModel.vertexCone`: the three local models,
  each centred at `0`.
* `IsSimpleSpine`: nonempty compact spaces locally of these forms.
* `spineSingularSet`, `spineVertices`: the points off the disc model, and the cone points.
* `IsSpecialPolyhedron`: simple polyhedra whose strata are cells.
-/

noncomputable section

open Topology

universe u

namespace SpineModel

/-- The ends of the three wings of the triple line model, in the plane of the last two
coordinates, and of sum `0`. -/
def wingEnd : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![0, -1, -1]]

/-- The vertices of a regular tetrahedron with barycentre `0`. -/
def tetrahedronCorner : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The model of a surface point: a square, which is a closed disc, centred at `0`. -/
def disc : Set (Fin 3 → ℝ) :=
  {x | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1}

/-- The model of a point of a triple line: the product of the interval `[-1, 1]` with the cone
over three points, centred at `0`. -/
def tripleLine : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, ∃ k : Fin 3, ∃ s : ℝ, |t| ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x = t • ![1, 0, 0] + s • wingEnd k}

/-- The model of a vertex: the cone from `0` over the six edges of a tetrahedron. -/
def vertexCone : Set (Fin 3 → ℝ) :=
  ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
    convexHull ℝ {0, tetrahedronCorner i, tetrahedronCorner j}

end SpineModel

variable (X : Type u) [TopologicalSpace X]

/-- The point `x` is modelled on the centre of `m`: it has a closed neighbourhood with a
homeomorphism onto `m` that sends `x` to `0`. -/
def IsSpinePointOfKind (m : Set (Fin 3 → ℝ)) (x : X) : Prop :=
  ∃ N : Set X, N ∈ 𝓝 x ∧ IsClosed N ∧
    ∃ h : N ≃ₜ m, ∃ hx : x ∈ N, (h ⟨x, hx⟩ : Fin 3 → ℝ) = 0

/-- A simple polyhedron: a nonempty compact Hausdorff space in which every point has a closed
neighbourhood homeomorphic to one of the three models, the point going to the centre of the model.

Convention: the polyhedron enters through its topology, as a compact Hausdorff space; it is nonempty, the source's being 2-dimensional.

See more: rst-traversing-three-manifold p.17 -/
def IsSimpleSpine : Prop :=
  Nonempty X ∧ CompactSpace X ∧ T2Space X ∧ ∀ x : X, IsSpinePointOfKind X SpineModel.disc x ∨
    IsSpinePointOfKind X SpineModel.tripleLine x ∨ IsSpinePointOfKind X SpineModel.vertexCone x

/-- The vertices of a simple polyhedron: the points of the third kind, the cone points over the
edges of a tetrahedron.

See more: rst-traversing-three-manifold p.17 -/
def spineVertices : Set X :=
  {x | IsSpinePointOfKind X SpineModel.vertexCone x}

/-- The singular set of a simple polyhedron: the points of the triple lines and the vertices.

See more: rst-traversing-three-manifold p.17 -/
def spineSingularSet : Set X :=
  {x | IsSpinePointOfKind X SpineModel.tripleLine x ∨ IsSpinePointOfKind X SpineModel.vertexCone x}

/-- A special polyhedron: a simple polyhedron in which every connected component of the complement
of the singular set is an open 2-cell and every connected component of the singular set without
the vertices is an open 1-cell.

See more: rst-traversing-three-manifold p.17 -/
def IsSpecialPolyhedron : Prop :=
  IsSimpleSpine X ∧
    (∀ x ∈ (spineSingularSet X)ᶜ,
      Nonempty (connectedComponentIn (spineSingularSet X)ᶜ x ≃ₜ EuclideanSpace ℝ (Fin 2))) ∧
    ∀ x ∈ spineSingularSet X \ spineVertices X,
      Nonempty (connectedComponentIn (spineSingularSet X \ spineVertices X) x ≃ₜ ℝ)
