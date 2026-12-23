/-
Surfaces in a triangulated 3-manifold: their weight, and surfaces in normal position.
-/
import Canon.Manifold3.EssentialDisc
import Canon.Published2.NormalArc
import Canon.Published2.SimplicialSkeleton
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Data.Set.Card

/-!
# Surfaces in normal position

Kneser and Haken simplify a surface in a triangulated 3-manifold until it meets every tetrahedron in
discs and every triangle in arcs that join different sides.  What they reduce on the way is the
weight of the surface, the number of its points on the edges.

The tetrahedra and triangles of a triangulation enter through their characteristic maps, which
describe them by barycentric coordinates.

## Main definitions

* `Published2.NormalPosition.weight T S`: the weight of the surface `S` for the triangulation `T`.
* `Published2.NormalPosition.MeetsInDiscs τ S`: the surface `S` meets the tetrahedron `τ` in discs.
* `Published2.NormalPosition.IsCharacteristicMap T τ`: the map `τ` of the standard simplex is a
  simplex of the triangulation `T`.
* `Published2.NormalPosition.IsInNormalPosition T S`: the surface `S` is in normal position.
-/

namespace Published2.NormalPosition

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **weight** of the surface `S` in the 3-manifold `X` with the triangulation `T`: the number
of points in which `S` meets the 1-skeleton of `T`, the union of the vertices and edges.

See more: lackenby-polynomial-reidemeister p.23
See more: lackenby-algorithms-3-manifold-theory p.12
See more: schleimer-sphere-recognition-lies p.11
Convention: the number is infinite if there are infinitely many points, which happens for no compact surface in general position; `S` may be any subset. -/
noncomputable def weight (T : SpaceTriangulation X E) (S : Set X) : ℕ∞ :=
  {p ∈ S | (T.homeo.symm p).1 ∈ SimplicialSkeleton.skeleton T.complex 1}.encard

/-- The surface `S` in the 3-manifold `X` **meets the tetrahedron `τ` in discs**: the part of `S` in
the tetrahedron is the union of finitely many disjoint discs, possibly none, each properly embedded
in the tetrahedron.  The tetrahedron is an embedding `τ` of the standard one into `X`, and the discs
are the connected components of `τ ⁻¹' S`.

See more: lackenby-algorithms-3-manifold-theory p.12
Convention: the discs are finitely many, as they are for a compact surface; none is asked for, so a set that misses the tetrahedron meets it in discs. -/
def MeetsInDiscs {X : Type*} (τ : stdSimplex ℝ (Fin 4) → X) (S : Set X) : Prop :=
  {D | ∃ x ∈ τ ⁻¹' S, D = connectedComponentIn (τ ⁻¹' S) x}.Finite ∧
    ∀ x ∈ τ ⁻¹' S, Manifold3.IsProperDisc (connectedComponentIn (τ ⁻¹' S) x)

/-- The map `τ` from the standard `n`-simplex to the space `X` is the **characteristic map** of an
`n`-simplex of the triangulation `T`: for an order `v 0, …, v n` of the vertices of the simplex, the
point with the barycentric coordinates `x` goes to the point of `X` at `∑ i, x i • v i`.

See more: standard textbooks
Convention: the vertices of the triangulation are not ordered, so a simplex has one characteristic map for each order of its vertices. -/
def IsCharacteristicMap (T : SpaceTriangulation X E) {n : ℕ}
    (τ : stdSimplex ℝ (Fin (n + 1)) → X) : Prop :=
  ∃ v : Fin (n + 1) ↪ E, Finset.univ.map v ∈ T.complex.faces ∧
    ∀ x, (T.homeo.symm (τ x)).1 = ∑ i, x i • v i

/-- The surface `S` in the 3-manifold `X` is in **normal position** for the triangulation `T`: it
meets every tetrahedron in discs, and every triangle in normal arcs, which join different sides.

Original citation: Kneser, Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten.
See more: standard notion (King, The size of triangulations supporting a given link, arXiv:math/0007032,
Definition 2 (after Kneser, 1929); Lackenby, Algorithms in 3-manifold theory, arXiv:2002.02179,
Definition 5.3; Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 9.2.8)
Convention: this is Kneser's condition, which is weaker than Haken's for a normal surface: a disc may meet an edge more than once, as an octagon does. -/
def IsInNormalPosition (T : SpaceTriangulation X E) (S : Set X) : Prop :=
  (∀ τ : stdSimplex ℝ (Fin 4) → X, IsCharacteristicMap T τ → MeetsInDiscs τ S) ∧
    ∀ τ : stdSimplex ℝ (Fin 3) → X, IsCharacteristicMap T τ → NormalArc.MeetsInNormalArcs τ S

end Published2.NormalPosition
