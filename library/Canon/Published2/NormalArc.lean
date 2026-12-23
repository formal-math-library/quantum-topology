/-
Normal arcs in triangles, and surfaces that meet a triangle in normal arcs.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval

/-!
# Normal arcs

A surface in a triangulated 3-manifold is brought into normal position by removing the arcs in
which it leaves and re-enters a triangle through the same side.  The arcs that remain are normal:
they join two different sides.

A 2-simplex is the standard one, `stdSimplex ℝ (Fin 3)`, the set of the triples of non-negative
barycentric coordinates of sum one; the side opposite the vertex `i` is given by `x i = 0`.  The
triangle of a triangulation of a space `X` is an embedding `τ` of the standard one into `X`.

## Main definitions

* `Published2.NormalArc.IsNormalArc A`: the subset `A` of the triangle is a normal arc.
* `Published2.NormalArc.MeetsInNormalArcs τ S`: the subset `S` of `X` meets the triangle `τ` in
  normal arcs.
-/

open Set Topology

namespace Published2.NormalArc

/-- The subset `A` of the standard triangle is a **normal arc**: an arc properly embedded in the
triangle whose end points lie in the interiors of two different sides.

So `A` is the image of a topological embedding `γ` of the interval `[0, 1]`; the points of `A` on
the boundary of the triangle, those with a vanishing barycentric coordinate, are the two ends
`γ 0` and `γ 1`; and there are `i ≠ j` such that the `i`-th coordinate is the only one that
vanishes at `γ 0` and the `j`-th is the only one that vanishes at `γ 1`.

See more: standard textbooks
See more: lackenby-algorithms-3-manifold-theory p.11 -/
def IsNormalArc (A : Set (stdSimplex ℝ (Fin 3))) : Prop :=
  ∃ γ : unitInterval → stdSimplex ℝ (Fin 3), IsEmbedding γ ∧ range γ = A ∧
    (∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) ∧
    ∃ i j, i ≠ j ∧ (∀ k, γ 0 k = 0 ↔ k = i) ∧
      ∀ k, γ 1 k = 0 ↔ k = j

/-- The subset `S` of the space `X`, for instance a surface in a 3-manifold, **meets the triangle
`τ` in normal arcs**: the part of the triangle in `S` is the union of finitely many disjoint
normal arcs, possibly none.  The triangle is an embedding `τ` of the standard triangle into `X`,
and the arcs are the connected components of `τ ⁻¹' S`.

See more: lackenby-algorithms-3-manifold-theory p.13
See more: lackenby-algorithms-3-manifold-theory p.11
Convention: the arcs are finitely many, as they are for a compact surface in normal form; no arc is asked for, so a set that misses the triangle meets it in normal arcs. -/
def MeetsInNormalArcs {X : Type*} (τ : stdSimplex ℝ (Fin 3) → X) (S : Set X) : Prop :=
  {A | ∃ x ∈ τ ⁻¹' S, A = connectedComponentIn (τ ⁻¹' S) x}.Finite ∧
    ∀ x ∈ τ ⁻¹' S, IsNormalArc (connectedComponentIn (τ ⁻¹' S) x)

end Published2.NormalArc
