/-
Surfaces glued from finitely many pieces along pairs of boundary edges.
-/
import Canon.Surface.PuncturedBordered
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic

/-!
# Surfaces glued from pieces

A punctured bordered surface is often given by finitely many smaller ones, its pieces, some of whose
boundary edges are glued in pairs: ideal triangles, for instance, when the surface has an ideal
triangulation.  Read backwards, the surface is cut into the pieces along finitely many disjoint
ideal arcs in its interior, the images of the glued edges.

The glued surface is determined up to diffeomorphism only.  As for the gluing of a single pair of
edges, `Surface.IsEdgeGluing`, the gluing is therefore recorded as a property of the projection from
the disjoint union of the pieces onto the glued surface.

## Main definition

* `Published2.SurfaceGluing.IsGluing oP o a b pr`: the map `pr` exhibits the surface as its pieces
  with the boundary edges `a k` and `b k` glued to each other, for each `k`.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceGluing

universe u

variable {ι κ : Type*} {P : ι → Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The map `pr` exhibits the oriented surface `S` as the result of **gluing the pieces `P i` along
the pairs of boundary edges `a k`, `b k`**, compatibly with the orientations.  The pieces are
finitely many punctured bordered surfaces with orientations `oP i`, and `pr` is a map from their
disjoint union to `S`.  Each edge belongs to one pair at most, both edges of a pair may lie on one
piece, and the other edges of the pieces become edges of `S`.

Read backwards, the pieces are the result of cutting `S` along the disjoint arcs
`pr '' a k = pr '' b k`.

See more: le-triangular p.2
See more: costantino-le-stated-skein p.17
See more: korinman-stated-skein-survey p.3
Convention: the identification of `a k` with `b k` is not given beforehand but read off from `pr`; the pieces are charted over the half-plane, and the glued surface, which may have no boundary, over any model. -/
structure IsGluing (oP : ∀ i, Manifold.Orientation (𝓡∂ 2) (P i)) (o : Manifold.Orientation I S)
    (a b : κ → Set (Σ i, P i)) (pr : (Σ i, P i) → S) : Prop where
  /-- There are finitely many pieces. -/
  finite_pieces : Finite ι
  /-- Every piece is a punctured bordered surface. -/
  isPuncturedBordered : ∀ i, Surface.IsPuncturedBordered (oP i)
  /-- The set `a k` is a boundary edge, a component of the boundary, of one of the pieces. -/
  left_edge : ∀ k, ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
    a k = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x
  /-- The set `b k` is a boundary edge of one of the pieces. -/
  right_edge : ∀ k, ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (P i),
    b k = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (P i)) x
  /-- No edge is glued twice, or to itself. -/
  injective : Function.Injective (Sum.elim a b)
  /-- The projection is smooth on every piece. -/
  contMDiff : ∀ i, ContMDiff (𝓡∂ 2) I ∞ fun x : P i => pr ⟨i, x⟩
  /-- At every point of a piece, the differential of the projection is an isomorphism that preserves
  the orientation. -/
  preserves : ∀ i, (oP i).Preserves o fun x => pr ⟨i, x⟩
  /-- The projection is onto, and the glued surface has the quotient topology. -/
  isQuotientMap : Topology.IsQuotientMap pr
  /-- The two edges of a pair have the same image. -/
  image_eq : ∀ k, pr '' a k = pr '' b k
  /-- Two different points are identified only if they lie on the two edges of a pair. -/
  eq_or_mem : ∀ x y, pr x = pr y → x = y ∨ ∃ k, (x ∈ a k ∧ y ∈ b k) ∨ (x ∈ b k ∧ y ∈ a k)

end Published2.SurfaceGluing
