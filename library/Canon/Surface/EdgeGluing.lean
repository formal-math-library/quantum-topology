/-
Gluing two boundary edges of a punctured bordered surface to each other.
-/
import Canon.Surface.PuncturedBordered
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Maps.Basic

/-!
# Gluing two boundary edges of a surface

A punctured bordered surface can be glued to itself along two of its boundary edges, the
connected components of its boundary.  The glued surface is only determined up to
diffeomorphism, so the operation is recorded here as a property of the projection from the
surface onto the glued surface.  Read backwards, the same property says that the first surface
is the result of cutting the second one open along an ideal arc.

## Main definition

* `Surface.IsEdgeGluing o₀ o a b pr`: the map `pr : S₀ → S` exhibits `S` as the oriented
  punctured bordered surface `S₀` with its boundary edges `a` and `b` glued to each other.
-/

open scoped Manifold ContDiff

universe u

namespace Surface

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold I₀ ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The map `pr : S₀ → S` exhibits the oriented surface `S` as the result of *gluing the boundary
edges `a` and `b`* of the oriented punctured bordered surface `S₀` to each other, compatibly with
the orientations:

* `a` and `b` are two different boundary edges of `S₀`, that is, connected components of its
  boundary;
* `pr` is smooth, and at every point of `S₀`, boundary points included, its differential is a
  linear isomorphism that carries the orientation `o₀` to the orientation `o`;
* `pr` is a quotient map: it is onto and `S` has the quotient topology;
* `pr` maps `a` and `b` injectively onto the same subset of `S`, and two different points of `S₀`
  have the same image only if one of them lies on `a` and the other one on `b`;
* `S₀` is a punctured bordered surface (`Surface.IsPuncturedBordered`): an orientation-preserving
  diffeomorphism carries it onto a punctured bordered surface `S'` charted over the half-plane.

So `S` is `S₀` with each point of `a` identified with one point of `b`, and `S₀` is `S` cut open
along the arc `pr '' a = pr '' b`.  When `S₀` is itself charted over the half-plane, the last
clause says that `S₀` with the orientation `o₀` is a punctured bordered surface.

See more: le-triangular p.13
See more: costantino-le-stated-skein p.17
See more: le-triangular p.2
Convention: the surfaces are manifolds in the sense of Mathlib, each over its own model, and a surface over another model than the half-plane is a punctured bordered surface through an orientation-preserving diffeomorphism onto one over the half-plane; the identification of `a` with `b` is not given beforehand but is read off from `pr`. -/
def IsEdgeGluing (o₀ : Manifold.Orientation I₀ S₀) (o : Manifold.Orientation I S)
    (a b : Set S₀) (pr : S₀ → S) : Prop :=
  (∃ x ∈ I₀.boundary S₀, a = connectedComponentIn (I₀.boundary S₀) x) ∧
  (∃ y ∈ I₀.boundary S₀, b = connectedComponentIn (I₀.boundary S₀) y) ∧
  a ≠ b ∧
  ContMDiff I₀ I ∞ pr ∧ o₀.Preserves o pr ∧ Topology.IsQuotientMap pr ∧
  pr '' a = pr '' b ∧ Set.InjOn pr a ∧ Set.InjOn pr b ∧
  (∀ x y, pr x = pr y → x = y ∨ (x ∈ a ∧ y ∈ b) ∨ (x ∈ b ∧ y ∈ a)) ∧
  ∃ (S' : Type u) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
    (_ : IsManifold (𝓡∂ 2) ∞ S') (o' : Manifold.Orientation (𝓡∂ 2) S')
    (e : S₀ ≃ₘ^∞⟮I₀, 𝓡∂ 2⟯ S'), IsPuncturedBordered o' ∧ o₀.Preserves o' e

end Surface
