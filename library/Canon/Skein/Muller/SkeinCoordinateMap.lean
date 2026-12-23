/-
The skein coordinate map of the skein algebra of a triangulated marked surface.
-/
import Canon.Skein.Muller.Cluster
import Canon.Skein.QuantumTorus
import Canon.Surface.IdealTriangulation.VertexMatrix
import Canon.Lemmas.Cluster.TorusModel

/-!
# The skein coordinate map

Let `Δ` be a triangulation of a marked surface whose marked points lie on the boundary.  In the
skein algebra of the marked surface the classes of the edges of `Δ` commute up to powers of
`q`, by the vertex matrix of `Δ`, and the quantum torus `X(Δ)` has one invertible generator for
every edge, with the same relations.  The skein coordinate map is the injective algebra map
from the skein algebra to `X(Δ)` that sends the class of every edge to the generator of that
edge.

## Main definitions

* `Skein.MullerSkein.IsSkeinCoordinateMap.IsEmbeddingOf v T x ϕ`: the algebra map `ϕ` into the
  quantum torus of the vertex matrix of `T` is injective and sends the element `x e` to the
  generator of the edge `e`, for every edge.
* `Skein.MullerSkein.IsSkeinCoordinateMap o v T ϕ`: the map `ϕ` is the skein coordinate map of
  the skein algebra of the marked surface with the triangulation `T`.
-/

open scoped Manifold ContDiff

namespace Skein.MullerSkein

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E] {R : Type*} [CommRing R]

/-- The algebra map `ϕ`, from an algebra `A` with an element `x e` for every edge `e` of the
ideal triangulation `T`, to the quantum torus of the vertex matrix `P` of `T` at the unit `v`,
*embeds `A` with the elements `x e` as the generators*: it is injective, and it sends `x e` to
the generator of the edge `e`, the basis vector of the weight that is `1` at `e` and `0` at the
other edges.

The quantum torus is the algebra with an invertible generator `X a` for every edge `a` and the
relations `X a * X b = q ^ P a b • (X b * X a)`, where `q = v ^ 2`. -/
def IsSkeinCoordinateMap.IsEmbeddingOf {X : Type*} [TopologicalSpace X] {A : Type*} [Ring A]
    [Algebra R A] (v : Rˣ) (T : Surface.IdealTriangulation X F E) (x : E → A)
    (ϕ : A →ₐ[R] Skein.QuantumTorus R v (Cluster.TorusModel.form T.vertexMatrix)) : Prop :=
  Function.Injective ϕ ∧
    ∀ e, ϕ (x e) =
      Skein.QuantumTorus.e v (Cluster.TorusModel.form T.vertexMatrix) (Pi.single e 1)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The algebra map `ϕ` is the *skein coordinate map* of the skein algebra of the marked surface
`(S, Uᶜ)`, at the parameter `q = v ^ 2`, attached to the triangulation `T`: `T` is a
triangulation of the marked surface, every edge of `T` has a class in the skein algebra, and `ϕ`
is an injective algebra map from the skein algebra to the quantum torus `X(Δ)` of the vertex
matrix of `T` that sends the class of every edge of `T`, whichever arc represents it, to the
generator of that edge.

The quantum torus `X(Δ)` has an invertible generator `X a` for every edge `a` of `T`, boundary
edges included, and the relations `X a * X b = q ^ P a b • (X b * X a)` for the vertex matrix
`P`; as the map is injective, the classes of the edges satisfy the same relations in the skein
algebra, and the skein algebra contains the monomials of `X(Δ)` without negative exponents.
That a triangulation has a skein coordinate map, and only one, is a theorem of Muller and Lê,
which rests on the structure of the skein algebra; the notion is a relation and asserts neither.

See more: le-quantum-teichmuller-trace-map p.12
See more: le-quantum-teichmuller-trace-map p.11; le-quantum-teichmuller-trace-map p.12 ; le-quantum-teichmuller-trace-map p.11
Convention: the ground ring is any commutative ring with a unit `v` in the place of `q ^ (1 / 2)`; `X(Δ)` is the quantum torus of the vertex matrix at `v`, the generator of an edge its basis vector of that edge; the map is a relation: that it exists and is unique is a theorem, no part of the definition. -/
def IsSkeinCoordinateMap (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)
    (ϕ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R]
      Skein.QuantumTorus R v (Cluster.TorusModel.form T.vertexMatrix)) : Prop :=
  IsTriangulation o T ∧ (∀ e, ∃ x, IsEdgeClass o v T e x) ∧
    ∀ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2),
      (∀ e, IsEdgeClass o v T e (x e)) → IsSkeinCoordinateMap.IsEmbeddingOf v T x ϕ

end Skein.MullerSkein
