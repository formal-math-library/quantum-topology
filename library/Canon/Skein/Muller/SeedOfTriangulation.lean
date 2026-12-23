/-
The quantum seed of a triangulation of a marked surface with numbered arcs, its toric frame given
on every exponent by the Laurent monomial in the arcs.
-/
import Canon.Skein.Muller.Cluster

/-!
# The quantum seed of a triangulation with numbered arcs

Let `T` be a triangulation of a marked surface whose arcs are numbered `0, ..., N - 1`, and let
`φ` make a division ring `K` a skew field of fractions of the skein algebra of the marked
surface.  The quantum seed of the triangulation is a triple `(B, Λ, M)` in `K`.

* The exchangeable indices are the arcs that are not boundary arcs.
* `B` is the skew-adjacency matrix of the triangulation composed with the inclusion of the
  exchangeable coordinates: its columns at the exchangeable indices.
* `Λ` is the orientation matrix of the triangulation.
* `M` sends an integer vector `α` to the Laurent monomial with exponent `α` in the classes
  `x₀, ..., x_{N-1}` of the arcs,
  `v ^ (-∑ i < j, Λ i j * αᵢ * αⱼ) • (x₀ ^ α₀ * ⋯ * x_{N-1} ^ α_{N-1})`, where `v = q ^ (1 / 2)`.

The seed of a triangulation whose arcs are not numbered is
`Skein.MullerSkein.IsTriangulationSeed`, which gives the toric frame on the basis vectors only;
for numbered arcs the two notions agree.

## Main definitions

* `Skein.MullerSkein.IsQuantumSeedOfTriangulation o v T φ Sd`: the quantum seed `Sd` is the
  quantum seed of the triangulation `T` with numbered arcs, in the skew field of fractions `φ`
  of the skein algebra.
-/

open scoped Manifold ContDiff

/-- The Laurent monomial with exponent `α` in a family `y` of elements of a division ring,
normalised by an integer matrix `Λ` and a unit `v` of the ground ring:
`v ^ (-∑ i < j, Λ i j * αᵢ * αⱼ) • (y₀ ^ α₀ * y₁ ^ α₁ * ⋯ * y_{N-1} ^ α_{N-1})`, the powers
multiplied in the order of the indices. -/
def Skein.MullerSkein.IsQuantumSeedOfTriangulation.laurentMonomial {k : Type*} [CommRing k]
    (v : kˣ) {K : Type*} [DivisionRing K] [Algebra k K] {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℤ)
    (y : Fin N → K) (α : Fin N → ℤ) : K :=
  (v ^ (-∑ i, ∑ j, if i < j then Λ i j * α i * α j else 0)) •
    (List.ofFn fun i => y i ^ α i).prod

/-- The quantum seed `Sd` is the triple that the ideal triangulation `T` with numbered edges and
the family `y` prescribe: the exchangeable indices are the edges of `T` that are not boundary
edges; the exchange matrix is the skew-adjacency matrix of `T` composed with the inclusion of
the exchangeable coordinates, its columns at the exchangeable indices; the compatibility matrix
is the orientation matrix of `T`; and the toric frame sends every integer vector `α` to the
Laurent monomial with exponent `α` in the family `y`, normalised by the orientation matrix. -/
def Skein.MullerSkein.IsQuantumSeedOfTriangulation.IsTriple {k : Type*} [CommRing k] {v : kˣ}
    {K : Type*} [DivisionRing K] [Algebra k K] {S : Type*} [TopologicalSpace S] {F : Type*}
    [Fintype F] {N : ℕ} {ex : Finset (Fin N)} (Sd : Cluster.QuantumSeed v K ex)
    (T : Surface.IdealTriangulation S F (Fin N)) (y : Fin N → K) : Prop :=
  (∀ e, e ∈ ex ↔ ¬ T.IsBoundaryEdge e) ∧
  Sd.B = T.skewAdjacency.submatrix id Subtype.val ∧
  Sd.Λ = T.orientationMatrix ∧
  ∀ α, Sd.M α =
    Skein.MullerSkein.IsQuantumSeedOfTriangulation.laurentMonomial v T.orientationMatrix y α

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type*} [Fintype F] {N : ℕ} {R : Type*} [CommRing R]
  {K : Type*} [DivisionRing K] [Algebra R K] {ex : Finset (Fin N)}

/-- The quantum seed `Sd` in the division ring `K` is the *quantum seed of the triangulation* `T`
of the marked surface `(S, Uᶜ)`, whose arcs are numbered `0, ..., N - 1`: `T` is a triangulation
of the marked surface; the map `φ` makes `K` a skew field of fractions of the skein algebra of
the marked surface, at `q = v ^ 2`; the exchangeable indices are the arcs that are not boundary
arcs; the exchange matrix is `Q ∘ ι`, the skew-adjacency matrix `Q` of `T` composed with the
inclusion `ι` of the exchangeable coordinates, with the arcs as rows and the exchangeable arcs
as columns; the compatibility matrix is the orientation matrix `Λ` of `T`; every arc has a class
in the skein algebra; and the toric frame sends each `α` in `ℤ ^ N` to the Laurent monomial with
exponent `α` in the classes of the arcs,
`v ^ (-∑ i < j, Λ i j * αᵢ * αⱼ) • (x₀ ^ α₀ * ⋯ * x_{N-1} ^ α_{N-1})` in `K`, whichever classes
`xᵢ` of the arcs are taken.

The normalised product is Muller's formula for the monomials of a triangulation, the classes of
the multicurves made of parallel copies of its arcs, read for integer exponents: the monomial of
a difference `β' - β` is then `v ^ Λ(β, β')` times the inverse of the monomial of `β` times the
monomial of `β'`.  That such a triple is a quantum seed is Muller's Proposition 7.8; here the
notion is a property of a quantum seed, which at most one seed has.

See more: karuo-korinman-semi-weight p.34
See more: karuo-korinman-semi-weight p.34
See more: muller-skein-cluster-marked-surfaces p.30
Convention: the arcs are numbered from 0; `v` is `q ^ (1 / 2)`; the Laurent monomial is given by its normalised ordered product; matrices with Muller's signs, as in `Surface.IdealTriangulation`; the frame takes every class of an arc to one element: no class is chosen. -/
def IsQuantumSeedOfTriangulation (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F (Fin N))
    (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K) (Sd : Cluster.QuantumSeed v K ex) :
    Prop :=
  IsTriangulation o T ∧ IsSkewFieldOfFractions φ.toRingHom ∧
    (∀ e, ∃ x, IsEdgeClass o v T e x) ∧
    ∀ x : Fin N → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2),
      (∀ e, IsEdgeClass o v T e (x e)) →
        IsQuantumSeedOfTriangulation.IsTriple Sd T fun e => φ (x e)

end Skein.MullerSkein
