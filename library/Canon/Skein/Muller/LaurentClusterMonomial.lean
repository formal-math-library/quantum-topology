/-
Laurent cluster monomials of a triangulation of a marked surface.
-/
import Canon.Skein.Muller.Cluster

/-!
# Laurent cluster monomials of a triangulation

Let `Δ` be a triangulation of a marked surface, with arcs indexed by `E`, and let `Λ` be its
orientation matrix, extended to the bilinear form `Λ(α, β) = ∑ Λ i j * α i * β j` on `E → ℤ`.
The cluster monomials `[Δ^β]`, for `β : E → ℕ`, are elements of the skein algebra of the marked
surface: `[Δ^0] = 1`, the monomial of a basis vector is the class of the arc, and
`[Δ^a] * [Δ^b] = q ^ (Λ(a, b) / 2) [Δ^(a + b)]` (Muller, Proposition 6.4).  They become
invertible in the localisation of the skein algebra at the monomials, and for an integer
exponent `α = β' - β`, with `β, β' : E → ℕ`, the Laurent cluster monomial is

`[Δ^α] = q ^ (Λ(β, β') / 2) [Δ^β]⁻¹ [Δ^β']`.

Here the localisation is read inside a skew field of fractions of the skein algebra, and
`v` is a square root of `q`.

## Main definitions

* `Skein.MullerSkein.IsLaurentClusterMonomial o v T φ α y`: the element `y` of the skew field of
  fractions `φ` of the skein algebra is the Laurent cluster monomial `[Δ^α]` of the
  triangulation `T`.
-/

open scoped Manifold ContDiff

/-- The element `y` of the division ring `K` is a *Laurent monomial of exponent* `α` in the
family `x` of elements of the algebra `A`, for the integer matrix `Λ` and the map
`φ : A →ₐ[R] K`.  There is a family `m` of elements of `A` indexed by the exponents
`a : E → ℕ`, the monomials `[x^a]`, such that `m 0 = 1`, the monomial of a basis vector is
`m (Pi.single e 1) = x e`, and `m a * m b = v ^ Λ(a, b) • m (a + b)` for all `a` and `b`, where
`Λ(a, b) = ∑ i j, a i * Λ i j * b j`; and there are `β, β' : E → ℕ` with `α = β' - β` and

`y = v ^ Λ(β, β') • (φ (m β))⁻¹ * φ (m β')`. -/
def Skein.MullerSkein.IsLaurentClusterMonomial.IsLaurentMonomial {R A K E : Type*} [CommRing R]
    [Ring A] [Algebra R A] [DivisionRing K] [Algebra R K] [Fintype E] [DecidableEq E] (v : Rˣ)
    (Λ : Matrix E E ℤ) (φ : A →ₐ[R] K) (x : E → A) (α : E → ℤ) (y : K) : Prop :=
  ∃ m : (E → ℕ) → A, m 0 = 1 ∧ (∀ e, m (Pi.single e 1) = x e) ∧
    (∀ a b : E → ℕ, m a * m b =
      (v ^ ((fun e => (a e : ℤ)) ⬝ᵥ Λ.mulVec fun e => (b e : ℤ))) • m (a + b)) ∧
    ∃ β β' : E → ℕ, (∀ e, α e = (β' e : ℤ) - (β e : ℤ)) ∧
      y = (v ^ ((fun e => (β e : ℤ)) ⬝ᵥ Λ.mulVec fun e => (β' e : ℤ))) •
        ((φ (m β))⁻¹ * φ (m β'))

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E] {R : Type*}
  [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]

/-- The element `y` of the division ring `K` is the *Laurent cluster monomial* `[Δ^α]`, of
exponent `α : E → ℤ`, of the triangulation `T` of the marked surface `(S, Uᶜ)`, at the parameter
`q = v ^ 2`: `T` is a triangulation of the marked surface, with edges indexed by `E`; the map
`φ` makes `K` a skew field of fractions of the skein algebra of the marked surface; every edge
of `T` has a class in the skein algebra; and, whichever classes `x e` of the edges are taken,

`y = v ^ Λ(β, β') • (φ [Δ^β])⁻¹ * φ [Δ^β']`

for some `β, β' : E → ℕ` with `α = β' - β`.  Here `Λ` is the orientation matrix of `T`, with
`Λ(β, β') = ∑ i j, β i * Λ i j * β' j`, and the cluster monomials `[Δ^a]`, for `a : E → ℕ`, are
a family of elements of the skein algebra with `[Δ^0] = 1`, with the class `x e` as the monomial
of the basis vector of `e`, and with `[Δ^a] * [Δ^b] = v ^ Λ(a, b) • [Δ^(a + b)]`.

In the source the cluster monomial `[Δ^a]` is the class of the multicurve with `a e` parallel
copies of each arc `e`; the three conditions are its Proposition 6.4, and a family is
determined by them.

See more: muller-skein-cluster-marked-surfaces p.26
See more: muller-skein-cluster-marked-surfaces p.26
Convention: the Ore localisation at the monomials is read inside a skew field of fractions `φ` of the skein algebra, as in `IsLocalizedAlgebra`; `v` is `q ^ (1/2)`; the cluster monomials `Δ^a` are taken as the family with value `1` at `a = 0`, the edge classes and the multiplication rule of Muller 6.4. -/
def IsLaurentClusterMonomial (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)
    (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K) (α : E → ℤ) (y : K) : Prop :=
  IsTriangulation o T ∧ IsSkewFieldOfFractions φ.toRingHom ∧
    (∀ e, ∃ x, IsEdgeClass o v T e x) ∧
    ∀ x : E → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2), (∀ e, IsEdgeClass o v T e (x e)) →
      IsLaurentClusterMonomial.IsLaurentMonomial v T.orientationMatrix φ x α y

end Skein.MullerSkein
