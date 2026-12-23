/-
Quantum bracelets of the localized skein algebra of a triangulated marked surface.
-/
import Canon.Skein.Muller.Cluster
import Canon.Skein.Muller.QuantumBracelet
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Bracelets of the localized skein algebra

In the localized skein algebra of a triangulated marked surface the classes of the boundary
arcs are invertible.  The quantum bracelets of Thurston, the elements of the skein algebra that
belong to the integer laminations, in which a loop of weight `a` enters through the Chebyshev
polynomial `T_a` of its class, extend to the localized skein algebra: there the boundary arcs
carry integer weights of any sign (Mandel and Qin).  Such an element is the product of the
class of Muller of the bracelet of an integer lamination, in which all the ends at a marked
point are simultaneous, with the normalised monomial in the classes of the boundary arcs,
multiplied by the power of `q ^ (1 / 2)` for which the result does not depend on the order of
these two factors.

The boundary arcs of a triangulated marked surface are the boundary edges of the triangulation.
The normalised monomial with given exponents in their classes is the product of the powers of
the classes, multiplied by the power of `q ^ (1 / 2)` for which the result is the same when the
factors are written in the reverse order.

## Main definitions

* `Skein.MullerSkein.IsLocalizedBracelet.IsBoundaryWeight Δ n`: the vector `n` of integers, of
  any sign, is supported on the boundary edges of the triangulation `Δ`.
* `Skein.MullerSkein.IsLocalizedBracelet.IsNormalizedMonomial v c n m`: the element `m` is the
  multiple of the product of the powers `c e ^ n e` by a power of `v` that is also the multiple
  of the product in the reverse order by the inverse power.
* `Skein.MullerSkein.IsLocalizedBracelet.IsNormalizedProduct v x m y`: the element `y` is the
  multiple of `x * m` by a power of `v` that is also the multiple of `m * x` by the inverse
  power.
* `Skein.MullerSkein.IsLocalizedBracelet o v Δ φ L y`: the element `y` is a quantum bracelet of
  the localized skein algebra `L` of the marked surface with the triangulation `Δ`.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]

/-- The vector `n` of integers is a *weight on the boundary arcs* of the triangulation `Δ`: it
vanishes at every edge that is not a boundary edge.  The weights of the boundary edges are
integers of any sign. -/
def IsLocalizedBracelet.IsBoundaryWeight {X : Type*} [TopologicalSpace X]
    (Δ : Surface.IdealTriangulation X F E) (n : E → ℤ) : Prop :=
  ∀ e, ¬ Δ.IsBoundaryEdge e → n e = 0

/-- The element `m` is a *normalised monomial* of exponent `n` in the elements `c e` of a skew
field over the Laurent polynomials, for the unit `v` in the part of `q ^ (1 / 2)`: for some
list `e₁, …, eₖ` of all the indices, each of them once, and some integer `i`, of any sign,

`m = v ^ i • (c e₁ ^ n e₁ * ⋯ * c eₖ ^ n eₖ) = v ^ (-i) • (c eₖ ^ n eₖ * ⋯ * c e₁ ^ n e₁)`.

The exponents `n e` are integers of any sign, a negative power being a power of the inverse.
So `m` is a multiple of the product of the powers by a power of `v`, and it is the same when
the factors are written in the reverse order.  In the cluster variables of a quantum seed the
normalised monomial of exponent `n` is the monomial of exponent `n` of the toric frame. -/
def IsLocalizedBracelet.IsNormalizedMonomial (v : ℤ[T;T⁻¹]ˣ) (c : E → K) (n : E → ℤ) (m : K) :
    Prop :=
  ∃ (l : List E) (i : ℤ), l.Nodup ∧ (∀ e, e ∈ l) ∧
    m = ((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (l.map fun e => c e ^ n e).prod ∧
    m = ((v ^ (-i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (l.reverse.map fun e => c e ^ n e).prod

/-- The element `y` is the *normalised product* of the elements `x` and `m` of an algebra over
the Laurent polynomials, for the unit `v` in the part of `q ^ (1 / 2)`: for some integer `j`,
of any sign,

`y = v ^ j • (x * m) = v ^ (-j) • (m * x)`.

So `y` is a multiple of the product by a power of `v`, and it is the same whichever of the two
factors is written first.  If `x * m = v ^ (2 * c) • (m * x)`, then `y = v ^ (-c) • (x * m)`;
two elements that do not commute up to an even power of `v` have no normalised product, unless
their product is zero. -/
def IsLocalizedBracelet.IsNormalizedProduct (v : ℤ[T;T⁻¹]ˣ) (x m y : K) : Prop :=
  ∃ j : ℤ, y = ((v ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (x * m) ∧
    y = ((v ^ (-j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (m * x)

/-- The element `y` of the skew field `K` is a *quantum bracelet of the localized skein algebra*
`L` of the marked surface `(S, Uᶜ)` with the triangulation `Δ`.  The ground ring is the ring
`ℤ[T;T⁻¹]` of Laurent polynomials and the unit `v`, at whose square the skein algebra is taken,
is the variable `T`, in the part of `q ^ (1 / 2)`: for another unit nothing is a quantum
bracelet.  The skew field `K` is a skew field of fractions of the skein algebra, along `φ`;
and `L` is the localized skein algebra, the subalgebra of `K` generated by the skein algebra
and the inverses of the classes of the boundary edges.  Then `y` is a quantum bracelet when it
lies in `L` and

`y = v ^ j • (φ b * m) = v ^ (-j) • (m * φ b)`,

where `b` is the class of Muller of the bracelet of an integer lamination of the marked
surface, `j` is an integer and `m` is a normalised monomial in the images of classes of the
boundary edges, whose exponent `n` is a vector of integers of any sign that vanishes at the
edges that are not boundary edges:

`m = v ^ i • (φ x₁ ^ n e₁ * ⋯ * φ xₖ ^ n eₖ) = v ^ (-i) • (φ xₖ ^ n eₖ * ⋯ * φ x₁ ^ n e₁)`,

with a class `xᵢ` of each boundary edge `eᵢ`.  The powers of `v` are those for which the
products do not depend on the order of their factors.

With no weight on the boundary arcs the image `φ b` of the class is such an element: the
bracelets of the integer laminations, as classes of Muller, are among the quantum bracelets of
the localized skein algebra.  In the quantum seed of the triangulation `m` is the monomial of
exponent `n` of the toric frame.

See more: Mandel and Qin, Bracelets bases are theta bases, arXiv:2301.11101
Convention: boundary arcs are the boundary edges of the triangulation; their integer weights, of any sign, are exponents of a monomial in their classes; the bracelet enters as its class of Muller; powers of `q ^ (1 / 2)` are those of the bar-invariant element, written as invariance under reversing products. -/
def IsLocalizedBracelet (o : Manifold.Orientation (𝓡∂ 2) S) (v : ℤ[T;T⁻¹]ˣ)
    {U : TopologicalSpace.Opens S} (Δ : Surface.IdealTriangulation U F E)
    (φ : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K)
    (L : Subalgebra ℤ[T;T⁻¹] K) (y : K) : Prop :=
  (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧ IsLocalizedAlgebra o v Δ φ L ∧ y ∈ L ∧
    ∃ (μ : Set S →₀ ℕ) (b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)) (n : E → ℤ)
      (x : E → MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)) (m : K),
      IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b ∧
      IsLocalizedBracelet.IsBoundaryWeight Δ n ∧
      (∀ e, Δ.IsBoundaryEdge e → IsEdgeClass o v Δ e (x e)) ∧
      IsLocalizedBracelet.IsNormalizedMonomial v (fun e => φ (x e)) n m ∧
      IsLocalizedBracelet.IsNormalizedProduct v (φ b) m y

end Skein.MullerSkein
