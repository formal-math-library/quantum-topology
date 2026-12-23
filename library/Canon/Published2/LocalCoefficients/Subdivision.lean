import Canon.Lemmas.Links2.LocalCoefficients.LinearChain

/-!
# Barycentric subdivision with local coefficients

The barycentric subdivision of the standard simplex is carried along every singular simplex, and
its coefficient is transported to the first vertex of each small simplex.  In the same way the
chain homotopy between the subdivision and the identity is defined for chains with local
coefficients.

## Main definitions

* `Published2.LocalCoefficients.subdivision L n`: the subdivision operator `S`.
* `Published2.LocalCoefficients.subdivisionHomotopy L n`: the operator `T` with `∂T + T∂ = 1 - S`.
* `Published2.LocalCoefficients.iteratedHomotopy L N n`: the operator `∑ T Sʲ`, `j < N`, which joins
  the subdivision iterated `N` times to the identity.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The **barycentric subdivision** `S` of singular chains with local coefficients.  It sends `a σ`
to the image under `σ` of the barycentric subdivision of the standard simplex, where each simplex
has the transport of `a` to its vertex `0` as coefficient.

See more: Møller, From singular chains to Alexander Duality, (1.28), 1.33, Lemma 1.34; Gathmann,
Algebraic Topology of Smooth Manifolds
See more: fnop-foundations-four-manifolds p.139 -/
def subdivision (n : ℕ) : Chain L n →ₗ[R] Chain L n :=
  alongChain L <| LinearChain.subdivision (convex_stdSimplex ℝ _) n (LinearChain.identity n)

/-- The chain homotopy `T` between the identity and the barycentric subdivision `S` of singular
chains with local coefficients, `∂T + T∂ = 1 - S`.  It sends `a σ` to the image under `σ` of the
linear chain `T(Δⁿ)` of the standard simplex, where each simplex has the transport of `a` to its
vertex `0` as coefficient.

See more: Møller, From singular chains to Alexander Duality, (1.28), 1.33, Lemma 1.34; Gathmann,
Algebraic Topology of Smooth Manifolds
See more: fnop-foundations-four-manifolds p.139 -/
def subdivisionHomotopy (n : ℕ) : Chain L n →ₗ[R] Chain L (n + 1) :=
  alongChain L <| LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) n (LinearChain.identity n)

/-- The chain homotopy `D = ∑ T Sʲ`, the sum over `j < N`, between the identity and the barycentric
subdivision iterated `N` times, `∂D + D∂ = 1 - Sᴺ`.

Original citation: Hatcher, Algebraic Topology, Proposition 2.21.
See more: Møller, From singular chains to Alexander Duality, Lemma 1.34 -/
def iteratedHomotopy (N n : ℕ) : Chain L n →ₗ[R] Chain L (n + 1) :=
  ∑ j ∈ Finset.range N, subdivisionHomotopy L n ∘ₗ subdivision L n ^ j

end Published2.LocalCoefficients
