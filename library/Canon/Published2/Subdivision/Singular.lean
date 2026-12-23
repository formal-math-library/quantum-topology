/-
Barycentric subdivision of singular chains, and chains of small simplices.
-/
import Canon.Published2.Subdivision.LinearChain
import Canon.Published3.SingularHomology.SmallChains

/-!
# Barycentric subdivision of singular chains

The subdivision of the standard simplex is carried along every singular simplex.  This gives the
operator `S` on singular chains and the operator `T` with `∂T + T∂ = 1 - S`, by which singular
chains are replaced by chains of small simplices.

## Main definitions

* `Published2.SingularChain.subdivision R X n`: the operator `S`.
* `Published2.SingularChain.subdivisionHomotopy R X n`: the operator `T`.
* `Published2.SingularChain.smallChains R U n`: the chains of simplices that lie in members of `U`.
-/

open CategoryTheory Opposite Simplicial

universe u v

noncomputable section

namespace Published2.SingularChain

variable (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The **barycentric subdivision** `S` of singular chains: the linear map that sends a singular
simplex `σ : Δⁿ → X` to `σ_♯ (S Δⁿ)`, the image under `σ` of the subdivision of the identity simplex
of `Δⁿ`.

See more: Møller, From singular chains to Alexander Duality, 1.33; Gathmann, Algebraic Topology of
Smooth Manifolds
Convention: coefficients in a commutative ring, the integers being the usual case. -/
def subdivision (n : ℕ) :
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n →ₗ[R]
      ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  Finsupp.linearCombination (α := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) R fun s =>
    LinearChain.pushforward R (convex_stdSimplex ℝ _) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) n
      (LinearChain.subdivision (convex_stdSimplex ℝ _) n (LinearChain.identity n))

/-- The operator `T` on singular chains with `∂T + T∂ = 1 - S`, where `S` is the barycentric
subdivision: the linear map that sends a singular simplex `σ : Δⁿ → X` to `σ_♯ (T Δⁿ)`, the image
under `σ` of the linear chain `T Δⁿ` of dimension `n + 1` in `Δⁿ`.

See more: Møller, From singular chains to Alexander Duality, 1.33; Gathmann, Algebraic Topology of
Smooth Manifolds
Convention: coefficients in a commutative ring, the integers being the usual case. -/
def subdivisionHomotopy (n : ℕ) :
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n →ₗ[R]
      ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (n + 1) :=
  Finsupp.linearCombination (α := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) R fun s =>
    LinearChain.pushforward R (convex_stdSimplex ℝ _) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)
      (n + 1) (LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) n (LinearChain.identity n))

variable {X}

/-- The group `C_n^U(X)` of **small chains** for a family `U` of subsets of `X`: the singular chains
`∑ cᵢ σᵢ` in which every `σᵢ` is a small simplex, one whose image lies in some member of the family.

See more: Møller, From singular chains to Alexander Duality, 1.33; Gathmann, Algebraic Topology of
Smooth Manifolds
Convention: coefficients in a commutative ring, and any family of subsets; in the usual setting the interiors of the members cover `X`. -/
def smallChains {ι : Type*} (U : ι → Set X) (n : ℕ) :
    Submodule R (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :=
  Finsupp.supported R R
    ((Published3.smallSimplices (X := TopCat.of X) (Set.range U)).obj (op ⦋n⦌))

end Published2.SingularChain
