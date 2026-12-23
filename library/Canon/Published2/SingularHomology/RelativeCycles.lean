/-
Relative singular cycles and relative singular boundaries of a pair of spaces.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver

/-!
# Relative cycles and relative boundaries

For a subset `A` of a topological space `X`, the relative singular homology `H_n(X, A; R)` is
computed by chains of `X` itself: its classes are those of the relative cycles, the chains whose
boundary lies in `A`, and a relative cycle has class zero when it is a relative boundary, the sum
of a boundary and of a chain of `A`.

## Main definitions

* `Published2.SingularHomology.subspaceChains R A n`: the `n`-chains of `A`, as chains of `X`.
* `Published2.SingularHomology.relativeCycles R A n`: the relative `n`-cycles of `(X, A)`.
* `Published2.SingularHomology.relativeBoundaries R A n`: the relative `n`-boundaries of `(X, A)`.
-/

universe u v

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The singular `n`-chains of the subspace `A` of `X`, seen as chains of `X`: the image of the
module `S_n(A; R)` in `S_n(X; R)` under the map which the inclusion of `A` induces.

See more: standard textbooks -/
def subspaceChains (A : Set X) (n : ℕ) :
    Submodule R (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :=
  LinearMap.range (((TopCat.singularChainComplexOver R).map
    (TopCat.ofHom ⟨((↑) : A → X), continuous_subtype_val⟩)).f n).hom

/-- The module of **relative cycles** of degree `n` of the pair `(X, A)` with coefficients in the
commutative ring `R`: the singular `n`-chains `c` of `X` whose boundary `∂c` is a chain of the
subspace `A`. In degree `0`, where the boundary is zero, every chain is a relative cycle.

See more: standard textbooks -/
def relativeCycles (A : Set X) (n : ℕ) :
    Submodule R (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :=
  (subspaceChains R A (n - 1)).comap
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d n (n - 1)).hom

/-- The module of **relative boundaries** of degree `n` of the pair `(X, A)` with coefficients in
the commutative ring `R`: the sums `∂b + a` of the boundary of a singular `(n + 1)`-chain `b` of
`X` and a singular `n`-chain `a` of the subspace `A`.

See more: standard textbooks -/
def relativeBoundaries (A : Set X) (n : ℕ) :
    Submodule R (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :=
  LinearMap.range (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ⊔
    subspaceChains R A n

end Published2.SingularHomology

end
