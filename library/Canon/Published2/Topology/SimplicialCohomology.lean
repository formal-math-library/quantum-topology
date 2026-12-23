import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Simplicial cohomology

Let `K` be an abstract simplicial complex with totally ordered vertices, `R` a commutative ring
and `M` an `R`-module.  The `R`-linear maps from the simplicial chain complex `Δ_*(K; R)` to `M`
form the simplicial cochain complex, and its cohomology is the simplicial cohomology
`H^q(K; M)` of `K` with coefficients in `M`.

## Main definitions

* `Published2.SimplicialCohomology.coboundary K R M q`: the coboundary `δ f = f ∘ ∂` from
  `Hom_R (Δ_q(K; R), M)` to `Hom_R (Δ_{q+1}(K; R), M)`.
* `Published2.SimplicialCohomology.cocycles`, `Published2.SimplicialCohomology.coboundaries`: the
  kernel and the image of the coboundary.
* `Published2.SimplicialCohomology.cohomology K R M q`: the `R`-module `H^q(K; M)`.
-/

universe u v w

namespace Published2.SimplicialCohomology

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
  (R : Type v) [CommRing R] (M : Type w) [AddCommGroup M] [Module R M]

/-- The coboundary `δ : Hom_R (Δ_q(K; R), M) → Hom_R (Δ_{q+1}(K; R), M)` of simplicial cochains,
dual to the boundary `∂` of simplicial chains: `(δ f)(c) = f (∂ c)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §67.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307 -/
noncomputable def coboundary (q : ℕ) :
    ((K.simplicialChainComplex R).X q →ₗ[R] M) →ₗ[R]
      ((K.simplicialChainComplex R).X (q + 1) →ₗ[R] M) :=
  LinearMap.lcomp R M ((K.simplicialChainComplex R).d (q + 1) q).hom

/-- The simplicial `q`-cocycles of `K` with coefficients in `M`: the cochains, that is the
`R`-linear maps `Δ_q(K; R) → M`, whose coboundary vanishes.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §67.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307 -/
noncomputable def cocycles (q : ℕ) : Submodule R ((K.simplicialChainComplex R).X q →ₗ[R] M) :=
  LinearMap.ker (coboundary K R M q)

/-- The simplicial `q`-coboundaries of `K` with coefficients in `M`: the cochains `δ f`, where `f`
is a cochain of degree `q - 1`.  There are no cochains of degree `-1`, so in degree `0` only the
zero cochain is a coboundary.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §67.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307 -/
noncomputable def coboundaries :
    ∀ q : ℕ, Submodule R ((K.simplicialChainComplex R).X q →ₗ[R] M)
  | 0 => ⊥
  | q + 1 => LinearMap.range (coboundary K R M q)

/-- The **simplicial cohomology** `H^q(K; M)` of an abstract simplicial complex `K`, whose set of
vertices carries a total order, with coefficients in a module `M` over a commutative ring `R`: the
module of simplicial `q`-cocycles modulo the `q`-coboundaries.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §67.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §67.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307 -/
abbrev cohomology (q : ℕ) : Type (max u v w) :=
  cocycles K R M q ⧸ (coboundaries K R M q).submoduleOf (cocycles K R M q)

end Published2.SimplicialCohomology
