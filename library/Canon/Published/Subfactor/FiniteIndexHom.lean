import Canon.Subfactor.Factor
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Homomorphisms of finite index

Let `N` be a factor of type II₁. A `*`-homomorphism `θ` of `N` into the `n × n` matrices over `N`
need not be unital, and its image lies in the corner `p M_n(N) p` cut out by the projection
`p = θ 1`. It is a homomorphism of finite index when `θ(N)` has finite index in this corner.
Homomorphisms of finite index describe the bimodules over `N` of finite index.

Pimsner and Popa characterise finite index through the conditional expectation `E` that preserves
the trace: some constant `c > 0` has `c x ≤ E x` for all positive `x`. This makes sense for every
von Neumann algebra `R` with a trace in place of the matrices over `N`.

## Main definition

* `Published.Subfactor.IsFiniteIndexHom τ θ`: the `*`-homomorphism `θ : N → R` has finite index.
-/

namespace Published.Subfactor

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K}

/-- The map `E` restricts to the conditional expectation of the corner `p R p`, where `p = θ 1`,
onto the image of `N` under the `*`-homomorphism `θ`, that preserves the trace `τ`: for `x` in the
corner, `E x` is the element of `θ(N)` with `τ (E x * θ a) = τ (x * θ a)` for all `a` in `N`. -/
def IsCornerExpectation (τ : (K →L[ℂ] K) → ℂ) (θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] R.toStarSubalgebra)
    (E : (K →L[ℂ] K) → (K →L[ℂ] K)) : Prop :=
  ∀ x ∈ R, (θ 1 : K →L[ℂ] K) * x * θ 1 = x →
    (∃ a, E x = θ a) ∧ ∀ a, τ (E x * θ a) = τ (x * θ a)

/-- Let `N` and `R` be von Neumann algebras and let `τ` be a trace of `R`; in the main case `N` is a
factor of type II₁ and `R` is the algebra of `n × n` matrices over `N`. A `*`-homomorphism `θ` of
`N` into `R`, which need not be unital, has *finite index* when its image has finite index in the
corner `p R p` cut out by the projection `p = θ 1`: for the conditional expectation `E` of the
corner onto `θ(N)` that preserves `τ`, there is a real number `c > 0` with `c x ≤ E x` for every
positive `x` in the corner.

See more: standard notion (M. Pimsner, S. Popa, Entropy and index for subfactors)
Convention: `R` is any von Neumann algebra with a trace, and the expectation depends on the trace; for factors of type II₁ there is only one trace. The homomorphism `0` is allowed, and normality of `θ` is not asked. -/
structure IsFiniteIndexHom (τ : (K →L[ℂ] K) → ℂ)
    (θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] R.toStarSubalgebra) : Prop where
  /-- The functional `τ` is a trace of `R`. -/
  isTrace : R.IsTrace τ
  /-- The inequality of Pimsner and Popa holds for the conditional expectation of the corner. -/
  exists_smul_le : ∃ (E : (K →L[ℂ] K) → (K →L[ℂ] K)) (c : ℝ), IsCornerExpectation τ θ E ∧ 0 < c ∧
    ∀ x ∈ R, (θ 1 : K →L[ℂ] K) * x * θ 1 = x → 0 ≤ x → (c : ℂ) • x ≤ E x

end Published.Subfactor
