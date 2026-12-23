/-
Koszul factorizations with coefficients.
-/
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization

/-!
# Koszul factorizations with coefficients

The Koszul factorization `{a, b}` of two sequences in a commutative ring `R` can be taken with
coefficients in any `R`-module `N`, as the tensor product `N ⊗ {a, b}`.

## Main definitions

* `Published2.Koszul.factorization N a b`: the Koszul factorization `N ⊗ {a, b}`.
-/

universe v u

open CategoryTheory TensorProduct

namespace Published2.Koszul

variable {R : Type u} [CommRing R] (N : Type v) [AddCommGroup N] [Module R N] {m : ℕ}
  (a b : Fin m → R)

/-- The *Koszul factorization* `N ⊗ {a, b}` with coefficients in an `R`-module `N`, of potential
`∑ᵢ aᵢ bᵢ`.

See more: khovanov-rozansky-matrix-factorizations-i p.14
See more: khovanov-rozansky-matrix-factorizations-i p.16 -/
noncomputable def factorization : Duplex.{max u v} R (∑ i, a i * b i) where
  X₀ := ModuleCat.of R (N ⊗[R] (Duplex.koszulFactorization m a b).X₀)
  X₁ := ModuleCat.of R (N ⊗[R] (Duplex.koszulFactorization m a b).X₁)
  d₀ := (Duplex.koszulFactorization m a b).d₀.lTensor N
  d₁ := (Duplex.koszulFactorization m a b).d₁.lTensor N
  d₁_comp_d₀ := by
    rw [← LinearMap.lTensor_comp, Duplex.d₁_comp_d₀, LinearMap.lTensor_smul, LinearMap.lTensor_id]
  d₀_comp_d₁ := by
    rw [← LinearMap.lTensor_comp, Duplex.d₀_comp_d₁, LinearMap.lTensor_smul, LinearMap.lTensor_id]

end Published2.Koszul
