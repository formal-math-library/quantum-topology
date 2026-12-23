import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-!
# The factorization of an arc between two marks

Khovanov and Rozansky attach to an arc of a marked graph, running from the mark `j` to the mark
`i`, a factorization `L_ij` of the potential `xᵢⁿ⁺¹ - xⱼⁿ⁺¹` over the polynomial ring in the
marks: two copies of the ring, joined by the multiplication by the quotient
`π_ij = (xᵢⁿ⁺¹ - xⱼⁿ⁺¹) / (xᵢ - xⱼ)` and by the multiplication by `xᵢ - xⱼ`.

## Main definitions

* `KhovanovRozansky.arcDuplex`: the factorization `L_ij`.
-/

universe u

open MvPolynomial

namespace KhovanovRozansky

/-- The factorization `L_ij` of an arc directed from the mark `j` to the mark `i`, over the
polynomial ring `R = ℚ[x_k : k ∈ E]` in the marks: both modules are `R`, the map from the even to
the odd one is the multiplication by `π_ij = ∑_{k=0}^{n} xᵢᵏ xⱼⁿ⁻ᵏ`, the quotient of
`xᵢⁿ⁺¹ - xⱼⁿ⁺¹` by `xᵢ - xⱼ`, and the map back is the multiplication by `xᵢ - xⱼ`. It is a
factorization of `xᵢⁿ⁺¹ - xⱼⁿ⁺¹`. The source takes `n > 0`; for `n = 0` the same formulas give
the factorization `R --1--> R --(xᵢ - xⱼ)--> R` of `xᵢ - xⱼ`.

See more: khovanov-rozansky-matrix-factorizations-i p.8
See more: khovanov-rozansky-matrix-factorizations-i p.8 -/
noncomputable abbrev arcDuplex (E : Type u) (n : ℕ) (i j : E) :
    Duplex.{u} (MvPolynomial E ℚ) (X i ^ (n + 1) - X j ^ (n + 1)) where
  X₀ := ModuleCat.of (MvPolynomial E ℚ) (MvPolynomial E ℚ)
  X₁ := ModuleCat.of (MvPolynomial E ℚ) (MvPolynomial E ℚ)
  d₀ := LinearMap.mulLeft (MvPolynomial E ℚ) (∑ k ∈ Finset.range (n + 1), X i ^ k * X j ^ (n - k))
  d₁ := LinearMap.mulLeft (MvPolynomial E ℚ) (X i - X j)
  d₁_comp_d₀ := LinearMap.ext fun r => by
    have h := geom_sum₂_mul (X i : MvPolynomial E ℚ) (X j) (n + 1)
    simp only [Nat.add_sub_cancel] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    linear_combination r * h
  d₀_comp_d₁ := LinearMap.ext fun r => by
    have h := geom_sum₂_mul (X i : MvPolynomial E ℚ) (X j) (n + 1)
    simp only [Nat.add_sub_cancel] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    linear_combination r * h

end KhovanovRozansky
