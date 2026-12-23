/-
The formal Gaussian integral of a polynomial.
-/
import Canon.Lemmas.Links3.Algebra.FormalGaussian

/-!
# Formal Gaussian integration

The Gaussian integral of a polynomial `p` for the weight `exp (-xᵀ H x / 2)`, divided by the
integral of `1`, is a polynomial expression in the coefficients of `p` and the entries of `P = H⁻¹`.
It makes sense over any field of characteristic zero.

## Main definition

* `Published3.formalGaussianIntegral P`: the linear functional `p ↦ ⟨p⟩`.
-/

namespace Published3

/-- The **formal Gaussian integral** `⟨p⟩ = ∫ exp (-xᵀ H x / 2) p (x) dx / ∫ exp (-xᵀ H x / 2) dx`
of a polynomial `p` in the variables `x = (x_a)`, for the matrix `P = H⁻¹`: the linear functional
that contracts the variables of every monomial in pairs by `P`.  So the value at `x_a x_b` is
`P a b`, and the value at `x_a x_b x_c x_d` is `P a b * P c d + P a c * P b d + P a d * P b c`.  In
general `⟨p⟩` is the value at the origin of `exp (½ ∑ a b, P a b ∂_a ∂_b) p`.

See more: dimofte-garoufalidis-quantum-content-gluing p.6
Convention: for a field of characteristic zero and a symmetric matrix `P`, invertible in the source; of any other matrix the symmetric part counts, and in positive characteristic terms with denominator zero are dropped; the source applies it to the coefficients of a series in `ħ ^ (1/2)`. -/
noncomputable def formalGaussianIntegral {ι R : Type*} [Fintype ι] [Field R] (P : Matrix ι ι R) :
    MvPolynomial ι R →ₗ[R] R where
  toFun := MvPolynomial.gaussianAverage P
  map_add' := Links.FormalGaussian.gaussianAverage_add P
  map_smul' := Links.FormalGaussian.gaussianAverage_smul P

end Published3
