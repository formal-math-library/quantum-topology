import Mathlib.Algebra.Algebra.Hom

/-!
# Skew derivations that commute with their twist up to a scalar

A skew derivation of an algebra obeys a product rule that is twisted by an endomorphism. The
derivative of the quantum calculus is an example: its twist is the change of scale `X ↦ q X`, and it
commutes with this twist up to the scalar `q`.

## Main definition

* `Published3.IsQSkewDerivation q τ δ`: the linear map `δ` is a `q`-skew `τ`-derivation.
-/

namespace Published3

/-- A linear map `δ` is a **`q`-skew derivation** of an algebra `A`, for a scalar `q` and an
endomorphism `τ` of the algebra: it is a left `τ`-derivation, `δ (a b) = τ(a) δ(b) + δ(a) b`, and
`δ τ = q τ δ`.

Original citation: Brown, Goodearl, Lectures on algebraic quantum groups.
See more: standard notion (Jordan, Skew derivations of quantum tori and quantum affine spaces,
arXiv:2405.10848, Definitions 2.1(ii) (after Goodearl–Letzter, 1994))
Convention: the twist `τ` may be any endomorphism and `q` any scalar; in a standard treatment `τ` is an automorphism and `q` is a unit. -/
structure IsQSkewDerivation {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (q : k)
    (τ : A →ₐ[k] A) (δ : A →ₗ[k] A) : Prop where
  /-- The product rule, twisted by `τ` on the left. -/
  map_mul (a b : A) : δ (a * b) = τ a * δ b + δ a * b
  /-- The map commutes with the twist up to the scalar `q`. -/
  map_twist (a : A) : δ (τ a) = q • τ (δ a)

end Published3
