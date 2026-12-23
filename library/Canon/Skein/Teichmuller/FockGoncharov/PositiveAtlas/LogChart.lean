import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas

/-!
# Logarithmic coordinate charts on the positive part of a positive scheme

A chart `ψ_α : 𝔾_mⁿ ⇢ X` of a positive atlas gives the coordinate functions `X₁^α, …, Xₙ^α` on
`X`, the pullbacks of the coordinates of the torus by `ψ_α⁻¹`.  They take positive values at the
points of the positive part `X(ℝ_{>0})`, and their logarithms are the logarithmic coordinate
chart `φ_α : X(ℝ_{>0}) → ℝⁿ`.

## Main definitions

* `AlgebraicGeometry.PositiveAtlas.logChart`: the logarithmic coordinate chart `φ_α`.
-/

noncomputable section

namespace AlgebraicGeometry.PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The **logarithmic coordinate chart** `φ_α` on the positive part of a scheme `X` with a
positive atlas `A`, for the index `α` of a chart `ψ_α : 𝔾_mⁿ ⇢ X` of the atlas: the map
`X(ℝ_{>0}) → ℝⁿ` that sends a positive point `p` to `(log X₁^α(p), …, log Xₙ^α(p))`, where
`Xⱼ^α` is the `j`-th coordinate function of the chart on `X`, the pullback of the coordinate
`xⱼ` of the torus by `ψ_α⁻¹`.

See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.16
Convention: every chart of a `PositiveAtlas` starts from the standard torus `𝔾_mⁿ` = Spec of `ℚ`-Laurent polynomials in `x₁, …, xₙ`, so the isomorphism `H_α ≅ 𝔾_mⁿ` is part of the chart and `n = dim X`. `Xⱼ^α(p)` is read on any partial map representing `ψ_α⁻¹` whose domain contains `p`; all give the same value. -/
def logChart (α : A.Index) : A.positivePart → Fin n → ℝ :=
  A.logCoordinates α

end AlgebraicGeometry.PositiveAtlas
