import Canon.AlgebraicGeometry.Group.Reductive.RealForm
import Canon.AlgebraicGeometry.Group.Reductive.RealForm.Sanity

namespace RT.Witnesses.AlgebraicGeometry.Group.Reductive.RealForm

open CategoryTheory RealFormSanity

/-- `(n ↦ -n, id)` is a Cartan involution of the split real form `ℝ^× ⊆ ℂ^× = Aut^⊗(ω₀)`, along
`θσ = n ↦ -n = σθ`: `φ_θ, φ_σ` commute and `θσ = (n ↦ -n, conj)` has compact real form `U(1)`. -/
theorem isCartanInvolution_negZ_splitZ :
    negθZ.IsCartanInvolution splitZ (Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm) where
  comm _ _ := rfl
  isCompact := isCompactPair_compactZ

end RT.Witnesses.AlgebraicGeometry.Group.Reductive.RealForm

