import Canon.AlgebraicTopology.TQFT.Extended.ThreeDim
import Canon.AlgebraicTopology.TQFT.Extended.ThreeDim.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.ThreeDim

open CategoryTheory MonoidalCategory

/-- The comparison data of the underlying-space functor `ι : FGModuleCat ℚ ⥤ ModuleCat ℚ`
from finite-dimensional to all `ℚ`-vector spaces: `γ(V) = V`, `γ(f) = f` for `f : ℚ → V`,
`γ⁰ = ε : ℚ ≅ ℚ` and `γ²_{V,W} = μ : V ⊗ W ≅ V ⊗ W` (both identities up to Mathlib's
bookkeeping). -/
noncomputable def underlyingComparisonData :
    MonoidalComparisonData (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  obj V := (ModuleCat.isFG ℚ).ι.obj V
  map f := (ModuleCat.isFG ℚ).ι.map f
  unitIso := Functor.Monoidal.εIso (ModuleCat.isFG ℚ).ι
  tensorIso V W := Functor.Monoidal.μIso (ModuleCat.isFG ℚ).ι V W

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.ThreeDim

