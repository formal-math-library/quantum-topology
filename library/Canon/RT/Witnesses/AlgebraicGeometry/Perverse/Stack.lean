import Canon.AlgebraicGeometry.Perverse.Stack
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.Basic

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Stack

attribute [local instance] HasDerivedCategory.standard

/-- Naive model: `SHV_et(Y)` read as the derived category of sheaves of
`ℚ_ℓ`-modules on the small étale site of `Y` (not the ℓ-adic `Ind(D^b_c(Y, ℚ_ℓ))` of
BZSV §B.4.1). -/
abbrev EtaleShv (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{0}) :=
  DerivedCategory (Sheaf (Scheme.smallEtaleTopology Y) (ModuleCat.{0} ℚ_[ℓ]))

/-- Attempt carrier: `SHV_et(Y)` is pretriangulated. -/
instance (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{0}) : Pretriangulated (EtaleShv ℓ Y) :=
  inferInstance

end RT.Witnesses.AlgebraicGeometry.Perverse.Stack
