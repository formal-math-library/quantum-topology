import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.Sanity
import Mathlib.Algebra.Field.Rat

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Group.Reductive.Pinning

open HopfAlgebra ReductivePinningSanity

/-- `GL₂` over `ℚ`, `ℚ[x_ij, det⁻¹]`, is split reductive: diagonal torus, root datum of `GL₂`,
root homomorphisms `u_{±α}` (upper/lower unipotent), and the big cell `D(x₀₀ det)`. -/
def gl2Split : SplitReductiveGroup ℚ (GL2.GL2 ℚ) Bool GL2.XG (ℤ × ℤ) :=
  GL2.gl2Split

/-- The pinning of `GL₂` over `ℚ`: the upper triangular Borel (base `{e₁ - e₂}`) and
`u_α(y) = [[1, y], [0, 1]]`. -/
def gl2Pin : gl2Split.Pinning :=
  GL2.gl2Pinning

/-- The Chevalley group scheme `GL_{2,ℤ} = Spec ℤ[x_ij, det⁻¹]` for the root datum of `GL₂`. -/
def gl2Chev : ChevalleyGroupScheme.{0} GL2.gl2Datum :=
  ⟨GL2.GL2 ℤ, GL2.gl2Split, rfl⟩

end RT.Witnesses.AlgebraicGeometry.Group.Reductive.Pinning

