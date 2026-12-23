import Canon.AlgebraicGeometry.GIT.Stability
import Canon.AlgebraicGeometry.GIT.Stability.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.GIT.Stability

/-- `ℚ` as a commutative ring. -/
noncomputable abbrev ringQ : CommRingCat.{0} := CommRingCat.of ℚ

/-- The Hopf algebra `ℚ[t, t⁻¹]` of `𝔾_m`. -/
noncomputable abbrev ringGm : CommRingCat.{0} := CommRingCat.of (LaurentPolynomial ℚ)

/-- The coordinate ring `ℚ[x]` of `𝔸¹_ℚ`. -/
noncomputable abbrev ringA1 : CommRingCat.{0} := CommRingCat.of (Polynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`, a group object by Mathlib's Hopf-algebra instance. -/
noncomputable abbrev gmQ : Over (Spec ringQ) := (Spec ringGm).asOver (Spec ringQ)

/-- The affine line `𝔸¹_ℚ` over `Spec ℚ`. -/
noncomputable abbrev a1Q : Over (Spec ringQ) := (Spec ringA1).asOver (Spec ringQ)

/-- `𝔸¹_ℚ = Spec ℚ[x]` is affine. -/
instance a1Q_isAffine : IsAffine a1Q.left := inferInstanceAs (IsAffine (Spec ringA1))

/-- The trivial action `σ = pr₂ : 𝔾_m ×_ℚ 𝔸¹ ⟶ 𝔸¹`. -/
noncomputable instance gmA1ModObj : ModObj gmQ a1Q := stabilityTrivialModObj gmQ a1Q

/-- The structure sheaf `𝒪_{𝔸¹_ℚ}`, linearized for the trivial action of `𝔾_m` over `ℚ`:
`L^{⊗n} = 𝒪_{𝔸¹}` and `σ^* 𝒪 ≅ pr₂^* 𝒪` the canonical identification (`σ = pr₂`), which satisfies
the unit and cocycle laws. -/
noncomputable def gmA1Lin : Linearization gmQ a1Q :=
  Linearization.trivial gmQ a1Q

/-- Every `ℚ`-point of `𝔸¹_ℚ` is semistable for the trivially linearized `𝒪_{𝔸¹}` (`f = 1`). -/
theorem gmA1Lin_isSemistablePoint (z : 𝟙_ (Over (Spec ringQ)) ⟶ a1Q) :
    gmA1Lin.IsSemistablePoint z :=
  Linearization.trivial_isSemistablePoint z

end RT.Witnesses.AlgebraicGeometry.GIT.Stability
