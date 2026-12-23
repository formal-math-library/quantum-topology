import Canon.AlgebraicGeometry.Variety.Smooth
import Canon.AlgebraicGeometry.Variety.Smooth.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.KrullDimension.PID

noncomputable section

universe u

open IsLocalRing AlgebraicGeometry CategoryTheory Polynomial SmoothSanity

namespace RT.Witnesses.AlgebraicGeometry.Variety.Smooth

variable {k : Type u} [Field k]

variable (k) in
/-- The affine line `𝔸¹_k = Spec k[X]` is a variety over `k`: integral, of finite type and
separated (de Cataldo–Migliorini's standing convention). -/
theorem isIrreducibleVariety_affineLine : IsIrreducibleVariety (affineLine k) where
  toIsIntegral := inferInstance
  toLocallyOfFiniteType := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  toQuasiCompact := inferInstance
  toIsSeparated := inferInstance

/-- The complex affine line `𝔸¹_ℂ` is a variety in de Cataldo–Migliorini's sense. -/
theorem vA1 : IsIrreducibleVariety (affineLine ℂ) := isIrreducibleVariety_affineLine ℂ

/-- The complex affine line `𝔸¹_ℂ = ℂ¹` is a smooth variety (Miličić's example `kⁿ` with
`n = 1`). -/
theorem smA1 : IsSmoothVariety (affineLine ℂ) := isSmoothVariety_affineLine ℂ

/-- `𝔾ₘ ⊆ 𝔸¹` over `ℂ` is a regular extension, with boundary the normal-crossings divisor `{0}`.
-/
theorem gmA1 : IsRegularExtension (puncturedLine ℂ) (affineLine ℂ) :=
  isRegularExtension_puncturedLine ℂ

end RT.Witnesses.AlgebraicGeometry.Variety.Smooth
