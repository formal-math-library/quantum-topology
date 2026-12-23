import Canon.Skein.Teichmuller.Higher.Configuration
import Canon.Skein.Teichmuller.Higher.Configuration.Sanity

noncomputable section

open Module

namespace QT.Witnesses.Skein.Teichmuller.Higher.Configuration

/-- The standard volume form on `ℚ³`: `Δ(v₁, v₂, v₃) = det (vᵢ)ⱼ`, nonzero (`Δ(e₁, e₂, e₃) = 1`). -/
def volumeFormRat3 : VolumeForm ℚ (Fin 3 → ℚ) 3 where
  form := (Pi.basisFun ℚ (Fin 3)).det
  finrank_eq := Module.finrank_fin_fun ℚ
  ne_zero := (Pi.basisFun ℚ (Fin 3)).det_ne_zero

/-- `volumeFormRat3` takes the value `1` on the standard basis. -/
theorem volumeFormRat3_det_basis : volumeFormRat3.det (Pi.basisFun ℚ (Fin 3)) = 1 :=
  (Pi.basisFun ℚ (Fin 3)).det_self

/-- The flag of `ℙ²(ℚ)` with point `[e₁] = [1 : 0 : 0]` and line `{x₂ = x₃}` (the covector
`x₂ − x₃`). -/
def flagRat3 : Projectivization.PointHyperplaneFlag ℚ (Fin 3 → ℚ) :=
  Projectivization.Sanity.flag₁ ℚ

end QT.Witnesses.Skein.Teichmuller.Higher.Configuration

