import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Basis

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Duals

open CategoryTheory MonoidalCategory

universe u

variable (K : Type u) [Field K] (n : ℕ)

/-- The object `Kⁿ` of `FGModuleCat K`. -/
abbrev stdSpace : FGModuleCat.{u} K :=
  FGModuleCat.of K (Fin n → K)

/-- The isomorphism `Kⁿ ≅ (Kⁿ)*` given by the standard basis (`eᵢ ↦ eᵢ*`). -/
noncomputable def stdSpaceIsoDual : stdSpace K n ≅ FGModuleCat.FGModuleCatDual K (stdSpace K n) :=
  (Pi.basisFun K (Fin n)).toDualEquiv.toFGModuleCatIso

/-- The dot-product pairing on `Kⁿ` is symmetric. -/
theorem toDual_comm (x y : Fin n → K) :
    (Pi.basisFun K (Fin n)).toDual x y = (Pi.basisFun K (Fin n)).toDual y x := by
  have h : (Pi.basisFun K (Fin n)).toDual.flip = (Pi.basisFun K (Fin n)).toDual := by
    refine (Pi.basisFun K (Fin n)).ext fun i => ?_
    refine (Pi.basisFun K (Fin n)).ext fun j => ?_
    rw [LinearMap.flip_apply, Module.Basis.toDual_apply_left,
      Module.Basis.toDual_apply_right]
  exact (LinearMap.congr_fun₂ h y x)

/-- `Kⁿ` with the dot product as a symmetric self-duality in `FGModuleCat K`: the exact pairing
of `Kⁿ` with itself transported from `(Kⁿ, (Kⁿ)*)` along the standard-basis isomorphism, whose
evaluation `x ⊗ y ↦ ∑ xᵢ yᵢ` is symmetric. -/
noncomputable def stdSymmetricSelfDuality : SymmetricSelfDuality (stdSpace K n) where
  exactPairing := exactPairingCongrRight (stdSpaceIsoDual K n)
  evaluation_symm := by
    ext : 1
    apply TensorProduct.ext'
    intro x y
    exact toDual_comm K n y x

/-- The concrete instance: the rational plane `ℚ²` with the dot product `x₁y₁ + x₂y₂`. -/
noncomputable def ratPlaneSymmetricSelfDuality : SymmetricSelfDuality (stdSpace ℚ 2) :=
  stdSymmetricSelfDuality ℚ 2

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Duals
