import Canon.RingTheory.HopfAlgebra.Representation.Rigid

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HopfAlgebra.FDRep

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Dictionary: Mathlib's right dual `Xᘁ` (EGNO's left dual `X*`, Definition 2.10.1) of
`X : FDRep k U` is `X.dual` itself, `a` acting by the transpose of `ρ_X(S a)`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem rightDual_eq_dual (X : FDRep k U) : Xᘁ = X.dual :=
  rfl

/-- Dictionary: Mathlib's `η_ X Xᘁ : 𝟙_ ⟶ X ⊗ Xᘁ` is EGNO's `coevX : 1 → X ⊗ X*`
(Definition 2.10.1), and it is the module's `coevaluation X`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem coevaluation_rightDual_eq (X : FDRep k U) : η_ X Xᘁ = coevaluation X :=
  rfl

/-- Dictionary: Mathlib's `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_` is EGNO's `evX : X* ⊗ X → 1`
(Definition 2.10.1), and it is the module's `evaluation X`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem evaluation_rightDual_eq (X : FDRep k U) : ε_ X Xᘁ = evaluation X :=
  rfl

/-- Dictionary, on the underlying spaces: EGNO's `coevX : 1 → X ⊗ X*` (Definition 2.10.1),
Mathlib's `η_ X Xᘁ`, is the vector-space coevaluation `coevaluation k X`, `1 ↦ Σ eᵢ ⊗ eⁱ`,
from `𝟙_ = k` to `X ⊗ X*`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem coevaluation_rightDual_toLinearMap (X : FDRep k U) :
    (η_ X Xᘁ).toLinearMap = _root_.coevaluation k X :=
  rfl

/-- Dictionary, on the underlying spaces: EGNO's `evX : X* ⊗ X → 1` (Definition 2.10.1),
Mathlib's `ε_ X Xᘁ`, is the contraction `contractLeft k X`, `φ ⊗ x ↦ φ x`, from `X* ⊗ X`
to `𝟙_ = k`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem evaluation_rightDual_toLinearMap (X : FDRep k U) :
    (ε_ X Xᘁ).toLinearMap = contractLeft k X :=
  rfl

end HopfAlgebra.FDRep
