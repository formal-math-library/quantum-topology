import Canon.Topology.Knot.Khovanov.Frobenius.CobordismMap

noncomputable section

open scoped TensorProduct
open Khovanov

namespace Khovanov.CobordismMapSanity

/-- Agreement: the comultiplication and counit of `integralCoalgebra` are Khovanov's `c = 0`
maps `Khovanov.comul ℤ` and `Khovanov.counit ℤ`. -/
theorem integralCoalgebra_comul_counit :
    integralCoalgebra.comul = comul ℤ ∧ integralCoalgebra.counit = counit ℤ :=
  ⟨show deformedComul ℤ 0 = comul ℤ from LinearMap.ext fun x => by simp [deformedComul],
    show deformedCounit ℤ 0 = counit ℤ from LinearMap.ext fun x => by simp [deformedCounit]⟩

/-- `Δ(1) = 1 ⊗ X + X ⊗ 1` (no `X ⊗ X` term), `Δ(X) = X ⊗ X`, `ε(1) = 0`, `ε(X) = 1`. -/
theorem integralCoalgebra_apply :
    integralCoalgebra.comul 1 =
        (1 : DualNumber ℤ) ⊗ₜ[ℤ] DualNumber.eps + DualNumber.eps ⊗ₜ[ℤ] (1 : DualNumber ℤ) ∧
      integralCoalgebra.comul DualNumber.eps =
        (DualNumber.eps : DualNumber ℤ) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ) ∧
      integralCoalgebra.counit 1 = 0 ∧ integralCoalgebra.counit DualNumber.eps = 1 := by
  show deformedComul ℤ 0 1 = _ ∧ deformedComul ℤ 0 DualNumber.eps = _ ∧
    deformedCounit ℤ 0 1 = 0 ∧ deformedCounit ℤ 0 DualNumber.eps = 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [deformedComul, deformedCounit, comul, counit]

/-- The sphere (birth then death) evaluates to `ε_c(1) = -c` in the deformed coalgebra. -/
theorem deformedCoalgebra_counit_one {R : Type*} [CommRing R] (c : R) :
    (deformedCoalgebra R c).counit 1 = -c := by
  show deformedCounit R c 1 = -c
  simp [deformedCounit, counit]

/-- The deformed coalgebra `(A, Δ_c, ε_c)` is cocommutative. -/
theorem deformedCoalgebra_isCocomm {R : Type*} [CommRing R] (c : R) :
    letI := deformedCoalgebra R c
    Coalgebra.IsCocomm R (DualNumber R) :=
  letI := deformedCoalgebra R c
  ⟨show (TensorProduct.comm R _ _).toLinearMap ∘ₗ deformedComul R c = deformedComul R c from
    LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, deformedComul, comul,
        LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
        TensorProduct.comm_tmul]
      abel_nf⟩

/-- Counit law: the death map is a left inverse of the split, `ǫ_a(Δ_a(t)) = t`. -/
theorem deformedCounitContraction_deformedCoaction {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
    (c : R) (t : M) : deformedCounitContraction M c (deformedCoaction M c t) = t := by
  simp [deformedCounitContraction, deformedCoaction, deformedCounit, counit]

/-- The sphere: a circle born and then killed gives `ǫ_a(ι_a(t)) = ε_c(1) t = -c t`. -/
theorem deformedCounitContraction_unitInclusion {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
    (c : R) (t : M) : deformedCounitContraction M c (unitInclusion M t) = -c • t := by
  simp [deformedCounitContraction, unitInclusion, deformedCounit, counit]

/-- `κ_a(1) = X ⊗ 1 - 1 ⊗ X + cX ⊗ X` on `V_D = A`. -/
theorem curlKappa_one {R : Type*} [CommRing R] (c : R) :
    curlKappa (DualNumber R) c 1 =
      DualNumber.eps ⊗ₜ[R] (1 : DualNumber R) - (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps +
        c • (DualNumber.eps : DualNumber R) ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp [curlKappa, deformedCoaction, unitInclusion, actionMul, TensorProduct.tmul_add]
  module

/-- `κ_a(X) = X ⊗ X` on `V_D = A`. -/
theorem curlKappa_eps {R : Type*} [CommRing R] (c : R) :
    curlKappa (DualNumber R) c DualNumber.eps =
      (DualNumber.eps : DualNumber R) ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp [curlKappa, deformedCoaction, unitInclusion, actionMul]

/-- Merging after `κ_a` kills it: `m_a κ_a = 0`, because `m_a ι_a = id`. -/
theorem actionMul_comp_curlKappa {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
    (c : R) : actionMul (R := R) M ∘ₗ curlKappa M c = 0 :=
  LinearMap.ext fun t => by simp [curlKappa, actionMul, unitInclusion]

/-- `ℵ(1) = 1 ⊗ 1 - 2c · 1 ⊗ X` on `V_D = A`. -/
theorem curlAleph_one {R : Type*} [CommRing R] (c : R) :
    curlAleph (DualNumber R) c 1 =
      (1 : DualNumber R) ⊗ₜ[R] (1 : DualNumber R) -
        (2 * c) • (1 : DualNumber R) ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp [curlAleph, deformedCoaction, unitInclusion, actionMul, TensorProduct.tmul_add]
  module

/-- `ℵ(X) = 1 ⊗ X` on `V_D = A`. -/
theorem curlAleph_eps {R : Type*} [CommRing R] (c : R) :
    curlAleph (DualNumber R) c DualNumber.eps =
      (1 : DualNumber R) ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
  simp [curlAleph, deformedCoaction, unitInclusion, actionMul]

/-- `℘` vanishes on the image of the split: `℘ Δ_a = 0`, because `ǫ_a Δ_a = id`. -/
theorem curlWp_comp_deformedCoaction {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]
    (c : R) : curlWp M c ∘ₗ deformedCoaction M c = 0 :=
  LinearMap.ext fun t => by simp [curlWp, deformedCounitContraction_deformedCoaction]

/-- `℘(1 ⊗ 1) = 1 - m_a Δ_a(ε_c(1)) = 1 + 2cX` on `V_{D₂} = A ⊗ A`. -/
theorem curlWp_one_tmul_one {R : Type*} [CommRing R] (c : R) :
    curlWp (DualNumber R) c ((1 : DualNumber R) ⊗ₜ[R] (1 : DualNumber R)) =
      1 + (2 * c) • (DualNumber.eps : DualNumber R) := by
  simp [curlWp, deformedCounitContraction, deformedCoaction, actionMul, deformedCounit, counit]
  module

end Khovanov.CobordismMapSanity
