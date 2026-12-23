import Canon.Topology.Knot.Khovanov.Frobenius
import Mathlib.RingTheory.Coalgebra.Basic

noncomputable section

open scoped TensorProduct

namespace Khovanov

variable (R : Type*) [CommRing R]

/-- The coalgebra `(A, Δ_c, ε_c)` on `A = R[X]/(X²)` for any `c : R`: the comultiplication
`deformedComul R c` and the counit `deformedCounit R c` are coassociative and counital. At `c = 0`
over `ℤ` it is the coalgebra of Khovanov's integral algebra `A` (`integralCoalgebra`).
See more: Khovanov, A categorification of the Jones polynomial, §7.1, unnumbered (p. 40, eq. 149-150).
Catalogue: qt-def-integral-frobenius-algebra-a-c-0-specialization. -/
@[instance_reducible]
def deformedCoalgebra (c : R) : Coalgebra R (DualNumber R) where
  comul := deformedComul R c
  counit := deformedCounit R c
  coassoc := LinearMap.ext fun a => by
    simp only [LinearMap.comp_apply, deformedComul, comul, LinearMap.add_apply,
      LinearMap.smulRight_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.sndHom_apply, map_add, map_smul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.fst_eps, DualNumber.snd_eps,
      zero_smul, one_smul, add_zero, zero_add]
    module
  rTensor_counit_comp_comul := LinearMap.ext fun a => (TensorProduct.lid R _).injective <| by
    simp only [deformedCounit, counit, LinearMap.rTensor_sub, LinearMap.rTensor_smul,
      deformedComul, comul, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      LinearMap.coe_smulRight, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, smul_add,
      TrivSqZeroExt.sndHom_apply, LinearMap.sub_apply, map_add, map_smul,
      LinearMap.rTensor_tmul, TrivSqZeroExt.snd_one, TensorProduct.zero_tmul, smul_zero,
      DualNumber.snd_eps, LinearMap.smul_apply, TrivSqZeroExt.fst_one,
      DualNumber.fst_eps, map_sub, TensorProduct.lid_tmul, one_smul,
      TensorProduct.mk_apply, map_zero]
    ext <;> simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_eq_mul, mul_one, mul_zero,
      DualNumber.fst_eps, DualNumber.snd_eps, add_zero, sub_zero, zero_add,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
    ring
  lTensor_counit_comp_comul := LinearMap.ext fun a => (TensorProduct.rid R _).injective <| by
    simp only [deformedCounit, counit, LinearMap.lTensor_sub, LinearMap.lTensor_smul,
      deformedComul, comul, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      LinearMap.coe_smulRight, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, smul_add,
      TrivSqZeroExt.sndHom_apply, LinearMap.sub_apply, map_add, map_smul,
      LinearMap.lTensor_tmul, DualNumber.snd_eps, TrivSqZeroExt.snd_one,
      TensorProduct.tmul_zero, smul_zero, LinearMap.smul_apply, DualNumber.fst_eps,
      TrivSqZeroExt.fst_one, map_sub, TensorProduct.rid_tmul, one_smul,
      LinearMap.flip_apply, TensorProduct.mk_apply, map_zero]
    ext <;> simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_eq_mul, mul_one, mul_zero,
      DualNumber.fst_eps, DualNumber.snd_eps, add_zero, sub_zero, zero_add,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
    ring

/-- Khovanov's integral Frobenius algebra `A` at `c = 0`: the free abelian group on `1`, `X`
(`DualNumber ℤ`, algebra `1² = 1`, `1X = X1 = X`, `X² = 0`, graded by `Khovanov.grading ℤ` with
`deg 1 = 1`, `deg X = -1`) with the cocommutative coalgebra structure `Δ(1) = 1 ⊗ X + X ⊗ 1`,
`Δ(X) = X ⊗ X`, `ε(1) = 0`, `ε(X) = 1`: the `c = 0`, `ℤ`-coefficient case of `deformedCoalgebra`.
See more: Khovanov, A categorification of the Jones polynomial, §7.1, unnumbered (p. 40, eq. 149-150).
Catalogue: qt-def-integral-frobenius-algebra-a-c-0-specialization. -/
@[instance_reducible]
def integralCoalgebra : Coalgebra ℤ (DualNumber ℤ) :=
  deformedCoalgebra ℤ 0

variable {R} (M : Type*) [AddCommGroup M] [Module R M]

/-- The death (counit) cube map `ǫ_a : V_{D₂} → V_D` of a surface in `U × [0, 1]` whose only
critical point is a local maximum, capping off the small circle: on `V_{D₂} = A ⊗ M` it is
`a ⊗ t ↦ ε_c(a) t`, with `ε_c(1) = -c`, `ε_c(X) = 1`.
See more: Khovanov, A categorification of the Jones polynomial, eq. (86)-(87).
Catalogue: qt-con-counit-cobordism-map. -/
def deformedCounitContraction (c : R) : DualNumber R ⊗[R] M →ₗ[R] M :=
  TensorProduct.lid R M ∘ₗ (deformedCounit R c).rTensor M

variable [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]

/-- Khovanov's map `κ_a = Δ_a - ι_a m_a Δ_a : V_D → V_{D₂}` for the left-twisted curl, with
`V_D = M` an `A`-module and `V_{D₂} = A ⊗ M`; for `M = A`, `κ_a(1) = X ⊗ 1 - 1 ⊗ X + cX ⊗ X` and
`κ_a(X) = X ⊗ X`.
See more: Khovanov, A categorification of the Jones polynomial, eq. (72).
Catalogue: qt-con-the-degree-1-map-built-from-a-m-a-a. -/
def curlKappa (c : R) : M →ₗ[R] DualNumber R ⊗[R] M :=
  deformedCoaction M c - unitInclusion (R := R) M ∘ₗ actionMul M ∘ₗ deformedCoaction M c

/-- Khovanov's map `ℵ = ι_a - c ι_a m_a Δ_a : V_D → V_{D₂}` for the right-twisted curl, with
`V_D = M` an `A`-module and `V_{D₂} = A ⊗ M`; for `M = A`, `ℵ(1) = 1 ⊗ 1 - 2c · 1 ⊗ X` and
`ℵ(X) = 1 ⊗ X`.
See more: Khovanov, A categorification of the Jones polynomial, eq. (88).
Catalogue: qt-con-the-map-built-from-a-m-a-a. -/
def curlAleph (c : R) : M →ₗ[R] DualNumber R ⊗[R] M :=
  unitInclusion (R := R) M - c • (unitInclusion M ∘ₗ actionMul M ∘ₗ deformedCoaction M c)

/-- Khovanov's map `℘ = m_a - m_a Δ_a ǫ_a : V_{D₂} → V_D` for the right-twisted curl, with
`V_D = M` an `A`-module and `V_{D₂} = A ⊗ M`.
See more: Khovanov, A categorification of the Jones polynomial, eq. (90).
Catalogue: qt-con-the-map-built-from-m-a-a-a. -/
def curlWp (c : R) : DualNumber R ⊗[R] M →ₗ[R] M :=
  actionMul (R := R) M - actionMul M ∘ₗ deformedCoaction M c ∘ₗ deformedCounitContraction M c

end Khovanov
