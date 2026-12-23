import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Mathlib.Algebra.Ring.Int.Field

open scoped TensorProduct

namespace KnotAlgebraWideningMulDual

/-- The map `δ` dual to the product, over `F = ℤ`, which is not a field: with `φ` the coefficient
of the trefoil class `t`, `δ(φ)((2 t) ⊗ 3) = φ(6 t) = 6`; and `ℤ` is not a field. The
source's standing assumption (`F` a field) fails at this instance. -/
theorem mulDualMap_int_trefoil_coeff_and_not_isField :
    KnotAlgebra.mulDualMap ℤ
        ((Finsupp.lapply ((FreeMonoid.of (KnotType.mk ParametrizedKnot.trefoil) :
            FreeMonoid KnotType) : KnotMonoid)).comp
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
        ((2 • KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil)) ⊗ₜ[ℤ] (3 : KnotAlgebra)) =
      6 ∧ ¬ IsField ℤ := by
  refine ⟨?_, Int.not_isField⟩
  simp only [KnotAlgebra.mulDualMap, LinearMap.dualMap_apply, LinearMap.mul'_apply,
    KnotAlgebra.of, MonoidAlgebra.of_apply, MonoidAlgebra.ofNat_def, MonoidAlgebra.smul_single,
    MonoidAlgebra.single_mul_single, mul_one, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lapply_apply, Finsupp.single_eq_same]
  norm_num

/-- The printed case back: over the field `ℚ`, `δ(φ)(x ⊗ y) = φ(xy)`. -/
theorem mulDualMap_rat_tmul (φ : Module.Dual ℚ (MonoidAlgebra ℚ KnotMonoid))
    (x y : MonoidAlgebra ℚ KnotMonoid) :
    KnotAlgebra.mulDualMap ℚ φ (x ⊗ₜ y) = φ (x * y) ∧ IsField ℚ := by
  refine ⟨?_, Field.toIsField ℚ⟩
  simp only [KnotAlgebra.mulDualMap, LinearMap.dualMap_apply, LinearMap.mul'_apply]

end KnotAlgebraWideningMulDual
