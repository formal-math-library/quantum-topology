import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Mathlib.Algebra.Ring.Int.Field

open scoped TensorProduct

namespace KnotAlgebraWideningComul

/-- The coproduct `δ` of `ℤ𝒦`, over `F = ℤ`: `δ(2 t + 3) = 2 (t ⊗ t) + 3 (1 ⊗ 1)` for `t`
the class of `ParametrizedKnot.trefoil`, and `ℤ` is not a field. The source's standing
assumption that `F` is a field fails at this instance. The
equation does not use `t ≠ 1`, and `t ≠ 1` is not claimed here. -/
theorem comul_int_trefoil_add_unknot_and_not_isField :
    KnotAlgebra.comul ℤ (2 • KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil) + 3 • 1) =
        2 • (KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil) ⊗ₜ[ℤ]
            KnotAlgebra.of (KnotType.mk ParametrizedKnot.trefoil)) +
          3 • ((1 : KnotAlgebra) ⊗ₜ[ℤ] (1 : KnotAlgebra)) ∧
      ¬ IsField ℤ := by
  refine ⟨?_, Int.not_isField⟩
  simp only [KnotAlgebra.comul, map_add, map_nsmul, KnotAlgebra.of, MonoidAlgebra.of_apply,
    MonoidAlgebra.one_def, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]

/-- The case covered by the source: over the field `ℚ`,
`δ(x) = x ⊗ x` on every knot class `x`. -/
theorem comul_rat_single (x : KnotMonoid) :
    KnotAlgebra.comul ℚ (MonoidAlgebra.single x 1) =
      MonoidAlgebra.single x 1 ⊗ₜ[ℚ] MonoidAlgebra.single x 1 ∧ IsField ℚ := by
  refine ⟨?_, Field.toIsField ℚ⟩
  simp only [KnotAlgebra.comul, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]

end KnotAlgebraWideningComul
