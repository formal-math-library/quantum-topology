import Canon.Lemmas.Links3.YangBaxter.KauffmanBraiding
import Canon.YangBaxter.Enhanced

/-!
# The enhanced Yang–Baxter operator of a Kauffman braiding

The crossing of a Kauffman braiding on a finite-dimensional complex space `V`, with the charge that
compares the two ways of bending a strand back, is an enhanced Yang–Baxter operator.  So a solution
of the Kauffman skein relations gives an invariant of oriented links.

## Main definitions

* `Published3.KauffmanBraiding.enhanced`: the enhanced Yang–Baxter operator `(σ, s μ, s r, 1)`.
-/

open TensorProduct

namespace Published3

/-- The sign `s` as a unit of a field. -/
def signUnit (K : Type*) [Field K] (s : ℤˣ) : Kˣ := Units.map (Int.castRingHom K).toMonoidHom s

/-- A sign is its own inverse. -/
theorem signUnit_mul_self (K : Type*) [Field K] (s : ℤˣ) : signUnit K s * signUnit K s = 1 := by
  rw [signUnit, ← map_mul, Int.units_mul_self, map_one]

namespace KauffmanBraiding

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {q r : ℂˣ}

/-- The charge times a scalar, as a linear map. -/
theorem charge_smul (D : KauffmanBraiding ℂ V q r) (u : ℂˣ) :
    (D.charge ≪≫ₗ LinearEquiv.smulOfUnit u).toLinearMap = (u : ℂ) • D.charge.toLinearMap := rfl

variable [FiniteDimensional ℂ V]

/-- The **enhanced Yang–Baxter operator** `(σ, s μ, s r, 1)` of a Kauffman braiding with crossing
`σ` and kink value `r`, for a sign `s`: the automorphism `μ` of `V` is the charge, which the cap
`π` determines by `π (w ⊗ μ v) = π (v ⊗ w)`.  For `s = 1` its invariant of a braid is the value of
the closed braid in the Kauffman skein relations, times the power of `r` that corrects the framing.

See more: standard textbooks
Convention: the vector representation of a symplectic group needs `s = -1` for a trace with positive dimension; the two invariants of a link differ by the factor `-1` for each component. -/
noncomputable def enhanced (D : KauffmanBraiding ℂ V q r) (s : ℤˣ) :
    YangBaxter.EnhancedYangBaxterOperator V where
  R := D.crossing
  μ := D.charge ≪≫ₗ LinearEquiv.smulOfUnit (signUnit ℂ s)
  a := signUnit ℂ s * r
  b := 1
  yang_baxter := D.yang_baxter
  comm := by
    rw [D.charge_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
      ← Units.val_mul, signUnit_mul_self, Units.val_one, one_smul, D.crossing_comp_map_charge]
  trace_R := by
    rw [D.charge_smul, LinearMap.lTensor_smul, LinearMap.comp_smul, map_smul,
      D.partialTraceRight_crossing, smul_smul, Units.val_mul, Units.val_one, mul_one]
  trace_R_symm := by
    have h : ((signUnit ℂ s : ℂˣ) : ℂ) = (signUnit ℂ s : ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← Units.val_mul, signUnit_mul_self, Units.val_one])
    rw [D.charge_smul, LinearMap.lTensor_smul, LinearMap.comp_smul, map_smul,
      D.partialTraceRight_crossing_symm, smul_smul, Units.val_mul, Units.val_one, mul_one, mul_inv,
      ← h]

end KauffmanBraiding

end Published3
