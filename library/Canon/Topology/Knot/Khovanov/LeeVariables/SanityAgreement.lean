import Canon.Topology.Knot.Khovanov.Lee
import Canon.Topology.Knot.Khovanov.LeeVariables

/-!
# Agreement of Lee's change of variables with the maps of `Canon.Topology.Knot.Khovanov.Lee`

The components of `Khovanov.Lee.changeOfVariables` are the maps `Khovanov.Lee.mul ℚ` and
`Khovanov.Lee.comul ℚ` and the vectors `Khovanov.Lee.a ℚ`, `Khovanov.Lee.b ℚ` of the module
`Canon.Topology.Knot.Khovanov.Lee`, which are stated over any commutative ring.
-/

namespace LeeVariablesAgreement

open scoped TensorProduct DualNumber

open Khovanov.Lee

/-- The perturbed multiplication of the change of variables is `Khovanov.Lee.mul` over `ℚ`. -/
theorem changeOfVariables_mul : changeOfVariables.1 = Khovanov.Lee.mul ℚ := by
  refine TensorProduct.ext' fun u v => ?_
  simp [changeOfVariables, phiMul, Khovanov.Lee.mul, Khovanov.Lee.mulPhi,
    TrivSqZeroExt.algebraMap_eq_inl, Algebra.smul_def]

/-- The perturbed comultiplication of the change of variables is `Khovanov.Lee.comul` over `ℚ`. -/
theorem changeOfVariables_comul : changeOfVariables.2.1 = Khovanov.Lee.comul ℚ := by
  ext u
  simp [changeOfVariables, phiComul, unperturbedComul, Khovanov.Lee.comul, Khovanov.comul,
    Khovanov.Lee.comulPhi]

/-- The basis of the change of variables consists of `Khovanov.Lee.a` and `Khovanov.Lee.b` over
`ℚ`, in this order. -/
theorem changeOfVariables_basis :
    changeOfVariables.2.2 0 = Khovanov.Lee.a ℚ ∧ changeOfVariables.2.2 1 = Khovanov.Lee.b ℚ := by
  constructor <;> simp [changeOfVariables, abVector, Khovanov.Lee.a, Khovanov.Lee.b]

end LeeVariablesAgreement
