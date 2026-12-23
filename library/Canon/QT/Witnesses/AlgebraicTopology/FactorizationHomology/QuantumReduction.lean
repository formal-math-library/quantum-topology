import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction
import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.GroupTheory.Perm.Basic

noncomputable section

open HopfAlgebra QuantumReductionSanity

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.QuantumReduction

/-- The group algebra `ℚ[S₃]` of the symmetric group on three letters. -/
abbrev QS3 : Type := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))

/-- The counit `ε : ℚ[S₃] → ℚ` as a quantum moment map for `ℚ[S₃]` with its coproduct and adjoint
action, into `ℚ = 1_A` with the trivial action (BZBJ, example (1) after Theorem 1.1, in Lu's
case `H' = H`). -/
def counitMomentMap :
    QuantumMomentMap (LeftComodule.self ℚ QS3) (adjointAction (k := ℚ)) (trivialAct ℚ QS3 ℚ) where
  toAlgHom := Bialgebra.counitAlgHom ℚ QS3
  map_smul _ _ := by simp [counit_adjointAction]
  mul_eq _ _ := by rw [lift_trivialAct, mul_comm]

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.QuantumReduction
