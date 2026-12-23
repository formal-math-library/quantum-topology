/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.LocalCode.Tradeoff.Statements
import Canon.Quantum.LocalCode.Tradeoff.Proofs.EnergyBarrier

example : type_of% @Quantum.bravyiTerhal_energyBarrier_le := @Quantum.bravyiTerhal_energyBarrier_le_proved
#print axioms Quantum.bravyiTerhal_energyBarrier_le_proved
