/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Crystal.Tensor.Statements
import Canon.Crystal.Tensor.Proofs

example : type_of% @QuantumGroup.crystalBasis_abstractCrystal := @QuantumGroup.crystalBasis_abstractCrystal_proved
#print axioms QuantumGroup.crystalBasis_abstractCrystal_proved
