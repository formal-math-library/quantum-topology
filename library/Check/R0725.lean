/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lie.CompactForm.Statements
import Canon.Lie.CompactForm.Proofs

example : type_of% @LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter := @LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter_proved
#print axioms LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter_proved
