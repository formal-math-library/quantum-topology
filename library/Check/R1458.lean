/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RozanskyWitten.Statements
import Canon.RozanskyWitten.Proofs.WeightSystem

example : type_of% @RozanskyWitten.exists_weightSystem := @RozanskyWitten.exists_weightSystem_proved
#print axioms RozanskyWitten.exists_weightSystem_proved
