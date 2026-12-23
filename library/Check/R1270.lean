/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.YifiedHomology.Statements
import Canon.Soergel.YifiedHomology.Proofs

example : type_of% @Soergel.tautological_operators := @Soergel.tautological_operators_proved
#print axioms Soergel.tautological_operators_proved
