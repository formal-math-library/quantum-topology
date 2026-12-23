/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ReshetikhinTuraev.StateSpace.Statements
import Canon.ReshetikhinTuraev.StateSpace.Proofs

example : type_of% @ReshetikhinTuraev.natCast_finrank_stateSpace := @ReshetikhinTuraev.natCast_finrank_stateSpace_proved
#print axioms ReshetikhinTuraev.natCast_finrank_stateSpace_proved
