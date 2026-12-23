/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LMOV.Statements
import Canon.LMOV.Proofs

example : type_of% @LMOV.integrality := @LMOV.integrality_proved
#print axioms LMOV.integrality_proved
