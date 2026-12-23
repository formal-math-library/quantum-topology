/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.DGGPR.StateSpace.Statements
import Canon.DGGPR.StateSpace.Proofs

example : type_of% @DGGPR.stateSpace_equiv_lyubashenko := @DGGPR.stateSpace_equiv_lyubashenko_proved
#print axioms DGGPR.stateSpace_equiv_lyubashenko_proved
