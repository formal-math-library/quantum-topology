/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Aarhus.Statements
import Canon.Aarhus.Proofs

example : type_of% @Aarhus.integral_invariant := @Aarhus.integral_invariant_proved
#print axioms Aarhus.integral_invariant_proved
