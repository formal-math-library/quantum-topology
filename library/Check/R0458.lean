/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.Wheeling.Statements
import Canon.Jacobi.Wheeling.Proofs

example : type_of% @Jacobi.wheeling_theorem := @Jacobi.wheeling_theorem_proved
#print axioms Jacobi.wheeling_theorem_proved
