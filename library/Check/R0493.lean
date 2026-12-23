/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CGP.GradedStateSpace.Statements
import Canon.CGP.GradedStateSpace.Proofs

example : type_of% @CGP.exists_monoidal_gradedStateSpace := @CGP.exists_monoidal_gradedStateSpace_proved
#print axioms CGP.exists_monoidal_gradedStateSpace_proved
