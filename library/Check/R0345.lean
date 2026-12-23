/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BMW.MarkovTrace.Statements
import Canon.BMW.MarkovTrace.Proofs

example : type_of% @BMWAlgebraB.existsUnique_markovTrace := @BMWAlgebraB.existsUnique_markovTrace_proved
#print axioms BMWAlgebraB.existsUnique_markovTrace_proved
