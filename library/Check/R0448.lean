/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hecke.MarkovTrace.Statements
import Canon.Hecke.MarkovTrace.Proofs

example : type_of% @HeckeAlgebraB.existsUnique_isMarkovTrace := @HeckeAlgebraB.existsUnique_isMarkovTrace_proved
#print axioms HeckeAlgebraB.existsUnique_isMarkovTrace_proved
