/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hecke.Wenzl.Statements
import Canon.Hecke.Wenzl.Proofs.Positivity

example : type_of% @HeckeAlgebraB.markovTrace_positive_of_root := @HeckeAlgebraB.markovTrace_positive_of_root_proved
#print axioms HeckeAlgebraB.markovTrace_positive_of_root_proved
