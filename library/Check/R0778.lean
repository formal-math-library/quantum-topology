/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.TitsConjecture.Statements
import Canon.Coxeter.TitsConjecture.Proofs.SquaresSubgroup

example : type_of% @CoxeterMatrix.tits_conjecture := @CoxeterMatrix.tits_conjecture_proved
#print axioms CoxeterMatrix.tits_conjecture_proved
