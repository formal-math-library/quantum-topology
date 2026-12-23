/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.TitsConjecture.Statements
import Canon.Coxeter.TitsConjecture.Proofs.SquaresCommute

example : type_of% @CoxeterMatrix.braidGenerator_sq_commute := @CoxeterMatrix.braidGenerator_sq_commute_proved
#print axioms CoxeterMatrix.braidGenerator_sq_commute_proved
