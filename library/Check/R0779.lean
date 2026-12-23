/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Coxeter.TitsConjecture.Statements
import Canon.Coxeter.TitsConjecture.Proofs.SquaresSubgroup

example : type_of% @CoxeterMatrix.subgroup_squares_equiv_rightAngledArtinGroup := @CoxeterMatrix.subgroup_squares_equiv_rightAngledArtinGroup_proved
#print axioms CoxeterMatrix.subgroup_squares_equiv_rightAngledArtinGroup_proved
