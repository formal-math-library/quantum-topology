/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.DefectTriple.Statements
import Canon.ChainFactorization.DefectTriple.Proofs

example : type_of% @ChainFactorization.exists_equivalence_defectTriples := @ChainFactorization.exists_equivalence_defectTriples_proved
#print axioms ChainFactorization.exists_equivalence_defectTriples_proved
